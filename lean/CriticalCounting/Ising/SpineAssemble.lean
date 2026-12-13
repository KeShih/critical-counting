import CriticalCounting.Ising.SpineBundle
import CriticalCounting.Ising.SpinePhysicalSigned

/-!
# Decoding an allocation from local representative IDs

No enumeration of forests enters the state or any binary factor. A witness
forest is reconstructed only in the proof. Each child ID must decode a real
unmasked candidate at the actual launch label for that occurrence. The input
list may contain repeated labels and equal subshapes.

Integration notes (review). Scope (review 2026-12-13). This module turns locally supported child IDs into a forest, for a single draw. `parse_inverse` recovers every Unmasked F from (batches F, parts F). `assemble`, `child_index`, `select_ids` and `recover` show the following. If the main sites are the sites of (ports, counts) (`hx`), the counts sum to arity s (`hsum`), the micro registers copy the mains (`hcopy`), and at each active slot the drawn ID k satisfies pick j v k ∈ candidates H ord W v (topAt s j) together with ρ (`Supported`, indexed by occurrence j, so repeated labels and equal subshapes are allowed), then there is F ∈ unmaskedSet s vs with batches F = counts, and `Decoded site (readChild pick) u C` and `ofFn C = children 1 vs F` hold. These are the Decoded/hc/hz premises of SpineBundle.signed_exact, and s = erase F holds as well. This closes SpineBundle's open item 'SpineAssemble' conditionally. Decoded.unique and Decoded.payload are derived, while Decoded.copy is assumed verbatim as `hcopy`, and the decoding claim now sits in `Supported`. `graphTests` compiles the slot reader (main sites, unary root signs Raw.signed, whole-subtree child packets `readChild` read from the free table pick, with card ι unconstrained) with the lifted Raw.checks gates. `graph_accept` is rfl. `graph_candidate` (injective rank, hinj, |t| ≤ 1/dR Δ) shows that on an accepted draw satisfying hsum, hx, hcopy and Supported, one T ∈ candidates X A U x s, with root polymer edges(decoded q), gives both the emitted label set (treeRows A x T).image label and the signed product Device.obs X A wEnv x 0 T. That is obs at k = 0, so (−1)^{nodes s} must be reattached, and zero values are kept. The terminal factor in the acceptance hypothesis is not used. The external hypotheses are satisfiable and not circular. With site := Emit.readSite G pf ps x 0 1 s, hsum and hx are Emit.supported (with law ≠ 0 from SpineMicroLaw.physical_support), and hcopy is Micro.copy on the support. This composition is not stated, and no non-vacuity witness is given here. Supported is not enforced by any test. Accepted draws with `none` at an active slot (read as an idle packet with sign 1) or with a non-candidate pick fall outside the identity. Excluding them needs SpineMicroActive.physical_child_live under its hm premise (SpineMicro item (iii)) and the inclusion 'C.prob j v k ≠ 0 → pick j v k ∈ candidates ∧ ρ', and neither is proved. `select` (a filterMap over the n+1 stations with an unreachable fallback) and `parse` (structural recursion consuming one count or one child per step) are definitions with correctness lemmas only. graphTests does not call them, and 'scan', 'bounded' and 'linear pass' are not cost statements. Still open: the composition with Emit/Micro support lemmas; generating ι and pick from the retained child laws; the law-side identity (integrating graphTests against Micro.physical to recover SignedRow.suffix/J_n); and the Pool.Hybrid witnesses of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic, which this module does not touch. weight_cap restates a local bound of Tail/Main.lean. activeDec parallels Micro.activeDecidable. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-assemble (sha256 45db0a1d...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Bundle
open AncestorMask WeightedMultigraph Retain Station Device

variable {V E σ ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {w : E → ℝ} {m n : ℕ}

/-- The index of a direct child is an occurrence, not a shape label. -/
def topAt (s : PlaneShape) (j : ℕ) : PlaneShape :=
  ((tops s)[j]?).getD .nil

def parts : CycleForest E → List (Retain.Tree E)
  | .nil => []
  | .skip F => parts F
  | .cons D K F => ⟨D,K⟩ :: parts F

/-- One linear pass: consuming a zero advances the slot; consuming a
positive count advances the child. No backtracking or search over forests. -/
def parse : List ℕ → List (Retain.Tree E) → Option (CycleForest E)
  | [], [] => some .nil
  | 0 :: rs, ts => (parse rs ts).map CycleForest.skip
  | (r+1) :: rs, T :: ts =>
      (parse (r :: rs) ts).map (CycleForest.cons T.1 T.2)
  | _, _ => none
termination_by rs ts => rs.length + ts.length
decreasing_by all_goals simp

theorem parse_inverse {vs : List V} {F : CycleForest E} (hu : Unmasked ord H W vs F) :
    parse (batches F) (parts F) = some F := by
  induction F generalizing vs with
  | nil => rw [batches, parts, parse]
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [batches, parts, parse, ih hu]
      rfl
  | cons D K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hn : batches F ≠ [] := by
        intro he
        have h := batches_length hu.2.2
        simp [he] at h
      obtain ⟨r,rs,he⟩ := List.exists_cons_of_ne_nil hn
      rw [batches, parts, he, bump, parse, ← he, ih hu.2.2]
      rfl

/-- Sufficient support test for all IDs: the same assignment of ordered
representatives is used for every station, including same-site siblings. -/
def Eligible (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (base : PlaneShape) (i : ℕ) (s : PlaneShape) (vs : List V) (rs : List ℕ)
    (ts : List (Retain.Tree E)) : Prop :=
  ∀ j T, ts[j]? = some T → ∀ v, Offers (sites 0 1 base i vs rs) (i+j) v →
    T ∈ candidates H ord W v (topAt s j)

theorem assemble (base : PlaneShape) (i : ℕ) (s : PlaneShape) (vs : List V)
    (rs : List ℕ) (ts : List (Retain.Tree E))
    (hl : vs.length = rs.length) (hs : rs.sum = arity s) (ht : ts.length = arity s)
    (he : Eligible H ord W base i s vs rs ts) :
    ∃ F, Unmasked ord H W vs F ∧ PlaneShape.erase F = s ∧ batches F = rs ∧ parts F = ts := by
  induction s generalizing i vs rs ts with
  | nil =>
    have ht' : ts = [] := List.length_eq_zero_iff.mp (by simpa [arity] using ht)
    subst ts
    clear he ht
    induction vs generalizing rs with
    | nil =>
      have hr : rs = [] := List.length_eq_zero_iff.mp hl.symm
      exact ⟨.nil,by simp [Unmasked],rfl,by rw [batches, hr],rfl⟩
    | cons v vs ih =>
      cases rs with
      | nil => simp at hl
      | cons r rs =>
        simp only [List.sum_cons, arity] at hs
        obtain ⟨F,hu,hf,hb,hp⟩ := ih rs (by simpa using hl) (by rw [arity]; omega)
        exact ⟨.skip F, by rw [Unmasked]; exact hu, by rw [PlaneShape.erase, hf],
          by rw [batches, hb, show r = 0 by omega], by rw [parts, hp]⟩
  | branch a t _ iht =>
    induction vs generalizing i rs ts with
    | nil =>
      have hr : rs = [] := List.length_eq_zero_iff.mp hl.symm
      simp [hr, arity] at hs
    | cons v vs ih =>
      cases rs with
      | nil => simp at hl
      | cons r rs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        cases r with
        | zero =>
          have hex : Eligible H ord W base i (.branch a t) vs rs ts := by
            intro j T hj y hy
            exact he j T hj y (by rw [sites, offers_cons, Nat.add_zero]; exact Or.inr hy)
          obtain ⟨F,hu,hf,hb,hp⟩ := ih i rs ts hl (by simpa using hs) ht hex
          exact ⟨.skip F, by rw [Unmasked]; exact hu, by rw [PlaneShape.erase, hf],
            by rw [batches, hb], by rw [parts, hp]⟩
        | succ r =>
          cases ts with
          | nil => simp [arity] at ht
          | cons T ts =>
            have hp : T ∈ candidates H ord W v a := by
              have hz : Offers (sites 0 1 base i (v :: vs) ((r+1) :: rs)) (i+0) v := by
                rw [sites, offers_cons]
                exact Or.inl ⟨rfl,le_rfl,by dsimp; omega⟩
              simpa [topAt, tops] using he 0 T rfl v hz
            have hex : Eligible H ord W base (i+1) t (v :: vs) (r :: rs) ts := by
              intro j Y hj y hy
              have hz : Offers (sites 0 1 base i (v :: vs) (bump (r :: rs))) (i+(j+1)) y := by
                rw [offers_bump _ _ _ _ _ _ _ _ _ (by simp)]
                exact Or.inr (by rw [show i+(j+1) = i+1+j by omega]; exact hy)
              have h' := he (j+1) Y (by simpa using hj) y (by simpa only [bump] using hz)
              simpa [topAt, tops] using h'
            obtain ⟨F,hu,hf,hb,hp'⟩ := iht (i+1) (v :: vs) (r :: rs) ts
              (by simpa using hl) (by simp only [arity, List.sum_cons] at hs ⊢; omega)
              (by simpa [arity] using ht) hex
            obtain ⟨⟨hC,hK,_⟩,heK⟩ := (mem_candidates H ord).mp hp
            exact ⟨.cons T.1 T.2 F, by rw [Unmasked]; exact ⟨hC,hK,hu⟩,
              by rw [PlaneShape.erase, heK, hf], by rw [batches,hb,bump],
              by rw [parts,hp']⟩

theorem child_index (hw : ∀ f, |H.t f| ≤ w f) {vs : List V} {F : CycleForest E}
    (hu : Unmasked ord H W vs F) (p j : ℕ) {T : Retain.Tree E} {v : V}
    (ht : (parts F)[j]? = some T) (hv : (starts vs F)[j]? = some v) :
    (children ord hw p vs F)[j]? =
      some (child ord hw (p + offset (PlaneShape.erase F) j) v T.1 T.2) := by
  induction F generalizing p j vs with
  | nil => simp [parts] at ht
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons x vs =>
      rw [Unmasked] at hu
      rw [parts] at ht
      rw [starts] at hv
      rw [children, PlaneShape.erase]
      exact ih hu p j ht hv
  | cons D K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons x vs =>
      rw [Unmasked] at hu
      rw [parts] at ht
      rw [starts] at hv
      rw [children, PlaneShape.erase]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv
        subst T v
        simp [offset]
      | succ j =>
        simp only [List.getElem?_cons_succ] at ht hv ⊢
        rw [ih hu.2.2 (p+1+K.size) j ht hv, offset, PlaneShape.nodes_erase]
        simp only [add_assoc]

theorem offers_at (site : σ → Site V) (u : Fin (n+1) → σ) (j : Fin m) (v : V) :
    Offers (List.ofFn fun i : Fin n => site (u i.castSucc)) j.val v ↔
      ∃ i, active site u j i ∧ (site (u i)).label = v := by
  constructor
  · rintro ⟨a,ha,hv,hlo,hhi⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨i.castSucc, ⟨i.isLt,hlo,hhi⟩,hv⟩
  · rintro ⟨i,⟨hi,hlo,hhi⟩,hv⟩
    exact ⟨site (u i), List.mem_ofFn.mpr ⟨⟨i.val,hi⟩, rfl⟩,hv,hlo,hhi⟩

/-- Fixed metadata at index j suffices to recover the whole child packet.
The child number is a time coordinate, not a state variable. -/
def readChild (ord : V → Finset E → List V) (hw : ∀ f, |H.t f| ≤ w f)
    (s : PlaneShape) (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (j : Fin (arity s)) (v : V) (k : ι) : Packet V :=
  child ord hw (1 + offset s j.val) v (pick j v k).1 (pick j v k).2

/-- A predicate inherited by each direct candidate at its actual entry. -/
def ValidParts (ρ : V → Retain.Tree E → Prop) (vs : List V) (F : CycleForest E) : Prop :=
  ∀ (j : ℕ) t v, (parts F)[j]? = some t → (starts vs F)[j]? = some v → ρ v t

variable {ρ : V → Retain.Tree E → Prop}

/-- Local support, including the possibility of a dummy at a NON-launch.
The child payload must be chosen at the support point of the active draw. -/
def Supported (ρ : V → Retain.Tree E → Prop) (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (s : PlaneShape) (site : σ → Site V) (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (u : Fin ((n+1)*(arity s+1)) → σ × Option ι) : Prop :=
  ∀ i j, active site (mains (arity s) u) j i →
    ∃ k, (u (finProdFinEquiv (i,j.succ))).2 = some k ∧
      pick j (site (mains (arity s) u i)).label k ∈
        candidates H ord W (site (mains (arity s) u i)).label (topAt s j.val) ∧
      ρ (site (mains (arity s) u i)).label (pick j (site (mains (arity s) u i)).label k)

instance activeDec (site : σ → Site V) (u : Fin (n+1) → σ) (j : Fin m) (i : Fin (n+1)) :
    Decidable (active site u j i) := by unfold active; infer_instance

/-- Single lookup at a given occurrence and station. -/
def inspectSlot (s : PlaneShape) (site : σ → Site V)
    (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (u : Fin ((n+1)*(arity s+1)) → σ × Option ι)
    (j : Fin (arity s)) (i : Fin (n+1)) : Option (Retain.Tree E) :=
  if active site (mains (arity s) u) j i then
    (u (finProdFinEquiv (i,j.succ))).2.map (pick j (site (mains (arity s) u i)).label)
  else none

/-- A bounded scan of the n+1 main positions per occurrence. The arbitrary
empty fallback is never reached on a supported launch. -/
def select (s : PlaneShape) (site : σ → Site V)
    (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (u : Fin ((n+1)*(arity s+1)) → σ × Option ι)
    (j : Fin (arity s)) : Retain.Tree E :=
  ((List.finRange (n+1)).filterMap (inspectSlot s site pick u j)).headD ⟨∅,.nil⟩

/-- Every active station selects exactly its own child representative. -/
theorem select_ids (s : PlaneShape) (site : σ → Site V)
    (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (u : Fin ((n+1)*(arity s+1)) → σ × Option ι)
    (hu : ∀ j : Fin (arity s), ∃! i, active site (mains (arity s) u) j i)
    (hp : Supported ρ H ord W s site pick u) :
    ∀ j i, active site (mains (arity s) u) j i →
      ∃ k, (u (finProdFinEquiv (i,j.succ))).2 = some k ∧
        pick j (site (mains (arity s) u i)).label k = select s site pick u j ∧
        select s site pick u j ∈ candidates H ord W (site (mains (arity s) u i)).label (topAt s j.val) ∧
        ρ (site (mains (arity s) u i)).label (select s site pick u j) := by
  intro j i hi
  obtain ⟨k,hk,hc⟩ := hp i j hi
  let t := pick j (site (mains (arity s) u i)).label k
  let ts := (List.finRange (n+1)).filterMap (inspectSlot s site pick u j)
  have ht : t ∈ ts :=
    List.mem_filterMap.mpr ⟨i,List.mem_finRange _,by simp [inspectSlot,hi,hk,t]⟩
  have honly : ∀ a ∈ ts, a = t := by
    intro a ha
    obtain ⟨l,_,hl⟩ := List.mem_filterMap.mp ha
    by_cases h : active site (mains (arity s) u) j l
    · have he := (hu j).unique h hi
      subst l
      have h' : t = a := by simpa [inspectSlot,hi,hk,t] using hl
      exact h'.symm
    · simp [inspectSlot,h] at hl
  have he : select s site pick u j = t := by
    change ts.headD _ = t
    cases hh : ts with
    | nil => rw [hh] at ht; contradiction
    | cons a as => exact honly a (by rw [hh]; exact List.mem_cons_self)
  rw [he]
  exact ⟨k,hk,rfl,hc⟩

theorem recover (hw : ∀ f, |H.t f| ≤ w f)
    (s : PlaneShape) (vs : List V) (rs : List ℕ)
    (site : σ → Site V) (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (u : Fin ((n+1)*(arity s+1)) → σ × Option ι)
    (hl : vs.length = rs.length) (ht : rs.sum = arity s)
    (hx : sites 0 1 s 0 vs rs = List.ofFn fun i : Fin n => site (mains (arity s) u i.castSucc))
    (hcopy : ∀ i : Fin (n+1), ∀ j : Fin (arity s),
      (u (finProdFinEquiv (i,j.succ))).1 = mains (arity s) u i)
    (hp : Supported ρ H ord W s site pick u) :
    ∃ F ∈ unmaskedSet H ord W s vs, batches F = rs ∧ ValidParts ρ vs F ∧
      parse rs (List.ofFn (select s site pick u)) = some F ∧
      ∃ C : Fin (arity s) → Packet V, Decoded site (readChild ord hw s pick) u C ∧
        List.ofFn C = children ord hw 1 vs F := by
  have hu := active_unique site (mains (arity s) u) 0 1 s vs rs hl ht hx
  let T := select s site pick u
  have hT := select_ids s site pick u hu hp
  have he : Eligible H ord W s 0 s vs rs (List.ofFn T) := by
    intro j t hj v hv
    rw [List.getElem?_ofFn] at hj
    split at hj
    · rename_i h
      have he := Option.some.inj hj
      subst t
      rw [hx,Nat.zero_add] at hv
      obtain ⟨i,hi,rfl⟩ := (offers_at site (mains (arity s) u) ⟨j,h⟩ v).mp hv
      obtain ⟨_,_,_,hc⟩ := hT ⟨j,h⟩ i hi
      exact hc.1
    · contradiction
  obtain ⟨F,hF,hshape,hb,hp'⟩ := assemble s 0 s vs rs (List.ofFn T) hl ht
    (List.length_ofFn) he
  have hlen := (child_properties hw hF 1).1.trans (congrArg arity hshape)
  let C : Fin (arity s) → Packet V :=
    fun j => (children ord hw 1 vs F).get (Fin.cast hlen.symm j)
  have hC : List.ofFn C = children ord hw 1 vs F := by
    apply List.ext_getElem
    · rw [List.length_ofFn,hlen]
    · intro j hj hk
      rw [List.getElem_ofFn]
      rfl
  have hgood : ValidParts ρ vs F := by
    intro j t v hj hv
    rw [hp', List.getElem?_ofFn] at hj
    split at hj
    · rename_i h
      have he' := Option.some.inj hj
      subst t
      rw [← launches hF 0 1 s 0 j v, hb, hx, Nat.zero_add] at hv
      obtain ⟨i,hi,rfl⟩ := (offers_at site (mains (arity s) u) ⟨j,h⟩ v).mp hv
      obtain ⟨_,_,_,_,hg⟩ := hT ⟨j,h⟩ i hi
      exact hg
    · contradiction
  have hparse := parse_inverse hF
  rw [hb, hp'] at hparse
  refine ⟨F, (mem_unmaskedSet H ord W s vs F).mpr ⟨hF,hshape⟩, hb, hgood, hparse, C,
      ⟨hcopy,hu,?_⟩, hC⟩
  intro i j hi
  obtain ⟨k,hk,hval,_⟩ := hT j i hi
  refine ⟨k,hk,?_⟩
  let v := (site (mains (arity s) u i)).label
  have hstart : (starts vs F)[j.val]? = some v := by
    rw [← launches hF 0 1 s 0 j.val v, hb, hx, Nat.zero_add]
    exact (offers_at site _ j v).mpr ⟨i,hi,rfl⟩
  have hpart : (parts F)[j.val]? = some (T j) := by
    rw [hp', List.getElem?_ofFn, dif_pos j.isLt]
  have hx' := child_index hw hF 1 j.val hpart hstart
  rw [← hC, List.getElem?_ofFn, dif_pos j.isLt, hshape] at hx'
  unfold readChild
  rw [hval]
  exact (Option.some.inj hx').symm

section Graph
open Proposal PortEvents WalkNorm

variable {Δ B : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Letter" => Option (XDart V E Δ)

include hinj in
/-- The accepted raw root determines a true polymer, its ordered sites,
and exactly its signed edge ratio. -/
theorem root_word (hr : Function.Injective rank) (q : Fin (n+1) → Letter)
    (ha : prodFactors (fun i => (Raw.checks G pf ps U x rank ∅ ∅ hΔ n i).toFactor) q ≠ 0) :
    Polymer.edges (Polymer.decoded q) ∈ (X).polymersThrough x U ∧
    A x (Polymer.edges (Polymer.decoded q)) = Physical.ports G pf ps q ∧
    (Physical.ports G pf ps q).length = n ∧
    (∏ i, Raw.signed G pf ps (q i)) =
      ∏ e ∈ Polymer.edges (Polymer.decoded q), (X).t e / wEnv e := by
  classical
  obtain ⟨y,_,he⟩ := Physical.clean G pf ps U x rank hΔ n q ha
  have hl : (Physical.ports G pf ps q).length = n := by
    rw [← he, PathMarks.labels, List.length_ofFn]
  rw [Raw.checks_exact] at ha
  split_ifs at ha with hz
  · obtain ⟨d,rfl,hc⟩ := (Raw.accepts_iff G pf ps U x rank ∅ ∅ q).mp hz
    refine ⟨?_,?_,hl,?_⟩
    · rw [Polymer.decoded_encode]
      exact Polymer.mem_polymer G pf ps (expand_isLoopless_of_inj G pf ps hinj) hc.1
    · rw [Physical.ports, Polymer.decoded_encode]
      exact Polymer.ordered_edges G pf ps rank (G.degree_expand_le pf ps hinj)
        (expand_isLoopless_of_inj G pf ps hinj) hr hc.1 hc.2.1
    · rw [Polymer.decoded_encode, Polymer.prod_edges G pf ps hc.1
        (fun e => (X).t e / wEnv e), List.map_ofFn, Fin.prod_ofFn]
      refine prod_congr rfl fun i _ => ?_
      change signedRatio G pf ps (d i) = (X).t (d i).1 / wEnv (d i).1
      rw [signedRatio, w_eq_wEnv]
  · exact (ha rfl).elim

include ht in
theorem weight_cap : ∀ e, |(X).t e| ≤ wEnv e := by
  rintro (q | f)
  · simp [WeightedMultigraph.expand, wEnv]
  · exact ht f

variable (s : PlaneShape)
local notation "Sym" => Lift.Symbol Letter (arity s) B
local notation "Idx" => Fin (arity s)
local notation "Pick" => Idx → (V × Fin Δ) → ι → Retain.Tree (XEdge V E Δ)

def graphTests (n : ℕ) (site : Sym → Site (V × Fin Δ)) (pick : Pick) :
    Positive.Tests ((n+1)*(arity s+1)) ((n+1)*(n+1)+1+1)
      (((n+1)*(arity s+1))*((n+1)*(arity s+1)) + ((n+1)*(arity s+1)))
      (Sym × Option ι) (V × Fin Δ) :=
  compile (slotReader (stamp (entry x 0 s)) site (fun a => Raw.signed G pf ps a.1)
    (fun a => Raw.signed_bound G pf ps hΔ ht a.1)
    (readChild A (weight_cap G pf ps ht) s pick))
    (fun i => liftMain (arity s) ι
      (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i))
    (lift_nonneg (arity s) ι _ (Physical.gates_nonneg G pf ps U x rank hΔ s B n))

theorem graph_accept (site : Sym → Site (V × Fin Δ)) (pick : Pick)
    (u : Fin ((n+1)*(arity s+1)) → Sym × Option ι) :
    prodFactors (graphTests G pf ps U x rank hΔ ht s n site pick).accept u =
      prodFactors (fun i => (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n)
        (arity s) B i).toFactor) (mains (arity s) u) := rfl

include hinj in
/-- Both the signed observation and the exterior label set come from
the SAME reconstructed candidate, on exactly the accepted main path. -/
theorem graph_candidate {ρ : (V × Fin Δ) → Retain.Tree (XEdge V E Δ) → Prop}
    (hr : Function.Injective rank)
    (site : Sym → Site (V × Fin Δ)) (pick : Pick)
    (u : Fin ((n+1)*(arity s+1)) → Sym × Option ι)
    (ha : prodFactors (graphTests G pf ps U x rank hΔ ht s n site pick).accept u ≠ 0)
    (hsum : (PathMarks.counts (Lift.marks (mains (arity s) u))).sum = arity s)
    (hx : sites 0 1 s 0 (Physical.ports G pf ps (Lift.letters (mains (arity s) u)))
        (PathMarks.counts (Lift.marks (mains (arity s) u))) =
      List.ofFn fun i : Fin n => site (mains (arity s) u i.castSucc))
    (hcopy : ∀ i : Fin (n+1), ∀ j : Idx,
      (u (finProdFinEquiv (i,j.succ))).1 = mains (arity s) u i)
    (hp : Supported ρ X A U s site pick u) :
    ∃ T ∈ candidates X A U x s,
      T.1 = Polymer.edges (Polymer.decoded (Lift.letters (mains (arity s) u))) ∧
      batches T.2 = PathMarks.counts (Lift.marks (mains (arity s) u)) ∧
      ValidParts ρ (A x T.1) T.2 ∧
      parse (PathMarks.counts (Lift.marks (mains (arity s) u))) (List.ofFn (select s site pick u)) = some T.2 ∧
      Positive.labels (graphTests G pf ps U x rank hΔ ht s n site pick) u =
        (treeRows A x T).image Row.label ∧
      prodFactors (graphTests G pf ps U x rank hΔ ht s n site pick).signed u =
        Device.obs X A wEnv x 0 T := by
  let y := mains (arity s) u
  let q := Lift.letters y
  let D := Polymer.edges (Polymer.decoded q)
  let vs := Physical.ports G pf ps q
  let rs := PathMarks.counts (Lift.marks y)
  let hw := weight_cap G pf ps ht
  have hacc := ha
  rw [graph_accept] at hacc
  change prodFactors (fun i => (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n)
    (arity s) B i).toFactor) (Lift.zip q (Lift.marks y)) ≠ 0 at hacc
  rw [Lift.gates_zip] at hacc
  obtain ⟨hpoly,hord,hlen,hratio⟩ :=
    root_word G pf ps U x rank hΔ hinj hr q (right_ne_zero_of_mul hacc)
  have he : vs.length = rs.length := by unfold vs rs; rw [hlen, PathMarks.counts, List.length_ofFn]
  obtain ⟨F,hF,hb,hgood,hparse,C,hd,hc⟩ :=
    recover hw s vs rs site pick u he hsum hx hcopy hp
  have hu := ((mem_unmaskedSet X A U s vs F).mp hF).1
  have hT : (⟨D,F⟩ : Retain.Tree (XEdge V E Δ)) ∈ candidates X A U x s := by
    rw [candidates, mem_sigma]
    exact ⟨hpoly,by rw [hord]; exact hF⟩
  have hut : Unmasked A X U (A x D) F := by rw [hord]; exact hu
  have heq : SignedRow.packet A s x vs F = program A x ⟨D,F⟩ := by
    rw [show vs = A x D from hord.symm]
    exact SignedRow.packet_eq hT
  have hz : sites 0 1 s 0 vs (batches F) =
      List.ofFn fun i : Fin n => site (mains (arity s) u i.castSucc) := by
    rw [hb]
    exact hx
  let sg := fun a : Sym => Raw.signed G pf ps a.1
  let hg := fun a : Sym => Raw.signed_bound G pf ps hΔ ht a.1
  let rd := slotReader (n := n) (stamp (entry x 0 s)) site sg hg (readChild A hw s pick)
  refine ⟨⟨D,F⟩, hT, rfl, hb, ?_, hparse, ?_, ?_⟩
  · change ValidParts ρ (A x D) F
    rw [hord]
    exact hgood
  · unfold graphTests
    rw [labels_eq]
    apply congrArg (Finset.image Row.label)
    change collected rd u = _
    have hpkt := (children_eq hw hu 1 C hc).2
    have hread : emitted Station.reader (program A x ⟨D,F⟩).get = treeRows A x ⟨D,F⟩ :=
      Station.read_program (T := ⟨D,F⟩) hut
    unfold rd
    rw [packets hd, hpkt, ← hz, ← hread, ← heq, read_tags, SignedRow.packet,
      tags_cons, tags_append, Finset.insert_union]
  · have hsg := signed_exact hw hu s x site sg hg (readChild A hw s pick) u C hd hc hz
    have hsgn : (∏ i, sg (mains (arity s) u i)) = ∏ f ∈ D, (X).t f / wEnv f := hratio
    change prodFactors (fun i => (factors rd i).toFactor) u = Device.obs X A wEnv x 0 ⟨D,F⟩
    unfold rd
    rw [hsg, hsgn, heq, Station.screen_obs (T := ⟨D,F⟩) hut, Device.ratioW]
    simp only [pow_zero, one_mul]
    ring

end Graph
end CriticalCounting.Ising.Spine.Bundle
