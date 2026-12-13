import CriticalCounting.Ising.SpineRealization
import CriticalCounting.Ising.SpineStack

/-!
# Propagating the actual installed child IDs into the parent stage

The micro selection is by occurrence at a unique half-open launch interval.
We identify it with the ordinal of the strict-prefix schedule before
integrating. In particular, no assumption of distinct entry labels, equal
lengths, or independent sibling *acceptance after averaging* is needed.

Integration notes (review). Scope (review 2026-12-13). This module is pointwise algebra on one packed micro word of the canonical port model, at a fixed main word q and a fixed child-ID vector k : Fin (arity s) → ι. No law, integral or expectation appears. Scan (generic). Under unique launches (hu) and candidate membership of the picked IDs (hm), `select_packed` shows that Bundle.select on Micro.pack q (Micro.install (Micro.select a) k) returns pick j (label of the selected station) (k j) for every occurrence ordinal j. IDs are read by station index, so repeated labels are harmless. `unpack_packed` adds the aligned-site premise hx and returns the parsed forest F (pinned by parse … = some F) with Unmasked, batches F = rs and parts F = the picked IDs. Graph. `label` (Den q ≠ 0) identifies the selected station's label for ordinal j with Stack.parent's launch (Stack.locations q j).1. `packed` (Catalogue, Den q ≠ 0, childMass P R k ≠ 0) discharges hu by Micro.physical_unique, hx by Emit.supported and hm by Catalogue's support clause. `point` (with injective rank) proves signal X A wEnv (x,D) (unpackTree (pack q (install idx k))) = rootGate q D · ∏_j signal ((Loc q j).1, D ∪ (Loc q j).2) (pick j (Loc q j).1 (k j)) for every D. Its right-hand side is definitionally Stack.payoff with the k-dependent profile f j v D' := signal (v,D') (pick j v (k j)). Closed: the pointwise core of SpineStack open item (a), the hybrid-moment side of the law-side identity. Also closed: the composition of Siblings.tree_product with the packed micro word, the Emit/Micro support lemmas and the parent schedule, recorded as not stated in SpineSiblings and SpineAssemble. Not closed. (1) No pool-induced profile g j v D := Σ_ι P.prob j v ι · signal (v,D) (pick j v ι) is defined, and its UnitBound is not proved. (2) Σ_k childMass P R k · (point) = payoff with g (Fintype.prod_univ_sum plus `label` for the pool's site argument) is not stated. (3) Bundle.treeValue's linearity in the exterior O (Read t = Σ_e O.π e · O.outside e · signal (x, O.blocked e) t) is not stated. Nor is its composition with Bundle.moment_expansion and Stack.active into (Σ_{n<NP} momentAt n)/(Σ_{n<NP} rowIntegral n) = Σ_e O.π e · O.outside e · Stack.atEntry (Stack.parent s) g x (O.blocked e) on live rows, with the dead-row case. That identity is the 'Mix' step. It looks mechanical but is open. Catalogue (pool support with positive retained law) remains a premise. In a recursion it must be derived at each level from the children's compressed outputs. This module does not touch Pool.Swap/Pool.Hybrid, parent-row swaps, shape induction, padding or the floor γ. The Pool.Hybrid premise of SpineLayer.canonical_query / SpineCertified.stored_query is still unconstructed and still satisfiable by R = 0, est = mean. 'Into the parent stage' in the title means the payoff integrand of Stack.parent, not a Stage-level identity. Classical decidability is proof scaffolding only. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-install (sha256 457a25d6...); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Install
open AncestorMask WeightedMultigraph Retain Device Siblings Bundle Station
open Post Proposal PortEvents WalkNorm PathMarks Stack

variable {V E ι σ : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {n : ℕ} {ξ : ℝ}

section Scan

variable [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
variable (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (s : PlaneShape) (site : σ → Site V)
    (pick : Fin (arity s) → V → ι → Retain.Tree E)
    (q : Fin (n+1) → σ) (k : Fin (arity s) → ι)

local notation "a" => fun i => site (q i)
local notation "l" => Micro.select (m := arity s) a
local notation "u" => Micro.pack q (Micro.install l k)
local notation "cls" => (fun j => pick j (Site.label (site (q (l j)))) (k j))

/-- The graph decoder recovers precisely the selected IDs, in occurrence order. -/
theorem select_packed
    (hu : ∀ j : Fin (arity s), ∃! i, Bundle.active site q j i)
    (hm : ∀ j, cls j ∈ candidates H ord W (site (q (l j))).label (topAt s j.val)) :
    Bundle.select s site pick u = cls := by
  have hmain : Bundle.mains (arity s) u = q := Micro.mains_pack q (Micro.install l k)
  have hid (j : Fin (arity s)) :
      (u (finProdFinEquiv (l j,j.succ))).2 = some (k j) := by
    change (Micro.pack q (Micro.install l k) (Micro.atPos (l j) j.succ)).2 = _
    rw [Micro.pack_extra]
    exact Micro.install_here l k j
  have hp : Supported (fun _ _ => True) H ord W s site pick u := by
    intro i j hi
    rw [hmain] at hi
    have he : i = l j := (Micro.select_iff (m := arity s) a hu i j).mp hi
    subst i
    rw [hmain]
    exact ⟨k j,hid j,hm j,trivial⟩
  have hq : ∀ j : Fin (arity s), ∃! i, Bundle.active site (Bundle.mains (arity s) u) j i := by
    rw [hmain]
    exact hu
  funext j
  obtain ⟨b,hb,hp',_⟩ := select_ids s site pick u hq hp j (l j)
    (by rw [hmain]; exact (Micro.select_iff (m := arity s) a hu _ j).mpr rfl)
  rw [hmain] at hp'
  have he : b = k j := Option.some.inj (hb.symm.trans (hid j))
  rw [he] at hp'
  exact hp'.symm

theorem unpack_packed (vs : List V) (rs : List ℕ)
    (hl : vs.length = rs.length) (hs : rs.sum = arity s)
    (hx : sites 0 1 s 0 vs rs = List.ofFn fun i : Fin n => site (q i.castSucc))
    (hu : ∀ j : Fin (arity s), ∃! i, Bundle.active site q j i)
    (hm : ∀ j, cls j ∈ candidates H ord W (site (q (l j))).label (topAt s j.val)) :
    ∃ F, Unmasked ord H W vs F ∧ batches F = rs ∧ parts F = List.ofFn cls ∧
      parse rs (List.ofFn (Bundle.select s site pick u)) = some F := by
  have he : Eligible H ord W s 0 s vs rs (List.ofFn cls) := by
    intro j T hj v hv
    rw [List.getElem?_ofFn] at hj
    split at hj
    · rename_i hj'
      obtain rfl := Option.some.inj hj
      rw [hx, Nat.zero_add] at hv
      obtain ⟨i,hact,rfl⟩ := (offers_at site q ⟨j,hj'⟩ v).mp hv
      have hi : i = l ⟨j,hj'⟩ := (Micro.select_iff (m := arity s) a hu i ⟨j,hj'⟩).mp hact
      rw [hi]
      exact hm ⟨j,hj'⟩
    · contradiction
  obtain ⟨F,hF,_,hb,hp⟩ := assemble s 0 s vs rs (List.ofFn cls) hl hs List.length_ofFn he
  refine ⟨F,hF,hb,hp,?_⟩
  rw [select_packed H ord W s site pick q k hu hm, ← hp, ← hb]
  exact parse_inverse hF

end Scan
section Graph

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  [Fintype ι] [DecidableEq ι] (P : Micro.Pool (arity s) (V × Fin Δ) ι)
  (pick : Fin (arity s) → (V × Fin Δ) → ι → Retain.Tree (XEdge V E Δ))

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Port" => V × Fin Δ
local notation "Den" => density G pf ps U x rank hΔ hinj s B z S hv
local notation "Gate" => Emit.readSite G pf ps x 0 1 s
local notation "Cat" => Catalogue (ξ := ξ) G pf ps U rank s B z P pick
local notation "Loc" => Stack.locations G pf ps x s B

variable (q : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B) (k : Fin (arity s) → ι)

local notation "R" => Micro.rowSites G pf ps x s B 0 n q
local notation "idx" => Micro.select (m := arity s) R
local notation "ids" => (fun j => pick j (Site.label (R (idx j))) (k j))
local notation "T" => unpackTree (B := B) G pf ps x s pick
    (Micro.pack q (Micro.install idx k))
local notation "vs" => Physical.ports G pf ps (Lift.letters q)
local notation "rs" => counts (Lift.marks q)

/-- Identify the active station label with the launch extracted from the
parent's ordered strict-prefix list. No data from the random child is used. -/
theorem label (hq : Den q ≠ 0) (j : Fin (arity s)) :
    (R (idx j)).label = (Loc q j).1 := by
  obtain ⟨hw,ha⟩ := mul_ne_zero_iff.mp hq
  have hu := Micro.physical_unique G pf ps U x rank hΔ hinj s B z S hv 0 n q hw ha
  have hact := (Micro.select_iff R hu (idx j) j).mpr rfl
  have hvv := (offers_at Gate q j (R (idx j)).label).mpr ⟨idx j,hact,rfl⟩
  have hh := (Emit.supported G pf ps U x rank hΔ hinj s z S hv q hw ha 0 1).2
  change Offers (Emit.localSites G pf ps x 0 1 s q) j.val (R (idx j)).label at hvv
  rw [← hh] at hvv
  have hfirst (i : ℕ) (D : Finset Port) (xs : List Port) (cs : List ℕ) (t : ℕ) (v : Port)
      (ho : Offers (sites 0 1 s i xs cs) (i+t) v) :
      ∃ D', (schedule D xs cs)[t]? = some (v,D') := by
    induction xs generalizing i D cs t with
    | nil => simp [sites,Offers] at ho
    | cons y ys ih =>
      cases cs with
      | nil => simp [sites,Offers] at ho
      | cons r rem =>
        rw [sites, offers_cons] at ho
        rw [schedule]
        rcases ho with ⟨rfl,_,ht⟩ | h
        · have lt : t < r := Nat.lt_of_add_lt_add_left ht
          rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, if_pos lt]
          exact ⟨D, rfl⟩
        · have le : r ≤ t := by
            by_contra! hlt
            exact no_early 0 1 s ys rem (i+r) (i+t) v (by omega) h
          rw [List.getElem?_append_right (by simpa using le), List.length_replicate]
          exact ih (i+r) (insert y D) rem (t-r) (by rw [show i+r+(t-r) = i+t by omega]; exact h)
  obtain ⟨D',he⟩ := hfirst 0 {x} vs rs j.val _ (by rw [zero_add]; exact hvv)
  rw [Stack.locations, Stack.event, he]
  rfl

theorem packed (hc : Cat) (hq : Den q ≠ 0) (hk : Micro.childMass P R k ≠ 0) :
    Unmasked A X U vs T.2 ∧ batches T.2 = rs ∧ parts T.2 = List.ofFn ids := by
  classical
  obtain ⟨hw,ha⟩ := mul_ne_zero_iff.mp hq
  have hu := Micro.physical_unique G pf ps U x rank hΔ hinj s B z S hv 0 n q hw ha
  have hm (j : Fin (arity s)) :
      ids j ∈ candidates X A U (R (idx j)).label (topAt s j.val) := by
    have hp : 0 < table z s (R (idx j)).label j.val :=
      Micro.physical_active_table G pf ps U x hΔ hinj s B z S hv 0 n q hw (idx j) j
        ((Micro.select_iff R hu _ j).mpr rfl)
    rw [table_top z s _ _ j.isLt] at hp
    exact ((hc j _ hp).2 (k j) (prod_ne_zero_iff.mp hk j (mem_univ _))).1
  obtain ⟨hl,hs⟩ := Stack.accepted G pf ps U x rank hΔ hinj s B z S hv q hq
  have hx := (Emit.supported G pf ps U x rank hΔ hinj s z S hv q hw ha 0 1).2
  obtain ⟨F,hF,hb,hp,he⟩ :=
    unpack_packed X A U s Gate pick q k vs rs hl.symm hs hx hu hm
  have hmain : Bundle.mains (arity s) (Micro.pack q (Micro.install idx k)) = q :=
    Micro.mains_pack q (Micro.install idx k)
  have heq : T.2 = F := by
    unfold unpackTree
    dsimp only
    rw [hmain]
    exact congrArg (fun t : Option (CycleForest (XEdge V E Δ)) => t.getD .nil) he
  rw [heq]
  exact ⟨hF,hb,hp⟩

/-- The signed parent readout on the actual packed draw, including the
arbitrary exterior obstacle and strict prefix for each occurrence. -/
theorem point (hr : Function.Injective rank) (hc : Cat)
    (hq : Den q ≠ 0) (hk : Micro.childMass P R k ≠ 0) (D : Finset Port) :
    signal X A wEnv (x,D) T =
      rootGate G pf ps x s B q D * ∏ j, signal X A wEnv
        ((Loc q j).1, D ∪ (Loc q j).2) (pick j (Loc q j).1 (k j)) := by
  classical
  obtain ⟨hF,hb,hp⟩ := packed G pf ps U x rank hΔ hinj s B z S hv P pick q k hc hq hk
  have hmain : Bundle.mains (arity s) (Micro.pack q (Micro.install idx k)) = q :=
    Micro.mains_pack q (Micro.install idx k)
  have ht : T.1 = Polymer.edges (Polymer.decoded (Lift.letters q)) := by
    unfold unpackTree
    dsimp only
    rw [hmain]
  obtain ⟨hl,hs⟩ := Stack.accepted G pf ps U x rank hΔ hinj s B z S hv q hq
  have ha := right_ne_zero_of_mul hq
  change prodFactors (fun i => (Lift.gates
    (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).toFactor)
      (Lift.zip (Lift.letters q) (Lift.marks q)) ≠ 0 at ha
  rw [Lift.gates_zip] at ha
  obtain ⟨_,ho,_,he⟩ := root_word G pf ps U x rank hΔ hinj hr (Lift.letters q)
    (right_ne_zero_of_mul ha)
  have hh : A x T.1 = vs := by rw [ht,ho]
  have hw : (X).IsOrientation A := Polymer.admissible G pf ps rank
    (G.degree_expand_le pf ps hinj) (expand_isLoopless_of_inj G pf ps hinj) hr
  rw [tree_product (W := U) X A wEnv hw x T (by rw [hh]; exact hF) D, hh, ht, hb, hp,
    event_list x D _ _ _ hl hs, evaluate_ofFn, rootGate, he]
  refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
  refine prod_congr rfl fun j _ => ?_
  exact congrArg (fun v => signal X A wEnv ((Loc q j).1, D ∪ (Loc q j).2)
    (pick j v (k j))) (label G pf ps U x rank hΔ hinj s B z S hv q hq j)

end Graph

end CriticalCounting.Ising.Spine.Install
