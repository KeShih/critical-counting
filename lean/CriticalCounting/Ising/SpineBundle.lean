import CriticalCounting.Ising.SpineJoint
import CriticalCounting.Ising.SpinePhysical
import CriticalCounting.Ising.SpineSignedRow

/-!
# Pairwise tests for micro-slot payloads

A slot carries a local symbol and at most one index. Row sets and products
of signs are *outputs* of a fixed reader, not part of the alphabet. Ordered
pairs include the diagonal, so a violation inside a single decoded descendant
is tested even when there is no external occurrence of either endpoint.

Integration notes (review). Scope (review 2026-12-13). mask_product and signed_product are unconditional. For any per-slot packet reader, the N² ordered pair tests (diagonal included, each a PairFactor of slot-arity ≤ 2 that compares the complete row sets of two packets) times the N unary sign factors equal 1[Safe(collected rows)] times the product of the packet signs. mask_product generalizes AncestorMask.prod_eq_indicator from Option-row to Finset-row readers. For the (n+1)·(m+1) layout in which the entry shares the first main slot, packets and signs assume Decoded: micro registers copy the main, each child index has a unique active occurrence, and the active micro index looks up C j. Under that assumption the collected rows are the entry, the main-site stamps, and ⋃ (C j).rows, and the signs factor as main times children. signed_exact identifies the pair-factor product with ∏ sg(mains) · screen(SignedRow.packet ord s x vs F) · F.weight(t/w), the screen·weight part of SignedRow.term. It is a pointwise integrand identity, and its weight-bearing hypotheses are hc (the selected packet list is exactly `children ord hw 1 vs F`, i.e. whole-subtree child packets with inherited preorder offsets and sign ratioW, for an unmasked F) and hz (the main sites are sites 0 1 s 0 vs (batches F)). These encode the decoding claim of IsingSpine §3 and are assumed, not derived. Decoded itself is trivially satisfiable: lookup is an arbitrary table, not tied to Reps or chain support. Decoded.unique is redundant given hz, via active_unique, batches_sum and batches_length. s = erase F is not required. σ, site, sg and lookup are free. No Lift/Physical chain with micro-slots is built, and the root-cycle signs are not instantiated. compile, liftMain and labels_eq are unused glue for SpineJoint's Tests. alphabet is only the cardinality identity card(Lift.Symbol (Option XDart) m B × Option ι) = Physical.size·(|ι|+1). It is not linked to signed_exact, and it excludes the reader table, whose packets hold whole-subtree row sets. Open items: SpineAssemble (from a supported decoded configuration, construct F with Unmasked, hc and hz, with lookup given by per-shape child representatives); the law side (chain law = paid × compressed child laws, and summation to SignedRow.suffix/signedIntegral); instantiating T, D := compile and E in SpineJoint; and the Pool.Hybrid witnesses that SpineLayer.canonical_query needs, which SpineBuilder's review records as unconstructed. This project has no cost model, so nothing here is a runtime or size statement.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-bundle (sha256 4eddf9ba...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Bundle
open AncestorMask WeightedMultigraph Retain Station PortEvents

structure Packet (V : Type) where
  rows : Finset (Row V)
  sign : ℝ
  bound : |sign| ≤ 1

variable {N K m n : ℕ} {σ V E ι : Type} [DecidableEq V]

def idle (V : Type) : Packet V := ⟨∅, 1, by simp⟩

/-- Each ordered comparison is over the complete row sets of two packets. -/
def Allows (A B : Finset (Row V)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a.lo ≤ b.owner → b.owner < a.hi → a.label ≠ b.label

open Classical in
def bit (A B : Finset (Row V)) : ℝ := if Allows A B then 1 else 0

theorem bit_bound (A B : Finset (Row V)) : |bit A B| ≤ 1 := by
  unfold bit
  split <;> simp

variable (read : Fin N → σ → Packet V)

def collected (x : Fin N → σ) : Finset (Row V) := univ.biUnion fun i => (read i (x i)).rows

theorem mem_collected {x : Fin N → σ} {a : Row V} :
    a ∈ collected read x ↔ ∃ i, a ∈ (read i (x i)).rows := by
  simp only [collected, mem_biUnion, mem_univ, true_and]

def test (ij : Fin (N*N)) : PairFactor N σ :=
  let i := (finProdFinEquiv.symm ij : Fin N × Fin N).1
  let j := (finProdFinEquiv.symm ij : Fin N × Fin N).2
  ⟨i, j, fun a b => bit (read i a).rows (read j b).rows, fun _ _ => bit_bound _ _⟩

theorem mask_product (x : Fin N → σ) [Decidable (Safe (collected read x))] :
    prodFactors (fun ij => (test read ij).toFactor) x =
      if Safe (collected read x) then 1 else 0 := by
  split_ifs with hs
  · refine prod_eq_one fun ij _ => ?_
    let i := (finProdFinEquiv.symm ij : Fin N × Fin N).1
    let j := (finProdFinEquiv.symm ij : Fin N × Fin N).2
    change bit (read i (x i)).rows (read j (x j)).rows = 1
    unfold bit
    exact if_pos fun a ha b hb => hs a ((mem_collected read).mpr ⟨i, ha⟩)
      b ((mem_collected read).mpr ⟨j, hb⟩)
  · unfold Safe at hs
    push Not at hs
    obtain ⟨a, ha, b, hb, hlo, hhi, he⟩ := hs
    obtain ⟨i, hi⟩ := (mem_collected read).mp ha
    obtain ⟨j, hj⟩ := (mem_collected read).mp hb
    have hn : ¬ Allows (read i (x i)).rows (read j (x j)).rows :=
      fun h => h a hi b hj hlo hhi he
    refine prod_eq_zero (mem_univ (finProdFinEquiv (i, j))) ?_
    simp [test, PairFactor.toFactor, bit, hn]

def unary (i : Fin N) : PairFactor N σ :=
  ⟨i, i, fun u _ => (read i u).sign, fun u _ => (read i u).bound⟩

def factors : Fin (N*N+N) → PairFactor N σ :=
  Fin.append (test read) (unary read)

theorem signed_product (x : Fin N → σ) [Decidable (Safe (collected read x))] :
    prodFactors (fun i => (factors read i).toFactor) x =
      (if Safe (collected read x) then 1 else 0) * ∏ i, (read i (x i)).sign := by
  rw [← mask_product read x]
  unfold prodFactors factors
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

def compile (accept : Fin K → PairFactor N σ)
    (ha : ∀ i y, 0 ≤ (accept i).toFactor.φ y) : Positive.Tests N K (N*N+N) σ V where
  accept i := (accept i).toFactor
  signed i := (factors read i).toFactor
  nonneg := ha
  emit i a := (read i a).rows.image Row.label

theorem labels_eq (accept : Fin K → PairFactor N σ)
    (ha : ∀ i y, 0 ≤ (accept i).toFactor.φ y) (x : Fin N → σ) :
    Positive.labels (compile read accept ha) x = (collected read x).image Row.label := by
  ext v
  simp only [Positive.labels, compile, mem_biUnion, mem_univ, true_and, mem_image, mem_collected]
  constructor
  · rintro ⟨i,a,h,rfl⟩
    exact ⟨a, ⟨i,h⟩, rfl⟩
  · rintro ⟨a,⟨i,h⟩,rfl⟩
    exact ⟨i,a,h,rfl⟩

/-- Index zero in each consecutive block is the main. -/
def firstSlot (m : ℕ) (i : Fin N) : Fin (N*(m+1)) := finProdFinEquiv (i,0)

def mains (m : ℕ) (u : Fin (N*(m+1)) → σ × Option ι) : Fin N → σ :=
  fun i => (u (firstSlot m i)).1

def liftMain (m : ℕ) (ι : Type) (f : PairFactor N σ) : PairFactor (N*(m+1)) (σ × Option ι) :=
  ⟨firstSlot m f.a, firstSlot m f.b, fun a b => f.φ a.1 b.1, fun a b => f.abs_le a.1 b.1⟩

theorem lift_value (accept : Fin K → PairFactor N σ)
    (u : Fin (N*(m+1)) → σ × Option ι) :
    prodFactors (fun i => (liftMain m ι (accept i)).toFactor) u =
      prodFactors (fun i => (accept i).toFactor) (mains m u) := rfl

theorem lift_nonneg (m : ℕ) (ι : Type) (accept : Fin K → PairFactor N σ)
    (ha : ∀ i y, 0 ≤ (accept i).toFactor.φ y)
    (i : Fin K) (u : Fin (N*(m+1)) → σ × Option ι) :
    0 ≤ (liftMain m ι (accept i)).toFactor.φ u := ha i (mains m u)

/-- No simultaneous array of sibling outcomes is in the stochastic symbol. -/
theorem alphabet [Fintype V] [Fintype E] [DecidableEq E] [Fintype ι] (Δ m B : ℕ) :
    Fintype.card (Lift.Symbol (Option (Proposal.XDart V E Δ)) m B × Option ι) =
      Physical.size V E Δ m B * (Fintype.card ι + 1) := by
  rw [Fintype.card_prod, Physical.letter_card, Fintype.card_option]

/-- Compress the root entry into the first main, including in the n=0 case.
The terminal return contributes a sign but does not emit its head again. -/
def main (entry : Row V) (site : σ → Site V) (sg : σ → ℝ) (hs : ∀ u, |sg u| ≤ 1)
    (i : Fin (n+1)) (u : σ) : Packet V where
  rows := (if i.val = 0 then {entry} else ∅) ∪
    (if i.val < n then {stamp (site u)} else ∅)
  sign := sg u
  bound := hs u

/-- Half-open launches are by child occurrence, not by vertex label. -/
def micro (site : σ → Site V) (lookup : Fin m → V → ι → Packet V)
    (i : Fin (n+1)) (j : Fin m) (u : σ × Option ι) : Packet V :=
  let a := site u.1
  if i.val < n ∧ a.first ≤ j.val ∧ j.val < a.first + a.count then
    match u.2 with
    | none => idle V
    | some k => lookup j a.label k
  else idle V

def slotReader (entry : Row V) (site : σ → Site V) (sg : σ → ℝ) (hs : ∀ u, |sg u| ≤ 1)
    (lookup : Fin m → V → ι → Packet V)
    (k : Fin ((n+1)*(m+1))) (u : σ × Option ι) : Packet V :=
  let ij := (finProdFinEquiv.symm k : Fin (n+1) × Fin (m+1))
  Fin.cases (motive := fun _ => Packet V) (main entry site sg hs ij.1 u.1) (fun j => micro site lookup ij.1 j u) ij.2

theorem reader_first (entry : Row V) (site : σ → Site V) (sg : σ → ℝ) (hs : ∀ u, |sg u| ≤ 1)
    (lookup : Fin m → V → ι → Packet V) (i : Fin (n+1)) (u : σ × Option ι) :
    slotReader entry site sg hs lookup (firstSlot m i) u = main entry site sg hs i u.1 := by
  simp [slotReader, firstSlot]

theorem reader_next (entry : Row V) (site : σ → Site V) (sg : σ → ℝ) (hs : ∀ u, |sg u| ≤ 1)
    (lookup : Fin m → V → ι → Packet V) (i : Fin (n+1)) (j : Fin m) (u : σ × Option ι) :
    slotReader entry site sg hs lookup (finProdFinEquiv (i,j.succ)) u =
      micro site lookup i j u := by
  simp [slotReader]

/-- The position is retained, even if two stations use the same vertex. -/
def atIndex (xs : List (Site V)) (j r : ℕ) : Prop :=
  ∃ a, xs[r]? = some a ∧ a.first ≤ j ∧ j < a.first + a.count

theorem index_unique (p c : ℕ) (s : PlaneShape) (i : ℕ)
    (vs : List V) (rs : List ℕ) (hl : vs.length = rs.length)
    (j : ℕ) (hlo : i ≤ j) (hhi : j < i + rs.sum) :
    ∃! r : ℕ, atIndex (sites p c s i vs rs) j r := by
  induction vs generalizing i rs with
  | nil =>
    have : rs = [] := List.length_eq_zero_iff.mp hl.symm
    subst rs
    simp at hhi
    omega
  | cons v vs ih =>
    cases rs with
    | nil => simp at hl
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.sum_cons] at hhi
      rw [sites]
      by_cases hj : j < i + r
      · refine ⟨0, ⟨_, rfl, hlo, hj⟩, ?_⟩
        rintro (_|k) ⟨a,ha,h₁,h₂⟩
        · rfl
        · simp only [List.getElem?_cons_succ] at ha
          exact (no_early p c s vs rs (i+r) j a.label hj
            ⟨a,List.mem_of_getElem? ha,rfl,h₁,h₂⟩).elim
      · obtain ⟨k,⟨a,ha,h₁,h₂⟩,hu⟩ := ih (i+r) rs hl (by omega) (by omega)
        refine ⟨k+1, ⟨a, by simpa using ha, h₁, h₂⟩, ?_⟩
        rintro (_|l) ⟨b,hb,h₃,h₄⟩
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst b
          exact (hj h₄).elim
        · exact congrArg Nat.succ (hu l ⟨b, by simpa using hb, h₃, h₄⟩)

def active (site : σ → Site V) (u : Fin (n+1) → σ) (j : Fin m) (i : Fin (n+1)) : Prop :=
  i.val < n ∧ (site (u i)).first ≤ j.val ∧ j.val < (site (u i)).first + (site (u i)).count

theorem active_unique (site : σ → Site V) (u : Fin (n+1) → σ)
    (p c : ℕ) (s : PlaneShape) (vs : List V) (rs : List ℕ)
    (hl : vs.length = rs.length) (ht : rs.sum = m)
    (hx : sites p c s 0 vs rs = List.ofFn fun i : Fin n => site (u i.castSucc))
    (j : Fin m) : ∃! i, active site u j i := by
  have h := index_unique p c s 0 vs rs hl j.val (Nat.zero_le _) (by omega)
  rw [hx] at h
  obtain ⟨r,⟨a,ha,h₁,h₂⟩,hu⟩ := h
  rw [List.getElem?_ofFn] at ha
  split at ha
  · rename_i hr
    have he := Option.some.inj ha
    subst a
    refine ⟨(⟨r,by omega⟩ : Fin (n+1)), ⟨hr,h₁,h₂⟩, ?_⟩
    intro l h
    apply Fin.ext
    exact hu l.val ⟨site (u l), by rw [List.getElem?_ofFn, dif_pos h.1]; rfl, h.2⟩
  · contradiction

/-- The Markov-chain support proof supplies these register-copy equations.
The second clause retains the child ID, not just a marginal over launch sites. -/
structure Decoded (site : σ → Site V) (lookup : Fin m → V → ι → Packet V)
    (u : Fin ((n+1)*(m+1)) → σ × Option ι) (C : Fin m → Packet V) : Prop where
  copy : ∀ i : Fin (n+1), ∀ j : Fin m,
    (u (finProdFinEquiv (i,j.succ))).1 = mains m u i
  unique : ∀ j : Fin m, ∃! i, active site (mains m u) j i
  payload : ∀ i j, active site (mains m u) j i →
    ∃ k, (u (finProdFinEquiv (i,j.succ))).2 = some k ∧ lookup j (site (mains m u i)).label k = C j

section Evaluation

variable {site : σ → Site V} {lookup : Fin m → V → ι → Packet V}
  {u : Fin ((n+1)*(m+1)) → σ × Option ι} {C : Fin m → Packet V}
  (hd : Decoded site lookup u C)
  (entry : Row V) (sg : σ → ℝ) (hs : ∀ a, |sg a| ≤ 1)

include hd in
theorem micro_active (i : Fin (n+1)) (j : Fin m) (h : active site (mains m u) j i) :
    micro site lookup i j (u (finProdFinEquiv (i,j.succ))) = C j := by
  obtain ⟨k,hk,he⟩ := hd.payload i j h
  unfold active at h
  simp only [micro, hd.copy i j, if_pos h, hk, he]

include hd in
theorem micro_idle (i : Fin (n+1)) (j : Fin m) (h : ¬ active site (mains m u) j i) :
    micro site lookup i j (u (finProdFinEquiv (i,j.succ))) = idle V := by
  unfold active at h
  simp only [micro, hd.copy i j, if_neg h]

include hd in
theorem signs :
    (∏ k, (slotReader entry site sg hs lookup k (u k)).sign) =
      (∏ i, sg (mains m u i)) * ∏ j, (C j).sign := by
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ _), Fintype.prod_prod_type]
  calc
    _ = (∏ i, sg (mains m u i)) * ∏ i : Fin (n+1), ∏ j : Fin m,
          (micro site lookup i j (u (finProdFinEquiv (i,j.succ)))).sign := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
      congr 1
      · exact congrArg Packet.sign
          (reader_first entry site sg hs lookup i (u (firstSlot m i)))
      · refine prod_congr rfl fun j _ => ?_
        rw [reader_next]
    _ = _ := by
      congr 1
      rw [prod_comm]
      refine prod_congr rfl fun j _ => ?_
      obtain ⟨i,hi,hu⟩ := hd.unique j
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · rw [micro_active hd i j hi]
      · intro l _ hne
        rw [micro_idle hd l j (fun hl => hne (hu l hl))]
        rfl

theorem main_rows (z : Fin (n+1) → σ) (a : Row V) :
    (∃ i, a ∈ (main entry site sg hs i (z i)).rows) ↔
      a ∈ insert entry (tags (List.ofFn fun i : Fin n => site (z i.castSucc))) := by
  rw [mem_insert, tags, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, h⟩
    rw [main, mem_union] at h
    rcases h with he | ht
    · split at he
      · exact Or.inl (mem_singleton.mp he)
      · simp at he
    · split at ht
      · rename_i hi
        exact Or.inr ⟨site (z i), List.mem_ofFn.mpr ⟨⟨i.val,hi⟩, rfl⟩,
          (mem_singleton.mp ht).symm⟩
      · simp at ht
  · rintro (rfl | ⟨q,hq,rfl⟩)
    · exact ⟨0, by simp [main]⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨i.castSucc, mem_union.mpr (Or.inr (by simp [i.isLt]))⟩

include hd in
theorem packets :
    collected (slotReader entry site sg hs lookup) u =
      insert entry (tags (List.ofFn fun i : Fin n => site (mains m u i.castSucc))) ∪
        univ.biUnion (fun j => (C j).rows) := by
  ext a
  rw [mem_collected, mem_union, ← main_rows (site := site) entry sg hs (mains m u) a, mem_biUnion]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ _).surjective k
    cases t using Fin.cases with
    | zero =>
      change a ∈ (slotReader entry site sg hs lookup (firstSlot m i) (u (firstSlot m i))).rows at hk
      rw [reader_first] at hk
      exact Or.inl ⟨i,hk⟩
    | succ j =>
      rw [reader_next] at hk
      by_cases h : active site (mains m u) j i
      · rw [micro_active hd i j h] at hk
        exact Or.inr ⟨j,mem_univ _,hk⟩
      · rw [micro_idle hd i j h] at hk
        exact (notMem_empty _ hk).elim
  · rintro (⟨i,hi⟩|⟨j,_,hj⟩)
    · refine ⟨firstSlot m i, ?_⟩
      rw [reader_first]
      exact hi
    · obtain ⟨i,hi,_⟩ := hd.unique j
      exact ⟨finProdFinEquiv (i,j.succ), by rw [reader_next, micro_active hd i j hi]; exact hj⟩

end Evaluation

section Forest
variable [Fintype V] [Fintype E] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {w : E → ℝ}

/-- The fixed lookup for a decoded child stores that child's complete emitted
packet, including its descendants' rows with the inherited offset. -/
def child (ord : V → Finset E → List V) (hw : ∀ f, |H.t f| ≤ w f)
    (p : ℕ) (v : V) (D : Finset E) (K : CycleForest E) : Packet V where
  rows := tags (Station.entry v p (PlaneShape.erase K) ::
    (Station.sites p (p+1) (PlaneShape.erase K) 0 (ord v D) (batches K) ++
       below ord (p+1) (ord v D) K))
  sign := Device.ratioW H w ⟨D,K⟩
  bound := Device.abs_ratioW_le H hw ⟨D,K⟩

def children (ord : V → Finset E → List V) (hw : ∀ f, |H.t f| ≤ w f) :
    ℕ → List V → CycleForest E → List (Packet V)
  | p, _ :: vs, .skip F => children ord hw p vs F
  | p, v :: vs, .cons D K F =>
    child ord hw p v D K :: children ord hw (p+1+K.size) (v :: vs) F
  | _, _, _ => []

theorem child_properties (hw : ∀ f, |H.t f| ≤ w f) {vs : List V} {F : CycleForest E}
    (hu : Unmasked ord H W vs F) (p : ℕ) :
    (children ord hw p vs F).length = arity (PlaneShape.erase F) ∧
    ((children ord hw p vs F).map Packet.sign).prod = F.weight (fun e => H.t e / w e) ∧
    ∀ a, a ∈ tags (below ord p vs F) ↔ ∃ c ∈ children ord hw p vs F, a ∈ c.rows := by
  induction F generalizing p vs with
  | nil =>
    cases vs <;> simp [children, PlaneShape.erase, arity, CycleForest.weight, below, tags]
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      simpa only [children, PlaneShape.erase, CycleForest.weight, below] using ih hu p
  | cons D K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      obtain ⟨hl,hs,hr⟩ := ih hu.2.2 (p+1+K.size)
      rw [children, List.length_cons, hl, PlaneShape.erase, arity,
        List.map_cons, List.prod_cons, hs, CycleForest.weight, below, tags_append]
      refine ⟨rfl, rfl, ?_⟩
      intro a
      rw [mem_union, hr]
      constructor
      · rintro (h|⟨c,hc,h⟩)
        · exact ⟨_, List.mem_cons_self, h⟩
        · exact ⟨c, List.mem_cons_of_mem _ hc, h⟩
      · rintro ⟨c,hc,h⟩
        rcases List.mem_cons.mp hc with rfl|hc
        · exact Or.inl h
        · exact Or.inr ⟨c,hc,h⟩

theorem children_eq (hw : ∀ f, |H.t f| ≤ w f) {vs : List V} {F : CycleForest E}
    (hu : Unmasked ord H W vs F) (p : ℕ) (C : Fin m → Packet V)
    (hc : List.ofFn C = children ord hw p vs F) :
    (∏ j, (C j).sign) = F.weight (fun e => H.t e / w e) ∧
    univ.biUnion (fun j => (C j).rows) = tags (below ord p vs F) := by
  obtain ⟨_,hs,hr⟩ := child_properties hw hu p
  rw [← hc, List.map_ofFn, Fin.prod_ofFn] at hs
  refine ⟨hs, ?_⟩
  ext a
  rw [mem_biUnion, hr, ← hc]
  constructor
  · rintro ⟨j,_,hj⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨j,mem_univ _,h⟩

/-- A decoded path has precisely the full forest ratio times the original
mask. This statement builds unary and pair factors only; no whole-row factor. -/
theorem signed_exact (hw : ∀ f, |H.t f| ≤ w f) {vs : List V} {F : CycleForest E}
    (hu : Unmasked ord H W vs F) (s : PlaneShape) (x : V)
    (site : σ → Site V) (sg : σ → ℝ) (hs : ∀ a, |sg a| ≤ 1)
    (lookup : Fin m → V → ι → Packet V) (u : Fin ((n+1)*(m+1)) → σ × Option ι)
    (C : Fin m → Packet V) (hd : Decoded site lookup u C)
    (hc : List.ofFn C = children ord hw 1 vs F)
    (hz : sites 0 1 s 0 vs (batches F) = List.ofFn fun i : Fin n => site (mains m u i.castSucc)) :
    prodFactors (fun i => (factors (slotReader (stamp (Station.entry x 0 s)) site sg hs lookup) i).toFactor) u =
      (∏ i, sg (mains m u i)) * screen (SignedRow.packet ord s x vs F) *
        F.weight (fun e => H.t e / w e) := by
  classical
  obtain ⟨hwgt,hrows⟩ := children_eq hw hu 1 C hc
  have he : collected (slotReader (stamp (Station.entry x 0 s)) site sg hs lookup) u =
      emitted Station.reader (SignedRow.packet ord s x vs F).get := by
    rw [packets hd, hrows, ← hz, read_tags, SignedRow.packet, tags_cons, tags_append,
      Finset.insert_union]
  rw [signed_product, signs hd, hwgt, he, screen, prod_eq_indicator]
  ring

end Forest
end CriticalCounting.Ising.Spine.Bundle
