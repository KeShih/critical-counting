import CriticalCounting.Ising.SpineBuilder

/-!
# Postorder accounting with a shared exterior

At a fixed parent word and a fixed ancestor exterior, only the signed
conditional averages for the other children enter the outside *value*.
Their weights do not enter the exterior *law*. The law is pushed by the
launch map once, without conditioning or subtracting.

Integration notes (review). Scope (review 2026-12-13). This module is abstract, one-level postorder bookkeeping for Pool.Hybrid. A Frame is a family of Positive.Exterior rows over entries V with total mass ≤ 1. A Stage is a substochastic local kernel prob with a bounded gate, launch and prior. push builds the exterior seen by child j: its law is π·prob on the launch event (no conditioning, no division), and its signed 'rest' (the outside coordinate times the gate times the current profiles of the other siblings) is kept in the bounded outside coordinate. push_value shows that the same pushed frame evaluates to full on both sides of a replacement of child j when the other siblings are frozen. push_avoid shows that exactAvoid of a pushed row is an exact linear strict-prefix transfer of the parent rows' exactAvoid (positive part only). No error propagation for an approximate oracle ψ is proved. stitch, shift, lift_constant and row_sum are generic Hybrid combinators. cascade and postorder chain hypothesised child Hybrids (one for every frame u; the replacement b may depend on u) with hypothesised per-entry parent Swaps, at a cost of ∑R i + card V steps. This module does NOT construct or reduce the Pool.Hybrid premise hy of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic. Every Swap is a hypothesis, and all hypotheses hold with reflexive Swaps. Frame and Stage are not instantiated from the graph: no lemma links them to X, A, U, capLaw, wEnv, Micro.physical or the retained child laws. No lemma identifies full e Y f with Retain.mean … s p or value e b with est s. Q, J, H, F and γ are not linked to rowIntegral or kept_cap. Only one parent level is treated: there is no recursion over PlaneShape (no identity value u (f i) = full u Y_i f_i, no nesting of the State types). There is no padding lemma to the uniform R of canonical_query, and the count is not compared with devTape. The 'conditionally multiplicative' Stage form is assumed. Siblings.tree_product, cited in the handoff, is in the separately staged SpineSiblings and is not composed here. The signed postorder Hybrid therefore remains open, as in SpineBuilder's review. The exterior state type grows as V×Z×K per push. This project has no cost model. Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-postorder (source sha256 9652a24f…; checked against owner 129f505); rechecked here.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-postorder (sha256 9652a24f...); rechecked here.
-/
noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Post

variable {V J K Z : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype K] [Fintype Z] {N M L r s : ℕ} {ζ γ a b c : ℝ}

abbrev Profile (V : Type) := V → Finset V → ℝ

def UnitBound (f : Profile V) : Prop := ∀ x d, |f x d| ≤ 1

/-- The full exterior has at most unit mass *across* all possible entries.
The signed coordinates are not probabilities. -/
structure Frame (V Z : Type) [Fintype V] [Fintype Z] where
  row : V → Positive.Exterior Z V
  total : (∑ x, ∑ z, (row x).π z) ≤ 1

def value (e : Frame V Z) (f : Profile V) : ℝ :=
  ∑ x, ∑ z, (e.row x).π z * (e.row x).outside z * f x ((e.row x).blocked z)

/-- K is an analysis index of one local parent word, not all subtrees.
The kernel has no dependence on the inherited obstacle set. -/
structure Stage (V J K : Type) [Fintype K] where
  prob : V → K → ℝ
  nn : ∀ x k, 0 ≤ prob x k
  sub : ∀ x, ∑ k, prob x k ≤ 1
  gate : V → K → Finset V → ℝ
  bounded : ∀ x k d, |gate x k d| ≤ 1
  launch : V → K → J → V
  prior : V → K → J → Finset V

variable (e : Frame V Z) (Y : Stage V J K) (j : J) (f : J → Profile V)

abbrev State (V Z K : Type) := V × Z × K

def path (p : State V Z K) : ℝ :=
  (e.row p.1).π p.2.1 * Y.prob p.1 p.2.2

def reach (p : State V Z K) : V := Y.launch p.1 p.2.2 j

def bag (p : State V Z K) : Finset V :=
  (e.row p.1).blocked p.2.1 ∪ Y.prior p.1 p.2.2 j

def edge (p : State V Z K) : ℝ := f j (reach Y j p) (bag e Y j p)

def base (p : State V Z K) : ℝ :=
  (e.row p.1).outside p.2.1 * Y.gate p.1 p.2.2 ((e.row p.1).blocked p.2.1)

def rest (p : State V Z K) : ℝ :=
  base e Y p * ∏ i ∈ univ.erase j, edge e Y i f p

def full : ℝ := ∑ p, path e Y p * base e Y p * ∏ i, edge e Y i f p

def weight (x : V) (p : State V Z K) : ℝ :=
  if reach Y j p = x then path e Y p else 0

theorem path_nn (p : State V Z K) : 0 ≤ path e Y p :=
  mul_nonneg ((e.row p.1).nonneg p.2.1) (Y.nn _ _)

theorem path_sub : (∑ p, path e Y p) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun x _ => ?_) e.total
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  change ∑ k, (e.row x).π z * Y.prob x k ≤ (e.row x).π z
  rw [← mul_sum]
  exact mul_le_of_le_one_right ((e.row x).nonneg z) (Y.sub x)

theorem weight_nn (x : V) (p : State V Z K) : 0 ≤ weight e Y j x p := by
  unfold weight
  split
  · exact path_nn e Y p
  · exact le_rfl

theorem across : (∑ x, ∑ p, weight e Y j x p) ≤ 1 := by
  rw [sum_comm]
  simpa [weight] using path_sub e Y

theorem rest_bound (hf : ∀ i, UnitBound (f i)) (p : State V Z K) :
    |rest e Y j f p| ≤ 1 := by
  unfold rest base
  rw [abs_mul, abs_mul, abs_prod]
  refine mul_le_one₀ (mul_le_one₀ ((e.row p.1).bounded p.2.1) (abs_nonneg _)
    (Y.bounded _ _ _)) (prod_nonneg fun _ _ => abs_nonneg _) ?_
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hf i _ _)

def push (hf : ∀ i, UnitBound (f i)) : Frame V (State V Z K) where
  row x :=
    { π := weight e Y j x
      nonneg := weight_nn e Y j x
      mass := (single_le_sum (s := univ) (f := fun y => ∑ p, weight e Y j y p)
        (fun y _ => sum_nonneg fun p _ => weight_nn e Y j y p) (mem_univ x)).trans (across e Y j)
      outside := rest e Y j f
      bounded := rest_bound e Y j f hf
      blocked := bag e Y j }
  total := across e Y j

/-- Equality for either endpoint of a child replacement: the SAME pushed
exterior works, provided all other siblings remain frozen. -/
theorem push_value (hf : ∀ i, UnitBound (f i)) (g : J → Profile V)
    (h : ∀ i, i ≠ j → f i = g i) :
    value (push e Y j f hf) (g j) = full e Y g := by
  unfold value full
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hu : (∏ i ∈ univ.erase j, edge e Y i f p) =
      ∏ i ∈ univ.erase j, edge e Y i g p := by
    refine prod_congr rfl fun i hi => ?_
    unfold edge
    rw [h i (mem_erase.mp hi).1]
  change ∑ x, weight e Y j x p * rest e Y j f p * g j x (bag e Y j p) = _
  simp only [weight, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [rest, hu, ← prod_erase_mul univ (fun i => edge e Y i g p) (mem_univ j)]
  unfold edge
  ring

theorem stitch (h : Pool.Hybrid N M L r ζ γ a b)
    (h' : Pool.Hybrid N M L s ζ γ b c) :
    Pool.Hybrid N M L (r+s) ζ γ a c := by
  obtain ⟨u,u0,ur,step⟩ := h
  obtain ⟨v,v0,vs,step'⟩ := h'
  let w := fun t : ℕ => if t < r then u t else v (t-r)
  have hl (i : ℕ) (hi : i ≤ r) : w i = u i := by
    rcases hi.eq_or_lt with he|ht
    · subst i
      simp [w,v0,ur]
    · exact if_pos ht
  have hr (i : ℕ) (hi : r ≤ i) : w i = v (i-r) := if_neg (not_lt_of_ge hi)
  refine ⟨w,(hl 0 (by omega)).trans u0,?_,?_⟩
  · rw [hr _ (by omega), Nat.add_sub_cancel_left,vs]
  · intro i hi
    by_cases he : i < r
    · rw [hl _ (by omega),hl _ (by omega)]
      exact step i he
    · rw [hr _ (by omega),hr _ (by omega), show i+1-r = i-r+1 by omega]
      exact step' (i-r) (by omega)

theorem shift (h : Pool.Swap N M L ζ γ a b) (x : ℝ) :
    Pool.Swap N M L ζ γ (a+x) (b+x) := by
  rcases h with rfl | ⟨q,k,H,F,hq,hH,hF,hC,he⟩
  · exact Or.inl rfl
  exact Or.inr ⟨q,k,H,F,hq,hH,hF,hC,by rw [add_sub_add_right_eq_sub,he]⟩

theorem lift_constant (h : Pool.Hybrid N M L r ζ γ a b) (x : ℝ) :
    Pool.Hybrid N M L r ζ γ (a+x) (b+x) := by
  obtain ⟨u,h0,h1,hs⟩ := h
  exact ⟨fun t => u t+x,congrArg (· + x) h0,congrArg (· + x) h1,fun i hi => shift (hs i hi) x⟩

theorem row_sum (p q : V → ℝ) (h : ∀ v, Pool.Swap N M L ζ γ (p v) (q v))
    (U : Finset V) :
    Pool.Hybrid N M L U.card ζ γ (∑ v ∈ U, p v) (∑ v ∈ U, q v) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx, sum_insert hx, sum_insert hx, add_comm (p x)]
    refine stitch (lift_constant ih (p x)) ?_
    rw [add_comm _ (p x)]
    refine ⟨fun i => if i = 0 then p x + ∑ v ∈ U, q v else q x + ∑ v ∈ U, q v,
      if_pos rfl,if_neg (by decide),?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simp only [if_true, zero_add, one_ne_zero, if_false]
    exact shift (h x) _


theorem avoid_left (D P S : Finset V) :
    avoid (D ∪ P) S = avoid D S * avoid P S := by
  by_cases h : Disjoint D S <;> simp [avoid, disjoint_union_left, h]

/-- One strict-parent transfer. It uses the local launch action and the
strict prefix, and never looks at current signed sibling expectations. -/
def transfer (Y : Stage V J K) (j : J) (S : Finset V) (x y : V) : ℝ :=
  ∑ k, if Y.launch x k j = y then Y.prob x k * avoid (Y.prior x k j) S else 0

theorem push_avoid (hf : ∀ i, UnitBound (f i)) (y : V) (S : Finset V) :
    Positive.exactAvoid ((push e Y j f hf).row y) S =
      ∑ x, Positive.exactAvoid (e.row x) S * transfer Y j S x y := by
  change (∑ p, weight e Y j y p * avoid (bag e Y j p) S) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Positive.exactAvoid, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [transfer, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change (if Y.launch x k j = y then (e.row x).π z * Y.prob x k else 0) *
    avoid ((e.row x).blocked z ∪ Y.prior x k j) S =
    ((e.row x).π z * avoid ((e.row x).blocked z) S) *
      (if Y.launch x k j = y then Y.prob x k * avoid (Y.prior x k j) S else 0)
  rw [avoid_left]
  split_ifs <;> ring

/-- Replace occurrences in postorder. Each recursive call sees the
actual pushed exterior at that step, i.e. the other siblings are fixed
at their then-current values, not reset to the original profiles. -/
theorem cascade (hf : ∀ i, UnitBound (f i))
    (Done : J → Profile V → Prop) (R : J → ℕ)
    (child : ∀ (i : J) (u : Frame V (State V Z K)), ∃ b : Profile V,
      UnitBound b ∧ Done i b ∧
      Pool.Hybrid N M L (R i) ζ γ (value u (f i)) (value u b))
    (U : Finset J) :
    ∃ g : J → Profile V, (∀ i, UnitBound (g i)) ∧
      (∀ i ∈ U, Done i (g i)) ∧ (∀ i ∉ U, g i = f i) ∧
      Pool.Hybrid N M L (∑ i ∈ U, R i) ζ γ (full e Y f) (full e Y g) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨f,hf,by simp,fun _ _ => rfl,fun _ => full e Y f,rfl,rfl,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨g,hg,hD,hs,hprev⟩ := ih
    obtain ⟨b,hb,hnew,hstep⟩ := child i (push e Y i g hg)
    let g' := Function.update g i b
    have hleft : f i = g i := (hs i hi).symm
    have hright : b = g' i := (Function.update_self i b g).symm
    have hkeep : ∀ j, j ≠ i → g j = g' j :=
      fun _ h => (Function.update_of_ne h b g).symm
    refine ⟨g',?_,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        rwa [← hright]
      · rw [← hkeep j h]
        exact hg j
    · intro j hj
      rcases mem_insert.mp hj with rfl | hu
      · rwa [← hright]
      · rw [← hkeep j (fun h => hi (h ▸ hu))]
        exact hD j hu
    · intro j hj
      have h := not_or.mp (mt mem_insert.mpr hj)
      rw [← hkeep j h.1]
      exact hs j h.2
    · rw [sum_insert hi, Nat.add_comm]
      refine stitch hprev ?_
      have heq := push_value e Y i g hg g (fun _ _ => rfl)
      have heq' := push_value e Y i g hg g' hkeep
      rw [hleft, hright, heq, heq'] at hstep
      exact hstep

/-- After descendants have been replaced, the row updates at the
parent add one step per possible entry. Dead rows use reflexive Swaps. -/
theorem postorder (hf : ∀ i, UnitBound (f i)) (Done : J → Profile V → Prop)
    (R : J → ℕ)
    (child : ∀ (i : J) (u : Frame V (State V Z K)), ∃ b : Profile V,
      UnitBound b ∧ Done i b ∧
      Pool.Hybrid N M L (R i) ζ γ (value u (f i)) (value u b))
    (Output : Profile V → Prop)
    (parent : ∀ g : J → Profile V, (∀ i, UnitBound (g i)) → (∀ i, Done i (g i)) →
      ∃ (b : Profile V) (p q : V → ℝ), UnitBound b ∧ Output b ∧
        full e Y g = ∑ v, p v ∧ value e b = ∑ v, q v ∧ ∀ v, Pool.Swap N M L ζ γ (p v) (q v)) :
    ∃ b : Profile V, UnitBound b ∧ Output b ∧
      Pool.Hybrid N M L ((∑ i, R i) + Fintype.card V) ζ γ (full e Y f) (value e b) := by
  obtain ⟨g,hg,hd,_,hh⟩ := cascade e Y f hf Done R child univ
  obtain ⟨b,p,q,hb,ho,hp,hq,hs⟩ := parent g hg (fun i => hd i (mem_univ _))
  refine ⟨b,hb,ho,stitch hh ?_⟩
  rw [hp,hq]
  exact row_sum p q hs univ

end CriticalCounting.Ising.Spine.Post
