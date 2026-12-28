import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# ahm2b node `expect_prod_blocks` (BLOCKS): independence of disjoint coordinate blocks

Frozen statement: `AHRDNodes.lean:93` (`CritFPTAS.AH.expect_prod_blocks`, unchanged since v0);
design report `formalization/reports/AHM2-design.md` §6, §11.3–§11.4, prover log §11.8.
Source: `proof/readout.md:64` ("Increments on disjoint retained intervals are then independent").

`may_assume`: none.  Pure finite algebra; the weights `π i` are only assumed to sum to `1` (they may
be signed, as the frozen statement allows).

Proof.
* **Two blocks** (`expect_prod_blocks_two`): if `f` depends only on the coordinates in `S` and `g`
  only on those outside `S`, then `E[f g] = E[f] E[g]`.  Write `E[f] E[g]` as a sum over pairs
  `(ω, ω')` and substitute the involution `(ω, ω') ↦ (S.piecewise ω ω', S.piecewise ω' ω)`
  (exchange the coordinates outside `S`).  It preserves the product weight `P ω · P ω'`
  coordinatewise, the first component keeps `f` (same coordinates in `S` as `ω`) and the second
  keeps `g` of the first one (same coordinates outside `S`), so the sum becomes
  `∑_{ω, ω'} P ω P ω' f ω g ω = E[f g] · ∑ P = E[f g]` (`∑ P = ∏_i ∑_x π i x = 1`,
  `Fintype.prod_sum`).  No base point is needed, so empty alphabets are harmless.
* **Finset induction** (`expect_prod_blocks_finset`): for `insert a s`, `∏_{b ∈ s} G b` depends only
  on coordinates outside `I a` (disjointness `hI`), so the two-block lemma with `S = I a` splits off
  `E[G a]`.  The frozen statement is the case `s = univ`.

Reuse: Mathlib `Finset.piecewise`, `Finset.piecewise_eq_of_mem`, `Finset.piecewise_eq_of_notMem`,
`Function.Involutive.toPerm`, `Equiv.sum_comp`, `Finset.sum_mul_sum`, `Fintype.sum_prod_type'`,
`Fintype.prod_sum`, `Finset.prod_mul_distrib`, `Finset.prod_insert`, `Finset.mul_sum`,
`Finset.disjoint_right`.  The same fact for *nonnegative* weights is
`CriticalCounting.Walks.Prop31.Anova.PW.E_mul_of_depOn` (structure `PW` has a `nonneg` field, so it
cannot be instantiated for the signed `π` of the frozen statement); its `piecewise` device is
adapted here.
-/

namespace CritFPTAS.AH.N

open Finset

section ExpectProdBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Exchange the coordinates outside `S` between the two points of a pair. -/
private def expect_prod_blocks_swap (S : Finset ι) (p : (∀ i, X i) × (∀ i, X i)) :
    (∀ i, X i) × (∀ i, X i) :=
  (S.piecewise p.1 p.2, S.piecewise p.2 p.1)

omit [Fintype ι] [∀ i, Fintype (X i)] in
private theorem expect_prod_blocks_swap_invol (S : Finset ι) :
    Function.Involutive (expect_prod_blocks_swap (X := X) S) := by
  intro p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases hi : i ∈ S <;> simp [expect_prod_blocks_swap, hi]

omit [∀ i, Fintype (X i)] in
/-- The swap preserves the product weight of the pair. -/
private theorem expect_prod_blocks_swap_weight (π : ∀ i, X i → ℝ) (S : Finset ι)
    (ω ω' : ∀ i, X i) :
    (∏ i, π i (S.piecewise ω ω' i)) * (∏ i, π i (S.piecewise ω' ω i)) =
      (∏ i, π i (ω i)) * ∏ i, π i (ω' i) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, mul_comm]

/-- **Two blocks.**  `f` depends only on the coordinates in `S`, `g` only on those outside `S`. -/
theorem expect_prod_blocks_two (π : ∀ i, X i → ℝ) (hπ1 : ∀ i, ∑ x, π i x = 1)
    (S : Finset ι) (f g : (∀ i, X i) → ℝ)
    (hf : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω', (∀ i, i ∉ S → ω i = ω' i) → g ω = g ω') :
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * (f ω * g ω) =
      (∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * f ω) *
        ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * g ω := by
  have hP1 : ∑ ω : (∀ i, X i), ∏ i, π i (ω i) = 1 := by
    rw [← Fintype.prod_sum (fun i x => π i x)]
    simp [hπ1]
  let e : Equiv.Perm ((∀ i, X i) × (∀ i, X i)) :=
    (expect_prod_blocks_swap_invol (X := X) S).toPerm
  -- the pair summand
  let F : (∀ i, X i) × (∀ i, X i) → ℝ := fun p =>
    ((∏ i, π i (p.1 i)) * f p.1) * ((∏ i, π i (p.2 i)) * g p.2)
  have hF : ∀ p, F (e p) = ((∏ i, π i (p.1 i)) * (f p.1 * g p.1)) * ∏ i, π i (p.2 i) := by
    intro p
    have h1 : f (S.piecewise p.1 p.2) = f p.1 :=
      hf _ _ fun i hi => by simp [hi]
    have h2 : g (S.piecewise p.2 p.1) = g p.1 :=
      hg _ _ fun i hi => by simp [hi]
    have hw := expect_prod_blocks_swap_weight π S p.1 p.2
    simp only [F, e, Function.Involutive.coe_toPerm, expect_prod_blocks_swap, h1, h2]
    calc (∏ i, π i (S.piecewise p.1 p.2 i)) * f p.1 *
          ((∏ i, π i (S.piecewise p.2 p.1 i)) * g p.1)
        = ((∏ i, π i (S.piecewise p.1 p.2 i)) * (∏ i, π i (S.piecewise p.2 p.1 i))) *
            (f p.1 * g p.1) := by ring
      _ = ((∏ i, π i (p.1 i)) * ∏ i, π i (p.2 i)) * (f p.1 * g p.1) := by rw [hw]
      _ = _ := by ring
  calc ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * (f ω * g ω)
      = ∑ ω : (∀ i, X i), ∑ ω' : (∀ i, X i),
          ((∏ i, π i (ω i)) * (f ω * g ω)) * ∏ i, π i (ω' i) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [← mul_sum, hP1, mul_one]
    _ = ∑ p : (∀ i, X i) × (∀ i, X i), F (e p) := by
        rw [Fintype.sum_prod_type (fun p => F (e p))]
        exact sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => (hF (ω, ω')).symm
    _ = ∑ p : (∀ i, X i) × (∀ i, X i), F p := Equiv.sum_comp e F
    _ = _ := by
        rw [sum_mul_sum, Fintype.sum_prod_type F]

/-- **Finset form** of BLOCKS (induction on the set of blocks). -/
theorem expect_prod_blocks_finset {A : Type*} [DecidableEq A] (π : ∀ i, X i → ℝ)
    (hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (G : A → (∀ i, X i) → ℝ) (hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω')
    (s : Finset A) :
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a ∈ s, G a ω =
      ∏ a ∈ s, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mul_one]
    rw [← Fintype.prod_sum (fun i x => π i x)]
    simp [hπ1]
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [expect_prod_blocks_two π hπ1 (I a) (G a) (fun ω => ∏ b ∈ s, G b ω) (hG a), ih]
    intro ω ω' h
    refine prod_congr rfl fun b hb => hG b ω ω' fun i hi => h i ?_
    have hab : a ≠ b := fun hab => ha (hab ▸ hb)
    exact disjoint_right.mp (hI a b hab) hi

end ExpectProdBlocks

/-- **BLOCKS** (independence of disjoint coordinate blocks under a product law; used to bring the
bare readout experiment into the form of `powprod_pi`, `proof/readout.md:64` "Increments on
disjoint retained intervals are then independent"): if `G_a` depends only on the coordinates in
`I a` and the blocks are pairwise disjoint, then `E[∏_a G_a] = ∏_a E[G_a]` under `∏_i π_i`
(coordinates with their own finite alphabets `X i`, e.g. letter–priority pairs and hit lengths).
Verbatim the frozen type of `CritFPTAS.AH.expect_prod_blocks` (`AHRDNodes.lean:93`). -/
theorem expect_prod_blocks {ι A : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
    (hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (G : A → (∀ i, X i) → ℝ) (hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω') :
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
      ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω :=
  expect_prod_blocks_finset π hπ1 I hI G hG univ

/-- Alias of `expect_prod_blocks` under the name requested by the round-1 task text. -/
theorem expect_prod_blocks_proof {ι A : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [Fintype A] [DecidableEq A] (π : ∀ i, X i → ℝ)
    (hπ1 : ∀ i, ∑ x, π i x = 1) (I : A → Finset ι) (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b))
    (G : A → (∀ i, X i) → ℝ) (hG : ∀ a ω ω', (∀ i ∈ I a, ω i = ω' i) → G a ω = G a ω') :
    ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * ∏ a, G a ω =
      ∏ a, ∑ ω : (∀ i, X i), (∏ i, π i (ω i)) * G a ω :=
  expect_prod_blocks π hπ1 I hI G hG

end CritFPTAS.AH.N
