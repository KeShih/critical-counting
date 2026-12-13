import CriticalCounting.HardCore.Forecast.Triangular
import CriticalCounting.HardCore.Seeds.Product
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset

/-!
# Both signs of the Appendix E stack estimate from one incidence factorization

Use one full independent product draw as a realization of every cylinder
coordinate. This avoids minimum atom assumptions and never divides by a
word probability. The incidence space is split over input fibers (T, x_T).
On an edge from T to A, T is retained and A \ T is fresh. The two factors
are a deterministic splitting weight and a single column over that fiber.
The same conditional squared-column estimate controls both signs.

Integration notes (review). This is the Appendix E two-sign stack estimate derived from the
stack (perturbation) hypothesis `FiberBound` / `hb` (the paper's
`c_k² Σ_p P(p) Σ_{|Q|=k} E_Q |∂_Q f_p(T)|² ≤ b_k²`), not the physical column estimate; the
minus sign is the genuine adjoint (`factor_adjoint`). `FiberBound` must also hold at zero-mass
atoms. No corollary states the bound in the paper's `Σ_k b_k` form.

Contributed through the Dot helper handoff forecast-prelim-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting.Triangular

open Finset Seeds

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}

abbrev Draw (Ω : ι → Type*) := ∀ i, Ω i

/-- The old draw on T and a fresh draw outside T. -/
def keep (T : Finset ι) (x y : Draw Ω) : Draw Ω :=
  fun i => if i ∈ T then x i else y i

theorem keep_keep (T : Finset ι) (x y : Draw Ω) :
    keep T (keep T x y) (keep T y x) = x := by
  funext i
  by_cases h : i ∈ T <;> simp [keep, h]

def swapFresh (T : Finset ι) : Equiv.Perm (Draw Ω × Draw Ω) where
  toFun p := (keep T p.1 p.2, keep T p.2 p.1)
  invFun p := (keep T p.1 p.2, keep T p.2 p.1)
  left_inv := by rintro ⟨x, y⟩; simp [keep_keep]
  right_inv := by rintro ⟨x, y⟩; simp [keep_keep]

theorem Scoped.keep_eq {u : Finset ι → Draw Ω → ℝ} (hu : Scoped u)
    (T : Finset ι) (x y : Draw Ω) : u T (keep T x y) = u T x := by
  apply hu T
  intro i hi
  exact if_pos hi

variable [Fintype ι] [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- The coordinate swap preserves mass including all zero atoms. -/
theorem keep_mass (T : Finset ι) (x y : Draw Ω) :
    pmass μ (keep T x y) * pmass μ (keep T y x) = pmass μ x * pmass μ y := by
  unfold pmass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [keep, h, mul_comm]

/-- Expectation with all old words retained and an independent draw elsewhere. -/
def fresh (μ : ∀ i, Ω i → ℝ) (T : Finset ι) (x : Draw Ω) (f : Draw Ω → ℝ) : ℝ :=
  pexp μ (fun y => f (keep T x y))

theorem fresh_law (hμ : ∀ i, ∑ a, μ i a = 1) (T : Finset ι) (f : Draw Ω → ℝ) :
    pexp μ (fun x => fresh μ T x f) = pexp μ f := by
  let F : Draw Ω × Draw Ω → ℝ := fun p => pmass μ p.1 * pmass μ p.2 * f p.1
  calc
    _ = ∑ p : Draw Ω × Draw Ω, F (swapFresh T p) := by
      rw [Fintype.sum_prod_type]
      unfold fresh pexp
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change _ = pmass μ (keep T x y) * pmass μ (keep T y x) * f (keep T x y)
      rw [keep_mass, mul_assoc]
    _ = ∑ p, F p := Equiv.sum_comp (swapFresh T) F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold pexp
      refine sum_congr rfl fun x _ => ?_
      simp only [F, ← sum_mul, ← mul_sum, sum_pmass hμ, mul_one]

/-- Conditional expectation pairing with a T-cylinder. -/
theorem fresh_pair (hμ : ∀ i, ∑ a, μ i a = 1) (T : Finset ι)
    {u : Finset ι → Draw Ω → ℝ} (hu : Scoped u) (f : Draw Ω → ℝ) :
    pexp μ (fun x => u T x * fresh μ T x f) = pexp μ (fun x => u T x * f x) := by
  rw [← fresh_law hμ T (fun x => u T x * f x)]
  refine sum_congr rfl fun x _ => ?_
  unfold fresh pexp
  apply congrArg (pmass μ x * ·)
  simp only [mul_sum, hu.keep_eq]
  refine sum_congr rfl fun y _ => ?_
  ring

theorem pexp_mono (hμ : ∀ i a, 0 ≤ μ i a) {f g : Draw Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : pexp μ f ≤ pexp μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pmass_nonneg hμ x)

theorem pexp_sum {J : Type*} (K : Finset J) (f : J → Draw Ω → ℝ) :
    pexp μ (fun x => ∑ j ∈ K, f j x) = ∑ j ∈ K, pexp μ (f j) := by
  unfold pexp
  simp only [mul_sum]
  rw [sum_comm]

theorem pexp_mul_const (f : Draw Ω → ℝ) (b : ℝ) :
    pexp μ (fun x => f x * b) = pexp μ f * b := by
  simp only [pexp, sum_mul, mul_assoc]

theorem pexp_const_mul (b : ℝ) (f : Draw Ω → ℝ) :
    pexp μ (fun x => b * f x) = b * pexp μ f := by
  simp only [pexp, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem fresh_sq_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (T : Finset ι) (x : Draw Ω)
    (f : Draw Ω → ℝ) : 0 ≤ fresh μ T x (fun y => f y ^ 2) :=
  sum_nonneg fun y _ => mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)

theorem fresh_cauchy (hμ : ∀ i a, 0 ≤ μ i a) (T : Finset ι) (x : Draw Ω)
    (f g : Draw Ω → ℝ) :
    fresh μ T x (fun y => f y * g y) ^ 2 ≤
      fresh μ T x (fun y => f y ^ 2) * fresh μ T x (fun y => g y ^ 2) := by
  unfold fresh pexp
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · exact fun y _ => mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)
  · exact fun y _ => mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)
  · intro y _
    exact le_of_eq (by ring)

abbrev Vertex (Ω : ι → Type*) := Finset ι → Draw Ω → ℝ
abbrev Edge (Ω : ι → Type*) := Finset ι → Finset ι → Draw Ω → ℝ

/-- Strict off-diagonal inputs at A. -/
def lower (A : Finset ι) := A.powerset.erase A

/-- Strict off-diagonal outputs for a given input T. -/
def upper (S : Finset (Finset ι)) (T : Finset ι) := S.filter (fun A => T ∈ lower A)

def Down (S : Finset (Finset ι)) : Prop :=
  ∀ ⦃A T⦄, A ∈ S → T ⊆ A → T ∈ S

theorem lower_subset {A T : Finset ι} (h : T ∈ lower A) : T ⊆ A :=
  mem_powerset.mp (mem_erase.mp h).2

theorem cut_down (s : ℕ) : Down (univ.filter (fun T : Finset ι => T.card ≤ s)) := by
  intro A T hA hT
  exact mem_filter.mpr ⟨mem_univ _, (card_le_card hT).trans (mem_filter.mp hA).2⟩

variable {S : Finset (Finset ι)}

theorem edge_swap (hS : Down S) (f : Finset ι → Finset ι → ℝ) :
    ∑ T ∈ S, ∑ A ∈ upper S T, f T A = ∑ A ∈ S, ∑ T ∈ lower A, f T A := by
  apply sum_comm'
  intro T A
  simp only [upper, mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hS h.2 (lower_subset h.1), h.2, h.1⟩⟩

/-- Weighted integral over the vertex direct sum; no counting normalization on indices. -/
def total (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (f : Vertex Ω) : ℝ :=
  ∑ T ∈ S, pexp μ (f T)

def energy (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (u : Vertex Ω) : ℝ :=
  total μ S (fun T x => u T x ^ 2)

def pair (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (u v : Vertex Ω) : ℝ :=
  total μ S (fun T x => u T x * v T x)

/-- Conditional squared norm in the edge fiber above (T, x_T). -/
def fiberSq (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (D : Edge Ω) : Vertex Ω :=
  fun T x => ∑ A ∈ upper S T, fresh μ T x (fun y => D T A y ^ 2)

def edgeEnergy (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (D : Edge Ω) : ℝ :=
  total μ S (fiberSq μ S D)

theorem fiberSq_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (D : Edge Ω) (T : Finset ι) (x : Draw Ω) :
    0 ≤ fiberSq μ S D T x :=
  sum_nonneg fun A _ => fresh_sq_nonneg hμ T x (D T A)

theorem total_mono (hμ : ∀ i a, 0 ≤ μ i a) {f g : Vertex Ω}
    (h : ∀ T ∈ S, ∀ x, f T x ≤ g T x) : total μ S f ≤ total μ S g :=
  sum_le_sum fun T hT => pexp_mono hμ (h T hT)

theorem total_edge (hμ : ∀ i, ∑ a, μ i a = 1) (hS : Down S) (D : Edge Ω) :
    total μ S (fun T x => ∑ A ∈ upper S T, fresh μ T x (D T A)) =
      total μ S (fun A x => ∑ T ∈ lower A, D T A x) := by
  unfold total
  simp_rw [pexp_sum, fresh_law hμ]
  exact edge_swap hS (fun T A => pexp μ (D T A))

theorem edgeEnergy_row (hμ : ∀ i, ∑ a, μ i a = 1) (hS : Down S) (D : Edge Ω) :
    edgeEnergy μ S D = total μ S (fun A x => ∑ T ∈ lower A, D T A x ^ 2) :=
  total_edge hμ hS (fun T A x => D T A x ^ 2)

variable {P : Type*} {K : Finset P} {w : P → ℝ}

theorem total_stack (hμ : ∀ i a, 0 ≤ μ i a) (K : Finset P) (w : P → ℝ)
    (f : P → Vertex Ω) (g : Vertex Ω) (b : ℝ)
    (h : ∀ T ∈ S, ∀ x, (∑ p ∈ K, w p * f p T x) ≤ b * g T x) :
    (∑ p ∈ K, w p * total μ S (f p)) ≤ b * total μ S g := by
  have hh := total_mono hμ (S := S) (f := fun T x => ∑ p ∈ K, w p * f p T x)
    (g := fun T x => b * g T x) h
  unfold total at *
  simp_rw [pexp_sum, pexp_const_mul] at hh
  simp only [mul_sum]
  rw [sum_comm]
  exact hh

/-! The two factors and their real adjoints. The letter a denotes splitting
weights. D is the derivative column, including the reciprocal splitting scale. -/

abbrev Split (ι : Type*) := Finset ι → Finset ι → ℝ

def BoundedRows (S : Finset (Finset ι)) (a : Split ι) : Prop :=
  ∀ A ∈ S, ∑ T ∈ lower A, a T A ^ 2 ≤ 1

def rows (a : Split ι) (v : Vertex Ω) : Edge Ω := fun T A x => a T A * v A x

def rowsStar (a : Split ι) (G : Edge Ω) : Vertex Ω :=
  fun A x => ∑ T ∈ lower A, a T A * G T A x

def column (D : Edge Ω) (u : Vertex Ω) : Edge Ω := fun T A x => D T A x * u T x

def columnStar (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (D G : Edge Ω) : Vertex Ω :=
  fun T x => ∑ A ∈ upper S T, fresh μ T x (fun y => D T A y * G T A y)

theorem columnStar_scoped (D G : Edge Ω) : Scoped (columnStar μ S D G) := by
  intro T x z hxz
  have e : ∀ y, keep T x y = keep T z y := by
    intro y
    funext i
    by_cases hi : i ∈ T
    · simp [keep, hi, hxz i hi]
    · simp [keep, hi]
  simp only [columnStar, fresh, e]

/-- Adjoint of the factorized off-diagonal, not just a norm comparison. -/
theorem factor_adjoint (hμ : ∀ i, ∑ a, μ i a = 1) (hS : Down S)
    (a : Split ι) (D : Edge Ω) {u : Vertex Ω} (hu : Scoped u) (v : Vertex Ω) :
    pair μ S (rowsStar a (column D u)) v =
      pair μ S u (columnStar μ S D (rows a v)) := by
  let F : Edge Ω := fun T A z => u T z * (D T A z * (a T A * v A z))
  calc
    _ = total μ S (fun A x => ∑ T ∈ lower A, F T A x) := by
      unfold pair total
      refine sum_congr rfl fun A _ => ?_
      apply congrArg (pexp μ)
      funext x
      simp only [rowsStar, column, sum_mul]
      exact sum_congr rfl fun T _ => by dsimp [F]; ring
    _ = _ := by
      rw [← total_edge hμ hS F]
      unfold pair total
      refine sum_congr rfl fun T _ => ?_
      apply congrArg (pexp μ)
      funext x
      simp only [columnStar, rows, mul_sum]
      refine sum_congr rfl fun A _ => ?_
      simp only [fresh, pexp, F, mul_sum, hu.keep_eq]
      refine sum_congr rfl fun y _ => ?_
      ring

variable {a : Split ι}

theorem rows_contract (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hS : Down S) (ha : BoundedRows S a) (v : Vertex Ω) :
    edgeEnergy μ S (rows a v) ≤ energy μ S v := by
  rw [edgeEnergy_row h1 hS]
  refine total_mono hμ fun A hA x => ?_
  simp only [rows, mul_pow, ← sum_mul]
  exact (mul_le_mul_of_nonneg_right (ha A hA) (sq_nonneg (v A x))).trans_eq (one_mul _)

theorem rowsStar_contract (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hS : Down S) (ha : BoundedRows S a) (G : Edge Ω) :
    energy μ S (rowsStar a G) ≤ edgeEnergy μ S G := by
  rw [edgeEnergy_row h1 hS]
  refine total_mono hμ fun A hA x => ?_
  refine (sum_mul_sq_le_sq_mul_sq (lower A) (fun T => a T A) (fun T => G T A x)).trans ?_
  exact (mul_le_mul_of_nonneg_right (ha A hA) (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (one_mul _)

theorem column_fiber {u : Vertex Ω} (hu : Scoped u) (D : Edge Ω) (T : Finset ι)
    (x : Draw Ω) :
    fiberSq μ S (column D u) T x = fiberSq μ S D T x * u T x ^ 2 := by
  unfold fiberSq
  rw [sum_mul]
  refine sum_congr rfl fun A _ => ?_
  simp only [fresh, column, mul_pow, hu.keep_eq, pexp_mul_const]

theorem columnStar_fiber (hμ : ∀ i a, 0 ≤ μ i a) (D G : Edge Ω)
    (T : Finset ι) (x : Draw Ω) :
    columnStar μ S D G T x ^ 2 ≤ fiberSq μ S D T x * fiberSq μ S G T x := by
  unfold columnStar fiberSq
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · exact fun A _ => fresh_sq_nonneg hμ T x (D T A)
  · exact fun A _ => fresh_sq_nonneg hμ T x (G T A)
  · exact fun A _ => fresh_cauchy hμ T x (D T A) (G T A)

/-- The only analytic input: a conditional bound at each deterministic
retained assignment. It is summed over p before taking any supremum. -/
def FiberBound (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (K : Finset P)
    (w : P → ℝ) (D : P → Edge Ω) (B : ℝ) : Prop :=
  ∀ T ∈ S, ∀ x, (∑ p ∈ K, w p * fiberSq μ S (D p) T x) ≤ B ^ 2

variable {D : P → Edge Ω} {B : ℝ}

/-- The input-side square operator bound, pointwise over the input fibers. -/
theorem FiberBound.column_sq (hD : FiberBound μ S K w D B) {u : Vertex Ω}
    (hu : Scoped u) {T : Finset ι} (hT : T ∈ S) (x : Draw Ω) :
    (∑ p ∈ K, w p * fiberSq μ S (column (D p) u) T x) ≤ B ^ 2 * u T x ^ 2 := by
  simp only [column_fiber hu, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hD T hT x) (sq_nonneg _)

/-- The output-side square operator bound for arbitrary fiber vectors G.
There is no dependence of G on the stack index p. -/
theorem FiberBound.columnStar_sq (hD : FiberBound μ S K w D B) (hμ : ∀ i a, 0 ≤ μ i a)
    (hw : ∀ p ∈ K, 0 ≤ w p) (G : Edge Ω) {T : Finset ι} (hT : T ∈ S) (x : Draw Ω) :
    (∑ p ∈ K, w p * columnStar μ S (D p) G T x ^ 2) ≤ B ^ 2 * fiberSq μ S G T x := by
  refine le_trans (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (columnStar_fiber hμ (S := S) (D p) G T x) (hw p hp)) ?_
  simp only [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hD T hT x) (fiberSq_nonneg hμ G T x)

/-- One incidence bound for both signs. No normalization of the raw row weights w. -/
theorem both_stacks (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hS : Down S) (ha : BoundedRows S a) (hw : ∀ p ∈ K, 0 ≤ w p)
    (hD : FiberBound μ S K w D B) {u : Vertex Ω} (hu : Scoped u) (v : Vertex Ω) :
    ((∑ p ∈ K, w p * energy μ S (rowsStar a (column (D p) u))) ≤ B ^ 2 * energy μ S u) ∧
    ((∑ p ∈ K, w p * energy μ S (columnStar μ S (D p) (rows a v))) ≤ B ^ 2 * energy μ S v) := by
  constructor
  · refine le_trans (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (rowsStar_contract hμ h1 hS ha (column (D p) u)) (hw p hp)) ?_
    exact total_stack hμ K w (S := S) (fun p => fiberSq μ S (column (D p) u))
      (fun T x => u T x ^ 2) (B ^ 2) (fun T hT x => hD.column_sq hu hT x)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows_contract hμ h1 hS ha v) (sq_nonneg B))
    exact total_stack hμ K w (S := S) (fun p T x => columnStar μ S (D p) (rows a v) T x ^ 2)
      (fiberSq μ S (rows a v)) (B ^ 2) (fun T hT x => hD.columnStar_sq hμ hw (rows a v) hT x)

/-! Exact specialization to the factorial normalization. -/

/-- Splitting coefficient; beta is a square root of a grade allocation. -/
def scale (β : ℕ → ℝ) : Split ι := fun T A =>
  β (A.card - T.card) / Real.sqrt ((A.card.choose (A.card - T.card)) : ℝ)

theorem scale_row (β : ℕ → ℝ) (A : Finset ι) :
    (∑ T ∈ A.powerset, scale β T A ^ 2) =
      ∑ k ∈ range (A.card + 1), β k ^ 2 := by
  rw [sum_powerset, ← sum_range_reflect (fun k => β k ^ 2) (A.card + 1)]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ A.card := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpos : 0 < (A.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos h
  have hconst : ∀ T ∈ powersetCard j A, scale β T A ^ 2 =
      β (A.card - j) ^ 2 / (A.card.choose j : ℝ) := by
    intro T hT
    rw [scale, (mem_powersetCard.mp hT).2, Nat.choose_symm h, div_pow, Real.sq_sqrt hpos.le]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul,
    Nat.add_sub_cancel]
  field_simp

theorem scale_bounded {β : ℕ → ℝ}
    (hβ : ∀ A ∈ S, ∑ k ∈ range (A.card + 1), β k ^ 2 ≤ 1) :
    BoundedRows S (scale β) := by
  intro A hA
  refine le_trans ?_ ((scale_row β A).le.trans (hβ A hA))
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- A retained input T and precisely the new coordinates A \ T. -/
def scaled (α : ℝ) (β : ℕ → ℝ) (f : Vertex Ω) : Edge Ω := fun T A x =>
  (weight α (A.card - T.card) * diff f (A \ T) T x) / β (A.card - T.card)

theorem grade_pos {A T : Finset ι} (h : T ∈ lower A) : 0 < A.card - T.card := by
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨lower_subset h, (mem_erase.mp h).1⟩)
  exact Nat.sub_pos_of_lt hlt

/-- The real plus off-diagonal is exactly the incidence factorization. -/
theorem plus_factor {α : ℝ} (hα : 0 < α) {β : ℕ → ℝ} (hβ : ∀ k, 0 < k → β k ≠ 0)
    (f u : Vertex Ω) :
    plus (weight α) f u - f * u = rowsStar (scale β) (column (scaled α β f) u) := by
  funext A x
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [plus_sub_diag (fun k => (weight_pos hα k).ne')]
  refine sum_congr rfl fun T hT => ?_
  have hs := card_le_card (lower_subset hT)
  have he := weight_ratio hα T.card (A.card - T.card)
  rw [Nat.add_sub_of_le hs] at he
  have hn := hβ _ (grade_pos hT)
  have hp : 0 < (A.card.choose (A.card - T.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le A.card T.card)
  have hr := (Real.sqrt_pos.mpr hp).ne'
  unfold scale column scaled coeff
  rw [he]
  field_simp

/-- Unscaled conditional derivative cost restricted to one grade. -/
def gradeCost (μ : ∀ i, Ω i → ℝ) (S : Finset (Finset ι)) (α : ℝ)
    (f : Vertex Ω) (T : Finset ι) (x : Draw Ω) (k : ℕ) : ℝ :=
  ∑ A ∈ (upper S T).filter (fun A => A.card - T.card = k),
    fresh μ T x (fun y => (weight α k * diff f (A \ T) T y) ^ 2)

theorem scaled_fiber (α : ℝ) (β : ℕ → ℝ) (f : Vertex Ω) (T : Finset ι) (x : Draw Ω)
    {J : Finset ℕ} (hJ : ∀ A ∈ upper S T, A.card - T.card ∈ J) :
    fiberSq μ S (scaled α β f) T x = ∑ k ∈ J, gradeCost μ S α f T x k / β k ^ 2 := by
  unfold fiberSq
  rw [← sum_fiberwise_of_maps_to (g := fun A : Finset ι => A.card - T.card) hJ]
  refine sum_congr rfl fun k _ => ?_
  unfold gradeCost
  rw [sum_div]
  refine sum_congr rfl fun A hA => ?_
  have he : A.card - T.card = k := (mem_filter.mp hA).2
  simp only [fresh, scaled, he, div_pow]
  simp only [div_eq_mul_inv, pexp_mul_const]

/-- Reduction of the one-fiber hypothesis to the separate derivative bounds.
For positive grade bounds b_k take beta_k^2 = b_k / sum b. Uniform allocation
gives the alternative squared loss (number of grades) times sum b_k^2. -/
theorem bound_of_grades (α : ℝ) (β : ℕ → ℝ) (f : P → Vertex Ω) (J : Finset ℕ)
    (hJ : ∀ T ∈ S, ∀ A ∈ upper S T, A.card - T.card ∈ J)
    (b : ℕ → ℝ) (hb : ∀ T ∈ S, ∀ x, ∀ k ∈ J,
      (∑ p ∈ K, w p * gradeCost μ S α (f p) T x k) ≤ b k ^ 2)
    (hB : (∑ k ∈ J, b k ^ 2 / β k ^ 2) ≤ B ^ 2) :
    FiberBound μ S K w (fun p => scaled α β (f p)) B := by
  intro T hT x
  simp_rw [scaled_fiber α β _ T x (hJ T hT), mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) hB
  intro k hk
  simp only [← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right (hb T hT x k hk) (sq_nonneg _)

/-- Both signs of the original lifted perturbation, on the same product law. -/
theorem derivative_stacks {α : ℝ} (hα : 0 < α) {β : ℕ → ℝ} (hβ : ∀ k, 0 < k → β k ≠ 0)
    (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) (hS : Down S)
    (hrow : ∀ A ∈ S, ∑ k ∈ range (A.card + 1), β k ^ 2 ≤ 1) (hw : ∀ p ∈ K, 0 ≤ w p)
    (f : P → Vertex Ω) (hD : FiberBound μ S K w (fun p => scaled α β (f p)) B)
    {u : Vertex Ω} (hu : Scoped u) (v : Vertex Ω) :
    ((∑ p ∈ K, w p * energy μ S (plus (weight α) (f p) u - f p * u)) ≤
      B ^ 2 * energy μ S u) ∧
    ((∑ p ∈ K, w p * energy μ S (columnStar μ S (scaled α β (f p)) (rows (scale β) v))) ≤
      B ^ 2 * energy μ S v) := by
  simp_rw [plus_factor hα hβ]
  exact both_stacks hμ h1 hS (scale_bounded hrow) hw hD hu v

end CriticalCounting.Triangular

