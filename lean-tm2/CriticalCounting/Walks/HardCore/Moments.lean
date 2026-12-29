import CriticalCounting.Walks.HardCore.Cyl

/-!
# Walks/HardCore/Moments: tests, moment matching and the norm transfer (3.5)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
paragraph "Which moments suffice":

> Use as tests the current cylinders of order at most `l` and the corresponding pulls from the
> next level, including the constant and its pulls. Match the expectation of every product of up
> to four tests under `μ_t` to within `ζ`. For any combination `u` of pair products with sum of
> absolute coefficients at most `R`, expansion of the squared norm gives
>   `|‖u‖_{2,μ_t} − ‖u‖_{2,ν_t}| ≤ R √ζ`.                                                  (3.5)

## Formalization

Generic part (any finite `Ω`, any finite family of tests `T : ι → Ω → ℝ`):

* `lin T α = ∑_a α_a T_a`, `pairComb T κ = ∑_{(a,b)} κ_{ab} T_a T_b`;
* `IsLin T A f`: `f` is a combination of tests with coefficient ℓ¹-sum `≤ A`;
  `IsPairComb T R u`: `u` is a combination of pair products with coefficient ℓ¹-sum `≤ R`;
  closure lemmas (sums, scalars, products of two `IsLin`, constants through a constant test);
* `MomentMatchG T μ ν ζ`: for all four tests `a, b, a', b'`,
  `|E_μ[T_a T_b T_a' T_b'] − E_ν[T_a T_b T_a' T_b']| ≤ ζ`.  Since the constant is a test, this
  covers "every product of up to four tests";
* `norm_transfer` (**(3.5)**): `|‖u‖_μ − ‖u‖_ν| ≤ R √ζ` for `IsPairComb T R u`
  (via `sq_l2_pairComb_sub`: `|‖u‖²_μ − ‖u‖²_ν| ≤ ‖κ‖₁² ζ`, and `|√x − √y| ≤ √|x − y|`);
* `mass_sub_le`: with a constant test, `|μ(1) − ν(1)| ≤ ζ`.

Concrete tests at depth `t` and order `l` for a directed query `(P, s)`:

* `Test V d t l = {cylinders of order ≤ l at depth t} ⊕ (Fin d × {cylinders of order ≤ l at
  depth t + 1})`, `testVal P s`: a cylinder, or the pull through slot `i` of a next-level
  cylinder.  `test0` is the empty cylinder (the constant `1`); its pulls are the liveness
  indicators of the children.
* `MomentMatch P s t l μ ν ζ := MomentMatchG (testVal P s) μ ν ζ`.
* `isLin_linCyl`, `isLin_pull_linCyl`: a cylinder combination of order `≤ l` at depth `t`, and
  the pull through slot `i` of one at depth `t + 1`, are test combinations with the same
  coefficient ℓ¹-sum.

## Deviations

* "Products of up to four tests" are products of exactly four tests, padded by the constant test.
* The samples `μ, ν` are arbitrary nonnegative weight functions on words (a finite sample of live
  histories is the function `w ↦` total weight at `w`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### Generic tests -/

section Generic

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- A combination of tests. -/
def lin (T : ι → Ω → ℝ) (α : ι → ℝ) (o : Ω) : ℝ := ∑ a, α a * T a o

/-- A combination of pair products of tests. -/
def pairComb (T : ι → Ω → ℝ) (κ : ι × ι → ℝ) (o : Ω) : ℝ := ∑ p, κ p * (T p.1 o * T p.2 o)

/-- Expectations of all products of four tests agree within `ζ`. -/
def MomentMatchG (T : ι → Ω → ℝ) (μ ν : Ω → ℝ) (ζ : ℝ) : Prop :=
  ∀ a b a' b' : ι, |∑ o, μ o * (T a o * T b o * (T a' o * T b' o))
    - ∑ o, ν o * (T a o * T b o * (T a' o * T b' o))| ≤ ζ

/-- `f` is a combination of tests with coefficient ℓ¹-sum at most `A`. -/
def IsLin (T : ι → Ω → ℝ) (A : ℝ) (f : Ω → ℝ) : Prop :=
  ∃ α : ι → ℝ, l1 α ≤ A ∧ ∀ o, f o = lin T α o

/-- `u` is a combination of pair products of tests with coefficient ℓ¹-sum at most `R`. -/
def IsPairComb (T : ι → Ω → ℝ) (R : ℝ) (u : Ω → ℝ) : Prop :=
  ∃ κ : ι × ι → ℝ, l1 κ ≤ R ∧ ∀ o, u o = pairComb T κ o

variable {T : ι → Ω → ℝ}

lemma abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |√x - √y| ≤ √|x - y| := by
  apply Real.abs_le_sqrt
  have ha := sq_sqrt hx
  have hb := sq_sqrt hy
  have h1 : 0 ≤ √x := sqrt_nonneg x
  have h2 : 0 ≤ √y := sqrt_nonneg y
  rcases le_total y x with h | h
  · have h3 := sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3)]
  · have h3 := sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h3)]

/-- Expansion of the squared norm of a pair combination. -/
lemma sq_l2_pairComb {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (κ : ι × ι → ℝ) :
    l2 ω (pairComb T κ) ^ 2 = ∑ p, ∑ q, κ p * κ q
      * ∑ o, ω o * (T p.1 o * T p.2 o * (T q.1 o * T q.2 o)) := by
  rw [l2_sq hω]
  have e : ∀ o, ω o * pairComb T κ o ^ 2 = ∑ p, ∑ q, κ p * κ q
      * (ω o * (T p.1 o * T p.2 o * (T q.1 o * T q.2 o))) := by
    intro o
    rw [pairComb, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    ring
  rw [sum_congr rfl fun o _ => e o, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]

/-- `|‖u‖²_μ − ‖u‖²_ν| ≤ ‖κ‖₁² ζ` for `u = pairComb T κ`. -/
lemma sq_l2_pairComb_sub {μ ν : Ω → ℝ} (hμ : ∀ o, 0 ≤ μ o) (hν : ∀ o, 0 ≤ ν o) {ζ : ℝ}
    (hM : MomentMatchG T μ ν ζ) (κ : ι × ι → ℝ) :
    |l2 μ (pairComb T κ) ^ 2 - l2 ν (pairComb T κ) ^ 2| ≤ l1 κ ^ 2 * ζ := by
  rw [sq_l2_pairComb hμ, sq_l2_pairComb hν, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [l1, sq, sum_mul_sum, sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM p.1 p.2 q.1 q.2)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **(3.5)**: for `u` a combination of pair products with coefficient sum `≤ R`,
`|‖u‖_μ − ‖u‖_ν| ≤ R √ζ`. -/
theorem norm_transfer {μ ν : Ω → ℝ} (hμ : ∀ o, 0 ≤ μ o) (hν : ∀ o, 0 ≤ ν o) {ζ : ℝ}
    (hM : MomentMatchG T μ ν ζ) {R : ℝ} {u : Ω → ℝ} (hu : IsPairComb T R u) :
    |l2 μ u - l2 ν u| ≤ R * √ζ := by
  obtain ⟨κ, hκ, hu⟩ := hu
  have e : u = pairComb T κ := funext hu
  subst e
  have h1 := sq_l2_pairComb_sub hμ hν hM κ
  have hx : l2 μ (pairComb T κ) = √(l2 μ (pairComb T κ) ^ 2) := (sqrt_sq (l2_nonneg _ _)).symm
  have hy : l2 ν (pairComb T κ) = √(l2 ν (pairComb T κ) ^ 2) := (sqrt_sq (l2_nonneg _ _)).symm
  rw [hx, hy]
  refine (abs_sqrt_sub_sqrt_le (sq_nonneg _) (sq_nonneg _)).trans ?_
  calc √|l2 μ (pairComb T κ) ^ 2 - l2 ν (pairComb T κ) ^ 2| ≤ √(l1 κ ^ 2 * ζ) := sqrt_le_sqrt h1
    _ = l1 κ * √ζ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (l1_nonneg _)]
    _ ≤ R * √ζ := mul_le_mul_of_nonneg_right hκ (sqrt_nonneg _)

/-- With a constant test, the total masses agree within `ζ`. -/
lemma mass_sub_le {μ ν : Ω → ℝ} {ζ : ℝ} (hM : MomentMatchG T μ ν ζ) {e₀ : ι}
    (h₀ : ∀ o, T e₀ o = 1) : |∑ o, μ o - ∑ o, ν o| ≤ ζ := by
  have := hM e₀ e₀ e₀ e₀
  simpa [h₀] using this

/-! #### Closure properties -/

lemma IsLin.mono {A A' : ℝ} {f : Ω → ℝ} (h : IsLin T A f) (hA : A ≤ A') : IsLin T A' f := by
  obtain ⟨α, hα, hf⟩ := h; exact ⟨α, hα.trans hA, hf⟩

lemma IsLin.nonneg {A : ℝ} {f : Ω → ℝ} (h : IsLin T A f) : 0 ≤ A := by
  obtain ⟨α, hα, -⟩ := h; exact (l1_nonneg α).trans hα

lemma IsPairComb.mono {R R' : ℝ} {u : Ω → ℝ} (h : IsPairComb T R u) (hR : R ≤ R') :
    IsPairComb T R' u := by
  obtain ⟨κ, hκ, hu⟩ := h; exact ⟨κ, hκ.trans hR, hu⟩

lemma IsPairComb.congr {R : ℝ} {u v : Ω → ℝ} (h : IsPairComb T R u) (e : ∀ o, u o = v o) :
    IsPairComb T R v := by
  obtain ⟨κ, hκ, hu⟩ := h; exact ⟨κ, hκ, fun o => (e o).symm.trans (hu o)⟩

lemma IsPairComb.add {R R' : ℝ} {u v : Ω → ℝ} (hu : IsPairComb T R u)
    (hv : IsPairComb T R' v) : IsPairComb T (R + R') (fun o => u o + v o) := by
  obtain ⟨κ, hκ, hu⟩ := hu
  obtain ⟨κ', hκ', hv⟩ := hv
  refine ⟨fun p => κ p + κ' p, ?_, fun o => ?_⟩
  · calc l1 (fun p => κ p + κ' p) ≤ l1 κ + l1 κ' := by
          unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun p _ => abs_add_le _ _
      _ ≤ R + R' := add_le_add hκ hκ'
  · beta_reduce; rw [hu, hv]; simp only [pairComb, add_mul, sum_add_distrib]

lemma IsPairComb.smul {R : ℝ} {u : Ω → ℝ} (hu : IsPairComb T R u) (c : ℝ) :
    IsPairComb T (|c| * R) (fun o => c * u o) := by
  obtain ⟨κ, hκ, hu⟩ := hu
  refine ⟨fun p => c * κ p, ?_, fun o => ?_⟩
  · unfold l1
    simp only [abs_mul]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hκ (abs_nonneg c)
  · beta_reduce; rw [hu]; simp only [pairComb, mul_sum]; exact sum_congr rfl fun p _ => by ring

lemma IsPairComb.neg {R : ℝ} {u : Ω → ℝ} (hu : IsPairComb T R u) :
    IsPairComb T R (fun o => -u o) := by
  have := hu.smul (-1)
  simpa using this

lemma IsPairComb.sub {R R' : ℝ} {u v : Ω → ℝ} (hu : IsPairComb T R u)
    (hv : IsPairComb T R' v) : IsPairComb T (R + R') (fun o => u o - v o) := by
  have := hu.add hv.neg
  simpa [sub_eq_add_neg] using this

/-- The product of two test combinations is a pair combination. -/
lemma IsLin.mul {A B : ℝ} {f g : Ω → ℝ} (hf : IsLin T A f) (hg : IsLin T B g) :
    IsPairComb T (A * B) (fun o => f o * g o) := by
  obtain ⟨α, hα, hf⟩ := hf
  obtain ⟨β, hβ, hg⟩ := hg
  refine ⟨fun p => α p.1 * β p.2, ?_, fun o => ?_⟩
  · have e : l1 (fun p : ι × ι => α p.1 * β p.2) = l1 α * l1 β := by
      unfold l1
      rw [sum_mul_sum, ← univ_product_univ, sum_product]
      simp only [abs_mul]
    rw [e]
    exact mul_le_mul hα hβ (l1_nonneg β) ((l1_nonneg α).trans hα)
  · beta_reduce; rw [hf, hg]
    simp only [lin, pairComb, sum_mul_sum]
    rw [← univ_product_univ, sum_product]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable [DecidableEq ι]

/-- A constant, through a constant test. -/
lemma isLin_const {e₀ : ι} (h₀ : ∀ o, T e₀ o = 1) (c : ℝ) : IsLin T |c| (fun _ => c) := by
  refine ⟨fun a => if a = e₀ then c else 0, ?_, fun o => ?_⟩
  · unfold l1
    rw [sum_eq_single e₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · simp [lin, h₀]

/-- A test combination is a pair combination (pairing with the constant test). -/
lemma IsLin.isPairComb {e₀ : ι} (h₀ : ∀ o, T e₀ o = 1) {A : ℝ} {f : Ω → ℝ} (hf : IsLin T A f) :
    IsPairComb T A f := by
  have := hf.mul (isLin_const h₀ 1)
  simp only [abs_one, mul_one] at this
  exact this

lemma isPairComb_const {e₀ : ι} (h₀ : ∀ o, T e₀ o = 1) (c : ℝ) :
    IsPairComb T |c| (fun _ => c) :=
  (isLin_const h₀ c).isPairComb h₀

lemma isPairComb_zero : IsPairComb T 0 (fun _ : Ω => 0) :=
  ⟨fun _ => 0, by simp [l1], fun o => by simp [pairComb]⟩

end Generic

/-! ### The tests of a directed query -/

/-- Cylinders of order `≤ l` at depth `t`. -/
abbrev CylO (V : Type*) (d t l : ℕ) := {c : Pat V d t // order c ≤ l}

/-- Tests at depth `t`: current cylinders of order `≤ l`, and pulls through each slot of the
next-level cylinders of order `≤ l`. -/
abbrev Test (V : Type*) (d t l : ℕ) := CylO V d t l ⊕ (Fin d × CylO V d (t + 1) l)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The value of a test on a history of depth `t`. -/
def testVal {t l : ℕ} : Test V d t l → Word d t → ℝ
  | Sum.inl c => cyl P s c.1
  | Sum.inr ic => Hist.pull P s ic.1 (cyl P s ic.2.1)

/-- The constant test (the empty cylinder). -/
def test0 {t l : ℕ} : Test V d t l := Sum.inl ⟨patEmpty, by simp⟩

@[simp] lemma testVal_test0 {t l : ℕ} (w : Word d t) :
    testVal P s (test0 : Test V d t l) w = 1 := by
  simp [testVal, test0]

/-- **Moment matching** at depth `t` and order `l`: every product of four tests has expectations
under `μ` and `ν` within `ζ`. -/
def MomentMatch (t l : ℕ) (μ ν : Word d t → ℝ) (ζ : ℝ) : Prop :=
  MomentMatchG (testVal P s (t := t) (l := l)) μ ν ζ

/-- A cylinder combination of order `≤ l` at depth `t` is a test combination. -/
lemma isLin_linCyl {t l : ℕ} (α : Pat V d t → ℝ) (hα : OrderLE l α) :
    IsLin (testVal P s (t := t) (l := l)) (l1 α) (linCyl P s α) := by
  refine ⟨fun a => match a with | Sum.inl c => α c.1 | Sum.inr _ => 0, le_of_eq ?_, fun w => ?_⟩
  · unfold l1
    rw [Fintype.sum_sum_type]
    simp only [abs_zero, sum_const_zero, add_zero]
    rw [← sum_subtype ({c : Pat V d t | order c ≤ l} : Finset (Pat V d t))
      (p := fun c => order c ≤ l) (by simp) (fun c => |α c|)]
    apply sum_subset (subset_univ _)
    intro c _ hc
    simp only [mem_filter, mem_univ, true_and, not_le] at hc
    rw [hα c hc, abs_zero]
  · unfold lin
    rw [Fintype.sum_sum_type]
    simp only [testVal, zero_mul, sum_const_zero, add_zero]
    rw [linCyl_eq_sum_order P s α hα]
    exact (sum_subtype _ (p := fun c => order c ≤ l) (by simp) (fun c => α c * cyl P s c w))

/-- The pull through slot `i` of a cylinder combination of order `≤ l` at depth `t + 1` is a
test combination at depth `t`. -/
lemma isLin_pull_linCyl {t l : ℕ} (β : Pat V d (t + 1) → ℝ) (hβ : OrderLE l β) (i : Fin d) :
    IsLin (testVal P s (t := t) (l := l)) (l1 β) (Hist.pull P s i (linCyl P s β)) := by
  refine ⟨fun a => match a with | Sum.inl _ => 0 | Sum.inr jc => if jc.1 = i then β jc.2.1 else 0,
    le_of_eq ?_, fun w => ?_⟩
  · unfold l1
    rw [Fintype.sum_sum_type]
    simp only [abs_zero, sum_const_zero, zero_add]
    rw [← univ_product_univ, sum_product]
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    rw [← sum_subtype ({c : Pat V d (t + 1) | order c ≤ l} : Finset (Pat V d (t + 1)))
      (p := fun c => order c ≤ l) (by simp) (fun c => |β c|)]
    apply sum_subset (subset_univ _)
    intro c _ hc
    simp only [mem_filter, mem_univ, true_and, not_le] at hc
    rw [hβ c hc, abs_zero]
  · unfold lin
    rw [Fintype.sum_sum_type]
    simp only [zero_mul, sum_const_zero, zero_add]
    rw [← univ_product_univ, sum_product]
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true, testVal]
    have e : Hist.pull P s i (linCyl P s β) w
        = Hist.pull P s i (fun v => ∑ c ∈ ({c | order c ≤ l} : Finset (Pat V d (t + 1))),
            β c * cyl P s c v) w := by
      unfold Hist.pull; split_ifs
      · exact linCyl_eq_sum_order P s β hβ _
      · rfl
    rw [e, Hist.pull_sum]
    simp only [Hist.pull_const_mul]
    exact (sum_subtype _ (p := fun c => order c ≤ l) (by simp)
      (fun c => β c * Hist.pull P s i (cyl P s c) w))

end CriticalCounting.Walks.HardCore
