import CriticalCounting.Walks.HardCore.Hist
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Walks/HardCore/Cyl: cylinders, the kernel (3.6), and the dimension count

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3 and §3.1:

> A cylinder of order `h` fixes the incoming darts at up to `h` specified positions of the walk.
> Its value is the indicator of these equalities.

> Write `Φ_t` for the vector of all order-`h` cylinders. The dimension at order `j` is at most
> `D_j = (Δ(n+2))^{2j+2}`.

> **Counting agreeing positions.** Set `B_h(m) = ∑_{j=0}^{min(h,m)} C(m,j)`. If two histories
> agree at `m` positions then
>   `Φ_t(P)ᵀ Φ_t(P') = B_h(m)`.                                                          (3.6)
> Index cylinders by all choices of positions and dart assignments, without merging identical
> functions. Each subset of agreeing positions specifies exactly one common cylinder.

## Formalization

* `Pat V d t = Fin (t + 1) → Option (Dart V d)`: a cylinder at depth `t` is a *pattern*, the
  partial dart assignment on the positions `0, …, t` (`none` = unrestricted).  Distinct patterns
  are distinct indices even when their indicator functions coincide ("without merging identical
  functions").
* `order c` = number of specified positions (defined for any `Fin n → Option α`).
* `cyl P s c w = 1` if every specified position `j` of `c` has `dart w j = c j`, else `0`.
* `agree P s w w'`: the positions where both darts are present (both histories alive there) and
  equal; `Bker h m = ∑_{j ≤ min(h,m)} C(m,j)`.
* `kernel` (**(3.6)**): `∑_{order c ≤ h} cyl c w · cyl c w' = B_h(|agree w w'|)`, for **all**
  words (live or dead).
* `card_order_le`: the number of patterns of order `≤ j` on `n` positions over an alphabet of size
  `a` is at most `(1 + n a)^j`; `card_pat_le`: for depth `t`, `≤ (1 + (t+1)|V|(d+1))^j`;
  `card_pat_le_D`: for `t ≤ |V| + 1`, `≤ D_j = ((d+1)(|V|+2))^{2j+2}` (paper's bound, `Δ = d + 1`).
* `linCyl α = ∑_c α c · cyl c` (cylinder combinations), `l1_le_sqrt_card_mul_l2`: the ℓ¹ norm of a
  coefficient vector supported on order `≤ l` is at most `√#{order ≤ l} · ‖α‖₂`.

## Deviations

* For words that are dead at some position, `agree` counts only positions where both darts are
  present.  On live words (the support of `µ_t`) this is the paper's "agree at `m` positions".
* The dimension bound is proved in the sharper form `(1 + (t+1)|V|(d+1))^j`, then compared with
  the paper's `D_j` (the paper's `n` is `|V|`, its `Δ` is `d + 1`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-- A cylinder (pattern) at depth `t`: a partial dart assignment on positions `0, …, t`. -/
abbrev Pat (V : Type*) (d t : ℕ) := Fin (t + 1) → Option (Dart V d)

/-- The order of a pattern: the number of specified positions. -/
def order {α : Type*} {n : ℕ} (c : Fin n → Option α) : ℕ := #{j | (c j).isSome}

/-- The empty pattern (the constant cylinder). -/
def patEmpty {α : Type*} {n : ℕ} : Fin n → Option α := fun _ => none

@[simp] lemma order_patEmpty {α : Type*} {n : ℕ} : order (patEmpty : Fin n → Option α) = 0 := by
  simp [order, patEmpty]

/-- `B_h(m) = ∑_{j=0}^{min(h,m)} C(m, j)`. -/
def Bker (h m : ℕ) : ℕ := ∑ j ∈ range (min h m + 1), m.choose j

lemma card_powerset_filter_le {β : Type*} (A : Finset β) (h : ℕ) :
    #{R ∈ A.powerset | #R ≤ h} = Bker h #A := by
  rw [card_filter, sum_powerset_apply_card (fun m => if m ≤ h then 1 else 0)]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  unfold Bker
  congr 1
  ext m; simp only [mem_filter, mem_range]; omega

lemma Bker_eq (h m : ℕ) : Bker h m = ∑ j ∈ range (h + 1), m.choose j := by
  unfold Bker
  rcases le_total h m with hm | hm
  · rw [min_eq_left hm]
  · rw [min_eq_right hm]
    apply sum_subset
    · intro j; simp only [mem_range]; omega
    · intro j hj hj'
      simp only [mem_range] at hj hj'
      exact Nat.choose_eq_zero_of_lt (by omega)

/-! ### Counting patterns -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma order_cons {n : ℕ} (o : Option α) (c : Fin n → Option α) :
    order (Fin.cons o c : Fin (n + 1) → Option α) = (if o.isSome then 1 else 0) + order c := by
  unfold order
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma card_order_succ (n j : ℕ) :
    #{c : Fin (n + 1) → Option α | order c ≤ j}
      = #{c : Fin n → Option α | order c ≤ j}
        + Fintype.card α * #{c : Fin n → Option α | order c + 1 ≤ j} := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => Option α).sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
  have hc : ∀ o (c : Fin n → Option α), (Fin.consEquiv fun _ => Option α) (o, c)
      = (Fin.cons o c : Fin (n + 1) → Option α) := fun _ _ => rfl
  simp only [hc, order_cons, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, if_false, if_true, zero_add]
  rw [sum_const, card_univ, smul_eq_mul]
  simp only [add_comm 1 (order _)]

/-- The number of patterns of order `≤ j` on `n` positions is at most `(1 + n |α|)^j`. -/
theorem card_order_le (n j : ℕ) :
    #{c : Fin n → Option α | order c ≤ j} ≤ (1 + n * Fintype.card α) ^ j := by
  induction n generalizing j with
  | zero =>
    calc #{c : Fin 0 → Option α | order c ≤ j} ≤ #(univ : Finset (Fin 0 → Option α)) :=
          card_le_card (filter_subset _ _)
      _ = 1 := by simp
      _ ≤ (1 + 0 * Fintype.card α) ^ j := by simp
  | succ n ih =>
    rw [card_order_succ]
    rcases j with _ | j
    · have h0 : #{c : Fin n → Option α | order c + 1 ≤ 0} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro c _; omega
      rw [h0, mul_zero, add_zero, pow_zero]
      simpa using ih 0
    · have e : #{c : Fin n → Option α | order c + 1 ≤ j + 1} = #{c : Fin n → Option α | order c ≤ j} := by
        congr 1; ext c; simp
      rw [e]
      set a := Fintype.card α
      calc #{c : Fin n → Option α | order c ≤ j + 1} + a * #{c : Fin n → Option α | order c ≤ j}
          ≤ (1 + n * a) ^ (j + 1) + a * (1 + n * a) ^ j :=
            add_le_add (ih (j + 1)) (Nat.mul_le_mul_left _ (ih j))
        _ = (1 + n * a) ^ j * (1 + (n + 1) * a) := by ring
        _ ≤ (1 + (n + 1) * a) ^ j * (1 + (n + 1) * a) := by
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_left
            nlinarith
        _ = (1 + (n + 1) * a) ^ (j + 1) := by ring

end Count

/-! ### Cylinders on histories -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The number of cylinders of order `≤ j` at depth `t`. -/
theorem card_pat_le (t j : ℕ) :
    #{c : Pat V d t | order c ≤ j} ≤ (1 + (t + 1) * (Fintype.card V * (d + 1))) ^ j := by
  have := card_order_le (α := Dart V d) (t + 1) j
  simpa [Fintype.card_prod, Fintype.card_fin] using this

/-- The paper's dimension bound `D_j = (Δ(n+2))^{2j+2}` (`Δ = d + 1`, `n = |V|`), for depths
`t ≤ n + 1 = H`. -/
theorem card_pat_le_D {t : ℕ} (ht : t ≤ Fintype.card V + 1) (j : ℕ) :
    #{c : Pat V d t | order c ≤ j} ≤ ((d + 1) * (Fintype.card V + 2)) ^ (2 * j + 2) := by
  refine (card_pat_le t j).trans ?_
  set n := Fintype.card V
  have hb : 1 + (t + 1) * (n * (d + 1)) ≤ ((d + 1) * (n + 2)) ^ 2 := by
    have h1 : (t + 1) * (n * (d + 1)) ≤ (n + 2) * (n * (d + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : ((d + 1) * (n + 2)) ^ 2
        = (n + 2) * (n * (d + 1)) * (d + 1) + 2 * (n + 2) * (d + 1) * (d + 1) := by ring
    have h3 : (n + 2) * (n * (d + 1)) ≤ (n + 2) * (n * (d + 1)) * (d + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 1 ≤ 2 * (n + 2) * (d + 1) * (d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  calc (1 + (t + 1) * (n * (d + 1))) ^ j ≤ (((d + 1) * (n + 2)) ^ 2) ^ j :=
        Nat.pow_le_pow_left hb j
    _ = ((d + 1) * (n + 2)) ^ (2 * j) := by rw [← pow_mul]
    _ ≤ ((d + 1) * (n + 2)) ^ (2 * j + 2) :=
        Nat.pow_le_pow_right (by positivity) (by omega)

/-- A word is compatible with a pattern if every specified position carries the specified dart. -/
def Compat {t : ℕ} (c : Pat V d t) (w : Word d t) : Prop :=
  ∀ j, (c j).isSome → c j = Hist.dart P s w j

instance {t : ℕ} (c : Pat V d t) (w : Word d t) : Decidable (Compat P s c w) := by
  unfold Compat; infer_instance

/-- The value of a cylinder: the indicator of the specified dart equalities. -/
def cyl {t : ℕ} (c : Pat V d t) (w : Word d t) : ℝ := if Compat P s c w then 1 else 0

lemma cyl_nonneg {t : ℕ} (c : Pat V d t) (w : Word d t) : 0 ≤ cyl P s c w := by
  unfold cyl; split_ifs <;> norm_num

lemma cyl_le_one {t : ℕ} (c : Pat V d t) (w : Word d t) : cyl P s c w ≤ 1 := by
  unfold cyl; split_ifs <;> norm_num

lemma abs_cyl_le_one {t : ℕ} (c : Pat V d t) (w : Word d t) : |cyl P s c w| ≤ 1 := by
  rw [abs_of_nonneg (cyl_nonneg P s c w)]; exact cyl_le_one P s c w

@[simp] lemma cyl_patEmpty {t : ℕ} (w : Word d t) : cyl P s (patEmpty : Pat V d t) w = 1 := by
  simp [cyl, Compat, patEmpty]

/-- Positions where both histories carry the same dart. -/
def agree {t : ℕ} (w w' : Word d t) : Finset (Fin (t + 1)) :=
  {j | (Hist.dart P s w j).isSome ∧ Hist.dart P s w j = Hist.dart P s w' j}

/-- **(3.6)**: `Φ_t(w)ᵀ Φ_t(w') = B_h(m)` with `m` the number of agreeing positions. -/
theorem kernel {t : ℕ} (h : ℕ) (w w' : Word d t) :
    ∑ c ∈ ({c | order c ≤ h} : Finset (Pat V d t)), cyl P s c w * cyl P s c w'
      = (Bker h #(agree P s w w') : ℝ) := by
  set A := agree P s w w' with hA
  have hprod : ∀ c : Pat V d t, cyl P s c w * cyl P s c w'
      = if Compat P s c w ∧ Compat P s c w' then 1 else 0 := by
    intro c; unfold cyl; split_ifs <;> simp_all
  simp_rw [hprod]
  rw [sum_boole, filter_filter]
  -- bijection with the subsets of `A` of size `≤ h`
  have hcard : #{c : Pat V d t | order c ≤ h ∧ Compat P s c w ∧ Compat P s c w'}
      = #{R ∈ A.powerset | #R ≤ h} := by
    apply card_nbij' (fun c => ({j | (c j).isSome} : Finset (Fin (t + 1))))
      (fun R j => if j ∈ R then Hist.dart P s w j else none)
    · intro c hc
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc
      obtain ⟨hord, hw, hw'⟩ := hc
      simp only [mem_coe, mem_filter, mem_powerset]
      refine ⟨fun j hj => ?_, hord⟩
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [hA, agree, mem_filter, mem_univ, true_and]
      have e1 := hw j hj
      have e2 := hw' j hj
      refine ⟨?_, e1.symm.trans e2⟩
      rw [← e1]; exact hj
    · intro R hR
      simp only [mem_coe, mem_filter, mem_powerset] at hR
      obtain ⟨hsub, hcR⟩ := hR
      have hsome : ∀ j ∈ R, (Hist.dart P s w j).isSome := fun j hj => by
        have := hsub hj
        simp only [hA, agree, mem_filter, mem_univ, true_and] at this
        exact this.1
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · unfold order
        convert hcR using 2
        ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases hj : j ∈ R
        · simp [hj, hsome j hj]
        · simp [hj]
      · intro j hj
        by_cases hjR : j ∈ R
        · simp [hjR]
        · simp [hjR] at hj
      · intro j hj
        by_cases hjR : j ∈ R
        · have := hsub hjR
          simp only [hA, agree, mem_filter, mem_univ, true_and] at this
          simp [hjR, this.2]
        · simp [hjR] at hj
    · intro c hc
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hc
      funext j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hj : (c j).isSome
      · rw [if_pos hj]; exact (hc.2.1 j hj).symm
      · rw [if_neg hj]; exact (Option.not_isSome_iff_eq_none.mp hj).symm
    · intro R hR
      simp only [mem_coe, mem_filter, mem_powerset] at hR
      ext j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j ∈ R
      · have := hR.1 hj
        simp only [hA, agree, mem_filter, mem_univ, true_and] at this
        simp [hj, this.1]
      · simp [hj]
  rw [hcard, card_powerset_filter_le]

/-! ### Cylinder combinations -/

/-- A combination of cylinders with coefficients `α`. -/
def linCyl {t : ℕ} (α : Pat V d t → ℝ) (w : Word d t) : ℝ := ∑ c, α c * cyl P s c w

/-- `α` is supported on cylinders of order `≤ l`. -/
def OrderLE {t : ℕ} (l : ℕ) (α : Pat V d t → ℝ) : Prop := ∀ c, l < order c → α c = 0

/-- The ℓ¹ norm of a coefficient vector. -/
def l1 {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ := ∑ c, |α c|

/-- The squared ℓ² norm of a coefficient vector. -/
def l2sq {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ := ∑ c, α c ^ 2

lemma l1_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) : 0 ≤ l1 α :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma l2sq_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) : 0 ≤ l2sq α :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz: for `α` supported on a finset `S`, `‖α‖₁ ≤ √#S · ‖α‖₂`. -/
lemma l1_le_sqrt_card_mul {ι : Type*} [Fintype ι] (S : Finset ι) (α : ι → ℝ)
    (hS : ∀ c ∉ S, α c = 0) : l1 α ≤ √(#S : ℝ) * √(l2sq α) := by
  have e1 : l1 α = ∑ c ∈ S, |α c| := by
    unfold l1
    rw [← sum_subset (subset_univ S) fun c _ hc => by rw [hS c hc, abs_zero]]
  have e2 : l2sq α = ∑ c ∈ S, |α c| ^ 2 := by
    unfold l2sq
    rw [← sum_subset (subset_univ S) fun c _ hc => by rw [hS c hc]; ring]
    exact sum_congr rfl fun c _ => (sq_abs _).symm
  rw [← sqrt_mul (Nat.cast_nonneg _), e1, e2]
  apply le_sqrt_of_sq_le
  exact sq_sum_le_card_mul_sum_sq

/-- `‖α‖₁ ≤ √#{order ≤ l} · ‖α‖₂` for `α` supported on order `≤ l`. -/
lemma l1_le_sqrt_card_mul_l2 {t l : ℕ} (α : Pat V d t → ℝ) (hα : OrderLE l α) :
    l1 α ≤ √(#{c : Pat V d t | order c ≤ l} : ℝ) * √(l2sq α) :=
  l1_le_sqrt_card_mul _ α fun c hc => hα c (by simpa using hc)

lemma abs_linCyl_le {t : ℕ} (α : Pat V d t → ℝ) (w : Word d t) : |linCyl P s α w| ≤ l1 α := by
  unfold linCyl l1
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  calc |α c| * |cyl P s c w| ≤ |α c| * 1 :=
        mul_le_mul_of_nonneg_left (abs_cyl_le_one P s c w) (abs_nonneg _)
    _ = |α c| := mul_one _

/-- The sum over all patterns of a coefficient vector supported on order `≤ l` equals the sum
over the cylinders of order `≤ l`. -/
lemma linCyl_eq_sum_order {t l : ℕ} (α : Pat V d t → ℝ) (hα : OrderLE l α) (w : Word d t) :
    linCyl P s α w = ∑ c ∈ ({c | order c ≤ l} : Finset (Pat V d t)), α c * cyl P s c w := by
  unfold linCyl
  symm
  apply sum_subset (subset_univ _)
  intro c _ hc
  simp only [mem_filter, mem_univ, true_and, not_le] at hc
  rw [hα c hc, zero_mul]

end CriticalCounting.Walks.HardCore
