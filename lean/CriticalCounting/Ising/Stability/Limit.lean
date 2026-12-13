import CriticalCounting.Ising.WalkNorm.Loss
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The stability limit `T*` (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 175–186):

> Discount each component by a fixed `ξ > 0`. Choose `ξ` small enough that the monotone iteration
> `T_new(x) = ξ ∑_{C∋x} w(C) ∏_{v∈C} (1 − T(v))^{−1}`
> has a limit with `M(T)` a sufficiently small constant. This follows from (3) and
> `(1 − T)^{−1} ≤ e^{2T}` on the invariant ball.

The map `T ↦ T_new` is `Loss.stepMass` (half the sum over oriented rooted cycle words, i.e. one
term per simple cycle through `x`); `Loss.stepMass_ball` proves that the ball
`{T ≥ 0, M(T) ≤ 1/8}` is invariant when `ξ C_Δ ≤ 1/32` (from (3) and `(1 − T)⁻¹ ≤ e^{2T}`).

## Main results

* `iter`: the iteration `T₀ = 0`, `T_{n+1} = stepMass ξ T_n`.
* `stepMass_mono`: the map is monotone on the ball.
* `stab_limit`: for `0 ≤ ξ`, `ξ C_Δ ≤ 1/32`, `Δ ≥ 3`: the iterates are nondecreasing, stay in the
  ball, converge pointwise to `Tstar` (their supremum); `Tstar` is a fixed point,
  `Tstar ≥ 0`, `M(Tstar) ≤ 1/8`, `Tstar ≤ 1/8` pointwise, and `Tstar = 0` off the residual.
* `Tstar_least`: `Tstar` lies below every nonnegative super-solution in the ball;
  `Tstar_unique`: for `ξ C_Δ < 1/32` it is the only fixed point in the ball.

## Deviations

* `ξ ≥ 0` instead of `ξ > 0` (the case `ξ = 0` is trivial); the constant `1/8` and the
  smallness `ξ C_Δ ≤ 1/32` are the explicit choices of `Loss.lean`, `C_Δ = constWalk Δ`.
* The product in `stepMass` runs over all sites of the cycle, root included, exactly as in the
  displayed iteration.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Filter Topology

namespace CriticalCounting.Ising.Stability

open CriticalCounting.Ising.Proposal WeightedMultigraph CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.WalkNorm.Loss

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U
local notation "X" => H.expand Δ pf ps

/-- **The monotone iteration** `T₀ = 0`, `T_{n+1}(x) = ξ ∑_{C∋x} w(C) ∏_{v∈C} (1 − T_n(v))⁻¹`. -/
def iter (ξ : ℝ) : ℕ → V × Fin Δ → ℝ
  | 0 => fun _ => 0
  | n + 1 => stepMass H pf ps U ξ (iter ξ n)

@[simp] lemma iter_zero (ξ : ℝ) : iter H pf ps U ξ 0 = fun _ => 0 := rfl

lemma iter_succ (ξ : ℝ) (n : ℕ) :
    iter H pf ps U ξ (n + 1) = stepMass H pf ps U ξ (iter H pf ps U ξ n) := rfl

/-- **The stability limit**: the pointwise supremum of the iterates. -/
def Tstar (ξ : ℝ) (x : V × Fin Δ) : ℝ := ⨆ n, iter H pf ps U ξ n x

/-- An oriented cycle rooted at `x` forces `x` to be a port of the residual. -/
lemma root_mem_of_mem_OCyc {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : c ∈ OCyc H pf ps U x) : x ∈ U := by
  have h := (mem_OCyc H pf ps).mp hc
  have := (h.present _ (List.getLast_mem h.ne_nil)).2
  rwa [h.head_getLast] at this

lemma stepMass_eq_zero_of_notMem (ξ : ℝ) (T : V × Fin Δ → ℝ) {x : V × Fin Δ} (hx : x ∉ U) :
    stepMass H pf ps U ξ T x = 0 := by
  have : OCyc H pf ps U x = ∅ :=
    eq_empty_of_forall_notMem fun c hc => hx (root_mem_of_mem_OCyc H pf ps U hc)
  simp [stepMass, this]

lemma M_zero_le : (K).M (fun _ => (0 : ℝ)) ≤ 1 / 8 := by
  have := (K).M_le_mul (R := fun _ => (0 : ℝ)) (f := fun _ => (0 : ℝ)) (b := 0)
    (fun _ => le_rfl) le_rfl (fun _ => by simp)
  linarith

/-- **Monotonicity of the stability map on the ball.** -/
theorem stepMass_mono {ξ : ℝ} (hξ : 0 ≤ ξ) (S T : V × Fin Δ → ℝ)
    (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v) (hMT : (K).M T ≤ 1 / 8) (x : V × Fin Δ) :
    stepMass H pf ps U ξ S x ≤ stepMass H pf ps U ξ T x :=
  (stepMass_pair H pf ps hΔ hinj U hξ S T hS hST hMT x).2.1

section Iteration

variable {ξ : ℝ} (hΔ3 : 3 ≤ Δ) (hξ : 0 ≤ ξ) (hξC : ξ * constWalk Δ ≤ 1 / 32)
include hΔ hinj hΔ3 hξ hξC

/-- The iterates stay in the invariant ball. -/
theorem iter_ball (n : ℕ) :
    (∀ v, 0 ≤ iter H pf ps U ξ n v) ∧ (K).M (iter H pf ps U ξ n) ≤ 1 / 8 := by
  induction n with
  | zero => exact ⟨fun _ => le_rfl, M_zero_le H pf ps hΔ hinj U⟩
  | succ n ih =>
    rw [iter_succ]
    exact stepMass_ball H pf ps hΔ hinj U hΔ3 hξ hξC _ ih.1 ih.2

/-- The iteration is monotone. -/
theorem iter_le_succ (n : ℕ) (v : V × Fin Δ) :
    iter H pf ps U ξ n v ≤ iter H pf ps U ξ (n + 1) v := by
  induction n generalizing v with
  | zero =>
    exact (stepMass_pair H pf ps hΔ hinj U hξ _ _ (fun _ => le_rfl) (fun _ => le_rfl)
      (M_zero_le H pf ps hΔ hinj U) v).1
  | succ n ih =>
    exact stepMass_mono H pf ps hΔ hinj U hξ _ _ (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n).1 ih
      (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC (n + 1)).2 v

theorem iter_monotone (x : V × Fin Δ) : Monotone fun n => iter H pf ps U ξ n x :=
  monotone_nat_of_le_succ fun n => iter_le_succ H pf ps hΔ hinj U hΔ3 hξ hξC n x

theorem iter_le (n : ℕ) (x : V × Fin Δ) : iter H pf ps U ξ n x ≤ 1 / 8 := by
  by_cases hx : x ∈ U
  · exact (le_M_of_mem H pf ps hΔ hinj U (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n).1 hx).trans
      (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n).2
  · cases n with
    | zero => simp
    | succ n =>
      rw [iter_succ, stepMass_eq_zero_of_notMem H pf ps U ξ _ hx]
      norm_num

lemma bddAbove_iter (x : V × Fin Δ) :
    BddAbove (Set.range fun n => iter H pf ps U ξ n x) :=
  ⟨1 / 8, by rintro _ ⟨n, rfl⟩; exact iter_le H pf ps hΔ hinj U hΔ3 hξ hξC n x⟩

theorem tendsto_iter (x : V × Fin Δ) :
    Tendsto (fun n => iter H pf ps U ξ n x) atTop (𝓝 (Tstar H pf ps U ξ x)) :=
  tendsto_atTop_ciSup (iter_monotone H pf ps hΔ hinj U hΔ3 hξ hξC x)
    (bddAbove_iter H pf ps hΔ hinj U hΔ3 hξ hξC x)

theorem iter_le_Tstar (n : ℕ) (x : V × Fin Δ) : iter H pf ps U ξ n x ≤ Tstar H pf ps U ξ x :=
  le_ciSup (bddAbove_iter H pf ps hΔ hinj U hΔ3 hξ hξC x) n

theorem Tstar_nonneg (x : V × Fin Δ) : 0 ≤ Tstar H pf ps U ξ x :=
  le_ciSup_of_le (bddAbove_iter H pf ps hΔ hinj U hΔ3 hξ hξC x) 0 le_rfl

theorem Tstar_le (x : V × Fin Δ) : Tstar H pf ps U ξ x ≤ 1 / 8 :=
  ciSup_le fun n => iter_le H pf ps hΔ hinj U hΔ3 hξ hξC n x

theorem Tstar_eq_zero_of_notMem {x : V × Fin Δ} (hx : x ∉ U) : Tstar H pf ps U ξ x = 0 := by
  refine le_antisymm (ciSup_le fun n => ?_) (Tstar_nonneg H pf ps hΔ hinj U hΔ3 hξ hξC x)
  cases n with
  | zero => exact le_rfl
  | succ n => rw [iter_succ, stepMass_eq_zero_of_notMem H pf ps U ξ _ hx]

lemma tendsto_val (m : ℕ) (A : Finset (V × Fin Δ)) (p : (V × Fin Δ) ⊕ XDart V E Δ) :
    Tendsto (fun n => (K).val (iter H pf ps U ξ n) m A p) atTop
      (𝓝 ((K).val (Tstar H pf ps U ξ) m A p)) := by
  simp only [Chain.val_eq_sum]
  refine tendsto_finsetSum _ fun fs _ => ?_
  split_ifs
  · exact (tendsto_iter H pf ps hΔ hinj U hΔ3 hξ hξC _).const_mul _
  · exact tendsto_const_nhds

/-- `M(T*) ≤ 1/8`. -/
theorem M_Tstar_le : (K).M (Tstar H pf ps U ξ) ≤ 1 / 8 :=
  (K).M_le (by norm_num) fun p hp =>
    le_of_tendsto' (tendsto_val H pf ps hΔ hinj U hΔ3 hξ hξC _ _ _) fun n =>
      ((K).val_le_M _ hp).trans (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n).2

lemma tendsto_massProduct (c : List (XDart V E Δ)) :
    Tendsto (fun n => massProduct H pf ps (iter H pf ps U ξ n) c) atTop
      (𝓝 (massProduct H pf ps (Tstar H pf ps U ξ) c)) := by
  induction c with
  | nil => simp [massProduct]
  | cons f c ih =>
    have e : ∀ T : V × Fin Δ → ℝ, massProduct H pf ps T (f :: c) =
        (1 - T (dartHead X f))⁻¹ * massProduct H pf ps T c := by
      intro T; simp [massProduct]
    simp only [e]
    have hne : 1 - Tstar H pf ps U ξ (dartHead X f) ≠ 0 := by
      linarith [Tstar_le H pf ps hΔ hinj U hΔ3 hξ hξC (dartHead X f)]
    exact ((tendsto_const_nhds.sub (tendsto_iter H pf ps hΔ hinj U hΔ3 hξ hξC _)).inv₀ hne).mul ih

/-- **`T*` is a fixed point** of the stability map. -/
theorem Tstar_fixed : stepMass H pf ps U ξ (Tstar H pf ps U ξ) = Tstar H pf ps U ξ := by
  funext x
  have h1 : Tendsto (fun n => stepMass H pf ps U ξ (iter H pf ps U ξ n) x) atTop
      (𝓝 (stepMass H pf ps U ξ (Tstar H pf ps U ξ) x)) := by
    unfold stepMass
    exact ((tendsto_finsetSum _ fun c _ =>
      (tendsto_massProduct H pf ps hΔ hinj U hΔ3 hξ hξC c).const_mul _).const_mul _).const_mul _
  have h2 : Tendsto (fun n => stepMass H pf ps U ξ (iter H pf ps U ξ n) x) atTop
      (𝓝 (Tstar H pf ps U ξ x)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_iter H pf ps hΔ hinj U hΔ3 hξ hξC x)
  exact tendsto_nhds_unique h1 h2

/-- **Minimality**: `T*` lies below every nonnegative super-solution `stepMass ξ S ≤ S` of the
ball. -/
theorem Tstar_least (S : V × Fin Δ → ℝ) (hS : ∀ v, 0 ≤ S v) (hMS : (K).M S ≤ 1 / 8)
    (hsup : ∀ v, stepMass H pf ps U ξ S v ≤ S v) (x : V × Fin Δ) :
    Tstar H pf ps U ξ x ≤ S x := by
  have h : ∀ n v, iter H pf ps U ξ n v ≤ S v := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      intro v
      rw [iter_succ]
      exact (stepMass_mono H pf ps hΔ hinj U hξ _ S
        (iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC n).1 ih hMS v).trans (hsup v)
  exact ciSup_le fun n => h n x

/-- **Uniqueness**: for `ξ C_Δ < 1/32`, `T*` is the only fixed point in the ball. -/
theorem Tstar_unique (hξC' : ξ * constWalk Δ < 1 / 32) (S : V × Fin Δ → ℝ)
    (hS : ∀ v, 0 ≤ S v) (hMS : (K).M S ≤ 1 / 8) (hfix : stepMass H pf ps U ξ S = S) :
    S = Tstar H pf ps U ξ := by
  have hle := Tstar_least H pf ps hΔ hinj U hΔ3 hξ hξC S hS hMS fun v => (congrFun hfix v).le
  have hT0 := Tstar_nonneg H pf ps hΔ hinj U hΔ3 hξ hξC
  have hL := stepMass_lipschitz H pf ps hΔ hinj U hΔ3 hξ (Tstar H pf ps U ξ) S hT0 hle hMS
  rw [hfix, Tstar_fixed H pf ps hΔ hinj U hΔ3 hξ hξC] at hL
  have hd : ∀ v, 0 ≤ S v - Tstar H pf ps U ξ v := fun v => sub_nonneg.mpr (hle v)
  have hM0 := (K).M_nonneg hd
  have hMz : (K).M (fun v => S v - Tstar H pf ps U ξ v) ≤ 0 := by nlinarith
  funext x
  by_cases hx : x ∈ U
  · have := (le_M_of_mem H pf ps hΔ hinj U hd hx).trans hMz
    linarith [hle x]
  · rw [Tstar_eq_zero_of_notMem H pf ps hΔ hinj U hΔ3 hξ hξC hx, ← hfix,
      stepMass_eq_zero_of_notMem H pf ps U ξ S hx]

/-- **Deliverable (a): the stability limit.** For `Δ ≥ 3`, `0 ≤ ξ` and `ξ C_Δ ≤ 1/32`, the
monotone iteration from `T = 0` is nondecreasing, stays in the ball `{T ≥ 0, M(T) ≤ 1/8}`,
converges pointwise to `T*`, and `T*` is a fixed point with `T* ≥ 0`, `M(T*) ≤ 1/8`,
`T* ≤ 1/8` pointwise and `T* = 0` off the residual `U`. -/
theorem stab_limit :
    (∀ n v, iter H pf ps U ξ n v ≤ iter H pf ps U ξ (n + 1) v) ∧
    (∀ n, (∀ v, 0 ≤ iter H pf ps U ξ n v) ∧ (K).M (iter H pf ps U ξ n) ≤ 1 / 8) ∧
    (∀ x, Tendsto (fun n => iter H pf ps U ξ n x) atTop (𝓝 (Tstar H pf ps U ξ x))) ∧
    stepMass H pf ps U ξ (Tstar H pf ps U ξ) = Tstar H pf ps U ξ ∧
    (∀ v, 0 ≤ Tstar H pf ps U ξ v) ∧ (K).M (Tstar H pf ps U ξ) ≤ 1 / 8 ∧
    (∀ v, Tstar H pf ps U ξ v ≤ 1 / 8) ∧ (∀ v, v ∉ U → Tstar H pf ps U ξ v = 0) :=
  ⟨iter_le_succ H pf ps hΔ hinj U hΔ3 hξ hξC, iter_ball H pf ps hΔ hinj U hΔ3 hξ hξC,
    tendsto_iter H pf ps hΔ hinj U hΔ3 hξ hξC, Tstar_fixed H pf ps hΔ hinj U hΔ3 hξ hξC,
    Tstar_nonneg H pf ps hΔ hinj U hΔ3 hξ hξC, M_Tstar_le H pf ps hΔ hinj U hΔ3 hξ hξC,
    Tstar_le H pf ps hΔ hinj U hΔ3 hξ hξC,
    fun _ hv => Tstar_eq_zero_of_notMem H pf ps hΔ hinj U hΔ3 hξ hξC hv⟩

end Iteration

end CriticalCounting.Ising.Stability

end
