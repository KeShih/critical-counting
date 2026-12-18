import CriticalCounting.Walks.Prop31.Wire9.CalRec

/-!
# Walks Prop 3.1, lane L17 (Wire9): the enlarged seminorm of the continuation rows (B4.3.1)

Paper (§9.3, tex 826–829):

> Put `K = G_{≤R_0}`, `y = y_s` [...] Include in `D_s(w)²` for both signs the additional quantity
> `Σ_z K(y,z) ‖(J̃_z − J_z) w‖²`. (eq:Jextra)

Blueprint B4.3.1 (enlarged seminorm), B4.1.6 (`D` dominates every offset error: the child angles
of both recursions and `J`, both signs).

## Objects (row `y` of the continuation tree)
* `D⁰_y(u) = Σ_{±} (‖(Ỹ⁰−Y⁰)u‖ + ‖(Ỹ¹−Y¹)u‖ + Σ_i (‖(ỹ_i − y_i)u‖ + ‖(ỹ'_i − y'_i)u‖) +
  ‖(J̃ − J)u‖)` (`calD0`, L8's sum-of-norms seminorm `sumSN` over the index set `CIx`);
* `Dx_y(u) = (Σ_± Σ_{z∈S_*} K(y_s,z) ‖(J̃^±_z − J_z)u‖²)^{1/2}` (`calDx`, the weighted `ℓ²`
  seminorm `l2SN`);
* `calDs y = D⁰_y + Dx_y`.

## Main statements
* `l2SN` (with Minkowski `sqrt_wsum_add_le`), `l2SN_sq`.
* `calDs_sq_le`: `D_y(u)² ≤ 2 D⁰_y(u)² + 2 Dx_y(u)²`; `calDx_sq`: `Dx_y(u)²` is the weighted sum.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Glue

/-! ### A weighted `ℓ²` seminorm -/

/-- Minkowski for weighted `ℓ²` sums of nonnegative reals. -/
lemma sqrt_wsum_add_le {κ' : Type*} (t : Finset κ') (c x y : κ' → ℝ) (hc : ∀ k, 0 ≤ c k) :
    √(∑ k ∈ t, c k * (x k + y k) ^ 2) ≤ √(∑ k ∈ t, c k * x k ^ 2) + √(∑ k ∈ t, c k * y k ^ 2) := by
  set A := ∑ k ∈ t, c k * x k ^ 2
  set B := ∑ k ∈ t, c k * y k ^ 2
  have hA : 0 ≤ A := sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _)
  have hCS : (∑ k ∈ t, c k * x k * y k) ^ 2 ≤ A * B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun k => √(c k) * x k) (fun k => √(c k) * y k)
    have e1 : ∀ k, √(c k) * x k * (√(c k) * y k) = c k * x k * y k := fun k => by
      rw [show √(c k) * x k * (√(c k) * y k) = (√(c k) * √(c k)) * x k * y k by ring,
        Real.mul_self_sqrt (hc k)]
    have e2 : ∀ k, (√(c k) * x k) ^ 2 = c k * x k ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hc k)]
    have e3 : ∀ k, (√(c k) * y k) ^ 2 = c k * y k ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hc k)]
    simp only [e1, e2, e3] at h
    exact h
  have hxy : ∑ k ∈ t, c k * x k * y k ≤ √A * √B := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hCS
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ k ∈ t, c k * (x k + y k) ^ 2 =
      A + B + 2 * ∑ k ∈ t, c k * x k * y k := by
    simp only [A, B, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

/-- **The weighted `ℓ²` seminorm** `u ↦ (Σ_k c_k ‖T_k u‖²)^{1/2}`. -/
def l2SN (hw : ∀ x, 0 ≤ w x) {κ' : Type*} (t : Finset κ') (c : κ' → ℝ) (hc : ∀ k, 0 ≤ c k)
    (T : κ' → Op ι) : Seminorm ℂ (ι → ℂ) where
  toFun u := √(∑ k ∈ t, c k * nsq w (T k u))
  map_zero' := by simp [nsq]
  add_le' u v := by
    calc √(∑ k ∈ t, c k * nsq w (T k (u + v)))
        ≤ √(∑ k ∈ t, c k * (nrm w (T k u) + nrm w (T k v)) ^ 2) := by
          refine Real.sqrt_le_sqrt (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc k))
          rw [map_add, ← nrm_sq hw]
          exact pow_le_pow_left₀ (nrm_nonneg _) (nrm_add_le hw _ _) 2
      _ ≤ √(∑ k ∈ t, c k * nrm w (T k u) ^ 2) + √(∑ k ∈ t, c k * nrm w (T k v) ^ 2) :=
          sqrt_wsum_add_le t c _ _ hc
      _ = _ := by simp only [nrm_sq hw]
  neg' u := by simp only [map_neg, nsq_neg]
  smul' a u := by
    simp only [map_smul, nsq_smul]
    rw [show (∑ k ∈ t, c k * (‖a‖ ^ 2 * nsq w (T k u))) = ‖a‖ ^ 2 * ∑ k ∈ t, c k * nsq w (T k u) by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma l2SN_sq (hw : ∀ x, 0 ≤ w x) {κ' : Type*} (t : Finset κ') (c : κ' → ℝ) (hc : ∀ k, 0 ≤ c k)
    (T : κ' → Op ι) (u : ι → ℂ) :
    l2SN hw t c hc T u ^ 2 = ∑ k ∈ t, c k * nsq w (T k u) := by
  change √(∑ k ∈ t, c k * nsq w (T k u)) ^ 2 = _
  exact Real.sq_sqrt (sum_nonneg fun k _ => mul_nonneg (hc k) (nsq_nonneg hw _))

/-! ### The seminorms of the continuation rows -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ) {s : ℕ} {w' : AsgS Ω s → ℝ}
  (hw : ∀ x, 0 ≤ w' x) (Λ : LiftSys (AsgS Ω s) w')

/-- Index set of the input errors of a row: sign, and `J` (`none`), the parent (`some (none, κ)`)
or the candidate child `i` (`some (some i, κ)`) of recursion `κ`. -/
abbrev CIx (d : ℕ) := Bool × Option (Option (Fin d) × Bool)

lemma card_CIx : Fintype.card (CIx d) = 2 * (2 * d + 3) := by
  simp [CIx, Fintype.card_prod, Fintype.card_option]; ring

/-- The input-error operators at row `y`. -/
def calErr (y : List (Fin d)) : CIx d → Op (AsgS Ω s)
  | (σ', none) => Λ.err σ' (nJ c.Dw s (tβ P c χ t y))
  | (σ', some (none, false)) => Λ.err σ' (nY0 G s (tWf P c χ t y) (tβ P c χ t y))
  | (σ', some (none, true)) => Λ.err σ' (nY1 G s (c.vT P) (tWf P c χ t y) (tβ P c χ t y))
  | (σ', some (some i, false)) => Λ.err σ' (cY0 P s (tWf P c χ t y) (tβ P c χ t y) i)
  | (σ', some (some i, true)) => Λ.err σ' (cY1 P s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i)

/-- `D⁰_y`: the sum of the norms of all offset errors (parent, children, `J`; both signs). -/
def calD0 (y : List (Fin d)) : Seminorm ℂ (AsgS Ω s → ℂ) := sumSN hw univ (calErr P c χ t Λ y)

/-- `K(y_s, z)` on `S_*` (`0` at a missing site or off `S_*`). -/
def kW (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) (z : V) : ℝ :=
  match (tβ P c χ t y) with
  | none => 0
  | some bt => if z ∈ Sst then Away.Kle (Geom.onSet G Sst) d R₀ bt.1 z else 0

lemma kW_nonneg (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) (z : V) :
    0 ≤ kW P c χ t Sst R₀ y z := by
  unfold kW; rcases tβ P c χ t y with _ | bt
  · exact le_rfl
  · simp only; split_ifs
    · exact Away.Kle_nonneg _ _ _ _
    · exact le_rfl

/-- `Dx_y`: the extra term (eq:Jextra), both signs. -/
def calDx (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) : Seminorm ℂ (AsgS Ω s → ℂ) :=
  l2SN hw (univ : Finset (Bool × V)) (fun k => kW P c χ t Sst R₀ y k.2)
    (fun k => kW_nonneg P c χ t Sst R₀ y k.2) (fun k => Λ.err k.1 (maskS c.Dw ∅ k.2 s))

/-- **The seminorm of row `y`**: `D⁰_y + Dx_y`. -/
def calDs (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) : Seminorm ℂ (AsgS Ω s → ℂ) :=
  calD0 P c χ t hw Λ y + calDx P c χ t hw Λ Sst R₀ y

lemma calDs_sq_le (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) (u : AsgS Ω s → ℂ) :
    calDs P c χ t hw Λ Sst R₀ y u ^ 2 ≤
      2 * calD0 P c χ t hw Λ y u ^ 2 + 2 * calDx P c χ t hw Λ Sst R₀ y u ^ 2 := by
  simp only [calDs, Seminorm.coe_add, Pi.add_apply]
  nlinarith [sq_nonneg (calD0 P c χ t hw Λ y u - calDx P c χ t hw Λ Sst R₀ y u)]

lemma calDx_sq (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) (u : AsgS Ω s → ℂ) :
    calDx P c χ t hw Λ Sst R₀ y u ^ 2 =
      ∑ k : Bool × V, kW P c χ t Sst R₀ y k.2 * nsq w' (Λ.err k.1 (maskS c.Dw ∅ k.2 s) u) :=
  l2SN_sq hw _ _ _ _ u

lemma calD0_sq_le (y : List (Fin d)) (u : AsgS Ω s → ℂ) :
    calD0 P c χ t hw Λ y u ^ 2 ≤
      (2 * (2 * (d : ℝ) + 3)) * ∑ k, nsq w' (calErr P c χ t Λ y k u) := by
  have h := sumSN_sq_le hw univ (calErr P c χ t Λ y) u
  rw [card_univ, card_CIx] at h
  simpa [calD0] using h

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
