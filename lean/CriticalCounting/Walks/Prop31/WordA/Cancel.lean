import CriticalCounting.Walks.Prop31.WordA.HFac

/-!
# Walks Prop 3.1, lane L16: (eq:cancel) at one node, abstract form (B4.2.4)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):

> For an ordinary index `t` and the candidate slot `i`,
> `‖(d̃_t + d̃_{ti}) u‖ ⪯ b'_t`, `b'_t ⪯ M_t`, where `b'_t = √S'_t` and `S'` is from Lemma 7.1.
> This follows by writing both changes through the conversion factors
> `e^{−h(X)} ∫_0^1 ℓ'((1−s)Y⁰ + sY¹) ds`, which equal `ℓ'(y_*)` at neutrality.

Blueprint B4.2.4: `±(d̃_t + d̃_{t,i})u = c_*(Z_t − Z_{t,i}) + (c̃_t − c_*)Z_t − (c̃_{t,i} − c_*)Z_t −
(c̃_{t,i} − c_*)(Z_{t,i} − Z_t)`, each `(c̃ − c_*) Z` bounded by `P(‖X Z‖ + offset errors on Z)`.

## Main statements (L7's model; one similarity `Ψ`)
* **`conv_star_apply_le`** (K): for the conversion factor `c = m(Y⁰,Y¹) e^{−h}` of a node,
  `‖(c̃ − m_*) w‖ ≤ K_c (‖|X| w‖ + ‖(Ỹ⁰ − Y⁰)w‖ + ‖(Ỹ¹ − Y¹)w‖)`,
  `K_c = 64e⁵b²·2K_T + 256 b³` (from (K1) `mdiv_star_apply_le`, (K2) `expH_one_apply_le`).
* `lift_dLog_eq`: `d̃ x = c̃ (W̃ x)`.
* **`cancel_abstract`**: for a parent `(Y⁰,Y¹)` and a candidate child `(y⁰,y¹)` (all `InpOK`),
  `w = W̃x`, `w_i = W̃_i x`:
  `‖d̃x + d̃_i x‖ ≤ (4 + C_m'·64e⁵b²) ‖w + w_i‖ + K_c(‖|X| w‖ + e⁰ + e¹) + K_c(‖|X_i| w‖ + e⁰_i + e¹_i)`
  (`C_m' ≥ ‖m̃_i‖`, `e = ‖(Ỹ − Y)w‖`).

## Deviations
The parent factor is taken at the node's own compared angles (`c(X_t)`, `d_t = c(X_t) W_t` holds
pointwise also when the site is blocked), so the parent offset `|X_t|` and the parent's own input
errors enter; the paper/B4 use the live-parent formula in the child offsets. The two are
equivalent for the row of Lemma 7.1 once `|X_t| ≲ B` (B4.0.4 + Gibbs) and the seminorm `D`
contains the node's own input errors (an enlargement that keeps (eq:car)); see `CancelCtx.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Sec8.Holo

variable {d : ℕ}

lemma norm_mStar_le (d : ℕ) : ‖mStar d‖ ≤ 2 := by
  unfold mStar
  rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp, ← Complex.ofReal_tanh, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := Real.abs_tanh_lt_one (yStar d)
  nlinarith [abs_nonneg (Real.tanh (yStar d))]

/-- `K_c = 64e⁵b²·2K_T + 256 b³`. -/
def Kc (d : ℕ) (b : ℝ) : ℝ := 64 * Real.exp 5 * b ^ 2 * (2 * KT d) + 2 * (128 * b ^ 3)

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-- The conversion factor `c = m(Y⁰,Y¹) e^{−h(X)}` of a node. -/
def convF (d : ℕ) (κ₀ b : ℝ) (Y0 Y1 : ι → ℝ) : ι → ℂ := fun a =>
  ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) *
    ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℝ) : ℂ)

/-- **(K)**: `‖(c̃ − m_*) w‖ ≤ K_c (‖|X| w‖ + ‖(Ỹ⁰ − Y⁰)w‖ + ‖(Ỹ¹ − Y¹)w‖)`. -/
theorem conv_star_apply_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀)
    (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ}
    (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) (w : E) :
    ‖(liftCLM Ψ (convF d κ₀ b Y0 Y1) - mStar d • 1) w‖ ≤
      Kc d b * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) := by
  have hγ4 : γ ≤ 1 / 4 := hγ.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  set M := liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))
  set Eh := liftCLM Ψ (fun a => ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d)
    (Y1 a - yStar d)) : ℝ) : ℂ))
  have hc : liftCLM Ψ (convF d κ₀ b Y0 Y1) = Eh * M := by
    rw [show convF d κ₀ b Y0 Y1 = fun a =>
        ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d) (Y1 a - yStar d)) : ℝ) : ℂ) *
          ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) from by funext a; simp only [convF]; ring,
      liftCLM_mul]
  have hsplit : (liftCLM Ψ (convF d κ₀ b Y0 Y1) - mStar d • 1) w =
      Eh ((M - mStar d • 1) w) + mStar d • ((Eh - 1) w) := by
    rw [hc]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub]
    abel
  have hM : (M - mStar d • 1) = liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) -
      mStar d) := by
    rw [show (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) - mStar d) = fun a =>
        ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) + (-mStar d) from by funext a; ring,
      liftCLM_add, liftCLM_const]
    simp only [M, sub_eq_add_neg]
    congr 1
    exact (neg_smul _ _).symm
  rw [hsplit]
  have hK1 := mdiv_star_apply_le (d := d) Ψ hγ4 h0 h1 w
  have hK2 := expH_one_apply_le Ψ hd hκ hκ5 hb hγ h0 h1 w
  have hE := lift_expH_le Ψ hd (-1) hκ (by linarith) hb hγ h0 h1
  rw [abs_neg, abs_one, mul_one] at hE
  set R := ‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w
  have hR : 0 ≤ R := by have := errA_nonneg Ψ Y0 w; have := errA_nonneg Ψ Y1 w; positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have t1 : ‖Eh ((M - mStar d • 1) w)‖ ≤ 64 * Real.exp 5 * b ^ 2 * (2 * KT d * R) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hE ?_ (norm_nonneg _)
      (by positivity))
    rw [hM]; exact hK1
  have t2 : ‖mStar d‖ * ‖(Eh - 1) w‖ ≤ 2 * (128 * b ^ 3 * R) :=
    mul_le_mul (norm_mStar_le d) hK2 (norm_nonneg _) (by norm_num)
  calc _ ≤ 64 * Real.exp 5 * b ^ 2 * (2 * KT d * R) + 2 * (128 * b ^ 3 * R) := add_le_add t1 t2
    _ = Kc d b * R := by unfold Kc; ring

/-- `d̃ x = c̃ (W̃ x)` (pointwise `ℓ(Y¹) − ℓ(Y⁰) = c · W`). -/
lemma lift_dLog_eq (Ψ : E ≃L[ℂ] E) (κ₀ b : ℝ) (Y0 Y1 : ι → ℝ) (x : E) :
    liftCLM Ψ (fun a => (dLog (Y0 a) (Y1 a) : ℂ)) x =
      liftCLM Ψ (convF d κ₀ b Y0 Y1) (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x) := by
  rw [← ContinuousLinearMap.mul_apply, ← liftCLM_mul]
  congr 2; funext a
  rw [dLog_eq d κ₀ b]; simp only [convF]; push_cast; ring

/-- `‖c̃ − m_*‖ ≤ C_m' · 64e⁵b² + 2` given `‖m̃‖ ≤ C_m'`. -/
lemma conv_star_norm_le (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1)
    {Cm : ℝ} (hm : ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ Cm) :
    ‖liftCLM Ψ (convF d κ₀ b Y0 Y1) - mStar d • 1‖ ≤ Cm * (64 * Real.exp 5 * b ^ 2) + 2 := by
  have hE := lift_expH_le Ψ hd (-1) hκ hκ1 hb hγ h0 h1
  rw [abs_neg, abs_one, mul_one] at hE
  have hc : liftCLM Ψ (convF d κ₀ b Y0 Y1) =
      liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ)) *
        liftCLM Ψ (fun a => ((Real.exp ((-1) * calH κ₀ b (Y0 a - yStar d)
          (Y1 a - yStar d)) : ℝ) : ℂ)) := by
    rw [← liftCLM_mul]; rfl
  rw [hc]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hm hE (norm_nonneg _) ((norm_nonneg _).trans hm))) ?_)
  rw [norm_smul]
  refine (mul_le_mul (norm_mStar_le d) ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num)).trans ?_
  norm_num

/-- **(eq:cancel), abstract form.** -/
theorem cancel_abstract (Ψ : E ≃L[ℂ] E) (hd : 2 ≤ d) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀)
    (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b) (hγ : γ ≤ 1 / (8 * b)) {Y0 Y1 y0 y1 : ι → ℝ}
    (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) (g0 : InpOK Ψ γ y0) (g1 : InpOK Ψ γ y1)
    {Cm : ℝ} (hm : ‖liftCLM Ψ (fun a => ((Join.mDiv (y0 a) (y1 a) : ℝ) : ℂ))‖ ≤ Cm) (x : E) :
    ‖liftCLM Ψ (fun a => (dLog (Y0 a) (Y1 a) : ℂ)) x +
        liftCLM Ψ (fun a => (dLog (y0 a) (y1 a) : ℂ)) x‖ ≤
      (4 + Cm * (64 * Real.exp 5 * b ^ 2)) *
          ‖liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x +
            liftCLM Ψ (fun a => (calW d κ₀ b (y0 a) (y1 a) : ℂ)) x‖ +
        Kc d b * (‖diagCLM (absX d Y0 Y1) (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)‖
          + errA Ψ Y0 (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)
          + errA Ψ Y1 (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)) +
        Kc d b * (‖diagCLM (absX d y0 y1) (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)‖
          + errA Ψ y0 (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)
          + errA Ψ y1 (liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x)) := by
  set w := liftCLM Ψ (fun a => (calW d κ₀ b (Y0 a) (Y1 a) : ℂ)) x
  set wi := liftCLM Ψ (fun a => (calW d κ₀ b (y0 a) (y1 a) : ℂ)) x
  set C := liftCLM Ψ (convF d κ₀ b Y0 Y1)
  set Ci := liftCLM Ψ (convF d κ₀ b y0 y1)
  rw [lift_dLog_eq Ψ κ₀ b Y0 Y1 x, lift_dLog_eq Ψ κ₀ b y0 y1 x]
  have e : C w + Ci wi = mStar d • (w + wi) + (C - mStar d • 1) w + (Ci - mStar d • 1) (w + wi) -
      (Ci - mStar d • 1) w := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, smul_add]
    abel
  rw [e]
  have hK := conv_star_apply_le Ψ hd hκ hκ5 hb hγ h0 h1 w
  have hKi := conv_star_apply_le Ψ hd hκ hκ5 hb hγ g0 g1 w
  have hCi := conv_star_norm_le Ψ hd hκ (by linarith) hb hγ g0 g1 hm
  have hn1 : ‖mStar d • (w + wi)‖ ≤ 2 * ‖w + wi‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_mStar_le d) (norm_nonneg _)
  have hn2 : ‖(Ci - mStar d • 1) (w + wi)‖ ≤ (Cm * (64 * Real.exp 5 * b ^ 2) + 2) * ‖w + wi‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hCi (norm_nonneg _))
  calc ‖mStar d • (w + wi) + (C - mStar d • 1) w + (Ci - mStar d • 1) (w + wi) -
        (Ci - mStar d • 1) w‖
      ≤ ‖mStar d • (w + wi)‖ + ‖(C - mStar d • 1) w‖ + ‖(Ci - mStar d • 1) (w + wi)‖ +
          ‖(Ci - mStar d • 1) w‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * ‖w + wi‖ + Kc d b * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) +
          (Cm * (64 * Real.exp 5 * b ^ 2) + 2) * ‖w + wi‖ +
          Kc d b * (‖diagCLM (absX d y0 y1) w‖ + errA Ψ y0 w + errA Ψ y1 w) := by
        gcongr
    _ = _ := by ring

end Lifted

end CriticalCounting.Walks.Prop31.WordA
