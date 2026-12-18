import CriticalCounting.Walks.Prop31.Transport.Local

/-!
# Transport/Prime: (eq:prime) at one row

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, proof of Lemma 7.1):

> Also, for `Z' = E_i K_i Z_i`,
>   `‖Z − Z'‖ ≤ C(D(Z) + γ e),   |‖Z‖² − ‖Z'‖²| ≤ η e² + C_η D(Z)²`                   (eq:prime)
> by the same bound on the last term of (eq:square).

(Used in §9.1 with a tolerance `η` of order `1/P₁`.)  Explicit constants, with `D(u) ≤ γ‖u‖`
at the row (`F5`, a consequence of (eq:car)), `C ≥ 1`, `0 < c ≤ 1`, `0 ≤ γ ≤ 1`:
* `local_prime1`: `‖Z − Z'‖ ≤ C D(Z) + C γ (2 + c^{-1/2}) e`;
* `local_prime2`: for `0 < η ≤ 1`, `12 C γ ≤ η`,
  `|‖Z‖² − ‖Z'‖²| ≤ (η + 2 C² γ² (2 + c^{-1/2})²) e² + (22 C²/η + 2 C²) D(Z)²`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
variable {w : ι → ℝ} {R : Row d ι} {z : ι → ℂ} {zc : Fin d → ι → ℂ} {C c γ : ℝ}

lemma nrm_sum_le (hw : ∀ x, 0 ≤ w x) {κ : Type*} (s : Finset κ) (u : κ → ι → ℂ) :
    nrm w (∑ k ∈ s, u k) ≤ ∑ k ∈ s, nrm w (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm, nsq_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (nrm_add_le hw _ _).trans (by linarith)

lemma nrm_vavg_le (hw : ∀ x, 0 ≤ w x) (u : Fin d → ι → ℂ) :
    nrm w (vavg u) ≤ (∑ i, nrm w (u i)) / d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have e : nrm w (vavg u) = (d : ℝ)⁻¹ * nrm w (∑ i, u i) := by
    unfold vavg nrm
    rw [nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_inv,
      Complex.norm_natCast]
  rw [e, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (nrm_sum_le hw _ _) (by positivity)

lemma RowHyp.nrm_B_le (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hc : 0 < c) (u : ι → ℂ) :
    nrm w (dg R.B u) ≤ (√c)⁻¹ * nrm w u := by
  refine nrm_le_of_nsq_le hw (by positivity) ?_
  rw [nsq_dg, inv_pow, Real.sq_sqrt hc.le, nsq_eq_qf_one, ← qf_smul]
  refine qf_mono hw (fun x => ?_) u
  simp only [Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have h1 := h.cB_le x
  have h2 : 0 ≤ R.K2 x := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hcb : c * (R.B x * R.B x) ≤ 1 := by nlinarith
  calc R.B x * R.B x = c⁻¹ * (c * (R.B x * R.B x)) := by field_simp
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hc.le)
    _ = c⁻¹ := mul_one _

/-- (eq:prime), first half. -/
lemma local_prime1 (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hγ0 : 0 ≤ γ)
    (hDle : ∀ u, R.D u ≤ γ * nrm w u) (hz : z = vavg fun i => R.op i (zc i)) :
    nrm w (z - vavg fun i => dg (R.K i) (zc i)) ≤
      C * R.D z + C * γ * (2 + (√c)⁻¹) * √(eSq w R z zc) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsplit : z - vavg (fun i => dg (R.K i) (zc i)) =
      R.Abar z + vavg fun i => R.A i (zc i - z) := by
    conv_lhs => rw [hz]
    simp only [Row.op, Row.Abar, map_sub]
    rw [vavg_add, vavg_sub]; abel
  rw [hsplit]
  set e := √(eSq w R z zc)
  set N := (∑ i, nsq w (zc i - z)) / d
  have hN0 : 0 ≤ N := div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le
  have hb2 : nsq w (dg R.B z) ≤ eSq w R z zc := by unfold eSq; linarith
  have hb : nrm w (dg R.B z) ≤ e := Real.sqrt_le_sqrt hb2
  have hes : (∑ i, nrm w (zc i - z)) / d ≤ e := by
    have h1 := avg_nrm_sq_le hw z zc
    have h2 : N ≤ eSq w R z zc := by unfold eSq; linarith [nsq_nonneg hw (dg R.B z)]
    have h0 : 0 ≤ (∑ i, nrm w (zc i - z)) / d :=
      div_nonneg (sum_nonneg fun i _ => nrm_nonneg _) hd.le
    exact Real.le_sqrt_of_sq_le (h1.trans h2)
  have hC0 : 0 ≤ C := by linarith
  -- the two pieces
  have t1 : nrm w (R.Abar z) ≤ C * (R.D z + γ * nrm w (dg R.B z)) := by
    refine (nrm_vavg_le hw _).trans ?_
    rw [div_le_iff₀ hd]
    calc ∑ i, nrm w (R.A i z) ≤ ∑ _i : Fin d, C * (R.D z + γ * nrm w (dg R.B z)) :=
          sum_le_sum fun i _ => h.nrm_A_le i z
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have t2 : nrm w (vavg fun i => R.A i (zc i - z)) ≤
      C * γ * (1 + (√c)⁻¹) * ((∑ i, nrm w (zc i - z)) / d) := by
    refine (nrm_vavg_le hw _).trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hd, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 := h.nrm_A_le i (zc i - z)
    have h2 := hDle (zc i - z)
    have h3 := h.nrm_B_le hw hc (zc i - z)
    have h4 := nrm_nonneg (w := w) (zc i - z)
    have : R.D (zc i - z) + γ * nrm w (dg R.B (zc i - z)) ≤
        γ * (1 + (√c)⁻¹) * nrm w (zc i - z) := by nlinarith
    nlinarith
  refine (nrm_add_le hw _ _).trans ?_
  have hsc : 0 ≤ (√c)⁻¹ := by positivity
  have k1 : C * γ * nrm w (dg R.B z) ≤ C * γ * e := mul_le_mul_of_nonneg_left hb (by positivity)
  have k2 : C * γ * (1 + (√c)⁻¹) * ((∑ i, nrm w (zc i - z)) / d) ≤ C * γ * (1 + (√c)⁻¹) * e :=
    mul_le_mul_of_nonneg_left hes (by positivity)
  nlinarith

/-- (eq:prime), second half. -/
lemma local_prime2 (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hDle : ∀ u, R.D u ≤ γ * nrm w u) (hz : z = vavg fun i => R.op i (zc i))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hγ : 12 * C * γ ≤ η) :
    |nsq w z - nsq w (vavg fun i => dg (R.K i) (zc i))| ≤
      (η + 2 * (C * γ * (2 + (√c)⁻¹)) ^ 2) * eSq w R z zc +
        (22 * (C ^ 2 / η) + 2 * C ^ 2) * R.D z ^ 2 := by
  set X := vavg fun i => R.A i (zc i)
  have hX : vavg (fun i => dg (R.K i) (zc i)) = z - X := by
    conv_rhs => rw [hz]
    simp only [X, Row.op]; rw [vavg_add]; abel
  have hnorm : nsq w z - nsq w (z - X) = 2 * (ip w z X).re - nsq w X := by
    rw [nsq_sub]; ring
  rw [hX, hnorm]
  have hcross := local_cross (zc := zc) (z := z) hw h hC hη hη1 hγ
  have hp1 := local_prime1 hw h hC hc hγ0 hDle hz
  have hzX : z - (z - X) = X := by abel
  rw [hX, hzX] at hp1
  have he0 : 0 ≤ eSq w R z zc := by
    unfold eSq
    exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _))
      (nsq_nonneg hw _)
  have hX2 : nsq w X ≤ 2 * C ^ 2 * R.D z ^ 2 +
      2 * (C * γ * (2 + (√c)⁻¹)) ^ 2 * eSq w R z zc := by
    have hD0 := apply_nonneg R.D z
    have hn := nrm_nonneg (w := w) X
    have hsq : nsq w X ≤ (C * R.D z + C * γ * (2 + (√c)⁻¹) * √(eSq w R z zc)) ^ 2 :=
      nsq_le_of_nrm_le hw hp1
    have hs := Real.sq_sqrt he0
    nlinarith [sq_nonneg (C * R.D z - C * γ * (2 + (√c)⁻¹) * √(eSq w R z zc))]
  have hX0 := nsq_nonneg hw X
  rw [abs_le]; constructor
  · have := neg_abs_le (2 * (ip w z X).re); nlinarith
  · have := le_abs_self (2 * (ip w z X).re); nlinarith

end CriticalCounting.Walks.Prop31.Transport
