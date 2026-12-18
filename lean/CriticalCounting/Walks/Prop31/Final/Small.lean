import CriticalCounting.Walks.Prop31.Final.Atoms4

/-!
# Walks Prop 3.1, lane L18 (Final): the smallness of `β`, `α` and the perturbation size `γ`

Blueprint B4.4 ("Where the smallness of β, α enters": `γ₀ = β + Cα√P ≤ c/(4b)` and
`γ² = C(β² + α²P) ≤ 1/P`; "both are inverse polynomials with fixed exponents"). Lane L18-P's
perturbation size `γ = gamSel(…)` is an inverse polynomial in `L` (`γf_ge`), lane L17's (eq:car)
constant is `O(β² + α² R₀ L S)` (`carConst_le`), and `β ≤ L^{-C_β}` beats any inverse polynomial
`(c L^k)⁻¹` once `C_β ≥ k + 1` and `L ≥ c` (`le_inv_of_pow`).

## Main statements
`le_inv_of_pow`, `log2_succ_le`, `cγ`, `kγ`, **`γf_ge`**, **`carConst_le`**.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.HardCore.Walk

variable {d : ℕ} {L : ℝ}

/-- `β ≤ L^{-C_β}`, `C_β ≥ k+1`, `c ≤ L` give `β ≤ (c L^k)⁻¹`. -/
lemma le_inv_of_pow {β c : ℝ} {k Cβ : ℕ} (hL : 1 ≤ L) (hc0 : 0 < c) (hcL : c ≤ L)
    (hk : k + 1 ≤ Cβ) (hβ : β ≤ (L ^ Cβ)⁻¹) : β ≤ (c * L ^ k)⁻¹ := by
  refine hβ.trans (inv_anti₀ (by positivity) ?_)
  calc c * L ^ k ≤ L * L ^ k := mul_le_mul_of_nonneg_right hcL (pow_nonneg (by linarith) k)
    _ = L ^ (k + 1) := by ring
    _ ≤ L ^ Cβ := pow_le_pow_right₀ hL hk

lemma log2_succ_le {n : ℕ} (h : log ((n : ℝ) + 2) ≤ L) : (Nat.log 2 (n + 1) : ℝ) ≤ 2 * L := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) := by
    have := Nat.pow_log_le_self 2 (show n + 1 ≠ 0 by omega)
    exact_mod_cast this
  have h2 : (Nat.log 2 (n + 1) : ℝ) * log 2 ≤ log ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have h3 : log ((n + 1 : ℕ) : ℝ) ≤ log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have h4 := log_two_ge_half
  have h5 : (0 : ℝ) ≤ Nat.log 2 (n + 1) := Nat.cast_nonneg _
  nlinarith

/-- The constants of `γf_ge`. -/
def cCf (d : ℕ) (hd : 2 ≤ d) : ℝ := crC d hd * cbf d ^ (2 * d + 4)
def c4f (d : ℕ) : ℝ := 1 + 128 * d * (d + 1) * cbf d ^ 2
def cγ (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  max (cCf d hd ^ 6 * 10 * 4 * c4f d / gamC d) (4 * (cRinv d * cbf d))
def kγ (d : ℕ) : ℕ := 6 * (2 * (2 * d + 4)) + 2 + 1 + 4

lemma cγ_pos (hd : 2 ≤ d) : 0 < cγ d hd :=
  lt_of_lt_of_le (by have := cRinv_pos (d := d); have := one_le_cbf (d := d); positivity)
    (le_max_right _ _)

/-- **`γ` is an inverse polynomial**: `(c_γ L^{k_γ})⁻¹ ≤ γ`. -/
theorem γf_ge (hd : 2 ≤ d) (hL : 1 ≤ L) {n : ℕ} (hn : log ((n : ℝ) + 2) ≤ L) :
    (cγ d hd * L ^ kγ d)⁻¹ ≤ γf d hd L n := by
  have hcb := one_le_cbf (d := d)
  have hb1 := one_le_bf (d := d) L
  have hκ1 : κf d ≤ 1 := κf_le.trans (by norm_num)
  set b := bf d L
  set C := CRf d hd b
  have hC1 : 1 ≤ C := one_le_CRf hd b
  have hP1 : 1 ≤ P1f L := by have := four_le_P1f L; omega
  have hcc : 0 ≤ cM0 d b := cM0_nonneg hd (by linarith)
  -- `C ≤ cC L^{2(2d+4)}`
  have hCL : C ≤ cCf d hd * L ^ (2 * (2 * d + 4)) := by
    have h := (bf_PB' (d := d) hL).pow (bf_pos L).le (by linarith) (2 * d + 4)
    unfold PB at h
    calc C ≤ crC d hd * b ^ (2 * d + 4) := CcalR_cal_le hd hκ1 hb1
      _ ≤ crC d hd * (cbf d ^ (2 * d + 4) * L ^ (2 * (2 * d + 4))) :=
          mul_le_mul_of_nonneg_left h (crC_pos hd).le
      _ = _ := by unfold cCf; ring
  have hPL : (P1f L : ℝ) ≤ 10 * L ^ 2 := P1f_le hL
  have hKL : (Kf n : ℝ) + 1 ≤ 4 * L ^ 1 := by
    unfold Kf; push_cast
    have := log2_succ_le hn
    nlinarith
  have hcL : 1 + cM0 d b ≤ c4f d * L ^ 4 := by
    have h := cM0_PB (d := d) hd hL
    unfold PB at h
    have : 1 ≤ L ^ 4 := one_le_pow₀ hL
    unfold c4f; nlinarith
  have hg := gamStar_ge_poly hd (lt_of_lt_of_le zero_lt_one hC1) hP1 hcc hCL hPL hKL hcL
  have hgc := gamC_pos hd
  have hcC : 0 < cCf d hd := by unfold cCf; have := crC_pos hd; positivity
  have hc4 : 0 < c4f d := by unfold c4f; positivity
  have hLk : 0 < L ^ kγ d := by positivity
  refine le_gamSel ?_ ?_
  · refine le_trans ?_ hg
    rw [div_div]
    rw [show 6 * (2 * (2 * d + 4)) + 2 + 1 + 4 = kγ d by rfl]
    have hX : 0 < cCf d hd ^ 6 * 10 * 4 * c4f d := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by have := cγ_pos hd; positivity) (by positivity)]
    have h1 : cCf d hd ^ 6 * 10 * 4 * c4f d / gamC d ≤ cγ d hd := le_max_left _ _
    rw [div_le_iff₀ hgc] at h1
    have hL0 : 0 ≤ L ^ kγ d := hLk.le
    nlinarith
  · rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by have := cRinv_pos (d := d); positivity)
    have h1 : 4 * (cRinv d * cbf d) ≤ cγ d hd := le_max_right _ _
    have hb : b ≤ cbf d * L ^ 2 := bf_PB' (d := d) hL
    have hL2k : L ^ 2 ≤ L ^ kγ d := pow_le_pow_right₀ hL (by unfold kγ; omega)
    have hcR := cRinv_pos (d := d)
    calc 4 * (cRinv d * b) ≤ 4 * (cRinv d * (cbf d * L ^ 2)) := by gcongr
      _ = 4 * (cRinv d * cbf d) * L ^ 2 := by ring
      _ ≤ cγ d hd * L ^ kγ d := mul_le_mul h1 hL2k (by positivity) (cγ_pos hd).le

/-- The constants of `carConst_le`. -/
def cCar1 (d : ℕ) : ℝ := 2 * (2 * (2 * (d : ℝ) + 3)) ^ 2 * d
def cCar2 (d : ℕ) : ℝ := 8 * (2 * (2 * (d : ℝ) + 3)) ^ 2 + 16 * bubbleConst d

/-- **The (eq:car) constant** with `γ_J = 2α√S`, `B = S`: `≤ c₁β² + c₂α²(R₀+1)LS`. -/
lemma carConst_le {V : Type} [Fintype V] (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L)
    {α β R₀ S : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R₀) :
    Ctx'.carConst (V := V) (d := d) (α := α) β (2 * α * √S) R₀ S ≤
      cCar1 d * β ^ 2 + cCar2 d * α ^ 2 * (R₀ + 1) * L * S := by
  unfold Ctx'.carConst cCar1 cCar2
  have hell := Geom.ell_le_L hL
  have hL1 : 1 ≤ L := by linarith [Geom.two_le_L hL]
  have hK := (Geom.bubbleConst_pos d).le
  have hγ : (2 * α * √S) ^ 2 = 4 * α ^ 2 * S := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS]; ring
  rw [hγ]
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have h1 : (R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V)) ≤ (R₀ + 1) * (bubbleConst d * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hell hK) (by linarith)
  have h2 : S ≤ (R₀ + 1) * L * S := by
    have : 1 ≤ (R₀ + 1) * L := by nlinarith
    nlinarith
  have hc : 0 ≤ (2 * (2 * (d : ℝ) + 3)) ^ 2 := sq_nonneg _
  have t1 : 2 * ((2 * (2 * (d : ℝ) + 3)) ^ 2 * (4 * α ^ 2 * S)) ≤
      8 * (2 * (2 * (d : ℝ) + 3)) ^ 2 * α ^ 2 * (R₀ + 1) * L * S := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hα2)
    nlinarith
  have t2 : 2 * (2 * (4 * α ^ 2 * ((R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V))) * S)) ≤
      16 * bubbleConst d * α ^ 2 * (R₀ + 1) * L * S := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hS) hα2
    nlinarith
  nlinarith

end CriticalCounting.Walks.Prop31.Final
