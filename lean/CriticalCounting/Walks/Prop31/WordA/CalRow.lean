import CriticalCounting.Walks.Prop31.WordA.FCx
import CriticalCounting.Walks.Prop31.Moment.Calib

/-!
# Walks Prop 3.1, lane L16: analytic data of the calibrated rows (B4.1.6)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1):

> The calibrated row has `K_i = (1 − J²) b_i e^{h(X) − h(X_i)}`. [...] The functions are analytic on
> a polynomially thin tube about the real box; at neutrality `K_i = 1`, and the slot mean has
> vanishing derivative there, because `K̄ ≤ 1 = K̄(0)` on the real box. So the analytic observation
> gives (eq:pert) with a polynomial constant.

Blueprint B4.1.6 (with R-B4a MINOR 1, 2): `K_i(y, y', J) = (1 − J²) b_i(y,y')
exp(h(F(y) − y_*, F(y') − y_*) − h(y_i − y_*, y'_i − y_*))` on `N = 2d + 1` inputs (L8's coordinates
`iy, iy', iJ`); input tube `r_cal = min(r_Ch, r_F/2, 1/(4b(K_F + 1)))` (so both arguments of `h`
have `|Im| ≤ 1/(4b)`); (H0) `K_i(n_Ch) = 1`; (H1) `D K̄(n_Ch) = 0` by the real maximum
(`realcal_live`); bound `M = M_Ch e^{10κ₀}` (fixed).

## Main statements
* `ThinX`, `radC_re_pos'`, `norm_hC_le'` (`‖h‖ ≤ 5κ₀` on the thin set).
* `kcal`, `rcal`, `Ucal` (open), `polyRect_sub_Ucal`, `analyticOnNhd_kcal`, `norm_kcal_le`.
* `kcal_ofReal`: at real points `kcal = calibK` (L10's calibrated row).
* `kcal_nCh` (H0), `fderiv_kcalbar_nCh` (H1).
* **`cal_AOIn`**: `AOIn (loCh d) (hiCh d) (rcal d b) (calTD hd b) (Ucal d b) (kcal d κ₀ b)
  (Mch d hd · e²) 1 0 0` for `0 < κ₀ ≤ kap d`, `b ≥ 1`.

## Deviations
`r_F, K_F, M_Ch` are fixed existential constants (compactness), as in L8.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Sec8.Holo
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.AngularLoss
  CriticalCounting.AngularLoss.RealPair CriticalCounting.AngularLoss.Chord

/-! ### `h` on thin sets -/

/-- A complex offset with `|Re X| ≤ 9/4`, `|Im X| ≤ 1/(4b)`. -/
structure ThinX (b : ℝ) (X : ℂ) : Prop where
  re : |X.re| ≤ 9 / 4
  im : |X.im| ≤ 1 / (4 * b)

lemma radC_re_pos' {b : ℝ} (hb : 1 ≤ b) {X₁ X₂ : ℂ} (h1 : ThinX b X₁) (h2 : ThinX b X₂) :
    0 < (radC b X₁ X₂).re := by
  rw [radC_re]
  have hb0 : 0 < b := by linarith
  have e1 : X₁.im ^ 2 ≤ (1 / (4 * b)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.im 2
  have e2 : X₂.im ^ 2 ≤ (1 / (4 * b)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.im 2
  have hb2 : b ^ 2 * (1 / (4 * b)) ^ 2 = 1 / 16 := by field_simp; ring
  have : b ^ 2 * (X₁.im ^ 2 + X₂.im ^ 2) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg b)
    nlinarith
  nlinarith [sq_nonneg X₁.re, sq_nonneg X₂.re, sq_nonneg b]

lemma norm_thin_le {b : ℝ} (hb : 1 ≤ b) {X : ℂ} (h : ThinX b X) : ‖X‖ ≤ 5 / 2 := by
  refine (norm_le_abs_re_add_abs_im X).trans ?_
  have : 1 / (4 * b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith [h.re, h.im]

lemma norm_hC_le' {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hb : 1 ≤ b) {X₁ X₂ : ℂ} (h1 : ThinX b X₁)
    (h2 : ThinX b X₂) : ‖hC κ₀ b X₁ X₂‖ ≤ 5 * κ₀ := by
  have hX1 := norm_thin_le hb h1
  have hX2 := norm_thin_le hb h2
  have hrad : ‖radC b X₁ X₂‖ ≤ (4 * b) ^ 2 := by
    refine (norm_radC_le _ _ _).trans ?_
    have a0 : ‖X₁‖ ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX1 2
    have a1 : ‖X₂‖ ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX2 2
    nlinarith [sq_nonneg b]
  have hsq : ‖radC b X₁ X₂ ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ 4 * b := by
    rw [norm_cpow_real, ← Real.sqrt_eq_rpow]
    calc √‖radC b X₁ X₂‖ ≤ √((4 * b) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 4 * b := Real.sqrt_sq (by linarith)
  unfold hC
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2' : ‖radC b X₁ X₂ ^ ((1 / 2 : ℝ) : ℂ) - 1‖ ≤ 4 * b + 1 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  calc κ₀ / b * ‖radC b X₁ X₂ ^ ((1 / 2 : ℝ) : ℂ) - 1‖ ≤ κ₀ / b * (4 * b + 1) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = 4 * κ₀ + κ₀ / b := by field_simp
    _ ≤ 5 * κ₀ := by
        have : κ₀ / b ≤ κ₀ := div_le_self hκ hb
        linarith

lemma differentiableAt_hC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ₀ b : ℝ)
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (hpos : 0 < (radC b (f x) (g x)).re) :
    DifferentiableAt ℂ (fun x => hC κ₀ b (f x) (g x)) x := by
  unfold hC
  have hr : DifferentiableAt ℂ (fun x => radC b (f x) (g x)) x := by
    unfold radC; fun_prop
  exact (differentiableAt_const _).mul ((hr.cpow_const (Or.inl hpos)).sub (differentiableAt_const _))

lemma continuousOn_radC_FC (d : ℕ) (b : ℝ) :
    ContinuousOn (fun ζ : Fin (2 * d + 1) → ℂ =>
      (radC b (FC d (yOf ζ) - yStar d) (FC d (y'Of ζ) - yStar d)).re)
      {ζ | yOf ζ ∈ DomF d ∧ y'Of ζ ∈ DomF d} := by
  intro ζ hζ
  refine (Complex.continuous_re.continuousAt.comp ?_).continuousWithinAt
  have h1 : ContinuousAt (fun ζ : Fin (2 * d + 1) → ℂ => FC d (yOf ζ)) ζ :=
    (differentiableAt_FC hζ.1).continuousAt.comp
      (continuous_pi fun k => continuous_apply (iy k)).continuousAt
  have h2 : ContinuousAt (fun ζ : Fin (2 * d + 1) → ℂ => FC d (y'Of ζ)) ζ :=
    (differentiableAt_FC hζ.2).continuousAt.comp
      (continuous_pi fun k => continuous_apply (iy' k)).continuousAt
  unfold radC
  exact continuousAt_const.add (continuousAt_const.mul
    (((h1.sub continuousAt_const).pow 2).add ((h2.sub continuousAt_const).pow 2)))

/-! ### The calibrated row -/

variable (d : ℕ)

/-- `h` at the live-parent offsets `(F(y) − y_*, F(y') − y_*)`. -/
def hPar (κ₀ b : ℝ) (ζ : Fin (2 * d + 1) → ℂ) : ℂ :=
  hC κ₀ b (FC d (yOf ζ) - yStar d) (FC d (y'Of ζ) - yStar d)

/-- `h` at the child offsets `(y_i − y_*, y'_i − y_*)`. -/
def hCh (κ₀ b : ℝ) (i : Fin d) (ζ : Fin (2 * d + 1) → ℂ) : ℂ :=
  hC κ₀ b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)

/-- **The calibrated row** `K_i = (1 − J²) b_i e^{h(X) − h(X_i)}`. -/
def kcal (κ₀ b : ℝ) (i : Fin d) (ζ : Fin (2 * d + 1) → ℂ) : ℂ :=
  kch d i ζ * Complex.exp (hPar d κ₀ b ζ - hCh d κ₀ b i ζ)

/-- The input tube width `r_cal = min(r_Ch, r_F/2, 1/(4b(K_F+1)))`. -/
def rcal (b : ℝ) : ℝ := min (rCh d) (min (rF d / 2) (1 / (4 * b * (KF d + 1))))

/-- The open domain of the calibrated row. -/
def Ucal (b : ℝ) : Set (Fin (2 * d + 1) → ℂ) :=
  {ζ | ζ ∈ UCh d ∧ (yOf ζ ∈ DomF d ∧ y'Of ζ ∈ DomF d) ∧
    0 < (radC b (FC d (yOf ζ) - yStar d) (FC d (y'Of ζ) - yStar d)).re ∧
    ∀ i, 0 < (radC b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)).re}

variable {d}

lemma rcal_pos {b : ℝ} (hb : 1 ≤ b) : 0 < rcal d b := by
  have h1 := rCh_pos d; have h2 := rF_pos (d := d); have h3 := KF_nonneg (d := d)
  unfold rcal
  refine lt_min h1 (lt_min (by linarith) (by positivity))

lemma rcal_le_rCh (b : ℝ) : rcal d b ≤ rCh d := min_le_left _ _
lemma rcal_le_rF (b : ℝ) : rcal d b ≤ rF d / 2 := (min_le_right _ _).trans (min_le_left _ _)
lemma rcal_le_inv (b : ℝ) : rcal d b ≤ 1 / (4 * b * (KF d + 1)) :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma KF_rcal_le {b : ℝ} (hb : 1 ≤ b) : KF d * rcal d b ≤ 1 / (4 * b) ∧ rcal d b ≤ 1 / (4 * b) := by
  have hK := KF_nonneg (d := d)
  have hr := rcal_le_inv (d := d) b
  have hr0 := (rcal_pos (d := d) hb).le
  have hb0 : 0 < b := by linarith
  have e : (KF d + 1) * rcal d b ≤ 1 / (4 * b) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith
  constructor <;> nlinarith

lemma rcal_le_quarter {b : ℝ} (hb : 1 ≤ b) : rcal d b ≤ 1 / 4 :=
  (KF_rcal_le (d := d) hb).2.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)

lemma yOf_mem {r : ℝ} {ζ : Fin (2 * d + 1) → ℂ} (hζ : ζ ∈ polyRect (loCh d) (hiCh d) r) :
    yOf ζ ∈ polyRect (lo0 d) (hi2 d) r := fun k => by
  have := hζ (iy k); simpa [loCh, hiCh, iy_lt k, lo0, hi2, yOf] using this

lemma y'Of_mem {r : ℝ} {ζ : Fin (2 * d + 1) → ℂ} (hζ : ζ ∈ polyRect (loCh d) (hiCh d) r) :
    y'Of ζ ∈ polyRect (lo0 d) (hi2 d) r := fun k => by
  have := hζ (iy' k); simpa [loCh, hiCh, iy'_lt k, lo0, hi2, y'Of] using this

lemma coord_thin (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) {ζ : Fin (2 * d + 1) → ℂ}
    (hζ : ζ ∈ polyRect (loCh d) (hiCh d) (rcal d b)) (l : Fin (2 * d + 1)) (hl : (l : ℕ) < 2 * d) :
    ThinX b (ζ l - yStar d) := by
  have hy0 := yStar_pos hd
  have hy2 := yStar_lt_two hd
  have hq := rcal_le_quarter (d := d) hb
  have hi := (KF_rcal_le (d := d) hb).2
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hζ l
  simp only [loCh, hiCh, if_pos hl] at a1 a2
  refine ⟨?_, ?_⟩ <;> simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

lemma FC_thin (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) {w : Fin d → ℂ}
    (hw : w ∈ polyRect (lo0 d) (hi2 d) (rcal d b)) : ThinX b (FC d w - yStar d) := by
  obtain ⟨h1, h2⟩ := FC_tube_facts hd (rcal_pos hb).le (rcal_le_rF b) hw
  have hK := KF_rcal_le (d := d) hb
  have : 1 / (4 * b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨by linarith, h1.trans hK.1⟩

lemma polyRect_sub_Ucal (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) :
    polyRect (loCh d) (hiCh d) (rcal d b) ⊆ Ucal d b := by
  intro ζ hζ
  have hrF : polyRect (lo0 d) (hi2 d) (rcal d b) ⊆ DomF d :=
    (polyRect_mono ((rcal_le_rF b).trans (by linarith [rF_pos (d := d)]))).trans polyRect_rF
  refine ⟨polyRect_sub_UCh d (polyRect_mono (rcal_le_rCh b) hζ),
    ⟨hrF (yOf_mem hζ), hrF (y'Of_mem hζ)⟩, ?_, fun i => ?_⟩
  · exact radC_re_pos' hb (FC_thin hd hb (yOf_mem hζ)) (FC_thin hd hb (y'Of_mem hζ))
  · exact radC_re_pos' hb (coord_thin hd hb hζ _ (iy_lt i)) (coord_thin hd hb hζ _ (iy'_lt i))

variable (d) in
lemma isOpen_Ucal (b : ℝ) : IsOpen (Ucal d b) := by
  have hA : IsOpen {ζ : Fin (2 * d + 1) → ℂ | yOf ζ ∈ DomF d ∧ y'Of ζ ∈ DomF d} := by
    have h1 : Continuous (fun ζ : Fin (2 * d + 1) → ℂ => yOf ζ) :=
      continuous_pi fun k => continuous_apply (iy k)
    have h2 : Continuous (fun ζ : Fin (2 * d + 1) → ℂ => y'Of ζ) :=
      continuous_pi fun k => continuous_apply (iy' k)
    exact ((isOpen_DomF d).preimage h1).inter ((isOpen_DomF d).preimage h2)
  have hB := (continuousOn_radC_FC d b).isOpen_inter_preimage (t := Ioi (0 : ℝ)) hA isOpen_Ioi
  have hC : IsOpen {ζ : Fin (2 * d + 1) → ℂ |
      ∀ i, 0 < (radC b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)).re} := by
    have : {ζ : Fin (2 * d + 1) → ℂ |
        ∀ i, 0 < (radC b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)).re} =
        ⋂ i, {ζ | 0 < (radC b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)).re} := by
      ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    exact Complex.continuous_re.comp (by unfold radC; fun_prop)
  have e : Ucal d b = UCh d ∩ ({ζ | yOf ζ ∈ DomF d ∧ y'Of ζ ∈ DomF d} ∩
      (fun ζ : Fin (2 * d + 1) → ℂ =>
        (radC b (FC d (yOf ζ) - yStar d) (FC d (y'Of ζ) - yStar d)).re) ⁻¹' Ioi 0) ∩
      {ζ | ∀ i, 0 < (radC b (ζ (iy i) - yStar d) (ζ (iy' i) - yStar d)).re} := by
    ext ζ; simp only [Ucal, mem_setOf_eq, mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]; tauto
  rw [e]
  exact ((isOpen_UCh d).inter hB).inter hC

lemma differentiableOn_kcal (κ₀ b : ℝ) (i : Fin d) : DifferentiableOn ℂ (kcal d κ₀ b i) (Ucal d b) := by
  intro ζ hζ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hk : DifferentiableAt ℂ (kch d i) ζ :=
    (differentiableOn_kch i).differentiableAt ((isOpen_UCh d).mem_nhds hζ.1)
  have hF1 : DifferentiableAt ℂ (fun ζ : Fin (2 * d + 1) → ℂ => FC d (yOf ζ) - yStar d) ζ :=
    ((differentiableAt_FC hζ.2.1.1).comp ζ
      ((differentiable_pi.2 fun k => differentiable_apply (iy k)) ζ)).sub (differentiableAt_const _)
  have hF2 : DifferentiableAt ℂ (fun ζ : Fin (2 * d + 1) → ℂ => FC d (y'Of ζ) - yStar d) ζ :=
    ((differentiableAt_FC hζ.2.1.2).comp ζ
      ((differentiable_pi.2 fun k => differentiable_apply (iy' k)) ζ)).sub (differentiableAt_const _)
  have hP : DifferentiableAt ℂ (hPar d κ₀ b) ζ :=
    differentiableAt_hC κ₀ b hF1 hF2 hζ.2.2.1
  have hQ : DifferentiableAt ℂ (hCh d κ₀ b i) ζ :=
    differentiableAt_hC κ₀ b (by fun_prop) (by fun_prop) (hζ.2.2.2 i)
  exact hk.mul (hP.sub hQ).cexp

lemma analyticOnNhd_kcal (κ₀ b : ℝ) (i : Fin d) : AnalyticOnNhd ℂ (kcal d κ₀ b i) (Ucal d b) :=
  analyticOnNhd_of_differentiableOn (isOpen_Ucal d b) (differentiableOn_kcal κ₀ b i)

lemma norm_kcal_le (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b)
    (i : Fin d) {ζ : Fin (2 * d + 1) → ℂ} (hζ : ζ ∈ polyRect (loCh d) (hiCh d) (rcal d b)) :
    ‖kcal d κ₀ b i ζ‖ ≤ Mch d hd * Real.exp 2 := by
  have hk := (Mch_spec hd).hM i ζ (polyRect_mono (rcal_le_rCh b) hζ)
  have h1 := norm_hC_le' hκ hb (FC_thin hd hb (yOf_mem hζ)) (FC_thin hd hb (y'Of_mem hζ))
  have h2 := norm_hC_le' hκ hb (coord_thin hd hb hζ _ (iy_lt i)) (coord_thin hd hb hζ _ (iy'_lt i))
  have he : ‖Complex.exp (hPar d κ₀ b ζ - hCh d κ₀ b i ζ)‖ ≤ Real.exp 2 := by
    refine norm_exp_le_of_norm_le ((norm_sub_le _ _).trans ?_)
    unfold hPar hCh; linarith
  unfold kcal
  rw [norm_mul]
  exact mul_le_mul hk he (norm_nonneg _) ((norm_nonneg _).trans hk)

/-! ### Real points and neutrality -/

lemma yOf_ofRealV (x : Fin (2 * d + 1) → ℝ) : yOf (ofRealV x) = ofRealV (fun k => x (iy k)) := rfl
lemma y'Of_ofRealV (x : Fin (2 * d + 1) → ℝ) :
    y'Of (ofRealV x) = ofRealV (fun k => x (iy' k)) := rfl

/-- **Real agreement**: `kcal` is L10's calibrated row `calibK` at real points. -/
theorem kcal_ofReal (κ₀ b : ℝ) (i : Fin d) (x : Fin (2 * d + 1) → ℝ) :
    kcal d κ₀ b i (ofRealV x) =
      (calibK d κ₀ b (fun k => x (iy k)) (fun k => x (iy' k)) (x (iJ d)) i : ℂ) := by
  have hP : hPar d κ₀ b (ofRealV x) = (calibH κ₀ b (angF (lamC d) (fun k => x (iy k)) - yStar d)
      (angF (lamC d) (fun k => x (iy' k)) - yStar d) : ℂ) := by
    rw [hPar, yOf_ofRealV, y'Of_ofRealV, FC_ofReal, FC_ofReal,
      show ((angF (lamC d) (fun k => x (iy k)) : ℂ) - (yStar d : ℂ)) =
        ((angF (lamC d) (fun k => x (iy k)) - yStar d : ℝ) : ℂ) by push_cast; ring,
      show ((angF (lamC d) (fun k => x (iy' k)) : ℂ) - (yStar d : ℂ)) =
        ((angF (lamC d) (fun k => x (iy' k)) - yStar d : ℝ) : ℂ) by push_cast; ring,
      hC_ofReal]
    rfl
  have hQ : hCh d κ₀ b i (ofRealV x) =
      (calibH κ₀ b (x (iy i) - yStar d) (x (iy' i) - yStar d) : ℂ) := by
    rw [hCh, show ofRealV x (iy i) - (yStar d : ℂ) = ((x (iy i) - yStar d : ℝ) : ℂ) by
        simp [ofRealV],
      show ofRealV x (iy' i) - (yStar d : ℂ) = ((x (iy' i) - yStar d : ℝ) : ℂ) by
        simp [ofRealV], hC_ofReal]
    rfl
  rw [kcal, kch_ofReal, hP, hQ, calibK, lcorr]
  push_cast
  rfl

lemma kcal_nCh (hd : 2 ≤ d) (κ₀ b : ℝ) (i : Fin d) : kcal d κ₀ b i (nCh d) = 1 := by
  have hy : (fun k => aCh d (iy k)) = fun _ => yStar d := funext aCh_iy
  have hy' : (fun k => aCh d (iy' k)) = fun _ => yStar d := funext aCh_iy'
  rw [nCh, kcal_ofReal, calibK, lcorr, hy, hy', angF_yStar hd, aCh_iJ, secant_neutral hd]
  simp [aCh_iy, aCh_iy']

variable (d) in
/-- The real slot mean of the calibrated row. -/
def gCal (κ₀ b : ℝ) (x : Fin (2 * d + 1) → ℝ) : ℝ :=
  (∑ i, calibK d κ₀ b (fun k => x (iy k)) (fun k => x (iy' k)) (x (iJ d)) i) / d

lemma kcalbar_ofReal (κ₀ b : ℝ) (x : Fin (2 * d + 1) → ℝ) :
    (d : ℂ)⁻¹ * ∑ i, kcal d κ₀ b i (ofRealV x) = (gCal d κ₀ b x : ℂ) := by
  simp_rw [kcal_ofReal]
  rw [gCal]; push_cast; ring

lemma isLocalMax_gCal (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ0 : 0 < κ₀) (hκ : κ₀ ≤ kap d) (hb : 0 < b) :
    IsLocalMax (gCal d κ₀ b) (aCh d) := by
  have hy := yStar_pos hd
  have hy2 := yStar_lt_two hd
  have hd0 : (0 : ℝ) < d := Sec8.d_pos hd
  have : NeZero d := ⟨by omega⟩
  set ε := min (yStar d) (2 - yStar d) with hεdef
  have hε : 0 < ε := lt_min hy (by linarith)
  have hε1 : ε ≤ yStar d := min_le_left _ _
  have hε2 : ε ≤ 2 - yStar d := min_le_right _ _
  have hga : gCal d κ₀ b (aCh d) = 1 := by
    have h1 : ∀ i, kcal d κ₀ b i (nCh d) = 1 := kcal_nCh hd κ₀ b
    have h2 := kcalbar_ofReal (d := d) κ₀ b (aCh d)
    rw [← nCh] at h2
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h2
    have h3 : (d : ℂ)⁻¹ * d = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    rw [h3] at h2
    exact_mod_cast h2.symm
  filter_upwards [Metric.ball_mem_nhds (aCh d) hε] with x hx
  rw [hga]
  have hco : ∀ l, |x l - aCh d l| < ε := fun l =>
    lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist x (aCh d) l) hx
  have hbox : Box (fun k => x (iy k)) := fun k => by
    have := hco (iy k)
    rw [aCh_iy, abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hbox' : Box (fun k => x (iy' k)) := fun k => by
    have := hco (iy' k)
    rw [aCh_iy', abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hsq, -, -⟩ := realcal_live hd hκ0 hκ hb hbox hbox'
  set a : Fin d → ℝ := fun i => secant (fun k => x (iy k)) (fun k => x (iy' k)) i *
    Real.exp (lcorr d κ₀ b (fun k => x (iy k)) (fun k => x (iy' k)) i)
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    mul_nonneg (Sec8.secant_nonneg' hd hbox hbox' i) (Real.exp_pos _).le
  have hB := Sec8.B0sq_nonneg (fun k => x (iy k)) (fun k => x (iy' k))
  have hcP := Sec8.cP_pos hd
  have hsq1 : (∑ i, a i ^ 2) / d ≤ 1 := hsq.trans (by nlinarith)
  have hmean : (∑ i, a i) / d ≤ 1 := by
    have h := Transport.avg_sq_le a
    have h0 : 0 ≤ (∑ i, a i) / d := div_nonneg (Finset.sum_nonneg fun i _ => ha0 i) hd0.le
    nlinarith
  have hmean0 : 0 ≤ (∑ i, a i) / d := div_nonneg (Finset.sum_nonneg fun i _ => ha0 i) hd0.le
  have e : gCal d κ₀ b x = (1 - x (iJ d) ^ 2) * ((∑ i, a i) / d) := by
    simp only [gCal, calibK, a]; rw [mul_div_assoc', Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith [sq_nonneg (x (iJ d))]

lemma differentiableAt_kcal (hd : 2 ≤ d) {κ₀ b : ℝ} (hb : 1 ≤ b) (i : Fin d) :
    DifferentiableAt ℂ (kcal d κ₀ b i) (nCh d) :=
  (differentiableOn_kcal κ₀ b i).differentiableAt ((isOpen_Ucal d b).mem_nhds
    (polyRect_sub_Ucal hd hb (nCh_mem hd (rcal_pos hb).le)))

/-- **(H1)**: the slot mean of the calibrated row has zero derivative at neutrality. -/
theorem fderiv_kcalbar_nCh (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ0 : 0 < κ₀) (hκ : κ₀ ≤ kap d)
    (hb : 1 ≤ b) :
    fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kcal d κ₀ b i y) (nCh d) = 0 := by
  have hdiff : DifferentiableAt ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kcal d κ₀ b i y) (nCh d) := by
    have hs : HasFDerivAt (fun y => ∑ i, kcal d κ₀ b i y)
        (∑ i, fderiv ℂ (kcal d κ₀ b i) (nCh d)) (nCh d) :=
      HasFDerivAt.fun_sum fun i _ => (differentiableAt_kcal hd hb i).hasFDerivAt
    exact (hs.const_mul _).differentiableAt
  exact fderiv_eq_zero_of_real_max (a := aCh d) hdiff
    (Filter.Eventually.of_forall fun x => kcalbar_ofReal κ₀ b x)
    (isLocalMax_gCal hd hκ0 hκ (by linarith))

/-! ### The analytic-observation data -/

/-- The Taylor data (constant centre `n_Ch`) on the calibrated tube. -/
def calTD (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) :
    TaylorData (loCh d) (hiCh d) (rcal d b) (2 * d + 1) :=
  constTD _ _ _ (nCh d) (nCh_mem hd (by have := rcal_pos (d := d) hb; positivity))

/-- **Analytic inputs of the calibrated rows (B4.1.6).** -/
theorem cal_AOIn (hd : 2 ≤ d) {κ₀ b : ℝ} (hκ0 : 0 < κ₀) (hκ : κ₀ ≤ kap d) (hb : 1 ≤ b) :
    AOIn (loCh d) (hiCh d) (rcal d b) (calTD hd hb) (Ucal d b) (fun i => kcal d κ₀ b i)
      (Mch d hd * Real.exp 2) (fun _ => 1) 0 0 := by
  have hκ5 : κ₀ ≤ 1 / 5 := by
    obtain ⟨-, h2, -, -⟩ := kap_le hd hκ hκ0.le
    have := (Cl2_ge_one (d := d))
    nlinarith
  refine ⟨rcal_pos hb, isOpen_Ucal d b, polyRect_sub_Ucal hd hb,
    fun i => analyticOnNhd_kcal κ₀ b i, fun i ζ hζ => norm_kcal_le hd hκ0.le hκ5 hb i hζ,
    fun i ζ _ => kcal_nCh hd κ₀ b i, fun j => (l1n_single j).le, le_rfl, le_rfl,
    fun j ζ _ => ?_⟩
  show ‖fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kcal d κ₀ b i y) (nCh d) (Pi.single j 1)‖ ≤ 0 * 0
  rw [fderiv_kcalbar_nCh hd hκ0 hκ hb]
  simp

end CriticalCounting.Walks.Prop31.WordA
