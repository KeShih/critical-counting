import CriticalCounting.Walks.Prop31.Sec8.HoloTube
import CriticalCounting.Walks.Prop31.Sec8.HoloAnalytic
import CriticalCounting.Walks.Prop31.Sec8.Scalar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sec8/HoloSlope: the complex slopes `a_i` (B3 S8.3(g), first half)

Lane L8 (analytic inputs of §8). Paper (§8, tex 621): "Put `a_i(y) = -d ∂_i F(y)`", with
`F(y) = arsinh(√λ ∏ sech y_j)`; B3 S8.3(g):

> `b_i` extends holomorphically and boundedly to a fixed complex tube `𝒰_2` about `Box²` (because
> `a_i` does about Box: `√λ ∏ sech y_j` stays near `[√λ cosh^{-d} 2, √λ] ⊂ (0,∞)`, where arsinh is
> holomorphic, and `tanh` has no poles within distance `< π/2` of `ℝ`) …

Here `a_i(y) = d tanh F(y) tanh y_i` (`AngularLoss.slope`). Its complex extension avoids arsinh:
`tanh(arsinh s) = s/√(1+s²)` with the principal square root:

* `sC d w = √λ ∏_j (cosh w_j)⁻¹`, `tFC d w = sC/(1+sC²)^{1/2}`, `slopeC d w i = d · tFC · tanh w_i`;
* `DomS d = {w | ∀ j, cosh w_j ≠ 0, 1 + sC² ∈ slitPlane}` (open), `differentiableOn_slopeC`,
  `analyticOnNhd_slopeC` (via `HoloAnalytic`);
* `slopeC_ofReal`: `slopeC d (x : ℝ^d) i = a_i(x)` for every real `x` (no box needed);
* `r1 d > 0` with `polyRect 0 2 (r1 d) ⊆ DomS d` (compactness, `HoloTube`), the open convex tube
  `OS d = oTube 0 2 (r1 d)`, and a bound `K1 d` on `‖D slopeC‖` over `polyRect 0 2 (r1 d)`.

## Deviations

The tube is found by compactness (not with the explicit `π/2`-type radius of B3); its width
`r1 d` is a fixed positive number depending only on `d`.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.Walks.Prop31.FC

variable {d : ℕ}

/-- `s(w) = √λ ∏_j sech w_j` (complex). -/
def sC (d : ℕ) (w : Fin d → ℂ) : ℂ := ((√(lamC d) : ℝ) : ℂ) * ∏ j, (Complex.cosh (w j))⁻¹

/-- `tanh F(w) = s/√(1+s²)` (principal square root). -/
def tFC (d : ℕ) (w : Fin d → ℂ) : ℂ := sC d w / (1 + sC d w ^ 2) ^ (1 / 2 : ℂ)

/-- The complex slope `A_i(w) = d · tanh F(w) · tanh w_i`. -/
def slopeC (d : ℕ) (w : Fin d → ℂ) (i : Fin d) : ℂ := (d : ℂ) * tFC d w * Complex.tanh (w i)

/-- The domain of holomorphy of the slopes. -/
def DomS (d : ℕ) : Set (Fin d → ℂ) :=
  {w | (∀ j, Complex.cosh (w j) ≠ 0) ∧ 1 + sC d w ^ 2 ∈ slitPlane}

/-- The set where all `cosh w_j ≠ 0`. -/
def DomC (d : ℕ) : Set (Fin d → ℂ) := {w | ∀ j, Complex.cosh (w j) ≠ 0}

lemma isOpen_DomC (d : ℕ) : IsOpen (DomC d) := by
  have : DomC d = ⋂ j, (fun w : Fin d → ℂ => Complex.cosh (w j)) ⁻¹' {0}ᶜ := by
    ext w; simp [DomC]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_compl_singleton.preimage (Complex.continuous_cosh.comp (continuous_apply j))

lemma differentiableAt_sC {w : Fin d → ℂ} (hw : w ∈ DomC d) : DifferentiableAt ℂ (sC d) w := by
  classical
  have h : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun w : Fin d → ℂ => (Complex.cosh (w j))⁻¹)
        (fderiv ℂ (fun w : Fin d → ℂ => (Complex.cosh (w j))⁻¹) w) w := by
    intro j _
    refine DifferentiableAt.hasFDerivAt ?_
    exact ((Complex.differentiable_cosh.comp (differentiable_apply j)) w).inv (hw j)
  exact (differentiableAt_const _).mul (HasFDerivAt.finsetProd h).differentiableAt

lemma continuousOn_sC (d : ℕ) : ContinuousOn (sC d) (DomC d) :=
  fun _ hw => (differentiableAt_sC hw).continuousAt.continuousWithinAt

lemma isOpen_DomS (d : ℕ) : IsOpen (DomS d) := by
  have hc : ContinuousOn (fun w => 1 + sC d w ^ 2) (DomC d) :=
    continuousOn_const.add ((continuousOn_sC d).pow 2)
  exact hc.isOpen_inter_preimage (isOpen_DomC d) Complex.isOpen_slitPlane

lemma DomS_sub_DomC : DomS d ⊆ DomC d := fun _ hw => hw.1

lemma differentiableAt_tanh {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    DifferentiableAt ℂ Complex.tanh z := by
  have : Complex.tanh = fun z => Complex.sinh z / Complex.cosh z := by
    funext z; exact Complex.tanh_eq_sinh_div_cosh z
  rw [this]
  exact (Complex.differentiable_sinh z).div (Complex.differentiable_cosh z) hz

lemma differentiableAt_tFC {w : Fin d → ℂ} (hw : w ∈ DomS d) :
    DifferentiableAt ℂ (tFC d) w := by
  have hs := differentiableAt_sC (DomS_sub_DomC hw)
  have hr : DifferentiableAt ℂ (fun w => (1 + sC d w ^ 2) ^ (1 / 2 : ℂ)) w :=
    ((differentiableAt_const _).add (hs.pow 2)).cpow_const hw.2
  have hne : (1 + sC d w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => Complex.slitPlane_ne_zero hw.2 h.1
  have e : tFC d = fun w => sC d w * ((1 + sC d w ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
    funext w; simp only [tFC, div_eq_mul_inv]
  rw [e]
  exact hs.mul (hr.inv hne)

lemma differentiableOn_slopeC (d : ℕ) (i : Fin d) :
    DifferentiableOn ℂ (fun w => slopeC d w i) (DomS d) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold slopeC
  have ht : DifferentiableAt ℂ (fun w : Fin d → ℂ => Complex.tanh (w i)) w :=
    DifferentiableAt.comp (g := Complex.tanh) (f := fun w : Fin d → ℂ => w i) w
      (differentiableAt_tanh (hw.1 i)) (differentiable_apply i w)
  exact ((differentiableAt_const _).mul (differentiableAt_tFC hw)).mul ht

lemma analyticOnNhd_slopeC (d : ℕ) (i : Fin d) :
    AnalyticOnNhd ℂ (fun w => slopeC d w i) (DomS d) :=
  analyticOnNhd_of_differentiableOn (isOpen_DomS d) (differentiableOn_slopeC d i)

/-! ### Real points -/

lemma sC_ofReal (x : Fin d → ℝ) :
    sC d (ofRealV x) = ((√(lamC d) * ∏ j, (Real.cosh (x j))⁻¹ : ℝ) : ℂ) := by
  simp [sC, ofRealV, ← Complex.ofReal_cosh]

lemma tanh_angF (x : Fin d → ℝ) :
    Real.tanh (angF (lamC d) x) =
      (√(lamC d) * ∏ j, (Real.cosh (x j))⁻¹) /
        √(1 + (√(lamC d) * ∏ j, (Real.cosh (x j))⁻¹) ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, angF, Real.sinh_arsinh, Real.cosh_arsinh]

lemma tFC_ofReal (x : Fin d → ℝ) :
    tFC d (ofRealV x) = (Real.tanh (angF (lamC d) x) : ℂ) := by
  rw [tFC, sC_ofReal, tanh_angF]
  set s := √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹
  have h0 : (0 : ℝ) ≤ 1 + s ^ 2 := by positivity
  have hsq : ((√(1 + s ^ 2) : ℝ) : ℂ) = ((1 + s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]; push_cast; ring_nf
  push_cast at hsq ⊢
  rw [hsq]

/-- **Real agreement of the slopes**: `slopeC d x i = a_i(x)` for real `x`. -/
theorem slopeC_ofReal (x : Fin d → ℝ) (i : Fin d) :
    slopeC d (ofRealV x) i = (AngularLoss.slope x i : ℂ) := by
  rw [slopeC, tFC_ofReal, AngularLoss.slope]
  simp only [ofRealV, ← Complex.ofReal_tanh]
  push_cast; ring

lemma ofRealV_mem_DomS (x : Fin d → ℝ) : ofRealV x ∈ DomS d := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [ofRealV, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  · rw [sC_ofReal]
    set s := √(lamC d) * ∏ j, (Real.cosh (x j))⁻¹
    have : (1 : ℂ) + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)

/-- A point of `polyRect lo hi 0` is real. -/
lemma eq_ofRealV_of_mem {N : ℕ} {lo hi : Fin N → ℝ} {ζ : Fin N → ℂ}
    (h : ζ ∈ polyRect lo hi 0) : ζ = ofRealV fun l => (ζ l).re := by
  funext l
  obtain ⟨-, ⟨h1, h2⟩⟩ := h l
  apply Complex.ext
  · simp [ofRealV]
  · simp only [ofRealV, ofReal_im]; linarith

/-- The real `[0,2]`-box data for `d` slots. -/
def lo0 (N : ℕ) : Fin N → ℝ := fun _ => 0
def hi2 (N : ℕ) : Fin N → ℝ := fun _ => 2

lemma lo_le_hi2 (N : ℕ) : ∀ l, lo0 N l ≤ hi2 N l := fun _ => by simp [lo0, hi2]

lemma exists_r1 (d : ℕ) : ∃ r > 0, polyRect (lo0 d) (hi2 d) r ⊆ DomS d :=
  exists_polyRect_subset (lo_le_hi2 d) (isOpen_DomS d) fun ζ hζ => by
    rw [eq_ofRealV_of_mem hζ]; exact ofRealV_mem_DomS _

/-- The fixed tube width of the slopes. -/
def r1 (d : ℕ) : ℝ := Classical.choose (exists_r1 d)

lemma r1_pos (d : ℕ) : 0 < r1 d := (Classical.choose_spec (exists_r1 d)).1

lemma polyRect_r1 (d : ℕ) : polyRect (lo0 d) (hi2 d) (r1 d) ⊆ DomS d :=
  (Classical.choose_spec (exists_r1 d)).2

/-- The open convex tube of the slopes. -/
def OS (d : ℕ) : Set (Fin d → ℂ) := oTube (lo0 d) (hi2 d) (r1 d)

lemma isOpen_OS (d : ℕ) : IsOpen (OS d) := isOpen_oTube _ _ _

lemma OS_sub_DomS (d : ℕ) : OS d ⊆ DomS d :=
  (oTube_subset_polyRect _ _ _).trans (polyRect_r1 d)

lemma exists_K1 (d : ℕ) : ∃ K, ∀ i : Fin d, ∀ x ∈ polyRect (lo0 d) (hi2 d) (r1 d),
    ‖fderiv ℂ (fun w => slopeC d w i) x‖ ≤ K := by
  have h : ∀ i : Fin d, ∃ K, ∀ x ∈ polyRect (lo0 d) (hi2 d) (r1 d),
      ‖fderiv ℂ (fun w => slopeC d w i) x‖ ≤ K := fun i =>
    (isCompact_polyRect _ _ _).exists_bound_of_continuousOn
      ((analyticOnNhd_slopeC d i).fderiv.continuousOn.mono (polyRect_r1 d))
  choose K hK using h
  refine ⟨∑ i, |K i|, fun i x hx => (hK i x hx).trans ?_⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- A bound for the derivatives of the slopes on the tube. -/
def K1 (d : ℕ) : ℝ := Classical.choose (exists_K1 d)

lemma norm_fderiv_slopeC_le {i : Fin d} {x : Fin d → ℂ}
    (hx : x ∈ polyRect (lo0 d) (hi2 d) (r1 d)) :
    ‖fderiv ℂ (fun w => slopeC d w i) x‖ ≤ K1 d :=
  Classical.choose_spec (exists_K1 d) i x hx

end CriticalCounting.Walks.Prop31.Sec8.Holo
