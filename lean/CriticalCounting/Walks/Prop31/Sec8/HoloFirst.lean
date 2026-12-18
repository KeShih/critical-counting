import CriticalCounting.Walks.Prop31.Sec8.HoloChord

/-!
# Sec8/HoloFirst: analytic inputs for the first-factor rows (B3 S8.14(g), S8.17 (pert))

Lane L8 (analytic inputs of §8). Paper (§8, "Two factors", tex 657 and 678–680):

> For a group of targets choose a reference tuple `z` and use the same first factor
> `K_i^* = K_i(π a(z))` for the group. … For the first factor use centered offsets `z_i − z̄` at a
> moving mean. … At `h = 𝟏` the slot averages have zero first derivatives in the offsets at
> neutrality … For arbitrary `h` these derivatives are `O(√Var h)` by boundedness and smoothness
> near `𝟏`. The analytic observation with `l = √Var h` proves (eq:pert). In the first case this
> holds uniformly along the line of constant tuples.

B3 S8.17 (pert): offsets `X = z − z̄ 𝟏`, parameter `Y = z̄`, `l = √Var h`, formula
`h_i^θ K_i(π a(Y 𝟏 + X))`; (A) at `X = 0` the value is `h_i^θ` for every complex `Y`; (B)
`∂_v K_i(0) = e_i`, so `∂_X E_i h_i^θ K_i = E_i (h_i^θ − 1) ∂_X v_i = O(√Var h)`.

Inputs: `N = d` complex variables `z`, real box `[0,2]^d`; tilt `h` (`E h = 1`, `0 ≤ h ≤ d`) and
exponent `0 < θ ≤ 1` are parameters.

* `Wf d z = π A(z)` (complex centred slopes), `Kfst d i z = K_i(π A(z))`,
  `k1 d h θ i z = h_i^θ K_i(π A(z))`;
* `U1 d = {z ∈ DomS | radC(π A z) ∈ slitPlane}` (open), `analyticOnNhd_Kfst`;
* `k1_ofReal`: at real `z ∈ Box`, `k1 = h_i^θ · Kf d (center (slope z)) i` (the first factor
  `K_i^*` of B3, times the tilt);
* `Wf_const`, `Kfst_const`: base value on the whole line of constant tuples (complex);
* `norm_fderiv_k1bar_le`: `|D κ̄(c𝟏)[e_j]| ≤ C_W √Var h` when `‖D(πA)(c𝟏)‖ ≤ C_W`;
* **`first_AOIn`**: `∃ r M C`, for every tilt `h` and `θ ∈ (0,1]`,
  `AOIn (lo0 d) (hi2 d) r (meanTD _ 0 2 r) (U1 d) (k1 d h θ) M (h^θ) C (√Var h)`;
  `r`, `M`, `C` do not depend on `h`, `θ`.

## Deviations

* `θ ∈ (0, 1]` (the paper fixes a small `θ ≤ 1/4`; any `θ ≤ 1` works here).
* `C` is a compactness bound on `‖D(π A)‖` over the half tube (not explicit).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord

variable {d : ℕ}

/-- `W(z) = π A(z)`, the centred complex slopes. -/
def Wf (d : ℕ) (z : Fin d → ℂ) : Fin d → ℂ := centerC (fun k => slopeC d z k)

/-- The first factor `K_i(π a(z))` (complex). -/
def Kfst (d : ℕ) (i : Fin d) (z : Fin d → ℂ) : ℂ := KC d (Wf d z) i

/-- **The tilted first-factor row** `h_i^θ K_i(π a(z))`. -/
def k1 (d : ℕ) (h : Fin d → ℝ) (θ : ℝ) (i : Fin d) (z : Fin d → ℂ) : ℂ :=
  ((h i ^ θ : ℝ) : ℂ) * Kfst d i z

/-- The open domain of the first factor. -/
def U1 (d : ℕ) : Set (Fin d → ℂ) := {z | z ∈ DomS d ∧ radC d (Wf d z) ∈ slitPlane}

lemma Wf_apply (z : Fin d → ℂ) (i : Fin d) :
    Wf d z i = slopeC d z i - (d : ℂ)⁻¹ * ∑ k, slopeC d z k := rfl

lemma differentiableAt_Wf_comp {z : Fin d → ℂ} (hz : z ∈ DomS d) (i : Fin d) :
    DifferentiableAt ℂ (fun z => Wf d z i) z := by
  have hs : ∀ k, DifferentiableAt ℂ (fun w => slopeC d w k) z := fun k =>
    (differentiableOn_slopeC d k).differentiableAt ((isOpen_DomS d).mem_nhds hz)
  simp_rw [Wf_apply]
  have hsum : DifferentiableAt ℂ (fun w => ∑ k, slopeC d w k) z := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hs k).hasFDerivAt
    exact this.differentiableAt
  exact (hs i).sub (hsum.const_mul _)

lemma differentiableAt_Wf {z : Fin d → ℂ} (hz : z ∈ DomS d) : DifferentiableAt ℂ (Wf d) z :=
  differentiableAt_pi.mpr fun i => differentiableAt_Wf_comp hz i

lemma isOpen_U1 (d : ℕ) : IsOpen (U1 d) := by
  have hc : ContinuousOn (fun z => radC d (Wf d z)) (DomS d) := fun z hz =>
    (continuous_radC d).continuousAt.comp_continuousWithinAt
      (differentiableAt_Wf hz).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_DomS d) Complex.isOpen_slitPlane

lemma U1_sub_DomS : U1 d ⊆ DomS d := fun _ hz => hz.1

lemma differentiableOn_Kfst (i : Fin d) : DifferentiableOn ℂ (Kfst d i) (U1 d) := fun z hz =>
  (DifferentiableAt.comp (g := fun v => KC d v i) (f := Wf d) z (differentiableAt_KC hz.2 i)
    (differentiableAt_Wf hz.1)).differentiableWithinAt

lemma analyticOnNhd_Kfst (i : Fin d) : AnalyticOnNhd ℂ (Kfst d i) (U1 d) :=
  analyticOnNhd_of_differentiableOn (isOpen_U1 d) (differentiableOn_Kfst i)

lemma analyticOnNhd_k1 (h : Fin d → ℝ) (θ : ℝ) (i : Fin d) :
    AnalyticOnNhd ℂ (k1 d h θ i) (U1 d) := fun z hz =>
  analyticAt_const.mul (analyticOnNhd_Kfst i z hz)

/-! ### Real points -/

lemma Wf_ofReal (x : Fin d → ℝ) : Wf d (ofRealV x) = ofRealV (Sec8.center (slope x)) := by
  have e : (fun k => slopeC d (ofRealV x) k) = ofRealV (slope x) := by
    funext k; rw [slopeC_ofReal]; rfl
  rw [Wf, e, centerC_ofReal]

lemma rad_center_slope_ge (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : Box x) :
    r0 d ≤ rad d (Sec8.center (slope x)) := by
  have e : RealPair.secant x x = slope x := funext fun i => secant_self x i
  have := rad_chord_ge_r0 hd hx hx
  rwa [e] at this

/-- **Real agreement of the first factor.** -/
theorem Kfst_ofReal (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : Box x) (i : Fin d) :
    Kfst d i (ofRealV x) = (Kf d (Sec8.center (slope x)) i : ℂ) := by
  rw [Kfst, Wf_ofReal, KC_ofReal ((r0_pos hd).le.trans (rad_center_slope_ge hd hx))]

theorem k1_ofReal (hd : 2 ≤ d) (h : Fin d → ℝ) (θ : ℝ) {x : Fin d → ℝ} (hx : Box x)
    (i : Fin d) :
    k1 d h θ i (ofRealV x) = ((h i ^ θ * Kf d (Sec8.center (slope x)) i : ℝ) : ℂ) := by
  rw [k1, Kfst_ofReal hd hx]; push_cast; ring

lemma ofRealV_mem_U1 (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : Box x) : ofRealV x ∈ U1 d := by
  refine ⟨ofRealV_mem_DomS x, ?_⟩
  rw [Wf_ofReal, radC_ofReal]
  exact Complex.ofReal_mem_slitPlane.mpr ((r0_pos hd).trans_le (rad_center_slope_ge hd hx))

lemma exists_rF (hd : 2 ≤ d) : ∃ r > 0, polyRect (lo0 d) (hi2 d) r ⊆ U1 d :=
  exists_polyRect_subset (lo_le_hi2 d) (isOpen_U1 d) fun ζ hζ => by
    rw [eq_ofRealV_of_mem hζ]
    refine ofRealV_mem_U1 hd fun l => ?_
    obtain ⟨⟨a1, a2⟩, -⟩ := hζ l
    simp only [lo0, hi2, sub_zero, add_zero] at a1 a2
    exact ⟨a1, a2⟩

/-! ### Constant tuples -/

lemma Wf_const (hd : d ≠ 0) (c : ℂ) : Wf d (fun _ => c) = 0 := by
  have e : (fun k => slopeC d (fun _ => c) k) =
      fun _ => (d : ℂ) * tFC d (fun _ => c) * Complex.tanh c := rfl
  rw [Wf, e, centerC_const hd]

lemma Kfst_const (hd : d ≠ 0) (c : ℂ) (i : Fin d) : Kfst d i (fun _ => c) = 1 := by
  rw [Kfst, Wf_const hd, KC_zero]

/-! ### The mean derivative on the line of constant tuples -/

lemma rpow_le_d' (hd : 2 ≤ d) {x θ : ℝ} (h0 : 0 ≤ x) (hx : x ≤ d) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by have := Sec8.two_le_d hd; linarith
  calc x ^ θ ≤ (d : ℝ) ^ θ := Real.rpow_le_rpow h0 hx hθ0
    _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hθ1
    _ = d := Real.rpow_one _

lemma analyticOnNhd_Wf (d : ℕ) : AnalyticOnNhd ℂ (Wf d) (DomS d) := fun z hz =>
  AnalyticAt.pi fun i => analyticOnNhd_of_differentiableOn (isOpen_DomS d)
    (fun w hw => (differentiableAt_Wf_comp hw i).differentiableWithinAt) z hz

/-- The mean-derivative bound at a constant tuple `c 𝟏 ∈ U1`. -/
theorem norm_fderiv_k1bar_le (hd : 2 ≤ d) {h : Fin d → ℝ} {θ : ℝ} (hm : slotAvg h = 1)
    (h0 : ∀ i, 0 ≤ h i) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {c : ℂ} (hc : (fun _ : Fin d => c) ∈ U1 d)
    {CW : ℝ} (hCW : ‖fderiv ℂ (Wf d) (fun _ => c)‖ ≤ CW) (j : Fin d) :
    ‖fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, k1 d h θ i y) (fun _ => c) (Pi.single j 1)‖ ≤
      CW * √(Sec8.var h) := by
  have hd0 : d ≠ 0 := by omega
  set z0 : Fin d → ℂ := fun _ => c
  set W' := fderiv ℂ (Wf d) z0
  have hW : HasFDerivAt (Wf d) W' z0 := (differentiableAt_Wf hc.1).hasFDerivAt
  have hW0 : Wf d z0 = 0 := Wf_const hd0 c
  have hK : ∀ i, HasFDerivAt (Kfst d i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') z0 := by
    intro i
    have hKC : HasFDerivAt (fun v => KC d v i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i) (Wf d z0) := by
      rw [hW0]; exact hasFDerivAt_KC_zero i
    exact HasFDerivAt.comp (g := fun v => KC d v i) (f := Wf d) z0 hKC hW
  -- the components of `W'` sum to zero
  have hsum : ∀ u, ∑ i, W' u i = 0 := by
    have h1 : HasFDerivAt (fun z => ∑ i, Wf d z i)
        (∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') z0 :=
      HasFDerivAt.fun_sum fun i _ =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.comp z0 hW
    have e : (fun z => ∑ i, Wf d z i) = fun _ => (0 : ℂ) := by
      funext z; exact sum_centerC hd0 _
    rw [e] at h1
    have h2 := h1.unique (hasFDerivAt_const (0 : ℂ) z0)
    intro u
    have := congrArg (fun L => L u) h2
    simpa using this
  -- derivative of the mean
  have hbar : HasFDerivAt (fun y => (d : ℂ)⁻¹ * ∑ i, k1 d h θ i y)
      ((d : ℂ)⁻¹ • ∑ i, ((h i ^ θ : ℝ) : ℂ) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') z0 :=
    (HasFDerivAt.fun_sum fun i _ => (hK i).const_mul ((h i ^ θ : ℝ) : ℂ)).const_mul _
  rw [hbar.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hrw : ∑ i, ((h i ^ θ : ℝ) : ℂ) * W' (Pi.single j 1) i =
      ∑ i, (((h i ^ θ : ℝ) : ℂ) - 1) * W' (Pi.single j 1) i := by
    have := hsum (Pi.single j 1)
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, this, sub_zero]
  rw [hrw]
  have hWj : ∀ i, ‖W' (Pi.single j 1) i‖ ≤ CW := fun i =>
    (norm_le_pi_norm _ i).trans ((W'.le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact hCW))
  have hCW0 : 0 ≤ CW := (norm_nonneg _).trans hCW
  have hdpos : (0 : ℝ) < d := Sec8.d_pos hd
  calc ‖(d : ℂ)⁻¹ * ∑ i, (((h i ^ θ : ℝ) : ℂ) - 1) * W' (Pi.single j 1) i‖
      ≤ (d : ℝ)⁻¹ * ∑ i, |h i ^ θ - 1| * CW := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
        rw [norm_mul]
        have e : ((h i ^ θ : ℝ) : ℂ) - 1 = ((h i ^ θ - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hWj i) (abs_nonneg _)
    _ = CW * ((d : ℝ)⁻¹ * ∑ i, |h i ^ θ - 1|) := by rw [← Finset.sum_mul]; ring
    _ ≤ CW * √(Sec8.var h) :=
        mul_le_mul_of_nonneg_left (mean_abs_rpow_sub_one_le hd hm h0 hθ0 hθ1) hCW0

/-- **Analytic inputs of the first-factor rows (S8.14(g) + S8.17 (pert)).** The width `r`,
the bound `M` and the constant `C` are uniform in the tilt `h` and in `θ ∈ (0,1]`. -/
theorem first_AOIn (hd : 2 ≤ d) :
    ∃ r M C : ℝ, ∀ (h : Fin d → ℝ) (θ : ℝ), slotAvg h = 1 → (∀ i, 0 ≤ h i) →
      (∀ i, h i ≤ d) → 0 < θ → θ ≤ 1 →
      AOIn (lo0 d) (hi2 d) r (meanTD (by omega) 0 2 r) (U1 d) (fun i => k1 d h θ i) M
        (fun i => ((h i ^ θ : ℝ) : ℂ)) C (√(Sec8.var h)) := by
  obtain ⟨r, hr, hrU⟩ := exists_rF hd
  obtain ⟨MK, hMK⟩ := exists_bound_fin (isCompact_polyRect (lo0 d) (hi2 d) r)
    (fun i => Kfst d i) fun i => (differentiableOn_Kfst i).continuousOn.mono hrU
  have hhalf : polyRect (lo0 d) (hi2 d) (r / 2) ⊆ U1 d :=
    (polyRect_mono (by linarith)).trans hrU
  obtain ⟨CW, hCW⟩ := (isCompact_polyRect (lo0 d) (hi2 d) (r / 2)).exists_bound_of_continuousOn
    ((analyticOnNhd_Wf d).fderiv.continuousOn.mono (hhalf.trans U1_sub_DomS))
  refine ⟨r, d * MK, |CW|, fun h θ hm h0 hD hθ0 hθ1 => ⟨hr, isOpen_U1 d, hrU,
    fun i => analyticOnNhd_k1 h θ i, fun i ζ hζ => ?_, fun i ζ _ => ?_,
    fun j => (l1n_single j).le, abs_nonneg _, Real.sqrt_nonneg _, fun j ζ hζ => ?_⟩⟩
  · -- the bound `M`
    rw [k1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (h0 i) _)]
    exact mul_le_mul (rpow_le_d' hd (h0 i) (hD i) hθ0.le hθ1) (hMK i ζ hζ) (norm_nonneg _)
      (Nat.cast_nonneg _)
  · -- the base value on the line of constant tuples
    show ((h i ^ θ : ℝ) : ℂ) * Kfst d i (fun _ => meanV ζ) = _
    rw [Kfst_const (by omega)]; ring
  · -- the mean derivative
    have hζ' := polyBdry_subset_polyRect (by linarith) (lo_le_hi2 d) hζ
    have hp := (meanTD (N := d) (by omega) 0 2 r).hpR ζ hζ'
    exact norm_fderiv_k1bar_le hd hm h0 hθ0.le hθ1 (hhalf hp)
      ((hCW _ hp).trans (le_abs_self _)) j

end CriticalCounting.Walks.Prop31.Sec8.Holo
