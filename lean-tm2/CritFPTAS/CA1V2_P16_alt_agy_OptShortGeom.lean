import CritFPTAS.CA1V2_P16_alt_agy_OptFore
import CritFPTAS.CA1V2_P16_alt_agy_SiteGas

/-!
# CA-1 v2, P16 (`altAgy`). Sharp `(K6)` Switch-Difference Decay, `Jcap` Guard, and Concrete `GeomG37.ShPair`

Builds the geometric and analytic bridge for Bucket 4a (`singleShortOptComps`) and Bucket 4b
(`multiOptComps`) directly on top of already-compiled `OptFore`, `SiteGas`, `altAgyR2_Demand`,
and `GeomG37Final`:

1. **Unconditional `D0` rate hierarchy (`small_le_c1G7_log`, `tube_le_cAlt_div_four`)**:
   proves `D0.small hd ε ≤ SCGeom.c1G7 gammaT * log d / 1024`,
   `D0.tube hd ε h ≤ cAlt hd / 4`, `1 / 2 ≤ alphaK5T d (D0.small hd ε)`, and
   `1 / 2 ≤ 1 - omegaT d (D0.early hd ε)` for ALL `d ≥ 2, ε > 0`.
2. **Sharp `(K6)` + `(B23)` switch-difference exponential decay (`unitOutput_sub`,
   `heatCoef_diff_none_le`, `unitAtDepth_short_sharp_le`)**:
   proves `unitOutput` linearity in `R` across all 5 channels and derives exponential decay
   `exp (-(cAlt hd * h_alt))` in the `(B22)` alternative distance `h_alt ≥ 1` while retaining
   `alphaK5T * (1 - etaAlt)` decay in `(D4.mainLeg r).length - 2`.
3. **Deterministic `Jcap` cap guard (`unitAtDepth_short_zero_of_lt_armLen`,
   `static_short_mem_Jcap`)**:
   proves every nonzero directional `.phys`/`.aux`/`.mat` `.static` row satisfies
   `j ∈ SCGeom.Jcap (fgeomOf x w) L₀.Cm 0 ((D4.mainLeg r).length - 1)`.
4. **Concrete `GeomG37.ShPair` & `L²` stretch-loop bound (`cappedArms_HExt`,
   `stretch_hit_G3Sh`, `shPair_sq_sum_le`, `shLoop_weighted_sq_sum_le`)**:
   instantiates `GeomG37.g3_second_sh` at `c = gammaT² / 64`, `D0 = Dc - 1`, `Cdisp = 0`,
   `Cext = 2`, and sums over all arm lengths `r ≥ 1` via Cauchy–Schwarz to bound the weighted
   stretch-loop `L²` load by `C_shLoopSq * P16K.scoreE`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P16
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P16.altAgyR2
open CritFPTAS.CA1V2J.P16.P16K

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Unconditional `D0` rate hierarchy against `SCGeom.c1G7 gammaT` -/

section RateHierarchy
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

lemma plan_Cm_eq : (plan hd Q ε h).Cm = ConcreteCA1.L.CmT := rfl

lemma one_le_plan_Cm : 1 ≤ (plan hd Q ε h).Cm := by
  change 1 ≤ ConcreteCA1.L.CmT; decide

lemma gammaG1_plan_eq : SCGeom.gammaG1 (plan hd Q ε h).Cm = ConcreteCA1.L.gammaT := by
  unfold SCGeom.gammaG1 ConcreteCA1.L.gammaT
  rw [plan_Cm_eq]

lemma gammaT_pos_le : 0 < ConcreteCA1.L.gammaT ∧ ConcreteCA1.L.gammaT ≤ 1 := by
  unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num

lemma c1G7_gammaT_pos : 0 < SCGeom.c1G7 ConcreteCA1.L.gammaT := by
  unfold SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num

/-- Splitting fraction `etaAlt := c1G7 gammaT / 8` reserved from `(K6)` for `(B22)` switch decay. -/
def etaAlt : ℝ := SCGeom.c1G7 ConcreteCA1.L.gammaT / 8

lemma etaAlt_pos : 0 < etaAlt := by
  unfold etaAlt SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT
  norm_num

lemma etaAlt_lt_half : etaAlt < 1 / 2 := by
  unfold etaAlt SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT
  norm_num

/-- Exponential decay rate in the `(B22)` alternative distance `h_alt`: `cAlt d := etaAlt * log d / 4`. -/
def cAlt (d : ℕ) : ℝ := etaAlt * Real.log d / 4

include hd in
lemma cAlt_pos : 0 < cAlt d := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have he := etaAlt_pos
  unfold cAlt; positivity

include h in
lemma small_le_c1G7_log :
    D0.small hd ε ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT * Real.log d / 1024 := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hc1 : 0 < SCGeom.c1G7 ConcreteCA1.L.gammaT := by
    unfold SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  have hγ1 : ConcreteCA1.L.gammaT ≤ 1 := by
    unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  have hγ0 : 0 < ConcreteCA1.L.gammaT := by
    unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  have hslope_pos : (1 : ℝ) ≤ (D0.slope hd ε : ℝ) := by
    have h1 : 0 < D0.slope hd ε :=
      Nat.ceil_pos.mpr (one_div_pos.mpr (ConcreteCA1.L.paramOK_T hd (D0.early_pos hd h)).1)
    exact_mod_cast h1
  have hkg : SCGeom.kappaGeo ConcreteCA1.L.gammaT (SCGeom.c1G7 ConcreteCA1.L.gammaT)
      (D0.slope hd ε) ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT := by
    unfold SCGeom.kappaGeo
    have hden : (1 : ℝ) ≤ 6 * (D0.slope hd ε : ℝ) := by linarith
    have hnum : ConcreteCA1.L.gammaT * SCGeom.c1G7 ConcreteCA1.L.gammaT ≤
        SCGeom.c1G7 ConcreteCA1.L.gammaT := mul_le_of_le_one_left hc1.le hγ1
    exact (div_le_self (mul_nonneg hγ0.le hc1.le) hden).trans hnum
  have hgain : D0.gain hd ε ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT * Real.log d :=
    mul_le_mul_of_nonneg_right hkg hl.le
  have hbeta : D0.beta hd ε ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT * Real.log d / 64 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right hgain (by norm_num))
  have hcap : (16 : ℝ) ≤ 64 * ((D0.cap hd ε : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (D0.cap hd ε : ℝ) := Nat.cast_nonneg _
    linarith
  have hsm_le : D0.small hd ε ≤ D0.beta hd ε / 16 := by
    unfold D0.small
    exact div_le_div_of_nonneg_left (D0.beta_pos hd h).le (by norm_num) hcap
  linarith

include h in
lemma small_le_log_div_64 : D0.small hd ε ≤ Real.log d / 64 := by
  have h1 := small_le_c1G7_log hd ε h
  have hc1 : SCGeom.c1G7 ConcreteCA1.L.gammaT ≤ 1 := by
    unfold SCGeom.c1G7 ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  nlinarith

include h in
lemma alphaK5T_ge_half : 1 / 2 ≤ ConcreteCA1.L.alphaK5T d (D0.small hd ε) := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have h1 := small_le_log_div_64 hd ε h
  unfold ConcreteCA1.L.alphaK5T
  have hdiv : D0.small hd ε / (4 * Real.log d) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma one_sub_omegaT_ge_half : 1 / 2 ≤ 1 - ConcreteCA1.L.omegaT d (D0.early hd ε) := by
  have h1 : ConcreteCA1.L.omegaT d (D0.early hd ε) ≤ 1 / 8 := min_le_left _ _
  linarith

lemma tube_le_cAlt_div_four : D0.tube hd ε h ≤ cAlt d / 4 := by
  have ht := tube_le_small_div_16 hd ε h
  have hs := small_le_c1G7_log hd ε h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hc1 := c1G7_gammaT_pos
  unfold cAlt etaAlt
  nlinarith

include h in
lemma small_mul_eight_lt_c1G7_log :
    8 * D0.small hd ε ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT * Real.log d / 128 := by
  linarith [small_le_c1G7_log hd ε h]

end RateHierarchy

/-! ## 2. `unitOutput` linearity, sharp `(K6)` switch-difference decay, and `Jcap` guard -/

section SwitchDiffAndJcap
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

private lemma k8Field_const_factor {Q_t : Type*} [DecidableEq Q_t] [LinearOrder Q_t]
    (Qz : Finset Q_t) (c : ℂ) (W f : Q_t → ℝ → ℝ) (q : Q_t) (u : Q_t → ℝ) :
    SCCube.k8Field Qz (fun _ => c) W f q u = c * SCCube.k8Field Qz (fun _ => (1 : ℂ)) W f q u := by
  unfold SCCube.k8Field
  split_ifs <;> ring

private lemma pderiv_k8Field_const_factor {Q_t : Type*} [DecidableEq Q_t] [LinearOrder Q_t]
    (Qz : Finset Q_t) (c : ℂ) (W f : Q_t → ℝ → ℝ) (q e : Q_t) (u : Q_t → ℝ) :
    SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
      c * SCCube.pderiv (SCCube.k8Field Qz (fun _ => (1 : ℂ)) W f q) e u := by
  unfold SCCube.pderiv
  have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
      fun t : ℝ => c * SCCube.k8Field Qz (fun _ => (1 : ℂ)) W f q (Function.update u e t) := by
    funext t; exact k8Field_const_factor Qz c W f q _
  rw [hfn]
  exact deriv_const_mul_field c

private lemma Bmat_k8Field_sub {Q_t : Type*} [DecidableEq Q_t] [LinearOrder Q_t]
    (Qz : Finset Q_t) (c₁ c₂ : ℂ) (W f : Q_t → ℝ → ℝ) (q e : Q_t) (u : Q_t → ℝ) :
    SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₁) W f) () q e u -
      SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₂) W f) () q e u =
    SCCube.Bmat (fun _ : Unit => SCCube.k8Field Qz (fun _ => c₁ - c₂) W f) () q e u := by
  unfold SCCube.Bmat
  rw [pderiv_k8Field_const_factor Qz c₁, pderiv_k8Field_const_factor Qz c₂,
    pderiv_k8Field_const_factor Qz (c₁ - c₂)]
  ring

/-- `unitOutput` is strictly linear in the coefficient function `R : (Dart x → Bool) → ℂ`
across all five channels (`.phys`, `.aux`, `.mat`, `.fore`, `.stop`). -/
theorem unitOutput_sub (η : D6.Sample L₀ p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R₁ R₂ : (D8.Dart x → Bool) → ℂ) :
    altAgy.unitOutput L₀ p x η r D pins z pm R₁ -
      altAgy.unitOutput L₀ p x η r D pins z pm R₂ =
    altAgy.unitOutput L₀ p x η r D pins z pm (fun s => R₁ s - R₂ s) := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  unfold altAgy.unitOutput
  dsimp only
  cases r.ch with
  | fore => simp
  | stop => simp
  | phys =>
    unfold SCCube.k8Rt
    ring
  | aux =>
    rw [← mul_sub, Bmat_k8Field_sub]
  | mat =>
    rw [← mul_sub]
    congr 1
    split_ifs
    · exact Bmat_k8Field_sub _ _ _ _ _ _ _ _
    · set e := D4.undart x (r.matIO.getD (0, 0)).2
      rw [k8Field_const_factor _ (R₁ (Function.update pm e true) - R₁ (Function.update pm e false)),
        k8Field_const_factor _ (R₂ (Function.update pm e true) - R₂ (Function.update pm e false)),
        k8Field_const_factor _ ((R₁ (Function.update pm e true) - R₂ (Function.update pm e true)) -
          (R₁ (Function.update pm e false) - R₂ (Function.update pm e false)))]
      ring
    · simp

private lemma card_routeE {n : ℕ} (z : SC.Proj.Pos n) : (SC.Proj.routeE z).card = z.length := by
  unfold SC.Proj.routeE
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro a ha b hb heq
    have ha' : a < z.length := mem_range.mp ha
    have hb' : b < z.length := mem_range.mp hb
    have hlen := congrArg List.length heq
    simp only [List.length_take, min_eq_left (Nat.succ_le_of_lt ha'),
      min_eq_left (Nat.succ_le_of_lt hb')] at hlen
    omega

private lemma max_le_unionLen_pair {n : ℕ} (z a : SC.Proj.Pos n) :
    max z.length a.length ≤ SC.Proj.unionLen [z, a] := by
  unfold SC.Proj.unionLen
  simp only [List.foldr_cons, List.foldr_nil, union_empty]
  exact max_le (card_routeE z ▸ card_le_card subset_union_left)
    (card_routeE a ▸ card_le_card subset_union_right)

private lemma dpow_mono_le' {x y : ℝ} (hxy : x ≤ y) :
    SC.Proj.dpow (d - 1) y ≤ SC.Proj.dpow (d - 1) x := by
  unfold SC.Proj.dpow
  have hd1 : (1 : ℝ) ≤ ((d - 1 + 1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 + 1 := by omega
    exact_mod_cast this
  exact Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hxy)

/-- Pure `(d, ε, h)`-only prefactor for the sharp `(K6)` + `(B23)` switch-difference bound. -/
def C_altDiff : ℝ :=
  D0.reserve hd ε h *
    Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5)))

lemma C_altDiff_pos : 0 < C_altDiff hd ε h := by
  unfold C_altDiff
  exact mul_pos (D0.reserve_pos hd h) (Real.exp_pos _)

lemma reserve_le_C_altDiff : D0.reserve hd ε h ≤ C_altDiff hd ε h := by
  unfold C_altDiff
  have hexp : 1 ≤ Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) +
      ((D0.layout hd ε).Lblk : ℝ) + 5))) := by
    refine Real.one_le_exp (mul_nonneg (cAlt_pos hd).le ?_)
    positivity
  exact le_mul_of_one_le_right (D0.reserve_pos hd h).le hexp

private lemma shortAt_false_self {n : ℕ} (b : ℕ) (T0 : Probe2Layout.PTree n) :
    SC.Proj.shortAt b T0 (fun _ => false) = T0 := by
  induction T0 with
  | leaf => rfl
  | node c ih =>
    unfold SC.Proj.shortAt
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; funext i; exact ih i

private lemma nodes_promAt_sub {n : ℕ} (T0 : Probe2Layout.PTree n) (st : SC.Proj.Pos n → Bool) :
    SC.Proj.nodes (SC.Proj.promAt T0 st) ⊆ SC.Proj.nodes T0 := by
  induction T0 generalizing st with
  | leaf => exact Subset.rfl
  | node c ih =>
    intro γ hγ
    unfold SC.Proj.promAt at hγ
    split_ifs at hγ
    · simp only [SC.Proj.nodes, Finset.notMem_empty] at hγ
    · cases γ with
      | nil => exact CompT11.nil_mem_nodes_node_t11 c
      | cons i rest =>
        rw [CompT11.mem_nodes_cons_t11] at hγ ⊢
        exact ih i _ hγ

private lemma tfeas_of_realize_indep' (D : D8.SlotD x.V d)
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (st : SC.Proj.Pos (d - 1) → Bool) {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) :
    SC.Proj.TFeas (SC.Proj.promAt (D8.T0D D) st) (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
  have hind : IsIndep x.P.G σ := (mem_filter.mp hσ).2
  constructor
  · intro hu
    have hu' : D.u ∈ σ := of_decide_eq_true hu
    unfold D8.sigTD SC.Proj.pullS
    cases hl : CompT11.layLab D.c [] with
    | none => rfl
    | some v => exact decide_eq_false fun hv => hind D.u hu' v hv (hR.2.1 v hl).1
  · intro γ hγ i hγ_occ
    have hγT : γ ∈ SC.Proj.nodes (D8.T0D D) := nodes_promAt_sub (D8.T0D D) st hγ
    unfold D8.sigTD SC.Proj.pullS at hγ_occ ⊢
    cases hl1 : CompT11.layLab D.c γ with
    | none => simp [hl1] at hγ_occ
    | some v =>
      rw [hl1] at hγ_occ
      have hv : v ∈ σ := of_decide_eq_true hγ_occ
      cases hl2 : CompT11.layLab D.c (γ ++ [i]) with
      | none => rfl
      | some w => exact decide_eq_false fun hw => hind v hv w hw (hR.2.2.1 γ hγT i v w hl1 hl2).1

/-- **Sharp `(K6)` + `(B23)` switch-difference bound on `heatCoef` at `s = none`**:
gives exponential decay `exp (-(cAlt d * g0))` in the switch distance `g0` while retaining
`alphaK5T * (1 - etaAlt)` in `z.length`. -/
theorem heatCoef_diff_none_le (D : D8.SlotD x.V d)
    (hbal : Probe2Layout.PTree.Balanced 4 (D8.T0D D))
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    (pins : D8.Mask d) {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (g0 : ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) :
    ‖altAgy.heatCoef hd Q ε h p x D none pins σ (some g0) z pm -
      altAgy.heatCoef hd Q ε h p x D none pins σ none z pm‖ ≤
      C_altDiff hd ε h *
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) *
        Real.exp (-(cAlt d * (g0 : ℝ))) := by
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := altAgyR2.proj6_const_le_reserve hd ε h
  have hStop : SC.Proj.StopOK (K₀).Lblk (K₀).bblk (D8.T0D D) (fun _ => false) := by
    intro r hr; simp at hr
  let st := D8.marks x D (pins ∪ D8.terminals x K₀ D none)
    (fun e => if e.2 = D8.zVD D z then false else pm e)
  have hfeas : SC.Proj.TFeas (SC.Proj.actT (K₀).bblk (D8.T0D D) (fun _ => false) st)
      (decide (D.u ∈ σ)) (D8.sigTD D σ) := by
    rw [SC.Proj.actT, shortAt_false_self]
    exact tfeas_of_realize_indep' x D hR st hσ
  have hL_eq : (K₀).Lblk = D0.len d (D0.small hd ε) := rfl
  have hb_eq : (K₀).bblk = ConcreteCA1.L.bblkT d (D0.small hd ε) := rfl
  have hB_eq : (K₀).Bbuf = (D0.layout hd ε).Bbuf := rfl
  have hL_eq' : (K₀).Lblk = (D0.layout hd ε).Lblk := rfl
  have hω_eq : (K₀).omegaK4 = ConcreteCA1.L.omegaT d (D0.early hd ε) := rfl
  have hα_half := alphaK5T_ge_half hd ε h
  have hω_half := one_sub_omegaT_ge_half hd ε
  have hη_pos := etaAlt_pos
  have hη_lt := etaAlt_lt_half
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hd_eq : (d - 1 + 1 : ℕ) = d := by omega
  have hRHS_nn : 0 ≤ C_altDiff hd ε h *
      SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) *
      Real.exp (-(cAlt d * (g0 : ℝ))) :=
    mul_nonneg (mul_nonneg (C_altDiff_pos hd ε h).le (SC.Proj.dpow_nonneg _ _)) (Real.exp_pos _).le
  -- Rewrite the norm of the difference of two real `z4KOrig` values
  unfold altAgy.heatCoef
  dsimp only [SCShort.z4KOrig]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold SC.Proj.k4C
  have hfalse : (fun _ : SC.Proj.Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
    funext _; simp
  cases hc : SC.Phi.K4.k4case2 (K₀).Lblk (K₀).bblk (K₀).Bbuf (K₀).omegaK4 g0
      (D8.T0D D) D.J (fun _ => False) with
  | b | d =>
    simp only [sub_self, abs_zero]
    exact hRHS_nn
  | a =>
    -- Case `a`: `la Lblk (lamK ω g0 Bbuf) = 0`, so `(1 - ω) * g0 < 4 * Bbuf + Lblk + 5`,
    -- giving `g0 ≤ 2 * (4 * Bbuf + Lblk + 5)`.
    have hla0 : Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) = 0 := by
      unfold SC.Phi.K4.k4case2 at hc
      dsimp only at hc
      split_ifs at hc with h0
      exact h0
    have hg0_bd : (g0 : ℝ) ≤ 2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5) := by
      have hL1 : 1 ≤ (K₀).Lblk := by
        rw [hL_eq]; unfold D0.len; exact le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
      have hlam_lt : Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf < 1 + ((K₀).Lblk : ℝ) := by
        by_contra hge
        push Not at hge
        have h1 : 1 ≤ Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf := by
          have : (1 : ℝ) ≤ ((K₀).Lblk : ℝ) := by exact_mod_cast hL1
          linarith
        have hfl : 1 ≤ ⌊(Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - 1) / ((K₀).Lblk : ℝ)⌋₊ := by
          rw [Nat.one_le_floor_iff, one_le_div (by exact_mod_cast hL1 : (0 : ℝ) < (K₀).Lblk)]
          linarith
        have hpos : 0 < Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) := by
          unfold Probe2Layout.la; exact Nat.mul_pos hL1 hfl
        omega
      unfold Probe2Layout.lamK at hlam_lt
      rw [hB_eq, hL_eq', hω_eq] at hlam_lt
      nlinarith
    simp only [zero_sub, abs_neg]
    have h1 := hk6.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
      (D8.sigTD D σ) hfeas z
    simp only [SC.Proj.actT, shortAt_false_self, hL_eq, hb_eq] at h1 ⊢
    have hdp : SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (z.length : ℝ)) ≤
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) :=
      dpow_mono_le' (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by linarith) (by linarith)) (Nat.cast_nonneg _))
    have hexp_ge : 1 ≤ Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) +
        ((D0.layout hd ε).Lblk : ℝ) + 5))) * Real.exp (-(cAlt d * (g0 : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [cAlt_pos hd])
    calc |SC.Proj.k3C (D0.len d (D0.small hd ε)) _ _ none (decide (D.u ∈ σ)) (D8.sigTD D σ) z|
        ≤ (D0.proj6 hd ε h).choose *
            SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (z.length : ℝ)) := h1
      _ ≤ D0.reserve hd ε h *
            SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) :=
          mul_le_mul hC6 hdp (SC.Proj.dpow_nonneg _ _) (D0.reserve_pos hd h).le
      _ ≤ (D0.reserve hd ε h *
            SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ))) *
            (Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) +
              ((D0.layout hd ε).Lblk : ℝ) + 5))) * Real.exp (-(cAlt d * (g0 : ℝ)))) :=
          le_mul_of_one_le_right (mul_nonneg (D0.reserve_pos hd h).le (SC.Proj.dpow_nonneg _ _)) hexp_ge
      _ = _ := by unfold C_altDiff; ring
  | c =>
    -- Case `c`: apply `D0.proj6.2.2.1.2` (`unionLen [z, a] ≥ max z.length a.length`).
    set a := SC.Proj.k4a (K₀).Lblk (K₀).Bbuf (K₀).omegaK4 g0 D.J
    have hsw := (hk6.2.2.1 (D8.T0D D) hbal (fun _ => false) hStop st (decide (D.u ∈ σ))
      (D8.sigTD D σ) hfeas (K₀).Bbuf (K₀).omegaK4 g0 D.J
      (by rw [hfalse]; exact hc) z).2
    simp only [SC.Proj.actT, shortAt_false_self, hL_eq, hb_eq] at hsw ⊢
    -- Lower bound `a.length = la Lblk (lamK ω g0 Bbuf)` in terms of `g0`:
    have hla_ne : Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) ≠ 0 :=
      SC.Phi.K4.k4case2_pos (by rw [hc]; decide)
    have hL1 : 1 ≤ (K₀).Lblk := by
      rw [hL_eq]; unfold D0.len; exact le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
    have hlam1 : 1 ≤ Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf := by
      by_contra hlt
      push Not at hlt
      have hfl0 : ⌊(Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - 1) / ((K₀).Lblk : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by
          have : (0 : ℝ) < (K₀).Lblk := by exact_mod_cast hL1
          exact (div_lt_one this).mpr (by linarith))
      exact hla_ne (by unfold Probe2Layout.la; rw [hfl0, mul_zero])
    have hal_eq : a.length = Probe2Layout.la (K₀).Lblk (Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf) := by
      simp [a, SC.Proj.k4a, SC.Phi.K4.chainPath]
    have ha_ge : Probe2Layout.lamK (K₀).omegaK4 g0 (K₀).Bbuf - (1 + ((K₀).Lblk : ℝ)) ≤ (a.length : ℝ) := by
      have hsp := (Probe2Layout.la_spec hL1 hlam1).2
      rw [hal_eq]
      unfold Probe2Layout.la at hsp ⊢
      push_cast at hsp ⊢
      linarith
    have ha_ge' : (1 / 2 : ℝ) * (g0 : ℝ) -
        (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5) ≤ (a.length : ℝ) := by
      unfold Probe2Layout.lamK at ha_ge
      rw [hB_eq, hL_eq', hω_eq] at ha_ge
      nlinarith [Nat.cast_nonneg (α := ℝ) g0]
    -- Split `unionLen [z, a] ≥ (1 - etaAlt) * z.length + etaAlt * a.length`:
    have hu_ge : (1 - etaAlt) * (z.length : ℝ) + etaAlt * (a.length : ℝ) ≤
        (SC.Proj.unionLen [z, a] : ℝ) := by
      have hm : (max z.length a.length : ℝ) ≤ (SC.Proj.unionLen [z, a] : ℝ) := by
        exact_mod_cast max_le_unionLen_pair z a
      have hz_le : (z.length : ℝ) ≤ (SC.Proj.unionLen [z, a] : ℝ) := (le_max_left _ _).trans hm
      have ha_le : (a.length : ℝ) ≤ (SC.Proj.unionLen [z, a] : ℝ) := (le_max_right _ _).trans hm
      nlinarith
    have hα0 : 0 < ConcreteCA1.L.alphaK5T d (D0.small hd ε) := by linarith
    -- Convert `dpow (d - 1) (α * unionLen)` to `dpow (α * (1 - η) * z.len) * exp(-cAlt * g0) * exp(const)`
    have hdp_split : SC.Proj.dpow (d - 1)
        (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (SC.Proj.unionLen [z, a] : ℝ)) ≤
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) *
        Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5))) *
        Real.exp (-(cAlt d * (g0 : ℝ))) := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hd_eqR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
      have h1 : SC.Proj.dpow (d - 1)
          (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (SC.Proj.unionLen [z, a] : ℝ)) ≤
          SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
            ((1 - etaAlt) * (z.length : ℝ) + etaAlt * (a.length : ℝ))) :=
        dpow_mono_le' (mul_le_mul_of_nonneg_left hu_ge hα0.le)
      refine h1.trans ?_
      unfold SC.Proj.dpow
      rw [hd_eqR, Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcalc : Real.log d * -(ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
            ((1 - etaAlt) * (z.length : ℝ) + etaAlt * (a.length : ℝ))) =
          Real.log d * -(ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) -
            Real.log d * (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * etaAlt * (a.length : ℝ)) := by ring
      rw [hcalc]
      have hrate_ge : 2 * cAlt d ≤ Real.log d * (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * etaAlt) := by
        unfold cAlt
        have hmul := mul_le_mul_of_nonneg_right hα_half (mul_nonneg hlog.le hη_pos.le)
        linarith
      have ha_nn : (0 : ℝ) ≤ (a.length : ℝ) := Nat.cast_nonneg _
      nlinarith [cAlt_pos hd]
    calc _ ≤ (D0.proj6 hd ε h).choose *
            SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (SC.Proj.unionLen [z, a] : ℝ)) := by
          simpa only [a, hL_eq] using hsw
      _ ≤ D0.reserve hd ε h *
            (SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * (z.length : ℝ)) *
            Real.exp (cAlt d * (2 * (4 * ((D0.layout hd ε).Bbuf : ℝ) + ((D0.layout hd ε).Lblk : ℝ) + 5))) *
            Real.exp (-(cAlt d * (g0 : ℝ)))) :=
          mul_le_mul hC6 hdp_split (SC.Proj.dpow_nonneg _ _) (D0.reserve_pos hd h).le
      _ = _ := by unfold C_altDiff; ring

/-- **Unified sharp `(K6)` + `(B23)` bound on `unitAtDepth` at `s = none`**:
covers BOTH `r.alt = none` AND `r.alt = some (h_alt, ±)` across `.phys`, `.aux`, `.mat`,
retaining `alphaK5T * (1 - etaAlt)` in `(D4.mainLeg r).length - 2` AND `exp (-(cAlt d * h_alt))`. -/
theorem unitAtDepth_short_sharp_le (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (i : D6.Index d x.t) (n : ℕ) :
    ‖altAgy.unitAtDepth L₀ p x w η I r i n none‖ ≤
      altAgy.outputConst d * C_altDiff hd ε h *
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
          ((D4.mainLeg r).length - 2 : ℕ)) *
        Real.exp (-(cAlt d * ((r.alt.map Prod.fst).getD 0 : ℝ))) := by
  set M_sh : ℝ := C_altDiff hd ε h *
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
      ((D4.mainLeg r).length - 2 : ℕ)) *
    Real.exp (-(cAlt d * ((r.alt.map Prod.fst).getD 0 : ℝ)))
  have hM_nn : 0 ≤ M_sh :=
    mul_nonneg (mul_nonneg (C_altDiff_pos hd ε h).le (SC.Proj.dpow_nonneg _ _)) (Real.exp_pos _).le
  have hRHS_eq : altAgy.outputConst d * C_altDiff hd ε h *
      SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
        ((D4.mainLeg r).length - 2 : ℕ)) *
      Real.exp (-(cAlt d * ((r.alt.map Prod.fst).getD 0 : ℝ))) = altAgy.outputConst d * M_sh := by
    unfold M_sh; ring
  rw [hRHS_eq]
  have hzero_case (hN : SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅) :
      ‖altAgy.unitAtDepth L₀ p x w η I r i n none‖ ≤ altAgy.outputConst d * M_sh := by
    have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none = 0 := by
      rcases hch with h1 | h1 | h1 <;> simp [altAgy.unitAtDepth, h1, D8.layout, hN]
    rw [hmatch, norm_zero]
    exact mul_nonneg (altAgy.outputConst_nonneg d) hM_nn
  by_cases hn : n = 0
  · exact hzero_case (altAgyR2.slot_nodes_empty_of_trivial hd x w i n (Or.inl hn))
  cases hphys : D6.physical x w i with
  | none => exact hzero_case (altAgyR2.slot_nodes_empty_of_trivial hd x w i n (Or.inr (Or.inl hphys)))
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x w j s with
    | none =>
      exact hzero_case (altAgyR2.slot_nodes_empty_of_trivial hd x w i n
        (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩)))
    | some u =>
      by_cases hw1 : D6.weight x w i (some (j, s)) = 1
      · exact hzero_case (altAgyR2.slot_nodes_empty_of_trivial hd x w i n
          (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩)))
      · have hjle := altAgyR2.d6_physical_pos_le x w i hphys
        have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
          (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
        obtain ⟨_, _, _, hbal, hR⟩ :=
          P7.altAgy.slot_geom x w hd i hphys hroot hadj hw1 (n := n) (by omega)
        have hcard := altAgyR2.slot_arm_card_le_one hd x ht w hw i n (D4.mainLeg r)
        set D := D8.slot x w i n
        set draw := D6.observed x L₀ p η
        set y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
        set pm := D8.status L₀ p x w y₀ i
        set pins := D8.terminals x K₀ D none
        have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none =
            ∑ z ∈ (SC.Proj.nodes (D8.T0D D)).filter (fun z => D8.arm x D z = some (D4.mainLeg r)),
              D8.endpoint x w r fun g =>
                altAgy.unitOutput L₀ p x η r D pins z pm
                  (D8.heat x K₀ D none pins draw.spin g z) := by
          rcases hch with h1 | h1 | h1 <;>
            simp only [altAgy.unitAtDepth, h1, D8.layout, ← Finset.sum_filter, D, draw, y₀, pm, pins]
        rw [hmatch]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ z ∈ (SC.Proj.nodes (D8.T0D D)).filter (fun z => D8.arm x D z = some (D4.mainLeg r)),
            ‖D8.endpoint x w r fun g =>
              altAgy.unitOutput L₀ p x η r D pins z pm
                (D8.heat x K₀ D none pins draw.spin g z)‖ ≤ altAgy.outputConst d * M_sh := by
          intro z hz
          have hzA : D8.arm x D z = some (D4.mainLeg r) := (mem_filter.mp hz).2
          have hzlen : z.length = (D4.mainLeg r).length - 2 := by
            have := altAgyR2.arm_length_eq x D hzA; omega
          have htrD : ∀ σ : Finset x.V, ‖(SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℂ)‖ ≤ 1 := fun σ => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact altAgy.trD_abs_le_one (by omega) (decide (D.u ∈ σ)) (D8.sigTD D σ) z
          unfold D8.endpoint
          cases halt : r.alt with
          | none =>
            dsimp only
            have hR_bd : ∀ pm', ‖D8.heat x K₀ D none pins draw.spin none z pm'‖ ≤ M_sh := fun pm' => by
              have hheat_eq : D8.heat x K₀ D none pins draw.spin none z pm' =
                  altAgy.heatCoef hd Q ε h p x D none pins η.1 none z pm' *
                    (SC.Proj.trD (decide (D.u ∈ η.1)) (D8.sigTD D η.1) z : ℂ) := rfl
              rw [hheat_eq, norm_mul]
              have h1 := altAgyR2.heatCoef_none_le_k6 hd Q ε h p x D hbal hR pins hη none z pm'
              have hheat : ‖altAgy.heatCoef hd Q ε h p x D none pins η.1 none z pm'‖ *
                  ‖(SC.Proj.trD (decide (D.u ∈ η.1)) (D8.sigTD D η.1) z : ℂ)‖ ≤
                  D0.reserve hd ε h * SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * z.length) :=
                (mul_le_of_le_one_right (norm_nonneg _) (htrD η.1)).trans h1
              refine hheat.trans ?_
              have hdp : SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * z.length) ≤
                  SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
                    ((D4.mainLeg r).length - 2 : ℕ)) := by
                rw [hzlen]
                have hα := alphaK5T_ge_half hd ε h
                have hη := etaAlt_pos
                exact dpow_mono_le' (mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (by linarith) (by linarith)) (Nat.cast_nonneg _))
              have hM_eq : M_sh = C_altDiff hd ε h *
                  SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
                    ((D4.mainLeg r).length - 2 : ℕ)) := by
                simp [M_sh, halt]
              rw [hM_eq]
              exact mul_le_mul (reserve_le_C_altDiff hd ε h) hdp (SC.Proj.dpow_nonneg _ _) (C_altDiff_pos hd ε h).le
            exact altAgy.unitOutput_norm_le hd Q ε h p x η r D pins z pm _ hM_nn hR_bd
          | some hp =>
            rcases hp with ⟨g0, pos⟩
            dsimp only
            have hdiff_bd : ∀ pm', ‖D8.heat x K₀ D none pins draw.spin (some g0) z pm' -
                D8.heat x K₀ D none pins draw.spin none z pm'‖ ≤ M_sh := fun pm' => by
              have hsub_eq : D8.heat x K₀ D none pins draw.spin (some g0) z pm' -
                  D8.heat x K₀ D none pins draw.spin none z pm' =
                  (altAgy.heatCoef hd Q ε h p x D none pins η.1 (some g0) z pm' -
                    altAgy.heatCoef hd Q ε h p x D none pins η.1 none z pm') *
                    (SC.Proj.trD (decide (D.u ∈ η.1)) (D8.sigTD D η.1) z : ℂ) := by
                have h1 : D8.heat x K₀ D none pins draw.spin (some g0) z pm' =
                    altAgy.heatCoef hd Q ε h p x D none pins η.1 (some g0) z pm' *
                      (SC.Proj.trD (decide (D.u ∈ η.1)) (D8.sigTD D η.1) z : ℂ) := rfl
                have h2 : D8.heat x K₀ D none pins draw.spin none z pm' =
                    altAgy.heatCoef hd Q ε h p x D none pins η.1 none z pm' *
                      (SC.Proj.trD (decide (D.u ∈ η.1)) (D8.sigTD D η.1) z : ℂ) := rfl
                rw [h1, h2]; ring
              rw [hsub_eq, norm_mul]
              have hdiff := heatCoef_diff_none_le hd Q ε h p x D hbal hR pins hη g0 z pm'
              have hM_eq : M_sh = C_altDiff hd ε h *
                  SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
                    (z.length : ℝ)) * Real.exp (-(cAlt d * (g0 : ℝ))) := by
                simp [M_sh, halt, hzlen]
              rw [hM_eq]
              exact (mul_le_of_le_one_right (norm_nonneg _) (htrD η.1)).trans hdiff
            split_ifs
            · rw [unitOutput_sub hd Q ε h p x η r D pins z pm]
              exact altAgy.unitOutput_norm_le hd Q ε h p x η r D pins z pm _ hM_nn hdiff_bd
            · rw [norm_neg, unitOutput_sub hd Q ε h p x η r D pins z pm]
              exact altAgy.unitOutput_norm_le hd Q ε h p x η r D pins z pm _ hM_nn hdiff_bd
            · rw [norm_zero]; exact mul_nonneg (altAgy.outputConst_nonneg d) hM_nn
        calc ∑ z ∈ (SC.Proj.nodes (D8.T0D D)).filter (fun z => D8.arm x D z = some (D4.mainLeg r)),
              ‖D8.endpoint x w r fun g =>
                altAgy.unitOutput L₀ p x η r D pins z pm
                  (D8.heat x K₀ D none pins draw.spin g z)‖
            ≤ ∑ _z ∈ (SC.Proj.nodes (D8.T0D D)).filter (fun z => D8.arm x D z = some (D4.mainLeg r)),
                (altAgy.outputConst d * M_sh) := sum_le_sum hterm
          _ = (((SC.Proj.nodes (D8.T0D D)).filter (fun z => D8.arm x D z = some (D4.mainLeg r))).card : ℝ) *
                (altAgy.outputConst d * M_sh) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * (altAgy.outputConst d * M_sh) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn)
          _ = altAgy.outputConst d * M_sh := one_mul _

include hd in
private lemma nodes_cutC_truncCut_length_lt (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n))) :
    z.length < n := by
  obtain ⟨γ, hγS, _, hlen⟩ := CompT11.nodes_layT_t11 (D8.slot x w i n).c hz
  rw [← hlen]
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
  rw [hDc] at hγS
  unfold D8.cutC at hγS
  have hdeq : d = d - 1 + 1 := by omega
  rw [dif_pos hdeq] at hγS
  have hcast : ∀ {d₁ d₂ : ℕ} (he : d₁ = d₂) (T : SCCutsPre.Cut x.V d₁)
      (γ : List (Fin (d₂ + 1))), γ ∈ (cast (congrArg (SCCutsPre.Cut x.V) he) T).S →
      ∃ γ' ∈ T.S, γ'.length = γ.length := by
    rintro d₁ _ rfl T γ hγ; exact ⟨γ, hγ, rfl⟩
  obtain ⟨γ', hγ', hleq⟩ := hcast hdeq _ γ hγS
  rw [← hleq]
  exact (mem_filter.mp hγ').2

/-- **Depth truncation vanishing**: `unitAtDepth L₀ p x w η I r i n none = 0` whenever
`n < (D4.mainLeg r).length - 1` (for `.phys`, `.aux`, `.mat`). -/
theorem unitAtDepth_short_zero_of_lt_armLen (w : Word d x.t) (η : D6.Sample L₀ p x)
    (I : IRec2 d) (r : RowD) (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : D6.Index d x.t) (n : ℕ) (hn : n < (D4.mainLeg r).length - 1) :
    altAgy.unitAtDepth L₀ p x w η I r i n none = 0 := by
  have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none =
      ∑ z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)),
        if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            altAgy.unitOutput L₀ p x η r (D8.slot x w i n)
              (D8.terminals x K₀ (D8.slot x w i n) none) z
              (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)
              (D8.heat x K₀ (D8.slot x w i n) none (D8.terminals x K₀ (D8.slot x w i n) none)
                (D6.observed x L₀ p η).spin g z)
        else 0 := by
    rcases hch with h1 | h1 | h1 <;> simp [altAgy.unitAtDepth, h1, D8.layout]
  rw [hmatch]
  refine sum_eq_zero fun z hz => if_neg fun harm => ?_
  have h1 := nodes_cutC_truncCut_length_lt hd x w i n hz
  have h2 := altAgyR2.arm_length_eq x (D8.slot x w i n) harm
  omega

/-- Minimal `SC.Phi.Filter.FGeom x.V` wrapping `(x.P.GS, SCB25.bareVtx x.P w, x.t)` for `GeomG37`. -/
def fgeomOf (w : Word d x.t) : SC.Phi.Filter.FGeom x.V where
  G := x.P.GS
  N := x.t
  v := SCB25.bareVtx x.P w
  Own := PEmpty
  kind := PEmpty.elim
  α := PEmpty.elim
  ω := PEmpty.elim
  μ := PEmpty.elim
  Obs := ∅
  Row := PEmpty
  owner := PEmpty.elim
  pos := PEmpty.elim
  isD := PEmpty.elim
  stop := PEmpty.elim
  legs := PEmpty.elim
  main := PEmpty.elim
  succSlot := PEmpty.elim
  isFore := PEmpty.elim
  strMem := PEmpty.elim
  i₁ := PEmpty.elim

/-- **Deterministic `Jcap` guard for directional `.phys`/`.aux`/`.mat` `.static` rows**:
whenever `unitBefore L₀ p x w η I r (.inr (j, s)) ≠ 0` with `r.term = .static`, `r.pos = j.val`,
and `(D4.mainLeg r).length - 1 ≤ r.traj`, the issuing pivot `j.val` lies in
`SCGeom.Jcap (fgeomOf x w) L₀.Cm 0 ((D4.mainLeg r).length - 1)`. -/
theorem static_short_mem_Jcap (w : Word d x.t) (_hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hst : r.term = .static)
    (j : Fin (x.t + 1)) (s : Fin d) (hpos : r.pos = j.val)
    (htraj : (D4.mainLeg r).length - 1 ≤ r.traj)
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j, s)) ≠ 0) :
    j.val ∈ SCGeom.Jcap (fgeomOf x w) (L₀).Cm 0 ((D4.mainLeg r).length - 1) := by
  unfold SCGeom.Jcap
  rw [mem_filter, mem_range]
  refine ⟨j.isLt, ?_⟩
  simp only [Nat.sub_zero]
  set draw := D6.observed x L₀ p η
  set rp := D6.actual x w L₀ draw.status
  set R := rp.F.R (.inr (j, s))
  set S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat
  set N := D4.lowRange L₀ r
  have hsh_f : rp.short (.inr (j, s)) = false := rfl
  have hval : altAgy.unitBefore L₀ p x w η I r (.inr (j, s)) =
      if S < N then altAgy.unitAtDepth L₀ p x w η I r (.inr (j, s)) S none
      else altAgy.unitAtDepth L₀ p x w η I r (.inr (j, s))
        (D8.first L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) (.inr (j, s))
          (SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)) R
          (SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0) + (L₀).block.Dc)) none := by
    rcases hch with h1 | h1 | h1 <;>
      simp [altAgy.unitBefore, h1, hsh_f, hst, SC.KID.RowSplitKind.termVal, S, N, R, rp, draw]
  have hle_S : (D4.mainLeg r).length - 1 ≤ S := by
    by_cases hSN : S < N
    · rw [hval, if_pos hSN] at hne
      by_contra hlt
      exact hne (unitAtDepth_short_zero_of_lt_armLen hd Q ε h p x w η I r hch (.inr (j, s)) S (by omega))
    · push Not at hSN
      have hM : 1 ≤ (L₀).M := (show 1 ≤ 4 by decide).trans (D0.stopSlope_ge hd)
      have hN_ge : r.traj ≤ N := by
        unfold N D4.lowRange SCStops.Ng SCStops.gOf
        dsimp only
        have : r.traj ≤ r.traj + (r.alt.map Prod.fst).getD 0 := Nat.le_add_right _ _
        nlinarith
      exact htraj.trans (hN_ge.trans hSN)
  have hS_le : (S : ℕ∞) ≤ Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) (L₀).Cm j.val := by
    change (S : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm j.val
    rw [← hpos]
    have hfin : min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := R)) (min_le_left _ _)
    have hcoe : (S : ℕ∞) = min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos) :=
      ENat.natCast_toNat hfin
    rw [hcoe]
    exact min_le_right _ _
  exact (Nat.cast_le.mpr hle_S).trans hS_le

end SwitchDiffAndJcap

/-! ## 3. Concrete `GeomG37.ShPair` instantiation and weighted stretch-loop `L²` bound -/

section ShPairConcrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Bounded-degree simple-path extension count: starting from any `Nodup` `IsChain` prefix `Q`
of length `≥ 2`, there are at most `d ^ k` simple-path extensions of `k` additional vertices. -/
private lemma card_simple_ext_ge_two (G : SimpleGraph x.V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ d + 1) :
    ∀ (k : ℕ) (Q : List x.V), 2 ≤ Q.length → Q.Nodup → Q.IsChain G.Adj →
      ∀ (S : Finset (List x.V)),
        (∀ A ∈ S, A.length = Q.length + k ∧ Q <+: A ∧ A.Nodup ∧ A.IsChain G.Adj) →
        S.card ≤ d ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro Q _ _ _ S hS
    rw [pow_zero]
    refine Finset.card_le_one.mpr fun A₁ h₁ A₂ h₂ => ?_
    obtain ⟨hl₁, hp₁, _, _⟩ := hS A₁ h₁
    obtain ⟨hl₂, hp₂, _, _⟩ := hS A₂ h₂
    have he₁ : A₁ = Q := by
      obtain ⟨t, ht⟩ := hp₁
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp at this; omega)
      subst ht0; simpa using ht.symm
    have he₂ : A₂ = Q := by
      obtain ⟨t, ht⟩ := hp₂
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp at this; omega)
      subst ht0; simpa using ht.symm
    exact he₁.trans he₂.symm
  | succ k ih =>
    intro Q hQlen hQnd hQch S hS
    -- Split `Q = pre ++ [prev, u]` using `2 ≤ Q.length`
    have hQne : Q ≠ [] := by intro h; simp [h] at hQlen
    let u := Q.getLast hQne
    have hQdrop_ne : Q.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    let prev := Q.dropLast.getLast hQdrop_ne
    have hprev_mem : prev ∈ Q := List.dropLast_subset Q (List.getLast_mem hQdrop_ne)
    have hprev_adj : G.Adj prev u := by
      have hsub : Q = Q.dropLast.dropLast ++ [prev, u] := by
        have h1 : Q = Q.dropLast ++ [u] := (List.dropLast_append_getLast hQne).symm
        have h2 : Q.dropLast = Q.dropLast.dropLast ++ [prev] :=
          (List.dropLast_append_getLast hQdrop_ne).symm
        conv_lhs => rw [h1, h2, List.append_assoc]
        rfl
      rw [hsub] at hQch
      have htail := (List.isChain_append.mp hQch).2.1
      exact (List.isChain_cons_cons.mp htail).1
    -- Next vertex `y` lies in `(G.neighborFinset u).erase prev`, which has card ≤ `d`!
    let nexts : Finset x.V := (G.neighborFinset u).erase prev
    have hnexts_card : nexts.card ≤ d := by
      have hmem : prev ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u prev).mpr hprev_adj.symm
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg u; omega
    -- Fiber `S` by the `(Q.length)`-th vertex `A[Q.length]`
    have hmaps : ∀ A ∈ S, A.getD Q.length u ∈ nexts := by
      intro A hA
      obtain ⟨hAlen, hQpre, hAnd, hAch⟩ := hS A hA
      obtain ⟨t, ht⟩ := hQpre
      cases t with
      | nil => have := congrArg List.length ht; simp at this; omega
      | cons y rest =>
        have hget : A.getD Q.length u = y := by
          rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hget]
        have hne_prev : y ≠ prev := by
          intro heq; subst heq
          rw [← ht, List.nodup_append] at hAnd
          exact hAnd.2.2 prev hprev_mem prev List.mem_cons_self rfl
        have hadj_uy : G.Adj u y := by
          rw [← ht] at hAch
          have hpair := (List.isChain_append.mp hAch).2.2 u (List.getLast?_eq_some_getLast hQne) y rfl
          exact hpair
        exact mem_erase.mpr ⟨hne_prev, (SimpleGraph.mem_neighborFinset G u y).mpr hadj_uy⟩
    rw [← filter_eq_self.mpr hmaps, ← Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := nexts)
      (g := fun A => A.getD Q.length u)]
    calc ∑ y ∈ nexts, (S.filter fun A => A.getD Q.length u = y).card
        ≤ ∑ _y ∈ nexts, d ^ k := by
          refine sum_le_sum fun y hy => ?_
          have hadj_uy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp (mem_erase.mp hy).2
          by_cases hyQ : y ∈ Q
          · have hemp : S.filter (fun A => A.getD Q.length u = y) = ∅ := by
              rw [filter_eq_empty_iff]
              intro A hA heq
              obtain ⟨hAlen, hQpre, hAnd, _⟩ := hS A hA
              obtain ⟨t, ht⟩ := hQpre
              cases t with
              | nil => have := congrArg List.length ht; simp at this; omega
              | cons y' rest =>
                have hget : A.getD Q.length u = y' := by
                  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                rw [hget] at heq; subst heq
                rw [← ht, List.nodup_append] at hAnd
                exact hAnd.2.2 y' hyQ y' List.mem_cons_self rfl
            rw [hemp, card_empty]; exact Nat.zero_le _
          · refine ih (Q ++ [y]) (by simp; omega)
              (List.nodup_append.mpr ⟨hQnd, List.nodup_singleton y, fun a ha b hb => by
                rw [List.mem_singleton.mp hb]; intro h'; exact hyQ (h' ▸ ha)⟩)
              (List.isChain_append.mpr ⟨hQch, List.isChain_singleton y, fun a ha b hb => by
                rw [List.getLast?_eq_some_getLast hQne] at ha
                rw [List.head?_cons] at hb
                simp only [Option.mem_def, Option.some.injEq] at ha hb
                rw [← ha, ← hb]; exact hadj_uy⟩)
              (S.filter fun A => A.getD Q.length u = y) (fun A hA => ?_)
            obtain ⟨hAS, hget⟩ := mem_filter.mp hA
            obtain ⟨hAlen, hQpre, hAnd, hAch⟩ := hS A hAS
            obtain ⟨t, ht⟩ := hQpre
            cases t with
            | nil => have := congrArg List.length ht; simp at this; omega
            | cons y' rest =>
              have hget' : A.getD Q.length u = y' := by
                rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
              rw [hget'] at hget; subst hget
              refine ⟨by simp; omega, ⟨rest, by rw [List.append_assoc]; exact ht⟩, hAnd, hAch⟩
      _ = nexts.card * d ^ k := by rw [sum_const, smul_eq_mul]
      _ ≤ d * d ^ k := Nat.mul_le_mul_right _ hnexts_card
      _ = d ^ (k + 1) := by rw [pow_succ']

include hd in
/-- Bounded-degree simple-path extension count from ANY nonempty prefix `Q`: at most `2 * d ^ k`
simple-path extensions of `k` additional vertices (`d ≥ 2`). -/
private lemma card_simple_ext_le (G : SimpleGraph x.V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ d + 1) (k : ℕ) (Q : List x.V) (hQne : Q ≠ [])
    (hQnd : Q.Nodup) (hQch : Q.IsChain G.Adj) (S : Finset (List x.V))
    (hS : ∀ A ∈ S, A.length = Q.length + k ∧ Q <+: A ∧ A.Nodup ∧ A.IsChain G.Adj) :
    S.card ≤ 2 * d ^ k := by
  classical
  by_cases h2 : 2 ≤ Q.length
  · exact (card_simple_ext_ge_two x G hdeg k Q h2 hQnd hQch S hS).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  · have hQ1 : Q.length = 1 := by
      cases Q with
      | nil => exact (hQne rfl).elim
      | cons a rest => cases rest <;> simp at h2 ⊢
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hQ1
    cases k with
    | zero =>
      have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun A₁ h₁ A₂ h₂ => by
        obtain ⟨hl₁, hp₁, _, _⟩ := hS A₁ h₁
        obtain ⟨hl₂, hp₂, _, _⟩ := hS A₂ h₂
        obtain ⟨t₁, ht₁⟩ := hp₁; obtain ⟨t₂, ht₂⟩ := hp₂
        have : t₁ = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht₁; simp at this; omega)
        have : t₂ = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht₂; simp at this; omega)
        subst t₁; subst t₂; simpa using ht₁.symm.trans ht₂
      simpa using h1.trans (by decide : 1 ≤ 2)
    | succ k =>
      let nexts := G.neighborFinset u
      have hnc : nexts.card ≤ 2 * d := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg u; omega
      have hmaps : ∀ A ∈ S, A.getD 1 u ∈ nexts := by
        intro A hA
        obtain ⟨hAlen, hQpre, _, hAch⟩ := hS A hA
        obtain ⟨t, ht⟩ := hQpre
        cases t with
        | nil => have := congrArg List.length ht; simp at this; omega
        | cons y rest =>
          have hget : A.getD 1 u = y := by rw [← ht]; rfl
          rw [hget]
          rw [← ht] at hAch
          exact (SimpleGraph.mem_neighborFinset G u y).mpr (List.isChain_cons_cons.mp hAch).1
      rw [← filter_eq_self.mpr hmaps,
        ← Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := nexts) (g := fun A => A.getD 1 u)]
      calc ∑ y ∈ nexts, (S.filter fun A => A.getD 1 u = y).card
          ≤ ∑ _y ∈ nexts, d ^ k := by
            refine sum_le_sum fun y hy => ?_
            have hadj : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hy
            have hne : u ≠ y := hadj.ne
            refine card_simple_ext_ge_two x G hdeg k [u, y] le_rfl
              (by simp [hne]) (List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton y⟩)
              (S.filter fun A => A.getD 1 u = y) fun A hA => ?_
            obtain ⟨hAS, hget⟩ := mem_filter.mp hA
            obtain ⟨hAlen, hQpre, hAnd, hAch⟩ := hS A hAS
            obtain ⟨t, ht⟩ := hQpre
            cases t with
            | nil => have := congrArg List.length ht; simp at this; omega
            | cons y' rest =>
              have hget' : A.getD 1 u = y' := by rw [← ht]; rfl
              rw [hget'] at hget; subst hget
              refine ⟨by simp at hAlen ⊢; omega, ⟨rest, by simpa using ht⟩, hAnd, hAch⟩
        _ = nexts.card * d ^ k := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 * d) * d ^ k := Nat.mul_le_mul_right _ hnc
        _ = 2 * d ^ (k + 1) := by rw [pow_succ']; ring

/-- Finite set of all capped eligible arms `(j, A)` of edge-length `r` on `(x.P.GS, bareVtx x.P w)`. -/
def cappedArms (w : Word d x.t) (r : ℕ) : Finset (Fin (x.t + 1) × List x.V) := by
  classical
  exact ((univ : Finset (Fin (x.t + 1))).filter fun j =>
      j.val ∈ SCGeom.Jcap (fgeomOf x w) ConcreteCA1.L.CmT 0 r).biUnion fun j =>
    (SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) j.val r).image (j, ·)

lemma mem_cappedArms_iff (w : Word d x.t) (r : ℕ) (a : Fin (x.t + 1) × List x.V) :
    a ∈ cappedArms x w r ↔
      a.1.val ∈ SCGeom.Jcap (fgeomOf x w) ConcreteCA1.L.CmT 0 r ∧
        a.2 ∈ SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) a.1.val r := by
  classical
  unfold cappedArms
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, hj, A, hA, heq⟩; cases heq; exact ⟨hj, hA⟩
  · rintro ⟨hj, hA⟩; exact ⟨a.1, hj, a.2, hA, rfl⟩

include hd in
/-- `SC.Hrel.HExt d 2` for uniform `d^{-r}` mass on `cappedArms x w r`. -/
theorem cappedArms_HExt (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (r : ℕ) :
    SC.Hrel.HExt d 2
      (fun a : { a // a ∈ cappedArms x w r } => a.1.2)
      (fun _ => ((d : ℝ)⁻¹) ^ r) := by
  classical
  obtain ⟨hbb0, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx.symm ▸ hbb0
  intro Qpre p hQlen
  set F := (univ : Finset { a // a ∈ cappedArms x w r }).filter fun a => Qpre <+: a.1.2
  by_cases hF : F.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hF
    have ha₀_pre : Qpre <+: a₀.1.2 := (mem_filter.mp ha₀).2
    have ha₀_arm := (SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r a₀.1).mp a₀.2).2
    have hp_le : p ≤ r := by
      have := ha₀_pre.length_le; rw [hQlen, ha₀_arm.2] at this; omega
    have hQne : Qpre ≠ [] := by intro h; simp [h] at hQlen
    have hQnd : Qpre.Nodup := ha₀_arm.1.2.1.sublist ha₀_pre.sublist
    have hQch : Qpre.IsChain x.P.GS.Adj := by
      obtain ⟨t, ht⟩ := ha₀_pre
      rw [← ht] at ha₀_arm
      exact (List.isChain_append.mp ha₀_arm.1.2.2.1).1
    -- Every `a ∈ F` has the SAME issuing pivot `j₀ = a₀.1.1` (by backbone injectivity `hbb.2`)!
    have hj_eq : ∀ a ∈ F, a.1.1 = a₀.1.1 := by
      intro a ha
      have ha_pre : Qpre <+: a.1.2 := (mem_filter.mp ha).2
      have ha_arm := (SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r a.1).mp a.2).2
      have hhead : a.1.2.head? = a₀.1.2.head? := by
        obtain ⟨t₁, ht₁⟩ := ha_pre; obtain ⟨t₂, ht₂⟩ := ha₀_pre
        rw [← ht₁, ← ht₂, List.head?_append_of_ne_nil _ hQne, List.head?_append_of_ne_nil _ hQne]
      rw [ha_arm.1.1, ha₀_arm.1.1, Option.some.injEq] at hhead
      exact Fin.ext (hbb.2 a.1.1.val a₀.1.1.val (Nat.lt_succ_iff.mp a.1.1.isLt)
        (Nat.lt_succ_iff.mp a₀.1.1.isLt) hhead)
    have hcard_F : F.card ≤ 2 * d ^ (r - p) := by
      have hinj : Set.InjOn (fun a : { a // a ∈ cappedArms x w r } => a.1.2) (F : Set _) := by
        intro a₁ h₁ a₂ h₂ heq
        exact Subtype.ext (Prod.ext ((hj_eq a₁ h₁).trans (hj_eq a₂ h₂).symm) heq)
      rw [← Finset.card_image_of_injOn hinj]
      refine card_simple_ext_le hd x x.P.GS x.P.GS_degree_le (r - p) Qpre hQne hQnd hQch _ fun A hA => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      have ha_arm := (SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r a.1).mp a.2).2
      exact ⟨by omega, (mem_filter.mp ha).2, ha_arm.1.2.1, ha_arm.1.2.2.1⟩
    rw [sum_const, nsmul_eq_mul]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hcard_r : (F.card : ℝ) ≤ 2 * (d : ℝ) ^ (r - p) := by exact_mod_cast hcard_F
    calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ r
        ≤ (2 * (d : ℝ) ^ (r - p)) * ((d : ℝ)⁻¹) ^ r :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 2 * ((d : ℝ)⁻¹) ^ p := by
          have hpow : (d : ℝ) ^ (r - p) * ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ p := by
            have hinv : ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ (r - p) * ((d : ℝ)⁻¹) ^ p := by
              rw [← pow_add, Nat.sub_add_cancel hp_le]
            rw [hinv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
          rw [mul_assoc, hpow]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, sum_empty]
    positivity

/-- **Geometric bridge from `stretchFaces` hit to `SC.Hrel.G3Sh`**:
converts the stretch-hit geometry of `OptShort.single_opt_short_is_phys_stretch` (`k < j`,
`z = v k ∨ z ∈ strSet (Dc - 1) v k (k + 1)`) directly into `SC.Hrel.G3Sh (fgeomOf x w) (Dc - 1) j k' A`
for some `k' < j` with `k' = k ∨ k' = k + 1`. -/
theorem stretch_hit_G3Sh (w : Word d x.t) {j k r : ℕ} (hj : j ≤ x.t) (hkj : k < j) (hr : 1 ≤ r)
    {A : List x.V} {z : x.V}
    (hA : A ∈ SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) j r)
    (hlast : A.getLast? = some z)
    (hz : z = SCB25.bareVtx x.P w k ∨
      z ∈ SC.Cover.strSet x.P.GS ((D0.layout hd ε).Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) :
    ∃ k' < j, (k' = k ∨ k' = k + 1) ∧
      SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' A := by
  classical
  obtain ⟨hArm, hAlen⟩ := (SCLevels.mem_arms x.P.GS).mp hA
  have hArm' : SC.Hrel.IsArm (fgeomOf x w) j A := hArm
  have hzne : z ≠ SCB25.bareVtx x.P w j := by
    intro heq
    have hhead : A.head? = some (SCB25.bareVtx x.P w j) := hArm.1
    cases A with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil => simp at hAlen; omega
      | cons b rest' =>
        have hmem_last : z ∈ b :: rest' := by
          rw [List.getLast?_cons_of_ne_nil (by simp)] at hlast
          exact List.mem_of_getLast? hlast
        have hnd := List.nodup_cons.mp hArm.2.1
        exact hnd.1 (heq ▸ hmem_last)
  have htriv_off (k' : ℕ) (hk'j : k' < j) (hzk' : z = SCB25.bareVtx x.P w k') :
      SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' A := by
    refine ⟨hj, hk'j.le.trans hj, hArm',
      ⟨[SCB25.bareVtx x.P w k'], z,
        ⟨rfl, List.nodup_singleton _, List.isChain_singleton _, by simp,
          fun _ => by simp, fun _ => by simp⟩,
        hlast, hzk' ▸ List.mem_singleton.mpr rfl⟩,
      by omega⟩
  rcases hz with rfl | hstr
  · exact ⟨k, hkj, Or.inl rfl, htriv_off k hkj rfl⟩
  · unfold SC.Cover.strSet at hstr
    rcases mem_union.mp hstr with hbb | hside
    · rw [List.mem_toFinset] at hbb
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hbb
      obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hk'
      have ht2 : t = 0 ∨ t = 1 := by omega
      rcases ht2 with rfl | rfl
      · exact ⟨k, hkj, Or.inl rfl, htriv_off k hkj (by simp)⟩
      · have hk1j : k + 1 < j := by
          by_contra hge
          have heq : k + 1 = j := by omega
          exact hzne (by simp [heq])
        exact ⟨k + 1, hk1j, Or.inr rfl, htriv_off (k + 1) hk1j (by simp)⟩
    · obtain ⟨k₀, hk₀, hp_mem⟩ := mem_biUnion.mp hside
      have hk₀_eq : k₀ = k := by rw [mem_Ico] at hk₀; omega
      subst k₀
      obtain ⟨p_w, hp_path, hp_len, hp_first⟩ := (mem_filter.mp hp_mem).2
      refine ⟨k, hkj, Or.inl rfl, hj, hkj.le.trans hj, hArm',
        ⟨p_w.support, z, ?_, hlast, SimpleGraph.Walk.end_mem_support p_w⟩, by omega⟩
      have hhead_p : p_w.support.head? = some (SCB25.bareVtx x.P w k) := by
        cases p_w <;> rfl
      have hchain_p : p_w.support.IsChain x.P.GS.Adj := SimpleGraph.Walk.isChain_adj_support p_w
      have hsup1 : ∀ (v' : x.V), p_w.support[1]? = some v' → 0 < p_w.length ∧ v' = p_w.getVert 1 := by
        intro v' hv'
        cases p_w with
        | nil => simp at hv'
        | cons hadj q =>
          simp only [SimpleGraph.Walk.support_cons, List.getElem?_cons_succ] at hv'
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.getElem?_cons_zero, Option.some.injEq] at hv'
            exact ⟨Nat.succ_pos _, hv'.symm⟩
          | cons _ _ =>
            simp only [SimpleGraph.Walk.support_cons, List.getElem?_cons_zero, Option.some.injEq] at hv'
            exact ⟨Nat.succ_pos _, hv'.symm⟩
      refine ⟨hhead_p, hp_path.support_nodup, hchain_p,
        by rw [SimpleGraph.Walk.length_support]; omega,
        fun _ h1 => ?_, fun hk1 h1 => ?_⟩
      · obtain ⟨hpos, hv'⟩ := hsup1 _ h1
        exact (hp_first hpos).1 hv'.symm
      · obtain ⟨hpos, hv'⟩ := hsup1 _ h1
        rcases (hp_first hpos).2 with hk0 | hne
        · omega
        · exact hne hv'.symm

/-- Parameter bundle for concrete stretch-loop `GeomG37.ShPair`. -/
def shParam (hd : 2 ≤ d) (ε : ℝ) : GeomG37.Param where
  D0 := (D0.layout hd ε).Dc - 1
  Cdisp := 0
  Csup := 1
  Cext := 2
  Cpiv := 1
  Cf := 1
  Cb := 1
  hCsup := zero_le_one
  hCext := by norm_num
  hCpiv := zero_le_one
  hCf := zero_le_one
  hCb := zero_le_one

/-- Unweighted `(G3)` stretch-loop mass at issuing pivot `j` and arm length `r`. -/
def shLoopMass (w : Word d x.t) (r j : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (cappedArms x w r).filter (fun a => a.1.val = j),
    ((d : ℝ)⁻¹) ^ r *
      (((range j).filter fun k' =>
        SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' a.2).card : ℝ)

lemma shLoopMass_nonneg (w : Word d x.t) (r j : ℕ) : 0 ≤ shLoopMass hd ε x w r j := by
  unfold shLoopMass; positivity

/-- Pure `(d, ε)`-only constant from `GeomG37.g3_second_sh` at rate `gammaT² / 64`. -/
theorem shPairSpec (hd : 2 ≤ d) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∀ u : GeomG37.ShPair d ConcreteCA1.L.CmT (shParam hd ε) r,
      u.sqSum ≤ C * (d : ℝ) ^ (-(SCGeom.gammaG1 ConcreteCA1.L.CmT ^ 2 / 64 * (r : ℝ))) *
        GeomG2.zG u.X.G d u.X.v u.X.N :=
  GeomG37.g3_second_sh (Cm := ConcreteCA1.L.CmT) hd (by decide : 1 ≤ ConcreteCA1.L.CmT)
    (c := SCGeom.gammaG1 ConcreteCA1.L.CmT ^ 2 / 64)
    (by
      have hγ := (SCGeom.gammaG1_pos_le (by decide : 1 ≤ ConcreteCA1.L.CmT)).1
      positivity)
    (by
      have hγ := (SCGeom.gammaG1_pos_le (by decide : 1 ≤ ConcreteCA1.L.CmT)).1
      nlinarith [sq_pos_of_pos hγ])
    (shParam hd ε)

def C_shPair (hd : 2 ≤ d) (ε : ℝ) : ℝ := (shPairSpec hd ε).choose

lemma C_shPair_nonneg (hd : 2 ≤ d) (ε : ℝ) : 0 ≤ C_shPair hd ε :=
  (shPairSpec hd ε).choose_spec.1

/-- **Per-length `L²` stretch-loop bound** directly from `GeomG37.g3_second_sh`:
`∑ j ∈ range (x.t + 1), shLoopMass(r, j)² ≤ C_shPair * d^{-(gammaT² / 64 * r)} * zG`. -/
theorem shPair_sq_sum_le (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (r : ℕ) :
    ∑ j ∈ range (x.t + 1), shLoopMass hd ε x w r j ^ 2 ≤
      C_shPair hd ε * (d : ℝ) ^ (-(ConcreteCA1.L.gammaT ^ 2 / 64 * (r : ℝ))) *
        GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t := by
  obtain ⟨hbb0, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx.symm ▸ hbb0
  let u : GeomG37.ShPair d ConcreteCA1.L.CmT (shParam hd ε) r :=
    { V := x.V
      X := fgeomOf x w
      dG := x.P.instDecidableRelAdjGS
      hdeg := x.P.GS_degree_le
      hbb := hbb
      Λ₁ := { a // a ∈ cappedArms x w r }
      Λ₂ := Fin (x.t + 1)
      ipos₁ := fun a => a.1.1.val
      arm₁ := fun a => a.1.2
      μ₁ := fun _ => ((d : ℝ)⁻¹) ^ r
      k₂ := fun y => y.val
      μ₂ := fun _ => 1
      Aker := fun a y => by
        classical
        exact if SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) a.1.1.val y.val a.1.2 then 1 else 0
      hμ₁ := fun _ => by positivity
      hμ₂ := fun _ => zero_le_one
      hAker0 := fun _ _ => by split_ifs <;> positivity
      hAkerSup := fun _ _ => by split_ifs <;> simp [shParam]
      harm₁ := fun a => (SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r a.1).mp a.2).2
      hcap₁ := fun a => ((mem_cappedArms_iff x w r a.1).mp a.2).1
      hext₁ := cappedArms_HExt hd x w hw r
      hpiv₂ := fun k => by
        have hle : ((univ : Finset (Fin (x.t + 1))).filter fun y => y.val = k).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        rw [sum_const, nsmul_eq_mul, mul_one]
        calc (((univ : Finset (Fin (x.t + 1))).filter fun y => y.val = k).card : ℝ) ≤ 1 := by exact_mod_cast hle
          _ ≤ max 1 (shParam hd ε).Cpiv := le_max_left _ _
      hsupp := fun a y hne => by
        by_contra hns
        exact hne (if_neg hns) }
  have hbd : u.sqSum ≤ C_shPair hd ε * (d : ℝ) ^ (-(ConcreteCA1.L.gammaT ^ 2 / 64 * (r : ℝ))) *
      GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t := by
    simpa only [C_shPair, ConcreteCA1.L.gammaT, SCGeom.gammaG1, u, fgeomOf] using
      (shPairSpec hd ε).choose_spec.2 r u
  -- Show `shLoopMass r j ≤ ∑ k ∈ range (x.t + 1), u.P j k` for every `j ∈ range (x.t + 1)`
  have hle_row : ∀ j ∈ range (x.t + 1),
      shLoopMass hd ε x w r j ≤ ∑ k ∈ range (u.X.N + 1), u.P j k := by
    classical
    intro j hj
    rw [GeomG37.ShPair.row_sum_eq]
    have hjle : j ≤ x.t := Nat.lt_succ_iff.mp (mem_range.mp hj)
    unfold shLoopMass
    have hbij : ∑ a ∈ (cappedArms x w r).filter (fun a => a.1.val = j),
          ((d : ℝ)⁻¹) ^ r *
            (((range j).filter fun k' =>
              SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' a.2).card : ℝ) =
        ∑ a ∈ (univ : Finset u.Λ₁).filter (fun a => u.ipos₁ a = j),
          ((d : ℝ)⁻¹) ^ r *
            (((range j).filter fun k' =>
              SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' a.1.2).card : ℝ) := by
      refine Finset.sum_bij (fun a ha => (⟨a, (mem_filter.mp ha).1⟩ : u.Λ₁))
        (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
        (fun _ _ _ _ he => congrArg Subtype.val he)
        (fun a ha => ⟨a.1, mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    refine sum_le_sum fun a ha => ?_
    have haj : a.1.1.val = j := (mem_filter.mp ha).2
    have hcard_le : (((range j).filter fun k' =>
          SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j k' a.1.2).card : ℝ) ≤
        ∑ y : Fin (x.t + 1),
          if SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j y.val a.1.2 then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card_of_injOn
        (fun k' => (⟨min k' x.t, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (x.t + 1)))
        (fun k' hk' => by
          obtain ⟨hkr, hsh⟩ := mem_filter.mp hk'
          have hklt : k' < j := mem_range.mp hkr
          have hmin : min k' x.t = k' := min_eq_left (hklt.le.trans hjle)
          exact mem_filter.mpr ⟨mem_univ _, by simpa only [hmin] using hsh⟩)
        (fun k₁ h₁ k₂ h₂ he => by
          have h1lt : k₁ < j := mem_range.mp (mem_filter.mp h₁).1
          have h2lt : k₂ < j := mem_range.mp (mem_filter.mp h₂).1
          have hval : min k₁ x.t = min k₂ x.t := congrArg Fin.val he
          rwa [min_eq_left (h1lt.le.trans hjle), min_eq_left (h2lt.le.trans hjle)] at hval))
    calc ((d : ℝ)⁻¹) ^ r * (((range j).filter _).card : ℝ)
        ≤ ((d : ℝ)⁻¹) ^ r * ∑ y : Fin (x.t + 1),
            if SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j y.val a.1.2 then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = ∑ y : u.Λ₂, u.μ₁ a * u.μ₂ y * u.Aker a y := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun y _ => by
            dsimp only [u]; rw [haj, mul_one]
  have hsq_le : ∑ j ∈ range (x.t + 1), shLoopMass hd ε x w r j ^ 2 ≤ u.sqSum := by
    unfold GeomG37.ShPair.sqSum
    have h2 : 0 ≤ ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ j ∈ range (x.t + 1), shLoopMass hd ε x w r j ^ 2 ≤
        ∑ j ∈ range (u.X.N + 1), (∑ k ∈ range (u.X.N + 1), u.P j k) ^ 2 :=
      sum_le_sum fun j hj => pow_le_pow_left₀ (shLoopMass_nonneg hd ε x w r j) (hle_row j hj) 2
    linarith
  exact hsq_le.trans hbd

/-- Pure `(d, ε)`-only constant for the summed weighted `L²` stretch-loop bound at loss rate
`β_loss ≤ gammaT² / 256 * log d`. -/
def C_shLoopSq (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  C_shPair hd ε * (1 - Real.exp (-(ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d)))⁻¹ ^ 2

lemma C_shLoopSq_nonneg (hd : 2 ≤ d) (ε : ℝ) : 0 ≤ C_shLoopSq hd ε := by
  unfold C_shLoopSq
  have h1 := C_shPair_nonneg hd ε
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hγ : 0 < ConcreteCA1.L.gammaT := by unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  have hq : Real.exp (-(ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hγ])
  have : 0 < 1 - Real.exp (-(ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d)) := by linarith
  positivity

/-- **Summed weighted `L²` stretch-loop bound across ALL arm lengths `r ∈ Icc 1 Rmax`**:
for any loss rate `β ≤ gammaT² / 256 * log d`,
`∑ j ∈ range (x.t + 1), (∑ r ∈ Icc 1 Rmax, exp(β * r) * shLoopMass(r, j))² ≤ C_shLoopSq * scoreE`. -/
theorem shLoop_weighted_sq_sum_le (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {β : ℝ} (hβ : β ≤ ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d) (Rmax : ℕ) :
    ∑ j ∈ range (x.t + 1),
      (∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) * shLoopMass hd ε x w r j) ^ 2 ≤
      C_shLoopSq hd ε * P16K.scoreE hd Q ε h p x w η a := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hγ : 0 < ConcreteCA1.L.gammaT := by unfold ConcreteCA1.L.gammaT ConcreteCA1.L.CmT; norm_num
  set α : ℝ := ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d
  have hα0 : 0 < α := by unfold α; positivity
  set q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcs : ∀ j ∈ range (x.t + 1),
      (∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) * shLoopMass hd ε x w r j) ^ 2 ≤
      (∑ r ∈ Icc 1 Rmax, q ^ r) *
        ∑ r ∈ Icc 1 Rmax, Real.exp ((α + 2 * β) * (r : ℝ)) * shLoopMass hd ε x w r j ^ 2 := by
    intro j _
    have hsplit : ∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) * shLoopMass hd ε x w r j =
        ∑ r ∈ Icc 1 Rmax,
          Real.exp (-(α / 2) * (r : ℝ)) *
            (Real.exp ((α / 2 + β) * (r : ℝ)) * shLoopMass hd ε x w r j) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hsplit]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Rmax)
      (fun r => Real.exp (-(α / 2) * (r : ℝ)))
      (fun r => Real.exp ((α / 2 + β) * (r : ℝ)) * shLoopMass hd ε x w r j)
    refine hsq.trans (le_of_eq ?_)
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    · refine sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
  have hgeom : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ (1 - q)⁻¹ := by
    have hsub : Icc 1 Rmax ⊆ range (Rmax + 1) := fun r hr => mem_range.mpr (by rw [mem_Icc] at hr; omega)
    have h1 : ∑ r ∈ Icc 1 Rmax, q ^ r ≤ ∑ r ∈ range (Rmax + 1), q ^ r :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0.le _
    refine h1.trans ?_
    rw [geom_sum_eq hq1.ne, div_eq_mul_inv]
    have h1q : 0 < 1 - q := by linarith
    have hnum : q ^ (Rmax + 1) - 1 = -(1 - q ^ (Rmax + 1)) := by ring
    have hden : q - 1 = -(1 - q) := by ring
    rw [hnum, hden, inv_neg, neg_mul_neg]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith [pow_nonneg hq0.le (Rmax + 1)])
  have hZ := altAgyR2.zN5_le_scoreB26 hd Q ε h p x w hw η a
  have hZ0 : 0 ≤ GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t :=
    GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t
  calc ∑ j ∈ range (x.t + 1),
        (∑ r ∈ Icc 1 Rmax, Real.exp (β * (r : ℝ)) * shLoopMass hd ε x w r j) ^ 2
      ≤ ∑ j ∈ range (x.t + 1), (∑ r ∈ Icc 1 Rmax, q ^ r) *
          ∑ r ∈ Icc 1 Rmax, Real.exp ((α + 2 * β) * (r : ℝ)) * shLoopMass hd ε x w r j ^ 2 :=
        sum_le_sum hcs
    _ = (∑ r ∈ Icc 1 Rmax, q ^ r) *
          ∑ r ∈ Icc 1 Rmax, Real.exp ((α + 2 * β) * (r : ℝ)) *
            ∑ j ∈ range (x.t + 1), shLoopMass hd ε x w r j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    _ ≤ (1 - q)⁻¹ * ∑ r ∈ Icc 1 Rmax, Real.exp ((α + 2 * β) * (r : ℝ)) *
          (C_shPair hd ε * (d : ℝ) ^ (-(ConcreteCA1.L.gammaT ^ 2 / 64 * (r : ℝ))) *
            GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t) := by
        refine mul_le_mul hgeom (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (shPair_sq_sum_le hd ε x w hw r) (Real.exp_pos _).le)
          (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sq_nonneg _))
          (inv_nonneg.mpr (by linarith))
    _ = (1 - q)⁻¹ * C_shPair hd ε * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t *
          ∑ r ∈ Icc 1 Rmax, Real.exp ((α + 2 * β) * (r : ℝ)) *
            (d : ℝ) ^ (-(ConcreteCA1.L.gammaT ^ 2 / 64 * (r : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun r _ => by ring
    _ ≤ (1 - q)⁻¹ * C_shPair hd ε * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t *
          ∑ r ∈ Icc 1 Rmax, q ^ r := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (C_shPair_nonneg hd ε)) hZ0)
        rw [Real.rpow_def_of_pos hd0, ← Real.exp_add, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have h4α : Real.log d * (ConcreteCA1.L.gammaT ^ 2 / 64 * (r : ℝ)) = 4 * α * (r : ℝ) := by
          unfold α; ring
        nlinarith [hβ]
    _ ≤ (1 - q)⁻¹ * C_shPair hd ε * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (C_shPair_nonneg hd ε)) hZ0)
    _ = C_shLoopSq hd ε * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t := by
        unfold C_shLoopSq q α; ring
    _ ≤ C_shLoopSq hd ε * P16K.scoreE hd Q ε h p x w η a :=
        mul_le_mul_of_nonneg_left hZ (C_shLoopSq_nonneg hd ε)

end ShPairConcrete

end CritFPTAS.CA1V2J.P16.altAgy
end
