import CritFPTAS.CA1V2_P16K3_ArrowTerminal
import CritFPTAS.CA1V2_P16K3_ArrowScalar
import CritFPTAS.CA1V2_P16K3_ShortBudget
import CritFPTAS.CA1V2_P16K3_MatZPrice

/-! The uniform matrix prices agree with the constants chosen before
the readout. The two factors containing the radius are monotone up
to radius one. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
local notation "R₀" => D0.Link.gapRate hd ε
local notation "F₀" => D0.Dart.frontMass hd ε h
local notation "K₀" => D0.Dart.optCoef hd ε h

namespace MatJoint

theorem early_z :
    D0.Dart.z2 hd ε h = altAgyR2.C_Z2_D0 hd ε h ∧
    D0.Dart.CmatZ4 hd ε h = altAgyR2.CmatZ4 hd ε h ∧
    D0.Dart.Cz4All hd ε h = altAgyR2.Cz4All hd ε h ∧
    D0.Dart.reqCoef hd ε h = ReqRead.coef hd ε h ∧
    D0.Dart.reqRate hd ε h = ReqRead.rate hd ε h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem early_u :
    D0.Dart.total hd ε h = total hd ε h ∧
    D0.Dart.armGate hd ε = ArmGate.constant hd ε h ∧
    D0.Dart.terminalRate hd ε h = ReqRead.terminalRate hd ε h ∧
    D0.Dart.scale hd ε h = Multi.scale hd ε h :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem early_prices :
    D0.Dart.uCoef hd ε h = uCoef hd ε h ∧
    D0.Dart.zBase hd ε h = zBase hd ε h ∧
    D0.Dart.reqAggregate hd ε h = aggregate hd ε (uCoef hd ε h) (zBase hd ε h) ∧
    K₀ = optCoef hd ε h :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem early_nonneg :
    0 ≤ D0.Dart.uCoef hd ε h ∧ 0 ≤ D0.Dart.zBase hd ε h ∧
    0 ≤ D0.Dart.reqAggregate hd ε h ∧ 0 ≤ K₀ :=
  ⟨uCoef_nn hd ε h, zBase_nn hd ε h,
    aggregate_nn hd ε h _ _ (uCoef_nn hd ε h) (zBase_nn hd ε h), optCoef_nn hd ε h⟩

theorem early_pos :
    0 < D0.Dart.uCoef hd ε h ∧ 0 < K₀ ∧ 0 < D0.Dart.matrixScale hd ε h := by
  have hp : 0 < D0.outputConst d := by
    have h₁ := zero_lt_one.trans_le D0.bumpMax_ge_one
    have h₂ := zero_lt_one.trans_le D0.bumpDerivMax_ge_one
    have h₃ := zero_lt_one.trans_le D0.stepDerivMax_ge_one
    unfold D0.outputConst
    positivity
  have hp' : 0 < price hd ε h :=
    add_pos_of_nonneg_of_pos (coeff_nonneg hd ε h) (mul_pos hp (window_pos hd ε h))
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ht : 0 < total hd ε h :=
    mul_pos (mul_pos hp' hd') (Real.exp_pos _)
  have ha : 0 < D0.Dart.total hd ε h + D0.Dart.armGate hd ε :=
    add_pos_of_pos_of_nonneg ht (ArmGate.constant_nn hd ε h)
  have hr : 0 < D0.Dart.terminalRate hd ε h := ReqRead.terminalRate_pos hd ε h
  have hs : 0 < D0.Dart.scale hd ε h := Multi.scale_pos hd ε h
  have hx := (early_nonneg hd ε h).2.2.1
  unfold D0.Dart.uCoef D0.Dart.optCoef D0.Dart.matrixScale
  exact ⟨mul_pos hd' (mul_pos ha (by positivity)), mul_pos hd' (mul_pos ha (by positivity)),
    by positivity⟩

end MatJoint

namespace Arrow

theorem early_scalar :
    scalarBase hd ε h ≤ D0.Dart.scalarBase hd ε h ∧
    scalarColumn hd ε (scalarBase hd ε h) ≤ D0.Dart.scalarColumn hd ε h := by
  have hν : ν₀ ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  have hs := Multi.scale_pos hd ε h
  have hm := ShortForm.menuBase_le hd ε h
  have hn := ShortForm.menuBase_nn hd ε h
  have hb : scalarBase hd ε h ≤ D0.Dart.scalarBase hd ε h := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (add_le_add hν le_rfl) le_rfl)) ?_) hm hn ?_
    · positivity
    · have h₀ : 0 < D0.Dart.scale hd ε h := hs
      positivity
  exact ⟨hb, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (ReqRead.geom_nn _)) (P16K.P2cx.basePrice_pos hd).le⟩

theorem early_profiles (K : ℝ) :
    F₀ = frontMass hd ε h ∧
    profileDegree hd ε h K = D0.Dart.profileDegree hd ε K ν₀ ∧
    profilePrice hd ε h K = D0.Dart.profilePrice hd ε K ν₀ :=
  ⟨rfl, rfl, rfl⟩

theorem early_factors :
    degreePrice hd ε h 1 ≤ D0.Dart.degree hd ε 1 ∧
    pref hd ε h ≤ D0.Dart.pref hd ε 1 := by
  have hν : ν₀ ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  have hs : 0 < 1 - Real.exp (-(s₀ / 4)) := sub_pos.mpr (optTilt_lt_one hd ε h)
  constructor
  · change D0.Dart.degree hd ε ν₀ ≤ _
    unfold D0.Dart.degree
    dsimp only
    gcongr
  · change D0.Dart.pref hd ε ν₀ ≤ _
    unfold D0.Dart.pref
    dsimp only
    gcongr

theorem early_bounds (K : ℝ) (hK : 0 ≤ K) :
    profileDegree hd ε h K ≤ D0.Dart.profileDegree hd ε K 1 ∧
    profilePrice hd ε h K ≤ D0.Dart.profilePrice hd ε K 1 := by
  obtain ⟨hdg,hpf⟩ := early_factors hd ε h
  have hr := mul_nonneg hK (replayUnit_pos d).le
  have hpf₀ := pref_pos hd ε h
  have hdg₀ : 0 ≤ degreePrice hd ε h 1 :=
    mul_nonneg (linkBase_nonneg hd ε h zero_le_one) (Real.exp_pos _).le
  have hc := inv_pos.mpr (sub_pos.mpr (ETilt.rates hd ε h).1.1)
  have hg := inv_pos.mpr (sub_pos.mpr (link_gap_lt hd ε h))
  refine ⟨mul_le_mul_of_nonneg_right hdg hr, ?_⟩
  have hseries : totalPrice hd ε h 1 R₀ ≤ D0.Dart.series hd ε 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hpf (by norm_num)) hdg hdg₀
        (mul_nonneg (by norm_num) (hpf₀.le.trans hpf))) hc.le) hg.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hseries
    (mul_nonneg (by norm_num) (a20_pos hd ε h).le)) hr

theorem matrix_cap {Z : ℝ} (ht : ν₀ ≤ D0.Dart.cap hd ε h Z) :
    ν₀ * profileDegree hd ε h (frontMass hd ε h) ≤ 1 / 2 ∧
    ν₀ ≤ DartBase.cap d ((D0.layout hd ε).Dc + 1) s₀ (MatJoint.optCoef hd ε h)
      (profilePrice hd ε h (frontMass hd ε h)) Z := by
  obtain ⟨hg,hb⟩ := le_min_iff.mp ht
  have hν := D0.tube_pos hd ε h
  have hF := (frontMass_pos hd ε h).le
  obtain ⟨hg', hb'⟩ := early_bounds hd ε h _ hF
  constructor
  · have hm := (le_div_iff₀ (by positivity)).mp hg
    have hn := mul_le_mul_of_nonneg_left (hg'.trans (le_abs_self _)) hν.le
    change ν₀ * profileDegree hd ε h F₀ ≤ 1 / 2
    change ν₀ * profileDegree hd ε h F₀ ≤ ν₀ * |D0.Dart.profileDegree hd ε F₀ 1| at hn
    linarith only [hν,hm,hn]
  · have hm := (le_div_iff₀ (by positivity)).mp hb
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hν.le) hm
    rw [abs_mul, abs_mul, abs_of_nonneg (profilePrice_nn hd ε h hF),
      abs_of_pos (D0.Dart.base_pos hd ε h)]
    exact mul_le_mul_of_nonneg_right
      (hb'.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) (abs_nonneg _)

end Arrow
end CritFPTAS.CA1V2J.P16.P16K3
end
