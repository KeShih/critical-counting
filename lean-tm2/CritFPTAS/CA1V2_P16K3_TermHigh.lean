import CritFPTAS.CA1V2_P16K3_TermRows
import CritFPTAS.CA1V2_P16K3_TermScore
import CritFPTAS.CA1V2_P16_alt_agy_U1Diff
import CritFPTAS.CA1V2_P16K3_MarkerScale

/-! Terminal high corrections. Use the geometric perturbation bound at
each active level, then weighted Cauchy–Schwarz on the actual gate.
The endpoint has the original row and the original matrix valuation. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Terminal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D))
set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D))
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "E₀" => (screen hd Q ε h p x w η)
local notation "σ₀" => (Prod.fst η, Prod.fst (Prod.snd η))

def highPrice (r : RowD) : ℝ :=
  C_u1 hd ε h * SC.Proj.dpow (d - 1) ((1 - epsZ8 hd ε / 2) * ((D4.mainLeg r).length - 2 : ℕ))

theorem highPrice_nonneg (r : RowD) : 0 ≤ highPrice hd ε h r :=
  mul_nonneg (C_u1_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)

theorem lowPrice_nonneg (r : RowD) : 0 ≤ lowPrice hd ε h r :=
  mul_nonneg (mul_nonneg (mul_nonneg (outputConst_nonneg d) (C_altDiff_pos hd ε h).le)
    (SC.Proj.dpow_nonneg _ _)) (Real.exp_pos _).le

theorem unit_high (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (j : ℕ) (hterm : r.term = .u2hi j)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hlegs : ∀ leg ∈ r.legs, leg.length ≤ size r + 6) :
    ‖unitBefore L₀ p x w η I r i.1‖ ≤
      highPrice hd ε h r * (X₀).Lsc i (gOf 3 (size r)) j σ₀ := by
  let A := fun n => unitAtDepth L₀ p x w η I r i.1 n none
  let g := gOf 3 (size r)
  let ℓ := D8.first L₀ p x w Y₀ i.1 g ((A₀).F.R i.1) (g + (L₀).block.Dc)
  have hc : unitBefore L₀ p x w η I r i.1 =
      if (A₀).short i.1 then 0 else
        if D4.lowRange L₀ r ≤ j ∧ j < (A₀).F.R i.1 then
          (SC.KID.RowSplitKind.u2 A (D6.cap x w L₀ A₀ i.1) ((X₀).S i)
            ℓ (D4.lowRange L₀ r) ((A₀).F.R i.1)).termVal 0 (.u2hi j)
        else 0 := by
    rcases hch with he | he | he <;>
      simp only [unitBefore, he, hterm, reduceCtorEq, ↓reduceIte] <;> rfl
  have hz : 0 ≤ highPrice hd ε h r * (X₀).Lsc i g j σ₀ :=
    mul_nonneg (highPrice_nonneg hd ε h r)
      (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))
  rw [hc]
  split
  · rw [norm_zero]
    exact hz
  next hlong =>
    split
    next hj =>
      have ha1 (leg) (hl : leg ∈ r.legs) : leg.length - 2 ≤ g := by
        have hleg := hlegs leg hl
        unfold g gOf
        omega
      have ha2 (n : ℕ) (b : Bool) (he : r.alt = some (n,b)) : n ≤ g := by
        unfold g gOf size
        simp only [he, Option.map_some, Option.getD_some]
        omega
      have hΔ : ‖A j - A (j+1)‖ ≤ highPrice hd ε h r * ∑ y ∈ (X₀).obs i g, |(X₀).dt y j σ₀| := by
        rw [← row_obs hd Q ε h p x w η i a ha hlong g j]
        exact u1_diff_bound_sharp hd Q ε h p x ht w hw hη I r hch i.1 a ha
          (agree hd Q ε h p x w η i a ha).2 g j ha1 ha2 hj.1
      have hell : ℓ = (X₀).ell i g σ₀ := row_ell hd Q ε h p x w η i a ha g
      rw [hell, row_rho hd Q ε h p x w η hw i a ha, row_R hd Q ε h p x w η i a ha]
      exact high_le X₀ i σ₀ g (D4.lowRange L₀ r) j A (highPrice_nonneg hd ε h r) hΔ
    · rw [norm_zero]
      exact hz

def highRate : ℝ := 3 * κ_sh_in hd / 2

theorem highRate_lt (hδ : D0.markLoss hd ≤ δcapSh hd) :
    2 * highRate hd < κ₁_sh hd := by
  unfold highRate κ_sh_in κ₁_sh
  linarith only [κ_sh_pos hd hδ]

/-- The gate starts late enough to retain exponential decay in trajectory size
and alternative distance while still summing at κ_sh_in. -/
theorem high_gate (hδ : D0.markLoss hd ≤ δcapSh hd) (k j : ℕ)
    (hj : Ng (M_sh hd) (Nst_sh hd ε) (gOf 3 k) ≤ j) :
    Real.exp (κ_sh_in hd * j) ≤ Real.exp (-(cAlt d * k)) * Real.exp (highRate hd * j) := by
  have hs : 2 * Real.log (d : ℝ) ≤ Cg_sh hd := by
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have ha := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+1)
    have hb := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+2)
    unfold Cg_sh
    linarith only [ha, hb]
  have hc : cAlt d ≤ (κ_sh_in hd / 2) * (M_sh hd : ℝ) := by
    have hx := mul_le_mul_of_nonneg_right etaAlt_lt_half.le (ConcreteCA1.L.log_pos_of_two_le hd).le
    unfold cAlt κ_sh_in
    linarith only [four_Cg_le_M_sh_κ hd hδ, hs, hx]
  have hm : M_sh hd * k ≤ j := (Nat.mul_le_mul_left _ (show k ≤ 1 + gOf 3 k by
    unfold gOf; omega)).trans ((Nat.le_add_right _ _).trans hj)
  have hdj : cAlt d * k ≤ (κ_sh_in hd / 2) * j := by
    refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm)
      (div_nonneg (κ_sh_in_pos hd hδ).le (by norm_num))
  rw [← Real.exp_add, Real.exp_le_exp, highRate]
  linarith only [hdj]

def highCost (r : RowD) : ℝ :=
  Real.exp (-(cAlt d * size r)) * (highPrice hd ε h r * cKap (highRate hd) (κ₁_sh hd))

theorem highCost_nonneg (r : RowD) : 0 ≤ highCost hd ε h r :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (highPrice_nonneg hd ε h r) (cKap_nonneg _ _))

/-- All values of the U2 label with common trajectory/alternative data.
The original `D4.lowRange` and physical terminal depth specify the whole sum. -/
theorem unit_high_sum (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hlegs : ∀ leg ∈ r.legs, leg.length ≤ size r + 6)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    ∑ j ∈ Ico (D4.lowRange L₀ r) ((A₀).F.R i.1), Real.exp (κ_sh_in hd * j) *
        ‖unitBefore L₀ p x w η I {r with term := .u2hi j} i.1‖ ≤
      highCost hd ε h r * E₀ i := by
  rw [row_R hd Q ε h p x w η i a ha, lowRange_eq hd Q ε h r, ← hM]
  unfold highCost
  rw [mul_assoc, mul_assoc]
  let W := fun j => unitBefore L₀ p x w η I {r with term := .u2hi j} i.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_high_le X₀ i (M_sh hd) (Nst_sh hd ε) 3 (size r)
      (mem_sizes hd Q ε h p x w η i r hsz) σ₀ (highRate_lt hd hδ) (highPrice_nonneg hd ε h r)
      W (fun j _ => unit_high hd Q ε h p x w η ht hw hη I {r with term := .u2hi j}
        hch j rfl i a ha hlegs)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (screen_hi hd Q ε h p x w η i)
        (cKap_nonneg _ _)) (highPrice_nonneg hd ε h r))) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (high_gate hd ε hδ _ _ (mem_Ico.mp hj).1) (norm_nonneg _)

/-- A terminal row price independent of the sample, word, and depth. -/
def price (r : RowD) : ℝ :=
  ‖matScale r‖ * (lowPrice hd ε h r * Real.exp (D0.beta hd ε * size r) +
    highCost hd ε h r)

theorem price_nonneg (r : RowD) : 0 ≤ price hd ε h r :=
  mul_nonneg (norm_nonneg _)
    (add_nonneg (mul_nonneg (lowPrice_nonneg hd ε h r) (Real.exp_pos _).le)
      (highCost_nonneg hd ε h r))

section Common
include h in
theorem beta_alt : D0.beta hd ε ≤ cAlt d / 2 := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hc := c1G7_gammaT_pos
  have hs : 1 ≤ (D0.slope hd ε : ℝ) := by
    have h1 : 0 < D0.slope hd ε :=
      Nat.ceil_pos.mpr (one_div_pos.mpr (ConcreteCA1.L.paramOK_T hd (D0.early_pos hd h)).1)
    exact_mod_cast h1
  have hk : SCGeom.kappaGeo ConcreteCA1.L.gammaT (SCGeom.c1G7 ConcreteCA1.L.gammaT)
      (D0.slope hd ε) ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT := by
    unfold SCGeom.kappaGeo
    exact (div_le_self (mul_nonneg gammaT_pos_le.1.le hc.le)
      (by linarith only [hs])).trans (mul_le_of_le_one_left hc.le gammaT_pos_le.2)
  have hg : D0.gain hd ε ≤ SCGeom.c1G7 ConcreteCA1.L.gammaT * Real.log d :=
    mul_le_mul_of_nonneg_right hk hl.le
  have hb : D0.beta hd ε ≤ D0.gain hd ε / 64 := min_le_right _ _
  unfold cAlt etaAlt
  linarith only [hb, hg]

include h in
theorem projection_decay (k : ℕ) :
    SC.Proj.dpow (d-1) ((1 - epsZ8 hd ε / 2) * k) ≤
    SC.Proj.dpow (d-1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * k) := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := beta_alt hd ε h
  unfold cAlt at hb
  have hd' : decRate hd ε ≤ etaAlt := by
    unfold decRate
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hb, mul_pos etaAlt_pos hl]
  have ha : ConcreteCA1.L.alphaK5T d (D0.small hd ε) ≤ 1 := by
    unfold ConcreteCA1.L.alphaK5T
    exact sub_le_self _ (div_nonneg (D0.small_pos hd h).le (by positivity))
  unfold SC.Proj.dpow
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d - 1 + 1))
    (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  refine (mul_le_of_le_one_left (by linarith only [etaAlt_lt_half]) ha).trans ?_
  linarith only [epsZ8_le_decRate_half hd ε, hd', etaAlt_pos]

def commonCost : ℝ :=
  outputConst d * C_altDiff hd ε h + C_u1 hd ε h * cKap (highRate hd) (κ₁_sh hd)

/-- A single geometric row bound for both low and high corrections.
Only the trajectory tilt and half the switch decay remain. -/
theorem price_le (r : RowD) :
    price hd ε h r ≤ ‖matScale r‖ * (commonCost hd ε h *
      SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
        ((D4.mainLeg r).length - 2 : ℕ)) *
      Real.exp (D0.beta hd ε * r.traj - cAlt d / 2 * ((r.alt.map Prod.fst).getD 0 : ℝ))) := by
  let k := (D4.mainLeg r).length - 2
  let a := (r.alt.map Prod.fst).getD 0
  let B := SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * k)
  let t := D0.beta hd ε * r.traj - cAlt d / 2 * a
  have hl : lowPrice hd ε h r * Real.exp (D0.beta hd ε * size r) ≤
      outputConst d * C_altDiff hd ε h * B * Real.exp t := by
    unfold lowPrice
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg (outputConst_nonneg _) (C_altDiff_pos hd ε h).le)
        (SC.Proj.dpow_nonneg _ _))
    change -(cAlt d * a) + D0.beta hd ε * ((r.traj + a : ℕ) : ℝ) ≤ t
    rw [Nat.cast_add, mul_add]
    unfold t
    linarith only [mul_le_mul_of_nonneg_right (beta_alt hd ε h) (Nat.cast_nonneg a)]
  have ht : -(cAlt d * size r) ≤ t := by
    change -(cAlt d * ((r.traj + a : ℕ) : ℝ)) ≤ t
    rw [Nat.cast_add, mul_add]
    unfold t
    linarith only [mul_nonneg (cAlt_pos hd).le (Nat.cast_nonneg a),
      mul_nonneg (cAlt_pos hd).le (Nat.cast_nonneg r.traj),
      mul_nonneg (D0.beta_pos hd h).le (Nat.cast_nonneg r.traj)]
  have hh : highCost hd ε h r ≤ C_u1 hd ε h * cKap (highRate hd) (κ₁_sh hd) * B * Real.exp t := by
    unfold highCost highPrice
    rw [mul_comm (Real.exp _), mul_right_comm (C_u1 hd ε h)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (projection_decay hd ε h k)
        (mul_nonneg (C_u1_nonneg hd ε h) (cKap_nonneg _ _))) (Real.exp_le_exp.mpr ht)
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg (C_u1_nonneg hd ε h) (cKap_nonneg _ _))
        (SC.Proj.dpow_nonneg _ _))
  unfold price commonCost
  rw [add_mul, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hl hh) (norm_nonneg _)
end Common

def corrections (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) : ℝ :=
  ‖D8.before L₀ p x w Y₀ I {r with term := .u2lo, qry := D4.lowRange L₀ r} i‖ +
  ∑ j ∈ Ico (D4.lowRange L₀ r) ((A₀).F.R i), Real.exp (κ_sh_in hd * j) *
    ‖D8.before L₀ p x w Y₀ I {r with term := .u2hi j} i‖

theorem corrections_le (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hpos : r.pos = a.1) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ size r + 6)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    corrections hd Q ε h p x w η I r i.1 ≤ price hd ε h r * E₀ i := by
  have hl : ‖unitBefore L₀ p x w η I {r with term := .u2lo, qry := D4.lowRange L₀ r} i.1‖ ≤
      lowPrice hd ε h r * Real.exp (D0.beta hd ε * size r) * E₀ i :=
    (unit_low hd Q ε h p x w η ht hw hη.1 I {r with term := .u2lo, qry := D4.lowRange L₀ r} hch rfl
      i a ha hpos hsz).trans (mul_le_mul_of_nonneg_left (screen_lo hd Q ε h p x w η i)
        (mul_nonneg (lowPrice_nonneg hd ε h r) (Real.exp_pos _).le))
  have hh := unit_high_sum hd Q ε h p x w η hδ hM ht hw hη I r hch i a ha hlegs hsz
  unfold corrections price
  rw [mul_assoc ‖matScale r‖, add_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add hl hh) (norm_nonneg _))
  rw [mul_add, before_initial, norm_mul]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [before_initial, norm_mul, mul_left_comm]
  rfl

theorem corrections_nonneg (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    0 ≤ corrections hd Q ε h p x w η I r i :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- The individual low label in D4.terms, including its query field. -/
theorem low_correction (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hl : r.term = .u2lo) (hq : r.qry = D4.lowRange L₀ r) :
    ‖D8.before L₀ p x w Y₀ I r i‖ ≤ corrections hd Q ε h p x w η I r i := by
  have he : {r with term := .u2lo, qry := D4.lowRange L₀ r} = r := by rw [← hl, ← hq]
  unfold corrections
  rw [he]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- If the label occurs outside the paid range, its D8.before value vanishes. -/
theorem high_correction (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (j : ℕ) (hj : r.term = .u2hi j) :
    Real.exp (κ_sh_in hd * j) * ‖D8.before L₀ p x w Y₀ I r i‖ ≤
      corrections hd Q ε h p x w η I r i := by
  by_cases hgate : D4.lowRange L₀ r ≤ j ∧ j < (A₀).F.R i
  · have hh := single_le_sum (s := Ico (D4.lowRange L₀ r) ((A₀).F.R i))
      (f := fun k : ℕ => Real.exp (κ_sh_in hd * k) *
        ‖D8.before L₀ p x w Y₀ I {r with term := .u2hi k} i‖)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mem_Ico.mpr hgate)
    have he : {r with term := .u2hi j} = r := by rw [← hj]
    rw [he] at hh
    exact hh.trans (le_add_of_nonneg_left (norm_nonneg _))
  have hz : unitBefore L₀ p x w η I r i = 0 := by
    rcases hch with he | he | he <;>
      simp only [unitBefore, he, hj, reduceCtorEq, ↓reduceIte, if_neg hgate, ite_self]
  rw [before_initial, hz, mul_zero, norm_zero, mul_zero]
  exact corrections_nonneg hd Q ε h p x w η I r i

theorem normalized (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hpos : r.pos = a.1) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ size r + 6)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4) {b : ℝ} (hb : 0 < b) :
    corrections hd Q ε h p x w η I r i.1 / normalizer hd Q ε h p x w η b i ≤
      price hd ε h r * (Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b) := by
  refine (div_le_div_of_nonneg_right
    (corrections_le hd Q ε h p x w η hδ hM ht hw hη I r hch i a ha hpos hlegs hsz)
    (normalizer_pos hd Q ε h p x w η b i).le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (normalizer_dom hd Q ε h p x w η hb i) (price_nonneg hd ε h r)

theorem normalized_atSlot (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (wd : ℕ) (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L₀ x w wd a.1 name s)
    (hch : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat) {b : ℝ} (hb : 0 < b) :
    corrections hd Q ε h p x w η I q.1 i.1 / normalizer hd Q ε h p x w η b i ≤
      price hd ε h q.1 * (Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b) := by
  obtain ⟨hp, hl, hs⟩ := atSlot_caps L₀ x w wd a.1 name s hq
  exact normalized hd Q ε h p x w η hδ hM ht hw hη I q.1 hch i a ha hp hl hs hb


section Joint
set_option quotPrecheck false in
local notation "X₁" => (shSys hd Q ε h x 0 x.t w (D6.Draw.status D))
local notation "J₁" => (MarkerScale.energy hd Q ε h p x w η)

theorem joint_dom (i : (α₀).ι) :
    Real.exp (-(D0.small hd ε * (i.1.len : ℝ) / 2)) * E₀ i ≤ Real.sqrt (J₁ i) := by
  unfold MarkerScale.energy
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -(D0.small hd ε * (i.1.len : ℝ) / 2) + -(D0.small hd ε * (i.1.len : ℝ) / 2) =
      -(D0.small hd ε * (i.1.len : ℝ)) by ring, screen_sq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm]
  exact add_le_add (le_add_of_nonneg_left ((X₁).hiSq_nonneg _ _ _ _ _ _)) le_rfl

theorem joint_screen {β : Type} [DecidableEq β] (issue : (α₀).ι → β)
    {b : ℝ} (hb : 0 < b) (i : (α₀).ι) (s : Finset β) (hi : issue i ∈ s) :
    Real.exp (-(∑ j ∈ s, @MarkerScale.price (α₀).ι β (α₀).fι inferInstance issue J₁ b j)) * E₀ i ≤
      Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b := by
  have hn := MarkerScale.energy_nn hd Q ε h p x w η
  have H := @MarkerScale.absorb (α₀).ι β (α₀).fι inferInstance issue J₁ b hn i s hi
  let A := Real.exp (-(∑ j ∈ s, @MarkerScale.price (α₀).ι β (α₀).fι inferInstance issue J₁ b j))
  let t := D0.small hd ε * (i.1.len : ℝ) / 2
  have hh : A * (b * (Real.exp (-t) * E₀ i)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (joint_dom hd Q ε h p x w η i) hb.le) (Real.exp_pos _).le).trans H
  apply (le_div_iff₀ hb).mpr
  calc A * E₀ i * b = Real.exp t * (A * (b * (Real.exp (-t) * E₀ i))) := by
         rw [Real.exp_neg]; field_simp
       _ ≤ Real.exp t := by simpa using mul_le_mul_of_nonneg_left hh (Real.exp_pos t).le

theorem joint_corrections (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hpos : r.pos = a.1) (hlegs : ∀ leg ∈ r.legs, leg.length ≤ size r + 6)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4)
    {β : Type} [DecidableEq β] (issue : (α₀).ι → β)
    {b : ℝ} (hb : 0 < b) (s : Finset β) (hi : issue i ∈ s) :
    Real.exp (-(∑ j ∈ s, @MarkerScale.price (α₀).ι β (α₀).fι inferInstance issue J₁ b j)) *
      corrections hd Q ε h p x w η I r i.1 ≤
      price hd ε h r * (Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b) := by
  refine (mul_le_mul_of_nonneg_left
    (corrections_le hd Q ε h p x w η hδ hM ht hw hη I r hch i a ha hpos hlegs hsz)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (joint_screen hd Q ε h p x w η issue hb i s hi)
    (price_nonneg hd ε h r)

end Joint

end CritFPTAS.CA1V2J.P16.P16K3.Terminal
end
