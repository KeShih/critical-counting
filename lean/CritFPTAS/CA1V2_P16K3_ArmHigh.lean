import CritFPTAS.CA1V2_P16K3_TermHigh
import CritFPTAS.CA1V2_P16K3_StopPrice
import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P16K3_Arms
import CritFPTAS.CA1V2_P7K_S1_1b_Geo

/-! # Both arms of a high U2 row

Pay the main arm using the one-row perturbation estimate, and the
entire test arm using the depth gate. This works even when two tree
arms use the same physical edge after their first divergence.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArmGate
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal P16K
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "L₀" => (Real.log (d:ℝ))
local notation "M₀" => (M_sh hd)
local notation "κ₀" => (κ_sh hd)
local notation "ε₀" => (epsZ8 hd ε)

def rate := 7 * κ₀ / 128
def extra (r : RowD) := (r.alt.map Prod.fst).getD 0
def outArm (r : RowD) := (D4.mainLeg r).length - 2
def inArm (r : RowD) := (r.legs[1]?.getD []).length - 2
def span (r : RowD) := outArm r + inArm r + 1
def charge (r : RowD) (j : ℕ) : ℝ :=
  ν₀ * ((({r with term := .u2hi j} : RowD).kappa + 1 : ℕ) : ℝ) +
  δ₀ * ((r.suppWin.card + 1 : ℕ) : ℝ) + 4 * s₀ * ((size r + 5 + j : ℕ) : ℝ)

def weight (d : ℕ) (r : RowD) : ℝ :=
  Real.exp (-(cAlt d * extra r)) * SC.Proj.dpow (d-1) (span r)

theorem rate_lt (hδ : D0.markLoss hd ≤ δcapSh hd) :
    2 * rate hd < κ₁_sh hd := by
  unfold rate κ₁_sh
  linarith only [κ_sh_pos hd hδ]

private theorem cg : 5 * L₀ + 1 ≤ Cg_sh hd := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha := Real.log_le_log hd' (show (d:ℝ) ≤ d+1 from le_add_of_nonneg_right (by norm_num))
  have hb := Real.log_le_log hd' (show (d:ℝ) ≤ d+2 from le_add_of_nonneg_right (by norm_num))
  unfold Cg_sh
  linarith only [ha,hb]

include h in
private theorem short : s₀ ≤ 1/64 := by
  have hs : s₀ ≤ (1 - thetaW d * Real.sqrt d) / 64 := by
    refine (D0.small_le_early hd h).trans ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith only [hs,mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d:ℝ))]

include h in
private theorem level_budget (hδ : D0.markLoss hd ≤ δcapSh hd)
    (hM : M₀ = D0.stopSlope hd) : 8 * s₀ ≤ κ₀ / 256 := by
  have he : D0.early hd ε ≤ L₀ / (64 * ConcreteCA1.L.CmT * (D0.stopSlope hd : ℝ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr := four_Cg_le_M_sh_κ hd hδ
  rw [hM] at hr
  have hm := D0.stopSlope_pos hd
  have hu := (D0.small_le_early hd h).trans he
  norm_num [ConcreteCA1.L.CmT] at hu
  have hh := (le_div_iff₀ (by positivity)).mp hu
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hr,hh,cg hd,ConcreteCA1.L.log_pos_of_two_le hd]

theorem charge_le (hδ : D0.markLoss hd ≤ δcapSh hd)
    (hM : M₀ = D0.stopSlope hd) (r : RowD) (j : ℕ) :
    charge hd ε h r j ≤ 8 * s₀ * ((size r + 5 : ℕ) : ℝ) + κ₀ / 256 * j := by
  let k := size r + 5
  have hw : r.suppWin.card + 1 ≤ k := by
    unfold k size
    cases ha : r.alt <;> simp [RowD.suppWin,ha,Nat.card_Icc]
    omega
  have hκ : ({r with term := .u2hi j} : RowD).kappa + 1 ≤ k+j := by
    unfold k size
    cases ha : r.alt <;> simp [RowD.kappa] <;> omega
  have hν : ν₀ ≤ s₀ := by linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  have hδ' : δ₀ ≤ s₀ := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  have hs := D0.small_pos hd h
  have hb := mul_le_mul hν (Nat.cast_le (α:=ℝ) |>.mpr hκ) (by positivity) hs.le
  have ha := mul_le_mul hδ' (Nat.cast_le (α:=ℝ) |>.mpr hw) (by positivity) hs.le
  have hj := mul_le_mul_of_nonneg_right (level_budget hd ε h hδ hM) (Nat.cast_nonneg (α:=ℝ) j)
  change _ ≤ 8*s₀*(k:ℝ) + _
  unfold charge
  change _ + 4 * s₀ * ((k+j:ℕ):ℝ) ≤ _
  refine (add_le_add (add_le_add hb ha) (le_refl _)).trans ?_
  refine le_trans ?_ (add_le_add (le_refl _) hj)
  rw [Nat.cast_add]
  have hj0 : 0 ≤ s₀ * (j : ℝ) := mul_nonneg hs.le (Nat.cast_nonneg _)
  have hk0 : 0 ≤ s₀ * (k : ℝ) := mul_nonneg hs.le (Nat.cast_nonneg _)
  linarith only [hj0,hk0]

private theorem depth (hδ : D0.markLoss hd ≤ δcapSh hd) (k j : ℕ)
    (hj : Ng M₀ (Nst_sh hd ε) (gOf 3 k) ≤ j) :
    (65/64 * L₀ + 13/64) * ((k+5 : ℕ) : ℝ) ≤ (13*κ₀/256) * j := by
  have hm : M₀ * (k+5) ≤ j :=
    (Nat.mul_le_mul_left _ (show k+5 ≤ 1 + gOf 3 k by unfold gOf; omega)).trans
      ((Nat.le_add_right _ _).trans hj)
  have hb : 65/64 * L₀ + 13/64 ≤ (13 * κ₀/256) * M₀ := by
    linarith only [four_Cg_le_M_sh_κ hd hδ,cg hd]
  refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  have hk := κ_sh_pos hd hδ
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)

include h in
private theorem exponent_budget (r : RowD) (hl : ∀ v ∈ r.legs, v.length ≤ r.traj+3) :
    8 * s₀ * ((size r + 5 : ℕ) : ℝ) + cAlt d * extra r +
        L₀ * (span r) - L₀ * ((1-ε₀/2) * (outArm r : ℝ)) ≤
      (65/64 * L₀ + 13/64) * ((size r + 5 : ℕ) : ℝ) := by
  have hh := ConcreteCA1.L.log_pos_of_two_le hd
  have hOut : outArm r ≤ r.traj + 1 := by
    unfold outArm D4.mainLeg
    cases he : r.legs with
    | nil => simp
    | cons v vs =>
      have := hl v (by simp [he])
      change v.length - 2 ≤ _
      omega
  have hIn : inArm r ≤ r.traj + 1 := by
    unfold inArm
    cases he : r.legs[1]? with
    | none => simp
    | some v =>
      have := hl v (List.mem_iff_getElem?.mpr ⟨_,he⟩)
      change v.length - 2 ≤ _
      omega
  have ho : (outArm r : ℝ) ≤ (r.traj:ℝ)+1 := by exact_mod_cast hOut
  have hi : (inArm r : ℝ) ≤ (r.traj:ℝ)+1 := by exact_mod_cast hIn
  have hε : ε₀/2 * L₀ ≤ L₀/128 := by
    have h1 := epsZ8_le_decRate_half hd ε
    unfold decRate at h1
    have h2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h1
    have h3 := (le_div_iff₀ (by positivity)).mp h2
    linarith only [h3,hh,beta_le_tiny_log hd ε h]
  have hA : cAlt d ≤ L₀/8 := by
    unfold cAlt
    linarith only [mul_le_mul_of_nonneg_right etaAlt_lt_half.le hh.le]
  have hx := mul_le_mul_of_nonneg_right (short hd ε h) (Nat.cast_nonneg (α:=ℝ) (size r+5))
  have hb := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α:=ℝ) (outArm r))
  have hc := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) (extra r))
  change 8 * s₀ * ((r.traj + extra r + 5 : ℕ) : ℝ) + _ + _ - _ ≤
    _ * ((r.traj + extra r + 5 : ℕ) : ℝ)
  change s₀ * ((r.traj + extra r + 5 : ℕ) : ℝ) ≤ _ * ((r.traj + extra r + 5 : ℕ) : ℝ) at hx
  unfold span
  push_cast at hx ⊢
  linarith only [hh,hx,hb,hc,mul_le_mul_of_nonneg_left ho hh.le,mul_le_mul_of_nonneg_left hi hh.le,
    Nat.cast_nonneg (α:=ℝ) r.traj,Nat.cast_nonneg (α:=ℝ) (extra r),
    mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) r.traj),
    mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) (extra r))]

theorem gate (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M₀ = D0.stopSlope hd)
    (r : RowD) (hl : ∀ v ∈ r.legs, v.length ≤ r.traj+3)
    (j : ℕ) (hj : Ng M₀ (Nst_sh hd ε) (gOf 3 (size r)) ≤ j) :
    Real.exp (charge hd ε h r j) * SC.Proj.dpow (d-1) ((1-ε₀/2) * (outArm r : ℝ)) ≤
      weight d r * Real.exp (rate hd * j) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold weight SC.Proj.dpow
  rw [show d-1+1=d by omega,Real.rpow_def_of_pos hd',Real.rpow_def_of_pos hd',
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,rate]
  linarith only [depth hd ε hδ (size r) j hj,charge_le hd ε h hδ hM r j,
    exponent_budget hd ε h r hl]

end CritFPTAS.CA1V2J.P16.P16K3.ArmGate
end

/-! # High terminal terms with the full two-arm measure

Keep the physical coefficient at each admissible high depth. The
normalizing price is used once at the issuing site for the entire
sum of the absolute values.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArmGate
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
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
local notation "J₁" => (MarkerScale.energy hd Q ε h p x w η)

def constant := 2 * C_u1 hd ε h * cKap (rate hd) (κ₁_sh hd)

def total (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) : ℝ :=
  ∑ j ∈ Ico (D4.lowRange L₀ r) ((A₀).F.R i), Real.exp (charge hd ε h r j) *
    ‖D8.before L₀ p x w Y₀ I {r with term := .u2hi j} i‖

theorem constant_nn : 0 ≤ constant hd ε h :=
  mul_nonneg (mul_nonneg (by norm_num) (C_u1_nonneg hd ε h)) (cKap_nonneg ..)

theorem weight_nn (r : RowD) : 0 ≤ weight d r :=
  mul_nonneg (Real.exp_pos _).le (SC.Proj.dpow_nonneg ..)

theorem weight_le (D' : D8.SlotD x.V d) (r : RowD) (z : SC.Proj.Pos (d-1))
    (hz : D8.arm x D' z = some (D4.mainLeg r)) :
    weight d r ≤ Real.exp (-(cAlt d * extra r)) *
      SC.Proj.dpow (d-1) (((rowShortLabel hd Q ε h p x D' r z).m0 + 1 : ℕ) : ℝ) := by
  have he := Arms.joint_upper hd Q ε h p x D' r z hz
  have hu : (rowShortLabel hd Q ε h p x D' r z).m0 + 1 ≤ span r := Nat.add_le_add_right he 1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ d-1+1)) (neg_le_neg (Nat.cast_le.mpr hu)))
    (Real.exp_pos _).le

theorem unit_sum (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hl : ∀ v ∈ r.legs, v.length ≤ r.traj + 3)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    ∑ j ∈ Ico (D4.lowRange L₀ r) ((A₀).F.R i.1), Real.exp (charge hd ε h r j) *
        ‖unitBefore L₀ p x w η I {r with term := .u2hi j} i.1‖ ≤
      (C_u1 hd ε h * weight d r) * (cKap (rate hd) (κ₁_sh hd) * E₀ i) := by
  rw [row_R hd Q ε h p x w η i a ha, lowRange_eq hd Q ε h r, ← hM]
  let u := fun j => unitBefore L₀ p x w η I {r with term := .u2hi j} i.1
  let W := fun j : ℕ => Real.exp (charge hd ε h r j - rate hd * j) • u j
  let s := Ico (Ng (M_sh hd) (Nst_sh hd ε) (gOf 3 (size r))) ((X₀).R i)
  have hleg (v) (hv : v ∈ r.legs) : v.length ≤ size r + 6 := by
    unfold size
    have := hl v hv
    omega
  have hW (j : ℕ) : ‖W j‖ = Real.exp (charge hd ε h r j - rate hd * j) * ‖u j‖ := by
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hb : 0 ≤ C_u1 hd ε h * weight d r :=
    mul_nonneg (C_u1_nonneg hd ε h) (weight_nn r)
  have hp : ∀ j ∈ s, ‖W j‖ ≤ (C_u1 hd ε h * weight d r) * (X₀).Lsc i (gOf 3 (size r)) j σ₀ := by
    intro j hj
    have hu : ‖u j‖ ≤ highPrice hd ε h r * (X₀).Lsc i (gOf 3 (size r)) j σ₀ :=
      unit_high hd Q ε h p x w η ht hw hη I {r with term := .u2hi j} hch j rfl i a ha hleg
    have hk := gate hd ε h hδ hM r hl j (mem_Ico.mp hj).1
    rw [hW]
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))
    rw [highPrice,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (C_u1_nonneg hd ε h)
    rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    exact hk
  refine le_trans ?_ ((sum_high_le X₀ i (M_sh hd) (Nst_sh hd ε) 3 (size r)
    (mem_sizes hd Q ε h p x w η i r hsz) σ₀ (rate_lt hd hδ) hb W hp).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (screen_hi hd Q ε h p x w η i)
      (cKap_nonneg _ _)) hb))
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [hW,← mul_assoc,← Real.exp_add,show rate hd * j + (charge hd ε h r j - rate hd * j) = charge hd ε h r j by ring]

theorem total_atSlot (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (wd j : ℕ) (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L₀ x w wd j name s)
    (hch : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    total hd Q ε h p x w η I q.1 i.1 ≤ constant hd ε h * weight d q.1 * E₀ i := by
  have hl := (Arms.atSlot x w L₀ wd j name s hq).2.2
  have hs := (atSlot_caps L₀ x w wd j name s hq).2.2
  have hu := unit_sum hd Q ε h p x w η hδ hM ht hw hη I q.1 hch i a ha hl hs
  have hscale : ‖matScale q.1‖ ≤ 2 := by
    unfold matScale
    split <;> norm_num
  unfold total
  calc
    _ = ‖matScale q.1‖ * ∑ n ∈ Ico (D4.lowRange L₀ q.1) ((A₀).F.R i.1),
        Real.exp (charge hd ε h q.1 n) *
          ‖unitBefore L₀ p x w η I {q.1 with term := .u2hi n} i.1‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [before_initial,norm_mul,mul_left_comm]
      rfl
    _ ≤ 2 * ((C_u1 hd ε h * weight d q.1) * (cKap (rate hd) (κ₁_sh hd) * E₀ i)) :=
      mul_le_mul hscale hu (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
        (norm_nonneg _)) (by norm_num)
    _ = _ := by unfold constant; ring

theorem joint_atSlot (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (wd j : ℕ) (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L₀ x w wd j name s)
    (hch : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    {β : Type} [DecidableEq β] (issue : (α₀).ι → β)
    {b : ℝ} (hb : 0 < b) (F : Finset β) (hi : issue i ∈ F) :
    Real.exp (-(∑ k ∈ F, @MarkerScale.price (α₀).ι β (α₀).fι inferInstance issue J₁ b k)) *
      total hd Q ε h p x w η I q.1 i.1 ≤
      constant hd ε h * weight d q.1 * (Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) / b) := by
  refine (mul_le_mul_of_nonneg_left
    (total_atSlot hd Q ε h p x w η hδ hM ht hw hη I wd j name s hq hch i a ha)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (joint_screen hd Q ε h p x w η issue hb i F hi)
    (mul_nonneg (constant_nn hd ε h) (weight_nn q.1))


/-- Uniform tilt shared with static rows and low corrections. -/
def paid (l k : ℕ) : ℝ :=
  constant hd ε h * SC.Proj.dpow (d-1) (l : ℝ) *
    Real.exp (19 * D0.beta hd ε * l - 2 * D0.beta hd ε * k)

theorem pay (r : RowD) (l : ℕ) (hl : l ≤ span r) :
    constant hd ε h * weight d r ≤ paid hd ε h l (extra r) := by
  have hβ := D0.beta_pos hd h
  have hu : SC.Proj.dpow (d-1) (span r) ≤ SC.Proj.dpow (d-1) l :=
    Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ d-1+1)) (neg_le_neg (Nat.cast_le.mpr hl))
  have hv : -(cAlt d * extra r) ≤
      19 * D0.beta hd ε * l - 2 * D0.beta hd ε * extra r := by
    linarith only [mul_le_mul_of_nonneg_right (beta_alt hd ε h) (Nat.cast_nonneg (α:=ℝ) (extra r)),
      mul_nonneg hβ.le (Nat.cast_nonneg (α:=ℝ) l)]
  unfold weight paid
  rw [mul_comm (Real.exp _), mul_assoc (constant hd ε h)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu (Real.exp_le_exp.mpr hv)
    (Real.exp_pos _).le (SC.Proj.dpow_nonneg _ _)) (constant_nn hd ε h)

/-- Use `l = m₀ + 1` with `Arms.joint_upper`, or the main arm when
there is no separate test. -/
theorem paid_atSlot (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (wd j : ℕ) (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L₀ x w wd j name s)
    (hch : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (l : ℕ) (hl : l ≤ span q.1) :
    total hd Q ε h p x w η I q.1 i.1 ≤ paid hd ε h l (extra q.1) * E₀ i :=
  (total_atSlot hd Q ε h p x w η hδ hM ht hw hη I wd j name s hq hch i a ha).trans
    (mul_le_mul_of_nonneg_right (pay hd ε h q.1 l hl) (screen_nonneg hd Q ε h p x w η i))


end CritFPTAS.CA1V2J.P16.P16K3.ArmGate
end

/-! # Remote high matrix rows vanish

If consecutive truncations agree, their difference vanishes. Otherwise
the high gate puts every terminal strictly below both supplied arms.
A remote input of a matrix row needs a terminal on the second arm.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArmGate
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal
open SC.Proj SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree
open P7K.S1
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "D" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))

private theorem below_pins (I : IRec2 d) (r : RowD) (hm : r.ch = .mat)
    {k : ℕ} {s : Fin d} (hs : Geo.LegShape x w k s r)
    {b : List ℕ} (hb : r.legs[1]? = some b) (i : D6.Index d x.t) (j : ℕ)
    (hdeep : b.length - 2 < (D8.T0D (D8.slot x w i j)).mn) :
    unitAtDepth L₀ p x w η I r i j none = 0 := by
  simp only [unitAtDepth,hm]
  refine sum_eq_zero fun z _ => ?_
  split
  · rename_i hA
    have hremote := hs.remote b hb _ (P7K.S1.Cut.arm_last x hA)
    have hno : ¬ ∃ γ ∈ D8.terminals x K₀ (D8.slot x w i j) none,
        D8.occEdgeD (D8.slot x w i j) γ = D4.undart x (r.matIO.getD (0,0)).2 ∧
        D8.arm x (D8.slot x w i j) γ = r.legs[1]? := by
      rintro ⟨γ,hγ,_,hg⟩
      rw [hb] at hg
      have hlen := altAgyR2.arm_length_eq x _ hg
      have hbot := mn_le_leaf_length (D8.T0D (D8.slot x w i j)) γ (mem_filter.mp hγ).1
      omega
    cases ha : r.alt with
    | none => simp [D8.endpoint,ha,unitOutput,hm,hremote,hno]
    | some v => rcases v with ⟨l,b⟩; simp [D8.endpoint,ha,unitOutput,hm,hremote,hno]
  · rfl

private theorem remote_step (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (I : IRec2 d) (r : RowD) (hm : r.ch = .mat)
    {k : ℕ} {s : Fin d} (hs : Geo.LegShape x w k s r)
    {b : List ℕ} (hb : r.legs[1]? = some b) (hl : b.length ≤ r.traj + 3)
    (i : D6.Index d x.t) (a : D6.Label d) (ha : D6.physical x w i = some a)
    (hwgt : D6.weight x w i (some a) ≠ 1) (j : ℕ) (hj : D4.lowRange L₀ r ≤ j) :
    unitAtDepth L₀ p x w η I r i j none = unitAtDepth L₀ p x w η I r i (j+1) none := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h4 : 4 * (b.length - 2) + 1 ≤ j := by
    have hg := four_mul_deep_le_Ng hd Q ε h (g := gOf 3 (size r)) (pad := 0) (Nat.zero_le _)
    have he := hg.trans hj
    unfold gOf size at he
    omega
  obtain ⟨_, _, _, _, hcut, _, hbal, _⟩ := physical_cut_adm hd x ht w hw i a ha hwgt
  rcases truncCut_eq_or_deep hcut hbal h4 with heq|⟨h1,h2⟩
  · simp only [unitAtDepth,hm,slot_eq_of_truncCut_eq x w i a ha heq]
  have hp := below_pins hd Q ε h p x w η I r hm hs hb i
  rw [hp j (by unfold D8.T0D; rw [slot_c_eq x w i a ha]; exact h1),
      hp (j+1) (by unfold D8.T0D; rw [slot_c_eq x w i a ha]; exact h2)]

theorem second_mat {L : Plan d} {wd k : ℕ} {name : Option (TieName d)} {s : Fin d}
    {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w wd k name s)
    {b : List ℕ} (hb : q.1.legs[1]? = some b) : q.1.ch = .mat := by
  obtain ⟨ℓ, hℓ, t, ht, rfl⟩ := mem_atSlot hq
  obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  have he : er t = er ℓ := by rw [er_of_mem_terms htv]; exact er_alt ℓ a
  obtain ⟨-, hch, -, -, -, -, hlegs, -, -⟩ := er_fields he
  change t.legs[1]? = some b at hb
  rw [hlegs] at hb
  refine hch.trans ?_
  rcases List.mem_cons.mp hℓ with rfl|hℓ
  · simp [D4.vacant] at hb
  obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hℓ
  dsimp only at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · simp at hb
  obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hh with rfl|hh
  · simp at hb
  obtain ⟨⟨e,test⟩,_,hm⟩ := List.mem_filterMap.mp hh
  dsimp only at hm
  split at hm
  · cases hm
  cases hm
  rfl

theorem remote_high_zero (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (I : IRec2 d) (r : RowD) (hm : r.ch = .mat)
    {k : ℕ} {s : Fin d} (hs : Geo.LegShape x w k s r)
    {b : List ℕ} (hb : r.legs[1]? = some b) (hl : b.length ≤ r.traj + 3)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (j : ℕ) (hj : r.term = .u2hi j) :
    D8.before L₀ p x w Y₀ I r i.1 = 0 := by
  rw [before_initial]
  refine mul_eq_zero_of_right _ ?_
  by_cases heg : D4.lowRange L₀ r ≤ j
  · have he := remote_step hd Q ε h p x w η ht hw I r hm hs hb hl i.1 a ha
      (agree hd Q ε h p x w η i a ha).2 j heg
    simp [unitBefore,hm,hj,SC.KID.RowSplitKind.termVal,he]
  simp [unitBefore,hm,hj,heg]

/-- The entire high sum vanishes for any matrix label with a second arm. -/
theorem remote_total_zero (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (I : IRec2 d)
    (wd k : ℕ) (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L₀ x w wd k name s)
    {b : List ℕ} (hb : q.1.legs[1]? = some b)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    total hd Q ε h p x w η I q.1 i.1 = 0 := by
  have hm := second_mat x w hq hb
  have hs := (Geo.atSlot_shape x w hq).1
  have hl := (Arms.atSlot x w L₀ wd k name s hq).2.2 b (List.mem_iff_getElem?.mpr ⟨_,hb⟩)
  refine sum_eq_zero fun j _ => ?_
  have hr := remote_high_zero hd Q ε h p x w η ht hw I {q.1 with term := .u2hi j} hm
    (Geo.LegShape.of_eq x w hs rfl rfl rfl) hb hl i a ha j rfl
  rw [hr,norm_zero,mul_zero]

end CritFPTAS.CA1V2J.P16.P16K3.ArmGate
end
