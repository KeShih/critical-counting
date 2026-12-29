import CritFPTAS.CA1V2_P16K3_ReqArmSlot
import CritFPTAS.CA1V2_P16K3_ReqCap

/-! The radius in an issued scalar label covers its physical arm.
Reserve 24 small units per radius step. Sixteen can pay for counting
modes indexed by the radius itself. Four pay for explicit trajectory
growth and four remain available after summing the menu. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "L₂" => (ReqRich.label hd Q ε h p x)
local notation "V₁" => (menuPrice hd Q ε h x w)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "a₂" => (aZ2 hd ε)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "K₁" => (qualified hd Q ε h p x w η)
local notation "R₁" => (actualLabel hd Q ε h p x w)

local notation "A₁" => (atom hd Q ε h p x w)
local notation "I₁" => (incidence hd Q ε h p x w)
local notation "s₀" => (D0.small hd ε)
local notation "β₀" => (D0.tube hd ε h)
open ConcreteC (vEnc)

local notation "α₀" => (armExponent hd ε)

theorem selected_arm_length {e : P7.Entry d} (he : K₁ e) (hs : D4.demand e.2.1) :
    (armKey e).2.length - 1 ≤ e.2.1.rho + 1 := by
  obtain ⟨ℓ,hℓ,hi⟩ := he.2.2
  obtain ⟨z,hz,ha,_⟩ := scalar_label hd Q ε h p x hs hℓ
  have hu := allPos_slot_length_le hd x (a₀ e).path (a₀ e).idx _ z
    (hi.1 z (by rw [hz]; simp))
  change z.length ≤ e.2.1.rho at hu
  change (D4.mainLeg (a₀ e).inc.1).length - 1 ≤ e.2.1.rho + 1
  rw [altAgyR2.arm_length_eq x _ ha]
  omega

theorem radius_slack_pin : 2 * s₀ + β₀ + 24 * s₀ + α₀ ≤ a₂ / 4 := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hm : 27 * s₀ ≤ a₂ / 4 := by
    unfold D0.small aZ2
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right (beta_le_tiny_log hd ε h) hc.le,mul_pos hl hc]
  have ha : α₀ ≤ s₀ / 16 := min_le_left _ _
  linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h,ha,hm]

theorem armTail_pin (e : P7.Entry d) (hz : e.2.1.term = .z4)
    (hwin : e.2.1.suppWin.card ≤ CgZ4 hd ε + 2 * e.2.1.rho) :
    Real.exp (s₀ * e.2.1.suppWin.card) * Real.exp (β₀ * e.2.1.kappa) *
      Real.exp (24 * s₀ * e.2.1.rho) * armTail hd ε e ≤
      Real.exp (s₀ + s₀ * CgZ4 hd ε) * Real.exp (β₀ * e.2.1.traj) *
        Real.exp (-(α₀ * (((e.2.1.alt.map Prod.fst).getD 0 : ℕ) : ℝ))) *
        Real.exp (-(α₀ * e.2.1.rho)) := by
  set g : ℕ := (e.2.1.alt.map Prod.fst).getD 0 with heq
  have hk : e.2.1.kappa ≤ e.2.1.traj + g + e.2.1.rho + 2 := by
    unfold g
    cases ha : e.2.1.alt <;> simp [RowD.kappa,hz,ha] <;> omega
  have hk' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk) (D0.tube_pos hd ε h).le
  have hg' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hwin) (D0.small_pos hd h).le
  have ha : β₀ + α₀ ≤ c₈ / 2 := by
    have hl : α₀ ≤ c₈ / 4 := min_le_right _ _
    linarith only [hl,D0.tube_pos hd ε h,tube_le_cZ8 hd ε h]
  have hb : 2 * β₀ ≤ s₀ := by linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  rw [armTail,← heq]
  simp only [← Real.exp_add,Real.exp_le_exp]
  push_cast at hk' hg'
  linarith only [hk',hg',hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) g),
    mul_le_mul_of_nonneg_right (radius_slack_pin hd ε h) (Nat.cast_nonneg (α:=ℝ) e.2.1.rho)]

theorem arm_slot_reserve (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) (A : List x.V)
    (t : CA2.Key x.V) (T : Finset (D4.Inc d)) (E : D4.Inc d → P7.Entry d)
    (hE : ∀ q ∈ T, P7K.S2w.unw (E q).2 = q)
    (hmem : ∀ q ∈ T, q ∈ D4.atSlot L₀ x w wd i name s ∧ D4.tagOf x q.1 = some t ∧
      q.1.legs = [A.map vEnc])
    (r : ℕ) (hl : ∀ q ∈ T, q.1.traj ≤ r)
    (hz : ∀ q ∈ T, q.1.term = .z4)
    (hwin : ∀ q ∈ T, q.1.suppWin.card ≤ CgZ4 hd ε + 2 * q.1.rho)
    (v : D4.Inc d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ q ∈ T, v q ≤ Real.exp (s₀ * q.1.suppWin.card) *
      Real.exp (β₀ * q.1.kappa) * Real.exp (24 * s₀ * q.1.rho) * C) :
    ∑ q ∈ T, armTail hd ε (E q) * v q ≤ armBase hd ε h * Real.exp (β₀ * r) * C := by
  have hinj : Set.InjOn (slotCode (d := d)) (↑T : Set (D4.Inc d)) := by
    intro q hq q' hq' he
    obtain ⟨hq,ht,ha⟩ := hmem q hq
    obtain ⟨hq',ht',ha'⟩ := hmem q' hq'
    refine (slotDecode_eq hq ht ha).trans ?_
    rw [he]
    exact (slotDecode_eq hq' ht' ha').symm
  unfold armBase
  rw [show ∀ a b c e : ℝ, a * b * c * e = a * c * e * b by intros; ring]
  have ht := D0.tube_pos hd ε h
  refine sum_slotCode _ (by positivity) (armExponent_pos hd ε h) hinj ?_
  intro q hq
  have ha := armTail_pin hd ε h ((E q).1,q) (hz q hq) (hwin q hq)
  have he : armTail hd ε (E q) = armTail hd ε ((E q).1,q) := by
    have he' := congrArg (fun y => armTail hd ε ((E q).1,y)) (hE q hq)
    exact he'
  rw [← he] at ha
  dsimp only at ha
  have hp : 0 ≤ armTail hd ε (E q) := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (hval q hq) hp).trans ?_
  rw [show ∀ a b c : ℝ, a * (b * c) = b * a * c by intros; ring]
  refine (mul_le_mul_of_nonneg_right ha hC).trans ?_
  simp only [depth,hz q hq]
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (hl q hq)) ht.le)
  rw [show ∀ a b c d : ℝ, a * b * c * d = a * d * b * c by intros; ring]
  gcongr

theorem arm_slot_pin (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) (A : List x.V)
    (t : CA2.Key x.V) (T : Finset (D4.Inc d)) (E : D4.Inc d → P7.Entry d)
    (hE : ∀ q ∈ T, P7K.S2w.unw (E q).2 = q)
    (hmem : ∀ q ∈ T, q ∈ D4.atSlot L₀ x w wd i name s ∧ D4.tagOf x q.1 = some t ∧
      q.1.legs = [A.map vEnc])
    (hqual : ∀ q ∈ T, K₁ (E q)) (hdem : ∀ q ∈ T, D4.demand q.1)
    (r : ℕ) (hr : ∀ q ∈ T, (D4.mainLeg q.1).length - 1 = r)
    (hz : ∀ q ∈ T, q.1.term = .z4)
    (hwin : ∀ q ∈ T, q.1.suppWin.card ≤ CgZ4 hd ε + 2 * q.1.rho)
    (v : D4.Inc d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ q ∈ T, v q ≤ Real.exp (s₀ * q.1.suppWin.card) *
      Real.exp (β₀ * q.1.kappa) * Real.exp (4 * s₀ * r + 16 * s₀ * q.1.rho) * C) :
    ∑ q ∈ T, armTail hd ε (E q) * v q ≤
      armBase hd ε h * Real.exp (8*s₀) * Real.exp (-(4*s₀*r)) * Real.exp (β₀ * r) * C := by
  have hl (q) (hq : q ∈ T) : q.1.traj ≤ r :=
    (slot_traj L₀ x w wd i name s q (hmem q hq).1 (hdem q hq)).le.trans (hr q hq).le
  let D := Real.exp (8*s₀) * Real.exp (-(4*s₀*r)) * C
  have hd' : 0 ≤ D := by unfold D; positivity
  refine le_trans (arm_slot_reserve hd Q ε h x w wd i name s A t T E hE hmem r hl hz hwin
    v hd' ?_) (le_of_eq (by unfold D; ring))
  intro q hq
  have hd₁ := hdem q hq
  rw [← hE q hq] at hd₁
  have hu : r ≤ q.1.rho + 1 := by
    rw [← hr q hq,← hE q hq]
    exact selected_arm_length hd Q ε h p x w η (hqual q hq) hd₁
  have hu' : (r:ℝ) ≤ (q.1.rho:ℝ) + 1 := by exact_mod_cast hu
  have he : Real.exp (4*s₀*r + 16*s₀*q.1.rho) ≤
      Real.exp (24*s₀*q.1.rho) * Real.exp (8*s₀) * Real.exp (-(4*s₀*r)) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu' (D0.small_pos hd h).le]
  refine (hval q hq).trans ?_
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤
      Real.exp (s₀ * q.1.suppWin.card) * Real.exp (β₀ * q.1.kappa) by positivity)) hC
  unfold D
  convert hg using 1
  ring

/-- The first length is excluded from the cyclic gain. Spend one of
the four reserved units to remove the resulting G3 polynomial. -/
def armPinBase : ℝ :=
  armBase hd ε h * Real.exp (8*s₀) * (1 + 4/s₀ + 8/s₀^2)

theorem armPinBase_nn : 0 ≤ armPinBase hd ε h := by
  have hs := D0.small_pos hd h
  have hb := armBase_nn hd ε h
  unfold armPinBase
  positivity

include h in
theorem arm_selected_poly {U : ℝ} (hU : 0 ≤ U) :
    (1 + 2 * U)^2 ≤ (1 + 4/s₀ + 8/s₀^2) * Real.exp (s₀ * U) := by
  have hb := D0.small_pos hd h
  have hs := mul_nonneg hb.le hU
  have h₁ : s₀ * U ≤ Real.exp (s₀ * U) := by linarith only [Real.add_one_le_exp (s₀ * U)]
  have h₂ := Real.pow_div_factorial_le_exp (s₀ * U) hs 2
  norm_num at h₂
  calc
    _ = 1 + (4 / s₀) * (s₀ * U) + (8 / s₀^2) * ((s₀ * U)^2 / 2) := by field_simp; ring
    _ ≤ Real.exp (s₀ * U) + (4 / s₀) * Real.exp (s₀ * U) +
        (8 / s₀^2) * Real.exp (s₀ * U) :=
      add_le_add (add_le_add (Real.one_le_exp hs)
        (mul_le_mul_of_nonneg_left h₁ (by positivity))) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

theorem arm_pin_decay (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (armBase hd ε h * Real.exp (8*s₀) * Real.exp (-(4*s₀*r)) * Real.exp (β₀*r) * C) *
        (1+2*(r:ℝ))^2 ≤
      Real.exp (β₀*r) * (armPinBase hd ε h * Real.exp (-(3*s₀*r)) * C) := by
  have hb := armBase_nn hd ε h
  refine (mul_le_mul_of_nonneg_left
    (arm_selected_poly hd ε h (Nat.cast_nonneg (α:=ℝ) r)) (by positivity)).trans ?_
  have he : Real.exp (-(3*s₀*r)) = Real.exp (-(4*s₀*r)) * Real.exp (s₀*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,armPinBase]
  exact le_of_eq (by ring)

theorem arm_slot_decay (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) (A : List x.V)
    (t : CA2.Key x.V) (T : Finset (D4.Inc d)) (E : D4.Inc d → P7.Entry d)
    (hE : ∀ q ∈ T, P7K.S2w.unw (E q).2 = q)
    (hmem : ∀ q ∈ T, q ∈ D4.atSlot L₀ x w wd i name s ∧ D4.tagOf x q.1 = some t ∧
      q.1.legs = [A.map vEnc])
    (hqual : ∀ q ∈ T, K₁ (E q)) (hdem : ∀ q ∈ T, D4.demand q.1)
    (r : ℕ) (hr : ∀ q ∈ T, (D4.mainLeg q.1).length - 1 = r)
    (hz : ∀ q ∈ T, q.1.term = .z4)
    (hwin : ∀ q ∈ T, q.1.suppWin.card ≤ CgZ4 hd ε + 2 * q.1.rho)
    (v : D4.Inc d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ q ∈ T, v q ≤ Real.exp (s₀ * q.1.suppWin.card) *
      Real.exp (β₀ * q.1.kappa) * Real.exp (4 * s₀ * r + 16 * s₀ * q.1.rho) * C) :
    (∑ q ∈ T, armTail hd ε (E q) * v q) * (1+2*(r:ℝ))^2 ≤
      Real.exp (β₀*r) * (armPinBase hd ε h * Real.exp (-(3*s₀*r)) * C) :=
  (mul_le_mul_of_nonneg_right
    (arm_slot_pin hd Q ε h p x w η wd i name s A t T E hE hmem hqual hdem r hr hz hwin v hC hval)
    (sq_nonneg _)).trans (arm_pin_decay hd ε h r hC)

/-- Use the ordinary mode series with its first length rate replaced by
s/16. Even after converting to that price, the first label retains
sixteen units of mode decay per arm, alternative and radius step. -/
theorem arm_first_rate {σ β : ℝ} (hσ : 0 ≤ σ) (hs : 64 * σ ≤ s₀)
    (hβ : β ≤ s₀ / 16) (n g r : ℕ) (hg : g ≤ CgZ4 hd ε + 2 * r) :
    Real.exp (16 * σ * ((n:ℝ) + g + r)) *
      Real.exp (-(3 * s₀ * n)) * Real.exp (-(16 * s₀ * r)) ≤
    Real.exp (24 * σ * CgZ4 hd ε) *
      Real.exp (19 * β * n - 8 * σ * ((g:ℝ) + r)) * Real.exp (-(63 * β) * n) := by
  have hn : 16 * σ + 44 * β ≤ 3 * s₀ := by linarith only [hs,hβ]
  have hr : 72 * σ ≤ 16 * s₀ := by linarith only [hσ,hs]
  have hg' : (g:ℝ) ≤ (CgZ4 hd ε:ℝ) + 2 * r := by exact_mod_cast hg
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left hg' hσ]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end
