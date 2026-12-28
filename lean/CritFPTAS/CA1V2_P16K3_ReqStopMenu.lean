import CritFPTAS.CA1V2_P16K3_ReqStop
import CritFPTAS.CA1V2_P16K3_LinkRaw

/-! The ordinary and numerical stop menus of required components.
A numerical menu retains its activity at the issuing time. Its full level sum
has the same geometric price in the gap, for any representative record. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx SC.Words D4 P12 P12.altCodex altAgyR2
open AH.N.RD8S (slotL)
open LinkForm (stopRow linkKappa)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "μ₀" => (Stop.tilt hd ε)
local notation "θ₀" => (Stop.price hd ε)
local notation "K₀" => (Stop.prefactor hd ε h (shifted_mark hd) (shifted_slope hd))

variable (α : ℝ)
def mark := Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α
local notation "M₀" => (mark hd Q ε h p x w η α)

def charge (j : Fin (x.t+1)) := LinkSum.charge (M₀ j)
def activity (j : Fin (x.t+1)) := min 1 (M₀ j)
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "B₀" => (activity hd Q ε h p x w η α)

theorem charge_nn (j : Fin (x.t+1)) : 0 ≤ H₀ j := LinkSum.charge_nn _

theorem mark_pos (hα : 0 < α) (j : Fin (x.t+1)) : 0 < M₀ j :=
  Stop.marker_pos hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α hα j

theorem activity_nn (hα : 0 < α) (j : Fin (x.t+1)) : 0 ≤ B₀ j :=
  le_min zero_le_one (mark_pos hd Q ε h p x w η α hα j).le

theorem charge_le : (∑ j, H₀ j) ≤ ∑ j, M₀ j ^ 2 := LinkSum.charge_sum _

theorem activity_sq (hα : 0 < α) : (∑ j, B₀ j ^ 2) ≤ ∑ j, M₀ j ^ 2 :=
  sum_le_sum fun j _ => pow_le_pow_left₀ (activity_nn hd Q ε h p x w η α hα j)
    (min_le_right _ _) _

private theorem discount_min (z : ℝ) : Real.exp (-LinkSum.charge z) * z = min 1 z := by
  unfold LinkSum.charge
  rcases le_total z 1 with hz | hz
  · rw [max_eq_left hz, Real.log_one, neg_zero, Real.exp_zero, one_mul, min_eq_right hz]
  · have hp := zero_lt_one.trans_le hz
    rw [max_eq_right hz, Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne', min_eq_left hz]

variable (H : Fin (x.t+1) → ℝ) (I : IRec2 d) (j : Fin x.t) (g : ℕ)
local notation "q₀" => (stopRow x w j CTerm.static)

def tag (t : CTerm) : ℝ :=
  Real.exp (r₀ * (linkKappa t : ℝ)) * row hd Q ε h p x w η H (I,stopRow x w j t)
local notation "T₀" => (tag hd Q ε h p x w η H₀ I j)

theorem tag_nn (t : CTerm) : 0 ≤ tag hd Q ε h p x w η H I j t :=
  mul_nonneg (Real.exp_pos _).le (row_nn ..)

theorem tag_congr (J : IRec2 d) (t : CTerm) (ht : t ≠ .z4)
    (hg : D5.stopGap I.base j.val = D5.stopGap J.base j.val) :
    tag hd Q ε h p x w η H I j t = tag hd Q ε h p x w η H J j t := by
  rw [tag, tag, row, row, LinkForm.unitFixedRow_stop_congr hd L₀ p x w η I J j t ht hg]
  have he : atIssue x H (I,stopRow x w j t) = atIssue x H (J,stopRow x w j t) := by
    unfold atIssue
    have hn : NormCX.Stop.numerical (I,stopRow x w j t) ↔
        NormCX.Stop.numerical (J,stopRow x w j t) := Iff.rfl
    by_cases hq : NormCX.Stop.numerical (I,stopRow x w j t)
    · rw [if_pos hq, if_pos (hn.mp hq)]; rfl
    · rw [if_neg hq, if_neg (mt hn.mpr hq)]
  rw [he]

theorem tag_static (hgap : D5.stopGap I.base j.val = g) :
    tag hd Q ε h p x w η H I j .static ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| * θ₀ ^ g := by
  have hns : ¬ NormCX.Stop.numerical (I,q₀) := by
    rintro ⟨_,k,r,hk⟩
    change CTerm.static = .u4E k r at hk
    cases hk
  rw [tag, row_eq hd Q ε h p x w η H (I,q₀) hns]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hch : (q₀).1.ch = .stop := rfl
  have ht : (q₀).1.term = .static := rfl
  have hz : (q₀).1.term ≠ .z4 := by rw [ht]; decide
  have hg : D5.stopGap I.base (q₀).1.pos = g := hgap
  simp only [linkKappa, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
  rw [mul_assoc]
  unfold unitFixedRow
  dsimp only
  cases hi : D6.index x I q₀ with
  | none =>
    rw [norm_zero]
    exact mul_nonneg hd1
      (mul_nonneg (abs_nonneg _) (pow_nonneg (P16K3.Stop.price_pos hd ε).le _))
  | some a =>
    simp only [hz, if_false, norm_mul]
    refine mul_le_mul (Envelope.multiplier_norm_le hd x w q₀) ?_ (norm_nonneg _) hd1
    have hA (n : ℕ) : ‖unitAtDepth L₀ p x w η I (q₀).1 a n none‖ ≤
        |D0.proj5 hd ε| * θ₀ ^ g := by
      unfold unitAtDepth
      simp only [hch, hg]
      exact (link_norm_early hd Q ε h p x _ _ _ g).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          ((stopBase_le_thetaR2 hd ε).trans (le_max_right _ _)) g) (abs_nonneg _))
    unfold unitBefore
    simp only [hch, ht, SC.KID.RowSplitKind.termVal]
    exact hA _

/-- Every correction carries one common issuer discount, independent of its level. -/
theorem tag_shift (hgap : D5.stopGap I.base j.val = g) (S : Finset ℕ) :
    (∑ t ∈ S.image (CTerm.u4E g), T₀ t) ≤
      Real.exp (-(H₀ j.castSucc)) * Real.exp r₀ *
        ∑ r ∈ S, Real.exp (μ₀ * r) *
          ‖unitFixedRow L₀ p x w hd η
            (I, Stop.atLevel q₀ (D5.stopGap I.base (q₀).1.pos) r)‖ := by
  have hh : D5.stopGap I.base (q₀).1.pos = g := hgap
  have hinj : Function.Injective (CTerm.u4E g) := fun _ _ he => (CTerm.u4E.inj he).2
  rw [sum_image hinj.injOn, mul_sum]
  refine sum_le_sum fun r _ => ?_
  let q := stopRow x w j (.u4E g r)
  have he : q = Stop.atLevel q₀ g r := rfl
  have hn : NormCX.Stop.numerical (I,q) := ⟨rfl,g,r,rfl⟩
  have hp : issuer x (I,q) = j.castSucc := issuer_eq x (e := (I,q)) (j := j) rfl
  rw [tag, row, atIssue, if_pos hn, hp, hh, ← he]
  rw [mul_left_comm, mul_assoc (Real.exp (-_)) (Real.exp r₀)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [linkKappa, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith only [Stop.two_tube_le hd ε h, D0.tube_pos hd ε h]

def rate := ((d : ℝ) - 1) * Real.exp r₀ * K₀ / α
local notation "A₀" => (rate hd ε h α)

theorem rate_nn (hα : 0 < α) : 0 ≤ A₀ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
    (Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd))) hα.le

theorem tag_extra (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hgap : D5.stopGap I.base j.val = g)
    (hg : 1 ≤ g) (hgt : g ≤ x.t+1) (S : Finset ℕ) :
    (∑ t ∈ S.image (CTerm.u4E g), T₀ t) ≤ B₀ j.castSucc * (A₀ * θ₀ ^ g) := by
  have ht : 1 ≤ x.t := by have := j.isLt; omega
  have hh : D5.stopGap I.base (q₀).1.pos = g := hgap
  let k := slotL (letterAt w j)
  have hf := Stop.fixed_menu hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
    w η α I q₀ j.castSucc k hα ht hw hs rfl rfl rfl rfl
      (by rw [hh]; exact hg) (by rw [hh]; exact hgt) S
  have hn : 0 ≤ K₀ * θ₀ ^ (D5.stopGap I.base (q₀).1.pos) * M₀ j.castSucc :=
    mul_nonneg (mul_nonneg (Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd))
      (pow_nonneg (Stop.price_pos hd ε).le _)) (mark_pos hd Q ε h p x w η α hα _).le
  have hm := hf.trans (mul_le_mul_of_nonneg_right (Envelope.multiplier_norm_le hd x w q₀) hn)
  rw [mul_comm α] at hm
  refine (tag_shift hd Q ε h p x w η α I j g hgap S).trans
    ((mul_le_mul_of_nonneg_left ((le_div_iff₀ hα).mpr hm)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_)
  rw [hh, activity, ← discount_min, rate, charge, mark]
  ring

def menu (g : ℕ) (S : Finset ℕ) : Finset CTerm := insert .static (S.image (CTerm.u4E g))

theorem menu_ne_z4 {S : Finset ℕ} {t : CTerm} (ht : t ∈ menu g S) : t ≠ .z4 := by
  rcases mem_insert.mp ht with rfl | he
  · decide
  obtain ⟨r,_,rfl⟩ := mem_image.mp he
  simp

theorem tag_menu (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hgap : D5.stopGap I.base j.val = g)
    (hg : 1 ≤ g) (hgt : g ≤ x.t+1) (S : Finset ℕ) :
    (∑ t ∈ menu g S, T₀ t) ≤
      (((d : ℝ) - 1) * |D0.proj5 hd ε| + A₀) * θ₀ ^ g := by
  have hne : CTerm.static ∉ S.image (CTerm.u4E g) := by simp
  rw [menu, sum_insert hne, add_mul]
  refine add_le_add (tag_static hd Q ε h p x w η H₀ I j g hgap)
    ((tag_extra hd Q ε h p x w η α I j g hα hw hs hgap hg hgt S).trans ?_)
  exact mul_le_of_le_one_left (mul_nonneg (rate_nn hd ε h α hα)
    (pow_nonneg (Stop.price_pos hd ε).le _)) (min_le_left _ _)

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop

-- Local dependency check
