import CritFPTAS.CA1V2_P16_Marks

/-!
# P16. Splitting the activity of one signed occurrence

Pay the W9 and the free priority costs with different powers, leaving
the D0 reserve available on *every* input degree. Keep signs until
after the complete sum at fixed key and signature.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Copies
open Finset AH SCB25 ReadoutAsm CA2 Witness
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def order (δ : A3) := δ.1 + δ.2.1 + δ.2.2

lemma pay_degree {a r b q ρ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (ha : r * b ≤ a) (hq : a ≤ q) (hρ : a ≤ ρ) {u : U3} (hu : ∀ i, ‖u i‖ ≤ r)
    {δ : A3} {k s : ℕ} (hd : k+s ≤ δ.2.1 + δ.2.2) :
    ‖mon δ u‖ * b ^ order δ ≤ ρ ^ k * (q ^ s * a ^ (order δ - (k+s))) := by
  have hn : k+s ≤ order δ := by unfold order; omega
  have ha' : 0 < a := lt_of_lt_of_le (mul_pos hr hb) ha
  have hm : ‖mon δ u‖ ≤ r ^ order δ := by
    unfold mon order
    rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_add,pow_add]
    gcongr <;> exact hu _
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hb.le _)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hr hb).le ha _).trans ?_
  have he : a ^ k * a ^ s * a ^ (order δ - (k+s)) = a ^ order δ := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le hn]
  rw [← he,mul_assoc]
  have ha0 : 0 ≤ a := ha'.le
  gcongr
  exact pow_nonneg (ha0.trans hρ) k

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)
local notation "B₀" => (D0.base0 hd ε h)

def divisor := 2 * (1 + D0.envelope hd ε h + (D0.auxPrice d (D0.small hd ε) : ℝ))
local notation "b₀" => (divisor hd ε h)

theorem divisor_pos : 0 < b₀ := by
  have := D0.envelope_pos hd ε h
  unfold divisor
  positivity

theorem activity_q : a₀ ≤ (τ₀).q := by
  have hp := D0.envelope_pos hd ε h
  have ha := (D0.activity hd ε h).choose_spec.1
  have ht : a₀ ≤ D0.reference hd ε h τ₀ :=
    (D0.activity hd ε h).choose_spec.2.1.trans (min_le_right _ _)
  unfold D0.reference at ht
  refine le_trans ?_ (((le_div_iff₀ (by positivity)).mp ht).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  exact le_mul_of_one_le_right ha.le (by
    linarith only [hp,abs_nonneg ((D0.words hd ε).choose / ConcreteCA1.L.epsM4T τ₀ ^ 5)])

lemma activity_degree {u : U3} (hu : ∀ i, ‖u i‖ ≤ r₀)
    {δ : A3} {k s : ℕ} (hg : k+s ≤ δ.2.1 + δ.2.2) :
    ‖mon δ u‖ * b₀ ^ order δ ≤
      (τ₀).ρ ^ k * ((τ₀).q ^ s * a₀ ^ (order δ - (k+s))) :=
  pay_degree (D0.tube_pos hd ε h) (divisor_pos hd ε h)
    (D0.tube_mul_divisor_le hd ε h) (activity_q hd ε h)
    (D0.activity hd ε h).choose_spec.2.2.1 hu hg

/-- The normalized coefficient of one intrinsic degree. -/
lemma scale {P : Finset ℕ} (D : Sig P) {s : ℕ}
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ r₀) {δ : A3} (hg : D.val.card+s ≤ δ.2.1 + δ.2.2) :
    ‖mon δ u / (wt P B₀ (τ₀).ρ D : ℂ)‖ ≤
      ((τ₀).q ^ s * a₀ ^ (order δ - (D.val.card+s))) /
        (B₀ ^ (1+D.val.card) * b₀ ^ order δ) := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hb := divisor_pos hd ε h
  have hw := price P hB hr D
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,wt,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := activity_degree hd ε h hu hg
  convert mul_le_mul_of_nonneg_left hh (pow_nonneg hB.le (1+D.val.card)) using 1 <;> ring

variable (Q : Quadrature d m) (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permBare x.P w)
local notation "S₀" => (signature hd Q ε h p x w)
local notation "K₀" => (label hd Q ε h p x w)
local notation "W₀" => (wt P₀ B₀ (KBDTol.ρ τ₀))

/-- This bound pays the entire z grade, with its installed positive tilt. -/
theorem occurrence (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (i : Fin (C₀).length) :
    let c := (C₀).get i
    let n := order (D8.uGrade c)
    let k := (S₀ i).val.card
    let s := (support (K₀ i)).card
    ‖mon (D8.uGrade c) u * z ^ D8.zGrade c / (W₀ (S₀ i) : ℂ)‖ ≤
      ((τ₀).q ^ s * a₀ ^ (n - (k+s))) / (B₀ ^ (1+k) * b₀ ^ n) *
        Real.exp ((D8.zGrade c : ℝ) * r₀) := by
  dsimp only
  rw [mul_div_right_comm,norm_mul,norm_pow,Real.exp_nat_mul]
  exact mul_le_mul (scale hd ε h (S₀ i) hu (marked_degree hd Q ε h p x w hx hw i))
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    ((norm_nonneg _).trans (scale hd ε h (S₀ i) hu (marked_degree hd Q ε h p x w hx hw i)))

end CritFPTAS.CA1V2J.P16.Copies
end
