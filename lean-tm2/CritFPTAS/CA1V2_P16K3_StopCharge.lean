import CritFPTAS.CA1V2_P16_alt_agy_EuFull

/-! Distribute the paid shifted high-level squares among issuing sites.
One additional unit, split evenly over all sites, keeps the radii positive.
The sum of squares accounts for each slot just once, regardless of how
many distinct gaps or levels use the slot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

section Split
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  (issue : ι → β) (charge : ι → ℝ) (α : ℝ)

def siteBound (j : β) : ℝ :=
  α * Real.sqrt ((Fintype.card β : ℝ)⁻¹ + ∑ i ∈ univ.filter (fun i => issue i = j), charge i)

lemma siteBound_pos [Nonempty β] (hc : ∀ i, 0 ≤ charge i) (hα : 0 < α) (j : β) :
    0 < siteBound issue charge α j := by
  have hp : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos hα (Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (inv_pos.mpr hp) (sum_nonneg fun i _ => hc i)))

theorem siteBound_sq_sum [Nonempty β] (hc : ∀ i, 0 ≤ charge i) :
    ∑ j, siteBound issue charge α j ^ 2 = α ^ 2 * (1 + ∑ i, charge i) := by
  have hp : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f := fun j => ∑ i ∈ univ.filter (fun i => issue i = j), charge i
  have hf (j : β) : siteBound issue charge α j ^ 2 =
      α ^ 2 * ((Fintype.card β : ℝ)⁻¹ + f j) := by
    rw [siteBound, mul_pow, Real.sq_sqrt
      (add_nonneg (inv_nonneg.mpr hp.le) (sum_nonneg fun i _ => hc i))]
  have heq : ∑ j, f j = ∑ i, charge i :=
    sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := issue) (fun _ _ => mem_univ _) _
  simp_rw [hf]
  rw [← mul_sum, sum_add_distrib, heq, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

theorem sqrt_le_siteBound (hc : ∀ i, 0 ≤ charge i) (hα : 0 ≤ α) (i : ι) :
    α * Real.sqrt (charge i) ≤ siteBound issue charge α (issue i) := by
  have hmem : i ∈ univ.filter (fun a => issue a = issue i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((single_le_sum (f := charge) (fun j _ => hc j) hmem).trans
      (le_add_of_nonneg_left (by positivity)))) hα

end Split

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
variable (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "q₀" => (Prod.fst η, Prod.fst (Prod.snd η))
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "ι₀" => (StopsSrc.ι (auxSrc hd Q ε h x w s₀))
local notation "κ₀" => (κ_sh_in hd)
local notation "κ₁" => (κ₁_sh hd)
local notation "N₀" => (Nst_sh hd ε)

def highCharge (i : ι₀) : ℝ :=
  Real.exp (-(D0.small hd ε * (i.1.len : ℝ))) * (X₀).hiSq 0 (M_sh hd) N₀ κ₁ i q₀

local notation "F₀" => (highCharge hd Q ε h p x w η)

theorem highCharge_nn (i : ι₀) : 0 ≤ F₀ i :=
  mul_nonneg (Real.exp_pos _).le ((X₀).hiSq_nonneg 0 (M_sh hd) N₀ κ₁ i q₀)

variable {β : Type} [Fintype β] [DecidableEq β]
  (issue : (auxSrc hd Q ε h x w (D6.observed x (plan hd Q ε h) p η).status).ι → β) (α : ℝ)
local notation "H₁" => (siteBound issue F₀ α)

theorem charge_pos [Nonempty β] (hα : 0 < α) (j : β) : 0 < H₁ j :=
  siteBound_pos issue F₀ α (highCharge_nn hd Q ε h p x w η) hα j

lemma score_one (f : Predict.Units hd Q ε h p x) (hf : Predict.Nonneg hd Q ε h p x f)
    (a : D7.Cover L₀ p x) : 1 ≤ W2.scoreEOf hd Q ε h p x f w η a :=
  scoreB26_ge_one (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p) (Predict.pay hd Q ε h p x f)
    (fun b _ _ c => hf b c _) (obstacle_ge hd ε) w η a

theorem charge_sum [Nonempty β] (hδ : D0.markLoss hd ≤ δcapSh hd) (a : D7.Cover L₀ p x) :
    ∑ j, H₁ j ^ 2 ≤
      α ^ 2 * (1 + C_stopHi hd ε h hδ) * scoreEFull hd Q ε h p x hδ w η a := by
  have h1 : 1 ≤ scoreEFull hd Q ε h p x hδ w η a :=
    score_one hd Q ε h p x w η _ (euFull_nonneg hd Q ε h p x hδ) a
  rw [siteBound_sq_sum issue F₀ α (highCharge_nn hd Q ε h p x w η), mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add h1 (stop_hiSq_sum_le_scoreEFull hd Q ε h p x hδ w η a)) (sq_nonneg _)

theorem charge_dominates (hα : 0 ≤ α) (i : ι₀) :
    α * Real.sqrt ((X₀).hiSq 0 (M_sh hd) N₀ κ₁ i q₀) ≤
      Real.exp (D0.small hd ε * (i.1.len : ℝ) / 2) * H₁ (issue i) := by
  have hg := sqrt_le_siteBound issue F₀ α (highCharge_nn hd Q ε h p x w η) hα i
  set s := D0.small hd ε * (i.1.len : ℝ)
  change α * Real.sqrt (Real.exp (-s) * (X₀).hiSq 0 (M_sh hd) N₀ κ₁ i q₀) ≤ _ at hg
  have hs : Real.sqrt (Real.exp (-s)) = Real.exp (-s/2) := by
    rw [show Real.exp (-s) = Real.exp (-s/2) * Real.exp (-s/2) by rw [← Real.exp_add]; ring_nf]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [Real.sqrt_mul (Real.exp_pos _).le, hs] at hg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hg (Real.exp_pos (s/2)).le)
  rw [mul_left_comm (Real.exp (s/2)), ← mul_assoc (Real.exp (s/2)), ← Real.exp_add,
    show s/2 + -s/2 = 0 by ring, Real.exp_zero, one_mul]

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
