import CritFPTAS.CA1V2_P16K3_ReqAtomArm
import CritFPTAS.CA1V2_P16K3_ReqCodeMass

/-! Combine the selected reader with the fixed-arm menu and its positive tilts. -/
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

def armBase (_h : 0 < ε) : ℝ :=
  Real.exp (s₀ + s₀ * CgZ4 hd ε) * geom (armExponent hd ε)

theorem armBase_nn : 0 ≤ armBase hd ε h :=
  mul_nonneg (Real.exp_pos _).le (geom_nn _)

theorem arm_slot (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) (A : List x.V)
    (t : CA2.Key x.V) (T : Finset (D4.Inc d)) (E : D4.Inc d → P7.Entry d)
    (hE : ∀ q ∈ T, (E q).2 = q)
    (hmem : ∀ q ∈ T, q ∈ D4.atSlot L₀ x w wd i name s ∧ D4.tagOf x q.1 = some t ∧
      q.1.legs = [A.map vEnc])
    (r : ℕ) (hl : ∀ q ∈ T, q.1.traj ≤ r)
    (hz : ∀ q ∈ T, q.1.term = .z4)
    (hwin : ∀ q ∈ T, q.1.suppWin.card ≤ CgZ4 hd ε + 2 * q.1.rho)
    (v : D4.Inc d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ q ∈ T, v q ≤ Real.exp (s₀ * q.1.suppWin.card) *
      Real.exp (β₀ * q.1.kappa) * C) :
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
  have h₁ : (E q).2.1.term = .z4 := by rw [hE q hq,hz q hq]
  have h₂ : (E q).2.1.suppWin.card ≤ CgZ4 hd ε + 2 * (E q).2.1.rho := by
    rw [hE q hq]
    exact hwin q hq
  have ha := armTail_tilt hd ε h (E q) h₁ h₂
  rw [hE q hq] at ha
  have hp : 0 ≤ armTail hd ε (E q) := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (hval q hq) hp).trans ?_
  rw [show ∀ a b c : ℝ, a * (b * c) = b * a * c by intros; ring]
  refine (mul_le_mul_of_nonneg_right ha hC).trans ?_
  simp only [depth,hz q hq]
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (hl q hq)) ht.le)
  rw [show ∀ a b c d : ℝ, a * b * c * d = a * d * b * c by intros; ring]
  gcongr

variable {ι : Type*}

/-- The unintegrated pivot measure after charging both copies of the
positive trajectory tilt. -/
def armNorm (K : Finset (ℕ × List ℕ)) (f : ℕ × List ℕ → ℝ) :=
  ∑ k ∈ K, Real.exp (-(c₈ / 2 * ((k.2.length - 1 : ℕ) : ℝ))) *
    ((d:ℝ)^(k.2.length - 1))⁻¹ * f k ^ 2

theorem armNorm_nn (K : Finset (ℕ × List ℕ)) (f : ℕ × List ℕ → ℝ) :
    0 ≤ armNorm hd ε K f := by
  unfold armNorm
  exact sum_nonneg fun _ _ => by positivity

theorem armSquare_le (S : Finset ι) (E : ι → P7.Entry d) (F : ι → ℝ)
    (hF : ∀ i ∈ S, 0 ≤ F i) (K : Finset (ℕ × List ℕ)) (f : ℕ × List ℕ → ℝ) (C : ℝ)
    (hsub : ∀ i ∈ S, armKey (E i) ∈ K)
    (hrow : ∀ k ∈ S.image (fun i => armKey (E i)),
      ∑ i ∈ S.filter (fun i => armKey (E i) = k), armTail hd ε (E i) * F i ≤
        C * Real.exp (β₀ * ((k.2.length - 1 : ℕ) : ℝ)) * f k) :
    armSquare hd ε S E F ≤ C^2 * armNorm hd ε K f := by
  unfold armSquare armNorm
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hsub)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun k hk => ?_
  have hr := pow_le_pow_left₀ (sum_nonneg fun i hi =>
    mul_nonneg (show 0 ≤ armTail hd ε (E i) from (Real.exp_pos _).le)
      (hF i (mem_filter.mp hi).1)) (hrow k hk) 2
  refine (mul_le_mul_of_nonneg_left hr (armPrice_nn hd ε k)).trans ?_
  let r : ℝ := (k.2.length - 1 : ℕ)
  have hc : 2 * β₀ ≤ c₈ / 2 := by linarith only [D0.tube_pos hd ε h,tube_le_cZ8 hd ε h]
  have hr' : Real.exp (-(c₈ * r)) * (Real.exp (β₀ * r))^2 ≤ Real.exp (-(c₈ / 2 * r)) := by
    rw [sq,← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ r by unfold r; positivity)]
  unfold armPrice
  convert mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ C ^ 2 * ((d:ℝ)^(k.2.length - 1))⁻¹ * f k ^ 2 by positivity)
    using 1 <;> unfold r <;> ring

include ht hw in
/-- Separate budget coefficients on the pivot energy and the target count. -/
theorem grouped_scalar_le (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (hE : ∀ i ∈ S, K₁ (E i))
    (hs : ∀ i ∈ S, D4.demand (E i).2.1) (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i)
    {Z A τ δ : ℝ} (hZ : 0 ≤ Z) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hnorm : armSquare hd ε S E F ≤ A * Z) (hslack : scalarTotal hd ε h * A ≤ 4 * τ * δ) :
    ∑ i ∈ S, F i * I₁ G (E i) ≤ τ * Z + δ * G.card := by
  have hq := grouped_scalar_sq hd Q ε h p x ht w hw η b hb G hG S E hE hs F hF
  have ha := mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (scalarTotal_nn hd ε h) (Nat.cast_nonneg (α:=ℝ) G.card))
  have hc := mul_le_mul_of_nonneg_right hslack (mul_nonneg hZ (Nat.cast_nonneg (α:=ℝ) G.card))
  apply le_of_sq_le_sq _ (by positivity)
  refine (hq.trans ha).trans ?_
  linarith only [hc,sq_nonneg (τ * Z - δ * G.card)]

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
