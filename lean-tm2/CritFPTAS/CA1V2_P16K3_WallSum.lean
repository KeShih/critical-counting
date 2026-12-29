import CritFPTAS.CA1V2_P16K3_WallLocal
import CritFPTAS.CA1V2_P16K3_WallSeries

/-! Sum over any finite set of placed wall roles. Different members
can use different global placements of the same bare word. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "F₀" => (canonPart L₀ p)
local notation "P₀" => (ReqStop.prefixPrice hd Q ε h p x w η α₀)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)

local notation "A₀" => (price hd Q ε h p x w η a v)
local notation "U₀" => (unitPrice hd ε h)
local notation "Π₀" => (permanents x.P w)
local notation "B₀" => (ReqStop.prefixRate hd ε h α₀)
local notation "M₀" => (growth hd ε h)
variable {X : Type*}

private theorem combine {A r C P B U s : ℝ} (k T G : ℕ)
    (ha : 0 ≤ A) (hr : 0 ≤ r) (hc : 0 ≤ C) (hp : 0 ≤ P)
    (hb : 0 ≤ B) (hu : B ≤ U) (hs : 0 < s) :
    (A*r)^k * Real.exp (-(s*T) + s*G) *
      ((P * (C^k * Real.exp (s * ((T:ℝ)+G) / 4))) * (B^(2*k) * Real.exp (-4*s*G))) ≤
    P * (A*C*U^2*r)^k * Real.exp (-(s/16)*((T:ℝ)+G)) := by
  have h : (-(s*T) + s*G) + (s * ((T:ℝ)+G) / 4) + (-4*s*G) ≤
      -(s/16)*((T:ℝ)+G) := by
    linarith only [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) T),
      mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) G)]
  calc
    _ = P * (A*C*B^2*r)^k *
      Real.exp ((-(s*T) + s*G) + (s * ((T:ℝ)+G) / 4) + (-4*s*G)) := by
        simp only [Real.exp_add,mul_pow,pow_mul]
        ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu 2) (by positivity)) hr) _) hp)
      (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)

def Placed (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (u : CanonPart d x.t) : Prop :=
  ∃ c ∈ D8.placements L p x w, ∃ I ∈ c,
    canonPart L p I = u ∧ I.recd.base.tkind = .wall

private theorem slab (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (A : Finset X) (u : X → CanonPart d x.t)
    (F : X → Part d x.t) (hu : Set.InjOn (fun y => ReqRole.primary (u y)) (A : Set X))
    (hf : ∀ y ∈ A, (∃ c ∈ D8.placements L₀ p x w, F y ∈ c) ∧
      F₀ (F y) = u y ∧ (F y).recd.base.tkind = .wall)
    (k T G : ℕ) (hp : ∀ y ∈ A, degTotal (F y).intrinsic = k ∧
      WallRun.time (F y).hist = T ∧ gap (F y) = G) :
    (∑ y ∈ A, A₀ (u y)) ≤ (Π₀).card * (M₀*r₀)^k * Real.exp (-(s₀/16)*((T:ℝ)+G)) := by
  have hpart (y : X) (hy : y ∈ A) : OfPart L₀ p x w (ReqRole.primary (u y)) (F y) :=
    ⟨(hf y hy).1,congrArg ReqRole.primary (hf y hy).2.1.symm,(hf y hy).2.2⟩
  have hs' := D0.small_pos hd h
  have hr := (D0.tube_pos hd ε h).le
  have hU := (unitPrice_pos hd ε h).le
  have hπ := prefix_bound hd Q ε h p x w η α₀ hx.1 (LinkSum.alpha_pos hd ε h)
    (x.P.sdl_bareLive_of_live w hw) hs hs' A (fun y => ReqRole.primary (u y)) F hu hpart
    (fun y hy => (hp y hy).1) (fun y hy => (hp y hy).2.1) (fun y hy => (hp y hy).2.2)
  calc
    _ ≤ (U₀*r₀)^k * Real.exp (-(s₀*T) + s₀*G) * ∑ y ∈ A, P₀ (F y) := by
      rw [mul_sum]
      refine sum_le_sum fun y hy => ?_
      obtain ⟨⟨c,hc,hi⟩,he,hk⟩ := hf y hy
      have hh := price_le hd Q ε h p x w η a v hx hc hi hk
      rw [he,(hp y hy).1,(hp y hy).2.1,(hp y hy).2.2] at hh
      exact hh
    _ ≤ _ := (mul_le_mul_of_nonneg_left hπ (by positivity)).trans
      (combine k T G hU hr (zero_le_one.trans (base_one ..)) (Nat.cast_nonneg _)
        (zero_le_one.trans (ReqStop.prefixRate_one ..)) (ReqStop.prefixRate_le hd ε h) hs')

theorem price_sum (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (ht : r₀ ≤ wallCap hd ε h)
    (f : Predict.Units hd Q ε h p x) (hf : Predict.Nonneg hd Q ε h p x f)
    (A : Finset X) (u : X → CanonPart d x.t)
    (hu : Set.InjOn (fun y => ReqRole.primary (u y)) (A : Set X))
    (hpl : ∀ y ∈ A, Placed L₀ p x w (u y)) :
    (∑ y ∈ A, A₀ (u y)) ≤ Cwall hd ε h * r₀ * scoreEOf hd Q ε h p x f w η a := by
  have hex (y : X) (hy : y ∈ A) : ∃ I, (∃ c ∈ D8.placements L₀ p x w, I ∈ c) ∧
      F₀ I = u y ∧ I.recd.base.tkind = .wall := by
    obtain ⟨c,hc,I,hi,he,hk⟩ := hpl y hy
    exact ⟨I,⟨c,hc,hi⟩,he,hk⟩
  let F : X → Part d x.t := fun y => if hy : y ∈ A then (hex y hy).choose else (u y).core
  have hF (y : X) (hy : y ∈ A) : (∃ c ∈ D8.placements L₀ p x w, F y ∈ c) ∧
      F₀ (F y) = u y ∧ (F y).recd.base.tkind = .wall := by
    dsimp only [F]
    rw [dif_pos hy]
    exact (hex y hy).choose_spec
  let k := fun y => degTotal (F y).intrinsic
  let T := fun y => WallRun.time (F y).hist
  let G := fun y => gap (F y)
  have hk : ∀ y ∈ A, 1 ≤ k y := by
    intro y hy
    obtain ⟨⟨c,hc,hi⟩,_⟩ := hF y hy
    exact WallDegreeLocal.part_pos hd hx.1 (P16K.P1.g_two hd Q ε h) hc hi
  have hr := (D0.tube_pos hd ε h).le
  have hM := (growth_pos hd ε h).le
  have hN := permanents_energy hd Q ε h p x w η hw a f hf
  refine (series A k T G (fun y => A₀ (u y)) hM hr (Nat.cast_nonneg (Π₀).card)
    (D0.small_pos hd h) (growth_small hd ε h ht) hk ?_).trans ?_
  · intro j t g _
    exact slab hd Q ε h p x w η a v hx hw hs _ u F
      (fun _ hx _ hy he => hu (mem_filter.mp hx).1 (mem_filter.mp hy).1 he)
      (fun _ hy => hF _ (mem_filter.mp hy).1) j t g (fun _ hy => (mem_filter.mp hy).2)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN zero_le_two) (mul_nonneg hM hr)) (sq_nonneg _)).trans_eq ?_
    unfold Cwall
    ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
