import CritFPTAS.CA1V2_P16K3_ReqStopHigh
import CritFPTAS.CA1V2_P16K3_ReqWordCut

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 P12.altCodex
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "M₀" => (routeMass hd Q ε h)
variable {j k l G : ℕ} (Y : Ω (plan hd Q ε h) p x)
local notation "R₀" => (spin L₀ p x w Y)
local notation "T₀" => (tilt hd ε h)
local notation "C₀" => (cost hd ε h)
variable (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "P₀" => (highPrefix hd Q ε h p x w η α)
local notation "B₀" => (prefixRate hd ε h α)

theorem high_header_weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset X) (f : X → Part d x.t) (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ y ∈ S.filter (fun y => Hdr (f y) = r), F y ≤ K) :
    (∑ y ∈ S, R₀ (f y) * (F y * P₀ (f y))) * T₀ k l G ≤ K * C₀ B₀ k l G := by
  refine weighted hd Q ε h p x w Y hr ht S f (fun y => F y * P₀ (f y))
    (fun y hy => mul_nonneg (hF y hy) (highPrefix_nn ..)) hS
    (zero_le_one.trans (prefixRate_one ..)) hK ?_
  intro z hz T hT hfit he
  refine highWeightedProfile hd Q ε h p x w η α hα hw hs T f F
    (fun y hy => hF y (hT hy)) hK j hz ?_ ?_
  · exact fun y hy => ⟨(hS y (hT hy)).stops hd Q ε h p x w hr,(hS y (hT hy)).mark,hfit y hy⟩
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  refine le_trans ?_ (hf _ (mem_image_of_mem _ (hT ha)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨hy,heq⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hT hy,he y hy a ha heq⟩
  · exact fun y hy _ => hF y (mem_filter.mp hy).1
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "L₀" => (plan hd Q ε h)
local notation "B₀" => (max 1 (D0.Link.mass hd ε h + ReqRead.Kernel.stopChange hd ε h))
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "C₀" => (coef hd ε)
variable {j k l G : ℕ} {u : ℝ}
variable (p : Par) (x : Instc d) (w : Word d x.t)
  (Y : Ω (plan hd Q ε h) p x) (η : D6.Sample (plan hd Q ε h) p x)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "P₀" => (highPrefix hd Q ε h p x w η α₀)
local notation "R₀" => (spin L₀ p x w Y)

theorem high_primary_weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hu : ν₀ ≤ u)
    (S : Finset X) (f : X → Part d x.t) (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ y ∈ S.filter (fun y => Hdr (f y) = r), F y ≤ K) :
    (∑ y ∈ S, primary hd ε h k l G * R₀ (f y) * P₀ (f y) * F y) ≤
      K * (pref hd ε u * (ν₀ * degree hd ε h u)^k * optLRate hd ε ^ l *
        Real.exp (-3*s₀*G)) := by
  have ha := high_header_weighted hd Q ε h p x w Y η α₀ hr ht
    (LinkSum.alpha_pos hd ε h) hw hs S f F hF hS hK hf
  have hnn : 0 ≤ ν₀^k * C₀^(2*k) := mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (zero_le_one.trans (coef_one hd ε h)) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_cost hd ε h hu k l G) hK)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ha hnn).trans_eq (by ring))
  rw [sum_mul,mul_sum]
  refine sum_congr rfl ?_
  intro y _
  unfold primary
  ring
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (Y : Ω (plan hd Q ε h) p x) (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "P₀" => (highPrefix hd Q ε h p x w η α₀)
local notation "R₀" => (spin L₀ p x w Y)
local notation "U₀" => (fun I => ReqRole.primary (canonPart L₀ p I))

theorem high_primary_sum {j k l G : ℕ} (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    {u : ℝ} (hu : ν₀ ≤ u)
    (S : Finset X) (f : X → Part d x.t) (hS : ∀ y ∈ S, A₀ j k l G (f y))
    (hi : Set.InjOn (fun y => U₀ (f y)) (S : Set X))
    (he : ∀ y ∈ S, ∀ v ∈ S, Hdr (f y) = Hdr (f v) → (U₀ (f y)).row = (U₀ (f v)).row) :
    (∑ y ∈ S, primary hd ε h k l G * R₀ (f y) * P₀ (f y)) ≤
      pref hd ε u * (ν₀ * degree hd ε h u)^k * optLRate hd ε ^ l *
        Real.exp (-3*s₀*G) := by
  have hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ _y ∈ S.filter (fun y => Hdr (f y) = r), (1:ℝ) ≤ 1 := by
    intro r hr'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr'
    have heq : (S.filter fun v => Hdr (f v) = Hdr (f y)) = {y} := by
      ext v
      rw [mem_singleton,mem_filter]
      refine ⟨fun ⟨hv,h⟩ => hi hv hy ?_,by rintro rfl; exact ⟨hy,rfl⟩⟩
      exact (hS v hv).primary_eq (hS y hy) h (he v hv y hy h)
    rw [heq,sum_singleton]
  simpa only [one_mul,mul_one] using high_primary_weighted hd Q ε h p x w Y η hr ht hw hs
    hu S f (fun _ => 1) (fun _ _ => zero_le_one) hS zero_le_one hf
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end
