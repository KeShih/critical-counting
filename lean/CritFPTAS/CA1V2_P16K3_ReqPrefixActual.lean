import CritFPTAS.CA1V2_P16K3_ReqPrefix

/-! The common prefix bound on actual placements. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx SC.Words D4 altAgyR2 ReqRead.Kernel
open AH.N.RD8S (slotL)
open LinkForm (stopRow spans)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "s₀" => (D0.small hd ε)
local notation "θ₀" => (Stop.price hd ε)
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "B₀" => (prefixRate hd ε h α)
local notation "V₀" => (prefixFee hd Q ε h p x w η α)
local notation "P₀" => (prefixPrice hd Q ε h p x w η α)
local notation "O₀" => (prefixOK hd Q ε h x w)

theorem prefixOK_of_placed (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L₀ p x w) {I : Part d x.t} (hi : I ∈ c) : O₀ I := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,hco⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp hpl
  obtain ⟨bs,hbs,hlo⟩ := P21.Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w) hidx hsp
  have hOK := (ReqLayout.final_blocks hd hr (P1.g_two hd Q ε h) (w := w)
    (P21.Slice.final_mem hidx) hbs).1
  refine prefixOK_of_mem hd Q ε h p x w (hco.resolve_left (List.ne_nil_of_mem hi)).1 hi ?_
  have hm : I.hist ∈ c'.map Part.hist := List.mem_map_of_mem hi
  rw [hlo] at hm
  obtain ⟨b,hb,hist⟩ := List.mem_map.mp hm
  rw [← hist,ReqLayout.sorted,ReqLayout.pivots,P7K.S3w.restrict_stretch,P7K.S3w.restrict_terminal]
  exact P7K.S4c.strPiv_sorted (hOK b hb)

variable {X : Type*}

/-- Group by the ordered prefix of stops, bounding residual choices
on each fibre before paying for the prefix. -/
theorem prefixWeightedProfile (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    {K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z)
    (hf : ∀ t ∈ S.image (fun y => ReqLayout.front (f y)),
      (∑ y ∈ S.filter (fun y => ReqLayout.front (f y) = t), F y) ≤ K) :
    (∑ y ∈ S, F y * P₀ (f y)) ≤
      K * (B₀ ^ k * Real.exp (-4 * s₀ * G)) := by
  let r := fun y => ReqLayout.front (f y)
  let T := S.image r
  let W := fun y => P₀ (f y)
  rcases S.eq_empty_or_nonempty with he | ⟨y₀,hy₀⟩
  · rw [he,sum_empty]
    exact mul_nonneg hK (mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _)
      (Real.exp_pos _).le)
  have hex (l : List (D4.Inc d)) :
      ∃ y ∈ S, l ∈ T → r y = l ∧ ∀ z ∈ S.filter (fun z => r z = l), W z ≤ W y := by
    by_cases hl : l ∈ T
    · obtain ⟨z,hz,hzl⟩ := mem_image.mp hl
      obtain ⟨y,hy,he⟩ := exists_max_image (S.filter fun z => r z = l) W
        ⟨z,mem_filter.mpr ⟨hz,hzl⟩⟩
      exact ⟨y,(mem_filter.mp hy).1,fun _ => ⟨(mem_filter.mp hy).2,he⟩⟩
    · exact ⟨y₀,hy₀,fun h => (hl h).elim⟩
  choose R hR hR' using hex
  have hi : Set.InjOn (fun l => r (R l)) (T : Set (List (D4.Inc d))) := by
    intro l hl k hk e
    exact (hR' l hl).1.symm.trans (e.trans (hR' k hk).1)
  have hsum := prefixProfile hd Q ε h p x w η α hα hw hs T (fun l => f (R l)) hi
    j hz (fun l _ => hS _ (hR l))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hK)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := r)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  refine sum_le_sum fun l hl => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf l hl) (prefixPrice_nn ..))
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    ((hR' l hl).2 y hy) (hF y (mem_filter.mp hy).1)
end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
