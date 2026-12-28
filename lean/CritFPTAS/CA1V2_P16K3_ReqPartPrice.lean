import CritFPTAS.CA1V2_P16K3_ReqPartProduct
import CritFPTAS.CA1V2_P16K3_ReqParts
import CritFPTAS.CA1V2_P16K3_ReqStopPrice

/-! The sum over the actual local emitters recovers the clipped price.
A nonzero placement retains the reader support on every row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 altAgyR2 P16K.P3acx ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
  (hx : OK (plan hd Q ε h).K ε p x)
  (houter : OuterInvariant hd Q ε h p x w η a)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "β₀" => (D0.tube hd ε h)
local notation "f₀" => (canonPart L₀ p)
local notation "W₀" => (partW hd Q ε h p x w η a v H)
local notation "R₀" => (rowUsed hd Q ε h p x w η v)
local notation "V₀" => (componentCost hd Q ε h p x w η W₀)
local notation "F₀" => (price hd Q ε h p x w η a H)

include houter in
theorem componentRows_eq {c : List (Part d x.t)} (hc : c ∈ C₀)
    (hi : Function.Injective fun i : Fin c.length => f₀ (c.get i))
    (hused : ∀ e ∈ P7.ordered x c, R₀ e) :
    componentRows hd Q ε h p x w η W₀ c =
      β₀ ^ degTotal (D8.uGrade c) * Real.exp β₀ ^ D8.zGrade c *
        ‖Readers.outer L₀ p x w c η a‖ * ∏ o : P7.Occ x c, capped hd Q ε h p x w η H c o := by
  refine rows_of_split hd Q ε h p x w η a H W₀ (offPrice hd Q ε h p x w η H) ?_ ?_
  · exact fun I hI => partW_eq hd Q ε h p x w η a v H houter hc hI hused
  · exact fun o => combine_eq hd Q ε h p x w η H c hi o (hused _ (List.get_mem _ o)).1

theorem component_live (γ : Ω₀) (hγ : V₀ γ ≠ 0) :
    ∀ e ∈ P7.ordered x (c₀ γ), R₀ e := by
  intro e he
  obtain ⟨I,hI,hi⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
  have hp := part_ne hd Q ε h p x w η hγ hI
  exact partW_splive hd Q ε h p x w η a v H hp q hq

include hx houter in
theorem component_eq (γ : Ω₀) (hnd : (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup)
    (hused : ∀ e ∈ P7.ordered x (c₀ γ), R₀ e) : V₀ γ = F₀ γ :=
  cost_of_rows hd Q ε h p x w η a H γ W₀ hnd
    (componentRows_eq hd Q ε h p x w η a v H houter
      (List.get_mem C₀ γ.1) (canon_inj hd Q ε h p x w hx γ) hused)

include hx houter in
theorem component_price (γ : Ω₀) (hnd : (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup) :
    V₀ γ ≤ F₀ γ := by
  by_cases hn : V₀ γ = 0
  · rw [hn]
    exact price_nn ..
  · exact (component_eq hd Q ε h p x w η a v H hx houter γ hnd
      (component_live hd Q ε h p x w η a v H γ hn)).le

variable (α : ℝ)
local notation "D₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "B₀" => (componentCost hd Q ε h p x w η (partW hd Q ε h p x w η a v D₀))
local notation "P₀" => (price hd Q ε h p x w η a D₀)

include houter in
/-- Keep one actual, supported representative per branch. The weight can
record additional site fees or cover penalties which vary with the component. -/
theorem component_branches (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (s : Finset Ω₀)
    (hnd : ∀ γ ∈ s, (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup)
    (u : Ω₀ → ℝ) (hu : ∀ γ ∈ s, 0 ≤ u γ) :
    ∃ t ⊆ s, (∀ γ ∈ t, (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup ∧
      ∀ e ∈ P7.ordered x (c₀ γ), R₀ e) ∧
      Set.InjOn (ReqLayout.branch hd Q ε h p x w hx) (t : Set Ω₀) ∧
        (∑ γ ∈ s, u γ * B₀ γ) ≤ ∑ γ ∈ t, u γ * ReqStop.branchBound hd Q ε h p x w η a α γ := by
  let T := s.filter fun γ => B₀ γ ≠ 0
  have ht : T ⊆ s := filter_subset _ _
  have hh : ∀ γ ∈ T, ∀ e ∈ P7.ordered x (c₀ γ), R₀ e := fun γ hγ =>
    component_live hd Q ε h p x w η a v D₀ γ (mem_filter.mp hγ).2
  have hz : (∑ γ ∈ T, u γ * B₀ γ) = ∑ γ ∈ s, u γ * B₀ γ := by
    refine sum_subset ht ?_
    intro γ hγ hn
    have hzero : B₀ γ = 0 := Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hγ,hne⟩)
    rw [hzero,mul_zero]
  have he : (∑ γ ∈ T, u γ * B₀ γ) = ∑ γ ∈ T, u γ * P₀ γ := by
    refine sum_congr rfl fun γ hγ => ?_
    rw [component_eq hd Q ε h p x w η a v D₀ hx houter γ (hnd γ (ht hγ)) (hh γ hγ)]
  obtain ⟨t,hsub,hg,hi,hp⟩ :=
    ReqStop.branches_price hd Q ε h p x w η a hx α hα hw hs T u (fun γ hγ => hu γ (ht hγ))
  exact ⟨t,hsub.trans ht,fun γ hγ => ⟨hg γ hγ,hh γ (hsub hγ)⟩,hi,(hz.symm.trans he).trans_le hp⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
