import CritFPTAS.CA1V2_P16K3_ReqDarkPick
import CritFPTAS.CA1V2_P16K3_ReqLand
import CritFPTAS.CA1V2_P16K3_ReqFrontTime
import CritFPTAS.CA1V2_P16K3_ReqRoleCost
import CritFPTAS.CA1V2_P16K3_ReqStopHigh

/-! Charging a dark component with a selected stop. The column estimate
applies to one actual stop, and all terminal rows retain their ordinary
prices. The location of that stop is in the component footprint. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "P₀" => (selfPaid hd Q ε h p x w η a v H₀ G)
local notation "U₀" => (CanonPart d x.t)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α G)
variable {γ : CanonComp d x.t} {z : Pick d x.t}
local notation "O₀" => (baseOuter hd Q ε h p x w η a)
local notation "R₀" => (ReqStop.highPrefix hd Q ε h p x w η α)
local notation "T₀" => (terminalProduct hd Q ε h p x w η α ∅ none)
local notation "B₀" => (tilt hd Q ε h x)
local notation "C₁" => (plain hd Q ε h p x w η a α)
local notation "O₁" => (others hd Q ε h p x w η a α)
local notation "SC₀" => (stopCoeff hd Q ε h p x w η a α)
local notation "M₀" => (ReqStop.stopMasked hd Q ε h p x w η α G)
local notation "K₁" => (ReqRead.Kernel.stopChange hd ε h)
local notation "A₁" => (ReqRole.Atom d x.t)

theorem primary_inj (hz : OK₀ γ z) :
    Set.InjOn ReqRole.primary (γ.image Prod.fst : Set U₀) := by
  obtain ⟨c,hc,hI⟩ := hz.placed
  have hv : D4.valid L₀ x w c := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem (hI z.owner hz.mem))).2
  intro u hu r hr he
  have hm : (z.part u).recd.base.tmark = (z.part r).recd.base.tmark := by
    change (ReqRole.primary (F₀ (z.part u))).mark = (ReqRole.primary (F₀ (z.part r))).mark
    rw [hz.canon u hu,hz.canon r hr,he]
  exact (hz.canon u hu).symm.trans
    ((congrArg F₀ (ReqLand.owner_unique hv (hI u hu) (hI r hr) hm)).trans (hz.canon r hr))

theorem cost_primary (hz : OK₀ γ z) (C : A₁ → ℝ) :
    ReqRole.cost C γ = ∏ u ∈ γ.image Prod.fst, C (ReqRole.primary u) := by
  change (∏ b ∈ ReqRole.encode γ, C b) = _
  rw [primary_image hd Q ε h p x w η a v α G hz,
    prod_image (primary_inj hd Q ε h p x w η a v α G hz)]

include hx in
theorem plain_high (hz : OK₀ γ z) {u : U₀} (hu : u ∈ γ.image Prod.fst) :
    B₀ u * C₁ (z.part u) ≤ B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) := by
  have hp := prefix_ok hd Q ε h p x w η a v α G hx hz hu
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ReqStop.prefixPrice_le_high hd Q ε h p x w η α (z.part u) hp)
      (baseOuter_nn ..)) (terminalProduct_nn ..)) (Real.exp_pos _).le

include hx in
theorem others_high (hz : OK₀ γ z) :
    O₁ γ z ≤ ∏ u ∈ (γ.image Prod.fst).erase z.owner,
      B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) := by
  unfold others
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (plain_nn ..)) ?_
  exact fun u hu => plain_high hd Q ε h p x w η a v α G hx hz (mem_erase.mp hu).2

include hx in
theorem others_cost (hz : OK₀ γ z) (C : A₁ → ℝ)
    (hC : ∀ u ∈ (γ.image Prod.fst).erase z.owner,
      B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) ≤ C (ReqRole.primary u)) :
    O₁ γ z ≤ ∏ u ∈ (γ.image Prod.fst).erase z.owner, C (ReqRole.primary u) := by
  refine (others_high hd Q ε h p x w η a v α G hx hz).trans ?_
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (mul_nonneg (baseOuter_nn ..) (ReqStop.highPrefix_nn ..)) (terminalProduct_nn ..))) hC

include hx in
theorem stopCoeff_high (hz : OK₀ γ z) (C : A₁ → ℝ)
    (hC : ∀ u ∈ γ.image Prod.fst,
      B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) ≤ C (ReqRole.primary u)) :
    SC₀ γ z * R₀ z.home ≤ ReqRole.cost C γ := by
  have ho := others_cost hd Q ε h p x w η a v α G hx hz C
    (fun u hu => hC u (mem_erase.mp hu).2)
  rw [cost_primary hd Q ε h p x w η a v α G hz C, ← prod_erase_mul _ _ hz.mem]
  calc
    _ = O₁ γ z * (B₀ z.owner * (O₀ z.home * R₀ z.home * T₀ z.home)) := by
      unfold stopCoeff
      ac_rfl
    _ ≤ _ := mul_le_mul ho (hC z.owner hz.mem)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (mul_nonneg (baseOuter_nn ..) (ReqStop.highPrefix_nn ..)) (terminalProduct_nn ..)))
      ((others_nn ..).trans ho)

include hx in
theorem paid_stop_cost (hz : OK₀ γ z) (hj : z.stop ≠ none)
    {V : ℕ → ℝ} (hV : ReqRead.Kernel.StopColumn hd Q ε h p x w η G V) (C : A₁ → ℝ)
    (hC : ∀ u ∈ γ.image Prod.fst,
      B₀ u * (O₀ (z.part u) * R₀ (z.part u) * T₀ (z.part u)) ≤ C (ReqRole.primary u)) :
    ∃ i ∈ Chosen.time L₀ γ, K₁ * P₀ γ ≤ V i.val * ReqRole.cost C γ := by
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨hrow,hsel⟩ := hz.marked j hj
  have hmem : F₀ z.home ∈ γ.image Prod.fst := by
    change F₀ (z.part z.owner) ∈ _
    rw [hz.canon z.owner hz.mem]
    exact hz.mem
  obtain ⟨i,hi,he⟩ := ReqLayout.front_time hd Q ε h p x w η hx.1 hz.self hmem
    (List.mem_of_getElem? hrow)
  refine ⟨i,hi,?_⟩
  rw [he]
  have hs := ReqStop.stopHigh hd Q ε h p x w η α G j z.row.1.pos hV z.home
    (prefix_ok hd Q ε h p x w η a v α G hx hz hz.mem) hsel
  calc
    _ ≤ K₁ * (SC₀ γ z * M₀ j z.home) := mul_le_mul_of_nonneg_left
      (paid_stop hd Q ε h p x w η a v α G hx hz hj) (stopChange_nn ..)
    _ = SC₀ γ z * (M₀ j z.home * K₁) := by ac_rfl
    _ ≤ SC₀ γ z * (V z.row.1.pos * R₀ z.home) :=
      mul_le_mul_of_nonneg_left hs (stopCoeff_nn ..)
    _ = V z.row.1.pos * (SC₀ γ z * R₀ z.home) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (stopCoeff_high hd Q ε h p x w η a v α G hx hz C hC) (hV.1 _)


end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
