import CritFPTAS.CA1V2_P16K3_ReqRoleTree
import CritFPTAS.CA1V2_P16K3_ReqRoleFibre
import CritFPTAS.CA1V2_P16K3_ReqRoleDiagram
import CritFPTAS.CA1V2_P16K3_ReqRoleBill

/-! Project the represented paths to their measured diagram. Membership
in an actual orbit already gives injectivity of the coordinates. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (quote hd Q ε h p x w η a v)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "ρ₀" => (ReqFine.μ hd ε h)

theorem spine_sum (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    {A : Finset (CanonComp d x.t)} (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
    {needPair : Prop} {r : Fin (k+1)} {f : Atom d x.t → Part d x.t}
    {C : Fin (k+1) → Mode.Coupon}
    {N : Finset (Fin (k+1) → Atom d x.t)} {U : Finset (D4.Inc d)}
    (hN : ∀ u ∈ N, spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) needPair k r u)
    (hR : ∀ u ∈ N, Recorded L₀ x w f C r u)
    (ha : ∀ u ∈ N, ∀ i, Eligible L₀ p x w W₀ (f (u i)) (u i) ∧
      V (u i) = Q₀ (f (u i)) (u i))
    (hU : ∀ u ∈ N, ∀ i q, (u i).row = some q → core q ∈ U)
    (μ : Fin (k+1) → ↥U → ℝ)
    (hμ : ∀ ℓ ∈ labels N U, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i)) :
    (∑ u ∈ N, value V (fun z => (P₀).σ * receiverSize z) u) ≤
      (∏ i, (C i).M.treeFee P₀ ν₀ B₀) *
        ∑ ℓ ∈ labels N U, ArrowForest.cost (diagram L₀ x w C r μ V₀) ℓ := by
  let D := N.biUnion fun u => univ.image u
  have hmenu (mark : Atom d x.t → Prop) (hmark : ∀ z, mark z) :
      N ⊆ ArrowForest.menu D mark
      (spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) needPair) k r := by
    intro u hu
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_biUnion.mpr ⟨u,hu,mem_image_of_mem u (mem_univ i)⟩),?_,hmark _,hN u hu⟩
    obtain ⟨B,_,π,_,z,hz,rfl,_⟩ := hN u hu
    exact fun _ _ he => hz.inj (Subtype.ext he)
  refine project hd Q ε h p x w η hx hw hA (hmenu (fun _ => True) (fun _ => trivial)) hR
    (fun z => V z * Real.exp ((P₀).σ * receiverSize z))
    (Mode.treeFee P₀ ν₀ B₀) ρ₀ V₀ μ ?_ hU hμ ?_
  · intro u hu i
    rw [(ha u hu i).2]
    exact mul_nonneg (quote_nn hd Q ε h p x w η a v _ _) (Real.exp_pos _).le
  · intro i S j q hS hmark hrow hm
    have he : (if (core q).1.ch = .fore then V₀ (core q) else 1) = V₀ (core q) := by
      by_cases hf : (core q).1.ch = .fore <;> simp [ReqFine.vtx,hf]
    rw [he]
    refine quote_project_fibre hd Q ε h p x w η a v hx hw hs V S f j q
      (C i).M ?_ hmark hrow hm
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hS hz)
    exact ha u hu i

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
