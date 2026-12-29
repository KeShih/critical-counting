import CritFPTAS.CA1V2_P16K3_ReqRolePair
import CritFPTAS.CA1V2_P16K3_ReqRoleOverlap
import CritFPTAS.CA1V2_P16K3_TrimLayer

/-! Single arrow components suffice for the time and first-moment prices. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Principal.Mixed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (A : Finset (CanonComp d x.t)) (ha : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
  (c : Atom d x.t → ℝ) (hc : ∀ u, 0 ≤ c u)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "Γ₀" => (CanonComp d x.t)
local notation "B₀" => (Cluster.blocks adj (Finset.image encode A))

def solo {d t : ℕ} (γ : CanonComp d t) := Cluster.simple adj wall (encode γ)
def cost {d t : ℕ} (v : Atom d t → ℝ) (γ : CanonComp d t) := Cluster.wt v (encode γ)
local notation "D₀" => (Finset.filter solo A)
local notation "C₀" => (cost c)
local notation "f₀" => (f L₀)

include hx hw ha hc

theorem solo_time {q : ℝ} (hq : 1 ≤ q) (i : Fin (x.t+1)) :
    (∑ γ ∈ D₀ with i ∈ Chosen.time L₀ γ, C₀ γ) ≤
      Cluster.layer c f₀ B₀ q (fun B => ¬ wall B) i := by
  let T := (D₀).filter fun γ => i ∈ Chosen.time L₀ γ
  have ht : T ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have hi : Set.InjOn encode (A : Set Γ₀) :=
    fun _ h₁ _ h₂ => injective hd Q ε h p x w η hx hw (ha _ h₁) (ha _ h₂)
  refine le_trans (Cluster.inject_raised c f₀ adj q hc hq A encode hi T ht
    (fun γ hγ => (show solo γ from (mem_filter.mp (mem_filter.mp hγ).1).2).1)
    (fun B => ¬wall B ∧ i ∈ B.biUnion f₀) ?_) (le_of_eq ?_)
  · intro γ hγ
    refine ⟨(show solo γ from (mem_filter.mp (mem_filter.mp hγ).1).2).2,?_⟩
    rw [site_time hd Q ε h p x w η hx hw (ha γ (ht hγ))]
    exact (mem_filter.mp hγ).2
  · unfold Cluster.layer
    exact sum_congr (by ext; simp) (fun _ _ => rfl)

theorem solo_pair {q : ℝ} (hq : 1 ≤ q) :
    (∑ γ ∈ D₀ with Trim.main γ ∧ compSingles x w γ = ∅, C₀ γ) ≤
      ∑ B ∈ B₀ with (¬ wall B ∧ pair B), Cluster.raised c f₀ q B := by
  let T := (D₀).filter fun γ => Trim.main γ ∧ compSingles x w γ = ∅
  have ht : T ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have hi : Set.InjOn encode (A : Set Γ₀) :=
    fun _ h₁ _ h₂ => injective hd Q ε h p x w η hx hw (ha _ h₁) (ha _ h₂)
  refine Cluster.inject_raised c f₀ adj q hc hq A encode hi T ht
    (fun γ hγ => (show solo γ from (mem_filter.mp (mem_filter.mp hγ).1).2).1)
    (fun B => ¬wall B ∧ pair B) ?_
  intro γ hγ
  have hs := (show solo γ from (mem_filter.mp (mem_filter.mp hγ).1).2).2
  have hg := ha γ (ht hγ)
  have hy := (mem_filter.mp hγ).2
  exact ⟨hs, (wall_or_pair hd Q ε h p x w η hx hw γ
    (ReqSelf.all hd Q ε h p x w η hg) hg hy.1 hy.2).resolve_left hs⟩

local notation "X₁" => (fun σ => Cluster.layer c f₀ B₀ (Real.exp σ) (fun B => ¬ wall B))
local notation "Y₁" => (fun σ => Cluster.layer c f₀ B₀ (Real.exp σ) wall)

theorem grouped_cost (σ X Y b : ℝ) (hs : 0 < σ)
    (hx' : (∑ i, X₁ σ i ^ 2) ≤ X)
    (hy : (∑ B ∈ B₀ with wall B, Cluster.raised c f₀ (Real.exp (2*σ)) B) ≤ Y)
    (hcost : let t := Real.exp σ - 1
      (4 + 2*t^2) * (X / t^2 + Y / σ / t) + Y ≤ b / 64)
    (hpair : (∑ B ∈ B₀ with ¬ wall B ∧ pair B, Cluster.raised c f₀ (Real.exp σ) B) ≤ b / 8)
    (hX : X ≤ b / 2) :
    ∃ K : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ K i) ∧
      (∑ i, K i) + (∑ γ ∈ A with ¬ solo γ, Chosen.discount L₀ K C₀ γ) ≤ b / 64 ∧
      (∑ γ ∈ D₀ with Trim.main γ ∧ compSingles x w γ = ∅, C₀ γ) ≤ b / 8 ∧
      (∑ i, (∑ γ ∈ D₀ with i ∈ Chosen.time L₀ γ, C₀ γ) ^ 2) ≤ b / 2 := by
  have hq := Real.one_lt_exp_iff.mpr hs
  obtain ⟨K,hK,hcst⟩ := discounted hd Q ε h p x w η hx hw A ha wall c hc (Real.exp σ) hq
    (X₁ σ) (Y₁ σ) (Cluster.layer_nn c f₀ B₀ _ hc hq.le wall)
    (fun i => (Cluster.split_load c f₀ adj (A.image encode) (Real.exp σ) wall i).le)
  refine ⟨K,hK,hcst.trans ?_,(solo_pair hd Q ε h p x w η hx hw A ha c hc hq.le).trans hpair,?_⟩
  · exact (Cluster.layer_account c f₀ B₀ wall hc hs X Y hx' hy).trans hcost
  · refine le_trans (sum_le_sum fun i _ => ?_) (hx'.trans hX)
    exact pow_le_pow_left₀ (sum_nonneg fun γ _ => Cluster.wt_nonneg c hc _)
      (solo_time hd Q ε h p x w η hx hw A ha c hc hq.le i) _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
