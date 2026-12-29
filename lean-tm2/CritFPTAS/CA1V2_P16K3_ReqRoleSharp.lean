import CritFPTAS.CA1V2_P16K3_ReqRoleBranch
import CritFPTAS.CA1V2_P16K3_ReqRoleMax

/-! Keep the marked estimate at full precision for the cost of the selected
stop. The weaker target for all solitary components follows from it. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Principal.Mixed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem stop_factor {a E : ℝ} (ha : 0 < a) (he : 0 ≤ E) (C U ν : ℝ) :
    (4 * (C * U * Real.sqrt ν))^2 * E =
      (a * (4 * C * U / a * Real.sqrt ν * Real.sqrt E))^2 := by
  have h : a * (4 * C * U / a * Real.sqrt ν * Real.sqrt E) =
      4 * (C * U * Real.sqrt ν) * Real.sqrt E := by
    rw [← mul_assoc,← mul_assoc,mul_comm a,div_mul_cancel₀ _ ha.ne']
    ring
  rw [h,mul_pow _ (Real.sqrt E),Real.sq_sqrt he]

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (A : Finset (CanonComp d x.t)) (ha : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
  (v a : Atom d x.t → ℝ) (σ : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (Cluster.blocks adj (A.image encode))
local notation "C₀" => (removeTilt L₀ σ v)
local notation "F₀" => (cost C₀)

theorem cost_nn {d t : ℕ} {c : Atom d t → ℝ} (hc : ∀ u, 0 ≤ c u)
    (γ : CanonComp d t) : 0 ≤ cost c γ :=
  prod_nonneg fun u _ => hc u

include hx hw ha in
theorem sharp (hv : ∀ u, 0 ≤ v u) (hs : 0 < σ) (hload : incoming G₀ v a)
    {X : ℝ} (hsite : (∑ i, tally G₀ v a (fun u => i ∈ g L₀ u) False ^ 2) ≤ X) :
    (∑ i, (∑ γ ∈ A.filter solo with i ∈ Chosen.time L₀ γ, F₀ γ) ^ 2) ≤ X := by
  have hc := removeTilt_nn L₀ σ hv
  have ht := (branch_bounds hd Q ε h p x w η hx hw A ha C₀ v a σ hc hv hs
    (fun u _ => (removeTilt_eq L₀ σ v u).le) hload).1
  refine le_trans (sum_le_sum fun i _ => ?_) hsite
  have hi := solo_time hd Q ε h p x w η hx hw A ha C₀ hc (Real.one_le_exp hs.le) i
  exact pow_le_pow_left₀ (sum_nonneg fun γ _ => cost_nn hc γ) (hi.trans (ht i)) _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
