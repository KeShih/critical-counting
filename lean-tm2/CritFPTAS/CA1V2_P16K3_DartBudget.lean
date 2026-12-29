import CritFPTAS.CA1V2_DartBase
import CritFPTAS.CA1V2_P16K3_DartBound

/-! Calibrate the projected matrix contribution from a tube bound
specified entirely before the choice of the readout. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC P7K.S2w MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "τ₀" => (D0.tube hd ε h)

theorem dartLimit_of_cap (B Ku Z : ℝ)
    (ht : τ₀ ≤ DartBase.cap d ((D0.layout hd ε).Dc + 1) (D0.small hd ε) Ku B Z) :
    B * τ₀ * aggregate hd ε Ku 0 ≤ dartLimit d ((D0.layout hd ε).Dc + 1) Z := by
  let C := B * aggregate hd ε Ku 0
  change τ₀ ≤ dartLimit d ((D0.layout hd ε).Dc + 1) Z / (1 + |C|) at ht
  refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < 1 + |C|)).mp ht)
  rw [mul_comm B, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)) (D0.tube_pos hd ε h).le

theorem psi_of_matrix_cap
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ A ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) A ∧ Cluster.Linked adj A)
    (hR : ∀ A ∈ G, ∀ u ∈ A, ∀ v ∈ A, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ A ∈ G, A ⊆ D)
    (Ku B Z E : ℝ) (hu : 0 ≤ Ku) (hB : 0 ≤ B)
    (ht : τ₀ ≤ DartBase.cap d ((D0.layout hd ε).Dc + 1) (D0.small hd ε) Ku B Z)
    (hrow : ∀ e : D4.Inc d, e.1.ch = .mat → e.2.out = .mat →
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd e), V₀ u) ≤
        B * τ₀ * rowValue hd ε Ku 0 e.1)
    (htime : (∑ i, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inl i) ^ 2) ≤ E) :
    psi hd Q ε h x G (major hd Q ε h p x w η M) q ≤ E + Z * graphZ x w := by
  rw [psi,Fintype.sum_sum_type]
  exact add_le_add htime (psiLoad_matrix_le hd Q ε h p x w η M G q D a R hw hm hq hG hR
    hload hD Ku _ Z hu (mul_nonneg hB (D0.tube_pos hd ε h).le)
    (dartLimit_of_cap hd ε h B Ku Z ht) hrow)

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
