import CritFPTAS.CA1V2_P16K3_ArrowLoad
import CritFPTAS.CA1V2_P16K3_ArrowSpineBlock

/-! A marked time or dart load is bounded by the marked spine sum. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ}
  (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (word : Word d x.t)
  (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
  (R : CanonPart d x.t → CanonPart d x.t → Prop)
  (v a : CanonPart d x.t → ℝ) (q : ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "b₀" => (fun u => v u * q ^ (Finset.card (sites L₀ u)))

theorem psiLoad_spines
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x word c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ z ∈ B, Parent u z → Scalar u → R u z)
    (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q)
    (hload : ∀ y, ∑ u ∈ D.filter (fun u => R u y), b₀ u * Real.exp (a u) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D) (i : Site' x) :
    psiLoad hd Q ε h x G v q i ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1),
        ∑ u ∈ menu D (fun u => i ∈ extended L₀ x u) (Spine G) k r,
          ∏ j, b₀ (u j) * Real.exp (a (u j)) := by
  refine (psiLoad_le hd Q ε h x G v q hv hq i).trans ?_
  have hw (u : CanonPart d x.t) (_ : u ∈ D) : 0 ≤ b₀ u :=
    mul_nonneg (hv u) (pow_nonneg (zero_le_one.trans hq) _)
  have hsp := spine_sum (L := L₀) (p := p) (x := x) (word := word)
    D G R b₀ a (fun u => i ∈ extended L₀ x u) hG hR hw hload hD
  refine le_trans ?_ hsp
  exact (sum_congr (by ext B; simp only [mem_filter]) fun B _ => rfl).le

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
