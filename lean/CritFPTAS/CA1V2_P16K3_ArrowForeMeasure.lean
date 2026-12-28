import CritFPTAS.CA1V2_P16K3_ArrowForeBound
import CritFPTAS.CA1V2_P16K3_ArrowForeMoment

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx NormCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "D₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "s₀" => (D0.small hd ε)
local notation "δ₀" => (δK hd ε h)
local notation "Z₀" => (corrected hd Q ε h p x w η)
local notation "V₀" => (V hd Q ε h p x w η)
local notation "Λ₀" => (Subtype (fun l => l ∈ labelMenu L₀ x w))
local notation "f₀" => (f hd Q ε h p x w η)
local notation "E₀" => (scoreEOf hd Q ε h p x
  (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) w η a)

/-- Normalization at a pivot uses the whole directional menu. Passing to the
support of a diagram can only decrease its mass. -/
def μ (S : Finset Λ₀) (l : Λ₀) : ℝ := if l ∈ S then f₀ l / V₀ l.val.1 else 0
local notation "μ₀" => (μ hd Q ε h p x w η)

theorem μ_nonneg (S : Finset Λ₀) (l : Λ₀) : 0 ≤ μ₀ S l := by
  unfold μ
  split
  · exact div_nonneg (f_nn hd Q ε h p x w η l) (V_nn hd Q ε h p x w η _)
  · exact le_rfl

theorem f_le (l : Λ₀) : f₀ l ≤ V₀ l.val.1 := by
  refine le_trans ?_ (mass hd Q ε h p x w η l.val.1)
  exact single_le_sum (fun k _ => f_nn hd Q ε h p x w η k)
    (mem_filter.mpr ⟨mem_univ l,rfl⟩)

theorem μ_apply (S : Finset Λ₀) (l : Λ₀) (hl : l ∈ S) :
    μ₀ S l * V₀ l.val.1 = f₀ l := by
  rw [μ, if_pos hl]
  by_cases hv : V₀ l.val.1 = 0
  · have hf := (f_le hd Q ε h p x w η l).trans_eq hv
    rw [hv, mul_zero]
    exact le_antisymm (f_nn hd Q ε h p x w η l) hf
  · exact div_mul_cancel₀ _ hv

theorem μ_pos (S : Finset Λ₀) (l : Λ₀) (hl : l ∈ S) (hf : 0 < f₀ l) :
    0 < μ₀ S l := by
  rw [μ, if_pos hl]
  exact div_pos hf (hf.trans_le (f_le hd Q ε h p x w η l))

theorem μ_mass (S : Finset Λ₀) (j : Fin x.t) :
    ∑ l ∈ univ.filter (fun l : Λ₀ => l.val.1 = j), μ₀ S l ≤ 1 := by
  refine le_trans ?_ (div_le_one_of_le₀ (mass hd Q ε h p x w η j) (V_nn hd Q ε h p x w η j))
  rw [Finset.sum_div]
  refine sum_le_sum fun l hl => ?_
  rw [μ, (mem_filter.mp hl).2]
  split
  · exact le_rfl
  · exact div_nonneg (f_nn hd Q ε h p x w η _) (V_nn hd Q ε h p x w η _)

theorem μ_moment (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (S : Finset Λ₀) :
    ∑ l, μ₀ S l * V₀ l.val.1 ^ 2 ≤ D0.Time.foreSq hd ε h * E₀ := by
  refine le_trans ?_ (moment hd Q ε h p x w η a ht hw)
  rw [← sum_fiberwise _ (fun l : Λ₀ => l.val.1)]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) (μ_mass hd Q ε h p x w η S j))
  rw [Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2])

end CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
