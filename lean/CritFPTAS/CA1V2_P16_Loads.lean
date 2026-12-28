import CritFPTAS.CA1V2_P16_Fibre
import CritFPTAS.CA1V2_P16_Peel

/-!
# P16. Simultaneous loads for all permanent signatures

Take a maximum over the scaled required bills at each prescribed
free set. This is before the tie estimate. In particular it does not
count permanent subsets a second time after W9.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi Witness Copies
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permBare x.P w)
local notation "B₀" => (D0.base0 hd ε h)
local notation "K₀" => (Copies.names hd Q ε h p x w)
local notation "b₀" => (normalized hd Q ε h p x w η a u z v θ)
local notation "c₀" => (bill hd Q ε h p x w η a u z v θ)
local notation "Z₀" => (optional hd Q ε h p x w η a u z v θ)
variable (δ : ℝ)

open Classical in
def marked (J : Finset (Fin x.t)) (D : Sig P₀) : ℝ :=
  B₀ * ∑ k ∈ K₀, if Allows x.P w k J then c₀ δ D k else 0

local notation "M₀" => (marked hd Q ε h p x w η a u z v θ δ)

def joint (J : Finset (Fin x.t)) : ℝ :=
  max (if J = ∅ then 1 else 0)
    (univ.sup' ⟨empty P₀,mem_univ _⟩ (M₀ J))

local notation "F₀" => (joint hd Q ε h p x w η a u z v θ δ)
local notation "E₀" => (Connected.exponent Z₀ δ)

lemma empty_ge : 1 ≤ F₀ ∅ := by
  rw [joint,if_pos rfl]
  exact le_max_left _ _

lemma joint_nn (J : Finset (Fin x.t)) : 0 ≤ F₀ J := by
  unfold joint
  exact le_max_of_le_left (by split <;> norm_num)

lemma dominates (hx : OK (L₀).K ε p x) (hw : x.P.live w) (hδ : 0 < δ)
    (D : Sig P₀) (J : Finset (Fin x.t)) :
    Copies.mass x.P w K₀ (b₀ D) J ≤ Real.exp E₀ / B₀ * F₀ J := by
  classical
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hJ : M₀ J D ≤ F₀ J :=
    le_max_of_le_right (le_sup' (M₀ J) (mem_univ D))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (by positivity))
  rw [Fibre.marked,← mul_assoc,div_mul_cancel₀ _ hB.ne',Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  unfold Copies.contribution
  by_cases hk : Allows x.P w k J
  · rw [if_pos hk,if_pos hk]
    exact signed_bound hd Q ε h p x w η a u z v θ hx hw hδ D k
  rw [if_neg hk,if_neg hk,mul_zero]

/-- B20 controls the signed term. Only its real linear sum, its
sum of squared loads, and the logarithm of the residual mass remain
in the first inequality. The second sum has no optional weight. -/
def Loads (l loss : ℝ) : Prop :=
  E₀ + Real.log (F₀ ∅) ≤ l + loss / 2 + Real.log B₀ ∧
  (∑ j, Copies.weight (Incident.charge F₀) j ^ 2) ≤ loss

theorem budget (hx : OK (L₀).K ε p x) (hw : x.P.live w) (hδ : 0 < δ)
    {l loss : ℝ} (hl : Loads hd Q ε h p x w η a u z v θ δ l loss) (D : Sig P₀) :
    Copies.Budget x.P w K₀ (b₀ D) l loss := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hF := zero_lt_one.trans_le (empty_ge hd Q ε h p x w η a u z v θ δ)
  refine ⟨fun J => Real.exp E₀ / B₀ * F₀ J, Incident.charge F₀,
    dominates hd Q ε h p x w η a u z v θ δ hx hw hδ D,
    Incident.nonneg F₀, Incident.scaled F₀ hF _ (by positivity),?_,hl.2⟩
  have he := Real.exp_le_exp.mpr hl.1
  rwa [Real.exp_add,Real.exp_log hF,Real.exp_add _ (Real.log B₀),Real.exp_log hB,
    ← div_le_iff₀ hB,mul_div_right_comm] at he

end CritFPTAS.CA1V2J.P16.Fibre
end
