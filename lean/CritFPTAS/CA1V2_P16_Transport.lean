import CritFPTAS.CA1V2_P16_Connected

/-!
# P16. B24 for the signed restricted activities

Embed the physical sites in the integer line. An issuer may pay for
positions anywhere in its assigned interval. The total squared load
uses only the exponentially tilted sum at each issuer.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Connected
open Finset SCCube
variable {n : ℕ}
local notation "I" => (Piece (Fin n))

def pos (i : Fin n) : ℤ := i.val

lemma inj : Function.Injective (pos (n := n)) := by
  intro i j h
  exact Fin.ext (Int.ofNat_inj.mp h)

def loc (C : I) := C.val.image pos

lemma loc_mem (i : Fin n) (C : I) : pos i ∈ loc C ↔ i ∈ C.val := by
  constructor
  · intro hi
    obtain ⟨a,ha,h⟩ := mem_image.mp hi
    rwa [← inj h]
  exact fun hi => mem_image_of_mem pos hi

variable (Z : Finset (Fin n) → ℂ) (δ : ℝ)

def unitPrice (C : I) := Real.exp (δ * C.val.card) * ‖coeff Z C.val‖

def signed := (∑ C : I, coeff Z C.val).re

variable (P : Piece (Fin n) → Finset ℤ) (r : Piece (Fin n) → ℤ → ℝ) (γ : ℝ)

def covers : Prop :=
  ∀ C : I, ∀ i ∈ C.val, ∃ j ∈ P C, |((pos i - j : ℤ) : ℝ)| ≤ r C j

def issuer (j : ℤ) :=
  ∑ C : I, if j ∈ P C then unitPrice Z δ C * Real.exp (γ * r C j) else 0

def issuing :=
  ∑ j ∈ univ.biUnion P, issuer Z δ P r γ j ^ 2

theorem transport (hg : 0 < γ) (hc : covers P r) :
    (system (Fin n)).Qsum δ (fun C => ‖coeff Z C.val‖) univ ≤
      b24C γ * issuing Z δ P r γ := by
  have hb := (b24 loc P r (unitPrice Z δ) γ hg
    (fun C => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun C i hi => by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact hc C a ha) (issuer Z δ P r γ) (fun _ => le_rfl)).2 (univ.image (pos (n := n)))
  rw [sum_image inj.injOn] at hb
  simp only [loc_mem] at hb
  unfold PlacementSys.Qsum PlacementSys.load
  simp only [sum_filter]
  exact hb

theorem linear_cost (hd : 0 < δ) (hg : 0 < γ) (hc : covers P r) :
    exponent Z δ ≤ signed Z + b20C δ * (b24C γ * issuing Z δ P r γ) := by
  have hb : 0 ≤ b20C δ := by unfold b20C; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (transport Z δ P r γ hg hc) hb)

end CritFPTAS.CA1V2J.P16.Connected
end
