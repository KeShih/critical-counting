import CritFPTAS.CA1V2_P16K3_InwardExternal
import CritFPTAS.CA1V2_P16K3_InwardTable

/-! After cancellation only terms that reach a permanent mark need a
first-power estimate. Use the time-site squares for these terms. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16
open Classical altAgy altAgy.W2 P16K P16K.P3acx P16K.V2CX Multi.B22
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (F : List (Part d x.t) → Prop)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

def selected (w : W₀) : Finset (CutOptComp hd Q ε h p x w) :=
  (Multi.cleanSet hd Q ε h p x w).filter (fun c => F c.1.1.2)

local notation "C₁" => (selected hd Q ε h p x F)
local notation "B₁" => (internal hd Q ε h p x F)

private theorem stable {t : ℕ} (P : Finset ℕ) {c : List (Part d t)}
    (hc : Hits ∅ c) : Hits P c := by
  intro I hi q hq g b he
  obtain ⟨hb,hm⟩ := hc I hi q hq g b he
  rw [P7.Stretch.allMarks,empty_union] at hm
  exact ⟨hb,mem_union_right _ hm⟩

theorem signed_eq (hF : ByArrow F) (w : W₀) (η : H₀) (a : A₀) (u : U3) (z : ℂ) :
    Principal.Mixed.residual hd Q ε h p x C₁ w η a u z =
      Principal.Mixed.residual hd Q ε h p x B₁ w η a u z +
        ∑ c ∈ ((C₁ w).filter (fun c => Hits (permanents x.P w) c.1.1.2)).filter
          (fun c => ¬ Hits ∅ c.1.1.2),
            cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) c := by
  let D := (C₁ w).filter fun c => Hits (permanents x.P w) c.1.1.2
  let R := fun c : CutOptComp hd Q ε h p x w => Hits ∅ c.1.1.2
  let G := Issue.grades hd Q ε h p x w
  let Z := fun u z => cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t)
  have hj (j : A3 × ℕ) :
      (∑ c ∈ (C₁ w).filter (fun c => G c = j), Z 1 1 c) =
        ∑ c ∈ D.filter (fun c => G c = j), Z 1 1 c := by
    have he := Multi.B22.clean_sum hd Q ε h p x w η a F hF j
    conv_rhs =>
      unfold D
      rw [Finset.filter_comm]
    exact he
  have heq : (∑ c ∈ C₁ w, Z u z c) = ∑ c ∈ D, Z u z c := by
    refine Eq.trans ?_ ((Issue.regroup (C₁ w) D G G (Z 1 1) (Z 1 1) hj
      (fun j => mon j.1 u * z ^ j.2)).trans ?_)
    · exact sum_congr rfl fun c _ => component_factor hd Q ε h p x w c η a u z 0 (firstOrder Q x.t)
    · exact sum_congr rfl fun c _ => (component_factor hd Q ε h p x w c η a u z 0 (firstOrder Q x.t)).symm
  have inside : D.filter R = B₁ w := by
    ext c
    constructor
    · intro hc
      obtain ⟨hd,hi⟩ := mem_filter.mp hc
      obtain ⟨he,_⟩ := mem_filter.mp hd
      obtain ⟨h0,h1⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h0,h1,hi⟩
    · intro hc
      obtain ⟨h0,h1,hi⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h0,h1⟩,stable _ hi⟩,hi⟩
  have hsum := sum_filter_add_sum_filter_not D R (Z u z)
  rw [inside] at hsum
  exact heq.trans hsum.symm

variable (f : Predict.Units hd Q ε h p x)
local notation "E₀" => (scoreEOf hd Q ε h p x f)

def square (w : W₀) (η : H₀) (a : A₀) : ℝ :=
  (V2CX.Markers.sys (V2CX.sites hd Q ε h p x w)
    (V2CX.occupied hd Q ε h p x w)).Qsum (δK hd ε h)
      (atRadius hd Q ε h p x w η a) (C₁ w)

/-- Price the actual endpoints and the empty table separately. -/
theorem residual (hx : OK (L₀).K ε p x) (hF : ByArrow F)
    (hf : Predict.Nonneg hd Q ε h p x f)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (η : H₀) (a : A₀)
    (ht : ∀ w : W₀, Good x w → (∑ i : Fin (x.t+1),
      load hd Q ε h p x F w η a i.val ^ 2) ≤ issueRate hd ε h * E₀ w η a)
    (hs : ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      square hd Q ε h p x F w η a ≤ issueRate hd ε h * E₀ w η a) :
    Principal.Mixed.ResidualAt hd Q ε h p x f C₁ u z η a := by
  refine Principal.Mixed.residual_of_gap hd Q ε h p x f C₁ hf u z η a _
    (expansion hd Q ε h p x F f hx hF u hu z hz η a ht) ?_
  intro w hw hm
  rw [signed_eq hd Q ε h p x F hF,Complex.add_re]
  refine add_le_add le_rfl ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_sum_le _ _).trans ?_)))
  exact (sum_le_sum (fun c _ => atRadius_le hd Q ε h p x w η a u hu z hz 0 (firstOrder Q x.t) c)).trans
    (external_sum hd Q ε h p x f w η a hf hw F (hs w hw hm))

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
