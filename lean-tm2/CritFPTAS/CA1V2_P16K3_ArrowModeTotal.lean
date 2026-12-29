import CritFPTAS.CA1V2_P16K3_ArrowModes

/-! Summing all mode vectors and all orbit lengths after the estimate at
a fixed mode. No dependence on the size of the original menu remains. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d t m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

local notation "L₀" => (plan hd Q ε h)

variable (p : Par) (x : Instc d) (w : Word d x.t)
  (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
  (R : CanonPart d x.t → CanonPart d x.t → Prop) (v a : CanonPart d x.t → ℝ) (q : ℝ)

local notation "b₀" => (fun u => (v u * q ^ (Finset.card (sites L₀ u))) * Real.exp (a u))

theorem time_sq_of_profiles
    (hr : 1 ≤ p.R)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ z ∈ B, Parent u z → Scalar u → R u z)
    (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q)
    (hload : ∀ y, ∑ u ∈ D.filter (fun u => R u y), b₀ u ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    {η ρ Z : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hZ : 0 ≤ Z)
    {β : Type*} [DecidableEq β]
    (mode : ∀ k, Fin (k+1) → (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → β)
    (M : ∀ k, Fin (k+1) → Fin (k+1) → Finset β)
    (c : ∀ k, Fin (k+1) → Fin (k+1) → β → ℝ)
    (hcover : ∀ k ∈ range D.card, ∀ r j, ∀ u ∈ menu D (pivotAt j) (Spine G) k r,
      ∀ i, mode k r u i ∈ M k r i)
    (hc : ∀ k ∈ range D.card, ∀ r i, ∀ b ∈ M k r i, 0 ≤ c k r i b)
    (hprice : ∀ k ∈ range D.card, ∀ r i, ∑ b ∈ M k r i, c k r i b ≤ ρ)
    (hX : ∀ k ∈ range D.card, ∀ r, ∀ b ∈ Fintype.piFinset (M k r),
      ∑ j : Fin x.t,
        (∑ u ∈ (menu D (pivotAt j) (Spine G) k r).filter (fun u => mode k r u = b),
          Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, b₀ (u i)) ^ 2 ≤
            (∏ i, c k r i (b i))^2 * Z) :
    ∑ i : Fin (x.t+1), psiLoad hd Q ε h x G v q (.inl i) ^ 2 ≤
      (2 * (1 - Real.exp (-η))⁻¹)^2 * ((ρ / (1-ρ)^2)^2 * Z) := by
  refine (psiLoad_time_sq hd Q ε h p x w D G R v a q hr hG hR hv hq hload hD hη
    (pivotSum hd ε D G b₀ η) (fun _ => le_rfl)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine pivotSum_sq hd ε D G b₀ η hρ hρ1 hZ (fun k hk r => ?_)
  have hh := profiles_sq (fun j => menu D (pivotAt j) (Spine G) k r)
    (fun u => Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, b₀ (u i))
    (mode k r) (M k r) (c k r) hZ (hcover k hk r) (hc k hk r) (hprice k hk r) (hX k hk r)
  simpa only [Fintype.card_fin] using hh

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
