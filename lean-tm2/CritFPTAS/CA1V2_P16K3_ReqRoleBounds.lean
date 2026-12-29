import CritFPTAS.CA1V2_P16K3_ReqRoleGeometry
import CritFPTAS.CA1V2_P16K3_ReqRoleProject

/-! Arbitrary subsets of represented labels are charged only once.
The menu is shared across all first-pivot classes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4096

variable {d m k : ℕ} {x : Instc d} {w : Word d x.t}
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
    {u : Fin (k+1) → Atom d x.t} {q : Fin (k+1) → D4.Inc d}
    {U : Finset (D4.Inc d)} {piv : ↥U → Fin x.t}
    {μ : Fin (k+1) → ↥U → ℝ} {V : D4.Inc d → ℝ}
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "R₀" => (fun i => Mode.sendLen (Mode.Coupon.M (C i)))
local notation "O₀" => (fun i => Mode.outLen (Mode.Coupon.M (C i)))
local notation "T₀" => (fun i => Socket.depth (port C r i))
local notation "N₀" => (Fin.last k)
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hw : (x.P.bareRun w).isSome)
local notation "L₀" => (plan hd Q ε h)
local notation "J₀" => (diagram L₀ x w C r μ V)
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)
include hw

theorem labels_g6
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C 0 need u (fun i => (ℓ i).val))
    (hk : 1 ≤ k) (z : ↥U) :
    ∑ ℓ ∈ S, cost ((diagram L₀ x w C 0 μ V).pin 0 z) ℓ ≤
      K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i ∈ univ.erase 0, (M₀ i:ℝ))) := by
  rcases S.eq_empty_or_nonempty with hS|⟨ℓ,hℓ⟩
  · rw [hS,sum_empty]
    exact mul_nonneg (pow_nonneg (geomPrice_pos hd ε h).le _) (Real.exp_pos _).le
  obtain ⟨u,hu⟩ := hs ℓ hℓ
  exact (labels_pin (diagram L₀ x w C 0 μ V) (diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := 0) hm hv) z S z).trans
    (diagram_g6 (C := C) (μ := μ) (V := V) (piv := piv) hd Q ε h hw hm hv hu hk z)

theorem labels_g6_full
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C 0 need u (fun i => (ℓ i).val))
    (hk : 1 ≤ k) (z : ↥U) (hz : ∀ ℓ ∈ S, ℓ 0 = z) :
    ∑ ℓ ∈ S, cost (diagram L₀ x w C 0 μ V) ℓ ≤
      μ 0 z * (K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i ∈ univ.erase 0, (M₀ i:ℝ)))) := by
  rw [labels_pin_eq (diagram L₀ x w C 0 μ V) S z hz]
  exact mul_le_mul_of_nonneg_left (labels_g6 hd Q ε h hw hm hv S hs hk z) ((hm 0).nn z)

theorem labels_g5
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hf : (C (Fin.last k)).M.ch = .fore →
      ∑ z : ↥U, μ (Fin.last k) z * (V z.val)^2 ≤ foreSq hd ε h * E)
    {X : Type*} [Fintype X] (S : X → Finset (Fin (k+1) → ↥U))
    (hs : ∀ j, ∀ ℓ ∈ S j, ∃ u, Sample L₀ x w C r need u (fun i => (ℓ i).val))
    (e : Fin x.t ↪ ℕ) (idx : X ↪ ℕ)
    (hshift : ∀ j, ∀ ℓ ∈ S j, e (piv (ℓ 0)) = idx j) :
    ∑ j, (∑ ℓ ∈ S j, cost J₀ ℓ)^2 ≤
      (K₀ ^ (k+1) * Real.exp (-(95 * β₀) * (∑ i, (M₀ i:ℝ))))^2 * E := by
  by_cases hS : ∃ j, (S j).Nonempty
  · obtain ⟨j,ℓ,hℓ⟩ := hS
    obtain ⟨u,hu⟩ := hs j ℓ hℓ
    exact (labels_shift_sq J₀ (diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := r) hm hv) (ℓ 0) S piv e idx hshift).trans
      (diagram_g5 (C := C) (μ := μ) (V := V) (piv := piv) hd Q ε h hw hm hv hZE hf hu (ℓ 0))
  have he (j) : S j = ∅ := not_nonempty_iff_eq_empty.mp fun hh => hS ⟨j,hh⟩
  have hn : 0 ≤ E := by linarith only [graphZ_nn hd x w,hZE]
  simpa only [he,sum_empty,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    using (mul_nonneg (sq_nonneg (K₀ ^ (k+1) *
      Real.exp (-(95 * β₀) * (∑ i, (M₀ i:ℝ))))) hn)

theorem labels_g10
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hf : (C (Fin.last k)).M.ch = .fore →
      ∑ z : ↥U, μ (Fin.last k) z * (V z.val)^2 ≤ foreSq hd ε h * E)
    (S : Finset (Fin (k+1) → ↥U))
    (hs : ∀ ℓ ∈ S, ∃ u, Sample L₀ x w C r True u (fun i => (ℓ i).val)) :
    ∑ ℓ ∈ S, cost J₀ ℓ ≤ g10Price hd ε h ^ (k+1) * (1+2*(∑ i, (M₀ i:ℝ)))^4 *
      Real.exp (-(64 * β₀) * (∑ i, (M₀ i:ℝ))) * E := by
  rcases S.eq_empty_or_nonempty with hS|⟨ℓ,hℓ⟩
  · rw [hS,sum_empty]
    have hn : 0 ≤ E := by linarith only [graphZ_nn hd x w,hZE]
    have hp := g10Price_pos hd ε h
    positivity
  obtain ⟨u,hu⟩ := hs ℓ hℓ
  exact (labels_all J₀ (diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := r) hm hv) (ℓ 0) S).trans
    (diagram_g10 (C := C) (μ := μ) (V := V) (piv := piv) hd Q ε h hw hm hv hZE hf hu (ℓ 0))

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
