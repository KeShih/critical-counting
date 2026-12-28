import CritFPTAS.CA1V2_P16K3_TimeRingG10
import CritFPTAS.CA1V2_P16K3_TimeForeG10
import CritFPTAS.CA1V2_P16K3_TimeG10Price

/-! First moment of the ordered role diagram selected at an ordinary pair. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SCGen D0.Time ConcreteCA1.L
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 4096

variable {d k : ℕ} {x : Instc d} {w : Word d x.t} {Λ : Type}
  [Fintype Λ] [DecidableEq Λ] {p : Λ → Fin x.t}
  {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}
  (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "N₀" => (Fin.last k)

/-- Only an initial edge directly entering the cycle needs the G9 inequality.
A paired start on the cycle forces its length to be at least three. -/
theorem g10_roles (hw : (x.P.bareRun w).isSome) {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀)
    (M R T O : Fin (k+1) → ℕ) (hcycle : b₀ = 0 → 2 ≤ k)
    (hc :
      (b₀ = N₀ ∧ M N₀ = 0 ∧
        (∀ i, i < N₀ →
          Arc x w D₀ K₀ (M i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        T ⟨k-1,by omega⟩ ≤ ∑ i, M i ∧
        ∑ z, J.μ N₀ z * (J.A N₀ z z)^2 ≤ foreSq hd ε h * E) ∨
      ((∀ i, Arc x w D₀ K₀ (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        (∀ i, R i ≤ M i) ∧ (∀ i, T i ≤ M (J.π i)) ∧
        (∀ i < b₀, R i = M i) ∧ (∀ i, b₀ ≤ i → O (J.π i) ≤ T i) ∧
        (∀ i, b₀ ≤ i → M i ≤ R i + O i) ∧ (b₀ = N₀ → R b₀ = M b₀) ∧
        (0 < b₀ → J.π 0 = b₀ →
          T 0 ≤ (D0.layout hd ε).S9 * (M 0 + (D0.layout hd ε).K9)))) :
    J.massOn ℓ₀ univ ≤ g10Price hd ε h ^ (k+1) * (1+2*(∑ i,(M i:ℝ)))^4 *
      Real.exp (-(64 * D0.beta hd ε) * (∑ i,(M i:ℝ))) * E := by
  have hZ := graphZ_nn hd x w
  have hU : 0 ≤ ∑ i, (M i:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases hc with ⟨rfl,h0,ha,ht,hfore⟩ | ⟨ha,hr,ht,hp,ho,hm,hl,h9⟩
  · have hk : 1 ≤ k := by
      by_contra! hz
      have h0' : Fin.last k = 0 := Fin.ext (by simp; omega)
      have hk' := hcycle h0'
      omega
    exact g10_fore_bound hd ε h k hU hZ hZE (g10_forecast hd hw hJ ℓ₀ hπ hk M T ha h0 ht hfore)
  · have hs : 0 < D0.slope hd ε :=
      Nat.ceil_pos.mpr (one_div_pos.mpr (paramOK_T hd (D0.early_pos hd h)).1)
    have hs' : (1:ℝ) ≤ D0.slope hd ε := by exact_mod_cast hs
    have hExt : (d:ℝ) + 1 ≤ K₀ := by
      have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have h2 : (1:ℝ) ≤ (d:ℝ) + 1 := by linarith
      unfold extPrice
      exact (le_self_pow₀ h2 (show (3:ℕ) ≠ 0 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    apply g10_ring_bound hd ε h k hU hZ hZE
    refine g10_ring hd hw hJ ℓ₀ hπ M R T O (D0.slope hd ε) (D0.layout hd ε).K9
      hs' (Nat.cast_nonneg _) hExt hcycle ha hr ht hp ho hm hl ?_
    rintro i hi hπi rfl
    have hh := h9 hi hπi
    rw [layout_slope] at hh
    exact_mod_cast hh

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
