import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.CA1V2_P16K3_TimeGeom

/-! G5 for the role diagram after summing the complete first label within
each pivot. The length of the first role is included in the decay. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SCGen D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d k : ℕ} {x : Instc d} {w : Word d x.t} {Λ : Type}
  [Fintype Λ] [DecidableEq Λ] {p : Λ → Fin x.t}
  {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}
  (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "N₀" => (Fin.last k)

/-- The rate is 95 times beta before squaring. A forecast can be the only
vertex of the diagram, so the pivot bound also covers that case. -/
theorem g5_roles (hw : (x.P.bareRun w).isSome) {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀)
    (M R T O : Fin (k+1) → ℕ)
    (hc :
      (b₀ = N₀ ∧ M N₀ = 0 ∧
        (∀ i, i < N₀ →
          Arc x w D₀ K₀ (M i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        (∀ j, ∑ z ∈ univ.filter (fun z => p z = j), J.μ N₀ z ≤ 1) ∧
        ∑ z, J.μ N₀ z * (J.A N₀ z z)^2 ≤ foreSq hd ε h * E) ∨
      ((∀ i, Arc x w D₀ K₀ (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        (∀ i, R i ≤ M i) ∧ (∀ i, T i ≤ M (J.π i)) ∧
        (∀ i < b₀, R i = M i) ∧ (∀ i, b₀ ≤ i → O (J.π i) ≤ T i) ∧
        (∀ i, b₀ ≤ i → M i ≤ R i + O i) ∧ (b₀ = N₀ → R b₀ = M b₀))) :
    ∑ j, (∑ z ∈ univ.filter (fun z => p z = j),
      J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      (geomPrice hd ε h ^ (k+1) *
        Real.exp (-(95 * D0.beta hd ε) * (∑ i,(M i:ℝ))))^2 * E := by
  have hZ := graphZ_nn hd x w
  have hU : 0 ≤ ∑ i, (M i:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [mul_pow (geomPrice hd ε h ^ (k+1))]
  rcases hc with ⟨rfl,h0,ha,hpiv,hfore⟩ | ⟨ha,hr,ht,hp,ho,hm,hl⟩
  · exact (g5_forecast hd hw hJ ℓ₀ hπ M T ha h0 hpiv hfore).trans
      (fore_bound hd ε h k hU (by linarith only [hZ,hZE]))
  · exact (g5_ring hd hw hJ ℓ₀ hπ M R T O ha hr ht hp ho hm hl).trans
      (pair_bound hd ε h k hU hZ hZE)

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
