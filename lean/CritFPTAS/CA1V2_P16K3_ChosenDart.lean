import CritFPTAS.CA1V2_P16K3_ChosenMix
import CritFPTAS.CA1V2_P16K3_ArrowSource
import CritFPTAS.CA1V2_P16K3_DartPaid

/-!
The matrix estimate is needed only for the actual blocks of a live word.
The sources of both tables are simultaneous decorations of records at
empty permanent obstacles, including for a word with just a bare run.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX P16K2Skeptic.DartCX
open Principal Principal.Mixed

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "D₀" => (discard hd Q ε h p x)
local notation "q₀" => (D0.Dart.ratio hd ε)
local notation "Z₁" => (Mixed.selected hd Q ε h p x (retained hd Q ε h p x D₀))

theorem common_eq : commonRate hd ε h q₀ = D0.Dart.common hd ε h := by
  unfold commonRate issueRate D0.Dart.common SCCube.b20C δK
  rfl

theorem timeRate_eq_target : timeRate hd ε h q₀ = D0.Time.target hd ε h := by
  simp only [timeRate, common_eq, issueRate, D0.Time.target]

include h in
theorem ratio_gt : 1 < q₀ := by
  rw [D0.Dart.ratio, Real.one_lt_exp_iff]
  exact div_pos (D0.small_pos hd h) (by norm_num)

theorem family_sources (hr : 1 ≤ p.R) (w : W₀)
    (B : Finset (CutOptComp hd Q ε h p x w))
    (T : Finset (CanonPart d x.t))
    (hT : T ∈ Cluster.blocks Arrow.adj (Arrow.families hd Q ε h p x w B)) :
    ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed Arrow.adj (Arrow.records L₀ p c) T ∧ Cluster.Linked Arrow.adj T ∧
      ∀ I ∈ c, Arrow.EmptySource L₀ p x I := by
  have hs := Arrow.source_blocks hd Q ε h p x w hr B
  rw [Finset.forall_mem_union] at hs
  exact hs.1 T hT

theorem blocks_eq (w : W₀) : blocks hd Q ε h p x w =
    Cluster.blocks Arrow.adj (Arrow.families hd Q ε h p x w (multiOptComps hd Q ε h p x w)) := rfl

def hasSources (w : W₀) (G : Finset (Finset (CanonPart d x.t))) : Prop :=
  ∀ T ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
    Cluster.Closed Arrow.adj (Arrow.records L₀ p c) T ∧ Cluster.Linked Arrow.adj T ∧
    ∀ I ∈ c, Arrow.EmptySource L₀ p x I

theorem block_sources (hr : 1 ≤ p.R) (w : W₀) :
    hasSources hd Q ε h p x w (blocks hd Q ε h p x w) := by
  rw [blocks_eq]
  exact family_sources hd Q ε h p x hr w (multiOptComps hd Q ε h p x w)

theorem archive_sources (hr : 1 ≤ p.R) (w : W₀) (T : Finset (CanonPart d x.t))
    (hT : T ∈ Inward.archived L₀ p x w) :
    ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed Arrow.adj (Arrow.records L₀ p c) T ∧ Cluster.Linked Arrow.adj T ∧
      ∀ I ∈ c, Arrow.EmptySource L₀ p x I := by
  have hs := Arrow.source_blocks hd Q ε h p x w hr (multiOptComps hd Q ε h p x w)
  rw [Finset.forall_mem_union] at hs
  exact hs.2 T hT

include hx in
theorem dart_of_live (ht : (L₀).block.g + 1 < x.t)
    (w : W₀) (hw : x.P.live w) (η : H₀) (hy : SampleGood hd Q ε h p x η) :
    dartSq hd Q ε h p x q₀ w η ≤ commonRate hd ε h q₀ / 4 * graphZ x w := by
  rw [dartSq, common_eq]
  refine Arrow.matrix_load hd Q ε h p x w η hx.1 ht hw hy q₀
    (ratio_gt hd ε h).le (by rw [D0.Dart.ratio]) (blocks hd Q ε h p x w) ?_
    (D0.Dart.common hd ε h / 4) (D0.tube_le_dart hd ε h) (D0.tube_le_scalar hd ε h)
  exact block_sources hd Q ε h p x hx.1 w

include hx in
theorem body_dart
    (time : (L₀).block.g + 1 < x.t → x.t < x.P.S.card →
      ∀ w : W₀, Good x w → ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
      ∀ G : Finset (Finset (CanonPart d x.t)),
      (∀ T ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
        Cluster.Closed Arrow.adj (Arrow.records L₀ p c) T ∧ Cluster.Linked Arrow.adj T ∧
        ∀ I ∈ c, Arrow.EmptySource L₀ p x I) →
      timeSq hd Q ε h p x q₀ w η G ≤ timeRate hd ε h q₀ * E₀ w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
      ∀ u : U3, (∀ j, ‖u j‖ ≤ (L₀).K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ θ (ℓ : ℝ), (Z₁ w η a u z).re ≤ ℓ + χ₀ * E₀ w η a / 8 + 1/4 →
      (∀ Y : Finset (Site' x), ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
        Real.exp ((Z₁ w η a u z).re + χ₀ * E₀ w η a / 8) * Real.exp (δ₀ * Y.card)) →
      ∀ D : Witness.Sig (permBare x.P w), Copies.charge hd Q ε h p x w η a u z v θ D ≤
        2 * Real.exp (2 * ℓ + 2 * χ₀ * E₀ w η a)) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have hq := ratio_gt hd ε h
  refine body_chosen hd Q ε h p x hx q₀ hq ?_ (fun ht _ => dart_of_live hd Q ε h p x hx ht) joint
  intro ht hc w hw η hy a
  exact ⟨time ht hc w hw η hy a _ (block_sources hd Q ε h p x hx.1 w),
    time ht hc w hw η hy a _ (archive_sources hd Q ε h p x hx.1 w)⟩

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
