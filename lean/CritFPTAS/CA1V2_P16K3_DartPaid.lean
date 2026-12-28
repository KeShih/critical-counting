import CritFPTAS.CA1V2_P16K3_DartBudget
import CritFPTAS.CA1V2_P16K3_DartEarly
import CritFPTAS.CA1V2_P16K3_ArrowScalarLoad

/-! Matrix marks of optional blocks. The two tube bounds pay the
matrix cycles and the scalar trees feeding their vertices. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P21 MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "K₀" => (frontMass hd ε h)
local notation "B₀" => (profilePrice hd ε h K₀)
local notation "A₀" => (inflationAt hd Q ε h)
local notation "K₁" => (scalarColumn hd ε (scalarBase hd ε h))
set_option quotPrecheck false in
local notation "V₀" => (4 * (P25.Volume.cap d (D0.layout hd ε).Dc : ℝ))

theorem scalar_small (hsc : ν₀ ≤ D0.Dart.scalarCap hd ε h) :
    V₀ * (d * K₁) * (B₀ * ν₀) ≤ s₀ / 128 := by
  have hb := profilePrice_nn hd ε h (frontMass_pos hd ε h).le
  have hk := scalarColumn_nn hd ε (scalarBase_nn hd ε h)
  have h₁ := (early_scalar hd ε h).2
  have h₂ : B₀ ≤ D0.Dart.base hd ε h :=
    (early_bounds hd ε h K₀ (frontMass_pos hd ε h).le).2.trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have h₃ : V₀ * (d * K₁) * B₀ ≤
      V₀ * (d * D0.Dart.scalarColumn hd ε h) * D0.Dart.base hd ε h :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
      (Nat.cast_nonneg d)) (by positivity)) h₂ hb
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) (hk.trans h₁)))
  rw [← mul_assoc, mul_comm _ ν₀]
  refine le_trans (mul_le_mul_of_nonneg_left (h₃.trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) (D0.tube_pos hd ε h).le) ?_
  exact (le_div_iff₀ (by positivity)).mp hsc

theorem matrix_load (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (q : ℝ) (hq₀ : 1 ≤ q) (hq₁ : q ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (Z : ℝ) (hcap : ν₀ ≤ D0.Dart.cap hd ε h Z) (hsc : ν₀ ≤ D0.Dart.scalarCap hd ε h) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M₀) q (Sum.inr z) ^ 2) ≤
      Z * graphZ x w := by
  obtain ⟨hTube,hdart⟩ := matrix_cap hd ε h hcap
  refine psiLoad_matrix_le hd Q ε h p x w η M₀ G q (G.biUnion id) A₀ (scalarEdge G)
    hw (Multi.Signal.divisor_pos hd Q ε h p x w η) hq₀ ?_ (scalarEdge_of_parent G)
    (scalar_load hd Q ε h p x w η hr ht hw hs hTube q hq₀ hq₁ G hG
      (scalar_small hd ε h hsc)) ?_
    (optCoef hd ε h) (B₀ * ν₀) Z (optCoef_nn hd ε h) (frontPrice_nonneg hd ε h)
    (dartLimit_of_cap hd ε h B₀ _ Z hdart)
    (matrix_rows hd Q ε h p x w η hr ht hw hs hTube q A₀ hq₀ hq₁ G hG
      (inflationAt_le hd Q ε h p x w G hG))
  · intro T hT
    obtain ⟨c,hc,ho,hb,hl,_⟩ := hG T hT
    exact ⟨c,hc,ho,hb,hl⟩
  · exact fun T hT _ hu => mem_biUnion.mpr ⟨T,hT,hu⟩

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
