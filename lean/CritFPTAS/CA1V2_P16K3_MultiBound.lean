import CritFPTAS.CA1V2_P16K3_ArrowLoad
import CritFPTAS.CA1V2_P16K3_MultiSplit
import CritFPTAS.CA1V2_P16K3_PriceMix

/-! One sum of squares controls both the signed family and every discarded
multi-component, with a single time charge across the two classes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX P16K2Skeptic.DartCX
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "R₀" => (atRadius hd Q ε h p x w η a)

local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "K₀" => (Signal.site hd Q ε h p x w η)
local notation "H₀" => (Signal.charge hd Q ε h p x w η)
local notation "P₀" => (Arrow.price hd Q ε h p x w η H₀)


local notation "D₀" => (discard hd Q ε h p x)
local notation "Y₀" => (multiOptComps hd Q ε h p x w)
local notation "C₀" => (retained hd Q ε h p x D₀ w)
local notation "A₀" => (faulty hd Q ε h p x w)
local notation "B₀" => (many hd Q ε h p x w)
local notation "M₀" => (Signal.divisor hd Q ε h p x w η)
local notation "U₀" => (Arrow.major hd Q ε h p x w η M₀)

def blocks := Cluster.blocks Arrow.adj (Arrow.families hd Q ε h p x w Y₀)
local notation "G₀" => (blocks hd Q ε h p x w)

theorem blocks_sub {B : Finset Γ} (hb : B ⊆ Y₀) :
    Cluster.blocks Arrow.adj (Arrow.families hd Q ε h p x w B) ⊆ G₀ := by
  have hsub : Arrow.families hd Q ε h p x w B ⊆ Arrow.families hd Q ε h p x w Y₀ :=
    by unfold Arrow.families; exact image_subset_image hb
  unfold blocks Cluster.blocks
  exact Finset.biUnion_subset_biUnion_of_subset_left _ hsub

theorem clean_bound (q : ℝ) (hx : OK (L₀).K ε p x) (hq : 1 ≤ q) :
    retainedSq hd Q ε h p x D₀ w η a ≤ Arrow.psi hd Q ε h x G₀ U₀ q := by
  refine Arrow.clean_sq hd Q ε h p x w η a M₀ G₀ q C₀ hx
    (Signal.divisor_pos hd Q ε h p x w η) hq (blocks_sub hd Q ε h p x w
      (fun _ hc => (mem_filter.mp hc).1)) ?_
  intro c hc
  obtain ⟨hy,hdc⟩ := mem_filter.mp hc
  refine ⟨by exact of_not_not (fun hn => hdc (Or.inr hn)), fun hm => hdc (Or.inl ?_)⟩
  exact (correction_iff hd Q ε h p x w c hy).mpr ((Arrow.hasMark_iff hd Q ε h p x w c).mp hm)

theorem residual_bound (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, Arrow.residual x M₀ H₀ i ^ 2 ≤ χ₀ * E₀ / 512 := by
  refine le_trans ?_ (Signal.signal_sq hd Q ε h p x w η a ht hw)
  refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ 2
  · exact mul_nonneg (Signal.divisor_pos hd Q ε h p x w η i).le (Real.exp_pos _).le
  · unfold Arrow.residual
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (Signal.divisor_bounds hd Q ε h p x w η i).2

variable (q : ℝ)
local notation "Ψ₀" => (Arrow.psi hd Q ε h x G₀ U₀ q)
local notation "J₀" => (1 + 2 / (q - 1)^2)

theorem rejected_bound (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t)
    (hw : (x.P.bareRun w).isSome) (hq : 1 < q)
    (hψ : J₀ * Ψ₀ ≤ χ₀ * E₀ / 64) :
    small hd Q ε h p x f₀ w η a (rejected hd Q ε h p x D₀ w) := by
  have hm := Signal.divisor_pos hd Q ε h p x w η
  have hh := Signal.charge_nn hd Q ε h p x w η
  have hdv := fun i => (Signal.divisor_bounds hd Q ε h p x w η i).1
  refine rejected_small hd Q ε h p x w η a hx ht hw q hq ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hψ
    exact Arrow.loadSq_le hd Q ε h p x w G₀ U₀ q
      (Arrow.major_nonneg hd Q ε h p x w η M₀ hm) hq.le B₀
      (blocks_sub hd Q ε h p x w (fun _ hc => (mem_filter.mp hc).1)) P₀
      (Arrow.price_nonneg hd Q ε h p x w η H₀)
      (Arrow.price_le_major hd Q ε h p x w η M₀ H₀ hm hh hdv)
  have hsub : A₀ ⊆ Y₀ := fun c hc => (mem_filter.mp (mem_filter.mp hc).1).1
  have hmark := Arrow.marked_log hd Q ε h p x w η a M₀ H₀ G₀ q A₀ hx hm hh hdv hq.le
    (blocks_sub hd Q ε h p x w hsub) (by
      intro c hc
      obtain ⟨h1,h2⟩ := mem_filter.mp hc
      exact ⟨h2, (Arrow.hasMark_iff hd Q ε h p x w c).mpr
        ((mem_dirty_iff hd Q ε h p x w c).mp h1).2⟩)
  have hn : 0 ≤ Ψ₀ := sum_nonneg fun _ _ => sq_nonneg _
  have hl := (le_mul_of_one_le_left hn
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / (q - 1)^2))).trans hψ
  refine hmark.trans ?_
  linarith only [hl, hn, residual_bound hd Q ε h p x w η a ht hw]

theorem tests_of_psi (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hf : FreeSite (L₀).block.g x w) (hq : 1 < q)
    (hψ : J₀ * Ψ₀ ≤ χ₀ * E₀ / 64)
    (hψ' : SCCube.b20C δ₀ * Ψ₀ ≤ χ₀ * E₀ / 64) :
    FamilyTests hd Q ε h p x f₀ D₀ w η a := by
  have ht : 1 ≤ x.t := by
    have := room_of_free x w hf
    omega
  refine tests_of_multi hd Q ε h p x w η a D₀ hx hw hs hf ?_
    (rejected_bound hd Q ε h p x w η a q hx ht (x.P.sdl_bareLive_of_live w hw) hq hψ)
  exact (mul_le_mul_of_nonneg_left (clean_bound hd Q ε h p x w η a q hx hq.le)
    (P16K2.b20C_pos _ (δK_pos hd ε h)).le).trans hψ'

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
