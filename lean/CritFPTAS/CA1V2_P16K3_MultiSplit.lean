import CritFPTAS.CA1V2_P16K3_Multi
import CritFPTAS.CA1V2_P16K3_MultiSignal
import CritFPTAS.CA1V2_P16K3_ArrowPrice

/-! Only the clean, arrow-connected multi-part terms remain signed.
The normalization on numerical issuers is paid once across all other
multi-part components. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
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

def discard (c : Γ) : Prop :=
  V2CX.correction hd Q ε h p x w c ∨ ¬ Arrow.wired c.1.1.2

local notation "D₀" => (discard hd Q ε h p x)

def many : Finset Γ :=
  (multiOptComps hd Q ε h p x w).filter fun c => ¬ Arrow.wired c.1.1.2

def faulty : Finset Γ :=
  (dirtySet hd Q ε h p x w).filter fun c => Arrow.wired c.1.1.2

local notation "B₀" => (many hd Q ε h p x w)
local notation "A₀" => (faulty hd Q ε h p x w)

theorem retained_eq :
    retained hd Q ε h p x D₀ w =
      (cleanSet hd Q ε h p x w).filter (fun c => Arrow.wired c.1.1.2) := by
  ext
  simp only [retained, cleanSet, mem_filter, discard, not_or, not_not, and_assoc]

private theorem faulty_or_many (P Q R : Prop) :
    (P ∧ (Q ∨ ¬R)) ↔ ((P ∧ Q) ∧ R) ∨ (P ∧ ¬R) := by
  by_cases hr : R <;> simp [hr]

theorem rejected_sum (r : Γ → ℝ) :
    (∑ c ∈ rejected hd Q ε h p x D₀ w, r c) =
      (∑ c ∈ A₀, r c) + ∑ c ∈ B₀, r c := by
  have hh : rejected hd Q ε h p x D₀ w = A₀ ∪ B₀ := by
    ext
    simp only [rejected, many, faulty, dirtySet, mem_union, mem_filter, discard]
    exact faulty_or_many _ _ _
  have hdis : Disjoint A₀ B₀ := by
    refine disjoint_left.mpr ?_
    intro c hc hc'
    exact (mem_filter.mp hc').2 (mem_filter.mp hc).2
  rw [hh, sum_union hdis]

theorem rejected_small (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (q : ℝ) (hq : 1 < q)
    (hB : (1 + 2 / (q - 1)^2) * Arrow.loadSq hd Q ε h p x w B₀ P₀ q ≤ χ₀ * E₀ / 64)
    (hA : ∑ c ∈ A₀, Real.log (1 + Split.discounted F₀ R₀ δ₀ K₀ c) ≤
      3 * χ₀ * E₀ / 256) :
    small hd Q ε h p x f₀ w η a (rejected hd Q ε h p x D₀ w) := by
  obtain ⟨Y,hY,hy⟩ := Arrow.log_price_extra hd Q ε h p x w η a H₀ hx B₀
    (fun c hc => (mem_filter.mp hc).2) (Signal.charge_nn hd Q ε h p x w η) q hq
  have hR (c : Γ) : 0 ≤ R₀ c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  have hA' := (discounted_log_antitone F₀ R₀ hR δ₀ K₀ (K₀ + Y)
    (fun i => le_add_of_nonneg_right (hY i)) A₀).trans hA
  have hB' : (∑ i, Y i) + (∑ c ∈ B₀, Real.log (1 + Split.discounted F₀ R₀ δ₀
      (K₀ + Y) c)) ≤ χ₀ * E₀ / 64 := hy.trans hB
  refine ⟨K₀ + Y,fun i => add_nonneg (Signal.site_nn hd Q ε h p x w η i) (hY i),?_⟩
  rw [rejected_sum, show ∑ i, (K₀ + Y) i = (∑ i, K₀ i) + ∑ i, Y i from sum_add_distrib]
  linarith only [hA',hB',Signal.site_sum hd Q ε h p x w η a ht hw]

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
