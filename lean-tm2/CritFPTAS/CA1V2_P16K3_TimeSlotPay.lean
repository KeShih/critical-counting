import CritFPTAS.CA1V2_P16K3_ArrowSharp
import CritFPTAS.CA1V2_P16K3_ArrowSlotSlice
import CritFPTAS.CA1V2_P16K3_TimePrice

/-! # Time-weighted cost of a slot on a mode fibre -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX Arrow ArrowForest P7K P21 CritFPTAS.SCGen SC.Proj
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d m n : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "a₀" => (inflationAt hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "β₀" => (D0.beta hd ε)
local notation "ω₀" => (D0.Time.speed hd ε)
local notation "P₀" => (profileDegree hd ε h (frontMass hd ε h))
set_option quotPrecheck false in
local notation "Λ₀" => (↥(labelMenu L₀ x w))
local notation "K₀" => (max (D0.Dart.optCoef hd ε h) (D0.Time.foreRow hd ε))

include hd in
private theorem dpow_nominal (k : ℕ) : dpow (d-1) (k : ℝ) = nominal d k := by
  rw [dpow,Nat.sub_add_cancel (by omega : 1 ≤ d),Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_natCast,nominal,inv_pow]

theorem slot_pay {r : Fin (n+1)}
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * P₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (D : Diagram (Fin (n+1)) Λ₀) (hD : D.Pos)
    (b : Fin (n+1) → Mode)
    (hfore : ∀ i, (b i).ch = .fore → (b i).alt = none ∧ (b i).term = .static)
    (S : Finset (Fin (n+1) → CanonPart d x.t)) (hS : ∀ u ∈ S, Spine G n r u)
    (lab : (Fin (n+1) → CanonPart d x.t) → Fin (n+1) → Λ₀)
    (hmatch : ∀ u ∈ S, ∀ i, Matches (b i) (u i) (lab u i).val)
    (f : Λ₀ → ℝ)
    (hmajor : ∀ e : P7.Entry d, ∀ l : Λ₀, S2w.unw e.2 = l.val.2.2 →
      e.2.1.ch = .fore → e.2.1.term ≠ .z4 →
      Real.exp (MatJoint.charge hd ε h e.2.1) * rowMajor hd Q ε h p x w η M₀ e ≤
        D0.Time.foreRow hd ε * f l)
    (ℓ : Fin (n+1) → Λ₀) (i : Fin (n+1))
    (hμ : D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) =
      if (b i).ch = .fore then f (ℓ i) else nominal d (b i).m)
    (q : D4.Inc d) :
    ∑ u ∈ (slot S lab ℓ i).filter (fun u => Terminal u.core.recd q),
      timeMarked hd ε ω₀ (V₀ q₀ a₀) i u ≤
      slotPrice hd ε h (b i) * D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) / 2 := by
  have hμ₀ := mul_nonneg (hD.1 i (ℓ i)) (hD.2 i (ℓ i) (ℓ (D.π i)))
  rw [mul_assoc (slotPrice hd ε h (b i))]
  rcases ((slot S lab ℓ i).filter (fun u => Terminal u.core.recd q)).eq_empty_or_nonempty
    with hem | ⟨v,hv⟩
  · rw [hem,sum_empty]
    exact div_nonneg (mul_nonneg (slotPrice_nn hd ε h (b i)) hμ₀) zero_le_two
  obtain ⟨hv,htq⟩ := mem_filter.mp hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  have hm := hmatch u (mem_filter.mp hu).1 i
  rw [(mem_filter.mp hu).2] at hm
  have he := hm.labels.2.2 q htq
  have halt : q.1.alt = (b i).alt := by
    change (S2w.unw q).1.alt = _
    rw [he,hm.alt]
  have hch : q.1.ch = (b i).ch := by
    change (S2w.unw q).1.ch = _
    rw [he,hm.chan]
  let μ := D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i))
  let F := K₀ * μ * Real.exp (19 * β₀ * (b i).m - 2 * β₀ * (b i).altIndex) *
        Real.exp (-(4 * s₀ * (MatJoint.uDepth (b i).term : ℝ)))
  have hK : 0 ≤ K₀ := (MatJoint.early_nonneg hd ε h).2.2.2.trans (le_max_left _ _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg (mul_nonneg hK hμ₀)
    (Real.exp_pos _).le) (Real.exp_pos _).le
  refine le_trans (slot_slice_bare hd Q ε h p x w η hr ht hw hs hTube q₀ hq₀ hq₁ ω₀
    (D0.Time.speed_pos hd ε h).le (D0.Time.speed_half hd ε) (D0.Time.speed_height hd ε)
    G hG hS lab ℓ i (b i).k (b i).l (b i).G ?_ q hF ?_) ?_
  · intro z hz _
    have hl := hmatch z hz i
    exact ⟨hl.degree,hl.cont,hl.gap⟩
  · intro c hc ho I hI hq _
    by_cases hh : (b i).ch = .fore
    · have hf := hmajor (I.recd,q) (ℓ i) he (hch.trans hh) ((ho _ hI).2.2.2 q hq.1)
      obtain ⟨ha,htm⟩ := hfore i hh
      rw [if_pos hh] at hμ
      refine hf.trans ?_
      rw [← hμ]
      simp only [F, Mode.altIndex, ha, htm, Option.map_none, Option.getD_none, MatJoint.uDepth,
        Nat.cast_zero, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
      have hb := D0.beta_pos hd h
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ₀).trans
        (le_mul_of_one_le_right (mul_nonneg hK hμ₀) (Real.one_le_exp (by positivity)))
    have hcost : Real.exp (MatJoint.charge hd ε h q.1) *
        rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≤
        MatJoint.uValue hd ε (MatJoint.optCoef hd ε h) q.1 := by
      by_cases hmat : q.1.ch = .mat
      · exact MatJoint.opt_major hd Q ε h p x w η (by omega) hw hs hc ho hI hq.1 hmat
      have hdemand : D4.demand q.1 := by
        have hstop := hq.2
        have hnfore : q.1.ch ≠ .fore := fun e => hh (hch.symm.trans e)
        cases e : q.1.ch <;> simp [D4.demand,e] at hmat hnfore hstop ⊢
      exact scalar_sharp hd Q ε h p x w η (by omega) hw hs hc ho hI hq.1 hdemand
    have htm : q.1.term = (b i).term := by
      change (S2w.unw q).1.term = _
      rw [he,hm.term hh]
    have hlen : MatJoint.length q.1 = (b i).m := by
      change MatJoint.length (S2w.unw q).1 = _
      rw [he,MatJoint.length,hm.main,hm.test,hm.common]
      rfl
    refine hcost.trans ?_
    rw [if_neg hh] at hμ
    unfold F μ
    rw [MatJoint.uValue,htm,hlen,halt,dpow_nominal hd,← hμ]
    have hcoef : MatJoint.optCoef hd ε h ≤ K₀ :=
      (MatJoint.early_prices hd ε h).2.2.2.symm.le.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hμ₀) (Real.exp_pos _).le) (Real.exp_pos _).le
  · rw [halt]
    exact slotPrice_bound hd ε h (b i) hμ₀ (le_refl F)

#print axioms dpow_nominal
#print axioms slot_pay

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
