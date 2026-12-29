import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Redraw
import CritFPTAS.SCProbDV

/-!
# Paying the largest required score in a conditional fibre

A set of real requests at each view can include different orders, deletions,
and site packings, without a measurability assumption on the requests. A
selection makes one request for each spin pair. Gibbs duality for every
selection is equivalent to the existence of one nonnegative score paying
them all. Zero must be available as a request.

The support calculation uses the two spins and the active set. In particular
the status law need not give positive mass to the observed status table.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Entropy
open Finset SCProb
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

section Finite
variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (c B : ℝ) (D : Ω → Set ℝ)

def Test : Prop :=
  ∀ ν, SCStops.IsLaw ν μ → ∀ t : Ω → ℝ, (∀ s, t s ∈ D s) →
    ∑ s, ν s * (c * t s) ≤ kl ν μ + B

variable (hμ : SCStops.IsProb μ) (hc : 0 < c) (h0 : ∀ s, 0 ∈ D s)

include hμ hc h0 in
lemma bounded (ht : Test μ c B D) (s : Ω) (hs : μ s ≠ 0) :
    BddAbove (D s) := by
  refine ⟨(kl μ μ + B) / (μ s * c),fun z hz => ?_⟩
  have hp := lt_of_le_of_ne (hμ.1 s) (Ne.symm hs)
  let t := fun i => if s = i then z else 0
  have hm (i) : t i ∈ D i := by
    unfold t
    split
    next h => rw [← h]; exact hz
    exact h0 i
  have hl := ht μ ⟨hμ.1,hμ.2,fun _ h => h⟩ t hm
  simp only [t, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true] at hl
  rw [le_div_iff₀ (mul_pos hp hc),mul_comm,mul_assoc]
  exact hl

/- Uniform approximation at the finitely many atoms with positive mass. -/
include hc h0 in
lemma at_sup (ht : Test μ c B D) (ν : Ω → ℝ) (hν : SCStops.IsLaw ν μ) :
    ∑ s, ν s * (c * sSup (D s)) ≤ kl ν μ + B := by
  by_contra! h
  obtain ⟨e,he,he'⟩ := exists_between h
  let δ := (e - (kl ν μ + B)) / c
  have hd : 0 < δ := div_pos (sub_pos.mpr he) hc
  have hex (s) : ∃ z ∈ D s, ν s * (c * sSup (D s)) ≤ ν s * (c * z) + ν s * (c * δ) := by
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup (show (D s).Nonempty from ⟨0,h0 s⟩)
      (sub_lt_self (sSup (D s)) hd)
    rw [sub_lt_iff_lt_add] at hz'
    refine ⟨z,hz,?_⟩
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz'.le hc.le) (hν.1 s)
  choose t hm hle using hex
  have hi := sum_le_sum (s := univ) (fun s _ => hle s)
  rw [sum_add_distrib, ← sum_mul, hν.2.1, one_mul, show c * δ = e - (kl ν μ + B)
    from mul_div_cancel₀ _ hc.ne'] at hi
  linarith only [hi, ht ν hν t hm, he']

include hμ hc h0 in
theorem pay_sup (ht : Test μ c B D) :
    ∑ s, μ s * Real.exp (c * sSup (D s)) ≤ Real.exp B := by
  let F s := c * sSup (D s)
  have hpos : 0 < ∑ s, μ s * Real.exp (F s) := by
    obtain ⟨s,_,hs0⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.trans_ne one_ne_zero)
    have hs := (hμ.1 s).lt_of_ne (Ne.symm hs0)
    exact (mul_pos hs (Real.exp_pos (F s))).trans_le (single_le_sum
      (fun i _ => mul_nonneg (hμ.1 i) (Real.exp_pos _).le) (mem_univ s))
  have hl : SCStops.IsLaw (tilt μ F) μ := by
    refine ⟨fun s => div_nonneg (mul_nonneg (hμ.1 s) (Real.exp_pos _).le) hpos.le, ?_,
      fun s hs => by simp [tilt,hs]⟩
    unfold tilt
    rw [← sum_div, div_self hpos.ne']
  have hs := at_sup μ c B D hc h0 ht _ hl
  rw [kl_tilt_eq μ F hμ.1 hpos] at hs
  apply (Real.log_le_iff_le_exp hpos).mp
  change ∑ s, tilt μ F s * F s ≤ _ at hs
  linarith only [hs]

include hμ hc in
theorem test_of_paid (f : Ω → ℝ)
    (hpay : ∑ s, μ s * Real.exp (c * f s) ≤ Real.exp B)
    (hle : ∀ s, μ s ≠ 0 → ∀ t ∈ D s, t ≤ f s) : Test μ c B D := by
  intro ν hν t ht
  have hZ := dv_gibbs ν μ (fun s => c * f s) hν.1 hν.2.1 hμ.1 hν.2.2
  have hp : 0 < ∑ s, μ s * Real.exp (c * f s) := by
    obtain ⟨s,_,hs0⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.trans_ne one_ne_zero)
    have hs := (hμ.1 s).lt_of_ne (Ne.symm hs0)
    exact (mul_pos hs (Real.exp_pos (c * f s))).trans_le (single_le_sum
      (fun i _ => mul_nonneg (hμ.1 i) (Real.exp_pos (c * f i)).le) (mem_univ s))
  refine le_trans (sum_le_sum ?_) (hZ.trans (add_le_add le_rfl
    ((Real.log_le_iff_le_exp hp).mpr hpay)))
  intro s _
  by_cases hs : μ s = 0
  · simp [hν.2.2 s hs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle s hs _ (ht s)) hc.le) (hν.1 s)

end Finite

section Score
open AH SCB25 ReadoutAsm CA2 SC.Phi Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx Stop

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L₀ p))
local notation "V₀" => (Score.View hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "W₀" => (Word d x.t)
local notation "P₀" => (D7.PS x)
local notation "μ₀" => (SCB26.jointLaw2 K₀ P₀ X₀)
local notation "τ₀" => (SCB26.phiEnv K₀ X₀)
local notation "σ₀" => (SCB26.spinPair K₀ X₀)
local notation "q₀" => (Score.view hd Q ε h p x)
local notation "d₀" => (ConcreteD.datOf P₀ K₀ X₀)

theorem support (η : H₀) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hl : legal hd Q ε h p x (q₀ η)) : 0 < μ₀ (τ₀ η) (σ₀ η) := by
  let A := (q₀ η).1.2.2
  have hys : η.1 ∈ indepSets (P₀).G (P₀).S := by rw [D7.indepSets_PS]; exact hy
  have hls : η.2.1 ∈ indepSets (P₀).G (P₀).S ∧ η.2.1 \ A = η.1 \ A := by
    rw [D7.indepSets_PS]; exact hl
  change 0 < Hid2.spinLaw P₀ η.1 * Hid2.redrawK P₀ A η.1 η.2.1
  rw [Hid2.spinLaw, if_pos hys, Hid2.redrawK, if_pos hls]
  refine mul_pos (N2.gibbsW_pos _ hd _) (div_pos (N2.gibbsW_pos _ hd _) ?_)
  exact (N2.gibbsW_pos P₀ hd η.2.1).trans_le
    (single_le_sum (fun t _ => (N2.gibbsW_pos P₀ hd t).le) (mem_filter.mpr hls))

abbrev Requests := W₀ → A₀ → V₀ → Set ℝ

variable (D : Requests hd Q ε h p x)

def Budget : Prop :=
  ∀ w, (x.P.bareRun w).isSome → ∀ τ a,
    Test (μ₀ τ) (u7_cU hd ε h)
      (u7_CU hd ε h * (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w))
      (fun s => D w a (d₀ τ,s))

def score : Predict.Units hd Q ε h p x := fun w a q => sSup (D w a q)
local notation "g₀" => (score hd Q ε h p x D)

variable (h0 : ∀ w a q, 0 ∈ D w a q) (ht : Budget hd Q ε h p x D)

include h0 in
lemma score_nn : Predict.Nonneg hd Q ε h p x g₀ := by
  intro w a q
  unfold score
  by_cases hb : BddAbove (D w a q)
  · exact le_csSup hb (h0 w a q)
  rw [Real.sSup_of_not_bddAbove hb]

include h0 ht in
theorem paid : Paid hd Q ε h p x g₀ := by
  intro w hw τ a
  exact pay_sup _ _ _ _ (SCB26.N.jointLaw2_facts hd x.V K₀ P₀ X₀ τ).1
    (u7_cU_pos hd ε h) (fun s => h0 w a (d₀ τ,s)) (ht w hw τ a)

include h0 ht in
theorem covers (w : W₀) (hw : (x.P.bareRun w).isSome) (η : H₀)
    (hy : η.1 ∈ indepSets x.P.G x.P.S) (hl : legal hd Q ε h p x (q₀ η))
    (a : A₀) {r : ℝ} (hr : r ∈ D w a (q₀ η)) : r ≤ g₀ w a (q₀ η) :=
  le_csSup (bounded _ _ _ _ (SCB26.N.jointLaw2_facts hd x.V K₀ P₀ X₀ (τ₀ η)).1
    (u7_cU_pos hd ε h) (fun s => h0 w a (d₀ (τ₀ η),s)) (ht w hw (τ₀ η) a)
    (σ₀ η) (support hd Q ε h p x η hy hl).ne') hr

include h0 in
theorem budget_iff :
    Budget hd Q ε h p x D ↔
      ∃ f : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x f ∧ Paid hd Q ε h p x f ∧
        ∀ w, (x.P.bareRun w).isSome → ∀ τ a s, μ₀ τ s ≠ 0 →
          ∀ t ∈ D w a (d₀ τ,s), t ≤ f w a (d₀ τ,s) := by
  constructor
  · intro hB
    refine ⟨g₀,score_nn hd Q ε h p x D h0,paid hd Q ε h p x D h0 hB,?_⟩
    intro w hw τ a s hs t ht
    exact le_csSup (bounded _ _ _ _ (SCB26.N.jointLaw2_facts hd x.V K₀ P₀ X₀ τ).1
      (u7_cU_pos hd ε h) (fun i => h0 w a (d₀ τ,i)) (hB w hw τ a) s hs) ht
  rintro ⟨f,_,hp,hf⟩ w hw τ a
  exact test_of_paid _ _ _ _ (SCB26.N.jointLaw2_facts hd x.V K₀ P₀ X₀ τ).1
    (u7_cU_pos hd ε h) (fun s => f w a (d₀ τ,s)) (hp w hw τ a) (hf w hw τ a)

end Score
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Entropy
end
