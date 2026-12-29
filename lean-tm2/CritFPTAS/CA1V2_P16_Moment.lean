import CritFPTAS.CA1V2_P16_Point

/-!
# P16. Conditional normalization of finite scores

For each fixed path, cover and environment, allocate the excess over
one of the U7 moment among the joint spin atoms. A proposed score is
unchanged when it already meets the conditional moment inequality.
The construction retains arbitrary values on null atoms in that case.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d m : ℕ}

section Scale
variable {ι : Type} [Fintype ι] (μ : ι → ℝ) (c B : ℝ) (g : ι → ℝ)

def excess (i : ι) := Real.exp (c * max 0 (g i)) - 1
def spend := ∑ i, μ i * excess c g i
def factor := B / max B (spend μ c g)
def allocate (i : ι) := Real.log (1 + factor μ c B g * excess c g i) / c

lemma factor_nonneg (hB : 0 < B) : 0 ≤ factor μ c B g :=
  div_nonneg hB.le (hB.le.trans (le_max_left _ _))

lemma excess_nonneg (hc : 0 < c) (i : ι) : 0 ≤ excess c g i :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (le_max_left _ _)))

lemma allocation_base (hc : 0 < c) (hB : 0 < B) (i : ι) :
    1 ≤ 1 + factor μ c B g * excess c g i :=
  le_add_of_nonneg_right (mul_nonneg (factor_nonneg μ c B g hB) (excess_nonneg c g hc i))

lemma allocation_nonneg (hc : 0 < c) (hB : 0 < B) (i : ι) :
    0 ≤ allocate μ c B g i :=
  div_nonneg (Real.log_nonneg (allocation_base μ c B g hc hB i)) hc.le

lemma spending (f : ι → ℝ) (hμ : ∑ i, μ i = 1) :
    ∑ i, μ i * (1 + f i) = 1 + ∑ i, μ i * f i := by
  simp only [mul_add,mul_one,sum_add_distrib,hμ]

theorem allocation_le (hc : 0 < c) (hB : 0 < B) (hμ : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.exp (c * allocate μ c B g i) ≤ 1 + B := by
  have hs (i : ι) : Real.exp (c * allocate μ c B g i) =
      1 + factor μ c B g * excess c g i := by
    rw [allocate,mul_div_cancel₀ _ hc.ne',Real.exp_log
      (zero_lt_one.trans_le (allocation_base μ c B g hc hB i))]
  simp_rw [hs]
  rw [spending μ _ hμ]
  refine add_le_add le_rfl ?_
  calc
    _ = factor μ c B g * spend μ c g := by
      rw [spend,Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ factor μ c B g * max B (spend μ c g) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (factor_nonneg μ c B g hB)
    _ = B := div_mul_cancel₀ _ (hB.trans_le (le_max_left _ _)).ne'

lemma allocation_exact (hc : 0 < c) (hB : 0 < B) (hμ : ∑ i, μ i = 1)
    (hg : ∀ i, 0 ≤ g i) (hp : ∑ i, μ i * Real.exp (c * g i) ≤ 1 + B) :
    allocate μ c B g = g := by
  have hs : spend μ c g ≤ B := by
    have hm (i : ι) : μ i * excess c g i = μ i * Real.exp (c * g i) - μ i := by
      rw [excess,max_eq_right (hg i),mul_sub,mul_one]
    unfold spend
    simp_rw [hm]
    rw [sum_sub_distrib,hμ]
    linarith only [hp]
  funext i
  rw [allocate,factor,max_eq_left hs,div_self hB.ne',one_mul,excess,max_eq_right (hg i),
    add_sub_cancel,Real.log_exp,mul_div_cancel_left₀ _ hc.ne']

end Scale

section Cost
variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (x : Instc d)
local notation "U₀" => (D0.u7 hd ε h)

def available (w : Word d x.t) :=
  Real.exp ((U₀).choose_spec.choose * (Probe2A5.zWord x.P (D0.path hd ε) w +
    Probe2A5.biasBare x.P w)) - 1

lemma available_pos (w : Word d x.t) : 0 < available hd ε h x w := by
  obtain ⟨_,_,_,hZ⟩ := D0.path_cost hd ε
  have h0 : 1 ≤ Probe2A5.zWord x.P (D0.path hd ε) w :=
    (hZ x.V x.P.GS x.P.GS_degree_le).1 _
  have hC := (U₀).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos hC (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le h0)
      (Probe2A5.biasBare_nonneg x.P w))))

def lawAt (A : Finset x.V) (s : Finset x.V × Finset x.V) :=
  Hid2.spinLaw (D7.PS x) s.1 * Hid2.redrawK (D7.PS x) A s.1 s.2

end Cost

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "U₀" => (D0.u7 hd ε h)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "c₀" => (Exists.choose U₀)
local notation "B₀" => (available hd ε h x)
local notation "Y₀" => (Score.View hd Q ε h p x)

variable (f : Units hd Q ε h p x)

def adjust : Units hd Q ε h p x := fun w a q =>
  allocate (lawAt x q.1.2.2) c₀ (B₀ w) (fun s => f w a (q.1,s)) q.2

local notation "f₀" => (adjust hd Q ε h p x f)

lemma adjust_nonneg : Nonneg hd Q ε h p x f₀ :=
  fun w _ _ => allocation_nonneg _ _ _ _
    (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1 (available_pos hd ε h x w) _

theorem adjust_paid : Paid hd Q ε h p x f₀ := by
  intro w _ τ a
  have hc := (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hμ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1.2
  have h1 := allocation_le (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ) c₀ (B₀ w)
    (fun s => f w a (datOf (D7.PS x) K₀ (X₀).toV2 τ,s)) hc (available_pos hd ε h x w) hμ
  rw [available,add_sub_cancel] at h1
  exact h1

theorem adjust_view (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (a : A₀) (η : D6.Sample L₀ p x) :
    f₀ w a (Score.view hd Q ε h p x η) = f w a (Score.view hd Q ε h p x η) := by
  let τ := SCB26.phiEnv K₀ (X₀).toV2 η
  have hc := (U₀).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hμ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1.2
  have he := allocation_exact (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ) c₀ (B₀ w)
    (fun s => f w a (datOf (D7.PS x) K₀ (X₀).toV2 τ,s)) hc (available_pos hd ε h x w) hμ
    (fun _ => hf w a _) (by rw [available,add_sub_cancel]; exact hp w hw τ a)
  exact congrFun he (SCB26.spinPair K₀ (X₀).toV2 η)

end CritFPTAS.CA1V2J.P16.Predict
end
