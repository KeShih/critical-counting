import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_D7_PSWalk
import CritFPTAS.CA1V2_P6
import CritFPTAS.ConcreteEU4Final
import CritFPTAS.SCB25Final

/-!
# CA-1 v2, P16. Stop inputs for the tuned D7 measure

This is the specialization of ConcreteEU4N_stops_struct4 and
ConcreteEU4N_euOk_of_sys4 to the actual D7 cover atoms. The four
source conditions in `Rows` remain hypotheses (stops.md:61–96).
The predictor in this construction reads the two spins, status,
trial and active set, all of which are finite for the fixed instance.

Revision 6: the stop systems, the status datum `datOf` (hence the active
set) and the joint law `jointLaw2` are those of `D7.PS x`, the problem
restricted to `G[S]` that drives `D7.sampleLaw`. The walk-side quantities
(`bareRun`, `zWord`, `biasBare`) are stated at `x.P`; they agree with those
of `D7.PS x` (CA1V2_D7_PSWalk).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Score
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SCB25 SCProb ConcreteD
open SCLevelsN1518
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "S₀" => (D0.stops hd ε h)
local notation "U₀" => (D0.u7 hd ε h)
local notation "Z₀" => (D0.path hd ε)
local notation "κ₀" => (ConcreteEU4.κ₀Of d S₀ (D0.stops_side hd h))

lemma threshold : (S₀).Thr d := by
  constructor
  · change (d : ℝ) + 1 ≤ D0.reserve hd ε h
    have hs := D0.small_pos hd h
    have hp : 1 ≤ D0.padding hd ε := by unfold D0.padding; omega
    have hr : 1 ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    refine le_trans (show (d : ℝ) + 1 ≤ (d : ℝ) + 2 by linarith) ?_
    refine le_trans (le_self_pow₀ hr (Nat.ne_of_gt hp)) ?_
    unfold D0.reserve
    apply le_mul_of_one_le_left (by positivity)
    repeat' apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  · change Real.log ((d : ℝ) + 1) ≤ D0.listRate d
    have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hl := Real.log_nonneg h1
    have hl' := Real.log_nonneg (show 1 ≤ (d : ℝ) + 2 by linarith)
    have hu := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1)
      (show (d : ℝ) + 1 ≤ d + 2 by linarith)
    unfold D0.listRate
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (b2N13 d)) hl']

abbrev View := StopsDat K₀ (X₀).toV2 × (Finset x.V × Finset x.V)
abbrev Source := Word d x.t → StopsDat K₀ (X₀).toV2 → A₀ → StopsSrc x.V d

def view (η : H₀) : View hd Q ε h p x :=
  (datOf (D7.PS x) K₀ (X₀).toV2 (SCB26.phiEnv K₀ (X₀).toV2 η),SCB26.spinPair K₀ (X₀).toV2 η)

lemma view_meas : Measurable (view hd Q ε h p x) := by
  have hk := (P6.grid hd Q ε h p x).2.1
  have hm : Measurable (K₀).hProm := (hk.2.2.2.2.2.2.1 0).continuous.measurable
  refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) ?_
  · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  · exact (N2.act_measurable (D7.PS x) hm).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- Arbitrary real functions of this view are integrable under D7.
In particular the exponent and the tilt can have either sign. -/
lemma view_integrable (f : View hd Q ε h p x → ℝ) :
    Integrable (fun η => f (view hd Q ε h p x η)) (D7.sampleLaw L₀ p x) := by
  have := D7.sampleLaw_prob L₀ p x hd (P6.grid hd Q ε h p x).2.1
  exact Integrable.of_bound ((measurable_of_finite f).comp
    (view_meas hd Q ε h p x)).aestronglyMeasurable (∑ y, ‖f y‖)
      (ae_of_all _ fun η => single_le_sum (fun _ _ => norm_nonneg _) (mem_univ _))

variable (src : Source hd Q ε h p x)
abbrev system := SyOf (D7.PS x) K₀ (X₀).toV2 (L₀).Cm (L₀).Cp (S₀).M (S₀).Nst src
local notation "Y₀" => (system hd Q ε h p x src)

/-- Conditions on the stop rows before the root U7 and M3 estimates.
These read a common stop source for both estimates. -/
def Rows : Prop :=
  ∀ w, (x.P.bareRun w).isSome → ∀ τ a,
    ProjU6Side (d := d) S₀ (Y₀ w τ a) ∧
    ShortSide (d := d) S₀ (Y₀ w τ a) (Probe2A5.zWord x.P Z₀ w) ∧
    WinSide S₀ (Y₀ w τ a) ∧
    SrcLevels (d := d) S₀ (Y₀ w τ a) (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ)
      (Probe2A5.zWord x.P Z₀ w) (Probe2A5.biasBare x.P w)

def value (w : Word d x.t) (a : A₀) (q : View hd Q ε h p x) : ℝ :=
  (sysOf (D7.PS x).GS (bbOf (D7.PS x) w) x.t (L₀).Cm (L₀).Cp (S₀).M (S₀).Nst (src w q.1 a)).EU
    d (S₀).CB (S₀).M (S₀).Nst (S₀).β (S₀).κ (S₀).κ₁ κ₀ (S₀).δ' (S₀).ε' (S₀).κ''
    (Probe2A5.zWord x.P Z₀ w) (Probe2A5.biasBare x.P w) q.2

def eu (w : Word d x.t) (s : Finset x.V × Finset x.V)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (a : A₀) : ℝ :=
  (Y₀ w τ a).EU d (S₀).CB (S₀).M (S₀).Nst (S₀).β (S₀).κ (S₀).κ₁ κ₀ (S₀).δ' (S₀).ε' (S₀).κ''
    (Probe2A5.zWord x.P Z₀ w) (Probe2A5.biasBare x.P w) s

lemma z_nonneg (w : Word d x.t) : 0 ≤ Probe2A5.zWord x.P Z₀ w := by
  obtain ⟨_,_,_,hZ⟩ := D0.path_cost hd ε
  exact zero_le_one.trans ((hZ x.V x.P.GS x.P.GS_degree_le).1 _)

lemma eu_nonneg (w : Word d x.t) (s : Finset x.V × Finset x.V)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (a : A₀) : 0 ≤ eu hd Q ε h p x src w s τ a :=
  SCB26.N.score_EU_nonneg (Y₀ w τ a) d (S₀).CB (S₀).M (S₀).Nst (S₀).β (S₀).κ (S₀).κ₁
    κ₀ (S₀).δ' (S₀).ε' (S₀).κ'' _ _ (z_nonneg hd ε x w) (Probe2A5.biasBare_nonneg x.P w) s

lemma moment (hr : Rows hd Q ε h p x src) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : SCB26.PhiEnv K₀ (X₀).toV2) (a : A₀) :
    ∑ s, SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ s *
      Real.exp ((U₀).choose * eu hd Q ε h p x src w s τ a) ≤
      Real.exp ((U₀).choose_spec.choose *
        (Probe2A5.zWord x.P Z₀ w + Probe2A5.biasBare x.P w)) := by
  have hk := (P6.grid hd Q ε h p x).2.1
  -- Revision 6: the stop structure is read at `D7.PS x`, whose walk is that of `x.P`.
  have hr' : ∀ w, ((D7.PS x).bareRun w).isSome → ∀ τ a,
      ProjU6Side (d := d) S₀ (Y₀ w τ a) ∧
      ShortSide (d := d) S₀ (Y₀ w τ a) (Probe2A5.zWord (D7.PS x) Z₀ w) ∧
      WinSide S₀ (Y₀ w τ a) ∧
      SrcLevels (d := d) S₀ (Y₀ w τ a) (SCB26.jointLaw2 K₀ (D7.PS x) (X₀).toV2 τ)
        (Probe2A5.zWord (D7.PS x) Z₀ w) (Probe2A5.biasBare (D7.PS x) w) := by
    intro w hw τ a
    rw [D7.bareRun_PS] at hw
    rw [D7.zWord_PS, D7.biasBare_PS]
    exact hr w hw τ a
  obtain ⟨h6,h3,h5,hm,h7⟩ :=
    (ConcreteEU4.N.stops_struct4 (d := d) S₀ (D0.stops_side hd h) (threshold hd ε h)
      κ₀ (L₀).Cm (L₀).Cp (D7.PS x) x.t K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _) Z₀ src hr').1 w
      (by rw [D7.bareRun_PS]; exact hw) τ a
  have hμ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (X₀).toV2 τ).1
  simp only [D7.zWord_PS, D7.biasBare_PS] at h6 h3 h5 hm h7
  have key := ((U₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 _ (Y₀ w τ a) _ _
    hμ (z_nonneg hd ε x w) (Probe2A5.biasBare_nonneg x.P w) h6 h3 h5 hm h7).2.2.2
  exact key

end CritFPTAS.CA1V2J.P16.Score
end
