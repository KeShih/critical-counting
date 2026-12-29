import CritFPTAS.CA1V2_P22_Replay
import CritFPTAS.CA1V2_P22_Complete
import CritFPTAS.CA1V2_P22_Sweep
import CritFPTAS.CA1V2_P22_Settlement
import CritFPTAS.CA1V2_P22_Caps
import CritFPTAS.CA1V2_P22_Retained
import CritFPTAS.CA1V2_P22_Idle

/-!
# CA-1 v2, P22. Projected register schedules

Expand all eight trials at each departure, preserving the multiplicity of
the action menu. The complete schedule sum has one scalar factor for each
descriptor. It no longer refers to intermediate banks or to proposal
probabilities.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P8
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

theorem written_eq_schedules (ht : 1 ≤ x.t) (hp : p.B ≠ 0)
    (e : Trace.Base L p x) (T : D11.Signs L p x) :
    written Q L p x w ρ e T =
      ((Run.schedules Q L p x w ρ e).map fun es => Run.total es T).sum := by
  classical
  rw [written,Run.paths_runs Q L p x w ρ e ht,List.map_flatMap,List.flatMap_def,
    List.sum_flatten,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es he
  exact Run.project_run es (Run.schedule_gain Q L p x w ρ e hp es he) T

theorem total_specialized (es : List (Run.Event L p x)) (T : D11.Signs L p x) :
    AH.setE1 (Run.total es T) = Run.total es T := by
  unfold Run.total
  split
  · rw [map_mul,specialize_twice,rd5i_setE1_C]
  · exact map_zero _

open Classical in
def comparison : Prop :=
  ∀ (e : Trace.Base L p x) (T : D11.Signs L p x),
    T ⊆ chosen L p x w univ →
    D11.signCost L p x T ≤ H p x →
    (T : Set (D7.SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
    ((Run.schedules Q L p x w ρ e).map fun es => Run.total es T).sum -
      AH.setE1 (((recorded L p x w).map fun c =>
        ∑ F ∈ (univ : Finset (Finset (Components.Block L p x c))).filter
            (Components.Partition L p x w c T),
          if T ∈ affordable L p x w c then
            ∏ B ∈ F, piece Q L p x w ρ (Components.sub L p x c B).parts e.fixed
          else 0).sum) ∈ rd5i_I (H p x - D11.signCost L p x T)

theorem replay_iff_comparison (ht : 1 ≤ x.t) (hp : p.B ≠ 0) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) :
    Replay Q L p x w ρ ↔ comparison Q L p x w ρ := by
  classical
  unfold Replay Through comparison
  simp only [map_sub,written_eq_schedules Q L p x w ρ ht hp,
    expected_components Q L p x w ρ hg hw,map_list_sum,List.map_map,Function.comp_def,
    total_specialized]

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

theorem exchange_of_comparison (hx : OK (L₀).K ε p x)
    (hr : ∀ w : Word d x.t, x.P.live w → ∀ ρ, comparison Q L₀ p x w ρ) :
    Exchange (make hd Q ε h p x)
      (middle (make hd Q ε h p x) (aux hd Q ε h p x))
      (readSum (make hd Q ε h p x)) := by
  have hB : 2 * (d + 2) ≤ p.B := hx.2.2.2.2.1.2.2.2.2.1
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  apply exchange_of_replay hd Q ε h p x hx
  intro w hw ρ
  exact (replay_iff_comparison Q L₀ p x w ρ ht (by omega) hg hw).mpr (hr w hw ρ)

end Plan

namespace Dictionary
open D11 Trace
open D10 (Code Trial)

/-- All nonzero selected rows consist of a single report whose
occurrences have the same true verdict. No hidden read or demand
factors remain in their weight. -/
theorem selected_value (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (n : ℕ) (hn : n ≤ x.t) (s : Code d) (hl : s.length ≤ cutL p.CQ x.n x.s)
    (u : Base L p x) (f : Priorities x m) (b : Trial) (hb : trialKind b = .rcd)
    (hne : ((Trace.select Q L p x u f (Reports.snap x w n hn s) b s).map
      (assess L p x (charge L p x w))).sum ≠ 0) :
    ∃ v : Word d x.t, x.P.live v ∧ pieces s = [s] ∧
      (∀ r ∈ matching L p x v (Reports.snap x w n hn s) s,
        Agrees x w v (D11.required L p x v r.parts r.neg) ∧ verdict L p x w v r = 1) ∧
      ((Trace.select Q L p x u f (Reports.snap x w n hn s) b s).map
        (assess L p x (charge L p x w))).sum =
        AH.setE1 ((matching L p x v (Reports.snap x w n hn s) s).map fun q =>
          piece Q L p x v (fun i => f (depKey x.P v i)) q.parts u.fixed).sum := by
  classical
  rw [select_record_eq L p x Q (by omega) _ u f b hb s] at hne ⊢
  split at hne
  · rename_i ha
    rw [if_pos ha]
    have ht : s ∈ pieces s := by simp [ha.2.2]
    have hlookup : Trace.lookup Q L p x u f (Reports.snap x w n hn s) s ≠ [] :=
      fun h => hne (by simp [h])
    obtain ⟨v,r,hv,hm,he⟩ := chosen_charge Q L p x w hr hg hw n hn s s ht hl u f hlookup
    have he' := he u f
    rw [if_neg (all_reads L p x v r (List.mem_filter.mp hm).1)] at he'
    have hc : verdict L p x w v r ≠ 0 := fun h => hne (by rw [he',h,map_zero,mul_zero])
    have hh := verdict_one L p x w v r hc
    refine ⟨v,hv,ha.2.2,?_,by rw [he',hh,map_one,mul_one]⟩
    intro q hq
    refine ⟨agrees_of_match L p x w v hw hv n hn s s ht q hq,?_⟩
    unfold verdict at hh ⊢
    rwa [(same_of_matching L p x v v hv hv _ _ q r hq hm).demands]
  · exact (hne rfl).elim

/-- On the actual path every occurrence in a fibre has response one,
regardless of its grade. -/
theorem actual_charge (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (u : Base L p x) (j : Fin x.t) (g : Context x) (s : Code d)
    (hl : s.length ≤ cutL p.CQ x.n x.s) :
    (((matching L p x w g s).flatMap
        (Trace.designate Q L p x w u (byKey x w ρ j))).map
        (assess L p x (charge L p x w))).sum =
      AH.setE1 ((matching L p x w g s).map fun r =>
        piece Q L p x w ρ r.parts u.fixed).sum := by
  classical
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hrc,hm⟩ := List.mem_filter.mp hr
  obtain ⟨_,_,_,_,hc⟩ := of_decide_eq_true hm
  simp only [Function.comp_apply,designate_sum,localJet_actual Q L p x w ρ hg hw j u r hrc,
    test_actual L p x w hw r hrc s hc hl,mul_one]

end Dictionary


section Families

/-- First comparison, with all record choices still present. Evaluate
the auxiliary schedules against the independent single-cell sweeps. -/
def sweepComparison (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  ((Run.schedules Q L p x w ρ u).map fun es => Run.total es T).sum -
    RecordSum.demandSum Q L p x w ρ u T ∈ rd5i_I (H p x - D11.signCost L p x T)

/-- Second comparison, after removing all the auxiliary trials and the
excess z grade. The remaining objects are lists of record occurrences. -/
def placementComparison (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  RecordSum.retained Q L p x w ρ u T -
    AH.setE1 (expected Q L p x w ρ u T) ∈ rd5i_I (H p x - D11.signCost L p x T)

theorem replay_of_families (ht : 1 ≤ x.t) (hp : p.B ≠ 0) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w)
    (h : ∀ (u : Trace.Base L p x) (T : D11.Signs L p x),
      T ⊆ chosen L p x w univ → D11.signCost L p x T ≤ H p x →
      (T : Set (D7.SignAddr L p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      sweepComparison Q L p x w ρ u T ∧ placementComparison Q L p x w ρ u T) :
    Replay Q L p x w ρ := by
  intro u T hs hc hd
  obtain ⟨ha,hb⟩ := h u T hs hc hd
  unfold sweepComparison at ha
  unfold placementComparison at hb
  rw [RecordSum.demand_eq_report Q L p x w ρ u hr hg hw] at ha
  have hsum := add_mem (add_mem ha (RecordSum.tail Q L p x w ρ u hw T hc)) hb
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hsum
  rw [map_sub,written_eq_schedules Q L p x w ρ ht hp,map_list_sum,List.map_map]
  simpa only [Function.comp_def,total_specialized] using hsum

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "D₀" => make hd Q ε h p x
local notation "A₀" => aux hd Q ε h p x

theorem exchange_of_families (hx : OK (L₀).K ε p x)
    (hf : ∀ w : Word d x.t, x.P.live w → ∀ ρ (u : Trace.Base L₀ p x) (T : D11.Signs L₀ p x),
      T ⊆ chosen L₀ p x w univ → D11.signCost L₀ p x T ≤ H p x →
      (T : Set (D7.SignAddr L₀ p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      sweepComparison Q L₀ p x w ρ u T ∧ placementComparison Q L₀ p x w ρ u T) :
    Exchange D₀ (middle D₀ A₀) (readSum D₀) := by
  have hB : 2 * (d + 2) ≤ p.B := hx.2.2.2.2.1.2.2.2.2.1
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply exchange_of_replay hd Q ε h p x hx
  intro w hw ρ
  exact replay_of_families Q L₀ p x w ρ ht (by omega) hx.1 hg hw (hf w hw ρ)

end Families

section Zero
open MeasureTheory

theorem through_zero (ht : 1 ≤ x.t) (hp : p.B ≠ 0) (hx : RecordSum.EmptyLaw L p x)
    (hw : x.P.live w) : Through Q L p x w ρ 0 := by
  intro u T hs hc _
  have hem : T = ∅ := by
    by_contra hn
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
    have hl : D11.padLen x a.val ≤ D11.signCost L p x T :=
      single_le_sum (f := fun z : D7.SignAddr L p x => D11.padLen x z.val)
        (fun _ _ => Nat.zero_le _) ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hs ha)
    rw [address_length] at hl
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (rd5_mean_procTime_mem (iv L p x j))
    omega
  subst T
  have hi := Run.schedules_empty Q L p x w ρ u hx
  have hh := sub_mem hi (RecordSum.retained_empty Q L p x w ρ u hx hw)
  rw [sub_sub_sub_cancel_right] at hh
  have hr := add_mem hh (RecordSum.placement_empty Q L p x w ρ u hx hw)
  rw [sub_add_sub_cancel] at hr
  rw [map_sub,written_eq_schedules Q L p x w ρ ht hp,map_list_sum,List.map_map]
  simpa only [Function.comp_def,total_specialized,Nat.zero_sub] using hr

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "D₀" => make hd Q ε h p x
local notation "A₀" => aux hd Q ε h p x

/-- The register equality at z degree zero, including every retained
choice of the other four exponents. -/
theorem registers_grade_zero (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (a : A3) (b : ℕ) (hk : keep (H p x) a 0 b) :
    Integrable (fun η => coefRet a 0 b (middle D₀ A₀ w ρ η)) (D₀).kit.μ ∧
    Integrable (fun η => coefRet a 0 b (readSum D₀ w ρ η)) (D₀).kit.μ ∧
    (∫ η, coefRet a 0 b (middle D₀ A₀ w ρ η) ∂(D₀).kit.μ) =
      ∫ η, coefRet a 0 b (readSum D₀ w ρ η) ∂(D₀).kit.μ := by
  have hB : 2 * (d + 2) ≤ p.B := hx.2.2.2.2.1.2.2.2.2.1
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz := through_zero Q L₀ p x w ρ ht (by omega) (RecordSum.emptyLaw_plan hd Q ε h p x hx) hw
  apply (coefficient_iff hd Q ε h p x hx w hw ρ a 0 b hk).mpr
  exact congrArg (outerMean L₀ p x)
    (funext fun u => funext fun v => funext fun z => funext fun y =>
      history_sums_through Q L₀ p x w ρ a 0 b (u,v,z,y) 0 hw le_rfl hz)

end Zero

end CritFPTAS.CA1V2J.P22
end
