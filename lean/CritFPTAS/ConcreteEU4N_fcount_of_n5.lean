import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteDN_bb_backbone
import CritFPTAS.SCPathCountBasic

/-! # ConcreteEU4 node proof: `fcount_of_n5` (`LVN5Stmt` → `SCStops.Sys.FCount`) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsSrc bbOf sysOf)

private lemma sum_ind_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ∑ x : α, Probe3LEVELS.ind (P x) = ((univ.filter P).card : ℝ) := by
  unfold Probe3LEVELS.ind
  trans ∑ x : α, if P x then (1 : ℝ) else 0
  · refine sum_congr rfl fun x _ => by split_ifs <;> rfl
  · simp

private lemma zN5_nonneg_eu {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (L : List V) :
    0 ≤ SCLevels.zN5 G d L := by
  unfold SCLevels.zN5
  refine add_nonneg ?_ (sum_nonneg fun x _ => (SCCutsPre.V0c_pos hd V G hdeg x).le)
  unfold SCPathCount.pcN1a
  have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
  have hsup : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
      (fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) :=
    le_trans (div_nonneg (SCPathCount.pairLen_nonneg L 0) (by positivity))
      (le_sup' (f := fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) h0)
  linarith

/-- **Node 5 (`fcount_of_n5`)**: discharges `SCStops.Sys.FCount` from `SCLevels.LVN5Stmt` (`stops.md:42`,
`levels.md:55`; reuses `Probe3LEVELS.n5_exp_of_poly`, `Probe3LEVELS.cap_count`, `ConcreteDN_bb_backbone`). -/
theorem fcount_of_n5_proof {d : ℕ} (hd : 2 ≤ d) : FCountOfN5Stmt d := by
  intro hN5 m0 Cp hCp
  obtain ⟨C, hC, hN5'⟩ := hN5
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  let Cexp : ℝ := C * (d : ℝ) * (6 : ℕ).factorial * Real.exp (Real.log (d : ℝ)) / Real.log (d : ℝ) ^ 6
  have hCexp : 0 ≤ Cexp := by positivity
  refine ⟨(m0 : ℝ) * Cexp, by positivity, ?_⟩
  intro V _ _ t P w hw Cm M Nst src I Zfam bp hZdom hbp hpos hmult h
  obtain ⟨hbb, hbbList⟩ := ConcreteD.N.bb_backbone_proof P w hw
  have hZle : SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) ≤ Probe2A5.zWord P Zfam w := by
    rw [hbbList]; exact hZdom V P.GS P.GS_degree_le (SCGreen.barePath P w).reverse
  have hZ5_nn : 0 ≤ SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) :=
    zN5_nonneg_eu hd P.GS P.GS_degree_le _
  have hpoly : ∀ k : ℕ, ∑ p : Fin (t + 1),
      Probe3LEVELS.ind (SC.Phi.Geo3.aPlus P.GS (bbOf P w) t p.1 ≤ (k : ℕ∞)) ≤
        C * (1 + (k : ℝ)) ^ 6 * (d : ℝ) ^ (2 * k + 1) *
          SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) := by
    intro k
    have heq : ∑ p : Fin (t + 1),
        Probe3LEVELS.ind (SC.Phi.Geo3.aPlus P.GS (bbOf P w) t p.1 ≤ (k : ℕ∞)) =
        ((SCLevels.capCntP P.GS (bbOf P w) t k : ℕ) : ℝ) := by
      classical
      rw [sum_ind_eq_card]
      unfold SCLevels.capCntP
      rw [Nat.cast_inj]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact mem_filter.2 ⟨mem_range.2 p.isLt, (mem_filter.1 hp).2⟩
      · intro _ _ _ _ h1; exact Fin.ext h1
      · intro q hq
        have hq' := mem_filter.1 hq
        exact ⟨⟨q, mem_range.1 hq'.1⟩, mem_filter.2 ⟨mem_univ _, hq'.2⟩, rfl⟩
    rw [heq]
    exact (hN5' V P.GS P.GS_degree_le (bbOf P w) t hbb k).2
  have hexp : ∀ k : ℕ, ∑ p : Fin (t + 1),
      Probe3LEVELS.ind (SC.Phi.Geo3.aPlus P.GS (bbOf P w) t p.1 ≤ (k : ℕ∞)) ≤
        Cexp * Real.exp ((3 * Real.log (d : ℝ)) * k) *
          SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) := by
    have h1 := Probe3LEVELS.n5_exp_of_poly hC hd1 hZ5_nn hlog hpoly
    intro k
    simpa [Cexp, show 2 * Real.log (d : ℝ) + Real.log (d : ℝ) = 3 * Real.log (d : ℝ) by ring] using h1 k
  have hcap := Probe3LEVELS.cap_count (fun p : Fin (t + 1) => SC.Phi.Geo3.aPlus P.GS (bbOf P w) t p.1)
    (by omega : 0 < Cp) hCexp (by positivity) hZ5_nn hexp h
  have hcard : (((I.filter (fun i => (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).F i < (h : ℕ∞))).card : ℕ) : ℝ) ≤
      (m0 : ℝ) * ∑ p : Fin (t + 1),
        Probe3LEVELS.ind (SC.Phi.Geo3.capFi P.GS (bbOf P w) Cp t p.1 ≤ (h : ℕ∞)) := by
    let piv : {i : src.ι // i ∈ I} → Fin (t + 1) := fun i => ⟨src.rows.pos i.1, Nat.lt_succ_of_le (hpos i.1 i.2)⟩
    have hm : ∀ p : Fin (t + 1), ∑ i : {i : src.ι // i ∈ I}, Probe3LEVELS.ind (piv i = p) ≤ (m0 : ℝ) := by
      intro p
      have h1 : ∑ i : {i : src.ι // i ∈ I}, Probe3LEVELS.ind (piv i = p) =
          ((I.filter (fun i => src.rows.pos i = p.1)).card : ℝ) := by
        classical
        rw [sum_ind_eq_card, Nat.cast_inj]
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          exact mem_filter.2 ⟨i.2, congrArg Fin.val (mem_filter.1 hi).2⟩
        · intro _ _ _ _ h1; exact Subtype.ext h1
        · intro i hi
          have hi' := mem_filter.1 hi
          exact ⟨⟨i, hi'.1⟩, mem_filter.2 ⟨mem_univ _, Fin.ext hi'.2⟩, rfl⟩
      rw [h1]; exact_mod_cast hmult p.1
    have hrm := Probe3LEVELS.rows_le_mult piv hm
      (fun p => Probe3LEVELS.ind (SC.Phi.Geo3.capFi P.GS (bbOf P w) Cp t p.1 ≤ (h : ℕ∞)))
      (fun _ => by unfold Probe3LEVELS.ind; split_ifs <;> norm_num)
    have hlhs : (((I.filter (fun i => (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).F i < (h : ℕ∞))).card : ℕ) : ℝ) ≤
        ∑ i : {i : src.ι // i ∈ I},
          Probe3LEVELS.ind (SC.Phi.Geo3.capFi P.GS (bbOf P w) Cp t (piv i).1 ≤ (h : ℕ∞)) := by
      have heq : (((I.filter (fun i => (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).F i < (h : ℕ∞))).card : ℕ) : ℝ) =
          ∑ i : {i : src.ι // i ∈ I},
            Probe3LEVELS.ind (SC.Phi.Geo3.capFi P.GS (bbOf P w) Cp t (piv i).1 < (h : ℕ∞)) := by
        classical
        rw [sum_ind_eq_card, Nat.cast_inj]
        refine Finset.card_bij (fun i hi => ⟨i, (mem_filter.1 hi).1⟩) ?_ ?_ ?_
        · intro i hi; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
        · intro _ _ _ _ h1; exact congrArg Subtype.val h1
        · intro i hi; exact ⟨i.1, mem_filter.2 ⟨i.2, (mem_filter.1 hi).2⟩, rfl⟩
      rw [heq]
      exact sum_le_sum fun i _ => Probe3LEVELS.ind_mono le_of_lt
    exact hlhs.trans hrm
  calc (((I.filter (fun i => (sysOf P.GS (bbOf P w) t Cm Cp M Nst src).F i < (h : ℕ∞))).card : ℕ) : ℝ)
      ≤ (m0 : ℝ) * (Cexp * Real.exp (3 * Real.log (d : ℝ) / (Cp : ℝ) * h) *
          SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t)) :=
        hcard.trans (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _))
    _ ≤ (m0 : ℝ) * Cexp * Real.exp (bp * h) * Probe2A5.zWord P Zfam w := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr

end CritFPTAS.ConcreteEU4.N
