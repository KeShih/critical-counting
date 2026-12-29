import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCLargeN_lg_l7
import CritFPTAS.SCCutsPreN_p8

/-!
# CUTS-SPARSE node [H10-BALL]: proof of `H10BallStmt` (`heat.md`:(H10), `cuts.md`:232)

Proves `CritFPTAS.SCCutsSparse.N.h10_ball_proof`, verbatim the frozen statement of `N.h10_ball`
(`SCCutsSparseNodes.lean:57`), via `SCHeat.heat_H10` and the `SCLarge.LgL7Aux` ball–tree bridge.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N.H10BallAux

open CritFPTAS CritFPTAS.SCCutsSparse CritFPTAS.SCLarge.LgL7Aux

/-! ## Section 1: Reduction of `pinLaw (muC G d) S σ0` to `hcMu G lam'` -/

section PinReduce

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Set the spins in `S1` to occupied (`true`). -/
def addS1 (S1 : Finset V) (τ' : V → Bool) : V → Bool :=
  fun v => if v ∈ S1 then true else τ' v

/-- Set the spins in `S1` to vacant (`false`). -/
def subS1 (S1 : Finset V) (τ : V → Bool) : V → Bool :=
  fun v => if v ∈ S1 then false else τ v

/-- Critical activity off `S ∪ N(S1)`, zero on `S ∪ N(S1)`. -/
def pinLam (d : ℕ) (S : Finset V) (σ0 : V → Bool) (v : V) : ℝ :=
  if v ∈ S ∨ ∃ z ∈ S.filter (fun z => σ0 z = true), G.Adj z v then 0 else lamc d

lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun v _ => hlam v
  · exact le_rfl

lemma hcWeight_false_eq_one (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  unfold SCProb.hcWeight SCProb.occSet
  have hemp : (univ : Finset V).filter (fun _ => false = true) = ∅ := by ext v; simp
  have hind : IsIndep G ∅ := fun a ha => absurd ha (notMem_empty a)
  rw [hemp, if_pos hind, Finset.prod_empty]

lemma sum_hcWeight_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ : V → Bool, SCProb.hcWeight G lam τ := by
  refine lt_of_lt_of_le (by rw [hcWeight_false_eq_one G lam]; exact zero_lt_one)
    (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_univ (fun _ => false)))

lemma pinLam_zero_or_lamc (d : ℕ) (S : Finset V) (σ0 : V → Bool) (v : V) :
    pinLam G d S σ0 v = 0 ∨ pinLam G d S σ0 v = lamc d := by
  unfold pinLam; split_ifs <;> simp

lemma pinLam_nonneg {d : ℕ} (hd : 2 ≤ d) (S : Finset V) (σ0 : V → Bool) (v : V) :
    0 ≤ pinLam G d S σ0 v := by
  rcases pinLam_zero_or_lamc G d S σ0 v with h | h
  · rw [h]
  · rw [h]; exact (lamc_pos hd).le

lemma indep_S1_of_pinMass_pos {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) :
    IsIndep G (S.filter (fun z => σ0 z = true)) := by
  have hZ0 := sum_hcWeight_pos G (lam := fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hex : ∃ τ : V → Bool, (∀ z ∈ S, τ z = σ0 z) ∧ 0 < SCCutsPre.muC G d τ := by
    by_contra hall
    push Not at hall
    have h0 : pinMass (SCCutsPre.muC G d) S σ0 = 0 := by
      unfold pinMass
      refine Finset.sum_eq_zero fun τ _ => ?_
      split_ifs with h
      · exact le_antisymm (hall τ h)
          (div_nonneg (hcWeight_nonneg G (fun _ => (lamc_pos hd).le) τ) hZ0.le)
      · rfl
    linarith
  obtain ⟨τ, hτS, hτpos⟩ := hex
  have hWpos : 0 < SCProb.hcWeight G (fun _ => lamc d) τ := by
    unfold SCCutsPre.muC SCProb.hcMu at hτpos
    exact (div_pos_iff_of_pos_right hZ0).1 hτpos
  have hind : IsIndep G (SCProb.occSet τ) := by
    by_contra hn; unfold SCProb.hcWeight at hWpos; rw [if_neg hn] at hWpos; exact lt_irrefl _ hWpos
  intro a ha b hb
  have ha' : a ∈ SCProb.occSet τ := by
    obtain ⟨haS, ha1⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_univ a, by rw [hτS a haS, ha1]⟩
  have hb' : b ∈ SCProb.occSet τ := by
    obtain ⟨hbS, hb1⟩ := mem_filter.1 hb
    exact mem_filter.2 ⟨mem_univ b, by rw [hτS b hbS, hb1]⟩
  exact hind a ha' b hb'

lemma hcWeight_pinLam_zero_of_occ_S1 (d : ℕ) (S : Finset V) (σ0 : V → Bool) {τ' : V → Bool}
    (h : ∃ z ∈ S.filter (fun z => σ0 z = true), τ' z = true) :
    SCProb.hcWeight G (pinLam G d S σ0) τ' = 0 := by
  obtain ⟨z, hz, hτz⟩ := h
  unfold SCProb.hcWeight
  split_ifs
  · refine Finset.prod_eq_zero (mem_filter.2 ⟨mem_univ z, hτz⟩) ?_
    unfold pinLam; rw [if_pos (Or.inl (mem_filter.1 hz).1)]
  · rfl

lemma hcWeight_addS1 {d : ℕ} {S : Finset V} {σ0 : V → Bool}
    (hS1 : IsIndep G (S.filter (fun z => σ0 z = true))) {τ' : V → Bool}
    (hτ' : ∀ z ∈ S.filter (fun z => σ0 z = true), τ' z = false) :
    (if (∀ z ∈ S, addS1 (S.filter (fun z => σ0 z = true)) τ' z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) (addS1 (S.filter (fun z => σ0 z = true)) τ') else 0) =
      (∏ _z ∈ S.filter (fun z => σ0 z = true), lamc d) *
        SCProb.hcWeight G (pinLam G d S σ0) τ' := by
  set S1 := S.filter (fun z => σ0 z = true)
  by_cases hS0 : ∀ z ∈ S, z ∉ S1 → τ' z = false
  · have hagree : ∀ z ∈ S, addS1 S1 τ' z = σ0 z := by
      intro z hz
      unfold addS1
      by_cases hz1 : z ∈ S1
      · rw [if_pos hz1]; exact (mem_filter.1 hz1).2.symm
      · rw [if_neg hz1, hS0 z hz hz1]
        cases h : σ0 z
        · rfl
        · exact absurd (mem_filter.2 ⟨hz, h⟩) hz1
    rw [if_pos hagree]
    have hocc : SCProb.occSet (addS1 S1 τ') = S1 ∪ SCProb.occSet τ' := by
      ext v
      simp only [SCProb.occSet, addS1, mem_filter, mem_univ, true_and, mem_union]
      by_cases hv : v ∈ S1 <;> simp [hv]
    have hdisj : Disjoint S1 (SCProb.occSet τ') := by
      rw [Finset.disjoint_left]
      intro z hzS1 hzO
      have := (mem_filter.1 hzO).2
      rw [hτ' z hzS1] at this; exact Bool.false_ne_true this
    by_cases hcross : ∃ v ∈ SCProb.occSet τ', ∃ z ∈ S1, G.Adj z v
    · obtain ⟨v, hvO, z, hz1, hadj⟩ := hcross
      have hnotI : ¬ IsIndep G (SCProb.occSet (addS1 S1 τ')) := by
        rw [hocc]
        intro hI
        exact hI z (mem_union_left _ hz1) v (mem_union_right _ hvO) hadj
      have hW0 : SCProb.hcWeight G (pinLam G d S σ0) τ' = 0 := by
        unfold SCProb.hcWeight
        split_ifs
        · refine Finset.prod_eq_zero hvO ?_
          unfold pinLam; rw [if_pos (Or.inr ⟨z, hz1, hadj⟩)]
        · rfl
      rw [hW0, mul_zero]
      unfold SCProb.hcWeight
      rw [if_neg hnotI]
    · push Not at hcross
      have hlam_eq : ∀ v ∈ SCProb.occSet τ', pinLam G d S σ0 v = lamc d := by
        intro v hvO
        have hτv : τ' v = true := (mem_filter.1 hvO).2
        unfold pinLam
        rw [if_neg]
        rintro (hvS | ⟨z, hz1, hadj⟩)
        · by_cases hv1 : v ∈ S1
          · rw [hτ' v hv1] at hτv; exact Bool.false_ne_true hτv
          · rw [hS0 v hvS hv1] at hτv; exact Bool.false_ne_true hτv
        · exact hcross v hvO z hz1 hadj
      have hind_iff : IsIndep G (SCProb.occSet (addS1 S1 τ')) ↔ IsIndep G (SCProb.occSet τ') := by
        rw [hocc]
        constructor
        · intro h a ha b hb
          exact h a (mem_union_right _ ha) b (mem_union_right _ hb)
        · intro h a ha b hb hadj
          rcases mem_union.1 ha with ha1 | haO <;> rcases mem_union.1 hb with hb1 | hbO
          · exact hS1 a ha1 b hb1 hadj
          · exact hcross b hbO a ha1 hadj
          · exact hcross a haO b hb1 hadj.symm
          · exact h a haO b hbO hadj
      unfold SCProb.hcWeight
      by_cases hI : IsIndep G (SCProb.occSet τ')
      · rw [if_pos (hind_iff.2 hI), if_pos hI, hocc, Finset.prod_union hdisj,
          Finset.prod_congr rfl fun v hv => (hlam_eq v hv).symm]
      · rw [if_neg (mt hind_iff.1 hI), if_neg hI, mul_zero]
  · push Not at hS0
    obtain ⟨z, hzS, hznot1, hτz⟩ := hS0
    have hτz' : τ' z = true := by cases h : τ' z <;> simp_all
    have hσz : σ0 z = false := by
      cases h : σ0 z
      · rfl
      · exact absurd (mem_filter.2 ⟨hzS, h⟩) hznot1
    have hnot : ¬ (∀ w ∈ S, addS1 S1 τ' w = σ0 w) := by
      intro hall
      have := hall z hzS
      unfold addS1 at this
      rw [if_neg hznot1, hτz', hσz] at this
      exact Bool.noConfusion this
    have hW0 : SCProb.hcWeight G (pinLam G d S σ0) τ' = 0 := by
      unfold SCProb.hcWeight
      split_ifs
      · refine Finset.prod_eq_zero (mem_filter.2 ⟨mem_univ z, hτz'⟩) ?_
        unfold pinLam; rw [if_pos (Or.inl hzS)]
      · rfl
    rw [if_neg hnot, hW0, mul_zero]

lemma pinLaw_zero_of_not_FP (d : ℕ) (S : Finset V) (σ0 : V → Bool) {τ : V → Bool}
    (h : ∃ z ∈ S.filter (fun z => σ0 z = true), τ z = false) :
    pinLaw (SCCutsPre.muC G d) S σ0 τ = 0 := by
  obtain ⟨z, hz, hτz⟩ := h
  obtain ⟨hzS, hσz⟩ := mem_filter.1 hz
  unfold pinLaw
  rw [if_neg]
  intro hall
  have := hall z hzS
  rw [hτz, hσz] at this
  exact Bool.false_ne_true this

lemma hcMu_pinLam_zero_of_not_F' (d : ℕ) (S : Finset V) (σ0 : V → Bool) {τ' : V → Bool}
    (h : ∃ z ∈ S.filter (fun z => σ0 z = true), τ' z = true) :
    SCProb.hcMu G (pinLam G d S σ0) τ' = 0 := by
  unfold SCProb.hcMu
  rw [hcWeight_pinLam_zero_of_occ_S1 G d S σ0 h, zero_div]

/-- Bijection between sums over `{τ | ∀ z ∈ S1, τ z = true}` and `{τ' | ∀ z ∈ S1, τ' z = false}`. -/
lemma sum_FP_eq_sum_F' (S1 : Finset V) (F : (V → Bool) → ℝ) :
    ∑ τ ∈ (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ S1, τ z = true), F τ =
      ∑ τ' ∈ (univ : Finset (V → Bool)).filter (fun τ' => ∀ z ∈ S1, τ' z = false),
        F (addS1 S1 τ') := by
  refine Finset.sum_nbij' (subS1 S1) (addS1 S1) ?_ ?_ ?_ ?_ ?_
  · intro τ _
    exact mem_filter.2 ⟨mem_univ _, fun z hz => by simp [subS1, hz]⟩
  · intro τ' _
    exact mem_filter.2 ⟨mem_univ _, fun z hz => by simp [addS1, hz]⟩
  · intro τ hτ
    have hτ1 := (mem_filter.1 hτ).2
    funext v
    by_cases hv : v ∈ S1
    · simp [addS1, hv, hτ1 v hv]
    · simp [addS1, subS1, hv]
  · intro τ' hτ'
    have hτ'1 := (mem_filter.1 hτ').2
    funext v
    by_cases hv : v ∈ S1
    · simp [subS1, hv, hτ'1 v hv]
    · simp [subS1, addS1, hv]
  · intro τ hτ
    have hτ1 := (mem_filter.1 hτ).2
    congr 1
    funext v
    by_cases hv : v ∈ S1
    · simp [addS1, hv, hτ1 v hv]
    · simp [addS1, subS1, hv]

lemma pinLaw_addS1_eq {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) {τ' : V → Bool}
    (hτ' : ∀ z ∈ S.filter (fun z => σ0 z = true), τ' z = false) :
    pinLaw (SCCutsPre.muC G d) S σ0 (addS1 (S.filter (fun z => σ0 z = true)) τ') =
      SCProb.hcMu G (pinLam G d S σ0) τ' := by
  set S1 := S.filter (fun z => σ0 z = true)
  set Z0 := ∑ ρ : V → Bool, SCProb.hcWeight G (fun _ => lamc d) ρ
  set Z' := ∑ ρ : V → Bool, SCProb.hcWeight G (pinLam G d S σ0) ρ
  set P1 := ∏ _z ∈ S1, lamc d
  have hS1 := indep_S1_of_pinMass_pos G hd hmass
  have hZ0 : 0 < Z0 := sum_hcWeight_pos G (fun _ => (lamc_pos hd).le)
  have hZ' : 0 < Z' := sum_hcWeight_pos G (pinLam_nonneg G hd S σ0)
  have hP1 : 0 < P1 := Finset.prod_pos fun _ _ => lamc_pos hd
  have hmass_eq : pinMass (SCCutsPre.muC G d) S σ0 = P1 * Z' / Z0 := by
    unfold pinMass SCCutsPre.muC SCProb.hcMu
    have h1 : (∑ τ : V → Bool, if (∀ z ∈ S, τ z = σ0 z) then
          SCProb.hcWeight G (fun _ => lamc d) τ / Z0 else 0) =
        (∑ τ ∈ (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ S1, τ z = true),
          if (∀ z ∈ S, τ z = σ0 z) then SCProb.hcWeight G (fun _ => lamc d) τ else 0) / Z0 := by
      have e0 : ∀ τ : V → Bool, (if (∀ z ∈ S, τ z = σ0 z) then
            SCProb.hcWeight G (fun _ => lamc d) τ / Z0 else 0) =
          (if (∀ z ∈ S, τ z = σ0 z) then SCProb.hcWeight G (fun _ => lamc d) τ else 0) / Z0 :=
        fun τ => by split_ifs <;> simp
      simp_rw [e0]
      rw [← Finset.sum_div]
      congr 1
      refine (Finset.sum_subset
        (Finset.filter_subset (fun τ : V → Bool => ∀ z ∈ S1, τ z = true) univ) fun τ _ hnot => ?_).symm
      simp only [mem_filter, mem_univ, true_and, not_forall] at hnot
      obtain ⟨z, hz1, hne⟩ := hnot
      have hτz : τ z = false := by cases h : τ z <;> simp_all
      have hbad : ¬ (∀ w ∈ S, τ w = σ0 w) := by
        intro hall
        have := hall z (mem_filter.1 hz1).1
        rw [hτz, (mem_filter.1 hz1).2] at this
        exact Bool.false_ne_true this
      simp [hbad]
    rw [h1, sum_FP_eq_sum_F']
    have h2 : ∑ ρ ∈ (univ : Finset (V → Bool)).filter (fun ρ => ∀ z ∈ S1, ρ z = false),
          (if (∀ z ∈ S, addS1 S1 ρ z = σ0 z) then
            SCProb.hcWeight G (fun _ => lamc d) (addS1 S1 ρ) else 0) = P1 * Z' := by
      have hc : ∑ ρ ∈ (univ : Finset (V → Bool)).filter (fun ρ => ∀ z ∈ S1, ρ z = false),
            (if (∀ z ∈ S, addS1 S1 ρ z = σ0 z) then
              SCProb.hcWeight G (fun _ => lamc d) (addS1 S1 ρ) else 0) =
          ∑ ρ ∈ (univ : Finset (V → Bool)).filter (fun ρ => ∀ z ∈ S1, ρ z = false),
            P1 * SCProb.hcWeight G (pinLam G d S σ0) ρ :=
        Finset.sum_congr rfl fun ρ hρ => hcWeight_addS1 G hS1 (mem_filter.1 hρ).2
      rw [hc, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_subset
        (Finset.filter_subset (fun ρ : V → Bool => ∀ z ∈ S1, ρ z = false) univ) fun ρ _ hnot => ?_
      simp only [mem_filter, mem_univ, true_and, not_forall] at hnot
      obtain ⟨z, hz1, hne⟩ := hnot
      exact hcWeight_pinLam_zero_of_occ_S1 G d S σ0 ⟨z, hz1, by cases h : ρ z <;> simp_all⟩
    rw [h2]
  have hstep := hcWeight_addS1 G (d := d) hS1 hτ'
  unfold pinLaw
  rw [hmass_eq]
  unfold SCCutsPre.muC SCProb.hcMu
  change (if (∀ z ∈ S, addS1 S1 τ' z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) (addS1 S1 τ') / Z0 / (P1 * Z' / Z0) else 0) =
    SCProb.hcWeight G (pinLam G d S σ0) τ' / Z'
  have e : (if (∀ z ∈ S, addS1 S1 τ' z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) (addS1 S1 τ') / Z0 / (P1 * Z' / Z0) else 0) =
    (if (∀ z ∈ S, addS1 S1 τ' z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) (addS1 S1 τ') else 0) / (P1 * Z') := by
    split_ifs
    · rw [div_div_div_cancel_right₀ hZ0.ne']
    · simp
  rw [e, hstep, mul_div_mul_left _ _ hP1.ne']

lemma sum_pinLaw_eq {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) (h : (V → Bool) → ℝ) :
    ∑ τ : V → Bool, pinLaw (SCCutsPre.muC G d) S σ0 τ * h τ =
      ∑ τ' : V → Bool, SCProb.hcMu G (pinLam G d S σ0) τ' *
        h (addS1 (S.filter (fun z => σ0 z = true)) τ') := by
  set S1 := S.filter (fun z => σ0 z = true)
  have h1 : ∑ τ : V → Bool, pinLaw (SCCutsPre.muC G d) S σ0 τ * h τ =
      ∑ τ ∈ (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ S1, τ z = true),
        pinLaw (SCCutsPre.muC G d) S σ0 τ * h τ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hnot => ?_).symm
    simp only [mem_filter, mem_univ, true_and, not_forall] at hnot
    obtain ⟨z, hz1, hne⟩ := hnot
    rw [pinLaw_zero_of_not_FP G d S σ0 ⟨z, hz1, by cases h' : τ z <;> simp_all⟩, zero_mul]
  have h2 : ∑ τ' : V → Bool, SCProb.hcMu G (pinLam G d S σ0) τ' * h (addS1 S1 τ') =
      ∑ τ' ∈ (univ : Finset (V → Bool)).filter (fun τ' => ∀ z ∈ S1, τ' z = false),
        SCProb.hcMu G (pinLam G d S σ0) τ' * h (addS1 S1 τ') := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun τ' _ hnot => ?_).symm
    simp only [mem_filter, mem_univ, true_and, not_forall] at hnot
    obtain ⟨z, hz1, hne⟩ := hnot
    rw [hcMu_pinLam_zero_of_not_F' G d S σ0 ⟨z, hz1, by cases h' : τ' z <;> simp_all⟩, zero_mul]
  rw [h1, h2, sum_FP_eq_sum_F']
  exact Finset.sum_congr rfl fun τ' hτ' => by
    rw [pinLaw_addS1_eq G hd hmass (mem_filter.1 hτ').2]

lemma Ex_tilt_pinLaw_congr {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) (g h h' : (V → Bool) → ℝ)
    (heq : ∀ τ' : V → Bool, (∀ z ∈ S.filter (fun z => σ0 z = true), τ' z = false) →
      h (addS1 (S.filter (fun z => σ0 z = true)) τ') = h' τ') :
    SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g) h =
      SCCutsPre.Ex (SCProb.tilt (SCProb.hcMu G (pinLam G d S σ0))
        (fun τ' => g (addS1 (S.filter (fun z => σ0 z = true)) τ'))) h' := by
  set S1 := S.filter (fun z => σ0 z = true)
  set g' : (V → Bool) → ℝ := fun τ' => g (addS1 S1 τ')
  have hZ : ∑ τ : V → Bool, pinLaw (SCCutsPre.muC G d) S σ0 τ * Real.exp (g τ) =
      ∑ τ' : V → Bool, SCProb.hcMu G (pinLam G d S σ0) τ' * Real.exp (g' τ') :=
    sum_pinLaw_eq G hd hmass (fun τ => Real.exp (g τ))
  have hnum : ∑ τ : V → Bool, pinLaw (SCCutsPre.muC G d) S σ0 τ * (Real.exp (g τ) * h τ) =
      ∑ τ' : V → Bool, SCProb.hcMu G (pinLam G d S σ0) τ' * (Real.exp (g' τ') * h' τ') := by
    rw [sum_pinLaw_eq G hd hmass (fun τ => Real.exp (g τ) * h τ)]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    by_cases hF : ∀ z ∈ S1, τ' z = false
    · rw [heq τ' hF]
    · push Not at hF
      obtain ⟨z, hz1, hne⟩ := hF
      rw [hcMu_pinLam_zero_of_not_F' G d S σ0 ⟨z, hz1, by cases h' : τ' z <;> simp_all⟩,
        zero_mul, zero_mul]
  unfold SCCutsPre.Ex SCProb.tilt
  have e1 : ∑ τ, pinLaw (SCCutsPre.muC G d) S σ0 τ * Real.exp (g τ) /
        (∑ ω, pinLaw (SCCutsPre.muC G d) S σ0 ω * Real.exp (g ω)) * h τ =
      (∑ τ, pinLaw (SCCutsPre.muC G d) S σ0 τ * (Real.exp (g τ) * h τ)) /
        (∑ ω, pinLaw (SCCutsPre.muC G d) S σ0 ω * Real.exp (g ω)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ => by ring
  have e2 : ∑ τ', SCProb.hcMu G (pinLam G d S σ0) τ' * Real.exp (g' τ') /
        (∑ ω', SCProb.hcMu G (pinLam G d S σ0) ω' * Real.exp (g' ω')) * h' τ' =
      (∑ τ', SCProb.hcMu G (pinLam G d S σ0) τ' * (Real.exp (g' τ') * h' τ')) /
        (∑ ω', SCProb.hcMu G (pinLam G d S σ0) ω' * Real.exp (g' ω')) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ' _ => by ring
  rw [e1, e2, hnum, hZ]

lemma condE_pinLaw_addS1 {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) (B : Finset V) (h : (V → Bool) → ℝ)
    {τ' : V → Bool} (hτ' : ∀ z ∈ S.filter (fun z => σ0 z = true), τ' z = false) :
    SCCutsPre.condE (pinLaw (SCCutsPre.muC G d) S σ0) B h
        (addS1 (S.filter (fun z => σ0 z = true)) τ') =
      SCCutsPre.condE (SCProb.hcMu G (pinLam G d S σ0)) B
        (fun ρ => h (addS1 (S.filter (fun z => σ0 z = true)) ρ)) τ' := by
  set S1 := S.filter (fun z => σ0 z = true)
  have hiff : ∀ ρ : V → Bool, (∀ z ∈ S1, ρ z = false) →
      ((∀ y ∈ B, addS1 S1 ρ y = addS1 S1 τ' y) ↔ (∀ y ∈ B, ρ y = τ' y)) := fun ρ hρ =>
    forall₂_congr fun y _ => by
      unfold addS1
      by_cases hy : y ∈ S1
      · simp [hy, hρ y hy, hτ' y hy]
      · simp [hy]
  have hnum : (∑ τ, if (∀ y ∈ B, τ y = addS1 S1 τ' y) then
        pinLaw (SCCutsPre.muC G d) S σ0 τ * h τ else 0) =
      (∑ ρ, if (∀ y ∈ B, ρ y = τ' y) then
        SCProb.hcMu G (pinLam G d S σ0) ρ * h (addS1 S1 ρ) else 0) := by
    have e1 : (∑ τ, if (∀ y ∈ B, τ y = addS1 S1 τ' y) then
          pinLaw (SCCutsPre.muC G d) S σ0 τ * h τ else 0) =
        ∑ τ, pinLaw (SCCutsPre.muC G d) S σ0 τ *
          (if (∀ y ∈ B, τ y = addS1 S1 τ' y) then h τ else 0) :=
      Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [e1, sum_pinLaw_eq G hd hmass]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hρ : ∀ z ∈ S1, ρ z = false
    · by_cases hB : ∀ y ∈ B, ρ y = τ' y
      · rw [if_pos ((hiff ρ hρ).2 hB), if_pos hB]
      · rw [if_neg (mt (hiff ρ hρ).1 hB), if_neg hB, mul_zero]
    · push Not at hρ
      obtain ⟨z, hz1, hne⟩ := hρ
      rw [hcMu_pinLam_zero_of_not_F' G d S σ0 ⟨z, hz1, by cases h' : ρ z <;> simp_all⟩]
      simp
  have hden : (∑ τ, if (∀ y ∈ B, τ y = addS1 S1 τ' y) then
        pinLaw (SCCutsPre.muC G d) S σ0 τ else 0) =
      (∑ ρ, if (∀ y ∈ B, ρ y = τ' y) then SCProb.hcMu G (pinLam G d S σ0) ρ else 0) := by
    have e1 : (∑ τ, if (∀ y ∈ B, τ y = addS1 S1 τ' y) then
          pinLaw (SCCutsPre.muC G d) S σ0 τ else 0) =
        ∑ τ, pinLaw (SCCutsPre.muC G d) S σ0 τ *
          (if (∀ y ∈ B, τ y = addS1 S1 τ' y) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [e1, sum_pinLaw_eq G hd hmass]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hρ : ∀ z ∈ S1, ρ z = false
    · by_cases hB : ∀ y ∈ B, ρ y = τ' y
      · rw [if_pos ((hiff ρ hρ).2 hB), if_pos hB, mul_one]
      · rw [if_neg (mt (hiff ρ hρ).1 hB), if_neg hB, mul_zero]
    · push Not at hρ
      obtain ⟨z, hz1, hne⟩ := hρ
      rw [hcMu_pinLam_zero_of_not_F' G d S σ0 ⟨z, hz1, by cases h' : ρ z <;> simp_all⟩]
      simp
  unfold SCCutsPre.condE
  rw [hnum, hden]

lemma flipDiff_pinLaw_addS1 {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {σ0 : V → Bool}
    (hmass : 0 < pinMass (SCCutsPre.muC G d) S σ0) (g : (V → Bool) → ℝ) (u : V)
    {τ' : V → Bool} (hτ' : ∀ z ∈ S.filter (fun z => σ0 z = true), τ' z = false) :
    SCCutsPre.flipDiff (pinLaw (SCCutsPre.muC G d) S σ0) g u
        (addS1 (S.filter (fun z => σ0 z = true)) τ') =
      SCCutsPre.flipDiff (SCProb.hcMu G (pinLam G d S σ0))
        (fun ρ => g (addS1 (S.filter (fun z => σ0 z = true)) ρ)) u τ' := by
  set S1 := S.filter (fun z => σ0 z = true)
  unfold SCCutsPre.flipDiff
  by_cases hu : u ∈ S1
  · have h1 : pinLaw (SCCutsPre.muC G d) S σ0 (Function.update (addS1 S1 τ') u false) = 0 :=
      pinLaw_zero_of_not_FP G d S σ0 ⟨u, hu, by simp⟩
    have h2 : SCProb.hcMu G (pinLam G d S σ0) (Function.update τ' u true) = 0 :=
      hcMu_pinLam_zero_of_not_F' G d S σ0 ⟨u, hu, by simp⟩
    rw [if_neg (by rw [h1]; simp), if_neg (by rw [h2]; simp)]
  · have hupd : ∀ b : Bool, Function.update (addS1 S1 τ') u b = addS1 S1 (Function.update τ' u b) :=
      fun b => by
        funext v
        by_cases hvu : v = u
        · subst hvu; simp [addS1, hu]
        · simp [Function.update_of_ne hvu, addS1]
    have hF : ∀ b : Bool, ∀ z ∈ S1, Function.update τ' u b z = false := fun b z hz => by
      have hne : z ≠ u := fun h => hu (h ▸ hz)
      rw [Function.update_of_ne hne, hτ' z hz]
    rw [hupd true, hupd false, pinLaw_addS1_eq G hd hmass (hF true),
      pinLaw_addS1_eq G hd hmass (hF false)]

end PinReduce

/-! ## Section 2: Full ball geometry, free-site tree, and Markov factorization -/

section BallTree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (d : ℕ) (σs : Walks.SlotLabel G d)

/-- Free interior words of the full ball under exterior `ξ` and activity `lam'`. -/
def Sfree (lam' : V → ℝ) (x : V) (s : ℕ) (ξ : V → Bool) : Finset (List (Fin (d + 1))) :=
  (SCHeat.pinS (ballS G d σs (fun _ => lamc d) x s) (ballP G d σs (fun _ => lamc d) x s)
    (walkFrom G d σs x) ξ).filter (fun γ => lam' (walkFrom G d σs x γ) ≠ 0)

lemma ballS_image_eq_ballInt {d : ℕ} (hd : 2 ≤ d) (σs : Walks.SlotLabel G d) (x : V) (s : ℕ) :
    (ballS G d σs (fun _ => lamc d) x s).image (walkFrom G d σs x) = ballInt G x s := by
  have hl : lamc d ≠ 0 := (lamc_pos hd).ne'
  ext v
  simp only [mem_image, ballS, pGood, ballInt, mem_filter]
  constructor
  · rintro ⟨γ, ⟨p, ⟨hpf, hlen, -⟩, rfl⟩, rfl⟩
    exact ⟨p, ⟨hpf, hlen⟩,
      (walkFrom_pathWord G d σs p x (Walks.mem_pfrom.1 hpf).1 (Walks.mem_pfrom.1 hpf).2.2).symm⟩
  · rintro ⟨p, ⟨hpf, hlen⟩, rfl⟩
    exact ⟨pathWord G d σs p, ⟨p, ⟨hpf, hlen, fun _ _ => hl⟩, rfl⟩,
      walkFrom_pathWord G d σs p x (Walks.mem_pfrom.1 hpf).1 (Walks.mem_pfrom.1 hpf).2.2⟩

lemma ballS_dist_eq_length {d : ℕ} (σs : Walks.SlotLabel G d) {x : V} {s : ℕ}
    (hball : SCCutsPre.FullBall G d x s) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ ballS G d σs (fun _ => lamc d) x s) :
    G.dist x (walkFrom G d σs x γ) = γ.length := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  obtain ⟨hpf, hplen, -⟩ := mem_filter.1 hp
  obtain ⟨phd, pnd, pch⟩ := Walks.mem_pfrom.1 hpf
  have hpne : p ≠ [] := by rintro rfl; simp at phd
  have hlast : walkFrom G d σs x (pathWord G d σs p) = p.getLastD x :=
    walkFrom_pathWord G d σs p x phd pch
  have h1 : p.head hpne = x := by
    rw [List.head?_eq_some_head hpne] at phd; exact Option.some.inj phd
  have h2 : p.getLast hpne = p.getLastD x := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne]; rfl
  let w0 : G.Walk x (p.getLastD x) := (SimpleGraph.Walk.ofSupport p hpne pch).copy h1 h2
  have hw0_len : w0.length = p.length - 1 := by
    simp only [w0, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  have hdist_le : G.dist x (p.getLastD x) ≤ p.length - 1 := hw0_len ▸ SimpleGraph.dist_le w0
  have hreach : G.Reachable x (p.getLastD x) := ⟨w0⟩
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  let q := w.toPath
  have hq_len_le : q.1.length ≤ G.dist x (p.getLastD x) :=
    hw ▸ SimpleGraph.Walk.length_bypass_le_length w
  have hq_pf : q.1.support ∈ Walks.pfrom G x := Walks.mem_pfrom.2
    ⟨by rw [List.head?_eq_some_head q.1.support_ne_nil, q.1.head_support],
     q.2.support_nodup, q.1.isChain_adj_support⟩
  have hq_supp_len : q.1.support.length = q.1.length + 1 := q.1.length_support
  have hq_last : q.1.support.getLastD x = p.getLastD x := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast q.1.support_ne_nil,
      q.1.getLast_support]; rfl
  have hqp : q.1.support = p :=
    hball.2 q.1.support hq_pf p hpf (by omega) (by omega) hq_last
  have hpl : p.length = q.1.length + 1 := (congrArg List.length hqp).symm.trans hq_supp_len
  rw [hlast, pathWord_length]
  omega

lemma Sfree_heatTree {d : ℕ} (hd : 2 ≤ d) (σs : Walks.SlotLabel G d) (lam' : V → ℝ)
    {x : V} {s : ℕ} (hs : 1 ≤ s) (ξ : V → Bool) :
    SCHeat.HeatTree d (lamc d) (Sfree G d σs lam' x s ξ) (fun _ => lamc d) := by
  have hlamAll : SCCutsPre.LamOK d (lamc d) (fun _ : V => lamc d) := fun _ => Or.inr ⟨le_rfl, le_rfl⟩
  have hPT := ball_pinTree G d σs (z := x) hlamAll hs (lamc_pos hd).ne'
  refine ⟨hPT.card_le, fun v hv => ?_, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  refine (Finset.card_le_card fun i hi => ?_).trans (hPT.branch v hv)
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact mem_union_left _ ((Finset.filter_subset _ _) ((Finset.filter_subset _ _) hi))

lemma hcWeight_lam'_eq_ite {d : ℕ} {lam' : V → ℝ}
    (hlam' : ∀ v, lam' v = 0 ∨ lam' v = lamc d) (τ' : V → Bool) :
    SCProb.hcWeight G lam' τ' =
      if (∀ v ∈ SCProb.occSet τ', lam' v ≠ 0) then
        SCProb.hcWeight G (fun _ => lamc d) τ' else 0 := by
  unfold SCProb.hcWeight
  by_cases hI : IsIndep G (SCProb.occSet τ')
  · rw [if_pos hI, if_pos hI]
    by_cases hnz : ∀ v ∈ SCProb.occSet τ', lam' v ≠ 0
    · rw [if_pos hnz]
      refine Finset.prod_congr rfl fun v hv => ?_
      rcases hlam' v with h0 | hc
      · exact absurd h0 (hnz v hv)
      · exact hc
    · rw [if_neg hnz]
      push Not at hnz
      obtain ⟨v, hv, h0⟩ := hnz
      exact Finset.prod_eq_zero hv h0
  · rw [if_neg hI, if_neg hI, ite_self]

lemma hcWeight_combineCfg_lam' {d : ℕ} (σs : Walks.SlotLabel G d) {lam' : V → ℝ}
    (hlam' : ∀ v, lam' v = 0 ∨ lam' v = lamc d) {x : V} {s : ℕ} (hs : 1 ≤ s)
    (hball : SCCutsPre.FullBall G d x s) {ξ : V → Bool}
    (hξ : ∀ v ∈ (ballS G d σs (fun _ => lamc d) x s).image (walkFrom G d σs x), ξ v = false)
    {I : Finset (List (Fin (d + 1)))} (hI : I ⊆ ballS G d σs (fun _ => lamc d) x s) :
    SCProb.hcWeight G lam'
        (combineCfg d (ballS G d σs (fun _ => lamc d) x s) (walkFrom G d σs x) ξ I) =
      SCProb.hcWeight G lam' ξ *
        (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) then
          ∏ _γ ∈ I, lamc d else 0) := by
  set S0 := ballS G d σs (fun _ => lamc d) x s
  set P0 := ballP G d σs (fun _ => lamc d) x s
  set lab := walkFrom G d σs x
  rw [hcWeight_lam'_eq_ite G hlam', hcWeight_lam'_eq_ite G hlam',
    hcWeight_combineCfg G d σs hs hball hξ hI, occSet_combineCfg d hI hξ]
  have hocc_iff : (∀ v ∈ I.image lab ∪ SCProb.occSet ξ, lam' v ≠ 0) ↔
      (∀ γ ∈ I, lam' (lab γ) ≠ 0) ∧ (∀ v ∈ SCProb.occSet ξ, lam' v ≠ 0) := by
    constructor
    · intro h
      exact ⟨fun γ hγ => h (lab γ) (mem_union_left _ (mem_image_of_mem lab hγ)),
        fun v hv => h v (mem_union_right _ hv)⟩
    · rintro ⟨h1, h2⟩ v hv
      rcases mem_union.1 hv with hI' | hξ'
      · obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hI'; exact h1 γ hγ
      · exact h2 v hξ'
  have hind_iff : I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) ↔
      I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S0 P0 lab ξ) ∧
        (∀ γ ∈ I, lam' (lab γ) ≠ 0) := by
    simp only [SCAn.Poisson.mem_indepSets_iff, Sfree, Finset.subset_iff, mem_filter]
    constructor
    · rintro ⟨hsub, hind⟩
      exact ⟨⟨fun γ hγ => (hsub hγ).1, hind⟩, fun γ hγ => (hsub hγ).2⟩
    · rintro ⟨⟨hsub, hind⟩, hnz⟩
      exact ⟨fun γ hγ => ⟨hsub hγ, hnz γ hγ⟩, hind⟩
  by_cases h1 : ∀ γ ∈ I, lam' (lab γ) ≠ 0 <;>
    by_cases h2 : ∀ v ∈ SCProb.occSet ξ, lam' v ≠ 0 <;>
    by_cases h3 : I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS S0 P0 lab ξ)
  · rw [if_pos (hocc_iff.2 ⟨h1, h2⟩), if_pos h3, if_pos h2, if_pos (hind_iff.2 ⟨h3, h1⟩)]
  · rw [if_pos (hocc_iff.2 ⟨h1, h2⟩), if_neg h3, if_pos h2, if_neg (mt hind_iff.1 (by tauto)),
      mul_zero]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_neg h2, zero_mul]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_neg h2, zero_mul]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_pos h2, if_neg (mt hind_iff.1 (by tauto)), mul_zero]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_pos h2, if_neg (mt hind_iff.1 (by tauto)), mul_zero]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_neg h2, zero_mul]
  · rw [if_neg (mt hocc_iff.1 (by tauto)), if_neg h2, zero_mul]

lemma Yrow_addS1_combineCfg {d : ℕ} (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {a x : V} {s : ℕ} (hs : 2 ≤ s) (hax : G.Adj a x) (hball : SCCutsPre.FullBall G d x s)
    (S1 : Finset V) (ξ : V → Bool) {I : Finset (List (Fin (d + 1)))}
    (hI : I ⊆ ballS G d σs (fun _ => lamc d) x s) :
    SCCutsPre.Yrow (SCCutsPre.muC G d) a x
        (addS1 S1 (combineCfg d (ballS G d σs (fun _ => lamc d) x s) (walkFrom G d σs x) ξ I)) =
      (SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - if a ∈ S1 then 1 else 0) -
          if x ∈ S1 then 1 else 0) +
        SCHeat.linObs (if x ∈ S1 then 0 else -1)
          (fun k => if k = σs.slot x a ∧ a ∉ S1 then
            -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0) I := by
  set S0 := ballS G d σs (fun _ => lamc d) x s
  set lab := walkFrom G d σs x
  have hlamAll : SCCutsPre.LamOK d (lamc d) (fun _ : V => lamc d) := fun _ => Or.inr ⟨le_rfl, le_rfl⟩
  have hPT := ball_pinTree G d σs (z := x) hlamAll (by omega : 1 ≤ s) (lamc_pos hd).ne'
  have hinj : Set.InjOn lab (S0 : Set _) := fun u hu v hv h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hu) (mem_union_left _ hv) h
  have hka_mem : [σs.slot x a] ∈ S0 := by
    refine mem_image.2 ⟨[x, a], mem_filter.2 ⟨Walks.mem_pfrom.2
      ⟨rfl, by simp [hax.ne.symm], List.isChain_cons_cons.2 ⟨hax.symm, List.isChain_singleton _⟩⟩,
      by simp [hs], fun _ _ => (lamc_pos hd).ne'⟩, by simp [pathWord]⟩
  have hlab_ka : lab [σs.slot x a] = a := by
    simp [lab, walkFrom, σs.jmap_edge hax.symm]
  have hx_val : SCCutsPre.occB x (addS1 S1 (combineCfg d S0 lab ξ I)) =
      if x ∈ S1 then 1 else SCHeat.ind [] I := by
    unfold SCCutsPre.occB addS1 SCHeat.ind
    by_cases hx : x ∈ S1
    · simp [hx]
    · have hc := combineCfg_of_mem d hinj hI ξ hPT.root_mem
      change combineCfg d S0 lab ξ I x = decide ([] ∈ I) at hc
      rw [if_neg hx, hc]
      by_cases h : ([] : List (Fin (d + 1))) ∈ I <;> simp [h, hx]
  have ha_val : SCCutsPre.occB a (addS1 S1 (combineCfg d S0 lab ξ I)) =
      if a ∈ S1 then 1 else SCHeat.ind [σs.slot x a] I := by
    unfold SCCutsPre.occB addS1 SCHeat.ind
    by_cases ha : a ∈ S1
    · simp [ha]
    · have hc := combineCfg_of_mem d hinj hI ξ hka_mem
      rw [hlab_ka] at hc
      rw [if_neg ha, hc]
      by_cases h : [σs.slot x a] ∈ I <;> simp [h, ha]
  have hsum : ∑ k : Fin (d + 1),
      (if k = σs.slot x a ∧ a ∉ S1 then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0) *
        SCHeat.ind [k] I =
      if a ∈ S1 then 0 else -SCCutsPre.sRow (SCCutsPre.muC G d) a x * SCHeat.ind [σs.slot x a] I := by
    by_cases ha : a ∈ S1
    · rw [if_pos ha]
      exact Finset.sum_eq_zero fun k _ => by simp [ha]
    · rw [if_neg ha]
      rw [Finset.sum_eq_single (σs.slot x a)]
      · simp [ha]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (mem_univ _) h
  unfold SCCutsPre.Yrow SCHeat.linObs
  rw [hx_val, ha_val, hsum]
  by_cases ha : a ∈ S1 <;> by_cases hx : x ∈ S1 <;> simp [ha, hx] <;> ring

lemma condE_lam'_eq_hcE {d : ℕ} (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lam' : V → ℝ} (hlam' : ∀ v, lam' v = 0 ∨ lam' v = lamc d)
    {a x : V} {s : ℕ} (hs : 2 ≤ s) (hax : G.Adj a x) (hball : SCCutsPre.FullBall G d x s)
    (S1 : Finset V) {ξ : V → Bool}
    (hξ : ∀ v ∈ (ballS G d σs (fun _ => lamc d) x s).image (walkFrom G d σs x), ξ v = false)
    (hWξ : 0 < SCProb.hcWeight G lam' ξ) :
    SCCutsPre.condE (SCProb.hcMu G lam') (SCLarge.sphere G x s)
        (fun τ' => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ')) ξ =
      (SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - if a ∈ S1 then 1 else 0) -
          if x ∈ S1 then 1 else 0) +
        SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
          (SCHeat.linObs (if x ∈ S1 then 0 else -1)
            (fun k => if k = σs.slot x a ∧ a ∉ S1 then
              -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0)) := by
  set S0 := ballS G d σs (fun _ => lamc d) x s
  set P0 := ballP G d σs (fun _ => lamc d) x s
  set lab := walkFrom G d σs x
  set Sf := Sfree G d σs lam' x s ξ
  set c0 := SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - if a ∈ S1 then 1 else 0) -
    if x ∈ S1 then 1 else 0
  set a0 : ℝ := if x ∈ S1 then 0 else -1
  set w : Fin (d + 1) → ℝ :=
    fun k => if k = σs.slot x a ∧ a ∉ S1 then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0
  set Ext := (univ : Finset (V → Bool)).filter (fun ρ => ∀ v ∈ S0.image lab, ρ v = false)
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases hlam' v with h | h
    · rw [h]
    · rw [h]; exact (lamc_pos hd).le
  have hZtot : 0 < ∑ τ', SCProb.hcWeight G lam' τ' := sum_hcWeight_pos G hlam'0
  have hinj : Set.InjOn lab (S0 : Set _) := fun u hu v hv h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hu) (mem_union_left _ hv) h
  have hdisjB : Disjoint (S0.image lab) (SCLarge.sphere G x s) := ball_U_disj_sphere G d σs hball
  have hPsub : P0.image lab ⊆ SCLarge.sphere G x s := ball_P_sub_sphere G d σs
  have hSf_eq : ∀ ρ : V → Bool, (∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y) →
      Sfree G d σs lam' x s ρ = Sf := by
    intro ρ hρξ
    ext γ
    simp only [Sf, Sfree, SCHeat.pinS, mem_filter]
    refine and_congr_left fun _ => and_congr_right fun _ =>
      forall₂_congr fun δ hδ => forall_congr' fun _ => ?_
    rw [hρξ (lab δ) (hPsub (mem_image_of_mem lab hδ))]
  have hcomb_B : ∀ ρ I, ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ρ y :=
    fun ρ I y hy => combineCfg_of_notMem d ρ (Finset.disjoint_right.1 hdisjB hy)
  set Wext : ℝ := ∑ ρ ∈ Ext, if ∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y then
    SCProb.hcWeight G lam' ρ else 0
  have hSf_sub : Sf ⊆ S0 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hf_filt : S0.powerset.filter
      (fun I => I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf) =
      indepSets (SCHeat.treeG (Fin (d + 1))) Sf := by
    ext I; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    intro hI; exact ((SCAn.Poisson.mem_indepSets_iff _).1 hI).1.trans hSf_sub
  have hden_eq : (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' else 0) = Wext * SCHeat.hcZ Sf (fun _ => lamc d) := by
    rw [sum_cfg_split d S0 lab hinj]
    have hinner : ∀ ρ ∈ Ext,
        (∑ I ∈ S0.powerset,
          if ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y then
            SCProb.hcWeight G lam' (combineCfg d S0 lab ρ I) else 0) =
        (if ∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y then SCProb.hcWeight G lam' ρ else 0) *
          SCHeat.hcZ Sf (fun _ => lamc d) := by
      intro ρ hρ
      have hρf : ∀ v ∈ S0.image lab, ρ v = false := (mem_filter.1 hρ).2
      have hiff : ∀ I, (∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y) ↔
          (∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y) := fun I =>
        forall₂_congr fun y hy => by rw [hcomb_B ρ I y hy]
      by_cases hB : ∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y
      · rw [if_pos hB]
        have he1 : ∀ I ∈ S0.powerset,
            (if ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y then
              SCProb.hcWeight G lam' (combineCfg d S0 lab ρ I) else 0) =
            SCProb.hcWeight G lam' ρ *
              (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf then ∏ _γ ∈ I, lamc d else 0) := by
          intro I hI
          rw [if_pos ((hiff I).2 hB),
            hcWeight_combineCfg_lam' G σs hlam' (by omega) hball hρf (mem_powerset.1 hI),
            hSf_eq ρ hB]
        rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter, hf_filt]
        unfold SCHeat.hcZ SCHeat.wt SCAn.Poisson.hcWt
        exact (Finset.sum_coe_sort _ _).symm
      · rw [if_neg hB, zero_mul]
        exact Finset.sum_eq_zero fun I _ => by rw [if_neg (mt (hiff I).1 hB)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hnum_eq : (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' * SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') else 0) =
      Wext * ∑ I : SCHeat.Cfg Sf,
        SCHeat.wt Sf (fun _ => lamc d) I * (c0 + SCHeat.linObs a0 w I.1) := by
    rw [sum_cfg_split d S0 lab hinj]
    have hinner : ∀ ρ ∈ Ext,
        (∑ I ∈ S0.powerset,
          if ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y then
            SCProb.hcWeight G lam' (combineCfg d S0 lab ρ I) *
              SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 (combineCfg d S0 lab ρ I)) else 0) =
        (if ∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y then SCProb.hcWeight G lam' ρ else 0) *
          ∑ I : SCHeat.Cfg Sf,
            SCHeat.wt Sf (fun _ => lamc d) I * (c0 + SCHeat.linObs a0 w I.1) := by
      intro ρ hρ
      have hρf : ∀ v ∈ S0.image lab, ρ v = false := (mem_filter.1 hρ).2
      have hiff : ∀ I, (∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y) ↔
          (∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y) := fun I =>
        forall₂_congr fun y hy => by rw [hcomb_B ρ I y hy]
      by_cases hB : ∀ y ∈ SCLarge.sphere G x s, ρ y = ξ y
      · rw [if_pos hB]
        have he1 : ∀ I ∈ S0.powerset,
            (if ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ρ I y = ξ y then
              SCProb.hcWeight G lam' (combineCfg d S0 lab ρ I) *
                SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 (combineCfg d S0 lab ρ I))
              else 0) =
            SCProb.hcWeight G lam' ρ *
              (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf then
                (∏ _γ ∈ I, lamc d) * (c0 + SCHeat.linObs a0 w I) else 0) := by
          intro I hI
          rw [if_pos ((hiff I).2 hB),
            hcWeight_combineCfg_lam' G σs hlam' (by omega) hball hρf (mem_powerset.1 hI),
            hSf_eq ρ hB, Yrow_addS1_combineCfg G hd σs hs hax hball S1 ρ (mem_powerset.1 hI)]
          by_cases hmem : I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf
          · rw [if_pos hmem, if_pos hmem]
            dsimp only [c0, a0, w]
            ring
          · rw [if_neg hmem, if_neg hmem]
            ring
        rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter, hf_filt]
        unfold SCHeat.wt SCAn.Poisson.hcWt
        exact (Finset.sum_coe_sort _ _).symm
      · rw [if_neg hB, zero_mul]
        exact Finset.sum_eq_zero fun I _ => by rw [if_neg (mt (hiff I).1 hB)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hden_pos : 0 < Wext * SCHeat.hcZ Sf (fun _ => lamc d) := by
    rw [← hden_eq]
    refine lt_of_lt_of_le hWξ ?_
    have := Finset.single_le_sum (s := (univ : Finset (V → Bool)))
      (f := fun τ' => if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' else 0)
      (fun τ' _ => by split_ifs <;> [exact hcWeight_nonneg G hlam'0 τ'; exact le_rfl])
      (mem_univ ξ)
    simpa using this
  have hWext_ne : Wext ≠ 0 := fun h => by rw [h, zero_mul] at hden_pos; exact lt_irrefl _ hden_pos
  have hZf_ne : SCHeat.hcZ Sf (fun _ => lamc d) ≠ 0 :=
    fun h => by rw [h, mul_zero] at hden_pos; exact lt_irrefl _ hden_pos
  have hunnorm : SCCutsPre.condE (SCProb.hcMu G lam') (SCLarge.sphere G x s)
        (fun τ' => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ')) ξ =
      (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
          SCProb.hcWeight G lam' τ' * SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') else 0) /
        (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then SCProb.hcWeight G lam' τ' else 0) := by
    unfold SCCutsPre.condE SCProb.hcMu
    have e1 : (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' / (∑ ρ, SCProb.hcWeight G lam' ρ) *
          SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') else 0) =
      (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' * SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') else 0) /
        (∑ ρ, SCProb.hcWeight G lam' ρ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ' _ => by split_ifs <;> ring
    have e2 : (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then
        SCProb.hcWeight G lam' τ' / (∑ ρ, SCProb.hcWeight G lam' ρ) else 0) =
      (∑ τ', if ∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y then SCProb.hcWeight G lam' τ' else 0) /
        (∑ ρ, SCProb.hcWeight G lam' ρ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ' _ => by split_ifs <;> simp
    rw [e1, e2, div_div_div_cancel_right₀ hZtot.ne']
  rw [hunnorm, hnum_eq, hden_eq, mul_div_mul_left _ _ hWext_ne]
  have hsplit : ∑ I : SCHeat.Cfg Sf,
      SCHeat.wt Sf (fun _ => lamc d) I * (c0 + SCHeat.linObs a0 w I.1) =
      c0 * SCHeat.hcZ Sf (fun _ => lamc d) +
        ∑ I : SCHeat.Cfg Sf, SCHeat.wt Sf (fun _ => lamc d) I * SCHeat.linObs a0 w I.1 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold SCHeat.hcZ; ring
  rw [hsplit, add_div, mul_div_cancel_right₀ c0 hZf_ne]
  rfl

lemma flipD_eq_flipDiff_lam' {d : ℕ} (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lam' : V → ℝ} (hlam' : ∀ v, lam' v = 0 ∨ lam' v = lamc d)
    {x : V} {s : ℕ} (hs : 1 ≤ s) (hball : SCCutsPre.FullBall G d x s)
    {ξ : V → Bool}
    (hξ : ∀ v ∈ (ballS G d σs (fun _ => lamc d) x s).image (walkFrom G d σs x), ξ v = false)
    (hWξ : 0 < SCProb.hcWeight G lam' ξ) (g' : (V → Bool) → ℝ)
    {u : List (Fin (d + 1))} (hu : u ∈ Sfree G d σs lam' x s ξ)
    (I : SCHeat.Cfg (Sfree G d σs lam' x s ξ)) :
    SCHeat.flipD (Sfree G d σs lam' x s ξ)
        (fun J => g' (combineCfg d (ballS G d σs (fun _ => lamc d) x s) (walkFrom G d σs x) ξ J))
        u I.1 =
      SCCutsPre.flipDiff (SCProb.hcMu G lam') g' (walkFrom G d σs x u)
        (combineCfg d (ballS G d σs (fun _ => lamc d) x s) (walkFrom G d σs x) ξ I.1) := by
  set S0 := ballS G d σs (fun _ => lamc d) x s
  set lab := walkFrom G d σs x
  have hinj : Set.InjOn lab (S0 : Set _) := fun a ha b hb h =>
    ball_lab_injOn G d σs hball (mem_union_left _ ha) (mem_union_left _ hb) h
  have hSf_sub : Sfree G d σs lam' x s ξ ⊆ S0 :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hI_sub : I.1 ⊆ S0 := ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1.trans hSf_sub
  have huS0 : u ∈ S0 := hSf_sub hu
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases hlam' v with h | h
    · rw [h]
    · rw [h]; exact (lamc_pos hd).le
  have hZtot : 0 < ∑ τ', SCProb.hcWeight G lam' τ' := sum_hcWeight_pos G hlam'0
  have hupd_f : combineCfg d S0 lab ξ (I.1.erase u) =
      Function.update (combineCfg d S0 lab ξ I.1) (lab u) false := by
    funext v
    by_cases hv : v ∈ S0.image lab
    · obtain ⟨γ, hγS, rfl⟩ := mem_image.1 hv
      rw [combineCfg_of_mem d hinj ((Finset.erase_subset _ _).trans hI_sub) ξ hγS]
      by_cases hγu : γ = u
      · subst hγu; simp [Function.update]
      · have hne : lab γ ≠ lab u := fun h => hγu (hinj hγS huS0 h)
        rw [Function.update_of_ne hne, combineCfg_of_mem d hinj hI_sub ξ hγS]
        simp [mem_erase, hγu]
    · have hne : v ≠ lab u := fun h => hv (h ▸ mem_image_of_mem lab huS0)
      rw [combineCfg_of_notMem d ξ hv, Function.update_of_ne hne, combineCfg_of_notMem d ξ hv]
  have hupd_t : combineCfg d S0 lab ξ (insert u (I.1.erase u)) =
      Function.update (combineCfg d S0 lab ξ I.1) (lab u) true := by
    funext v
    by_cases hv : v ∈ S0.image lab
    · obtain ⟨γ, hγS, rfl⟩ := mem_image.1 hv
      rw [combineCfg_of_mem d hinj
        (Finset.insert_subset huS0 ((Finset.erase_subset _ _).trans hI_sub)) ξ hγS]
      by_cases hγu : γ = u
      · subst hγu; simp [Function.update]
      · have hne : lab γ ≠ lab u := fun h => hγu (hinj hγS huS0 h)
        rw [Function.update_of_ne hne, combineCfg_of_mem d hinj hI_sub ξ hγS]
        simp [mem_insert, mem_erase, hγu]
    · have hne : v ≠ lab u := fun h => hv (h ▸ mem_image_of_mem lab huS0)
      rw [combineCfg_of_notMem d ξ hv, Function.update_of_ne hne, combineCfg_of_notMem d ξ hv]
  have herase_mem := SCHeat.N.h10_erase_mem I.2 u
  have hprod_pos : ∀ J : Finset (List (Fin (d + 1))), 0 < ∏ _γ ∈ J, lamc d :=
    fun J => Finset.prod_pos fun _ _ => lamc_pos hd
  have hf_pos : 0 < SCProb.hcMu G lam'
      (Function.update (combineCfg d S0 lab ξ I.1) (lab u) false) := by
    unfold SCProb.hcMu
    rw [div_pos_iff_of_pos_right hZtot, ← hupd_f,
      hcWeight_combineCfg_lam' G σs hlam' hs hball hξ ((Finset.erase_subset _ _).trans hI_sub),
      if_pos herase_mem]
    exact mul_pos hWξ (hprod_pos _)
  have ht_iff : 0 < SCProb.hcMu G lam'
      (Function.update (combineCfg d S0 lab ξ I.1) (lab u) true) ↔
      insert u (I.1.erase u) ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) := by
    unfold SCProb.hcMu
    rw [div_pos_iff_of_pos_right hZtot, ← hupd_t,
      hcWeight_combineCfg_lam' G σs hlam' hs hball hξ
        (Finset.insert_subset huS0 ((Finset.erase_subset _ _).trans hI_sub))]
    by_cases hmem : insert u (I.1.erase u) ∈
        indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ)
    · rw [if_pos hmem]; exact iff_of_true (mul_pos hWξ (hprod_pos _)) hmem
    · rw [if_neg hmem, mul_zero]; exact iff_of_false (lt_irrefl 0) hmem
  unfold SCHeat.flipD SCCutsPre.flipDiff
  by_cases hmem : insert u (I.1.erase u) ∈
      indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ)
  · rw [if_pos hmem, if_pos ⟨ht_iff.2 hmem, hf_pos⟩]
    dsimp only
    rw [hupd_t, hupd_f]
  · rw [if_neg hmem, if_neg (fun h => hmem (ht_iff.1 h.1))]

end BallTree

/-! ## Section 3: Disintegration and averaging of `SCHeat.heat_H10` -/

lemma h10_ball_lam' {d : ℕ} (hd : 2 ≤ d) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (H10 : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
      SCHeat.HeatTree d (lamc d) S lam → ∀ s : ℕ, (∀ z ∈ S, z.length ≤ s) →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ g : Finset (List α) → ℝ,
          (SCHeat.tiltE S lam g (SCHeat.linObs a0 w) -
            SCHeat.hcE S lam (SCHeat.linObs a0 w)) ^ 2 ≤
            C0 * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE S lam g (fun J => SCHeat.flipD S g u J ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {a x : V} {s : ℕ} (hax : G.Adj a x) (hs : 2 ≤ s)
    (hball : SCCutsPre.FullBall G d x s) (S1 : Finset V) {lam' : V → ℝ}
    (hlam' : ∀ v, lam' v = 0 ∨ lam' v = lamc d) (g' : (V → Bool) → ℝ) :
    (SCCutsPre.Ex (SCProb.tilt (SCProb.hcMu G lam') g')
        (fun τ' => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') -
          SCCutsPre.condE (SCProb.hcMu G lam') (SCLarge.sphere G x s)
            (fun ρ => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 ρ)) τ')) ^ 2 ≤
      (4 * C0) * (1 + (s : ℝ)) * ∑ v ∈ ballInt G x s, ((d : ℝ)⁻¹) ^ G.dist x v *
        SCCutsPre.Ex (SCProb.tilt (SCProb.hcMu G lam') g')
          (fun τ' => SCCutsPre.flipDiff (SCProb.hcMu G lam') g' v τ' ^ 2) := by
  obtain ⟨σs⟩ := Walks.exists_slotLabel G d hdeg
  set S0 := ballS G d σs (fun _ => lamc d) x s
  set lab := walkFrom G d σs x
  set μ' := SCProb.hcMu G lam'
  set ν' := SCProb.tilt μ' g'
  set Y' : (V → Bool) → ℝ := fun τ' => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ')
  set c0 := SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - if a ∈ S1 then 1 else 0) -
    if x ∈ S1 then 1 else 0
  set a0 : ℝ := if x ∈ S1 then 0 else -1
  set w : Fin (d + 1) → ℝ :=
    fun k => if k = σs.slot x a ∧ a ∉ S1 then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0
  set Ext := (univ : Finset (V → Bool)).filter (fun ξ => ∀ v ∈ S0.image lab, ξ v = false)
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases hlam' v with h | h
    · rw [h]
    · rw [h]; exact (lamc_pos hd).le
  have hinj : Set.InjOn lab (S0 : Set _) := fun u hu v hv h =>
    ball_lab_injOn G d σs hball (mem_union_left _ hu) (mem_union_left _ hv) h
  have hdisjB : Disjoint (S0.image lab) (SCLarge.sphere G x s) := ball_U_disj_sphere G d σs hball
  have hW_nn : ∀ τ' : V → Bool, 0 ≤ SCProb.hcWeight G lam' τ' := hcWeight_nonneg G hlam'0
  have hZ0 : 0 < ∑ τ', SCProb.hcWeight G lam' τ' := sum_hcWeight_pos G hlam'0
  set Zg' := ∑ τ', SCProb.hcWeight G lam' τ' * Real.exp (g' τ')
  have hZg'_pos : 0 < Zg' := by
    have h1 : 0 < SCProb.hcWeight G lam' (fun _ => false) * Real.exp (g' (fun _ => false)) := by
      rw [hcWeight_false_eq_one]; exact mul_pos zero_lt_one (Real.exp_pos _)
    exact lt_of_lt_of_le h1 (Finset.single_le_sum
      (fun τ' _ => mul_nonneg (hW_nn τ') (Real.exp_pos _).le) (mem_univ _))
  have hν'_eq : ∀ τ', ν' τ' = SCProb.hcWeight G lam' τ' * Real.exp (g' τ') / Zg' := fun τ' => by
    simp only [ν', μ', SCProb.tilt, SCProb.hcMu, Zg']
    have e : ∑ ω, SCProb.hcWeight G lam' ω / (∑ ρ, SCProb.hcWeight G lam' ρ) * Real.exp (g' ω) =
        (∑ ω, SCProb.hcWeight G lam' ω * Real.exp (g' ω)) / (∑ ρ, SCProb.hcWeight G lam' ρ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [e, div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ0.ne']
  -- Exterior weights and conditional tilted expectations
  let Zξ : (V → Bool) → ℝ := fun ξ =>
    ∑ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
      Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
        SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I
  let pξ : (V → Bool) → ℝ := fun ξ => SCProb.hcWeight G lam' ξ * Zξ ξ / Zg'
  have hZξ_pos : ∀ ξ, 0 < Zξ ξ := fun ξ => by
    have hemp : (∅ : Finset (List (Fin (d + 1)))) ∈
        indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) :=
      (SCAn.Poisson.mem_indepSets_iff _).2 ⟨empty_subset _, fun v hv => absurd hv (notMem_empty v)⟩
    exact Finset.sum_pos
      (fun I _ => mul_pos (Real.exp_pos _)
        (SCAn.Poisson.hcWt_pos _ (fun _ _ => lamc_pos hd) I))
      ⟨⟨∅, hemp⟩, mem_univ _⟩
  have hpξ_nn : ∀ ξ, 0 ≤ pξ ξ := fun ξ =>
    div_nonneg (mul_nonneg (hW_nn ξ) (hZξ_pos ξ).le) hZg'_pos.le
  -- Disintegration of `Ex ν' f` over `ξ ∈ Ext`
  have hdisint : ∀ f : (V → Bool) → ℝ, SCCutsPre.Ex ν' f =
      ∑ ξ ∈ Ext, pξ ξ * SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
        (fun J => g' (combineCfg d S0 lab ξ J)) (fun J => f (combineCfg d S0 lab ξ J)) := by
    intro f
    unfold SCCutsPre.Ex
    simp_rw [hν'_eq]
    rw [sum_cfg_split d S0 lab hinj]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξf : ∀ v ∈ S0.image lab, ξ v = false := (mem_filter.1 hξ).2
    have hSf_sub : Sfree G d σs lam' x s ξ ⊆ S0 :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hinner : ∑ I ∈ S0.powerset,
        SCProb.hcWeight G lam' (combineCfg d S0 lab ξ I) *
          Real.exp (g' (combineCfg d S0 lab ξ I)) / Zg' * f (combineCfg d S0 lab ξ I) =
        (SCProb.hcWeight G lam' ξ / Zg') *
          ∑ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
            Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
              SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I *
              f (combineCfg d S0 lab ξ I.1) := by
      have he1 : ∀ I ∈ S0.powerset,
          SCProb.hcWeight G lam' (combineCfg d S0 lab ξ I) *
            Real.exp (g' (combineCfg d S0 lab ξ I)) / Zg' * f (combineCfg d S0 lab ξ I) =
          (SCProb.hcWeight G lam' ξ / Zg') *
            (if I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) then
              Real.exp (g' (combineCfg d S0 lab ξ I)) * (∏ _γ ∈ I, lamc d) *
                f (combineCfg d S0 lab ξ I) else 0) := by
        intro I hI
        rw [hcWeight_combineCfg_lam' G σs hlam' (by omega) hball hξf (mem_powerset.1 hI)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl he1, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hf : S0.powerset.filter
          (fun I => I ∈ indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ)) =
          indepSets (SCHeat.treeG (Fin (d + 1))) (Sfree G d σs lam' x s ξ) := by
        ext I; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        intro hI; exact ((SCAn.Poisson.mem_indepSets_iff _).1 hI).1.trans hSf_sub
      rw [hf]; unfold SCHeat.wt SCAn.Poisson.hcWt
      exact (Finset.sum_coe_sort _ _).symm
    rw [hinner]
    have hZne : Zξ ξ ≠ 0 := (hZξ_pos ξ).ne'
    show SCProb.hcWeight G lam' ξ / Zg' * _ =
      SCProb.hcWeight G lam' ξ * Zξ ξ / Zg' * (_ / Zξ ξ)
    field_simp
  have hpξ_sum : ∑ ξ ∈ Ext, pξ ξ = 1 := by
    have h1 := hdisint (fun _ => 1)
    have hν1 : SCCutsPre.Ex ν' (fun _ => 1) = 1 := by
      unfold SCCutsPre.Ex; simp only [mul_one]
      simp_rw [hν'_eq]; rw [← Finset.sum_div, div_self hZg'_pos.ne']
    rw [hν1] at h1
    have hte1 : ∀ ξ, SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
        (fun J => g' (combineCfg d S0 lab ξ J)) (fun _ => 1) = 1 := fun ξ => by
      unfold SCHeat.tiltE; simp only [mul_one]; exact div_self (hZξ_pos ξ).ne'
    simp only [hte1, mul_one] at h1
    exact h1.symm
  -- Rewrite the LHS via `hdisint`
  let X : (V → Bool) → ℝ := fun ξ =>
    SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
      (fun J => g' (combineCfg d S0 lab ξ J)) (SCHeat.linObs a0 w) -
    SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d) (SCHeat.linObs a0 w)
  have hdiff : SCCutsPre.Ex ν' (fun τ' => Y' τ' - SCCutsPre.condE μ' (SCLarge.sphere G x s) Y' τ') =
      ∑ ξ ∈ Ext, pξ ξ * X ξ := by
    rw [hdisint]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξf : ∀ v ∈ S0.image lab, ξ v = false := (mem_filter.1 hξ).2
    rcases (hW_nn ξ).eq_or_lt with hW0 | hWpos
    · have hp0 : pξ ξ = 0 := by simp [pξ, ← hW0]
      rw [hp0, zero_mul, zero_mul]
    · congr 1
      have hMξ : SCCutsPre.condE μ' (SCLarge.sphere G x s) Y' ξ =
          c0 + SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d) (SCHeat.linObs a0 w) :=
        condE_lam'_eq_hcE G hd σs hlam' hs hax hball S1 hξf hWpos
      have hM_comb : ∀ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
          SCCutsPre.condE μ' (SCLarge.sphere G x s) Y' (combineCfg d S0 lab ξ I.1) =
            SCCutsPre.condE μ' (SCLarge.sphere G x s) Y' ξ := fun I => by
        unfold SCCutsPre.condE
        have hag : ∀ y ∈ SCLarge.sphere G x s, combineCfg d S0 lab ξ I.1 y = ξ y := fun y hy =>
          combineCfg_of_notMem d ξ (Finset.disjoint_right.1 hdisjB hy)
        have hiff : ∀ τ' : V → Bool,
            (∀ y ∈ SCLarge.sphere G x s, τ' y = combineCfg d S0 lab ξ I.1 y) ↔
              (∀ y ∈ SCLarge.sphere G x s, τ' y = ξ y) := fun τ' =>
          forall₂_congr fun y hy => by rw [hag y hy]
        simp only [hiff]
      have hSf_sub : Sfree G d σs lam' x s ξ ⊆ S0 :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hY_comb : ∀ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
          Y' (combineCfg d S0 lab ξ I.1) = c0 + SCHeat.linObs a0 w I.1 := fun I =>
        Yrow_addS1_combineCfg G hd σs hs hax hball S1 ξ
          (((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1.trans hSf_sub)
      dsimp only [X]
      unfold SCHeat.tiltE
      dsimp only
      have hnum : ∑ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
          Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
            SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I *
            (Y' (combineCfg d S0 lab ξ I.1) -
              SCCutsPre.condE μ' (SCLarge.sphere G x s) Y' (combineCfg d S0 lab ξ I.1)) =
          (∑ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
            Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
              SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I *
              SCHeat.linObs a0 w I.1) -
          Zξ ξ * SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d) (SCHeat.linObs a0 w) := by
        simp_rw [hY_comb, hM_comb, hMξ]
        have : ∀ I : SCHeat.Cfg (Sfree G d σs lam' x s ξ),
            Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
              SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I *
              (c0 + SCHeat.linObs a0 w I.1 -
                (c0 + SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
                  (SCHeat.linObs a0 w))) =
            Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
              SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I * SCHeat.linObs a0 w I.1 -
            Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
              SCHeat.wt (Sfree G d σs lam' x s ξ) (fun _ => lamc d) I *
              SCHeat.hcE (Sfree G d σs lam' x s ξ) (fun _ => lamc d) (SCHeat.linObs a0 w) :=
          fun I => by ring
        rw [Finset.sum_congr rfl fun I _ => this I, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hnum, sub_div, mul_div_cancel_left₀ _ (hZξ_pos ξ).ne']
  -- Jensen over `Ext`
  have hjensen : (∑ ξ ∈ Ext, pξ ξ * X ξ) ^ 2 ≤ ∑ ξ ∈ Ext, pξ ξ * X ξ ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ext
      (r := fun ξ => pξ ξ * X ξ) (f := pξ) (g := fun ξ => pξ ξ * X ξ ^ 2)
      (fun ξ _ => hpξ_nn ξ) (fun ξ _ => mul_nonneg (hpξ_nn ξ) (sq_nonneg (X ξ)))
      (fun ξ _ => le_of_eq (by ring))
    rw [hpξ_sum, one_mul] at hcs
    exact hcs
  -- Scaling bound `|a0 / 2| + ∑ k, |w k / 2| ≤ 1`
  have hobs_bd : |a0 / 2| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G hax
    have ha0 : |a0 / 2| ≤ 1 / 2 := by
      dsimp only [a0]; split_ifs <;> norm_num
    have hw : ∑ k : Fin (d + 1), |w k / 2| ≤ 1 / 2 := by
      by_cases ha : a ∈ S1
      · have h0 : ∑ k : Fin (d + 1), |w k / 2| = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [w, ha]
        rw [h0]; norm_num
      · have h1 : ∑ k : Fin (d + 1), |w k / 2| = |-SCCutsPre.sRow (SCCutsPre.muC G d) a x / 2| := by
          rw [Finset.sum_eq_single (σs.slot x a)]
          · simp [w, ha]
          · intro k _ hk; simp [w, hk]
          · intro h; exact absurd (mem_univ _) h
        rw [h1, neg_div, abs_neg, abs_of_nonneg (by linarith)]
        linarith
    linarith
  -- Per-exterior bound via `SCHeat.heat_H10`
  have hX_bd : ∀ ξ ∈ Ext, pξ ξ * X ξ ^ 2 ≤
      pξ ξ * ((4 * C0) * (1 + (s : ℝ)) *
        ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
          SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
            (fun J => g' (combineCfg d S0 lab ξ J))
            (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2)) := by
    intro ξ hξ
    have hξf : ∀ v ∈ S0.image lab, ξ v = false := (mem_filter.1 hξ).2
    rcases (hW_nn ξ).eq_or_lt with hW0 | hWpos
    · have hp0 : pξ ξ = 0 := by simp [pξ, ← hW0]
      rw [hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hpξ_nn ξ)
      set Sf := Sfree G d σs lam' x s ξ
      have hSf_sub : Sf ⊆ S0 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hX_scale : X ξ = 2 * (SCHeat.tiltE Sf (fun _ => lamc d)
            (fun J => g' (combineCfg d S0 lab ξ J)) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) -
          SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs (a0 / 2) (fun k => w k / 2))) := by
        have hlin : ∀ J, SCHeat.linObs a0 w J =
            2 * SCHeat.linObs (a0 / 2) (fun k => w k / 2) J := fun J => by
          unfold SCHeat.linObs; rw [mul_add, Finset.mul_sum]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun k _ => by ring
        have ht : SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
            (SCHeat.linObs a0 w) = 2 * SCHeat.tiltE Sf (fun _ => lamc d)
              (fun J => g' (combineCfg d S0 lab ξ J)) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) := by
          unfold SCHeat.tiltE
          simp_rw [hlin, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, mul_div_assoc]
        have hh : SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs a0 w) =
            2 * SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) := by
          unfold SCHeat.hcE
          simp_rw [hlin, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum, mul_div_assoc]
        dsimp only [X]
        rw [ht, hh]; ring
      have h10 := H10 (Fin (d + 1)) Sf (fun _ => lamc d)
        (Sfree_heatTree G hd σs lam' (by omega) ξ) s
        (fun γ hγ => (ballS_len G d σs (by omega) (hSf_sub hγ)).le)
        (a0 / 2) (fun k => w k / 2) hobs_bd (fun J => g' (combineCfg d S0 lab ξ J))
      have hsum_le : ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
              (fun J => SCHeat.flipD Sf (fun J' => g' (combineCfg d S0 lab ξ J')) u J ^ 2) ≤
          ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
            SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
              (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2) := by
        have hcongr : ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
                (fun J => SCHeat.flipD Sf (fun J' => g' (combineCfg d S0 lab ξ J')) u J ^ 2) =
            ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
                (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2) := by
          refine Finset.sum_congr rfl fun u hu => congrArg _ (congrArg (· / _)
            (Finset.sum_congr rfl fun I _ =>
              congrArg (fun r => Real.exp (g' (combineCfg d S0 lab ξ I.1)) *
                SCHeat.wt Sf (fun _ => lamc d) I * r ^ 2)
                (flipD_eq_flipDiff_lam' G hd σs hlam' (by omega) hball hξf hWpos g' hu I)))
        rw [hcongr]
        refine Finset.sum_le_sum_of_subset_of_nonneg hSf_sub fun u _ _ => mul_nonneg (by positivity) ?_
        unfold SCHeat.tiltE
        exact div_nonneg (Finset.sum_nonneg fun I _ =>
          mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (SCAn.Poisson.hcWt_pos _ (fun _ _ => lamc_pos hd) I).le) (sq_nonneg _))
          (hZξ_pos ξ).le
      rw [hX_scale, mul_pow]
      have h4 : (2 : ℝ) ^ 2 * (C0 * (1 + (s : ℝ))) = (4 * C0) * (1 + (s : ℝ)) := by ring
      calc (2 : ℝ) ^ 2 * (SCHeat.tiltE Sf (fun _ => lamc d)
              (fun J => g' (combineCfg d S0 lab ξ J))
              (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) -
            SCHeat.hcE Sf (fun _ => lamc d)
              (SCHeat.linObs (a0 / 2) (fun k => w k / 2))) ^ 2
          ≤ (2 : ℝ) ^ 2 * (C0 * (1 + (s : ℝ)) * ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
                (fun J => SCHeat.flipD Sf (fun J' => g' (combineCfg d S0 lab ξ J')) u J ^ 2)) :=
            mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = (4 * C0) * (1 + (s : ℝ)) * ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE Sf (fun _ => lamc d) (fun J => g' (combineCfg d S0 lab ξ J))
                (fun J => SCHeat.flipD Sf (fun J' => g' (combineCfg d S0 lab ξ J')) u J ^ 2) := by
            rw [← mul_assoc, h4]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- Average over `ξ ∈ Ext`, apply `hdisint` backwards, and reindex `S0` to `ballInt G x s`
  have havg : ∑ ξ ∈ Ext, pξ ξ * X ξ ^ 2 ≤
      (4 * C0) * (1 + (s : ℝ)) * ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
        SCCutsPre.Ex ν' (fun τ' => SCCutsPre.flipDiff μ' g' (lab u) τ' ^ 2) := by
    calc ∑ ξ ∈ Ext, pξ ξ * X ξ ^ 2
        ≤ ∑ ξ ∈ Ext, pξ ξ * ((4 * C0) * (1 + (s : ℝ)) *
            ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
              SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
                (fun J => g' (combineCfg d S0 lab ξ J))
                (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2)) :=
          Finset.sum_le_sum hX_bd
      _ = (4 * C0) * (1 + (s : ℝ)) * ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
            ∑ ξ ∈ Ext, pξ ξ * SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
              (fun J => g' (combineCfg d S0 lab ξ J))
              (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2) := by
          rw [Finset.mul_sum]
          have e1 : ∀ ξ ∈ Ext,
              pξ ξ * ((4 * C0) * (1 + (s : ℝ)) * ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
                SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
                  (fun J => g' (combineCfg d S0 lab ξ J))
                  (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2)) =
              ∑ u ∈ S0, (4 * C0) * (1 + (s : ℝ)) * (((d : ℝ)⁻¹) ^ u.length * (pξ ξ *
                SCHeat.tiltE (Sfree G d σs lam' x s ξ) (fun _ => lamc d)
                  (fun J => g' (combineCfg d S0 lab ξ J))
                  (fun J => SCCutsPre.flipDiff μ' g' (lab u) (combineCfg d S0 lab ξ J) ^ 2))) :=
            fun ξ _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
          rw [Finset.sum_congr rfl e1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (4 * C0) * (1 + (s : ℝ)) * ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
            SCCutsPre.Ex ν' (fun τ' => SCCutsPre.flipDiff μ' g' (lab u) τ' ^ 2) := by
          refine congrArg (fun z : ℝ => (4 * C0) * (1 + (s : ℝ)) * z) ?_
          exact Finset.sum_congr rfl fun u _ => by
            rw [← hdisint (fun τ' => SCCutsPre.flipDiff μ' g' (lab u) τ' ^ 2)]
  have hreindex : ∑ u ∈ S0, ((d : ℝ)⁻¹) ^ u.length *
        SCCutsPre.Ex ν' (fun τ' => SCCutsPre.flipDiff μ' g' (lab u) τ' ^ 2) =
      ∑ v ∈ ballInt G x s, ((d : ℝ)⁻¹) ^ G.dist x v *
        SCCutsPre.Ex ν' (fun τ' => SCCutsPre.flipDiff μ' g' v τ' ^ 2) := by
    rw [← ballS_image_eq_ballInt G hd σs x s, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.sum_congr rfl fun u hu => by rw [ballS_dist_eq_length G σs hball hu]
  rw [hdiff, ← hreindex]
  exact hjensen.trans havg

end CritFPTAS.SCCutsSparse.N.H10BallAux

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse CritFPTAS.SCCutsSparse.N.H10BallAux

/-- **[H10-BALL]** proved (`heat.md`:(H10), `cuts.md`:232; `SCCutsSparseNodes.lean:57`). -/
theorem h10_ball_proof {d : ℕ} (hd : 2 ≤ d) : H10BallStmt d := by
  obtain ⟨C0, hC0, H10⟩ := SCHeat.heat_H10 hd (lamc_pos hd)
  refine ⟨4 * C0, by positivity, ?_⟩
  intro V _ _ G _ hdeg a x s hax hs hball S σ0 hmass g
  set S1 := S.filter (fun z => σ0 z = true)
  set lam' := pinLam G d S σ0
  set g' : (V → Bool) → ℝ := fun τ' => g (addS1 S1 τ')
  have hL : SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
        (fun τ => SCCutsPre.Yrow (SCCutsPre.muC G d) a x τ -
          SCCutsPre.condE (pinLaw (SCCutsPre.muC G d) S σ0) (SCLarge.sphere G x s)
            (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) τ) =
      SCCutsPre.Ex (SCProb.tilt (SCProb.hcMu G lam') g')
        (fun τ' => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 τ') -
          SCCutsPre.condE (SCProb.hcMu G lam') (SCLarge.sphere G x s)
            (fun ρ => SCCutsPre.Yrow (SCCutsPre.muC G d) a x (addS1 S1 ρ)) τ') :=
    Ex_tilt_pinLaw_congr G hd hmass g _ _ fun τ' hτ' => by
      rw [condE_pinLaw_addS1 G hd hmass (SCLarge.sphere G x s)
        (SCCutsPre.Yrow (SCCutsPre.muC G d) a x) hτ']
  have hR : ∀ u : V,
      SCCutsPre.Ex (SCProb.tilt (pinLaw (SCCutsPre.muC G d) S σ0) g)
        (fun τ => SCCutsPre.flipDiff (pinLaw (SCCutsPre.muC G d) S σ0) g u τ ^ 2) =
      SCCutsPre.Ex (SCProb.tilt (SCProb.hcMu G lam') g')
        (fun τ' => SCCutsPre.flipDiff (SCProb.hcMu G lam') g' u τ' ^ 2) := fun u =>
    Ex_tilt_pinLaw_congr G hd hmass g _ _ fun τ' hτ' => by
      rw [flipDiff_pinLaw_addS1 G hd hmass g u hτ']
  rw [hL]
  simp_rw [hR]
  exact h10_ball_lam' hd hC0 H10 G hdeg hax hs hball S1 (pinLam_zero_or_lamc G d S σ0) g'

/-- Type identity check with the frozen statement. -/
example {d : ℕ} (hd : 2 ≤ d) : H10BallStmt d = type_of% (h10_ball_proof hd) := rfl

end CritFPTAS.SCCutsSparse.N
