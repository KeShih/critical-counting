import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.snprobFinal

/-!
# CUTS-PIVOT node `p21_to_p22_pt` (proved)

Proves `P21ToP22PtStmt d` (`proof/cuts.md:283–289`): pointwise on `0 < muC G d σ`, the `(P22)` sum
is bounded by `2 ∑_{X1} |E_μ[Y_i | σ_P]|² + C (#X2 + graphPathBias G d P)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

private lemma one_sub_ex_occB_eq_vac {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (v : V) :
    1 - SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB v) = vac G (lamc d) univ v := by
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  have h1 : ∑ σ : V → Bool, SCProb.hcWeight G (fun _ => lamc d) σ * SCCutsPre.occB v σ =
      ∑ I ∈ indepSets G univ, (∏ _u ∈ I, lamc d) * SCClock.occ v I := by
    have ht := SCProb.hc_transfer G (fun _ => lamc d) univ (by simp) (fun I => SCClock.occ v I)
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans ht
    congr 1
    unfold SCCutsPre.occB SCClock.occ SCProb.occSet
    simp
  have h2 : ∑ σ : V → Bool, SCProb.hcWeight G (fun _ => lamc d) σ =
      SCClock.Zw G (fun _ => lamc d) univ := by
    have ht := SCProb.hc_transfer G (fun _ => lamc d) univ (by simp) (fun _ => (1 : ℝ))
    simpa [SCClock.Zw] using ht
  have hex : SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB v) =
      SCClock.hcOcc G (fun _ => lamc d) univ v := by
    unfold SCCutsPre.Ex SCCutsPre.muC SCProb.hcMu SCClock.hcOcc SCClock.hcE
    rw [← h2, ← h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hex, SCClock.hcOcc_const_eq_one_sub_vac hlam (Finset.mem_univ v)]
  ring

private lemma sRow_sub_pd_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (a x : V) :
    (SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d) ^ 2 ≤
      2 * (1 + lamc d) ^ 2 *
        ((SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB x) - AH.p0 d) ^ 2 +
          (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a) - AH.p0 d) ^ 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  set px := SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB x)
  set pa := SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a)
  have h1pa_ge : 1 / (1 + lamc d) ≤ 1 - pa := by
    rw [one_sub_ex_occB_eq_vac G hd a]
    exact inv_one_add_le_vac hlam univ a
  have h1pa_pos : 0 < 1 - pa := lt_of_lt_of_le (by positivity) h1pa_ge
  have hdiff : SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d =
      ((px - AH.p0 d) + AH.pd d * (pa - AH.p0 d)) / (1 - pa) := by
    have h1 : (d : ℝ) ≠ 0 := by linarith
    have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
    have h3 : 1 - pa ≠ 0 := h1pa_pos.ne'
    have hpd_mul : AH.pd d * (1 - AH.p0 d) = AH.p0 d := by
      unfold AH.pd AH.p0
      field_simp [h1, h2]
      ring
    change px / (1 - pa) - AH.pd d = ((px - AH.p0 d) + AH.pd d * (pa - AH.p0 d)) / (1 - pa)
    rw [eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
    linarith [hpd_mul]
  have hpd_nn : 0 ≤ AH.pd d := by unfold AH.pd; positivity
  have hpd_le1 : AH.pd d ≤ 1 := by
    unfold AH.pd
    rw [div_le_one (by linarith)]
    linarith
  have habs : |SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d| ≤
      (1 + lamc d) * (|px - AH.p0 d| + |pa - AH.p0 d|) := by
    rw [hdiff, abs_div, abs_of_pos h1pa_pos]
    have hnum : |(px - AH.p0 d) + AH.pd d * (pa - AH.p0 d)| ≤
        |px - AH.p0 d| + |pa - AH.p0 d| := by
      calc |(px - AH.p0 d) + AH.pd d * (pa - AH.p0 d)|
          ≤ |px - AH.p0 d| + |AH.pd d * (pa - AH.p0 d)| := abs_add_le _ _
        _ = |px - AH.p0 d| + AH.pd d * |pa - AH.p0 d| := by rw [abs_mul, abs_of_nonneg hpd_nn]
        _ ≤ |px - AH.p0 d| + 1 * |pa - AH.p0 d| := by
            gcongr
        _ = |px - AH.p0 d| + |pa - AH.p0 d| := by ring
    have hinv : (1 - pa)⁻¹ ≤ 1 + lamc d := by
      have hpos : (0 : ℝ) < 1 + lamc d := by linarith
      rw [inv_le_comm₀ h1pa_pos hpos]
      simpa [one_div] using h1pa_ge
    rw [div_eq_mul_inv]
    calc |(px - AH.p0 d) + AH.pd d * (pa - AH.p0 d)| * (1 - pa)⁻¹
        ≤ (|px - AH.p0 d| + |pa - AH.p0 d|) * (1 + lamc d) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
      _ = (1 + lamc d) * (|px - AH.p0 d| + |pa - AH.p0 d|) := by ring
  have hsq1 : (SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d) ^ 2 ≤
      ((1 + lamc d) * (|px - AH.p0 d| + |pa - AH.p0 d|)) ^ 2 := by
    rw [← sq_abs (SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (|px - AH.p0 d| + |pa - AH.p0 d|) ^ 2 ≤
      2 * ((px - AH.p0 d) ^ 2 + (pa - AH.p0 d) ^ 2) := by
    nlinarith [sq_nonneg (|px - AH.p0 d| - |pa - AH.p0 d|),
      sq_abs (px - AH.p0 d), sq_abs (pa - AH.p0 d)]
  calc (SCCutsPre.sRow (SCCutsPre.muC G d) a x - AH.pd d) ^ 2
      ≤ ((1 + lamc d) * (|px - AH.p0 d| + |pa - AH.p0 d|)) ^ 2 := hsq1
    _ = (1 + lamc d) ^ 2 * (|px - AH.p0 d| + |pa - AH.p0 d|) ^ 2 := by rw [mul_pow]
    _ ≤ (1 + lamc d) ^ 2 * (2 * ((px - AH.p0 d) ^ 2 + (pa - AH.p0 d) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = 2 * (1 + lamc d) ^ 2 * ((px - AH.p0 d) ^ 2 + (pa - AH.p0 d) ^ 2) := by ring

private lemma condE_occB_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) (x : V)
    {σ : V → Bool} (hσ : 0 < μ σ) :
    0 ≤ SCCutsPre.condE μ B (SCCutsPre.occB x) σ ∧
      SCCutsPre.condE μ B (SCCutsPre.occB x) σ ≤ 1 := by
  unfold SCCutsPre.condE
  have hden : 0 < ∑ τ : V → Bool, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
    have hle := Finset.single_le_sum
      (f := fun τ : V → Bool => if (∀ z ∈ B, τ z = σ z) then μ τ else 0)
      (fun τ _ => by split_ifs; exact hμ τ; exact le_rfl) (Finset.mem_univ σ)
    simp at hle
    exact lt_of_lt_of_le hσ hle
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun τ _ => ?_) hden.le
    split_ifs
    · exact mul_nonneg (hμ τ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
    · exact le_rfl
  · rw [div_le_one hden]
    refine Finset.sum_le_sum fun τ _ => ?_
    split_ifs
    · have h1 : SCCutsPre.occB x τ ≤ 1 := by unfold SCCutsPre.occB; split_ifs <;> norm_num
      nlinarith [hμ τ]
    · exact le_rfl

/-- **[P21-TO-P22-PT]** (`proof/cuts.md:283–289`): pointwise reduction of the `(P22)` sum to
`2 ∑_{X1} |E_μ[Y_i | σ_P]|² + C (#X2 + graphPathBias G d P)`. -/
theorem p21_to_p22_pt_proof {d : ℕ} (hd : 2 ≤ d) : P21ToP22PtStmt d := by
  set C : ℝ := max ((d : ℝ) + 1) (4 * (1 + lamc d) ^ 2 * ((d : ℝ) + 2)) with hC_def
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg P
  dsimp only
  set X := SCCutsPre.exRoots G P
  set X1 := X.filter (fun x => (SCCutsPre.pivots G P x).card = 1)
  set X2 := X.filter (fun x => 2 ≤ (SCCutsPre.pivots G P x).card)
  intro a ha_eq σ hσ
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  have hμ_nn : ∀ τ, 0 ≤ SCCutsPre.muC G d τ := (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => hlam)).1
  have hden_pos : 0 < ∑ τ : V → Bool, if (∀ z ∈ P.toFinset, τ z = σ z) then SCCutsPre.muC G d τ else 0 := by
    have hle := Finset.single_le_sum
      (f := fun τ : V → Bool => if (∀ z ∈ P.toFinset, τ z = σ z) then SCCutsPre.muC G d τ else 0)
      (fun τ _ => by split_ifs; exact hμ_nn τ; exact le_rfl) (Finset.mem_univ σ)
    rw [if_pos (fun _ _ => rfl)] at hle
    exact lt_of_lt_of_le hσ hle
  -- Partition `X` into `X1` and `X2`
  have hX_split : ∀ u : V,
      ∑ x ∈ X.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2 =
        (∑ x ∈ X1.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) +
        (∑ x ∈ X2.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not (X.filter (fun x => G.Adj u x))
      (fun x => (SCCutsPre.pivots G P x).card = 1)]
    congr 1
    · congr 1; ext x; simp only [X1, Finset.mem_filter]; tauto
    · congr 1; ext x
      simp only [X2, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxX, hadj⟩, hne1⟩
        have hpos := Finset.card_pos.2 (SCCutsPre.N.p5_aux.pivots_nonempty_of_mem_exRoots G hxX)
        exact ⟨⟨hxX, by omega⟩, hadj⟩
      · rintro ⟨⟨hxX, hge2⟩, hadj⟩
        exact ⟨⟨hxX, hadj⟩, by omega⟩
  have hLHS_split : (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) =
      (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X1.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) +
      (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X2.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp
    · exact hX_split u
  -- Part A: bound the `X2` sum by `(d + 1) * X2.card`
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpd0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
  have hpd1 : AH.pd d ≤ 1 := by unfold AH.pd; rw [div_le_one (by linarith)]; linarith
  have hterm_le1 : ∀ x : V,
      (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2 ≤ 1 := by
    intro x
    obtain ⟨h0, h1⟩ := condE_occB_bounds hμ_nn P.toFinset x hσ
    nlinarith
  have hX2_bd : (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X2.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) ≤
      ((d : ℝ) + 1) * (X2.card : ℝ) := by
    have h1 : (∑ u ∈ P.toFinset, if σ u then 0 else
          ∑ x ∈ X2.filter (fun x => G.Adj u x),
            (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) ≤
        ∑ u ∈ P.toFinset, ∑ x ∈ X2, if G.Adj u x then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_filter]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => zero_le_one
      · exact Finset.sum_le_sum fun x _ => hterm_le1 x
    refine h1.trans ?_
    rw [Finset.sum_comm]
    calc ∑ x ∈ X2, ∑ u ∈ P.toFinset, (if G.Adj u x then (1 : ℝ) else 0)
        ≤ ∑ x ∈ X2, ((d : ℝ) + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : P.toFinset.filter (fun u => G.Adj u x) ⊆ G.neighborFinset x := by
            intro u hu
            rw [SimpleGraph.mem_neighborFinset]
            exact (Finset.mem_filter.1 hu).2.symm
          have hcard : (P.toFinset.filter (fun u => G.Adj u x)).card ≤ d + 1 :=
            (Finset.card_le_card hsub).trans
              (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x)
          exact_mod_cast hcard
      _ = ((d : ℝ) + 1) * (X2.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Part B: rewrite the `X1` sum as a single sum over `↥X1`
  have ha_mem : ∀ i : ↥X1, a i ∈ P.toFinset ∧ G.Adj i.1 (a i) := fun i => by
    have : a i ∈ SCCutsPre.pivots G P i.1 := by rw [ha_eq i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  have hX1_eq : (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X1.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) =
      ∑ i : ↥X1, if σ (a i) then 0 else
        (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ - AH.pd d) ^ 2 := by
    have hstep : (∑ u ∈ P.toFinset, if σ u then 0 else
          ∑ x ∈ X1.filter (fun x => G.Adj u x),
            (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) =
        ∑ u ∈ P.toFinset, ∑ i : ↥X1, if a i = u then
          (if σ (a i) then 0 else
            (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ - AH.pd d) ^ 2)
        else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_filter]
      have hset : (X1.filter (fun x => G.Adj u x)) =
          ((univ : Finset ↥X1).filter (fun i => a i = u)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hx1, hadj⟩
          refine ⟨⟨x, hx1⟩, ?_, rfl⟩
          have hpiv : u ∈ SCCutsPre.pivots G P x := Finset.mem_filter.2 ⟨hu, hadj.symm⟩
          rw [ha_eq ⟨x, hx1⟩, Finset.mem_singleton] at hpiv
          exact hpiv.symm
        · rintro ⟨⟨y, hy1⟩, hay, rfl⟩
          exact ⟨hy1, by rw [← hay]; exact (ha_mem ⟨y, hy1⟩).2.symm⟩
      by_cases hσu : σ u = true
      · rw [if_pos hσu]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hai : a i = u := (Finset.mem_filter.1 hi).2
        rw [hai, if_pos hσu]
      · rw [if_neg hσu, hset, Finset.sum_map]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hai : a i = u := (Finset.mem_filter.1 hi).2
        simp [hai, hσu]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq P.toFinset (a i), if_pos (ha_mem i).1]
  -- Pointwise bound on each `i : ↥X1`
  have hX1_pt : ∀ i : ↥X1,
      (if σ (a i) then 0 else
        (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ - AH.pd d) ^ 2) ≤
      2 * SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
          (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2 +
        2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 - AH.pd d) ^ 2 := by
    intro i
    by_cases hσa : σ (a i) = true
    · rw [if_pos hσa]; positivity
    · rw [if_neg hσa]
      have hcondY : SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
            (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ =
          SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 -
            SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ := by
        unfold SCCutsPre.condE
        have hnum : (∑ τ : V → Bool, if (∀ z ∈ P.toFinset, τ z = σ z) then
              SCCutsPre.muC G d τ * SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1 τ else 0) =
            SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 *
              (∑ τ : V → Bool, if (∀ z ∈ P.toFinset, τ z = σ z) then SCCutsPre.muC G d τ else 0) -
              (∑ τ : V → Bool, if (∀ z ∈ P.toFinset, τ z = σ z) then
                SCCutsPre.muC G d τ * SCCutsPre.occB i.1 τ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs with hτ
          · have hτa : τ (a i) = false := by
              have h1 := hτ (a i) (ha_mem i).1
              cases h2 : σ (a i)
              · exact h1.trans h2
              · exact absurd h2 hσa
            unfold SCCutsPre.Yrow SCCutsPre.occB
            simp only [hτa, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
            ring
          · ring
        rw [hnum, sub_div, mul_div_cancel_right₀ _ hden_pos.ne']
      set u := SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ
      set s := SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1
      rw [hcondY]
      nlinarith [sq_nonneg ((s - u) + (s - AH.pd d))]
  -- Bound the bias sum over `↥X1` by `4 * (1 + lamc d)^2 * (d + 2) * graphPathBias G d P`
  have hbias_sum : ∑ i : ↥X1, 2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 - AH.pd d) ^ 2 ≤
      4 * (1 + lamc d) ^ 2 * ((d : ℝ) + 2) * graphPathBias G d P := by
    have h1 : ∑ i : ↥X1, 2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 - AH.pd d) ^ 2 ≤
        4 * (1 + lamc d) ^ 2 * ∑ i : ↥X1,
          ((SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB i.1) - AH.p0 d) ^ 2 +
            (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) - AH.p0 d) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hs := sRow_sub_pd_sq_le G hd (a i) i.1
      linarith
    refine h1.trans ?_
    have h2 : ∑ i : ↥X1,
          ((SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB i.1) - AH.p0 d) ^ 2 +
            (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) - AH.p0 d) ^ 2) ≤
        ((d : ℝ) + 2) * graphPathBias G d P := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := P.toFinset) (g := a)
        (fun i _ => (ha_mem i).1)]
      unfold graphPathBias
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      set Fu := (univ : Finset ↥X1).filter (fun i => a i = u)
      set bu : ℝ := ∑ y ∈ insert u (G.neighborFinset u),
        (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB y) - AH.p0 d) ^ 2
      rw [Finset.sum_add_distrib]
      have hpart1 : ∑ i ∈ Fu, (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB i.1) - AH.p0 d) ^ 2 ≤ bu := by
        have hsub : Fu.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ insert u (G.neighborFinset u) := by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
          have hai : a i = u := (Finset.mem_filter.1 hi).2
          exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u i.1).2
            (by rw [← hai]; exact (ha_mem i).2.symm))
        have heq : ∑ i ∈ Fu, (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB i.1) - AH.p0 d) ^ 2 =
            ∑ y ∈ Fu.map ⟨Subtype.val, Subtype.val_injective⟩,
              (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB y) - AH.p0 d) ^ 2 := by
          rw [Finset.sum_map]; rfl
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      have hpart2 : ∑ i ∈ Fu, (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) - AH.p0 d) ^ 2 ≤
          ((d : ℝ) + 1) * bu := by
        have hcongr : ∑ i ∈ Fu, (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) - AH.p0 d) ^ 2 =
            (Fu.card : ℝ) * (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB u) - AH.p0 d) ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcard : Fu.card ≤ d + 1 := by
          have hsub : Fu.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.neighborFinset u := by
            intro y hy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
            have hai : a i = u := (Finset.mem_filter.1 hi).2
            exact (SimpleGraph.mem_neighborFinset G u i.1).2 (by rw [← hai]; exact (ha_mem i).2.symm)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at h1
          exact h1.trans (hdeg u)
        have hsing : (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB u) - AH.p0 d) ^ 2 ≤ bu :=
          Finset.single_le_sum (f := fun y =>
              (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB y) - AH.p0 d) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_insert_self u _)
        have hbu0 : 0 ≤ bu := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (Fu.card : ℝ) * (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB u) - AH.p0 d) ^ 2
            ≤ ((d : ℝ) + 1) * (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB u) - AH.p0 d) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
          _ ≤ ((d : ℝ) + 1) * bu := mul_le_mul_of_nonneg_left hsing (by positivity)
      linarith
    have h4pos : 0 ≤ 4 * (1 + lamc d) ^ 2 := by positivity
    calc 4 * (1 + lamc d) ^ 2 * ∑ i : ↥X1,
            ((SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB i.1) - AH.p0 d) ^ 2 +
              (SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) - AH.p0 d) ^ 2)
        ≤ 4 * (1 + lamc d) ^ 2 * (((d : ℝ) + 2) * graphPathBias G d P) :=
          mul_le_mul_of_nonneg_left h2 h4pos
      _ = 4 * (1 + lamc d) ^ 2 * ((d : ℝ) + 2) * graphPathBias G d P := by ring
  -- Combine all parts
  have hX1_sum : (∑ u ∈ P.toFinset, if σ u then 0 else
        ∑ x ∈ X1.filter (fun x => G.Adj u x),
          (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2) ≤
      2 * (∑ i : ↥X1, SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
          (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2) +
        4 * (1 + lamc d) ^ 2 * ((d : ℝ) + 2) * graphPathBias G d P := by
    rw [hX1_eq]
    calc ∑ i : ↥X1, (if σ (a i) then 0 else
            (SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset (SCCutsPre.occB i.1) σ - AH.pd d) ^ 2)
        ≤ ∑ i : ↥X1, (2 * SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
              (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2 +
            2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 - AH.pd d) ^ 2) :=
          Finset.sum_le_sum fun i _ => hX1_pt i
      _ = 2 * (∑ i : ↥X1, SCCutsPre.condE (SCCutsPre.muC G d) P.toFinset
              (SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) i.1) σ ^ 2) +
            ∑ i : ↥X1, 2 * (SCCutsPre.sRow (SCCutsPre.muC G d) (a i) i.1 - AH.pd d) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by linarith [hbias_sum]
  have hC1 : (d : ℝ) + 1 ≤ C := le_max_left _ _
  have hC2 : 4 * (1 + lamc d) ^ 2 * ((d : ℝ) + 2) ≤ C := le_max_right _ _
  have hBias0 : 0 ≤ graphPathBias G d P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX2_0 : (0 : ℝ) ≤ (X2.card : ℝ) := Nat.cast_nonneg _
  rw [hLHS_split]
  nlinarith

end CritFPTAS.SCCutsPivot.N
