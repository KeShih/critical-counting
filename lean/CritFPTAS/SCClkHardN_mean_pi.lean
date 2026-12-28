import CritFPTAS.SCClkHardDefs
import CritFPTAS.SCClkHardLib

/-!
# CLOCKS-HARD node `mean_pi` (proof; obligation `scclkhard`)

Proves the frozen statement `SCClkHard.MeanPiStmt d` (`SCClkHardNodes.lean:53`, `proof/clocks.md:520`).
Imports only sorry-free modules (`SCClkHardDefs`, `SCClkHardLib`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `f̂_i` reads only the block `B_i` (`SCClkHardDefs.lean:105`). -/
theorem mean_pi_fHat_restrict (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (pK : ℝ)
    (i : V) (r : List (Finset V)) :
    fHat P l u pK i (SCClock.annSet (SCClock.recRestrict (SCClkRows.nbH P l i) r)) =
      fHat P l u pK i (SCClock.annSet r) := by
  rw [SCClock.ClockData.annSet_recRestrict]
  unfold fHat
  congr 2
  refine prod_congr rfl fun v hv => ?_
  simp [hv]

/-- Reduction under `π` to the single-block experiment on `B_i` (`SCClockNodes.lean:249`). -/
theorem mean_pi_block_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) {i : V}
    (hi : i ∈ sepRoots P l) :
    ∑ r ∈ (hardExp P l u ε).recs K,
        (hardExp P l u ε).blockLaw (sepRoots P l) (SCClkRows.nbH P l) r *
          fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r) =
      ∑ r' ∈ ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recs K,
        ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recordProb r' *
          fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r') := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set pK := 1 - (1 - ε) ^ K
  have hM : M.Valid := L.hardExp_valid hd P l hu hε0.le hε1.le
  let g : V → List (Finset V) → ℝ := fun j r' =>
    if j = i then fHat P l u pK i (SCClock.annSet r') else 1
  have hprod : ∀ r, ∏ j ∈ J, g j (SCClock.recRestrict (Bs j) r) =
      fHat P l u pK i (SCClock.annSet r) := by
    intro r
    rw [prod_eq_single i]
    · simp only [g, ↓reduceIte]
      exact mean_pi_fHat_restrict P l u pK i r
    · intro j _ hji
      simp [g, hji]
    · intro h
      exact absurd hi h
  have hsum := SCClock.ClockData.sum_blockLaw_mul_prod hM J Bs (L.pairwiseDisjoint_nbH P l) rfl K g
  have hlhs : ∑ r ∈ M.recs K, M.blockLaw J Bs r * fHat P l u pK i (SCClock.annSet r) =
      ∑ r ∈ M.recs K, M.blockLaw J Bs r * ∏ j ∈ J, g j (SCClock.recRestrict (Bs j) r) :=
    sum_congr rfl fun r _ => by rw [hprod r]
  rw [hlhs, hsum, prod_eq_single i]
  · simp [g]
  · intro j _ hji
    have hgj : ∀ r', (M.restrictB (Bs j)).recordProb r' * g j r' =
        (M.restrictB (Bs j)).recordProb r' := fun r' => by simp [g, hji]
    rw [sum_congr rfl fun r' _ => hgj r']
    exact SCClock.ClockData.sum_recordProb (SCClock.ClockData.restrictB_valid hM (Bs j)) K
  · intro h
    exact absurd hi h

/-- Product-Bernoulli unbiasedness of the vacancy estimator (`proof/clocks.md:519`). -/
theorem mean_pi_bern_vac (C : Finset V) {p : ℝ} (hp : p ≠ 0) :
    ∑ A ∈ C.powerset, p ^ A.card * (1 - p) ^ (C \ A).card *
        ∏ v ∈ C, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) =
      if C = ∅ then 1 else 0 := by
  have hterm : ∀ A ∈ C.powerset,
      p ^ A.card * (1 - p) ^ (C \ A).card *
          ∏ v ∈ C, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) =
        (p * (1 - 1 / p)) ^ A.card * (1 - p) ^ (C.card - A.card) := by
    intro A hA
    have hAC : A ⊆ C := mem_powerset.1 hA
    have hprod : ∏ v ∈ C, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) = (1 - 1 / p) ^ A.card := by
      conv_lhs => rw [← union_sdiff_of_subset hAC, prod_union disjoint_sdiff]
      have h1 : ∏ v ∈ A, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) = (1 - 1 / p) ^ A.card := by
        have h1' : ∀ v ∈ A, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) = 1 - 1 / p :=
          fun v hv => by rw [if_pos hv]
        rw [prod_congr rfl h1', prod_const]
      have h2 : ∏ v ∈ C \ A, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) = 1 :=
        prod_eq_one fun v hv => by simp [(mem_sdiff.1 hv).2]
      rw [h1, h2, mul_one]
    rw [hprod, card_sdiff_of_subset hAC, mul_pow]
    ring
  rw [sum_congr rfl hterm, sum_pow_mul_eq_add_pow]
  have hzero : p * (1 - 1 / p) + (1 - p) = 0 := by
    field_simp
    ring
  rw [hzero]
  by_cases hC : C = ∅
  · simp [hC]
  · rw [if_neg hC, zero_pow (card_ne_zero.2 (nonempty_iff_ne_empty.2 hC))]

/-- Single-block unbiasedness: `E_{P_{B_i}}[f̂_i] = E_H[f_i]` (`proof/clocks.md:520`). -/
theorem mean_pi_unbiased_one (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 0 < K) (i : V) :
    ∑ r' ∈ ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recs K,
        ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).recordProb r' *
          fHat P l u (1 - (1 - ε) ^ K) i (SCClock.annSet r') =
      SCClock.hcE P.GS (labAct P l u) (SCClkRows.extV P l) (fHard P l u i) := by
  set M' := (hardExp P l u ε).restrictB (SCClkRows.nbH P l i)
  set pK := 1 - (1 - ε) ^ K
  have hqK_lt : (1 - ε) ^ K < 1 := pow_lt_one₀ (by linarith) (by linarith) (Nat.ne_of_gt hK)
  have hpK : pK ≠ 0 := by linarith
  have hinner : ∀ I : Finset V,
      ∑ r' ∈ M'.recs K, M'.recW I r' * fHat P l u pK i (SCClock.annSet r') = fHard P l u i I := by
    intro I
    rw [SCClock.ClockData.sum_recs_recW_mul]
    have hM'B : M'.B = SCClkRows.nbH P l i := rfl
    have hM'eps : M'.ε = ε := rfl
    rw [hM'B, hM'eps]
    set C := I ∩ SCClkRows.nbH P l i
    have h1p : (1 - ε) ^ K = 1 - pK := by simp [pK]
    simp_rw [h1p, sub_sub_cancel]
    have hsplit :
        ∑ A ∈ C.powerset, pK ^ A.card * (1 - pK) ^ (C \ A).card * fHat P l u pK i A =
          (∑ A ∈ C.powerset, pK ^ A.card * (1 - pK) ^ (C \ A).card) *
              (1 / ((d : ℝ) - 1) / labB d (u i)) +
            labActD d (u i) *
              ∑ A ∈ C.powerset, pK ^ A.card * (1 - pK) ^ (C \ A).card *
                ∏ v ∈ C, (1 - (if v ∈ A then (1 : ℝ) else 0) / pK) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have hAC : A ⊆ C := mem_powerset.1 hA
      have hprod_sub :
          ∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then (1 : ℝ) else 0) / pK) =
            ∏ v ∈ C, (1 - (if v ∈ A then (1 : ℝ) else 0) / pK) := by
        symm
        refine prod_subset inter_subset_right fun v _ hvC => ?_
        have hvA : v ∉ A := fun h => hvC (hAC h)
        simp [hvA]
      unfold fHat
      rw [hprod_sub]
      ring
    rw [hsplit, SCClock.ClockData.bern_sum C pK, mean_pi_bern_vac C hpK, one_mul]
    rfl
  calc ∑ r' ∈ M'.recs K, M'.recordProb r' * fHat P l u pK i (SCClock.annSet r')
      = ∑ r' ∈ M'.recs K, ∑ I ∈ indepSets M'.G M'.S,
          M'.gibbs I * (M'.recW I r' * fHat P l u pK i (SCClock.annSet r')) := by
        refine sum_congr rfl fun r' _ => ?_
        unfold SCClock.ClockData.recordProb
        rw [sum_mul]
        refine sum_congr rfl fun I _ => by ring
    _ = ∑ I ∈ indepSets M'.G M'.S, M'.gibbs I *
          ∑ r' ∈ M'.recs K, M'.recW I r' * fHat P l u pK i (SCClock.annSet r') := by
        rw [sum_comm]
        refine sum_congr rfl fun I _ => by rw [mul_sum]
    _ = ∑ I ∈ indepSets P.GS (SCClkRows.extV P l),
          (hardExp P l u ε).gibbs I * fHard P l u i I := by
        refine sum_congr rfl fun I _ => ?_
        rw [hinner I]
        rfl
    _ = SCClock.hcE P.GS (labAct P l u) (SCClkRows.extV P l) (fHard P l u i) := by
        unfold SCClock.hcE
        rw [sum_div]
        refine sum_congr rfl fun I hI => ?_
        unfold SCClock.ClockData.gibbs
        change (if I ∈ indepSets P.GS (SCClkRows.extV P l) then
            (∏ v ∈ I, labAct P l u v) / SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l)
          else 0) * fHard P l u i I = _
        rw [if_pos hI, div_mul_eq_mul_div]

/-- `X_k(J) = −1` at an occupied site (`SCScoresDefs.lean:119`). -/
theorem mean_pi_Xsp_mem {J : Finset V} {k : V} (hk : k ∈ J) :
    AH.Xsp (d := d) J (some k) = -1 := by
  change (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 = -1
  rw [if_pos hk]
  simp

/-- `X_k(J) = 1/(d−1)` at a vacant site (`SCScoresDefs.lean:119`). -/
theorem mean_pi_Xsp_not_mem (hd : 2 ≤ d) {J : Finset V} {k : V} (hk : k ∉ J) :
    AH.Xsp (d := d) J (some k) = 1 / ((d : ℝ) - 1) := by
  change (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 = 1 / ((d : ℝ) - 1)
  rw [if_neg hk, sub_zero]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold qd
  field_simp
  ring

/-- `b(x) = 1 + x/(d−1) ≥ 1` for `x ≥ 0` (`SCScoresDefs.lean:136`). -/
theorem mean_pi_one_le_labB (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  unfold labB
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := div_nonneg hx hd1.le
  linarith

/-- Per-configuration reweighting for `F` (`SCScoresDefs.lean:124`). -/
theorem mean_pi_perJ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) * ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (mean_pi_one_le_labB hd (hu k hk).1)).ne'
  have h1 : ∀ k ∈ SCForest.exX P l, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    by_cases hkJ : k ∈ J
    · rw [mean_pi_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hk
      field_simp
      ring
    · rw [mean_pi_Xsp_not_mem hd hkJ, if_neg hkJ]
      unfold labB
      ring
  have h2 : ∀ v, labAct P l u v =
      lamc d * (if v ∈ SCForest.exX P l then (1 - u v) / labB d (u v) else 1) := by
    intro v
    unfold labAct
    split_ifs <;> ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_congr rfl (fun v _ => h2 v), prod_mul_distrib,
    prod_ite_mem, prod_ite_mem, inter_comm]
  ring

/-- Per-configuration reweighting on `X \ {i}` for `i ∉ J` (`SCScoresDefs.lean:124`). -/
theorem mean_pi_perJ_erase (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} {J : Finset V} (hiJ : i ∉ J) :
    (∏ _v ∈ J, lamc d) *
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ (SCForest.exX P l).erase i, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (mean_pi_one_le_labB hd (hu k hk).1)).ne'
  have h1 : ∀ k ∈ (SCForest.exX P l).erase i, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    have hkX : k ∈ SCForest.exX P l := mem_of_mem_erase hk
    by_cases hkJ : k ∈ J
    · rw [mean_pi_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hkX
      field_simp
      ring
    · rw [mean_pi_Xsp_not_mem hd hkJ, if_neg hkJ]
      unfold labB
      ring
  have h2 : ∀ v ∈ J, labAct P l u v =
      lamc d * (if v ∈ (SCForest.exX P l).erase i then (1 - u v) / labB d (u v) else 1) := by
    intro v hv
    have hvi : v ≠ i := fun h => hiJ (h ▸ hv)
    unfold labAct
    by_cases hvX : v ∈ SCForest.exX P l
    · rw [if_pos hvX, if_pos (mem_erase.2 ⟨hvi, hvX⟩)]; ring
    · rw [if_neg hvX, if_neg (fun h => hvX (mem_of_mem_erase h)), mul_one]
  rw [prod_congr rfl h1, prod_mul_distrib, prod_congr rfl h2, prod_mul_distrib,
    prod_ite_mem, prod_ite_mem, inter_comm]
  ring

/-- Expansion of `maDer` at a singleton `{i}` (`SCScoresDefs.lean:51`). -/
theorem mean_pi_maDer_singleton (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {i : V}
    (hi : i ∈ SCForest.exX P l) :
    maDer (SCForest.exX P l) (labCoef P l) {i} u =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          (AH.Xsp (d := d) J (some i) *
            ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  unfold maDer labCoef SCClock.hcE
  have hinner : ∀ J : Finset V,
      ∑ S ∈ (SCForest.exX P l).powerset.filter (fun S => {i} ⊆ S),
          (∏ k ∈ S, AH.Xsp (d := d) J (some k)) * ∏ k ∈ S \ {i}, u k =
        AH.Xsp (d := d) J (some i) *
          ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    rw [prod_one_add, mul_sum]
    refine sum_bij' (fun S _ => S.erase i) (fun R _ => insert i R) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      exact mem_powerset.2 (erase_subset_erase i hS.1)
    · intro R hR
      have hR' : R ⊆ (SCForest.exX P l).erase i := mem_powerset.1 hR
      rw [mem_filter, mem_powerset, singleton_subset_iff]
      exact ⟨insert_subset hi (hR'.trans (erase_subset i _)), mem_insert_self i R⟩
    · intro S hS
      exact insert_erase (singleton_subset_iff.1 (mem_filter.1 hS).2)
    · intro R hR
      exact erase_insert (fun h => notMem_erase i _ (mem_powerset.1 hR h))
    · intro S hS
      have hiS : i ∈ S := singleton_subset_iff.1 (mem_filter.1 hS).2
      rw [sdiff_singleton_eq_erase, prod_mul_distrib, ← mul_prod_erase S _ hiS]
      ring
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← hinner J, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  ring

/-- Independent sets of `V(H)` avoiding `B_i` are those of `delN V(H) i` (`SCClkHardLib.lean:36`). -/
theorem mean_pi_indep_filter_nbH (P : DirectedProblem V d) (l : List V) {i : V}
    (hi : i ∈ SCForest.exX P l) :
    (indepSets P.GS (SCClkRows.extV P l)).filter (fun I => I ∩ SCClkRows.nbH P l i = ∅) =
      indepSets P.GS (delN P.GS (SCClkRows.extV P l) i) := by
  have hiT : i ∈ SCClkRows.extV P l := L.root_mem_extV hi
  have hil : i ∉ l.toFinset := (mem_sdiff.1 hiT).2
  ext I
  rw [mem_filter, SCClock.mem_indepSets, SCClock.mem_indepSets]
  constructor
  · rintro ⟨⟨hIT, hI⟩, hdisj⟩
    refine ⟨fun x hx => ?_, hI⟩
    have hxT : x ∈ SCClkRows.extV P l := hIT hx
    have hxl : x ∉ l.toFinset := (mem_sdiff.1 hxT).2
    have hxnb : x ∉ SCClkRows.nbH P l i := fun h => by
      have : x ∈ I ∩ SCClkRows.nbH P l i := mem_inter.2 ⟨hx, h⟩
      rw [hdisj] at this
      exact notMem_empty x this
    unfold delN
    rw [mem_filter, mem_erase]
    refine ⟨⟨fun hxi => hxnb (L.mem_nbH.2 (Or.inl hxi)), hxT⟩, fun hadj => ?_⟩
    exact hxnb (L.mem_nbH.2 (Or.inr ⟨hadj, hil, hxl⟩))
  · rintro ⟨hIdel, hI⟩
    have hIT : I ⊆ SCClkRows.extV P l := fun x hx => by
      have hx' := hIdel hx
      unfold delN at hx'
      exact (mem_erase.1 (mem_filter.1 hx').1).2
    refine ⟨⟨hIT, hI⟩, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxI, hxnb⟩ := mem_inter.1 hx
    have hx' := hIdel hxI
    unfold delN at hx'
    rw [mem_filter, mem_erase] at hx'
    rcases L.mem_nbH.1 hxnb with rfl | hadj
    · exact hx'.1.1 rfl
    · exact hx'.2 hadj.1

/-- Singleton (C36): `E_H[f_i] = z_i(u)` for any root `i ∈ X` (`proof/clocks.md:491`). -/
theorem mean_pi_hcE_fHard_eq_maZ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l) :
    SCClock.hcE P.GS (labAct P l u) (SCClkRows.extV P l) (fHard P l u i) =
      maZ (SCForest.exX P l) (labCoef P l) u i := by
  set T := SCClkRows.extV P l
  set b := labAct P l u
  set bi := labB d (u i)
  set Pb' := ∏ k ∈ (SCForest.exX P l).erase i, labB d (u k)
  set W := SCClock.Zw P.GS b T
  set A := SCClock.Zw P.GS b (T.erase i)
  set B := SCClock.Zw P.GS b (delN P.GS T i)
  set Z0 := SCClock.Zw P.GS (fun _ => lamc d) T
  have hiT : i ∈ T := L.root_mem_extV hi
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hbi : bi ≠ 0 := (lt_of_lt_of_le one_pos (mean_pi_one_le_labB hd (hu i hi).1)).ne'
  have hPb' : Pb' ≠ 0 := (prod_pos fun k hk =>
    lt_of_lt_of_le one_pos (mean_pi_one_le_labB hd (hu k (mem_of_mem_erase hk)).1)).ne'
  have hW : W ≠ 0 := (SCClock.Zw_pos (fun v => (L.labAct_nonneg_le hd hu v).1) T).ne'
  have hZ0 : Z0 ≠ 0 := (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) T).ne'
  have hLHS : SCClock.hcE P.GS b T (fHard P l u i) =
      1 / ((d : ℝ) - 1) / bi + labActD d (u i) * (B / W) := by
    unfold SCClock.hcE fHard
    have hsum :
        ∑ I ∈ indepSets P.GS T, (∏ v ∈ I, b v) *
            (1 / ((d : ℝ) - 1) / bi +
              labActD d (u i) * (if I ∩ SCClkRows.nbH P l i = ∅ then 1 else 0)) =
          1 / ((d : ℝ) - 1) / bi * W + labActD d (u i) * B := by
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      · rw [← sum_mul]
        change W * (1 / ((d : ℝ) - 1) / bi) = 1 / ((d : ℝ) - 1) / bi * W
        ring
      · have hvac :
            ∑ I ∈ indepSets P.GS T, (∏ v ∈ I, b v) *
                (labActD d (u i) * (if I ∩ SCClkRows.nbH P l i = ∅ then 1 else 0)) =
              labActD d (u i) *
                ∑ I ∈ (indepSets P.GS T).filter (fun I => I ∩ SCClkRows.nbH P l i = ∅),
                  ∏ v ∈ I, b v := by
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun I _ => ?_
          split_ifs <;> ring
        rw [hvac, mean_pi_indep_filter_nbH P l hi]
        rfl
    rw [hsum]
    change (1 / ((d : ℝ) - 1) / bi * W + labActD d (u i) * B) / W = _
    field_simp
  have hF : maEval (SCForest.exX P l) (labCoef P l) u = (bi * Pb' * W) / Z0 := by
    rw [← labF_eq_maEval]
    unfold labF SCClock.hcE
    congr 1
    have hprod_eq : ∏ k ∈ SCForest.exX P l, labB d (u k) = bi * Pb' :=
      (mul_prod_erase (SCForest.exX P l) (fun k => labB d (u k)) hi).symm
    change ∑ J ∈ indepSets P.GS T, (∏ _v ∈ J, lamc d) *
        ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) = bi * Pb' * W
    rw [sum_congr rfl fun J _ => mean_pi_perJ hd P l hu J, ← mul_sum, hprod_eq]
    rfl
  have hDer : maDer (SCForest.exX P l) (labCoef P l) {i} u =
      (Pb' * (1 / ((d : ℝ) - 1) * A - lamc d * B)) / Z0 := by
    rw [mean_pi_maDer_singleton P l u hi]
    congr 1
    rw [← sum_filter_add_sum_filter_not (indepSets P.GS T) (fun J => i ∈ J)]
    have hnot : (indepSets P.GS T).filter (fun J => i ∉ J) = indepSets P.GS (T.erase i) := by
      ext J
      rw [mem_filter, SCClock.mem_indepSets, SCClock.mem_indepSets]
      constructor
      · rintro ⟨⟨hJT, hJ⟩, hiJ⟩
        exact ⟨fun x hx => mem_erase.2 ⟨fun h => hiJ (h ▸ hx), hJT hx⟩, hJ⟩
      · rintro ⟨hJT, hJ⟩
        exact ⟨⟨fun x hx => (mem_erase.1 (hJT hx)).2, hJ⟩, fun h => (mem_erase.1 (hJT h)).1 rfl⟩
    have hout :
        ∑ J ∈ (indepSets P.GS T).filter (fun J => i ∉ J), (∏ _v ∈ J, lamc d) *
            (AH.Xsp (d := d) J (some i) *
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) =
          Pb' * (1 / ((d : ℝ) - 1) * A) := by
      rw [hnot]
      have hterm : ∀ J ∈ indepSets P.GS (T.erase i),
          (∏ _v ∈ J, lamc d) * (AH.Xsp (d := d) J (some i) *
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) =
            Pb' * (1 / ((d : ℝ) - 1)) * (∏ v ∈ J, b v) := by
        intro J hJ
        have hiJ : i ∉ J := fun h => notMem_erase i T ((SCClock.mem_indepSets.1 hJ).1 h)
        rw [mean_pi_Xsp_not_mem hd hiJ]
        have hp := mean_pi_perJ_erase hd P l hu hiJ
        calc (∏ _v ∈ J, lamc d) * (1 / ((d : ℝ) - 1) *
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)))
            = 1 / ((d : ℝ) - 1) * ((∏ _v ∈ J, lamc d) *
                ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) := by
              ring
          _ = 1 / ((d : ℝ) - 1) * (Pb' * ∏ v ∈ J, b v) := by rw [hp]
          _ = Pb' * (1 / ((d : ℝ) - 1)) * ∏ v ∈ J, b v := by ring
      rw [sum_congr rfl hterm, ← mul_sum]
      change Pb' * (1 / ((d : ℝ) - 1)) * A = _
      ring
    have hin :
        ∑ J ∈ (indepSets P.GS T).filter (fun J => i ∈ J), (∏ _v ∈ J, lamc d) *
            (AH.Xsp (d := d) J (some i) *
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) =
          -(Pb' * (lamc d * B)) := by
      rw [SCClock.sum_filter_mem_eq hiT]
      have hterm : ∀ J ∈ indepSets P.GS (delN P.GS T i),
          (∏ _v ∈ insert i J, lamc d) * (AH.Xsp (d := d) (insert i J) (some i) *
              ∏ k ∈ (SCForest.exX P l).erase i,
                (1 + u k * AH.Xsp (d := d) (insert i J) (some k))) =
            -(Pb' * lamc d) * (∏ v ∈ J, b v) := by
        intro J hJ
        have hiJ : i ∉ J := by
          intro h
          have h' := (SCClock.mem_indepSets.1 hJ).1 h
          unfold delN at h'
          exact (mem_erase.1 (mem_filter.1 h').1).1 rfl
        have hXeq : ∀ k ∈ (SCForest.exX P l).erase i,
            AH.Xsp (d := d) (insert i J) (some k) = AH.Xsp (d := d) J (some k) := by
          intro k hk
          have hki : k ≠ i := (mem_erase.1 hk).1
          change (1 - (if k ∈ insert i J then (1 : ℝ) else 0)) / qd d - 1 =
            (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1
          simp [hki]
        have hpeq :
            ∏ k ∈ (SCForest.exX P l).erase i,
                (1 + u k * AH.Xsp (d := d) (insert i J) (some k)) =
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) :=
          prod_congr rfl fun k hk => by rw [hXeq k hk]
        rw [prod_insert hiJ, mean_pi_Xsp_mem (mem_insert_self i J), hpeq]
        have hp := mean_pi_perJ_erase hd P l hu hiJ
        calc lamc d * (∏ _v ∈ J, lamc d) * (-1 *
              ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)))
            = -(lamc d) * ((∏ _v ∈ J, lamc d) *
                ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) := by
              ring
          _ = -(lamc d) * (Pb' * ∏ v ∈ J, b v) := by rw [hp]
          _ = -(Pb' * lamc d) * ∏ v ∈ J, b v := by ring
      rw [sum_congr rfl hterm, ← mul_sum]
      change -(Pb' * lamc d) * B = _
      ring
    rw [hin, hout]
    ring
  have hdel : W = A + b i * B := SCClock.Zw_delete b hiT
  have hbi_act : b i = lamc d * (1 - u i) / bi := by
    change labAct P l u i = _
    unfold labAct
    rw [if_pos hi]
  have hA : A = W - lamc d * (1 - u i) / bi * B := by
    rw [← hbi_act, hdel]
    ring
  have hui : u i = ((d : ℝ) - 1) * (bi - 1) := by
    change u i = ((d : ℝ) - 1) * (labB d (u i) - 1)
    unfold labB
    field_simp
    ring
  rw [hLHS]
  unfold maZ maT labActD
  rw [hDer, hF, hA]
  change 1 / ((d : ℝ) - 1) / bi + -(lamc d * ((d : ℝ) / ((d : ℝ) - 1))) / bi ^ 2 * (B / W) = _
  rw [hui]
  field_simp
  ring

end aux

/-- Core unconditional proof of `MeanPiStmt d` (`SCClkHardNodes.lean:53`, `proof/clocks.md:520`). -/
theorem mean_pi_main {d : ℕ} (hd : 2 ≤ d) : MeanPiStmt d := by
  intro V _ _ P l u hu ε hε0 hε1 K hK i hi
  rw [mean_pi_block_eq hd P l hu hε0 hε1 K hi, mean_pi_unbiased_one P l u hε0 hε1 hK i]
  exact mean_pi_hcE_fHard_eq_maZ hd P l hu (sepRoots_subset P l hi)

set_option linter.unusedVariables false in
/-- Frozen node `mean_pi` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:511`). -/
theorem mean_pi {d : ℕ} (hd : 2 ≤ d)
    (H_unbiased : _root_.CritFPTAS.SCClkHard.UnbiasedStmt d)
    (H_c36 : _root_.CritFPTAS.SCClkHard.C36Stmt d) : MeanPiStmt d :=
  mean_pi_main hd

end N

/-- **mean_pi** (`SCClkHardNodes.lean:53`, `proof/clocks.md:520`). -/
theorem mean_pi_proof {d : ℕ} (hd : 2 ≤ d) : MeanPiStmt d :=
  N.mean_pi_main hd

end SCClkHard
end CritFPTAS
