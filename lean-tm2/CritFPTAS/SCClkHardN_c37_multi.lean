import CritFPTAS.SCClkHardSubDefs
import CritFPTAS.SCClockEst

/-!
# CLOCKS-HARD sub-node `c37_multi` (proof; obligation `scclkhard`)

Proves `SCClkHard.C37MultiStmt d` (`SCClkHardSubDefs.lean:149`, `SCClkHardSubNodes.lean:42`,
`proof/clocks.md:491`), providing `N.c37_multi` and `c37_multi_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Upper bound on the vertex-weighted hard-core partition function (`SCClockHC.lean:33`). -/
theorem c37_multi_Zw_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {lam : ℝ} (hb0 : ∀ v, 0 ≤ b v) (hbl : ∀ v, b v ≤ lam) (T : Finset V) :
    SCClock.Zw G b T ≤ (lam + 1) ^ T.card := by
  unfold SCClock.Zw
  have h1 : ∑ J ∈ indepSets G T, ∏ v ∈ J, b v ≤ ∑ J ∈ T.powerset, ∏ v ∈ J, b v :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun J hJ => Finset.mem_powerset.mpr (SCClock.mem_indepSets.mp hJ).1)
      (fun J _ _ => Finset.prod_nonneg fun v _ => hb0 v)
  have h2 : ∑ J ∈ T.powerset, ∏ v ∈ J, b v ≤
      ∑ J ∈ T.powerset, lam ^ J.card * (1 : ℝ) ^ (T.card - J.card) := by
    refine Finset.sum_le_sum fun J _ => ?_
    rw [one_pow, mul_one, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => hb0 v) (fun v _ => hbl v)
  have h3 : ∑ J ∈ T.powerset, lam ^ J.card * (1 : ℝ) ^ (T.card - J.card) = (lam + 1) ^ T.card :=
    Finset.sum_pow_mul_eq_add_pow lam 1 T
  linarith

/-- Discounted activities stay bounded by the initial activity bound (`SCClock.lean:73`). -/
theorem c37_multi_actK_le {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} {lam : ℝ}
    (ha : ∀ v, 0 ≤ M.a v ∧ M.a v ≤ lam) (hε0 : 0 ≤ M.ε) (hε1 : M.ε ≤ 1) (k : ℕ) (v : V) :
    M.actK k v ≤ lam := by
  unfold SCClock.ClockData.actK
  split_ifs
  · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (ha v).1
      _ = M.a v := mul_one _
      _ ≤ lam := (ha v).2
  · exact (ha v).2

/-- Posterior probability of a pattern indicator lies in `[0, 1]` (`SCClock.lean:288`). -/
theorem c37_multi_postE_patInd_mem_Icc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A' : Finset V} (hA' : A' ∈ indepSets M.G M.S) (k : ℕ) (B' ρ : Finset V) :
    0 ≤ M.postE A' k (patInd B' ρ) ∧ M.postE A' k (patInd B' ρ) ≤ 1 := by
  have h1 := SCClock.ClockData.sum_postLaw hM hA' k
  unfold SCClock.ClockData.postE
  constructor
  · refine Finset.sum_nonneg fun I _ =>
      mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A' k I) ?_
    unfold patInd
    split_ifs <;> norm_num
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * patInd B' ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I := Finset.sum_le_sum fun I _ => by
          have hnn := SCClock.ClockData.postLaw_nonneg hM A' k I
          unfold patInd
          split_ifs <;> linarith
      _ = 1 := h1

/-- Uniform upper bound on `sDev` at any independent announced set (`SCClkHardDefs.lean:160`). -/
theorem c37_multi_sDev_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : u ∈ cube (SCForest.exX P l))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {A' : Finset V}
    (hA' : A' ∈ indepSets P.GS (SCClkRows.extV P l)) (k' : ℕ) :
    sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A' k' ≤
      ((sepRoots P l).card : ℝ) * (2 : ℝ) ^ (d + 2) := by
  set M := hardExp P l u ε
  have hM : M.Valid := L.hardExp_valid hd P l hu hε0 hε1
  have hA'_ind : A' ∈ indepSets M.G M.S := hA'
  unfold sDev
  calc ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          devP M (SCClkRows.nbH P l) A' k' i ρ ^ 2
      ≤ ∑ i ∈ sepRoots P l, ∑ _ρ ∈ (SCClkRows.nbH P l i).powerset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ρ _ => ?_
        set Bi := SCClkRows.nbH P l i
        set Mi := M.restrictB Bi
        have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM Bi
        have hAi : A' ∩ Bi ∈ indepSets Mi.G Mi.S := by
          have hA0 := SCClock.mem_indepSets.mp hA'_ind
          exact SCClock.mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA0.1,
            SCClock.ClockData.isIndep_mono Finset.inter_subset_left hA0.2⟩
        have hm := c37_multi_postE_patInd_mem_Icc hM hA'_ind k' Bi ρ
        have hmb := c37_multi_postE_patInd_mem_Icc hMi hAi k' Bi ρ
        change (M.postE A' k' (patInd Bi ρ) - Mi.postE (A' ∩ Bi) k' (patInd Bi ρ)) ^ 2 ≤ 1
        nlinarith
    _ = ∑ i ∈ sepRoots P l, (2 : ℝ) ^ (SCClkRows.nbH P l i).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow,
          Nat.cast_ofNat]
    _ ≤ ∑ _i ∈ sepRoots P l, (2 : ℝ) ^ (d + 2) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i)
    _ = ((sepRoots P l).card : ℝ) * (2 : ℝ) ^ (d + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- One-step likelihood ratio bound on the support of `transProb` (`SCClock.lean:397`). -/
theorem c37_multi_ratio_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : u ∈ cube (SCForest.exX P l))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) {A : Finset V} (hA : IsReach P l A)
    {N : Finset V} (hpos : (hardExp P l u ε).transProb A k N ≠ 0) :
    0 < (hardExp P l u ε).blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k N ∧
      (hardExp P l u ε).transProb A k N /
          (hardExp P l u ε).blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k N ≤
        ((lamc d + 1) ^ (SCClkRows.extV P l).card) ^ ((sepRoots P l).card + 1) ∧
      A ∪ N ∈ indepSets P.GS (SCClkRows.extV P l) := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set K := (lamc d + 1) ^ (SCClkRows.extV P l).card
  have hlam : 0 < lamc d := lamc_pos hd
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK1
  have hM : M.Valid := L.hardExp_valid hd P l hu hε0.le hε1
  have hA_ind : A ∈ indepSets M.G M.S := hA.1
  have hν_pos : 0 < M.transProb A k N :=
    lt_of_le_of_ne (SCClock.ClockData.transProb_nonneg hM A k N) (Ne.symm hpos)
  have hν_eq := SCClock.ClockData.transProb_eq hM hA_ind k N
  have hN : N ⊆ M.B ∩ M.avail A ∧ IsIndep M.G N := by
    by_contra hc
    rw [if_neg hc] at hν_eq
    exact hpos hν_eq
  rw [if_pos hN] at hν_eq
  have hN_avail : N ∈ indepSets M.G (M.avail A) :=
    SCClock.mem_indepSets.mpr ⟨fun v hv => (Finset.mem_inter.mp (hN.1 hv)).2, hN.2⟩
  have hAN_ind : A ∪ N ∈ indepSets M.G M.S := SCClock.ClockData.union_mem_indep hA_ind hN_avail
  set W := M.ε ^ N.card * ∏ v ∈ N, M.actK k v
  have hW_nn : 0 ≤ W :=
    mul_nonneg (pow_nonneg hε0.le _) (Finset.prod_nonneg fun v _ => SCClock.ClockData.actK_nonneg hM k v)
  have hW_pos : 0 < W := by
    refine lt_of_le_of_ne hW_nn ?_
    intro h0
    rw [← h0, zero_mul, zero_div] at hν_eq
    exact hpos hν_eq
  have hZw_le_K : ∀ (M' : SCClock.ClockData V) (k' : ℕ) (T : Finset V),
      M'.a = labAct P l u → M'.ε = ε → T ⊆ SCClkRows.extV P l →
      SCClock.Zw M'.G (M'.actK k') T ≤ K := by
    intro M' k' T ha' hε' hTS
    have hM' : M'.Valid := ⟨fun v => ha' ▸ (L.labAct_nonneg_le hd hu v).1, hε' ▸ hε0.le, hε' ▸ hε1⟩
    have hact_le : ∀ v, M'.actK k' v ≤ lamc d :=
      c37_multi_actK_le (fun v => ha' ▸ L.labAct_nonneg_le hd hu v) (hε' ▸ hε0.le) (hε' ▸ hε1) k'
    calc SCClock.Zw M'.G (M'.actK k') T
        ≤ (lamc d + 1) ^ T.card :=
          c37_multi_Zw_le (SCClock.ClockData.actK_nonneg hM' k') hact_le T
      _ ≤ (lamc d + 1) ^ (SCClkRows.extV P l).card :=
          pow_le_pow_right₀ (by linarith) (Finset.card_le_card hTS)
  have hν_le : M.transProb A k N ≤ W * K := by
    have hZ_num : SCClock.Zw M.G (M.actK (k + 1)) (M.avail (A ∪ N)) ≤ K :=
      hZw_le_K M (k + 1) (M.avail (A ∪ N)) rfl rfl (fun _ hv => (SCClock.ClockData.mem_avail.mp hv).1)
    have hZ_den_ge : 1 ≤ SCClock.Zw M.G (M.actK k) (M.avail A) :=
      SCClock.one_le_Zw (SCClock.ClockData.actK_nonneg hM k) _
    have hZ_den_pos : 0 < SCClock.Zw M.G (M.actK k) (M.avail A) := lt_of_lt_of_le one_pos hZ_den_ge
    rw [hν_eq, div_le_iff₀ hZ_den_pos]
    have h1 : W * SCClock.Zw M.G (M.actK (k + 1)) (M.avail (A ∪ N)) ≤ W * K :=
      mul_le_mul_of_nonneg_left hZ_num hW_pos.le
    have h2 : W * K ≤ W * K * SCClock.Zw M.G (M.actK k) (M.avail A) :=
      le_mul_of_one_le_right (mul_nonneg hW_pos.le hK_pos.le) hZ_den_ge
    linarith
  have hblock_term : ∀ i ∈ J,
      (M.ε ^ (N ∩ Bs i).card * ∏ v ∈ N ∩ Bs i, M.actK k v) * (1 / K) ≤
        (M.restrictB (Bs i)).transProb (A ∩ Bs i) k (N ∩ Bs i) := by
    intro i hi
    set Mi := M.restrictB (Bs i)
    set Ai := A ∩ Bs i
    set Ni := N ∩ Bs i
    have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM (Bs i)
    have hAi : Ai ∈ indepSets Mi.G Mi.S := by
      have hA0 := SCClock.mem_indepSets.mp hA_ind
      exact SCClock.mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA0.1,
        SCClock.ClockData.isIndep_mono Finset.inter_subset_left hA0.2⟩
    have hNi_cond : Ni ⊆ Mi.B ∩ Mi.avail Ai ∧ IsIndep Mi.G Ni := by
      refine ⟨fun v hv => ?_, SCClock.ClockData.isIndep_mono Finset.inter_subset_left hN.2⟩
      have hvN : v ∈ N := (Finset.mem_inter.mp hv).1
      have hvBi : v ∈ Bs i := (Finset.mem_inter.mp hv).2
      have hvav := SCClock.ClockData.mem_avail.mp (Finset.mem_inter.mp (hN.1 hvN)).2
      exact Finset.mem_inter.mpr ⟨hvBi, SCClock.ClockData.mem_avail.mpr
        ⟨hvav.1, fun h => hvav.2.1 (Finset.mem_inter.mp h).1,
          fun w hw => hvav.2.2 w (Finset.mem_inter.mp hw).1⟩⟩
    have hti := SCClock.ClockData.transProb_eq hMi hAi k Ni
    rw [if_pos hNi_cond] at hti
    have hprod_eq : ∏ v ∈ Ni, Mi.actK k v = ∏ v ∈ Ni, M.actK k v := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvBi : v ∈ Bs i := (Finset.mem_inter.mp hv).2
      have hvB : v ∈ M.B := L.nbH_subset_hardB hi hvBi
      unfold SCClock.ClockData.actK
      simp [Mi, SCClock.ClockData.restrictB, hvBi, hvB]
    have hZ1_ge : 1 ≤ SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) :=
      SCClock.one_le_Zw (SCClock.ClockData.actK_nonneg hMi (k + 1)) _
    have hZ2_le : SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai) ≤ K :=
      hZw_le_K Mi k (Mi.avail Ai) rfl rfl (fun _ hv => (SCClock.ClockData.mem_avail.mp hv).1)
    have hZ2_pos : 0 < SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai) :=
      SCClock.Zw_pos (SCClock.ClockData.actK_nonneg hMi k) _
    set Wi := M.ε ^ Ni.card * ∏ v ∈ Ni, M.actK k v
    have hWi_nn : 0 ≤ Wi :=
      mul_nonneg (pow_nonneg hε0.le _) (Finset.prod_nonneg fun v _ => SCClock.ClockData.actK_nonneg hM k v)
    rw [hti, hprod_eq]
    change Wi * (1 / K) ≤ Wi * SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) /
      SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai)
    rw [mul_one_div, div_le_div_iff₀ hK_pos hZ2_pos]
    have hZK : SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai) ≤
        SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) * K := by
      calc SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai) ≤ 1 * K := by linarith
        _ ≤ SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) * K :=
            mul_le_mul_of_nonneg_right hZ1_ge hK_pos.le
    calc Wi * SCClock.Zw Mi.G (Mi.actK k) (Mi.avail Ai)
        ≤ Wi * (SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) * K) :=
          mul_le_mul_of_nonneg_left hZK hWi_nn
      _ = Wi * SCClock.Zw Mi.G (Mi.actK (k + 1)) (Mi.avail (Ai ∪ Ni)) * K := by ring
  have hN_disj : (J : Set V).PairwiseDisjoint (fun i => N ∩ Bs i) := fun i hi j hj hij =>
    (L.nbH_disjoint (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hN_eq : J.biUnion (fun i => N ∩ Bs i) = N := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hv, _⟩; exact hv
    · intro hv
      obtain ⟨i, hi, hvi⟩ := L.mem_hardB.mp (Finset.mem_inter.mp (hN.1 hv)).1
      exact ⟨i, hi, hv, hvi⟩
  have hπ_ge : W * (1 / K) ^ J.card ≤ M.blockKernel J Bs A k N := by
    have hprod : ∏ i ∈ J, ((M.ε ^ (N ∩ Bs i).card * ∏ v ∈ N ∩ Bs i, M.actK k v) * (1 / K)) ≤
        M.blockKernel J Bs A k N :=
      Finset.prod_le_prod₀
        (fun i _ => mul_nonneg
          (mul_nonneg (pow_nonneg hM.eps_nonneg _)
            (Finset.prod_nonneg fun v _ => SCClock.ClockData.actK_nonneg hM k v))
          (by positivity))
        hblock_term
    have hL : ∏ i ∈ J, ((M.ε ^ (N ∩ Bs i).card * ∏ v ∈ N ∩ Bs i, M.actK k v) * (1 / K)) =
        W * (1 / K) ^ J.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum, ← Finset.card_biUnion hN_disj, ← Finset.prod_biUnion hN_disj,
        hN_eq]
    rw [hL] at hprod
    exact hprod
  have hπ_pos : 0 < M.blockKernel J Bs A k N :=
    lt_of_lt_of_le (mul_pos hW_pos (pow_pos (by positivity) _)) hπ_ge
  refine ⟨hπ_pos, ?_, hAN_ind⟩
  rw [div_le_iff₀ hπ_pos]
  have hmul : W * (1 / K) ^ J.card * K ^ (J.card + 1) = W * K := by
    have hK_ne : K ≠ 0 := hK_pos.ne'
    rw [one_div_pow, pow_succ]
    field_simp [hK_ne]
  calc M.transProb A k N ≤ W * K := hν_le
    _ = W * (1 / K) ^ J.card * K ^ (J.card + 1) := hmul.symm
    _ ≤ M.blockKernel J Bs A k N * K ^ (J.card + 1) :=
        mul_le_mul_of_nonneg_right hπ_ge (by positivity)
    _ = K ^ (J.card + 1) * M.blockKernel J Bs A k N := mul_comm _ _

/-- Pointwise bound on `stepTerm` in terms of `transProb` (`SCClkHardSubDefs.lean:45`). -/
theorem c37_multi_stepTerm_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {c₀ L0 : ℝ} (hc₀ : 0 < c₀) (hL : 0 ≤ L0) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    {A : Finset V} (hA : IsReach P l A) (N : Finset V) :
    stepTerm (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L0 A k N ≤
      (hardExp P l u ε).transProb A k N *
        ((((lamc d + 1) ^ (SCClkRows.extV P l).card) ^ ((sepRoots P l).card + 1)) ^ c₀ *
          Real.exp (((sepRoots P l).card : ℝ) * (2 : ℝ) ^ (d + 2))) := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set R := ((lamc d + 1) ^ (SCClkRows.extV P l).card) ^ (J.card + 1)
  set E := Real.exp ((J.card : ℝ) * (2 : ℝ) ^ (d + 2))
  unfold stepTerm
  split_ifs with h0
  · simp [h0]
  · have hM : M.Valid := L.hardExp_valid hd P l hu hε0.le hε1
    have hν_pos : 0 < M.transProb A k N :=
      lt_of_le_of_ne (SCClock.ClockData.transProb_nonneg hM A k N) (Ne.symm h0)
    obtain ⟨hπ_pos, hratio, hAN_ind⟩ := c37_multi_ratio_le hd P l hu hε0 hε1 k hA h0
    have hpow : M.transProb A k N ^ (1 + c₀) * M.blockKernel J Bs A k N ^ (-c₀) =
        M.transProb A k N * (M.transProb A k N / M.blockKernel J Bs A k N) ^ c₀ := by
      rw [Real.rpow_add hν_pos, Real.rpow_one, Real.rpow_neg hπ_pos.le,
        Real.div_rpow hν_pos.le hπ_pos.le, div_eq_mul_inv]
      ring
    have hratio_pow : (M.transProb A k N / M.blockKernel J Bs A k N) ^ c₀ ≤ R ^ c₀ :=
      Real.rpow_le_rpow (div_nonneg hν_pos.le hπ_pos.le) hratio hc₀.le
    have hgam_le : gam ε L0 (k + 1) ≤ 1 :=
      Real.rpow_le_one (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith)) hL
    have hgam_nn : 0 ≤ gam ε L0 k := Real.rpow_nonneg (pow_nonneg (by linarith) _) L0
    have hs_nn : 0 ≤ sDev M J Bs A k :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs'_nn : 0 ≤ sDev M J Bs (A ∪ N) (k + 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs'_le : sDev M J Bs (A ∪ N) (k + 1) ≤ (J.card : ℝ) * (2 : ℝ) ^ (d + 2) :=
      c37_multi_sDev_le hd P l hu hε0.le hε1 hAN_ind (k + 1)
    have hexp : Real.exp (gam ε L0 (k + 1) * sDev M J Bs (A ∪ N) (k + 1) -
        gam ε L0 k * sDev M J Bs A k) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : gam ε L0 (k + 1) * sDev M J Bs (A ∪ N) (k + 1) ≤
          1 * sDev M J Bs (A ∪ N) (k + 1) :=
        mul_le_mul_of_nonneg_right hgam_le hs'_nn
      have h2 : 0 ≤ gam ε L0 k * sDev M J Bs A k := mul_nonneg hgam_nn hs_nn
      linarith
    have hR_nn : 0 ≤ R ^ c₀ := by
      have := lamc_pos hd
      positivity
    rw [hpow]
    calc M.transProb A k N * (M.transProb A k N / M.blockKernel J Bs A k N) ^ c₀ *
            Real.exp (gam ε L0 (k + 1) * sDev M J Bs (A ∪ N) (k + 1) -
              gam ε L0 k * sDev M J Bs A k)
        ≤ M.transProb A k N * R ^ c₀ * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio_pow hν_pos.le) hexp
            (Real.exp_nonneg _) (mul_nonneg hν_pos.le hR_nn)
      _ = M.transProb A k N * (R ^ c₀ * E) := by ring

/-- Frozen sub-node `c37_multi` (`SCClkHardSubNodes.lean:42`, `proof/clocks.md:491`). -/
theorem c37_multi {d : ℕ} (hd : 2 ≤ d) : C37MultiStmt d := by
  intro c₀ L0 hc₀ hL V _ _ P l u hu
  set n := (SCClkRows.extV P l).card
  set m := (sepRoots P l).card
  set R := ((lamc d + 1) ^ n) ^ (m + 1)
  set E := Real.exp ((m : ℝ) * (2 : ℝ) ^ (d + 2))
  set C0 := R ^ c₀ * E
  have hlam : 0 < lamc d := lamc_pos hd
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 * (n : ℝ) ^ 2, by positivity, ?_⟩
  intro ε hε0 hεn k _ A hA
  by_cases hn : n = 0
  · have hS0 : SCClkRows.extV P l = ∅ := Finset.card_eq_zero.mp hn
    have hB0 : hardB P l = ∅ := Finset.subset_empty.mp (hS0 ▸ L.hardB_subset_extV P l)
    have hf0 : (hardB P l).powerset.filter (fun N => 2 ≤ N.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN
      have hN0 : N = ∅ := Finset.subset_empty.mp (hB0 ▸ Finset.mem_powerset.mp hN)
      simp [hN0]
    rw [hf0, Finset.sum_empty]
    positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := Nat.pos_of_ne_zero hn
      exact_mod_cast this
    have hε1 : ε ≤ 1 := by nlinarith
    set M := hardExp P l u ε
    have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0.le hε1
    have hsum_le : ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card),
          stepTerm M (sepRoots P l) (SCClkRows.nbH P l) c₀ L0 A k N ≤
        C0 * ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card), M.transProb A k N := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun N _ => ?_
      have h := c37_multi_stepTerm_le hd hc₀ hL P l hu_cube hε0 hε1 k hA N
      linarith
    have htwo : ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card), M.transProb A k N ≤
        ε ^ 2 * (n : ℝ) * (n : ℝ) := by
      rw [Finset.sum_filter]
      have h1 : ∑ N ∈ (hardB P l).powerset, (if 2 ≤ N.card then M.transProb A k N else 0) ≤
          ε ^ 2 * (n : ℝ) * M.unannOcc A k := SCClock.ClockData.announce_two_le hM hA.1 k
      have h2 : M.unannOcc A k ≤ (n : ℝ) := SCClock.ClockData.unannOcc_le_card hM hA.1 k
      have h3 : ε ^ 2 * (n : ℝ) * M.unannOcc A k ≤ ε ^ 2 * (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact h1.trans h3
    calc ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card),
            stepTerm M (sepRoots P l) (SCClkRows.nbH P l) c₀ L0 A k N
        ≤ C0 * ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card), M.transProb A k N :=
          hsum_le
      _ ≤ C0 * (ε ^ 2 * (n : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left htwo hC0
      _ = C0 * (n : ℝ) ^ 2 * ε ^ 2 := by ring

end N

/-- Frozen sub-node `c37_multi` in the skeleton namespace (`SCClkHardSubNodes.lean:42`). -/
theorem c37_multi_proof {d : ℕ} (hd : 2 ≤ d) : C37MultiStmt d :=
  N.c37_multi hd

end SCClkHard
end CritFPTAS
