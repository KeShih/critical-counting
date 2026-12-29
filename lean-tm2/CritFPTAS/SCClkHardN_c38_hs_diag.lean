import CritFPTAS.SCClkHardSubDefs
import CritFPTAS.SCClockEst
import CritFPTAS.SCClkRowsRd

/-!
# CLOCKS-HARD sub-node `c38_hs_diag` (proof; obligation `scclkhard`)

Proves `SCClkHard.C38HSDiagStmt d` (`SCClkHardSubDefs.lean:162`, `SCClkHardSubNodes.lean:48`,
`proof/clocks.md:499`), providing `N.c38_hs_diag` (`PlanSig.c38_hs_diag`) and `c38_hs_diag_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-! ## §1. Same-block jump and pattern posterior helpers -/

/-- Restricted announced set remains independent (`SCClock.lean:25`). -/
theorem c38_hs_diag_inter_indep {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    {A B' : Finset V} (hA : A ∈ indepSets M.G M.S) :
    A ∩ B' ∈ indepSets (M.restrictB B').G (M.restrictB B').S := by
  have hA' := SCClock.mem_indepSets.mp hA
  exact SCClock.mem_indepSets.mpr ⟨inter_subset_left.trans hA'.1,
    fun x hx z hz => hA'.2 x (mem_inter.mp hx).1 z (mem_inter.mp hz).1⟩

/-- Multiplying a pattern indicator on `B'` by `σ_y` for `y ∈ B'` (`proof/clocks.md:499`). -/
theorem c38_hs_diag_occ_mul_patInd {V : Type*} [DecidableEq V] (B' ρ I : Finset V) {y : V}
    (hy : y ∈ B') :
    SCClock.occ y I * patInd B' ρ I = (if y ∈ ρ then 1 else 0) * patInd B' ρ I := by
  unfold SCClock.occ patInd
  by_cases hI : I ∩ B' = ρ
  · have hyiff : y ∈ I ↔ y ∈ ρ := by
      rw [← hI, mem_inter]
      exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
    by_cases hyρ : y ∈ ρ
    · simp [hI, hyρ, hyiff.mpr hyρ]
    · have hyI : y ∉ I := fun h => hyρ (hyiff.mp h)
      simp [hI, hyρ, hyI]
  · simp [hI]

/-- Same-block jump formula for a pattern posterior via `postE_pin` (`SCClock.lean:796`). -/
theorem c38_hs_diag_postE_patInd_jump {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A B' ρ : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V}
    (hy : y ∈ B') (hyA : y ∉ A) (hpos : 0 < M.postMean A k y) :
    M.postE (insert y A) k (patInd B' ρ) - M.postE A k (patInd B' ρ) =
      (if y ∈ ρ then M.postE A k (patInd B' ρ) / M.postMean A k y else 0) -
        M.postE A k (patInd B' ρ) := by
  have hpin := SCClock.ClockData.postE_pin hM hA k hyA (patInd B' ρ)
  have hfun : (fun I => SCClock.occ y I * patInd B' ρ I) =
      (fun I => (if y ∈ ρ then (1 : ℝ) else 0) * patInd B' ρ I) :=
    funext fun I => c38_hs_diag_occ_mul_patInd B' ρ I hy
  rw [hfun] at hpin
  have hpull : M.postE A k (fun I => (if y ∈ ρ then (1 : ℝ) else 0) * patInd B' ρ I) =
      (if y ∈ ρ then (1 : ℝ) else 0) * M.postE A k (patInd B' ρ) := by
    unfold SCClock.ClockData.postE
    rw [mul_sum]
    refine sum_congr rfl fun I _ => by ring
  rw [hpull] at hpin
  have hval : M.postE (insert y A) k (patInd B' ρ) =
      if y ∈ ρ then M.postE A k (patInd B' ρ) / M.postMean A k y else 0 := by
    have hne : M.postMean A k y ≠ 0 := hpos.ne'
    by_cases hyρ : y ∈ ρ
    · rw [if_pos hyρ, one_mul] at hpin
      rw [if_pos hyρ, eq_div_iff hne]
      linarith
    · rw [if_neg hyρ, zero_mul] at hpin
      rw [if_neg hyρ]
      exact (mul_eq_zero.mp hpin.symm).resolve_left hne
  rw [hval]

/-- Posterior occupancy equals the sum of pattern posteriors containing `y` (`proof/clocks.md:493`). -/
theorem c38_hs_diag_postMean_eq_sum_pat {V : Type*} [DecidableEq V] (M : SCClock.ClockData V)
    (B' A' : Finset V) (k : ℕ) {y : V} (hy : y ∈ B') :
    M.postMean A' k y = ∑ ρ ∈ B'.powerset, if y ∈ ρ then M.postE A' k (patInd B' ρ) else 0 := by
  have hocc : ∀ I : Finset V,
      SCClock.occ y I = ∑ ρ ∈ B'.powerset, if y ∈ ρ then patInd B' ρ I else 0 := by
    intro I
    rw [sum_eq_single (I ∩ B')]
    · unfold patInd SCClock.occ
      simp [mem_inter, hy]
    · intro ρ _ hne
      unfold patInd
      rw [if_neg (Ne.symm hne), ite_self]
    · intro h
      exact absurd (mem_powerset.mpr inter_subset_right) h
  unfold SCClock.ClockData.postMean SCClock.ClockData.postE
  calc ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * SCClock.occ y I
      = ∑ I ∈ indepSets M.G M.S,
          ∑ ρ ∈ B'.powerset, if y ∈ ρ then M.postLaw A' k I * patInd B' ρ I else 0 := by
        refine sum_congr rfl fun I _ => ?_
        rw [hocc I, mul_sum]
        refine sum_congr rfl fun ρ _ => by split_ifs <;> ring
    _ = ∑ ρ ∈ B'.powerset,
          ∑ I ∈ indepSets M.G M.S, if y ∈ ρ then M.postLaw A' k I * patInd B' ρ I else 0 :=
        sum_comm
    _ = ∑ ρ ∈ B'.powerset, if y ∈ ρ then
          ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * patInd B' ρ I else 0 := by
        refine sum_congr rfl fun ρ _ => by by_cases hyρ : y ∈ ρ <;> simp [hyρ]

/-- Pattern posterior is nonnegative (`SCClockEst.lean:38`). -/
theorem c38_hs_diag_postE_patInd_nonneg {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) (A' B' ρ : Finset V) (k : ℕ) :
    0 ≤ M.postE A' k (patInd B' ρ) := by
  unfold SCClock.ClockData.postE patInd
  exact sum_nonneg fun I _ => mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A' k I)
    (by split_ifs <;> norm_num)

/-- Pattern posterior at `ρ ∋ y` is at most the posterior occupancy of `y`. -/
theorem c38_hs_diag_postE_patInd_le_postMean {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A' B' ρ : Finset V} (k : ℕ) (hρ : ρ ∈ B'.powerset) {y : V} (hyρ : y ∈ ρ) :
    M.postE A' k (patInd B' ρ) ≤ M.postMean A' k y := by
  have hyB' : y ∈ B' := mem_powerset.mp hρ hyρ
  rw [c38_hs_diag_postMean_eq_sum_pat M B' A' k hyB']
  have hsingle := single_le_sum
    (f := fun ρ' => if y ∈ ρ' then M.postE A' k (patInd B' ρ') else 0)
    (fun ρ' _ => by split_ifs; exacts [c38_hs_diag_postE_patInd_nonneg hM A' B' ρ' k, le_rfl]) hρ
  simpa [hyρ] using hsingle

/-- Squared rate difference at `y ∈ B_i` bounded by `2^{d+2}` times block deviation (`proof/clocks.md:493`). -/
theorem c38_hs_diag_rate_diff_sq_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (M : SCClock.ClockData V) (A : Finset V) (k : ℕ)
    {i y : V} (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) :
    (rateJ M A k y - rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y) ^ 2 ≤
      (2 : ℝ) ^ (d + 2) *
        ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 := by
  set Bi := SCClkRows.nbH P l i
  have hsum0 : 0 ≤ ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [L.rateB_eq M hi hy A k]
  unfold rateJ
  by_cases hyA : y ∈ A
  · simp only [hyA, if_true, not_true_eq_false, if_false, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · simp only [if_neg hyA, if_pos hyA]
    rw [c38_hs_diag_postMean_eq_sum_pat M Bi A k hy,
      c38_hs_diag_postMean_eq_sum_pat (M.restrictB Bi) Bi (A ∩ Bi) k hy, ← sum_sub_distrib]
    have hcongr : ∑ ρ ∈ Bi.powerset, ((if y ∈ ρ then M.postE A k (patInd Bi ρ) else 0) -
        (if y ∈ ρ then (M.restrictB Bi).postE (A ∩ Bi) k (patInd Bi ρ) else 0)) =
        ∑ ρ ∈ Bi.powerset, if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0 := by
      refine sum_congr rfl fun ρ _ => ?_
      unfold devP patM patMb
      split_ifs <;> ring
    rw [hcongr]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Bi.powerset)
      (f := fun ρ => if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0)
    have hsq : ∑ ρ ∈ Bi.powerset,
        (if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2 ≤
        ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 := by
      refine sum_le_sum fun ρ _ => ?_
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (devP M (SCClkRows.nbH P l) A k i ρ)
    have hcard : ((Bi.powerset.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i)
    calc (∑ ρ ∈ Bi.powerset, if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2
        ≤ (Bi.powerset.card : ℝ) *
            ∑ ρ ∈ Bi.powerset, (if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2 := hcs
      _ ≤ (2 : ℝ) ^ (d + 2) *
            ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
          mul_le_mul hcard hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Scalar Lipschitz inequality for same-block jump differences (`proof/clocks.md:499`). -/
theorem c38_hs_diag_scalar {c₁ p pb m mb : ℝ} (hc1 : 0 < c₁) (hp_lb : c₁ ≤ p) (hp_le1 : p ≤ 1)
    (hpb : 0 < pb) (hmb0 : 0 ≤ mb) (hmb_le : mb ≤ pb) :
    ((m / p - m) - (mb / pb - mb)) ^ 2 ≤
      (1 + 2 / c₁ ^ 2) * (m - mb) ^ 2 + (2 / c₁ ^ 2) * (p - pb) ^ 2 := by
  have hp : 0 < p := lt_of_lt_of_le hc1 hp_lb
  have hdecomp : (m / p - m) - (mb / pb - mb) =
      (m - mb) * (1 / p - 1) - (mb / pb) * (p - pb) / p := by
    have hp0 : p ≠ 0 := hp.ne'
    have hpb0 : pb ≠ 0 := hpb.ne'
    field_simp
    ring
  rw [hdecomp]
  have hsq2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + b)]
  have h1p_nonneg : 0 ≤ 1 / p - 1 := by
    have : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
    linarith
  have h1p_le : 1 / p - 1 ≤ 1 / c₁ := by
    have h1 : 1 / p ≤ 1 / c₁ := one_div_le_one_div_of_le hc1 hp_lb
    linarith
  have h1p_sq : (1 / p - 1) ^ 2 ≤ 1 / c₁ ^ 2 := by
    have h := mul_le_mul h1p_le h1p_le h1p_nonneg (by positivity)
    have e : (1 / c₁) * (1 / c₁) = 1 / c₁ ^ 2 := by ring
    nlinarith
  have hmb_div_le : mb / pb ≤ 1 := (div_le_one hpb).mpr hmb_le
  have hmb_div_nonneg : 0 ≤ mb / pb := div_nonneg hmb0 hpb.le
  have hmb_sq : (mb / pb) ^ 2 ≤ 1 := by nlinarith
  have hinvp_sq : (1 / p) ^ 2 ≤ 1 / c₁ ^ 2 := by
    have h1 : 1 / p ≤ 1 / c₁ := one_div_le_one_div_of_le hc1 hp_lb
    have h := mul_le_mul h1 h1 (by positivity) (by positivity)
    have e : (1 / c₁) * (1 / c₁) = 1 / c₁ ^ 2 := by ring
    nlinarith
  have ht1 : ((m - mb) * (1 / p - 1)) ^ 2 ≤ (1 / c₁ ^ 2) * (m - mb) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (m - mb)]
  have ht2 : ((mb / pb) * (p - pb) / p) ^ 2 ≤ (1 / c₁ ^ 2) * (p - pb) ^ 2 := by
    have e : ((mb / pb) * (p - pb) / p) ^ 2 = (mb / pb) ^ 2 * (1 / p) ^ 2 * (p - pb) ^ 2 := by
      ring
    rw [e]
    have hprod : (mb / pb) ^ 2 * (1 / p) ^ 2 ≤ 1 * (1 / c₁ ^ 2) :=
      mul_le_mul hmb_sq hinvp_sq (sq_nonneg _) zero_le_one
    nlinarith [sq_nonneg (p - pb)]
  have hgoal := hsq2 ((m - mb) * (1 / p - 1)) ((mb / pb) * (p - pb) / p)
  have h2c : 2 * (1 / c₁ ^ 2) = 2 / c₁ ^ 2 := by ring
  calc ((m - mb) * (1 / p - 1) - (mb / pb) * (p - pb) / p) ^ 2
      ≤ 2 * ((m - mb) * (1 / p - 1)) ^ 2 + 2 * ((mb / pb) * (p - pb) / p) ^ 2 := hgoal
    _ ≤ 2 * (1 / c₁ ^ 2 * (m - mb) ^ 2) + 2 * (1 / c₁ ^ 2 * (p - pb) ^ 2) := by linarith
    _ = (2 / c₁ ^ 2) * (m - mb) ^ 2 + (2 / c₁ ^ 2) * (p - pb) ^ 2 := by rw [← h2c]; ring
    _ ≤ (1 + 2 / c₁ ^ 2) * (m - mb) ^ 2 + (2 / c₁ ^ 2) * (p - pb) ^ 2 := by
        nlinarith [sq_nonneg (m - mb)]

/-- Pointwise squared difference of same-block jumps `(J - J̄)^2` (`proof/clocks.md:499`). -/
theorem c38_hs_diag_term_sq_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {c₁ : ℝ} (hc1 : 0 < c₁) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : IsHardLabel P l u) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {k : ℕ}
    {A : Finset V} (hA : IsReach P l A) {i : V} (hi : i ∈ sepRoots P l)
    {ρ : Finset V} (hρ : ρ ∈ (SCClkRows.nbH P l i).powerset)
    {y : V} (hy : y ∈ SCClkRows.nbH P l i)
    (hlb : (0 < rateJ (hardExp P l u ε) A k y ↔
        0 < rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y) ∧
      (0 < rateJ (hardExp P l u ε) A k y →
        c₁ ≤ rateJ (hardExp P l u ε) A k y ∧
          c₁ ≤ rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y)) :
    (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
      jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 ≤
      (1 + 2 / c₁ ^ 2) * devP (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ ^ 2 +
        (2 / c₁ ^ 2) *
          (rateJ (hardExp P l u ε) A k y -
            rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y) ^ 2 := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set Bi := Bs i
  by_cases hp : 0 < rateJ M A k y
  · have hpb : 0 < rateB M J Bs A k y := hlb.1.mp hp
    obtain ⟨hp_lb, _⟩ := hlb.2 hp
    have hyA : y ∉ A := by
      intro hmem
      unfold rateJ at hp
      rw [if_pos hmem] at hp
      exact lt_irrefl 0 hp
    have hM : M.Valid := L.hardExp_valid hd P l (L.cube_of_isHardLabel hu) hε0 hε1.le
    have hMi : (M.restrictB Bi).Valid := SCClock.ClockData.restrictB_valid hM Bi
    have hA_ind : A ∈ indepSets M.G M.S := hA.1
    have hAi_ind : A ∩ Bi ∈ indepSets (M.restrictB Bi).G (M.restrictB Bi).S :=
      c38_hs_diag_inter_indep hA_ind
    have hp_eq : rateJ M A k y = M.postMean A k y := by unfold rateJ; rw [if_neg hyA]
    have hpb_eq : rateB M J Bs A k y = (M.restrictB Bi).postMean (A ∩ Bi) k y := by
      rw [L.rateB_eq M hi hy A k, if_pos hyA]
    have hp_pos : 0 < M.postMean A k y := hp_eq ▸ hp
    have hpb_pos : 0 < (M.restrictB Bi).postMean (A ∩ Bi) k y := hpb_eq ▸ hpb
    have hyAi : y ∉ A ∩ Bi := fun h => hyA (mem_inter.mp h).1
    have hins_inter : insert y A ∩ Bi = insert y (A ∩ Bi) := by
      ext v; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hv => Or.inr ⟨hv, h2⟩),
        fun h => h.elim (fun hv => ⟨Or.inl hv, hv ▸ hy⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
    have hJ : jumpJ M Bs A k i ρ y =
        (if y ∈ ρ then patM M Bs A k i ρ / rateJ M A k y else 0) - patM M Bs A k i ρ := by
      unfold jumpJ patM
      rw [if_pos hp, hp_eq]
      exact c38_hs_diag_postE_patInd_jump hM hA_ind k hy hyA hp_pos
    have hJB : jumpB M J Bs A k i ρ y =
        (if y ∈ ρ then patMb M Bs A k i ρ / rateB M J Bs A k y else 0) - patMb M Bs A k i ρ := by
      unfold jumpB patMb
      rw [if_pos ⟨hy, hpb⟩, hins_inter, hpb_eq]
      exact c38_hs_diag_postE_patInd_jump hMi hAi_ind k hy hyAi hpb_pos
    rw [hJ, hJB]
    by_cases hyρ : y ∈ ρ
    · rw [if_pos hyρ, if_pos hyρ]
      have hp_le1 : rateJ M A k y ≤ 1 := by
        rw [hp_eq]; exact (SCClock.ClockData.postMean_mem_Icc hM hA_ind k y).2
      have hmb0 : 0 ≤ patMb M Bs A k i ρ := c38_hs_diag_postE_patInd_nonneg hMi (A ∩ Bi) Bi ρ k
      have hmb_le : patMb M Bs A k i ρ ≤ rateB M J Bs A k y := by
        rw [hpb_eq]; exact c38_hs_diag_postE_patInd_le_postMean hMi k hρ hyρ
      exact c38_hs_diag_scalar hc1 hp_lb hp_le1 hpb hmb0 hmb_le
    · rw [if_neg hyρ, if_neg hyρ]
      have e : ((0 : ℝ) - patM M Bs A k i ρ - (0 - patMb M Bs A k i ρ)) ^ 2 =
          devP M Bs A k i ρ ^ 2 := by unfold devP; ring
      rw [e]
      have h1 : 0 ≤ (2 / c₁ ^ 2) * devP M Bs A k i ρ ^ 2 :=
        mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      have h2 : 0 ≤ (2 / c₁ ^ 2) * (rateJ M A k y - rateB M J Bs A k y) ^ 2 :=
        mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      linarith
  · have hpb : ¬ 0 < rateB M J Bs A k y := fun h => hp (hlb.1.mpr h)
    have hJ : jumpJ M Bs A k i ρ y = 0 := by unfold jumpJ; rw [if_neg hp]
    have hJB : jumpB M J Bs A k i ρ y = 0 := by
      unfold jumpB; rw [if_neg (fun h => hpb h.2)]
    rw [hJ, hJB, sub_self, zero_pow (by norm_num)]
    exact add_nonneg
      (mul_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))

/-- Frozen sub-node `c38_hs_diag` in round-1 `PlanSig` signature (`SCClkHardSubNodes.lean:48`). -/
theorem c38_hs_diag {d : ℕ} (hd : 2 ≤ d)
    (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d) : C38HSDiagStmt d := by
  obtain ⟨c₁, hc1, hrlb⟩ := H_rate_lb
  set A₁ : ℝ := 1 + 2 / c₁ ^ 2
  set A₂ : ℝ := 2 / c₁ ^ 2
  set C : ℝ := ((d + 2 : ℕ) : ℝ) * (A₁ + A₂ * (2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ (d + 2))
  refine ⟨C, by positivity, fun V _ _ P l u hu ε hε0 hε1 k hk A hA => ?_⟩
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  unfold sDev
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  set Bi := Bs i
  set Si : ℝ := ∑ ρ ∈ Bi.powerset, devP M Bs A k i ρ ^ 2
  have hSi0 : 0 ≤ Si := sum_nonneg fun _ _ => sq_nonneg _
  have hBi_card : (Bi.card : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
    exact_mod_cast L.card_nbH_le P l i
  have hPow_card : (Bi.powerset.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i)
  have hstep1 : ∑ ρ ∈ Bi.powerset, ∑ y ∈ Bi,
      (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y) ^ 2 ≤
      ∑ ρ ∈ Bi.powerset, ∑ y ∈ Bi,
        (A₁ * devP M Bs A k i ρ ^ 2 + A₂ * (rateJ M A k y - rateB M J Bs A k y) ^ 2) :=
    sum_le_sum fun ρ hρ => sum_le_sum fun y hy =>
      c38_hs_diag_term_sq_le hd hc1 P l hu hε0 hε1 hA hi hρ hy
        (hrlb V P l u hu ε hε0 hε1 k hk A hA y (L.nbH_subset_hardB hi hy))
  have hsplit : ∑ ρ ∈ Bi.powerset, ∑ y ∈ Bi,
      (A₁ * devP M Bs A k i ρ ^ 2 + A₂ * (rateJ M A k y - rateB M J Bs A k y) ^ 2) =
      (Bi.card : ℝ) * (A₁ * Si) +
        (Bi.powerset.card : ℝ) * (A₂ * ∑ y ∈ Bi, (rateJ M A k y - rateB M J Bs A k y) ^ 2) := by
    simp_rw [sum_add_distrib]
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
    congr 1
    calc ∑ ρ ∈ Bi.powerset, ∑ _y ∈ Bi, A₁ * devP M Bs A k i ρ ^ 2
        = ∑ ρ ∈ Bi.powerset, (Bi.card : ℝ) * (A₁ * devP M Bs A k i ρ ^ 2) :=
          sum_congr rfl fun ρ _ => by rw [sum_const, nsmul_eq_mul]
      _ = (Bi.card : ℝ) * (A₁ * Si) := by rw [← mul_sum, ← mul_sum]
  have hrate : ∑ y ∈ Bi, (rateJ M A k y - rateB M J Bs A k y) ^ 2 ≤
      ((d + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) * Si) := by
    calc ∑ y ∈ Bi, (rateJ M A k y - rateB M J Bs A k y) ^ 2
        ≤ ∑ _y ∈ Bi, (2 : ℝ) ^ (d + 2) * Si :=
          sum_le_sum fun y hy => c38_hs_diag_rate_diff_sq_le P l M A k hi hy
      _ = (Bi.card : ℝ) * ((2 : ℝ) ^ (d + 2) * Si) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((d + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) * Si) :=
          mul_le_mul_of_nonneg_right hBi_card (by positivity)
  have ht1 : (Bi.card : ℝ) * (A₁ * Si) ≤ ((d + 2 : ℕ) : ℝ) * (A₁ * Si) :=
    mul_le_mul_of_nonneg_right hBi_card (by positivity)
  have ht2 : (Bi.powerset.card : ℝ) * (A₂ * ∑ y ∈ Bi, (rateJ M A k y - rateB M J Bs A k y) ^ 2) ≤
      (2 : ℝ) ^ (d + 2) * (A₂ * (((d + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) * Si))) :=
    mul_le_mul hPow_card (mul_le_mul_of_nonneg_left hrate (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  calc ∑ ρ ∈ Bi.powerset, ∑ y ∈ Bi, (jumpJ M Bs A k i ρ y - jumpB M J Bs A k i ρ y) ^ 2
      ≤ (Bi.card : ℝ) * (A₁ * Si) +
          (Bi.powerset.card : ℝ) * (A₂ * ∑ y ∈ Bi, (rateJ M A k y - rateB M J Bs A k y) ^ 2) := by
        rw [← hsplit]; exact hstep1
    _ ≤ ((d + 2 : ℕ) : ℝ) * (A₁ * Si) +
          (2 : ℝ) ^ (d + 2) * (A₂ * (((d + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) * Si))) :=
        add_le_add ht1 ht2
    _ = C * Si := by simp only [C]; ring

/-! ## §2. Self-contained `RateLBStmt` helper for `c38_hs_diag_proof` -/

/-- Unannounced posterior occupancy equals the hard-core occupancy on `avail A` (`SCClock.lean:265`). -/
theorem c38_hs_diag_postMean_eq_hcOcc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    M.postMean A k y = SCClock.hcOcc M.G (M.actK k) (M.avail A) y := by
  unfold SCClock.ClockData.postMean SCClock.hcOcc
  rw [SCClock.ClockData.postE_eq_hcE hM hA k]
  congr 1; funext J; unfold SCClock.occ; simp [mem_union, hyA]

/-- Unannounced posterior occupancy is positive iff available with positive activity (`SCClockEst.lean:127`). -/
theorem c38_hs_diag_postMean_pos_iff {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    0 < M.postMean A k y ↔ y ∈ M.avail A ∧ 0 < M.actK k y := by
  constructor
  · intro hpos
    have hyav := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hpos
    refine ⟨hyav, lt_of_le_of_ne (SCClock.ClockData.actK_nonneg hM k y) fun h0 => ?_⟩
    rw [c38_hs_diag_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav, ← h0, zero_mul, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨hyav, hact⟩
    rw [c38_hs_diag_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav]
    have hZ1 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k)
      (delN M.G (M.avail A) y)
    have hZ2 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k) (M.avail A)
    positivity

/-- Availability of `y ∈ B_i` agrees between full and block posteriors (`proof/clocks.md:491`). -/
theorem c38_hs_diag_avail_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) {A : Finset V}
    (hAsub : A ⊆ hardB P l) {i y : V} (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) :
    y ∈ (hardExp P l u ε).avail A ↔
      y ∈ ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).avail
        (A ∩ SCClkRows.nbH P l i) := by
  simp only [SCClock.ClockData.mem_avail, SCClock.ClockData.restrictB, L.hardExp_S, L.hardExp_G]
  constructor
  · rintro ⟨hS, hyA, hadj⟩
    exact ⟨hS, fun h => hyA (mem_inter.mp h).1, fun v hv => hadj v (mem_inter.mp hv).1⟩
  · rintro ⟨hS, hyAi, hadj⟩
    refine ⟨hS, fun hyA => hyAi (mem_inter.mpr ⟨hyA, hy⟩), fun v hv => ?_⟩
    by_cases hvBi : v ∈ SCClkRows.nbH P l i
    · exact hadj v (mem_inter.mpr ⟨hv, hvBi⟩)
    · obtain ⟨j, hj, hvj⟩ := L.mem_hardB.mp (hAsub hv)
      exact L.not_adj_GS hj hi (fun h => hvBi (h ▸ hvj)) hvj hy

/-- Discounted activities stay bounded by the initial activity bound (`SCClock.lean:73`). -/
theorem c38_hs_diag_actK_le {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} {lam : ℝ}
    (ha : ∀ v, 0 ≤ M.a v ∧ M.a v ≤ lam) (hε0 : 0 ≤ M.ε) (hε1 : M.ε ≤ 1) (k : ℕ) (v : V) :
    M.actK k v ≤ lam := by
  unfold SCClock.ClockData.actK
  split_ifs
  · have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (ha v).1
      _ = M.a v := mul_one _
      _ ≤ lam := (ha v).2
  · exact (ha v).2

/-- Inline `RateLBStmt d` for the unconditional skeleton theorem (`proof/clocks.md:491`). -/
theorem c38_hs_diag_rate_lb {d : ℕ} (hd : 2 ≤ d) : RateLBStmt d := by
  refine ⟨lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d), ?_, ?_⟩
  · have hlam := lamc_pos hd; positivity
  · intro V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB
    obtain ⟨i, hi, hyBi⟩ := L.mem_hardB.mp hyB
    set M := hardExp P l u ε
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hu_cube := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
    have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM Bi
    have hAi_ind : A ∩ Bi ∈ indepSets Mi.G Mi.S := c38_hs_diag_inter_indep hA.1
    rw [L.rateB_eq M hi hyBi A k]
    unfold rateJ
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp only [if_neg hyA, if_pos hyA]
      have hyAi : y ∉ A ∩ Bi := fun h => hyA (mem_inter.mp h).1
      have hact_eq : M.actK k y = Mi.actK k y := by
        unfold SCClock.ClockData.actK
        simp [M, Mi, Bi, SCClock.ClockData.restrictB, hyB, hyBi]
      have hact_val : M.actK k y = labAct P l u y * (1 - ε) ^ k := by
        unfold SCClock.ClockData.actK; simp [M, hyB]
      refine ⟨?_, ?_⟩
      · rw [c38_hs_diag_postMean_pos_iff hM hA.1 k hyA,
          c38_hs_diag_postMean_pos_iff hMi hAi_ind k hyAi,
          c38_hs_diag_avail_iff P l u ε hA.2 hi hyBi, hact_eq]
      · intro hpos
        obtain ⟨hyav, hact_pos⟩ := (c38_hs_diag_postMean_pos_iff hM hA.1 k hyA).mp hpos
        have hyav_i := (c38_hs_diag_avail_iff P l u ε hA.2 hi hyBi).mp hyav
        have hlab : labAct P l u y = lamc d := by
          rcases L.labAct_hard hu y with h | h
          · exact h
          · rw [hact_val, h, zero_mul] at hact_pos; exact absurd hact_pos (lt_irrefl 0)
        have hact_lb : lamc d * Real.exp (-1) ≤ M.actK k y := by
          rw [hact_val, hlab]; exact mul_le_mul_of_nonneg_left hk (lamc_pos hd).le
        have hKpos : (0 : ℝ) < (1 + lamc d) ^ (d + 1) + lamc d := by
          have := lamc_pos hd; positivity
        have hM_le := c38_hs_diag_actK_le (M := M) (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        have hMi_le := c38_hs_diag_actK_le (M := Mi) (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        constructor
        · rw [c38_hs_diag_postMean_eq_hcOcc hM hA.1 k hyA]
          exact (div_le_div_of_nonneg_right hact_lb hKpos.le).trans
            (SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
              (SCClock.ClockData.actK_nonneg hM k) hM_le hyav)
        · rw [c38_hs_diag_postMean_eq_hcOcc hMi hAi_ind k hyAi]
          exact (div_le_div_of_nonneg_right (hact_eq ▸ hact_lb) hKpos.le).trans
            (SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
              (SCClock.ClockData.actK_nonneg hMi k) hMi_le hyav_i)

end N

/-- Frozen sub-node `c38_hs_diag` in the skeleton namespace (`SCClkHardSubNodes.lean:48`). -/
theorem c38_hs_diag_proof {d : ℕ} (hd : 2 ≤ d) : C38HSDiagStmt d :=
  N.c38_hs_diag hd (N.c38_hs_diag_rate_lb hd)

end SCClkHard
end CritFPTAS
