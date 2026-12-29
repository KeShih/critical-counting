import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `ann_eps`

Proves the frozen node `SCN10Nodes.ann_eps` (`proof/levels.md:131-133`, `SCN10Nodes.lean:593-601`).
-/

noncomputable section

set_option linter.unusedSectionVars false

universe uV

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section ClockHelpers

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- `SCN10Nodes.lean:45`: `x log x - x log m ≤ x²/m - x` for `x ≥ 0`, `m > 0`. -/
private theorem xlogx_sub_le_aux {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x * Real.log x - x * Real.log m ≤ x ^ 2 / m - x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have h1 : Real.log (x / m) ≤ x / m - 1 := Real.log_le_sub_one_of_pos (div_pos h hm)
    rw [Real.log_div h.ne' hm.ne'] at h1
    have h2 : x * (Real.log x - Real.log m) ≤ x * (x / m - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (x / m - 1) = x ^ 2 / m - x := by field_simp
    linarith

/-- `SCN10Nodes.lean:395`: per-step entropy chain rule for `postEnt`. -/
private theorem postEnt_split_aux (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (g : Finset V → ℝ) :
    postEnt M A k g =
      ∑ N ∈ M.B.powerset, M.transProb A k N * postEnt M (A ∪ N) (k + 1) g + entStep M A k g := by
  unfold postEnt entStep
  rw [ClockData.postE_mix hM hA k (fun I => g I * Real.log (g I))]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- `SCN10Nodes.lean:405`: chi-squared upper bound `entStep ≤ stepVar / postE`. -/
private theorem entStep_le_var_aux (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    entStep M A k g ≤ stepVar M A k g / M.postE A k g := by
  set w : Finset V → ℝ := fun N => M.transProb A k N
  set x : Finset V → ℝ := fun N => M.postE (A ∪ N) (k + 1) g
  set m : ℝ := M.postE A k g
  have hw : ∀ N, 0 ≤ w N := ClockData.transProb_nonneg hM A k
  have hsum_w : ∑ N ∈ M.B.powerset, w N = 1 := ClockData.sum_transProb hM hA k
  have hx : ∀ N, 0 ≤ x N := fun N =>
    sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM (A ∪ N) (k + 1) I) (hg I)
  have hm_eq : m = ∑ N ∈ M.B.powerset, w N * x N := ClockData.postE_mix hM hA k g
  have hm0 : 0 ≤ m := sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM A k I) (hg I)
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hsum0 : ∑ N ∈ M.B.powerset, w N * x N = 0 := hm_eq.symm.trans hm_zero
    have hwx : ∀ N ∈ M.B.powerset, w N * x N = 0 :=
      (sum_eq_zero_iff_of_nonneg fun N _ => mul_nonneg (hw N) (hx N)).mp hsum0
    have hent0 : entStep M A k g = 0 := by
      unfold entStep
      change (∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N))) - m * Real.log m = 0
      rw [hm_zero, zero_mul, sub_zero]
      refine sum_eq_zero fun N hN => ?_
      rw [← mul_assoc, hwx N hN, zero_mul]
    rw [hent0]
    change (0 : ℝ) ≤ stepVar M A k g / m
    rw [hm_zero, div_zero]
  · have hent_rw :
        entStep M A k g = ∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N) - x N * Real.log m) := by
      unfold entStep
      change (∑ N ∈ M.B.powerset, w N * (x N * Real.log (x N))) - m * Real.log m = _
      rw [hm_eq, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun N _ => by ring
    have hle : entStep M A k g ≤ ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) := by
      rw [hent_rw]
      exact sum_le_sum fun N _ => mul_le_mul_of_nonneg_left (xlogx_sub_le_aux (hx N) hm) (hw N)
    have hrhs : ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) = stepVar M A k g / m := by
      have hvar : stepVar M A k g = (∑ N ∈ M.B.powerset, w N * x N ^ 2) - m ^ 2 := by
        unfold stepVar
        change ∑ N ∈ M.B.powerset, w N * (x N - m) ^ 2 = _
        have hexp :
            ∑ N ∈ M.B.powerset, w N * (x N - m) ^ 2 =
              (∑ N ∈ M.B.powerset, w N * x N ^ 2) -
                2 * m * (∑ N ∈ M.B.powerset, w N * x N) +
                m ^ 2 * (∑ N ∈ M.B.powerset, w N) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun N _ => by ring
        rw [hexp, ← hm_eq, hsum_w]
        ring
      have hlhs :
          ∑ N ∈ M.B.powerset, w N * (x N ^ 2 / m - x N) =
            (∑ N ∈ M.B.powerset, w N * x N ^ 2) / m - m := by
        rw [hm_eq, sum_div, ← sum_sub_distrib]
        refine sum_congr rfl fun N _ => by ring
      rw [hlhs, hvar, sub_div, sq, mul_div_cancel_right₀ _ hm.ne']
    exact hle.trans_eq hrhs

private theorem postE_nonneg_aux (hM : M.Valid) (A : Finset V) (k : ℕ) {g : Finset V → ℝ}
    (hg : ∀ I, 0 ≤ g I) : 0 ≤ M.postE A k g :=
  sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM A k I) (hg I)

private theorem postE_mono_aux (hM : M.Valid) (A : Finset V) (k : ℕ) {f f' : Finset V → ℝ}
    (h : ∀ I, f I ≤ f' I) : M.postE A k f ≤ M.postE A k f' :=
  sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h I) (ClockData.postLaw_nonneg hM A k I)

/-- `SCN10Nodes.lean:411`: one thinning step bound `P(N_{k+1} = N | F_k) ≤ ε^{|N|} P_{A,k}(N ⊆ σ)`. -/
private theorem transProb_le_pow_aux (hM : M.Valid) (A : Finset V) (k : ℕ) (N : Finset V) :
    M.transProb A k N ≤ M.ε ^ N.card * M.postE A k (setInd N) := by
  unfold ClockData.transProb ClockData.postE
  rw [mul_sum]
  refine sum_le_sum fun I _ => ?_
  have hp := ClockData.postLaw_nonneg hM A k I
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have he0 := hM.eps_nonneg
  have he1 := hM.eps_le_one
  unfold ClockData.stepW setInd
  split_ifs with h1 h2 h2
  · have : (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [mul_one]
    exact mul_le_of_le_one_right (pow_nonneg he0 _) this
  · exact absurd (fun x hx => (mem_inter.mp (mem_sdiff.mp (h1 hx)).1).1) h2
  · rw [mul_one]; exact pow_nonneg he0 _
  · rw [mul_zero]

private theorem transProb_eq_zero_of_not_indep (hM : M.Valid) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) {N : Finset V}
    (hN : N ∉ indepSets M.G (M.avail A)) : M.transProb A k N = 0 := by
  rw [ClockData.transProb_eq hM hA k N, if_neg]
  rintro ⟨hsub, hind⟩
  exact hN (mem_indepSets.mpr ⟨fun u hu => (mem_inter.mp (hsub hu)).2, hind⟩)

/-- `SCN10Nodes.lean:432`: one-step discount ratio for nonnegative `g`. -/
private theorem postE_succ_ratio_aux (hM : M.Valid) (hε1 : M.ε < 1) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    (1 - M.ε) ^ M.S.card * M.postE A k g ≤ M.postE A (k + 1) g ∧
      M.postE A (k + 1) g ≤ ((1 - M.ε) ^ M.S.card)⁻¹ * M.postE A k g := by
  rw [ClockData.postE_eq_hcE hM hA (k + 1) g, ClockData.postE_eq_hcE hM hA k g, ClockData.actK_succ]
  set b := M.actK k
  set T := M.avail A
  set f : Finset V → ℝ := fun J => g (A ∪ J)
  set q := (1 - M.ε) ^ M.S.card
  have h1e0 : 0 < 1 - M.ε := by linarith
  have h1e1 : 1 - M.ε ≤ 1 := by linarith [hM.eps_nonneg]
  have hq_pos : 0 < q := pow_pos h1e0 _
  have hb : ∀ v, 0 ≤ b v := ClockData.actK_nonneg hM k
  have hZ0 : 0 < Zw M.G b T := Zw_pos (G := M.G) hb T
  have hZ1 : 0 < Zw M.G (disc b M.B M.ε) T := by
    rw [← ClockData.actK_succ]
    exact Zw_pos (G := M.G) (ClockData.actK_nonneg hM (k + 1)) T
  have hfac : ∀ J ∈ indepSets M.G T,
      q ≤ (1 - M.ε) ^ (J ∩ M.B).card ∧ (1 - M.ε) ^ (J ∩ M.B).card ≤ 1 := by
    intro J hJ
    have hcard : (J ∩ M.B).card ≤ M.S.card := by
      refine card_le_card fun u hu => ?_
      exact (ClockData.mem_avail.mp ((mem_indepSets.mp hJ).1 (mem_inter.mp hu).1)).1
    exact ⟨pow_le_pow_of_le_one h1e0.le h1e1 hcard, pow_le_one₀ h1e0.le h1e1⟩
  set N0 := ∑ J ∈ indepSets M.G T, (∏ v ∈ J, b v) * f J
  set N1 := ∑ J ∈ indepSets M.G T, (∏ v ∈ J, disc b M.B M.ε v) * f J
  have hN0_nonneg : 0 ≤ N0 :=
    sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v) (hg _)
  have hN_lo : q * N0 ≤ N1 := by
    rw [show q * N0 = ∑ J ∈ indepSets M.G T, q * ((∏ v ∈ J, b v) * f J) by rw [mul_sum]]
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    have hw : 0 ≤ (∏ v ∈ J, b v) * f J := mul_nonneg (prod_nonneg fun v _ => hb v) (hg _)
    calc q * ((∏ v ∈ J, b v) * f J)
        ≤ (1 - M.ε) ^ (J ∩ M.B).card * ((∏ v ∈ J, b v) * f J) :=
          mul_le_mul_of_nonneg_right (hfac J hJ).1 hw
      _ = (∏ v ∈ J, b v) * (1 - M.ε) ^ (J ∩ M.B).card * f J := by ring
  have hN_hi : N1 ≤ N0 := by
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    have hw : 0 ≤ (∏ v ∈ J, b v) * f J := mul_nonneg (prod_nonneg fun v _ => hb v) (hg _)
    calc (∏ v ∈ J, b v) * (1 - M.ε) ^ (J ∩ M.B).card * f J
        = (1 - M.ε) ^ (J ∩ M.B).card * ((∏ v ∈ J, b v) * f J) := by ring
      _ ≤ 1 * ((∏ v ∈ J, b v) * f J) := mul_le_mul_of_nonneg_right (hfac J hJ).2 hw
      _ = (∏ v ∈ J, b v) * f J := one_mul _
  have hZ_lo : q * Zw M.G b T ≤ Zw M.G (disc b M.B M.ε) T := by
    unfold Zw
    rw [mul_sum]
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    have hw : 0 ≤ ∏ v ∈ J, b v := prod_nonneg fun v _ => hb v
    calc q * ∏ v ∈ J, b v
        ≤ (1 - M.ε) ^ (J ∩ M.B).card * ∏ v ∈ J, b v :=
          mul_le_mul_of_nonneg_right (hfac J hJ).1 hw
      _ = (∏ v ∈ J, b v) * (1 - M.ε) ^ (J ∩ M.B).card := mul_comm _ _
  have hZ_hi : Zw M.G (disc b M.B M.ε) T ≤ Zw M.G b T := by
    unfold Zw
    refine sum_le_sum fun J hJ => ?_
    rw [prod_disc]
    exact mul_le_of_le_one_right (prod_nonneg fun v _ => hb v) (hfac J hJ).2
  have hN1_nonneg : 0 ≤ N1 := le_trans (mul_nonneg hq_pos.le hN0_nonneg) hN_lo
  constructor
  · change q * (N0 / Zw M.G b T) ≤ N1 / Zw M.G (disc b M.B M.ε) T
    rw [mul_div_assoc', div_le_div_iff₀ hZ0 hZ1]
    calc q * N0 * Zw M.G (disc b M.B M.ε) T
        ≤ N1 * Zw M.G (disc b M.B M.ε) T := mul_le_mul_of_nonneg_right hN_lo hZ1.le
      _ ≤ N1 * Zw M.G b T := mul_le_mul_of_nonneg_left hZ_hi hN1_nonneg
  · change N1 / Zw M.G (disc b M.B M.ε) T ≤ q⁻¹ * (N0 / Zw M.G b T)
    rw [show q⁻¹ * (N0 / Zw M.G b T) = N0 / (q * Zw M.G b T) by field_simp,
      div_le_div_iff₀ hZ1 (mul_pos hq_pos hZ0)]
    calc N1 * (q * Zw M.G b T)
        ≤ N0 * (q * Zw M.G b T) := mul_le_mul_of_nonneg_right hN_hi (mul_pos hq_pos hZ0).le
      _ ≤ N0 * Zw M.G (disc b M.B M.ε) T := mul_le_mul_of_nonneg_left hZ_lo hN0_nonneg

private theorem postE_succ_bounds (hM : M.Valid) (hε1 : M.ε < 1)
    (hεn : 4 * (M.S.card : ℝ) * M.ε ≤ 1) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    |M.postE A (k + 1) g - M.postE A k g| ≤ (4 / 3 : ℝ) * (M.S.card : ℝ) * M.ε * M.postE A k g ∧
      M.postE A (k + 1) g ≤ (4 / 3 : ℝ) * M.postE A k g := by
  set q := (1 - M.ε) ^ M.S.card
  set n := (M.S.card : ℝ)
  set x := M.postE A k g
  set y := M.postE A (k + 1) g
  have hx : 0 ≤ x := postE_nonneg_aux hM A k hg
  have h1e0 : 0 < 1 - M.ε := by linarith
  have hq_pos : 0 < q := pow_pos h1e0 _
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -M.ε by linarith [hM.eps_le_one]) M.S.card
  have hq_lb : 1 - n * M.ε ≤ q := by simpa [q, n, sub_eq_add_neg, mul_neg] using hB
  have hq_34 : (3 / 4 : ℝ) ≤ q := by linarith
  have hqi_le : q⁻¹ ≤ 4 / 3 := by
    have hmul : q * q⁻¹ ≤ q * (4 / 3 : ℝ) := by
      rw [mul_inv_cancel₀ hq_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hq_pos
  have hqi_sub : q⁻¹ - 1 ≤ (4 / 3 : ℝ) * n * M.ε := by
    have hmul : q * (q⁻¹ - 1) ≤ q * ((4 / 3 : ℝ) * n * M.ε) := by
      rw [mul_sub, mul_inv_cancel₀ hq_pos.ne', mul_one]
      have hne0 : 0 ≤ n * M.ε := mul_nonneg (Nat.cast_nonneg _) hM.eps_nonneg
      nlinarith
    exact le_of_mul_le_mul_left hmul hq_pos
  obtain ⟨hlo, hhi⟩ := postE_succ_ratio_aux hM hε1 hA k g hg
  have hne0 : 0 ≤ n * M.ε := mul_nonneg (Nat.cast_nonneg _) hM.eps_nonneg
  constructor
  · rw [abs_le]
    constructor
    · have : (1 - n * M.ε) * x ≤ y := le_trans (mul_le_mul_of_nonneg_right hq_lb hx) hlo
      nlinarith
    · have : y - x ≤ (q⁻¹ - 1) * x := by linarith
      have : (q⁻¹ - 1) * x ≤ (4 / 3 : ℝ) * n * M.ε * x := mul_le_mul_of_nonneg_right hqi_sub hx
      linarith
  · exact le_trans hhi (mul_le_mul_of_nonneg_right hqi_le hx)

/-- `SCN10Nodes.lean:440`: iterated pinning `E_{A,k}[1_{N⊆σ} g] = P_{A,k}(N ⊆ σ) E_{A∪N,k} g`. -/
private theorem postE_pin_set_aux (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) {N : Finset V} (hNA : Disjoint N A) (g : Finset V → ℝ) :
    M.postE A k (fun I => setInd N I * g I) = M.postE A k (setInd N) * M.postE (A ∪ N) k g := by
  induction N using Finset.induction_on generalizing A with
  | empty =>
    have h1 : M.postE A k (setInd ∅) = 1 := by
      have : setInd (∅ : Finset V) = fun _ => (1 : ℝ) := by funext I; simp [setInd]
      rw [this, ClockData.postE_eq_hcE hM hA, hcE_const (ClockData.actK_nonneg hM k)]
    simp [setInd, h1]
  | @insert z N' hzN' ih =>
    have hzA : z ∉ A := (disjoint_insert_left.mp hNA).1
    have hN'A : Disjoint N' A := (disjoint_insert_left.mp hNA).2
    have hsetInd : ∀ I, setInd (insert z N') I = occ z I * setInd N' I := by
      intro I; unfold setInd occ
      by_cases hzI : z ∈ I <;> by_cases hNI : N' ⊆ I <;> simp [insert_subset_iff, hzI, hNI]
    have h1 : M.postE A k (fun I => setInd (insert z N') I * g I) =
        M.postMean A k z * M.postE (insert z A) k (fun I => setInd N' I * g I) := by
      have heq : (fun I => setInd (insert z N') I * g I) =
          (fun I => occ z I * (setInd N' I * g I)) := by
        funext I; rw [hsetInd I, mul_assoc]
      rw [heq, ClockData.postE_pin hM hA k hzA]
    have h2 : M.postE A k (setInd (insert z N')) =
        M.postMean A k z * M.postE (insert z A) k (setInd N') := by
      have heq : setInd (insert z N') = fun I => occ z I * setInd N' I := funext hsetInd
      rw [heq, ClockData.postE_pin hM hA k hzA]
    rw [h1, h2]
    by_cases hzav : z ∈ M.avail A
    · have hA' : insert z A ∈ indepSets M.G M.S := ClockData.insert_mem_indep hA hzav
      have hN'A' : Disjoint N' (insert z A) := disjoint_insert_right.mpr ⟨hzN', hN'A⟩
      have hunion : insert z A ∪ N' = A ∪ insert z N' := by
        ext u; simp only [mem_union, mem_insert]; tauto
      rw [ih hA' hN'A', hunion, mul_assoc]
    · have hp0 : M.postMean A k z = 0 := by
        have hge : 0 ≤ M.postMean A k z := (ClockData.postMean_mem_Icc hM hA k z).1
        rcases hge.eq_or_lt with h0 | hpos
        · exact h0.symm
        · exact absurd (ClockData.mem_avail_of_postMean_pos hM k hzA hpos) hzav
      simp [hp0]

private theorem one_add_pow_le_quad {y : ℝ} (hy : 0 ≤ y) :
    ∀ n : ℕ, (n : ℝ) * y ≤ 1 → (1 + y) ^ n ≤ 1 + (n : ℝ) * y + (n : ℝ) ^ 2 * y ^ 2
  | 0, _ => by simp
  | n + 1, hn => by
    have hn' : (n : ℝ) * y ≤ 1 := by
      have : ((n : ℝ) + 1) * y ≤ 1 := by simpa using hn
      nlinarith
    have ih := one_add_pow_le_quad hy n hn'
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + y)
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hny2 : (n : ℝ) ^ 2 * y ^ 3 ≤ (n : ℝ) * y ^ 2 := by
      have : (n : ℝ) * y * ((n : ℝ) * y ^ 2) ≤ 1 * ((n : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right hn' (by positivity)
      nlinarith
    nlinarith [sq_nonneg y]

private theorem sum_powerset_split {α : Type*} [DecidableEq α] (S : Finset α)
    (F : Finset α → ℝ) :
    ∑ N ∈ S.powerset, F N =
      F ∅ + ∑ z ∈ S, F {z} + ∑ N ∈ S.powerset.filter (fun N => 2 ≤ N.card), F N := by
  have hpt : ∀ N ∈ S.powerset, F N = (if N.card = 0 then F N else 0) +
      (if N.card = 1 then F N else 0) + (if 2 ≤ N.card then F N else 0) := by
    intro N _
    rcases Nat.lt_or_ge N.card 2 with h | h
    · have : N.card = 0 ∨ N.card = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · rw [← sum_filter]
      have h0 : S.powerset.filter (fun N => N.card = 0) = {∅} := by
        ext N
        simp only [mem_filter, mem_powerset, card_eq_zero, mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨empty_subset _, rfl⟩⟩
      rw [h0, sum_singleton]
    · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
      rfl
  · rw [← sum_filter]

/-- `SCN10Sub.lean:49`: empty-announcement contribution to `stepVar`. -/
private theorem varStep_empty_aux (hM : M.Valid) (hε1 : M.ε < 1) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I)
    (hεn : 4 * (M.S.card : ℝ) * M.ε ≤ 1) :
    M.transProb A k ∅ * (M.postE (A ∪ ∅) (k + 1) g - M.postE A k g) ^ 2 ≤
      2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 := by
  have hw1 : M.transProb A k ∅ ≤ 1 := by
    rw [← ClockData.sum_transProb hM hA k]
    exact single_le_sum (fun N _ => ClockData.transProb_nonneg hM A k N) (empty_mem_powerset M.B)
  have habs := (postE_succ_bounds hM hε1 hεn hA k g hg).1
  rw [union_empty]
  have hsq : (M.postE A (k + 1) g - M.postE A k g) ^ 2 ≤
      ((4 / 3 : ℝ) * (M.S.card : ℝ) * M.ε * M.postE A k g) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h16 : ((4 / 3 : ℝ) * (M.S.card : ℝ) * M.ε * M.postE A k g) ^ 2 ≤
      2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 := by
    have : 0 ≤ (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 := by positivity
    nlinarith
  calc M.transProb A k ∅ * (M.postE A (k + 1) g - M.postE A k g) ^ 2
      ≤ 1 * (2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2) :=
        mul_le_mul hw1 (hsq.trans h16) (sq_nonneg _) zero_le_one
    _ = 2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 := one_mul _

/-- `SCN10Sub.lean:59`: single-announcement contribution to `stepVar`. -/
private theorem varStep_single_aux (hM : M.Valid) (hB : M.B = M.S) (hε1 : M.ε < 1) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hεc : 4 * (M.S.card : ℝ) * M.ε ≤ c)
    (hc : ∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) :
    ∑ z ∈ M.B, M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - M.postE A k g) ^ 2 ≤
      M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - M.postE A k g) ^ 2 +
        8 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c := by
  have hεn : 4 * (M.S.card : ℝ) * M.ε ≤ 1 := hεc.trans hc1
  have havB : M.avail A ⊆ M.B := by rw [hB]; exact filter_subset _ _
  have hsum_eq :
      ∑ z ∈ M.B, M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - M.postE A k g) ^ 2 =
        ∑ z ∈ M.avail A,
          M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - M.postE A k g) ^ 2 := by
    refine (sum_subset havB fun z _ hz => ?_).symm
    have hnot : ({z} : Finset V) ∉ indepSets M.G (M.avail A) := fun h =>
      hz ((mem_indepSets.mp h).1 (mem_singleton_self z))
    rw [transProb_eq_zero_of_not_indep hM hA k hnot, zero_mul]
  rw [hsum_eq]
  set n := (M.S.card : ℝ)
  set m := M.postE A k g
  have hm0 : 0 ≤ m := postE_nonneg_aux hM A k hg
  have hpt : ∀ z ∈ M.avail A,
      M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - m) ^ 2 ≤
        M.ε * (M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2) +
          8 * n * M.ε ^ 2 * m ^ 2 / c := by
    intro z hz
    have hzS : z ∈ M.S := (ClockData.mem_avail.mp hz).1
    have hzB : z ∈ M.B := hB.symm ▸ hzS
    have hzA : z ∉ A := (ClockData.mem_avail.mp hz).2.1
    have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
    have hA' : insert z A ∈ indepSets M.G M.S := ClockData.insert_mem_indep hA hz
    have hz1 : ({z} : Finset V) ∈ indepSets M.G (M.avail A) := by
      rw [mem_indepSets]
      refine ⟨singleton_subset_iff.mpr hz, fun x hx y hy => ?_⟩
      rw [mem_singleton] at hx hy
      subst hx; subst hy; exact M.G.irrefl
    have hset : setInd {z} = occ z := by
      funext I; unfold setInd occ; simp [singleton_subset_iff]
    set p := M.postMean A k z
    set a := M.postE (insert z A) k g
    set b := M.postE (insert z A) (k + 1) g
    set δ := (4 / 3 : ℝ) * n * M.ε
    have hp_lb : c ≤ p := by
      have h1 := hc {z} hz1
      rw [card_singleton, pow_one, hset] at h1
      exact h1
    have hp0 : 0 < p := lt_of_lt_of_le hc0 hp_lb
    have ha0 : 0 ≤ a := postE_nonneg_aux hM (insert z A) k hg
    have hw_le : M.transProb A k {z} ≤ M.ε * p := by
      linarith [(ClockData.transProb_single_bounds hM A k hzB hzA).1]
    have hpa : p * a ≤ m := by
      rw [← ClockData.postE_pin hM hA k hzA g]
      exact postE_mono_aux hM A k fun I => by unfold occ; split_ifs <;> linarith [hg I]
    have ha_le : a ≤ m / c := (le_div_iff₀ hc0).mpr (by nlinarith)
    have hpa2 : p * a ^ 2 ≤ m ^ 2 / c := by
      calc p * a ^ 2 = (p * a) * a := by ring
        _ ≤ m * (m / c) := mul_le_mul hpa ha_le ha0 hm0
        _ = m ^ 2 / c := by ring
    have hmc : m ^ 2 ≤ m ^ 2 / c := (le_div_iff₀ hc0).mpr (by nlinarith [sq_nonneg m])
    have hδ_abs : |b - a| ≤ δ * a := (postE_succ_bounds hM hε1 hεn hA' k g hg).1
    have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hM.eps_nonneg
    have hδ1 : δ ≤ 1 / 3 := by dsimp [δ]; linarith
    have hcross : (a - m) * (b - a) ≤ (a + m) * (δ * a) := by
      have habs1 : |a - m| ≤ a + m := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (a - m) * (b - a) ≤ |(a - m) * (b - a)| := le_abs_self _
        _ = |a - m| * |b - a| := abs_mul _ _
        _ ≤ (a + m) * (δ * a) := mul_le_mul habs1 hδ_abs (abs_nonneg _) (by linarith)
    have hsq_ba : (b - a) ^ 2 ≤ (δ * a) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
    have hbm : (b - m) ^ 2 ≤ (a - m) ^ 2 + (2 * δ + δ ^ 2) * a ^ 2 + 2 * δ * m * a := by
      have hexp : (b - m) ^ 2 = (a - m) ^ 2 + 2 * ((a - m) * (b - a)) + (b - a) ^ 2 := by ring
      nlinarith
    have hpbm : p * (b - m) ^ 2 ≤ p * (a - m) ^ 2 + (4 * δ + δ ^ 2) * (m ^ 2 / c) := by
      have h1 : p * (b - m) ^ 2 ≤
          p * (a - m) ^ 2 + (2 * δ + δ ^ 2) * (p * a ^ 2) + 2 * δ * m * (p * a) := by
        have := mul_le_mul_of_nonneg_left hbm hp0.le
        linarith
      have h2 : (2 * δ + δ ^ 2) * (p * a ^ 2) ≤ (2 * δ + δ ^ 2) * (m ^ 2 / c) :=
        mul_le_mul_of_nonneg_left hpa2 (by positivity)
      have h3 : 2 * δ * m * (p * a) ≤ 2 * δ * (m ^ 2 / c) := by
        calc 2 * δ * m * (p * a) ≤ 2 * δ * m * m :=
              mul_le_mul_of_nonneg_left hpa (by positivity)
          _ = 2 * δ * m ^ 2 := by ring
          _ ≤ 2 * δ * (m ^ 2 / c) := mul_le_mul_of_nonneg_left hmc (by positivity)
      nlinarith
    have h4δ : 4 * δ + δ ^ 2 ≤ 8 * n * M.ε := by
      have : 4 * δ + δ ^ 2 ≤ (13 / 3 : ℝ) * δ := by nlinarith
      have hne0 : 0 ≤ n * M.ε := mul_nonneg (Nat.cast_nonneg _) hM.eps_nonneg
      dsimp [δ] at this ⊢
      linarith
    rw [hAz]
    calc M.transProb A k {z} * (b - m) ^ 2
        ≤ (M.ε * p) * (b - m) ^ 2 := mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      _ = M.ε * (p * (b - m) ^ 2) := by ring
      _ ≤ M.ε * (p * (a - m) ^ 2 + (4 * δ + δ ^ 2) * (m ^ 2 / c)) :=
          mul_le_mul_of_nonneg_left hpbm hM.eps_nonneg
      _ ≤ M.ε * (p * (a - m) ^ 2 + (8 * n * M.ε) * (m ^ 2 / c)) := by
          apply mul_le_mul_of_nonneg_left _ hM.eps_nonneg
          linarith [mul_le_mul_of_nonneg_right h4δ (div_nonneg (sq_nonneg m) hc0.le)]
      _ = M.ε * (p * (a - m) ^ 2) + 8 * n * M.ε ^ 2 * m ^ 2 / c := by ring
  calc ∑ z ∈ M.avail A, M.transProb A k {z} * (M.postE (A ∪ {z}) (k + 1) g - m) ^ 2
      ≤ ∑ z ∈ M.avail A,
          (M.ε * (M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2) +
            8 * n * M.ε ^ 2 * m ^ 2 / c) := sum_le_sum hpt
    _ = M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 +
          ((M.avail A).card : ℝ) * (8 * n * M.ε ^ 2 * m ^ 2 / c) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 +
          n * (8 * n * M.ε ^ 2 * m ^ 2 / c) := by
        have hcard : ((M.avail A).card : ℝ) ≤ n := by
          have hsub : M.avail A ⊆ M.S := filter_subset _ _
          dsimp [n]
          exact_mod_cast card_le_card hsub
        have hnn : 0 ≤ 8 * n * M.ε ^ 2 * m ^ 2 / c := by positivity
        linarith [mul_le_mul_of_nonneg_right hcard hnn]
    _ = M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 +
          8 * n ^ 2 * M.ε ^ 2 * m ^ 2 / c := by ring

/-- `SCN10Sub.lean:71`: multi-announcement (`|N| ≥ 2`) contribution to `stepVar`. -/
private theorem varStep_multi_aux (hM : M.Valid) (hB : M.B = M.S) (hε1 : M.ε < 1) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hεc : 4 * (M.S.card : ℝ) * M.ε ≤ c)
    (hc : ∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) :
    ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card),
        M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - M.postE A k g) ^ 2 ≤
      3 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 := by
  have hεn : 4 * (M.S.card : ℝ) * M.ε ≤ 1 := hεc.trans hc1
  set n := (M.S.card : ℝ)
  set m := M.postE A k g
  set y := M.ε / c
  have hm0 : 0 ≤ m := postE_nonneg_aux hM A k hg
  have hy0 : 0 ≤ y := div_nonneg hM.eps_nonneg hc0.le
  have hterm : ∀ N : Finset V,
      M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - m) ^ 2 ≤
        (16 / 9 : ℝ) * m ^ 2 * y ^ N.card := by
    intro N
    by_cases hN : N ∈ indepSets M.G (M.avail A)
    · have hNA : Disjoint N A := ClockData.disjoint_of_mem_avail hN
      have hAN : A ∪ N ∈ indepSets M.G M.S := ClockData.union_mem_indep hA hN
      set P := M.postE A k (setInd N)
      have hPc : c ^ N.card ≤ P := hc N hN
      have hP_pos : 0 < P := lt_of_lt_of_le (pow_pos hc0 _) hPc
      have hP_le_one : P ≤ 1 := by
        have h1 : M.postE A k (fun _ => (1 : ℝ)) = 1 := by
          rw [ClockData.postE_eq_hcE hM hA, hcE_const (ClockData.actK_nonneg hM k)]
        rw [← h1]
        exact postE_mono_aux hM A k fun I => by unfold setInd; split_ifs <;> norm_num
      have hPin : P * M.postE (A ∪ N) k g ≤ m := by
        rw [← postE_pin_set_aux hM hA k hNA g]
        exact postE_mono_aux hM A k fun I => by unfold setInd; split_ifs <;> linarith [hg I]
      have hmN_k : M.postE (A ∪ N) k g ≤ m / P := (le_div_iff₀' hP_pos).mpr hPin
      have hmN_hi : M.postE (A ∪ N) (k + 1) g ≤ (4 / 3 : ℝ) * (m / P) :=
        (postE_succ_bounds hM hε1 hεn hAN k g hg).2.trans
          (mul_le_mul_of_nonneg_left hmN_k (by norm_num))
      have hmN_lo : 0 ≤ M.postE (A ∪ N) (k + 1) g := postE_nonneg_aux hM (A ∪ N) (k + 1) hg
      have hm_le_P : m ≤ m / P := (le_div_iff₀ hP_pos).mpr (by nlinarith)
      have hm_hi : m ≤ (4 / 3 : ℝ) * (m / P) := by
        have : 0 ≤ m / P := div_nonneg hm0 hP_pos.le
        linarith
      have hsq : (M.postE (A ∪ N) (k + 1) g - m) ^ 2 ≤ ((4 / 3 : ℝ) * (m / P)) ^ 2 := by
        nlinarith
      have hw : M.transProb A k N ≤ M.ε ^ N.card * P := transProb_le_pow_aux hM A k N
      calc M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - m) ^ 2
          ≤ (M.ε ^ N.card * P) * ((4 / 3 : ℝ) * (m / P)) ^ 2 :=
            mul_le_mul hw hsq (sq_nonneg _) (mul_nonneg (pow_nonneg hM.eps_nonneg _) hP_pos.le)
        _ = (16 / 9 : ℝ) * m ^ 2 * (M.ε ^ N.card / P) := by field_simp; ring
        _ ≤ (16 / 9 : ℝ) * m ^ 2 * (M.ε ^ N.card / c ^ N.card) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (pow_nonneg hM.eps_nonneg _) (pow_pos hc0 _) hPc
        _ = (16 / 9 : ℝ) * m ^ 2 * y ^ N.card := by dsimp [y]; rw [div_pow]
    · rw [transProb_eq_zero_of_not_indep hM hA k hN, zero_mul]
      positivity
  have hsum_y : ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card), y ^ N.card ≤ n ^ 2 * y ^ 2 := by
    rw [hB]
    have hall : ∑ N ∈ M.S.powerset, y ^ N.card = (1 + y) ^ M.S.card := by
      have h1 := Finset.sum_pow_mul_eq_add_pow y (1 : ℝ) M.S
      simpa [add_comm] using h1
    have hsp := sum_powerset_split M.S (fun N => y ^ N.card)
    simp only [card_empty, pow_zero, card_singleton, pow_one, sum_const, nsmul_eq_mul] at hsp
    have hny : (M.S.card : ℝ) * y ≤ 1 := by
      dsimp [y]
      rw [mul_div_assoc', div_le_one hc0]
      linarith
    have hq := one_add_pow_le_quad hy0 M.S.card hny
    dsimp [n]
    linarith
  calc ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card),
        M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - m) ^ 2
      ≤ ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card), (16 / 9 : ℝ) * m ^ 2 * y ^ N.card :=
        sum_le_sum fun N _ => hterm N
    _ = (16 / 9 : ℝ) * m ^ 2 * ∑ N ∈ M.B.powerset.filter (fun N => 2 ≤ N.card), y ^ N.card := by
        rw [← mul_sum]
    _ ≤ (16 / 9 : ℝ) * m ^ 2 * (n ^ 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_y (by positivity)
    _ ≤ 3 * n ^ 2 * M.ε ^ 2 * m ^ 2 / c ^ 2 := by
        have heq : (16 / 9 : ℝ) * m ^ 2 * (n ^ 2 * y ^ 2) =
            (16 / 9 : ℝ) * (n ^ 2 * M.ε ^ 2 * m ^ 2 / c ^ 2) := by
          dsimp [y]; rw [div_pow]; ring
        have heq2 : 3 * n ^ 2 * M.ε ^ 2 * m ^ 2 / c ^ 2 =
            3 * (n ^ 2 * M.ε ^ 2 * m ^ 2 / c ^ 2) := by ring
        rw [heq, heq2]
        have hnn : 0 ≤ n ^ 2 * M.ε ^ 2 * m ^ 2 / c ^ 2 := by positivity
        linarith

/-- `SCN10Nodes.lean:449`: first-order bound on the one-step variance `stepVar`. -/
private theorem varStep_le_aux (hM : M.Valid) (hB : M.B = M.S) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hεc : 4 * (M.S.card : ℝ) * M.ε ≤ c)
    (hc : ∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) :
    stepVar M A k g ≤
      M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - M.postE A k g) ^ 2 +
        16 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 := by
  by_cases hS : M.S = ∅
  · have hB0 : M.B = ∅ := hB.trans hS
    have hav0 : M.avail A = ∅ := by simp [ClockData.avail, hS]
    have heq : M.postE A (k + 1) g = M.postE A k g := by
      rw [ClockData.postE_eq_hcE hM hA (k + 1) g, ClockData.postE_eq_hcE hM hA k g, hav0]
      exact hcE_congr (fun v hv => absurd hv (notMem_empty v)) _
    unfold stepVar
    rw [hB0, powerset_empty, sum_singleton, union_empty, heq, sub_self, zero_pow two_ne_zero,
      mul_zero, hav0, sum_empty, mul_zero, hS, card_empty]
    simp
  · have hSpos : 1 ≤ M.S.card :=
      Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hS))
    have hS1 : (1 : ℝ) ≤ (M.S.card : ℝ) := by exact_mod_cast hSpos
    have hεn : 4 * (M.S.card : ℝ) * M.ε ≤ 1 := hεc.trans hc1
    have hε1 : M.ε < 1 := by nlinarith [hM.eps_nonneg]
    have h0 := varStep_empty_aux hM hε1 hA k g hg hεn
    have h1 := varStep_single_aux hM hB hε1 hA k g hg hc0 hc1 hεc hc
    have h2 := varStep_multi_aux hM hB hε1 hA k g hg hc0 hc1 hεc hc
    unfold stepVar
    rw [sum_powerset_split M.B]
    set X := (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have herr : 2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 +
        8 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c +
        3 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 ≤ 16 * X := by
      have heq : 2 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 +
          8 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c +
          3 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 =
          (2 * c ^ 2 + 8 * c + 3) * X := by
        dsimp [X]; field_simp
      rw [heq]
      have hcoeff : 2 * c ^ 2 + 8 * c + 3 ≤ 16 := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff hX
    have h16 : 16 * X = 16 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 := by
      dsimp [X]; ring
    linarith

/-- `SCN10Nodes.lean:461`: record-averaged posterior expectation equals the prior expectation. -/
private theorem tower_postE_aux (hM : M.Valid) (k : ℕ) (h : Finset V → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * M.postE (annSet r) k h = hcE M.G M.a M.S h := by
  have hrecW : ∀ I, ∑ r ∈ M.recs k, M.recW I r = 1 := by
    intro I
    have := ClockData.sum_recs_recW_mul (M := M) I k (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    have e := Finset.sum_pow_mul_eq_add_pow (1 - (1 - M.ε) ^ k) ((1 - M.ε) ^ k) (I ∩ M.B)
    rw [sub_add_cancel, one_pow] at e
    refine (sum_congr rfl fun x hx => ?_).trans e
    rw [card_sdiff_of_subset (mem_powerset.mp hx)]
  unfold ClockData.postE
  simp_rw [mul_sum]
  rw [sum_comm]
  calc ∑ I ∈ indepSets M.G M.S, ∑ r ∈ M.recs k, M.recordProb r * (M.postLaw (annSet r) k I * h I)
      = ∑ I ∈ indepSets M.G M.S, M.gibbs I * h I * ∑ r ∈ M.recs k, M.recW I r := by
        refine sum_congr rfl fun I _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
        have e := ClockData.posterior_eq hM r I
        rw [ClockData.length_of_mem_recs hr] at e
        rw [← mul_assoc, ← e]
        ring
    _ = ∑ I ∈ indepSets M.G M.S, M.gibbs I * h I := by
        refine sum_congr rfl fun I _ => ?_
        rw [hrecW, mul_one]
    _ = hcE M.G M.a M.S h := by
        unfold ClockData.gibbs hcE
        rw [sum_div]
        refine sum_congr rfl fun I hI => ?_
        rw [if_pos hI]; ring

end ClockHelpers

section ClockN10Helpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `SCN10Nodes.lean:199`: partition function ratio `Z(T) ≤ (1 + λ)^{|T \ T'|} Z(T')`. -/
private theorem Z_le_pow_sdiff_aux {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (h : T' ⊆ T) :
    Z G lam T ≤ (1 + lam) ^ (T \ T').card * Z G lam T' := by
  induction hn : (T \ T').card generalizing T with
  | zero =>
    have h0 : T \ T' = ∅ := card_eq_zero.mp hn
    have hTT : T = T' := le_antisymm (sdiff_eq_empty_iff_subset.mp h0) h
    subst hTT; simp
  | succ n ih =>
    obtain ⟨v, hv⟩ : (T \ T').Nonempty := card_pos.mp (by omega)
    rw [mem_sdiff] at hv
    have hT'v : T' ⊆ T.erase v := fun y hy => mem_erase.mpr ⟨fun e => hv.2 (e ▸ hy), h hy⟩
    have hcard : ((T.erase v) \ T').card = n := by
      have e : (T.erase v) \ T' = (T \ T').erase v := by
        ext y; simp only [mem_sdiff, mem_erase]; tauto
      rw [e, card_erase_of_mem (mem_sdiff.mpr hv), hn]; rfl
    have h1 := ih hT'v hcard
    have hdel := Z_delete (G := G) lam hv.1
    have hmono : Z G lam (delN G T v) ≤ Z G lam (T.erase v) := Z_mono hl (filter_subset _ _)
    calc Z G lam T = Z G lam (T.erase v) + lam * Z G lam (delN G T v) := hdel
      _ ≤ (1 + lam) * Z G lam (T.erase v) := by nlinarith [mul_le_mul_of_nonneg_left hmono hl]
      _ ≤ (1 + lam) * ((1 + lam) ^ n * Z G lam T') := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 + lam) ^ (n + 1) * Z G lam T' := by ring

private theorem hcOcc_lower_aux {d : ℕ} [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {lam Λ : ℝ}
    (hl : 0 < lam) (hlΛ : lam ≤ Λ) {T : Finset V} {z : V} (hz : z ∈ T) :
    lam / (1 + Λ) ^ (d + 2) ≤ hcOcc G (fun _ => lam) T z := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hl hlΛ
  have hsub : delN G T z ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
  have hsdiff : T \ delN G T z ⊆ insert z (G.neighborFinset z) := by
    intro u hu
    rw [mem_sdiff] at hu
    by_cases huz : u = z
    · exact mem_insert.mpr (Or.inl huz)
    · refine mem_insert.mpr (Or.inr ?_)
      rw [SimpleGraph.mem_neighborFinset]
      by_contra hna
      exact hu.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨huz, hu.1⟩, hna⟩)
  have hcard : (T \ delN G T z).card ≤ d + 2 := by
    calc (T \ delN G T z).card
        ≤ (insert z (G.neighborFinset z)).card := card_le_card hsdiff
      _ ≤ (G.neighborFinset z).card + 1 := card_insert_le _ _
      _ = G.degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ d + 2 := by have := hdeg z; omega
  have hZle : Z G lam T ≤ (1 + Λ) ^ (d + 2) * Z G lam (delN G T z) := by
    have h1 := Z_le_pow_sdiff_aux (G := G) hl.le hsub
    have h2 : (1 + lam) ^ (T \ delN G T z).card ≤ (1 + lam) ^ (d + 2) :=
      pow_le_pow_right₀ (by linarith) hcard
    have h3 : (1 + lam) ^ (d + 2) ≤ (1 + Λ) ^ (d + 2) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hZd : 0 ≤ Z G lam (delN G T z) := (Z_pos (G := G) hl.le _).le
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) hZd)
  rw [hcOcc_eq (fun _ => hl.le) hz, Zw_const, Zw_const,
    div_le_div_iff₀ (by positivity) (Z_pos (G := G) hl.le T)]
  nlinarith [mul_le_mul_of_nonneg_left hZle hl.le]

/-- `SCN10Nodes.lean:500`: uniform lower bound on independent-set occupation probabilities. -/
private theorem occ_lower_aux {d : ℕ} [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {lam Λ : ℝ}
    (hl : 0 < lam) (hlΛ : lam ≤ Λ) (T : Finset V) {N : Finset V} (hN : N ∈ indepSets G T) :
    (lam / (1 + Λ) ^ (d + 2)) ^ N.card ≤ hcE G (fun _ => lam) T (setInd N) := by
  induction N using Finset.induction_on generalizing T with
  | empty =>
    have h1 : setInd (∅ : Finset V) = fun _ => (1 : ℝ) := by
      funext J; simp [setInd]
    rw [card_empty, pow_zero, h1, hcE_const (fun _ => hl.le)]
  | insert z N' hzN' ih =>
    have hmem := mem_indepSets.mp hN
    have hzT : z ∈ T := hmem.1 (mem_insert_self z N')
    have hN' : N' ∈ indepSets G (delN G T z) := by
      rw [mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy =>
        hmem.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩
      have huz : u ≠ z := fun e => hzN' (e ▸ hu)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨huz, hmem.1 (mem_insert_of_mem hu)⟩,
        hmem.2 z (mem_insert_self z N') u (mem_insert_of_mem hu)⟩
    have hset : setInd (insert z N') = fun J => occ z J * setInd N' J := by
      funext J
      unfold setInd occ
      by_cases hzJ : z ∈ J <;> by_cases hNJ : N' ⊆ J <;>
        simp [hzJ, hNJ, insert_subset_iff]
    have hshift : (fun J => setInd N' (insert z J)) = setInd N' := by
      funext J
      unfold setInd
      have hiff : N' ⊆ insert z J ↔ N' ⊆ J := by
        constructor
        · intro h u hu
          rcases mem_insert.mp (h hu) with rfl | huJ
          · exact absurd hu hzN'
          · exact huJ
        · exact fun h => h.trans (subset_insert z J)
      simp [hiff]
    rw [hset, hcE_occ_mul (fun _ => hl.le) hzT (setInd N'), hshift,
      card_insert_of_notMem hzN', pow_succ']
    have hΛ : 0 < Λ := lt_of_lt_of_le hl hlΛ
    have hbase : 0 ≤ lam / (1 + Λ) ^ (d + 2) := by positivity
    have hocc : lam / (1 + Λ) ^ (d + 2) ≤ hcOcc G (fun _ => lam) T z :=
      hcOcc_lower_aux hdeg hl hlΛ hzT
    exact mul_le_mul hocc (ih (delN G T z) hN') (pow_nonneg hbase _) (hbase.trans hocc)

private lemma sub_le_mul_log_sub_aux {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x - m ≤ x * Real.log x - x * Real.log m := by
  rcases hx.eq_or_lt with rfl | h
  · simp; linarith
  · have h1 : Real.log (m / x) ≤ m / x - 1 := Real.log_le_sub_one_of_pos (div_pos hm h)
    rw [Real.log_div hm.ne' h.ne'] at h1
    have h2 : x * (Real.log m - Real.log x) ≤ x * (m / x - 1) := mul_le_mul_of_nonneg_left h1 hx
    have h3 : x * (m / x - 1) = m - x := by field_simp
    linarith

/-- `SCN10Nodes.lean:506`: nonnegativity of `hcEnt` for nonnegative functions. -/
private theorem hcEnt_nonneg_aux {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V)
    (g : Finset V → ℝ) (hg : ∀ J ∈ indepSets G T, 0 ≤ g J) : 0 ≤ hcEnt G b T g := by
  set m := hcE G b T g with hm_def
  have hZ : 0 < Zw G b T := Zw_pos hb T
  have hm0 : 0 ≤ m := hcE_nonneg hb hg
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hsum0 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 := by
      have : (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) / Zw G b T = 0 := hm_zero
      exact (div_eq_zero_iff.mp this).resolve_right hZ.ne'
    have hterm0 : ∀ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J = 0 :=
      (sum_eq_zero_iff_of_nonneg fun J hJ =>
        mul_nonneg (prod_nonneg fun v _ => hb v) (hg J hJ)).mp hsum0
    have hent0 : hcEnt G b T g = 0 := by
      unfold hcEnt
      rw [← hm_def, hm_zero, zero_mul, sub_zero]
      unfold hcE
      rw [div_eq_zero_iff]
      left
      refine sum_eq_zero fun J hJ => ?_
      rw [← mul_assoc, hterm0 J hJ, zero_mul]
    rw [hent0]
  · have hmono : hcE G b T (fun J => g J - m) ≤
        hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) :=
      hcE_mono hb fun J hJ => sub_le_mul_log_sub_aux (hg J hJ) hm
    have hlhs : hcE G b T (fun J => g J - m) = 0 := by
      unfold hcE
      have hsub : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J - m) =
          (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) - Zw G b T * m := by
        unfold Zw
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_cancel_left₀ _ hZ.ne']
      exact sub_self m
    have hrhs : hcE G b T (fun J => g J * Real.log (g J) - g J * Real.log m) = hcEnt G b T g := by
      unfold hcEnt hcE
      have hsub :
          ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J) - g J * Real.log m) =
            (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (g J * Real.log (g J))) -
              (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J) * Real.log m := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun J _ => by ring
      rw [hsub, sub_div, mul_div_right_comm]
      rfl
    linarith

/-- `SCN10Nodes.lean:511`: `Phi` at step `0` equals the initial entropy `hcEnt`. -/
private theorem Phi_zero_aux (S : Finset V) {lam ε : ℝ} (hl : 0 ≤ lam) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (g : Finset V → ℝ) :
    Phi (n10Clock G S lam ε) 0 g = hcEnt G (fun _ => lam) S g := by
  set M := n10Clock G S lam ε
  have hM : M.Valid := ⟨fun _ => hl, hε0, hε1⟩
  have h1 : M.recordProb [] = 1 := by simpa [ClockData.recs] using ClockData.sum_recordProb hM 0
  have hE : ∀ F, M.postE ∅ 0 F = hcE G (fun _ => lam) S F := by
    intro F
    rw [ClockData.postE_eq_hcE hM (empty_mem_indepSets _) 0 F, ClockData.actK_zero,
      ClockData.avail_empty]
    simp only [empty_union]
    rfl
  unfold Phi postEnt
  simp only [ClockData.recs, sum_singleton, annSet, h1, one_mul]
  rw [hE, hE]
  rfl

/-- `SCN10Nodes.lean:531`: at grid step `ε = 1 - e^{-τ/j}`, `Phi` after `j` steps equals `resEnt`. -/
private theorem Phi_grid_aux (S : Finset V) {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) {j : ℕ}
    (hj : 0 < j) (g : Finset V → ℝ) :
    Phi (n10Clock G S lam (1 - Real.exp (-(τ / j)))) j g = resEnt G lam τ S g := by
  set ε := 1 - Real.exp (-(τ / j)) with hε_def
  set M := n10Clock G S lam ε
  have hhit := gridT_hit hτ hj
  rw [← hε_def] at hhit
  obtain ⟨hgrid, hε0, _, hε1⟩ := hhit
  have hM : M.Valid := ⟨fun _ => hl, hε0, hε1.le⟩
  have hpow : (1 - ε) ^ j = Real.exp (-τ) := by
    rw [one_sub_pow_eq_exp_gridT hε1 j, hgrid]
  have hact : ∀ A : Finset V, ∀ v ∈ availS G S A, M.actK j v = lam * Real.exp (-τ) := by
    intro A v hv
    have hvS : v ∈ S := (mem_filter.mp hv).1
    rw [ClockData.actK_eq_exp hε1 j v]
    change (if v ∈ S then lam * Real.exp (-(gridT ε j)) else lam) = lam * Real.exp (-τ)
    rw [if_pos hvS, hgrid]
  have hmarg : ∀ A ∈ indepSets G S, M.margLaw A j = annLaw G lam τ S A := by
    intro A hA
    have hAS : A ⊆ S := (mem_indepSets.mp hA).1
    have hA' : A ⊆ M.B ∧ A ∈ indepSets M.G M.S := ⟨hAS, hA⟩
    unfold ClockData.margLaw annLaw
    rw [if_pos hA', if_pos hA]
    have h1 : (∏ v ∈ A, M.a v * (1 - (1 - M.ε) ^ j)) = (lam * (1 - Real.exp (-τ))) ^ A.card := by
      change (∏ _v ∈ A, lam * (1 - (1 - ε) ^ j)) = _
      rw [hpow, prod_const]
    have h2 : Zw M.G (M.actK j) (M.avail A) = Z G (lam * Real.exp (-τ)) (availS G S A) :=
      (Zw_congr (hact A)).trans (Zw_const _ _)
    have h3 : Zw M.G M.a M.S = Z G lam S := Zw_const lam S
    rw [h1, h2, h3]
  have hent : ∀ A ∈ indepSets G S,
      postEnt M A j g =
        hcEnt G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => g (A ∪ J)) := by
    intro A hA
    have hE : ∀ F : Finset V → ℝ,
        M.postE A j F =
          hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => F (A ∪ J)) := by
      intro F
      rw [ClockData.postE_eq_hcE hM hA j F]
      exact hcE_congr (hact A) _
    unfold postEnt hcEnt
    rw [hE, hE]
  unfold Phi resEnt
  have hfilt : ∑ r ∈ M.recs j, M.recordProb r * postEnt M (annSet r) j g =
      ∑ r ∈ (M.recs j).filter (fun r => annSet r ∈ indepSets G S),
        M.recordProb r * postEnt M (annSet r) j g := by
    symm
    refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
    have hnot' : annSet r ∉ indepSets G S := fun h => hnot (mem_filter.mpr ⟨hr, h⟩)
    have hp0 : M.recordProb r = 0 := by
      by_contra hne
      exact hnot' (ClockData.annSet_valid hM hne).1
    rw [hp0, zero_mul]
  rw [hfilt]
  rw [← sum_fiberwise_of_maps_to (t := indepSets G S) (g := annSet)
    (fun r hr => (mem_filter.mp hr).2)]
  refine sum_congr rfl fun A hA => ?_
  have hfib :
      ((M.recs j).filter (fun r => annSet r ∈ indepSets G S)).filter (fun r => annSet r = A) =
        (M.recs j).filter (fun r => annSet r = A) := by
    ext r
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hA⟩, h.2⟩⟩
  rw [hfib]
  have hinner : ∑ r ∈ (M.recs j).filter (fun r => annSet r = A),
      M.recordProb r * postEnt M (annSet r) j g =
      (∑ r ∈ (M.recs j).filter (fun r => annSet r = A), M.recordProb r) * postEnt M A j g := by
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [(mem_filter.mp hr).2]
  rw [hinner, ClockData.margLaw_eq hM j A, hmarg A hA, hent A hA]

/-- `SCN10Nodes.lean:776`: nonnegativity of `resEnt` for nonnegative `g`. -/
private theorem resEnt_nonneg_aux {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (S : Finset V)
    (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) : 0 ≤ resEnt G lam τ S g := by
  unfold resEnt
  refine sum_nonneg fun A _ => mul_nonneg (annLaw_nonneg hl hτ S A) ?_
  exact hcEnt_nonneg_aux (fun _ => mul_nonneg hl (Real.exp_pos _).le) _ _ fun J _ => hg _

end ClockN10Helpers

/-- `SCN10Nodes.lean:538`: reverse discrete Gronwall inequality. -/
private theorem seq_rev_gronwall_aux : ∀ (K : ℕ) (Φ c e : ℕ → ℝ), (∀ k, 0 ≤ c k) →
    (∀ k, 0 ≤ e k) → (∀ k < K, Φ k ≤ (1 + c k) * (Φ (k + 1) + e k)) →
    Φ 0 ≤ (∏ k ∈ range K, (1 + c k)) * (Φ K + ∑ k ∈ range K, e k)
  | 0, Φ, c, e, _, _, _ => by simp
  | K + 1, Φ, c, e, hc, he, h => by
    have ih := seq_rev_gronwall_aux K (fun k => Φ (k + 1)) (fun k => c (k + 1))
      (fun k => e (k + 1)) (fun k => hc _) (fun k => he _) (fun k hk => h (k + 1) (by omega))
    have h0 := h 0 (by omega)
    have hP : 1 ≤ ∏ k ∈ range K, (1 + c (k + 1)) :=
      Finset.one_le_prod₀ fun k _ => by linarith [hc (k + 1)]
    have hE : 0 ≤ ∑ k ∈ range K, e (k + 1) := sum_nonneg fun k _ => he _
    rw [prod_range_succ', sum_range_succ']
    have hc0 : 0 ≤ 1 + c 0 := by linarith [hc 0]
    calc Φ 0 ≤ (1 + c 0) * (Φ 1 + e 0) := h0
      _ ≤ (1 + c 0) * ((∏ k ∈ range K, (1 + c (k + 1))) *
            (Φ (K + 1) + ∑ k ∈ range K, e (k + 1)) + e 0) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          linarith
      _ ≤ (1 + c 0) * ((∏ k ∈ range K, (1 + c (k + 1))) *
            (Φ (K + 1) + (∑ k ∈ range K, e (k + 1) + e 0))) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          nlinarith [he 0]
      _ = (∏ k ∈ range K, (1 + c (k + 1))) * (1 + c 0) *
            (Φ (K + 1) + (∑ k ∈ range K, e (k + 1) + e 0)) := by ring

private theorem occLowC_pos_and_le_one {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    0 < occLowC d T₀ ∧ occLowC d T₀ ≤ 1 := by
  have hlamc : 0 < lamc d := lamc_pos hd
  have hexp_pos : 0 < Real.exp (-T₀) := Real.exp_pos _
  have hexp_le : Real.exp (-T₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos : 0 < (1 + lamc d) ^ (d + 2) := by positivity
  unfold occLowC
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hden_pos]
  have hpow : 1 + lamc d ≤ (1 + lamc d) ^ (d + 2) :=
    le_self_pow₀ (by linarith) (by omega)
  nlinarith

private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hpos : 0 < 1 - x := by linarith
  exact le_of_mul_le_mul_left (h2.trans h3) hpos

section Glue

variable {V : Type uV} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `SCN10Sub.lean:93`: per-record entropy step inequality. -/
private theorem postEnt_step_aux {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {Cg : ℝ}
    (hCg : 0 < Cg) (hgap : OccGapBound.{uV} d T₀ Cg) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (S : Finset V) {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεS : 4 * (S.card : ℝ) * ε ≤ occLowC d T₀) (hεt : 2 * ε * Cg ≤ t * occLowC d T₀)
    (k : ℕ) (hk : t + gridT ε k ≤ T₀) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J)
    {A : Finset V} (hA : A ∈ indepSets G S) :
    postEnt (n10Clock G S (lamc d * Real.exp (-t)) ε) A k g ≤
      (1 + (2 * Cg / occLowC d T₀) * ε / (t + gridT ε k)) *
        (∑ N ∈ (n10Clock G S (lamc d * Real.exp (-t)) ε).B.powerset,
            (n10Clock G S (lamc d * Real.exp (-t)) ε).transProb A k N *
              postEnt (n10Clock G S (lamc d * Real.exp (-t)) ε) (A ∪ N) (k + 1) g +
          16 * (S.card : ℝ) ^ 2 * ε ^ 2 *
            (n10Clock G S (lamc d * Real.exp (-t)) ε).postE A k g / occLowC d T₀ ^ 2) := by
  set lam := lamc d * Real.exp (-t)
  set M := n10Clock G S lam ε
  set cT := occLowC d T₀
  set sk := t + gridT ε k
  set lamk := lamc d * Real.exp (-sk)
  have hlamc : 0 < lamc d := lamc_pos hd
  have hlam : 0 < lam := mul_pos hlamc (Real.exp_pos _)
  have hM : M.Valid := ⟨fun _ => hlam.le, hε0.le, hε1.le⟩
  have htk0 : 0 ≤ gridT ε k :=
    le_trans (mul_nonneg (Nat.cast_nonneg k) hε0.le) (gridT_bounds hε1 k).1
  have hsk_pos : 0 < sk := by dsimp [sk]; linarith
  have hlamk_pos : 0 < lamk := mul_pos hlamc (Real.exp_pos _)
  have hlamk_le : lamk ≤ lamc d := by
    have h1 : Real.exp (-sk) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [lamk]
    nlinarith
  obtain ⟨hcT0, hcT1⟩ := occLowC_pos_and_le_one hd hT₀
  have hact : ∀ v ∈ M.avail A, M.actK k v = lamk := by
    intro v hv
    have hvS : v ∈ S := (ClockData.mem_avail.mp hv).1
    rw [ClockData.actK_eq_exp hε1 k v]
    change (if v ∈ S then lam * Real.exp (-(gridT ε k)) else lam) = lamk
    rw [if_pos hvS]
    dsimp [lam, lamk, sk]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hE : ∀ F : Finset V → ℝ,
      M.postE A k F = hcE G (fun _ => lamk) (M.avail A) (fun J => F (A ∪ J)) := by
    intro F
    rw [ClockData.postE_eq_hcE hM hA k F]
    exact hcE_congr hact _
  set gA : Finset V → ℝ := fun J => g (A ∪ J)
  have hent_eq : postEnt M A k g = hcEnt G (fun _ => lamk) (M.avail A) gA := by
    unfold postEnt hcEnt
    rw [hE, hE]
  have hent_nonneg : 0 ≤ postEnt M A k g := by
    rw [hent_eq]
    exact hcEnt_nonneg_aux (fun _ => hlamk_pos.le) (M.avail A) gA fun J _ => hg _
  set R := ∑ N ∈ M.B.powerset, M.transProb A k N * postEnt M (A ∪ N) (k + 1) g
  have hR_nonneg : 0 ≤ R := by
    refine sum_nonneg fun N _ => ?_
    by_cases hN : N ∈ indepSets M.G (M.avail A)
    · have hAN : A ∪ N ∈ indepSets M.G M.S := ClockData.union_mem_indep hA hN
      have hentN : 0 ≤ postEnt M (A ∪ N) (k + 1) g := by
        unfold postEnt
        rw [ClockData.postE_eq_hcE hM hAN (k + 1), ClockData.postE_eq_hcE hM hAN (k + 1)]
        exact hcEnt_nonneg_aux (ClockData.actK_nonneg hM (k + 1)) (M.avail (A ∪ N))
          (fun J => g (A ∪ N ∪ J)) fun J _ => hg _
      exact mul_nonneg (ClockData.transProb_nonneg hM A k N) hentN
    · rw [transProb_eq_zero_of_not_indep hM hA k hN, zero_mul]
  set m := M.postE A k g
  have hm0 : 0 ≤ m := postE_nonneg_aux hM A k hg
  set γ := (2 * Cg / cT) * ε / sk
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  set Err := 16 * (S.card : ℝ) ^ 2 * ε ^ 2 * m / cT ^ 2
  have hErr0 : 0 ≤ Err := by dsimp [Err]; positivity
  have hsplit := postEnt_split_aux hM hA k g
  have hchi2 := entStep_le_var_aux hM hA k g hg
  rcases hm0.eq_or_lt with h0 | hm
  · have hm_zero : m = 0 := h0.symm
    have hchi0 : entStep M A k g ≤ 0 := by
      simpa [m, hm_zero] using hchi2
    have hle : postEnt M A k g ≤ R := by linarith [hsplit]
    nlinarith [hR_nonneg, hErr0, hγ0]
  · have hocc_lb : ∀ N ∈ indepSets M.G (M.avail A), cT ^ N.card ≤ M.postE A k (setInd N) := by
      intro N hN
      have hNA : Disjoint N A := ClockData.disjoint_of_mem_avail hN
      have hset : (fun J => setInd N (A ∪ J)) = setInd N := by
        funext J; unfold setInd
        have hiff : N ⊆ A ∪ J ↔ N ⊆ J := by
          constructor
          · intro h u hu
            rcases mem_union.mp (h hu) with huA | huJ
            · exact absurd huA (Finset.disjoint_left.mp hNA hu)
            · exact huJ
          · exact fun h => h.trans subset_union_right
        simp [hiff]
      rw [hE (setInd N), hset]
      have hbase : cT ≤ lamk / (1 + lamc d) ^ (d + 2) := by
        dsimp [cT, occLowC, lamk]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hlamc.le
      exact le_trans (pow_le_pow_left₀ hcT0.le hbase N.card)
        (occ_lower_aux hdeg hlamk_pos hlamk_le (M.avail A) hN)
    have hvar := varStep_le_aux hM rfl hA k g hg hcT0 hcT1 hεS hocc_lb
    have hvar_div : stepVar M A k g / m ≤
        ε * (∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 / m) + Err := by
      have hdiv := div_le_div_of_nonneg_right hvar hm.le
      have heq : (ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 +
            16 * (S.card : ℝ) ^ 2 * ε ^ 2 * m ^ 2 / cT ^ 2) / m =
          ε * (∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 / m) +
            Err := by
        rw [add_div, mul_div_assoc, sum_div]
        congr 1
        dsimp [Err]
        field_simp
      exact hdiv.trans_eq heq
    have hsum_le :
        ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 / m ≤
          m / cT * occGap G (fun _ => lamk) (M.avail A) gA := by
      unfold occGap
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      have hzA : z ∉ A := (ClockData.mem_avail.mp hz).2.1
      have hocc_z : ∀ J, occ z (A ∪ J) = occ z J := by
        intro J; unfold occ; simp [hzA]
      have hpz_eq : M.postMean A k z = hcOcc G (fun _ => lamk) (M.avail A) z := by
        unfold ClockData.postMean hcOcc
        rw [hE (occ z)]
        congr 1; funext J; exact hocc_z J
      have hz1 : ({z} : Finset V) ∈ indepSets M.G (M.avail A) := by
        rw [mem_indepSets]
        refine ⟨singleton_subset_iff.mpr hz, fun x hx y hy => ?_⟩
        rw [mem_singleton] at hx hy
        subst hx; subst hy; exact G.irrefl
      have hpz_lb : cT ≤ M.postMean A k z := by
        have h1 := hocc_lb {z} hz1
        have hset : setInd {z} = occ z := by
          funext I; unfold setInd occ; simp [singleton_subset_iff]
        rw [card_singleton, pow_one, hset] at h1
        exact h1
      have hpz_pos : 0 < M.postMean A k z := lt_of_lt_of_le hcT0 hpz_lb
      have hqz_eq :
          tiltOcc G (fun _ => lamk) (M.avail A) gA z =
            M.postMean A k z * M.postE (insert z A) k g / m := by
        unfold tiltOcc
        have hnum : hcE G (fun _ => lamk) (M.avail A) (fun J => gA J * occ z J) =
            M.postMean A k z * M.postE (insert z A) k g := by
          rw [← ClockData.postE_pin hM hA k hzA g, hE]
          congr 1; funext J; rw [hocc_z J]; dsimp [gA]; ring
        rw [hnum, ← hE g]
      have hid : M.postMean A k z * (M.postE (insert z A) k g - m) ^ 2 / m =
          m * (tiltOcc G (fun _ => lamk) (M.avail A) gA z -
            hcOcc G (fun _ => lamk) (M.avail A) z) ^ 2 / M.postMean A k z := by
        rw [hqz_eq, ← hpz_eq]
        field_simp
      rw [hid, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hm.le (sq_nonneg _)) hcT0 hpz_lb
    have hgap_app : m * occGap G (fun _ => lamk) (M.avail A) gA ≤
        Cg / sk * postEnt M A k g := by
      rw [hent_eq]
      have hm_eq : m = hcE G (fun _ => lamk) (M.avail A) gA := hE g
      rw [hm_eq]
      exact hgap G hdeg (M.avail A) sk hsk_pos hk gA fun J => hg _
    have hent_step_le : entStep M A k g ≤ (γ / 2) * postEnt M A k g + Err := by
      have h1 : entStep M A k g ≤ ε * (m / cT * occGap G (fun _ => lamk) (M.avail A) gA) + Err := by
        have hstep := hchi2.trans hvar_div
        have hmul := mul_le_mul_of_nonneg_left hsum_le hε0.le
        linarith
      have h2 : ε * (m / cT * occGap G (fun _ => lamk) (M.avail A) gA) ≤
          (γ / 2) * postEnt M A k g := by
        have heq1 : ε * (m / cT * occGap G (fun _ => lamk) (M.avail A) gA) =
            (ε / cT) * (m * occGap G (fun _ => lamk) (M.avail A) gA) := by ring
        have heq2 : (ε / cT) * (Cg / sk * postEnt M A k g) = (γ / 2) * postEnt M A k g := by
          dsimp [γ]; field_simp
        rw [heq1, ← heq2]
        exact mul_le_mul_of_nonneg_left hgap_app (div_nonneg hε0.le hcT0.le)
      linarith
    have hγ1 : γ ≤ 1 := by
      dsimp [γ]
      rw [div_le_one hsk_pos, div_mul_eq_mul_div, div_le_iff₀ hcT0]
      have hts : t * cT ≤ sk * cT := mul_le_mul_of_nonneg_right (by dsimp [sk]; linarith) hcT0.le
      linarith
    have hlin : (1 - γ / 2) * postEnt M A k g ≤ R + Err := by
      linarith [hsplit, hent_step_le]
    have hmul := mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ 1 + γ)
    have hprod : 1 ≤ (1 + γ) * (1 - γ / 2) := by nlinarith
    have hE_le : postEnt M A k g ≤ (1 + γ) * ((1 - γ / 2) * postEnt M A k g) := by
      calc postEnt M A k g = 1 * postEnt M A k g := (one_mul _).symm
        _ ≤ ((1 + γ) * (1 - γ / 2)) * postEnt M A k g :=
            mul_le_mul_of_nonneg_right hprod hent_nonneg
        _ = (1 + γ) * ((1 - γ / 2) * postEnt M A k g) := by ring
    exact hE_le.trans hmul

/-- `SCN10Nodes.lean:575`: one announcement step for the expected posterior entropy `Phi`. -/
private theorem Phi_step_aux {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {Cg : ℝ}
    (hCg : 0 < Cg) (hgap : OccGapBound.{uV} d T₀ Cg) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (S : Finset V) {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεS : 4 * (S.card : ℝ) * ε ≤ occLowC d T₀) (hεt : 2 * ε * Cg ≤ t * occLowC d T₀)
    (k : ℕ) (hk : t + gridT ε k ≤ T₀) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) k g ≤
      (1 + (2 * Cg / occLowC d T₀) * ε / (t + gridT ε k)) *
        (Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) (k + 1) g +
          16 * (S.card : ℝ) ^ 2 * ε ^ 2 * hcE G (fun _ => lamc d * Real.exp (-t)) S g /
            occLowC d T₀ ^ 2) := by
  set lam := lamc d * Real.exp (-t)
  set M := n10Clock G S lam ε
  set cT := occLowC d T₀
  set α := 1 + (2 * Cg / cT) * ε / (t + gridT ε k)
  have hlam : 0 < lam := mul_pos (lamc_pos hd) (Real.exp_pos _)
  have hM : M.Valid := ⟨fun _ => hlam.le, hε0.le, hε1.le⟩
  unfold Phi
  have hstep :
      ∑ r ∈ M.recs k, M.recordProb r * postEnt M (annSet r) k g ≤
        ∑ r ∈ M.recs k, M.recordProb r * (α *
          (∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * postEnt M (annSet r ∪ N) (k + 1) g +
            16 * (S.card : ℝ) ^ 2 * ε ^ 2 * M.postE (annSet r) k g / cT ^ 2)) := by
    refine sum_le_sum fun r _ => ?_
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · have hA : annSet r ∈ indepSets G S := (ClockData.annSet_valid hM h0).1
      exact mul_le_mul_of_nonneg_left
        (postEnt_step_aux hd hT₀ hCg hgap hdeg S ht hε0 hε1 hεS hεt k hk g hg hA)
        (ClockData.recordProb_nonneg hM r)
  have hrew :
      ∑ r ∈ M.recs k, M.recordProb r * (α *
          (∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * postEnt M (annSet r ∪ N) (k + 1) g +
            16 * (S.card : ℝ) ^ 2 * ε ^ 2 * M.postE (annSet r) k g / cT ^ 2)) =
        α * ((∑ r ∈ M.recs (k + 1), M.recordProb r * postEnt M (annSet r) (k + 1) g) +
          16 * (S.card : ℝ) ^ 2 * ε ^ 2 * hcE G (fun _ => lam) S g / cT ^ 2) := by
    have h1 :
        ∑ r ∈ M.recs k, M.recordProb r * (α *
            (∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * postEnt M (annSet r ∪ N) (k + 1) g +
              16 * (S.card : ℝ) ^ 2 * ε ^ 2 * M.postE (annSet r) k g / cT ^ 2)) =
          α * ((∑ r ∈ M.recs k, M.recordProb r *
              ∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * postEnt M (annSet r ∪ N) (k + 1) g) +
            ∑ r ∈ M.recs k,
              M.recordProb r * (16 * (S.card : ℝ) ^ 2 * ε ^ 2 * M.postE (annSet r) k g / cT ^ 2)) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => by ring
    rw [h1]
    congr 1
    congr 1
    · exact (ClockData.sum_recs_succ hM k (fun r => postEnt M (annSet r) (k + 1) g)).symm
    · have h2 :
          ∑ r ∈ M.recs k,
            M.recordProb r * (16 * (S.card : ℝ) ^ 2 * ε ^ 2 * M.postE (annSet r) k g / cT ^ 2) =
          16 * (S.card : ℝ) ^ 2 * ε ^ 2 *
            (∑ r ∈ M.recs k, M.recordProb r * M.postE (annSet r) k g) / cT ^ 2 := by
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun r _ => by ring
      rw [h2, tower_postE_aux hM k g]
      rfl
  exact hstep.trans_eq hrew

/-- `proof/levels.md:133`, `SCN10Nodes.lean:593`: grid-hitting entropy comparison bound. -/
theorem ann_eps_proof {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 < T₀) {Cg : ℝ} (hCg : 0 < Cg)
    (hgap : OccGapBound.{uV} d T₀ Cg) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    ∃ C'' : ℝ, ∀ᶠ j : ℕ in Filter.atTop,
      hcEnt G (fun _ => lamc d * Real.exp (-t)) S g ≤
        (T₀ / t) ^ (2 * Cg / occLowC d T₀) * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g +
          C'' * (1 - Real.exp (-((T₀ - t) / j))) := by
  set τ := T₀ - t
  have hτ : 0 < τ := by dsimp [τ]; linarith
  set lam := lamc d * Real.exp (-t)
  have hlam : 0 < lam := mul_pos (lamc_pos hd) (Real.exp_pos _)
  set cT := occLowC d T₀
  obtain ⟨hcT0, _⟩ := occLowC_pos_and_le_one hd hT₀.le
  set Br := 2 * Cg / cT
  have hBr : 0 < Br := div_pos (mul_pos two_pos hCg) hcT0
  set R := resEnt G lam τ S g
  have hR : 0 ≤ R := resEnt_nonneg_aux hlam.le hτ.le S g hg
  set m₀ := hcE G (fun _ => lam) S g
  have hm₀ : 0 ≤ m₀ := hcE_nonneg (fun _ => hlam.le) fun J _ => hg J
  set Econst := 16 * (S.card : ℝ) ^ 2 * m₀ * τ / cT ^ 2
  have hEconst : 0 ≤ Econst := by dsimp [Econst]; positivity
  set P := (T₀ / t) ^ Br
  have hP : 0 ≤ P := Real.rpow_nonneg (div_nonneg (by linarith) ht.le) Br
  set C'' := (2 * Br / t) * P * R + 2 * P * Econst
  refine ⟨C'', Filter.eventually_atTop.mpr ?_⟩
  set J₀ : ℕ := max 1 (max ⌈4 * (S.card : ℝ) * τ / cT⌉₊ ⌈4 * Cg * τ / (t * cT)⌉₊)
  refine ⟨J₀, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
  have hj_pos : 0 < j := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj_pos
  have hjS : 4 * (S.card : ℝ) * τ / cT ≤ (j : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj)
  have hjCg : 4 * Cg * τ / (t * cT) ≤ (j : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj)
  set ε := 1 - Real.exp (-(τ / j)) with hε_def
  have hhit := gridT_hit hτ.le hj_pos
  rw [← hε_def] at hhit
  obtain ⟨hgrid_j, hε0_le, hε_le_div, hε1⟩ := hhit
  have hε0 : 0 < ε := by
    rw [hε_def]
    have : Real.exp (-(τ / j)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [div_pos hτ hjR])
    linarith
  have hεS : 4 * (S.card : ℝ) * ε ≤ cT := by
    have h1 : 4 * (S.card : ℝ) * τ ≤ (j : ℝ) * cT := (div_le_iff₀ hcT0).mp hjS
    have h2 : 4 * (S.card : ℝ) * ε ≤ 4 * (S.card : ℝ) * (τ / (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hε_le_div (by positivity)
    have h3 : 4 * (S.card : ℝ) * (τ / (j : ℝ)) ≤ cT := by
      rw [mul_div_assoc', div_le_iff₀ hjR]; linarith
    exact h2.trans h3
  have h4Cg : 4 * ε * Cg ≤ t * cT := by
    have h1 : 4 * Cg * τ ≤ (j : ℝ) * (t * cT) := (div_le_iff₀ (mul_pos ht hcT0)).mp hjCg
    have h2 : 4 * ε * Cg ≤ 4 * (τ / (j : ℝ)) * Cg := by
      have := mul_le_mul_of_nonneg_left hε_le_div (by positivity : (0 : ℝ) ≤ 4 * Cg)
      linarith
    have h3 : 4 * (τ / (j : ℝ)) * Cg ≤ t * cT := by
      rw [show 4 * (τ / (j : ℝ)) * Cg = (4 * Cg * τ) / (j : ℝ) by ring, div_le_iff₀ hjR]
      linarith
    exact h2.trans h3
  have hεt : 2 * ε * Cg ≤ t * cT := by
    have : 0 ≤ 2 * ε * Cg := by positivity
    linarith
  have hx_le : Br * ε / t ≤ 1 / 2 := by
    dsimp [Br]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [show 2 * Cg / cT * ε / t * 2 = (4 * ε * Cg) / (t * cT) by ring]
    exact (div_le_one (mul_pos ht hcT0)).mpr h4Cg
  have hx0 : 0 ≤ Br * ε / t := by positivity
  set M := n10Clock G S lam ε
  set cf : ℕ → ℝ := fun k => Br * ε / (t + gridT ε k)
  set ef : ℕ → ℝ := fun _ => 16 * (S.card : ℝ) ^ 2 * ε ^ 2 * m₀ / cT ^ 2
  have hcf0 : ∀ k, 0 ≤ cf k := fun k => by
    have htk : 0 ≤ gridT ε k := le_trans (mul_nonneg (Nat.cast_nonneg k) hε0.le) (gridT_bounds hε1 k).1
    dsimp [cf]
    exact div_nonneg (mul_nonneg hBr.le hε0.le) (by linarith)
  have hef0 : ∀ k, 0 ≤ ef k := fun _ => by dsimp [ef]; positivity
  have hstep : ∀ k < j, Phi M k g ≤ (1 + cf k) * (Phi M (k + 1) g + ef k) := by
    intro k hk
    have hgrid_k : gridT ε k ≤ gridT ε j := by
      unfold gridT
      have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk.le
      nlinarith
    have htk : t + gridT ε k ≤ T₀ := by linarith [hgrid_j]
    exact Phi_step_aux hd hT₀.le hCg hgap hdeg S ht hε0 hε1 hεS hεt k htk g hg
  have hgron := seq_rev_gronwall_aux j (fun k => Phi M k g) cf ef hcf0 hef0 hstep
  have hphi0 : hcEnt G (fun _ => lam) S g = Phi M 0 g := (Phi_zero_aux S hlam.le hε0.le hε1.le g).symm
  have hphij : Phi M j g = R := Phi_grid_aux S hlam.le hτ.le hj_pos g
  have hprod : ∏ k ∈ range j, (1 + cf k) ≤ Real.exp (Br * ε / t) * P := by
    have hp := prod_one_add_inv_grid_le hBr.le ht hε0 hε1 j
    have ht_eq : t + gridT ε j = T₀ := by rw [hgrid_j]; dsimp [τ]; ring
    rw [ht_eq] at hp
    exact hp
  have hexp : Real.exp (Br * ε / t) ≤ 1 + 2 * (Br * ε / t) := exp_le_one_add_two_mul hx0 hx_le
  have hprod2 : ∏ k ∈ range j, (1 + cf k) ≤ (1 + 2 * (Br * ε / t)) * P :=
    hprod.trans (mul_le_mul_of_nonneg_right hexp hP)
  have hsum_e : ∑ k ∈ range j, ef k ≤ Econst * ε := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hjε : (j : ℝ) * ε ≤ τ := by
      have := mul_le_mul_of_nonneg_left hε_le_div hjR.le
      rwa [mul_div_cancel₀ _ hjR.ne'] at this
    have heq : (j : ℝ) * (16 * (S.card : ℝ) ^ 2 * ε ^ 2 * m₀ / cT ^ 2) =
        ((j : ℝ) * ε) * (16 * (S.card : ℝ) ^ 2 * m₀ / cT ^ 2 * ε) := by ring
    have heq2 : Econst * ε = τ * (16 * (S.card : ℝ) ^ 2 * m₀ / cT ^ 2 * ε) := by
      dsimp [Econst]; ring
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_right hjε (by positivity)
  have hrhs_nn : 0 ≤ R + ∑ k ∈ range j, ef k :=
    add_nonneg hR (sum_nonneg fun k _ => hef0 k)
  have hprod_nn : 0 ≤ (1 + 2 * (Br * ε / t)) * P := by positivity
  calc hcEnt G (fun _ => lam) S g
      = Phi M 0 g := hphi0
    _ ≤ (∏ k ∈ range j, (1 + cf k)) * (Phi M j g + ∑ k ∈ range j, ef k) := hgron
    _ = (∏ k ∈ range j, (1 + cf k)) * (R + ∑ k ∈ range j, ef k) := by rw [hphij]
    _ ≤ ((1 + 2 * (Br * ε / t)) * P) * (R + ∑ k ∈ range j, ef k) :=
        mul_le_mul_of_nonneg_right hprod2 hrhs_nn
    _ ≤ ((1 + 2 * (Br * ε / t)) * P) * (R + Econst * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_e) hprod_nn
    _ ≤ P * R + C'' * ε := by
        have hfac : 1 + 2 * (Br * ε / t) ≤ 2 := by linarith
        have hterm : (1 + 2 * (Br * ε / t)) * P * (Econst * ε) ≤ 2 * P * (Econst * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hP) (mul_nonneg hEconst hε0.le)
        have hexp_eq : ((1 + 2 * (Br * ε / t)) * P) * (R + Econst * ε) =
            P * R + (2 * Br / t) * P * R * ε + (1 + 2 * (Br * ε / t)) * P * (Econst * ε) := by
          ring
        rw [hexp_eq]
        dsimp [C'']
        linarith

end Glue

end CritFPTAS.SCN10
