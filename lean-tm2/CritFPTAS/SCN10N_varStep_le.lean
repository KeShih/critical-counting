import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `varStep_le`

Proves the frozen node `SCN10Nodes.varStep_le` (`proof/levels.md:131`,
`SCN10Nodes.lean:449-456`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Clock

variable {V : Type*} [DecidableEq V] {M : ClockData V}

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
  have hw0 : 0 ≤ M.transProb A k ∅ := ClockData.transProb_nonneg hM A k ∅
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

/-- `proof/levels.md:131`, `SCN10Nodes.lean:449`: first-order bound on the one-step variance. -/
theorem varStep_le_proof (hM : M.Valid) (hB : M.B = M.S) {A : Finset V}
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

end Clock

end CritFPTAS.SCN10
