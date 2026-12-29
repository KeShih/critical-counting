import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCProbMart

/-!
# SC-BATCHES node [J10] `j10`: proof of `J10Stmt`

Source: `proof/batches.md:136-167`, `SCBatchesNodes.lean:54`.
Inputs: `J7Stmt d`, `J8Stmt d`, `J9Stmt d`. Reuses `SCProb.ex_le_of_supermart`, `SCProb.ost_l2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

namespace j10_aux

/-! ## Section 1: Elementary inequalities, clipping, reference step bounds -/

def clipM (M x : ℝ) : ℝ := max (-M) (min M x)

def remM (M x : ℝ) : ℝ := x - clipM M x

lemma clipM_add_remM (M x : ℝ) : clipM M x + remM M x = x := by
  unfold remM; ring

lemma abs_clipM_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clipM M x| ≤ M := by
  unfold clipM
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_remM_le {M x B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hx : |x| ≤ M + B) :
    |remM M x| ≤ B := by
  unfold remM clipM
  rw [abs_le] at hx ⊢
  rcases le_total x M with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-M) x with h2 | h2
    · rw [max_eq_right h2]; constructor <;> linarith
    · rw [max_eq_left h2]; constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    constructor <;> linarith

lemma sharpH_nonneg (h z : ℝ) : 0 ≤ sharpH h z := by
  unfold sharpH; split_ifs <;> [exact abs_nonneg z; exact le_rfl]

lemma sharpH_le_abs (h z : ℝ) : sharpH h z ≤ |z| := by
  unfold sharpH; split_ifs <;> [exact le_rfl; exact abs_nonneg z]

lemma abs_le_add_sharpH {h : ℝ} (hh : 0 ≤ h) (z : ℝ) : |z| ≤ h + sharpH h z := by
  unfold sharpH; split_ifs with h1 <;> linarith [abs_nonneg z]

lemma prod_abs_one_add_le {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ w ∈ S, |z w| ≤ M) :
    |∏ w ∈ S, (1 + z w)| ≤ (1 + M) ^ S.card := by
  rw [Finset.abs_prod]
  calc ∏ w ∈ S, |1 + z w| ≤ ∏ _w ∈ S, (1 + M) :=
        Finset.prod_le_prod₀ (fun w _ => abs_nonneg _) fun w hw => by
          calc |1 + z w| ≤ |1| + |z w| := abs_add_le _ _
            _ = 1 + |z w| := by simp
            _ ≤ 1 + M := by linarith [hz w hw]
    _ = (1 + M) ^ S.card := by simp

lemma prod_one_add_sub_one_le {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℝ)
    (hz : ∀ w ∈ S, |z w| ≤ 1) :
    |∏ w ∈ S, (1 + z w) - 1| ≤ (2 : ℝ) ^ S.card * ∑ w ∈ S, |z w| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hza : |z a| ≤ 1 := hz a (mem_insert_self a s)
    have hzs : ∀ w ∈ s, |z w| ≤ 1 := fun w hw => hz w (mem_insert_of_mem hw)
    have hps := prod_abs_one_add_le s z zero_le_one hzs
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h2] at hps
    have hih := ih hzs
    have hsum0 : 0 ≤ ∑ w ∈ s, |z w| := Finset.sum_nonneg fun w _ => abs_nonneg _
    have hid : (1 + z a) * ∏ w ∈ s, (1 + z w) - 1 =
        z a * ∏ w ∈ s, (1 + z w) + (∏ w ∈ s, (1 + z w) - 1) := by ring
    rw [hid]
    calc |z a * ∏ w ∈ s, (1 + z w) + (∏ w ∈ s, (1 + z w) - 1)|
        ≤ |z a * ∏ w ∈ s, (1 + z w)| + |∏ w ∈ s, (1 + z w) - 1| := abs_add_le _ _
      _ = |z a| * |∏ w ∈ s, (1 + z w)| + |∏ w ∈ s, (1 + z w) - 1| := by rw [abs_mul]
      _ ≤ |z a| * (2 : ℝ) ^ s.card + (2 : ℝ) ^ s.card * ∑ w ∈ s, |z w| := by
          gcongr
      _ = (2 : ℝ) ^ s.card * (|z a| + ∑ w ∈ s, |z w|) := by ring
      _ ≤ (2 : ℝ) ^ (s.card + 1) * (|z a| + ∑ w ∈ s, |z w|) := by
          have hpow : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ (s.card + 1) := by
            rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) s.card]
          exact mul_le_mul_of_nonneg_right hpow (add_nonneg (abs_nonneg _) hsum0)

lemma prod_one_add_ge_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hz : ∀ w ∈ S, |z w| ≤ δ) :
    1 - (S.card : ℝ) * δ ≤ ∏ w ∈ S, (1 + z w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hza : 1 - δ ≤ 1 + z a := by linarith [(abs_le.1 (hz a (mem_insert_self a s))).1]
    have hzs : ∀ w ∈ s, |z w| ≤ δ := fun w hw => hz w (mem_insert_of_mem hw)
    have hprod_nn : 0 ≤ ∏ w ∈ s, (1 + z w) :=
      Finset.prod_nonneg fun w hw => by linarith [(abs_le.1 (hzs w hw)).1]
    have hih := ih hzs
    have h1 : (1 - δ) * (1 - (s.card : ℝ) * δ) ≤ (1 + z a) * ∏ w ∈ s, (1 + z w) := by
      rcases le_total 0 (1 - (s.card : ℝ) * δ) with hnn | hneg
      · exact mul_le_mul hza hih hnn (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans
          (mul_nonneg (by linarith) hprod_nn)
    have h2 : 1 - ((s.card + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) * (1 - (s.card : ℝ) * δ) := by
      push_cast
      nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) s.card]
    exact h2.trans h1

lemma Fd_denom_ge {d : ℕ} (hd : 2 ≤ d) {z : Fin d → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (10 * (d : ℝ))⁻¹) (hz : ∀ i, |z i| ≤ δ) :
    (3 : ℝ) / 2 ≤ (d : ℝ) - 1 + ∏ i : Fin d, (1 + z i) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ1 : δ ≤ 1 := hδ.trans (by rw [inv_le_one₀ (by positivity)]; linarith)
  have hprod := prod_one_add_ge_one_sub (univ : Finset (Fin d)) z hδ0 hδ1 (fun i _ => hz i)
  simp only [Finset.card_univ, Fintype.card_fin] at hprod
  have hdδ : (d : ℝ) * δ ≤ 1 / 10 := by
    calc (d : ℝ) * δ ≤ (d : ℝ) * (10 * (d : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hδ hd_pos.le
      _ = 1 / 10 := by field_simp
  linarith

lemma aNextD_contr {d : ℕ} (hd : 2 ≤ d) {a δ : ℝ} {g : Fin d → ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (10 * (d : ℝ))⁻¹) (ha : |a| ≤ δ) (hg : ∀ w, |g w| ≤ δ) (v : Fin d) :
    |aNextD d a g v| ≤ (2 / 3 : ℝ) * |a| + (2 : ℝ) ^ (d + 1) * ∑ w : Fin d, |g w| := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ1 : δ ≤ 1 := hδ.trans (by rw [inv_le_one₀ (by positivity)]; linarith)
  set z : Fin d → ℝ := Function.update g v a
  have hz : ∀ i, |z i| ≤ δ := fun i => by
    by_cases h : i = v
    · subst h; simp [z, ha]
    · simp [z, h, hg i]
  have hden : (3 : ℝ) / 2 ≤ (d : ℝ) - 1 + ∏ i : Fin d, (1 + z i) := Fd_denom_ge hd hδ0 hδ hz
  have hden_pos : 0 < (d : ℝ) - 1 + ∏ i : Fin d, (1 + z i) := by linarith
  have hprod : ∏ i : Fin d, (1 + z i) = (1 + a) * ∏ w ∈ univ.erase v, (1 + g w) := by
    rw [← Finset.mul_prod_erase univ (fun i => 1 + z i) (mem_univ v)]
    simp only [z, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun w hw => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  set Q := ∏ w ∈ univ.erase v, (1 + g w)
  have hQ : |Q - 1| ≤ (2 : ℝ) ^ (univ.erase v).card * ∑ w ∈ univ.erase v, |g w| :=
    prod_one_add_sub_one_le _ g fun w _ => (hg w).trans hδ1
  have hcard_le : (univ.erase v).card ≤ d := by
    have := Finset.card_erase_le (s := (univ : Finset (Fin d))) (a := v)
    simp at this ⊢
  have hsum_le : ∑ w ∈ univ.erase v, |g w| ≤ ∑ w : Fin d, |g w| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
  have hQ' : |Q - 1| ≤ (2 : ℝ) ^ d * ∑ w : Fin d, |g w| := by
    calc |Q - 1| ≤ (2 : ℝ) ^ (univ.erase v).card * ∑ w ∈ univ.erase v, |g w| := hQ
      _ ≤ (2 : ℝ) ^ d * ∑ w : Fin d, |g w| :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard_le) hsum_le
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hnum : |1 - (1 + a) * Q| ≤ |a| + 2 * (2 : ℝ) ^ d * ∑ w : Fin d, |g w| := by
    have hid : 1 - (1 + a) * Q = -a - (1 + a) * (Q - 1) := by ring
    rw [hid]
    have h1a : |1 + a| ≤ 2 := by
      have := abs_le.1 (ha.trans hδ1)
      rw [abs_le]; constructor <;> linarith
    calc |-a - (1 + a) * (Q - 1)| = |-a + -((1 + a) * (Q - 1))| := by ring_nf
      _ ≤ |-a| + |-((1 + a) * (Q - 1))| := abs_add_le _ _
      _ = |a| + |1 + a| * |Q - 1| := by rw [abs_neg, abs_neg, abs_mul]
      _ ≤ |a| + 2 * ((2 : ℝ) ^ d * ∑ w : Fin d, |g w|) := by gcongr
      _ = |a| + 2 * (2 : ℝ) ^ d * ∑ w : Fin d, |g w| := by ring
  have hden_pos' : 0 < (d : ℝ) - 1 + (1 + a) * Q := hprod ▸ hden_pos
  unfold aNextD Fd
  rw [abs_div, abs_of_pos hden_pos, hprod]
  have hinv : ((d : ℝ) - 1 + (1 + a) * Q)⁻¹ ≤ 2 / 3 := by
    rw [← hprod]
    rw [inv_le_comm₀ hden_pos (by norm_num)]
    linarith
  calc |1 - (1 + a) * Q| / ((d : ℝ) - 1 + (1 + a) * Q)
      = |1 - (1 + a) * Q| * ((d : ℝ) - 1 + (1 + a) * Q)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (|a| + 2 * (2 : ℝ) ^ d * ∑ w : Fin d, |g w|) * (2 / 3 : ℝ) :=
        mul_le_mul hnum hinv (inv_nonneg.2 hden_pos'.le) (by positivity)
    _ ≤ (2 / 3 : ℝ) * |a| + (2 : ℝ) ^ (d + 1) * ∑ w : Fin d, |g w| := by
        have hsum0 : 0 ≤ ∑ w : Fin d, |g w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2p : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
        rw [h2p]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]

lemma T0D_sub_one_le {d : ℕ} (a : ℝ) (g : Fin d → ℝ) (v : Fin d)
    (ha : |a| ≤ 1) (hg : ∀ w, |g w| ≤ 1) :
    |T0D d a g v - 1| ≤ |a| + (2 : ℝ) ^ (d + 1) * ∑ w : Fin d, |g w| := by
  unfold T0D
  set f : ℝ → ℝ := fun t => ∏ w ∈ univ.erase v, (1 + t * g w)
  have hcont : Continuous f :=
    continuous_finsetProd _ fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hint_f : IntervalIntegrable f MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
  have hint_1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hsub : (∫ t in (0 : ℝ)..1, f t) - 1 = ∫ t in (0 : ℝ)..1, (f t - 1) := by
    rw [intervalIntegral.integral_sub hint_f hint_1, intervalIntegral.integral_const]
    norm_num
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f t - 1‖ ≤ (2 : ℝ) ^ d * ∑ w : Fin d, |g w| := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have htz : ∀ w ∈ univ.erase v, |t * g w| ≤ 1 := fun w _ => by
      rw [abs_mul, abs_of_nonneg ht0]
      calc t * |g w| ≤ 1 * 1 := mul_le_mul ht1 (hg w) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1 := prod_one_add_sub_one_le (univ.erase v) (fun w => t * g w) htz
    have hcard : (univ.erase v).card ≤ d := by
      have := Finset.card_erase_le (s := (univ : Finset (Fin d))) (a := v)
      simp at this ⊢
    have hsum : ∑ w ∈ univ.erase v, |t * g w| ≤ ∑ w : Fin d, |g w| := by
      calc ∑ w ∈ univ.erase v, |t * g w| ≤ ∑ w ∈ univ.erase v, |g w| :=
            Finset.sum_le_sum fun w _ => by
              rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (g w)]
        _ ≤ ∑ w : Fin d, |g w| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
    rw [Real.norm_eq_abs]
    calc |f t - 1| ≤ (2 : ℝ) ^ (univ.erase v).card * ∑ w ∈ univ.erase v, |t * g w| := h1
      _ ≤ (2 : ℝ) ^ d * ∑ w : Fin d, |g w| :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard) hsum
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hint_bd : |(∫ t in (0 : ℝ)..1, f t) - 1| ≤ (2 : ℝ) ^ d * ∑ w : Fin d, |g w| := by
    rw [hsub, ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using h
  have hid : (1 + a) * (∫ t in (0 : ℝ)..1, f t) - 1 =
      a + (1 + a) * ((∫ t in (0 : ℝ)..1, f t) - 1) := by ring
  rw [hid]
  have h1a : |1 + a| ≤ 2 := by
    have := abs_le.1 ha; rw [abs_le]; constructor <;> linarith
  calc |a + (1 + a) * ((∫ t in (0 : ℝ)..1, f t) - 1)|
      ≤ |a| + |(1 + a) * ((∫ t in (0 : ℝ)..1, f t) - 1)| := abs_add_le _ _
    _ = |a| + |1 + a| * |(∫ t in (0 : ℝ)..1, f t) - 1| := by rw [abs_mul]
    _ ≤ |a| + 2 * ((2 : ℝ) ^ d * ∑ w : Fin d, |g w|) := by gcongr
    _ = |a| + (2 : ℝ) ^ (d + 1) * ∑ w : Fin d, |g w| := by rw [pow_succ]; ring

lemma integral_prod_abs_le {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ w ∈ S, |g w| ≤ M) :
    |∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * g w)| ≤ (1 + M) ^ S.card := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (1 + M) ^ S.card) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs]
      refine prod_abs_one_add_le S (fun w => t * g w) hM fun w hw => ?_
      rw [abs_mul, abs_of_nonneg ht.1.le]
      calc t * |g w| ≤ 1 * M := mul_le_mul ht.2 (hg w hw) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
  simpa using h

lemma Hm_sub_one_abs_le (d : ℕ) {m : ℝ} (hm : 0 ≤ m) (a b : ℝ) :
    |Hm d m a b - 1| ≤ m * (|alphaJ d| * |a| + |betaJ d| * |b|) := by
  unfold Hm
  have hid : 1 + m * (alphaJ d * a + betaJ d * b) - 1 = m * (alphaJ d * a + betaJ d * b) := by ring
  rw [hid, abs_mul, abs_of_nonneg hm]
  refine mul_le_mul_of_nonneg_left ?_ hm
  calc |alphaJ d * a + betaJ d * b| ≤ |alphaJ d * a| + |betaJ d * b| := abs_add_le _ _
    _ = |alphaJ d| * |a| + |betaJ d| * |b| := by rw [abs_mul, abs_mul]

/-- The uniform small-input threshold `δ_small d` so that `T0D ∈ [1/2, 2]`, `Hm d 1, Hm d 2 ∈ [1/2, 2]`,
and `aNextD` contracts. -/
def deltaSmall (d : ℕ) : ℝ :=
  min ((10 * (d : ℝ))⁻¹)
    (min ((4 * (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)))⁻¹)
      ((8 * (1 + |alphaJ d| + |betaJ d|))⁻¹))

lemma deltaSmall_pos {d : ℕ} (hd : 2 ≤ d) : 0 < deltaSmall d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold deltaSmall
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma deltaSmall_le_ten {d : ℕ} : deltaSmall d ≤ (10 * (d : ℝ))⁻¹ := min_le_left _ _

lemma deltaSmall_le_one {d : ℕ} (hd : 2 ≤ d) : deltaSmall d ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine deltaSmall_le_ten.trans ?_
  rw [inv_le_one₀ (by positivity)]; linarith

lemma T0D_mem_half_two {d : ℕ} (hd : 2 ≤ d) {a : ℝ} {g : Fin d → ℝ}
    (ha : |a| ≤ deltaSmall d) (hg : ∀ w, |g w| ≤ deltaSmall d) (v : Fin d) :
    (1 / 2 : ℝ) ≤ T0D d a g v ∧ T0D d a g v ≤ 2 := by
  have hd1 := deltaSmall_le_one hd
  have h1 := T0D_sub_one_le a g v (ha.trans hd1) (fun w => (hg w).trans hd1)
  have hsum : ∑ w : Fin d, |g w| ≤ (d : ℝ) * deltaSmall d := by
    calc ∑ w : Fin d, |g w| ≤ ∑ _w : Fin d, deltaSmall d := Finset.sum_le_sum fun w _ => hg w
      _ = (d : ℝ) * deltaSmall d := by simp
  have h2 : |T0D d a g v - 1| ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) * deltaSmall d := by
    calc |T0D d a g v - 1| ≤ |a| + (2 : ℝ) ^ (d + 1) * ∑ w : Fin d, |g w| := h1
      _ ≤ deltaSmall d + (2 : ℝ) ^ (d + 1) * ((d : ℝ) * deltaSmall d) := by gcongr
      _ = (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) * deltaSmall d := by ring
  have h3 : deltaSmall d ≤ (4 * (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)))⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hpos : (0 : ℝ) < 1 + (d : ℝ) * (2 : ℝ) ^ (d + 1) := by positivity
  have h4 : |T0D d a g v - 1| ≤ 1 / 4 := by
    calc |T0D d a g v - 1| ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) *
            (4 * (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)))⁻¹ :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
      _ = 1 / 4 := by field_simp
  have habs := abs_le.1 h4
  constructor <;> linarith

lemma Hm_mem_half_two {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2)
    {a b : ℝ} (ha : |a| ≤ deltaSmall d) (hb : |b| ≤ deltaSmall d) :
    (1 / 2 : ℝ) ≤ Hm d m a b ∧ Hm d m a b ≤ 2 := by
  have h1 := Hm_sub_one_abs_le d hm0 a b
  have h2 : deltaSmall d ≤ (8 * (1 + |alphaJ d| + |betaJ d|))⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpos : (0 : ℝ) < 1 + |alphaJ d| + |betaJ d| := by positivity
  have h3 : |Hm d m a b - 1| ≤ 1 / 4 := by
    calc |Hm d m a b - 1| ≤ m * (|alphaJ d| * deltaSmall d + |betaJ d| * deltaSmall d) := by
          exact h1.trans (mul_le_mul_of_nonneg_left (by gcongr) hm0)
      _ ≤ 2 * ((1 + |alphaJ d| + |betaJ d|) * deltaSmall d) := by
          have hnn : 0 ≤ (|alphaJ d| + |betaJ d|) * deltaSmall d := by
            have := (deltaSmall_pos hd).le; positivity
          have hle : (|alphaJ d| + |betaJ d|) * deltaSmall d ≤
              (1 + |alphaJ d| + |betaJ d|) * deltaSmall d := by
            nlinarith [(deltaSmall_pos hd).le]
          nlinarith
      _ ≤ 2 * ((1 + |alphaJ d| + |betaJ d|) * (8 * (1 + |alphaJ d| + |betaJ d|))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hpos.le) (by norm_num)
      _ = 1 / 4 := by field_simp; ring
  have habs := abs_le.1 h3
  constructor <;> linarith

/-- Explicit constants for the `vProc` recurrence and the increment clipping bound. -/
def Cg (d : ℕ) : ℝ := (2 : ℝ) ^ (d + 1)
def Ca (d : ℕ) : ℝ := 3 * (d : ℝ) * Cg d

lemma Cg_pos (d : ℕ) : 0 < Cg d := by unfold Cg; positivity
lemma Ca_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Ca d := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold Ca; have := Cg_pos d; positivity

/-- Pointwise bound on `I_v = T0D * Hm(a', g_v) - Hm(a, b)` in terms of `h`, `v_s`, and `sharpH`. -/
def Lh (d : ℕ) : ℝ :=
  2 * (Ca d + (2 : ℝ) ^ (d + 1) * (d : ℝ)) +
    (|alphaJ d| * Ca d + |betaJ d|) + (|alphaJ d| * Ca d + |betaJ d|)

def Lr (d : ℕ) : ℝ :=
  2 * (1 + (2 : ℝ) ^ (d + 1)) + |alphaJ d| * (1 + Cg d) + |betaJ d| + (|alphaJ d| + |betaJ d|)

lemma Lh_nonneg (d : ℕ) : 0 ≤ Lh d := by unfold Lh Ca Cg; positivity
lemma Lr_nonneg (d : ℕ) : 0 ≤ Lr d := by unfold Lr Cg; positivity

lemma stepI_abs_le {d : ℕ} (hd : 2 ≤ d) {a h vs : ℝ} {g : Fin d → ℝ}
    (hh : 0 ≤ h) (hvs : 0 ≤ vs)
    (ha : |a| ≤ deltaSmall d) (hg : ∀ w, |g w| ≤ deltaSmall d) (hb : |Fd d g| ≤ deltaSmall d)
    (ha_v : |a| ≤ Ca d * h + vs) (v : Fin d) :
    |T0D d a g v * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
      Lh d * h + Lr d * (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
  have hd1 := deltaSmall_le_one hd
  have h10 := deltaSmall_le_ten (d := d)
  have hδ0 := (deltaSmall_pos hd).le
  have hsum_g : ∑ w : Fin d, |g w| ≤ (d : ℝ) * h + ∑ w : Fin d, sharpH h (g w) := by
    calc ∑ w : Fin d, |g w| ≤ ∑ w : Fin d, (h + sharpH h (g w)) :=
          Finset.sum_le_sum fun w _ => abs_le_add_sharpH hh (g w)
      _ = (d : ℝ) * h + ∑ w : Fin d, sharpH h (g w) := by
          rw [Finset.sum_add_distrib]; simp
  have hgv_le_sum : sharpH h (g v) ≤ ∑ w : Fin d, sharpH h (g w) :=
    Finset.single_le_sum (fun w _ => sharpH_nonneg h (g w)) (mem_univ v)
  have hsum_sh_nn : 0 ≤ ∑ w : Fin d, sharpH h (g w) :=
    Finset.sum_nonneg fun w _ => sharpH_nonneg h (g w)
  have hb_sh_nn : 0 ≤ sharpH h (Fd d g) := sharpH_nonneg h (Fd d g)
  -- bound `|aNextD|`
  have hanext : |aNextD d a g v| ≤ Ca d * h + (vs + Cg d * ∑ w : Fin d, sharpH h (g w)) := by
    have hcontr := aNextD_contr hd hδ0 h10 ha hg v
    have hCa : (2 / 3 : ℝ) * Ca d + Cg d * (d : ℝ) = Ca d := by unfold Ca; ring
    have hCg : (2 : ℝ) ^ (d + 1) = Cg d := rfl
    rw [hCg] at hcontr
    calc |aNextD d a g v|
        ≤ (2 / 3 : ℝ) * (Ca d * h + vs) + Cg d * ((d : ℝ) * h + ∑ w : Fin d, sharpH h (g w)) := by
          have := (Cg_pos d).le
          nlinarith [hcontr, ha_v, hsum_g]
      _ = ((2 / 3 : ℝ) * Ca d + Cg d * (d : ℝ)) * h + (2 / 3 : ℝ) * vs +
            Cg d * ∑ w : Fin d, sharpH h (g w) := by ring
      _ ≤ Ca d * h + (vs + Cg d * ∑ w : Fin d, sharpH h (g w)) := by rw [hCa]; linarith
  -- bound `|Hm(a', g_v)| ≤ 2`
  have hH'_sub : |Hm d 1 (aNextD d a g v) (g v) - 1| ≤
      (|alphaJ d| * Ca d + |betaJ d|) * h +
        (|alphaJ d| * (1 + Cg d) + |betaJ d|) * (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
    have h0 := Hm_sub_one_abs_le d zero_le_one (aNextD d a g v) (g v)
    rw [one_mul] at h0
    have hgv := abs_le_add_sharpH hh (g v)
    calc |Hm d 1 (aNextD d a g v) (g v) - 1|
        ≤ |alphaJ d| * (Ca d * h + (vs + Cg d * ∑ w : Fin d, sharpH h (g w))) +
            |betaJ d| * (h + sharpH h (g v)) := by
          have := abs_nonneg (alphaJ d); have := abs_nonneg (betaJ d)
          nlinarith [h0, hanext, hgv]
      _ ≤ (|alphaJ d| * Ca d + |betaJ d|) * h +
            (|alphaJ d| * (1 + Cg d) + |betaJ d|) *
              (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
          have h1 := abs_nonneg (alphaJ d)
          have h2 := abs_nonneg (betaJ d)
          have h3 := (Cg_pos d).le
          have h_in : vs + Cg d * ∑ w : Fin d, sharpH h (g w) ≤
              (1 + Cg d) * (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
            nlinarith
          nlinarith
  have hH_sub : |Hm d 1 a (Fd d g) - 1| ≤
      (|alphaJ d| * Ca d + |betaJ d|) * h +
        (|alphaJ d| + |betaJ d|) * (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
    have h0 := Hm_sub_one_abs_le d zero_le_one a (Fd d g)
    rw [one_mul] at h0
    have hbg := abs_le_add_sharpH hh (Fd d g)
    have h1 := abs_nonneg (alphaJ d)
    have h2 := abs_nonneg (betaJ d)
    nlinarith [h0, ha_v, hbg]
  -- Also `|Hm(a', g_v)| ≤ 2`: check `|aNextD| ≤ deltaSmall` directly? Actually from `aNextD_contr`
  -- `|aNextD| ≤ (2/3) δ + 2^(d+1) d δ` could exceed `δ`, so bound `|Hm(a', g_v)| ≤ 2` via `deltaSmall`!
  have hH'_le2 : |Hm d 1 (aNextD d a g v) (g v)| ≤ 2 := by
    have hcontr := aNextD_contr hd hδ0 h10 ha hg v
    have hsumd : ∑ w : Fin d, |g w| ≤ (d : ℝ) * deltaSmall d := by
      calc ∑ w : Fin d, |g w| ≤ ∑ _w : Fin d, deltaSmall d := Finset.sum_le_sum fun w _ => hg w
        _ = (d : ℝ) * deltaSmall d := by simp
    have ha'_bd : |aNextD d a g v| ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) * deltaSmall d := by
      have : (2 / 3 : ℝ) * |a| ≤ deltaSmall d := by linarith
      calc |aNextD d a g v| ≤ deltaSmall d + (2 : ℝ) ^ (d + 1) * ((d : ℝ) * deltaSmall d) := by
            have := hcontr
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by positivity
            nlinarith
        _ = (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) * deltaSmall d := by ring
    have ha'_le : |aNextD d a g v| ≤ 1 / 4 := by
      have h3 : deltaSmall d ≤ (4 * (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)))⁻¹ :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hpos : (0 : ℝ) < 1 + (d : ℝ) * (2 : ℝ) ^ (d + 1) := by positivity
      calc |aNextD d a g v| ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) *
              (4 * (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)))⁻¹ :=
            ha'_bd.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
        _ = 1 / 4 := by field_simp
    -- wait: we need `|alphaJ d| * |aNextD| ≤ 1/2`, note `|alphaJ d| = d/(d+1) ≤ 1`!
    have halpha : |alphaJ d| ≤ 1 := by
      unfold alphaJ
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hpos : (0 : ℝ) < 1 + (d : ℝ)⁻¹ := by positivity
      rw [abs_of_pos (inv_pos.2 hpos), inv_le_one₀ hpos]
      linarith [inv_pos.2 hd_pos]
    have hbeta : |betaJ d| * |g v| ≤ 1 / 8 := by
      have h2 : deltaSmall d ≤ (8 * (1 + |alphaJ d| + |betaJ d|))⁻¹ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpos : (0 : ℝ) < 1 + |alphaJ d| + |betaJ d| := by positivity
      calc |betaJ d| * |g v| ≤ (1 + |alphaJ d| + |betaJ d|) * deltaSmall d := by
            have := abs_nonneg (betaJ d); have := abs_nonneg (alphaJ d)
            nlinarith [hg v]
        _ ≤ (1 + |alphaJ d| + |betaJ d|) * (8 * (1 + |alphaJ d| + |betaJ d|))⁻¹ :=
            mul_le_mul_of_nonneg_left h2 hpos.le
        _ = 1 / 8 := by field_simp
    have h0 := Hm_sub_one_abs_le d zero_le_one (aNextD d a g v) (g v)
    rw [one_mul] at h0
    have hsub1 : |Hm d 1 (aNextD d a g v) (g v) - 1| ≤ 1 := by
      have : |alphaJ d| * |aNextD d a g v| ≤ 1 * (1 / 4) :=
        mul_le_mul halpha ha'_le (abs_nonneg _) zero_le_one
      linarith
    have := abs_le.1 hsub1
    rw [abs_le]; constructor <;> linarith
  -- bound `|T0D - 1|`
  have hT_sub : |T0D d a g v - 1| ≤
      (Ca d + (2 : ℝ) ^ (d + 1) * (d : ℝ)) * h +
        (1 + (2 : ℝ) ^ (d + 1)) * (vs + sharpH h (Fd d g) + ∑ w : Fin d, sharpH h (g w)) := by
    have h0 := T0D_sub_one_le a g v (ha.trans hd1) (fun w => (hg w).trans hd1)
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by positivity
    nlinarith [h0, ha_v, hsum_g]
  -- combine via `T*H' - H = (T - 1)*H' + (H' - 1) - (H - 1)`
  have hid : T0D d a g v * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g) =
      (T0D d a g v - 1) * Hm d 1 (aNextD d a g v) (g v) +
        (Hm d 1 (aNextD d a g v) (g v) - 1) - (Hm d 1 a (Fd d g) - 1) := by ring
  rw [hid]
  have htri : |(T0D d a g v - 1) * Hm d 1 (aNextD d a g v) (g v) +
        (Hm d 1 (aNextD d a g v) (g v) - 1) - (Hm d 1 a (Fd d g) - 1)| ≤
      2 * |T0D d a g v - 1| + |Hm d 1 (aNextD d a g v) (g v) - 1| + |Hm d 1 a (Fd d g) - 1| := by
    calc _ ≤ |(T0D d a g v - 1) * Hm d 1 (aNextD d a g v) (g v) +
              (Hm d 1 (aNextD d a g v) (g v) - 1)| + |Hm d 1 a (Fd d g) - 1| := abs_sub _ _
      _ ≤ |(T0D d a g v - 1) * Hm d 1 (aNextD d a g v) (g v)| +
            |Hm d 1 (aNextD d a g v) (g v) - 1| + |Hm d 1 a (Fd d g) - 1| := by
          gcongr; exact abs_add_le _ _
      _ = |T0D d a g v - 1| * |Hm d 1 (aNextD d a g v) (g v)| +
            |Hm d 1 (aNextD d a g v) (g v) - 1| + |Hm d 1 a (Fd d g) - 1| := by rw [abs_mul]
      _ ≤ |T0D d a g v - 1| * 2 +
            |Hm d 1 (aNextD d a g v) (g v) - 1| + |Hm d 1 a (Fd d g) - 1| := by gcongr
      _ = _ := by ring
  unfold Lh Lr
  linarith

lemma lamc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < lamc d := by
  unfold lamc
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  positivity

lemma lamc_mul_q_pow {d : ℕ} (hd : 2 ≤ d) :
    lamc d * (1 - (d : ℝ)⁻¹) ^ d = ((d : ℝ) - 1)⁻¹ := by
  unfold lamc
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hq : 1 - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
  rw [hq, div_pow, pow_succ]
  field_simp

lemma fwdOcc_mem_Icc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) (n : ℕ) (u v : V) :
    0 ≤ SCLarge.fwdOcc G d σ n u v ∧ SCLarge.fwdOcc G d σ n u v ≤ 1 := by
  induction n generalizing u v with
  | zero =>
    unfold SCLarge.fwdOcc SCPositive.spinR
    cases σ v <;> norm_num
  | succ n ih =>
    unfold SCLarge.fwdOcc
    have hprod_nn : 0 ≤ ∏ w ∈ (G.neighborFinset v).erase u, (1 - SCLarge.fwdOcc G d σ n v w) :=
      Finset.prod_nonneg fun w _ => by linarith [(ih v w).2]
    have hnum_nn : 0 ≤ lamc d * ∏ w ∈ (G.neighborFinset v).erase u,
        (1 - SCLarge.fwdOcc G d σ n v w) :=
      mul_nonneg (lamc_pos hd).le hprod_nn
    have hden_pos : 0 < 1 + lamc d * ∏ w ∈ (G.neighborFinset v).erase u,
        (1 - SCLarge.fwdOcc G d σ n v w) := by linarith
    exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 (by linarith)⟩

lemma fwdOcc_succ_norm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) (n : ℕ) (u v : V)
    (hcard : (kidsF G u v).card = d) :
    ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ (n + 1) u v) / (1 - (d : ℝ)⁻¹) =
      (1 - prodOne (kidsF G u v) (fun w => ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ n v w) / (1 - (d : ℝ)⁻¹))) /
        ((d : ℝ) - 1 + prodOne (kidsF G u v)
          (fun w => ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ n v w) / (1 - (d : ℝ)⁻¹))) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (1 - (d : ℝ)⁻¹) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
    rw [this]; positivity
  set S := kidsF G u v
  set p : V → ℝ := fun w => SCLarge.fwdOcc G d σ n v w
  set g : V → ℝ := fun w => ((d : ℝ)⁻¹ - p w) / (1 - (d : ℝ)⁻¹)
  set P := prodOne S g
  have h1g : ∀ w, 1 + g w = (1 - p w) / (1 - (d : ℝ)⁻¹) := fun w => by
    simp only [g]; field_simp [hq.ne']; ring
  have hP_eq : P = (∏ w ∈ S, (1 - p w)) / (1 - (d : ℝ)⁻¹) ^ d := by
    unfold P prodOne
    simp_rw [h1g]
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
  have hP_nn : 0 ≤ P := by
    rw [hP_eq]
    exact div_nonneg (Finset.prod_nonneg fun w _ => by linarith [(fwdOcc_mem_Icc G hd σ n v w).2])
      (pow_nonneg hq.le d)
  have hlamP : lamc d * ∏ w ∈ S, (1 - p w) = ((d : ℝ) - 1)⁻¹ * P := by
    rw [hP_eq]
    have h1 := lamc_mul_q_pow hd
    have hqpow : (1 - (d : ℝ)⁻¹) ^ d ≠ 0 := pow_ne_zero d hq.ne'
    calc lamc d * ∏ w ∈ S, (1 - p w)
        = (lamc d * (1 - (d : ℝ)⁻¹) ^ d) * ((∏ w ∈ S, (1 - p w)) / (1 - (d : ℝ)⁻¹) ^ d) := by
          field_simp [hqpow]
      _ = ((d : ℝ) - 1)⁻¹ * ((∏ w ∈ S, (1 - p w)) / (1 - (d : ℝ)⁻¹) ^ d) := by rw [h1]
  have hocc : SCLarge.fwdOcc G d σ (n + 1) u v = P / ((d : ℝ) - 1 + P) := by
    unfold SCLarge.fwdOcc
    change (lamc d * ∏ w ∈ S, (1 - p w)) / (1 + lamc d * ∏ w ∈ S, (1 - p w)) = _
    rw [hlamP]
    have hden1 : (d : ℝ) - 1 + P ≠ 0 := by linarith
    field_simp [hdm1.ne', hden1]
  rw [hocc]
  have hden1 : (d : ℝ) - 1 + P ≠ 0 := by linarith
  field_simp [hd0, hq.ne', hden1]
  ring

lemma mul_exp_neg_le_inv {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) :
    x * Real.exp (-(κ * x)) ≤ κ⁻¹ := by
  have h1 : κ * x ≤ Real.exp (κ * x) := by linarith [Real.add_one_le_exp (κ * x)]
  have h2 : κ * x * Real.exp (-(κ * x)) ≤ 1 := by
    calc κ * x * Real.exp (-(κ * x)) ≤ Real.exp (κ * x) * Real.exp (-(κ * x)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc x * Real.exp (-(κ * x)) = κ⁻¹ * (κ * x * Real.exp (-(κ * x))) := by
        field_simp [hκ.ne']
    _ ≤ κ⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hκ.le)
    _ = κ⁻¹ := mul_one _

lemma one_add_div_pow_le_exp {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    (1 + M / R) ^ n ≤ Real.exp (M * (n : ℝ) / R) := by
  have h1 : 1 + M / R ≤ Real.exp (M / R) := by linarith [Real.add_one_le_exp (M / R)]
  calc (1 + M / R) ^ n ≤ (Real.exp (M / R)) ^ n :=
        pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp ((n : ℝ) * (M / R)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (M * (n : ℝ) / R) := by ring_nf

lemma sum_sq_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma sum_sqrt_le_sqrt_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.sqrt (f i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, f i) := by
  have h1 := sum_sq_le_card_mul_sum_sq s (fun i => Real.sqrt (f i))
  have h2 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  rw [h2] at h1
  exact Real.le_sqrt_of_sq_le h1

/-! ## Section 2: Batch and block arithmetic for `θ ∈ parSet c0 K R` -/

lemma mem_lenSet_props {c0 : ℝ} {R ℓ : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R) (hℓ : ℓ ∈ lenSet c0 R) :
    Even ℓ ∧ 5 * (R : ℝ) / c0 ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0 ∧ 1 ≤ ℓ := by
  simp only [lenSet, Finset.mem_filter, Finset.mem_Icc] at hℓ
  have hlo : 5 * (R : ℝ) / c0 ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hℓ.1.1)
  have hhi : (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0 :=
    (by exact_mod_cast hℓ.1.2 : (ℓ : ℝ) ≤ (⌊10 * (R : ℝ) / c0⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hℓ_pos : 0 < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hlo
  exact ⟨hℓ.2, hlo, hhi, by exact_mod_cast (Nat.pos_of_ne_zero (by
    intro h0; subst h0; simp at hℓ_pos))⟩

lemma parSet_len_props {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    Even (θ.1 h) ∧ 5 * (R : ℝ) / c0 ≤ (θ.1 h : ℝ) ∧ (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 ∧
      1 ≤ θ.1 h := by
  simp only [parSet, Finset.mem_product, Fintype.mem_piFinset] at hθ
  exact mem_lenSet_props hc0 hR (hθ.1 h)

lemma parSet_dep_props {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : Fin K) (b : Fin (nbMax c0)) :
    2 * R ≤ θ.2 h b ∧ θ.2 h b ≤ 3 * R := by
  simp only [parSet, Finset.mem_product, Fintype.mem_piFinset, depSet, Finset.mem_Icc] at hθ
  exact hθ.2 h b

lemma nbIn_pos {R ℓ : ℕ} (hR : 1 ≤ R) (hℓ : 1 ≤ ℓ) : 1 ≤ nbIn R ℓ := by
  unfold nbIn
  exact Nat.div_pos (by omega) (by omega)

lemma nbIn_lt_nbMax {c0 : ℝ} {R ℓ : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hhi : (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0) :
    nbIn R ℓ < nbMax c0 := by
  unfold nbIn nbMax
  have hceil : 10 / c0 ≤ (⌈10 / c0⌉₊ : ℝ) := Nat.le_ceil _
  have hℓ_le : (ℓ : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
    calc (ℓ : ℝ) ≤ 10 * (R : ℝ) / c0 := hhi
      _ = (10 / c0) * (R : ℝ) := by ring
      _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg R)
  have hℓ_nat : ℓ ≤ ⌈10 / c0⌉₊ * R := by exact_mod_cast hℓ_le
  have hlt : ℓ + R - 1 < (⌈10 / c0⌉₊ + 1) * R := by
    rw [Nat.add_mul, one_mul]
    omega
  exact Nat.div_lt_of_lt_mul (by linarith)

lemma depAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) {b : ℕ}
    (hb : b < nbIn R (θ.1 h)) :
    2 * R ≤ depAt θ R h b ∧ depAt θ R h b ≤ 3 * R := by
  have hlt : b < nbMax c0 := lt_trans hb (nbIn_lt_nbMax hc0 hR (parSet_len_props hc0 hR hθ h).2.2.1)
  unfold depAt
  rw [dif_pos hlt]
  exact parSet_dep_props hθ h ⟨b, hlt⟩

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) {h : ℕ} (hh : h < K) :
    blkStart θ (h + 1) = blkStart θ h + θ.1 ⟨h, hh⟩ := by
  unfold blkStart
  have hsplit : ∀ h' : Fin K,
      (if (h' : ℕ) < h + 1 then θ.1 h' else 0) =
        (if (h' : ℕ) < h then θ.1 h' else 0) + (if h' = ⟨h, hh⟩ then θ.1 h' else 0) := by
    intro h'
    by_cases h1 : (h' : ℕ) < h
    · have h2 : (h' : ℕ) < h + 1 := by omega
      have h3 : h' ≠ ⟨h, hh⟩ := fun heq => by rw [heq] at h1; simp at h1
      simp [h1, h2, h3]
    · by_cases h3 : h' = ⟨h, hh⟩
      · subst h3; simp
      · have h2 : ¬ (h' : ℕ) < h + 1 := by
          intro hlt; apply h3; apply Fin.ext; simp only; omega
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (h12 : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs <;> omega

lemma blkStart_ge_of_pos {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R) (hK : 1 ≤ K)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℕ} (hh : 1 ≤ h) :
    5 * (R : ℝ) / c0 ≤ (blkStart θ h : ℝ) := by
  have h1 : blkStart θ 1 ≤ blkStart θ h := blkStart_mono θ hh
  have h2 : blkStart θ 1 = θ.1 ⟨0, hK⟩ := by
    rw [blkStart_succ θ hK, blkStart_zero, zero_add]
  have h3 := (parSet_len_props hc0 hR hθ ⟨0, hK⟩).2.1
  calc 5 * (R : ℝ) / c0 ≤ (θ.1 ⟨0, hK⟩ : ℝ) := h3
    _ = (blkStart θ 1 : ℝ) := by rw [h2]
    _ ≤ (blkStart θ h : ℝ) := by exact_mod_cast h1

lemma totLen_eq_sum {K NB : ℕ} (θ : RPar K NB) : totLen θ = ∑ h : Fin K, θ.1 h := by
  unfold totLen blkStart
  exact Finset.sum_congr rfl fun h _ => if_pos h.2

lemma totLen_le_Bc_mul {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    totLen θ ≤ Bc c0 K * R := by
  have hsum : (totLen θ : ℝ) ≤ (K : ℝ) * (10 * (R : ℝ) / c0) := by
    rw [totLen_eq_sum]; push_cast
    calc ∑ h : Fin K, (θ.1 h : ℝ) ≤ ∑ _h : Fin K, (10 * (R : ℝ) / c0) :=
          Finset.sum_le_sum fun h _ => (parSet_len_props hc0 hR hθ h).2.2.1
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
  have hbc : (K : ℝ) * (10 * (R : ℝ) / c0) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    unfold Bc; push_cast
    have hceil : 11 * (K : ℝ) / c0 ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) := Nat.le_ceil _
    have hKR : 0 ≤ (K : ℝ) * (R : ℝ) / c0 := by positivity
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h10 : 10 * (K : ℝ) / c0 * (R : ℝ) = 10 * ((K : ℝ) * (R : ℝ) / c0) := by ring
    have h11 : 11 * (K : ℝ) / c0 * (R : ℝ) = 11 * ((K : ℝ) * (R : ℝ) / c0) := by ring
    calc (K : ℝ) * (10 * (R : ℝ) / c0) = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
      _ ≤ (11 * (K : ℝ) / c0) * (R : ℝ) := by rw [h10, h11]; linarith [hKR]
      _ ≤ ((⌈11 * (K : ℝ) / c0⌉₊ : ℝ) + 10) * (R : ℝ) := by nlinarith
  exact_mod_cast hsum.trans hbc

/-- Chain invariant for consecutive batches covering `[a, b)`. -/
def BatChain (R : ℕ) : ℕ → ℕ → List Bat → Prop
  | a, b, [] => a = b
  | a, b, B :: rest =>
      B.start = a ∧ 1 ≤ B.len ∧ B.len ≤ R ∧ 2 * R ≤ B.dep ∧ B.dep ≤ 3 * R ∧
        BatChain R (a + B.len) b rest

lemma batChain_append {R a b c : ℕ} {L₁ L₂ : List Bat}
    (h₁ : BatChain R a b L₁) (h₂ : BatChain R b c L₂) : BatChain R a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simpa [BatChain] using h₁ ▸ h₂
  | cons B rest ih =>
    obtain ⟨hs, hl1, hl2, hd1, hd2, hr⟩ := h₁
    exact ⟨hs, hl1, hl2, hd1, hd2, ih hr⟩

lemma batChain_block {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    BatChain R (blkStart θ h) (blkStart θ h + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  have hℓ : 1 ≤ ℓ := (parSet_len_props hc0 hR hθ h).2.2.2
  set N := nbIn R ℓ
  have hN_pos : 1 ≤ N := nbIn_pos hR hℓ
  -- prove for arbitrary prefix `m ≤ N` by induction on `m`
  have haux : ∀ m ≤ N, BatChain R (blkStart θ h) (blkStart θ h + min (m * R) ℓ)
      ((List.range m).map (fun b =>
        ⟨h, blkStart θ h + b * R, min R (ℓ - b * R), depAt θ R h b,
          decide (b + 1 = N)⟩)) := by
    intro m hm
    induction m with
    | zero => simp [BatChain]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hm_lt : m < N := by omega
      -- `m * R < ℓ` because `m < (ℓ + R - 1) / R`
      have hmR_lt : m * R < ℓ := by
        have hmul : (m + 1) * R ≤ ℓ + R - 1 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < R)).1 (by exact hm_lt)
        rw [Nat.add_mul, one_mul] at hmul
        omega
      have hmin1 : min (m * R) ℓ = m * R := Nat.min_eq_left (le_of_lt hmR_lt)
      have hih := ih (by omega)
      rw [hmin1] at hih
      refine batChain_append hih ?_
      have hdep := depAt_bounds hc0 hR hθ h hm_lt
      refine ⟨rfl, ?_, Nat.min_le_left _ _, hdep.1, hdep.2, ?_⟩
      · exact Nat.le_min.2 ⟨hR, by omega⟩
      · unfold BatChain
        dsimp only
        have : m * R + min R (ℓ - m * R) = min ((m + 1) * R) ℓ := by
          rw [Nat.add_mul, one_mul]
          omega
        omega
  have hN_ge : ℓ ≤ N * R := by
    have hlt : ℓ + R - 1 < (N + 1) * R := by
      have := Nat.lt_mul_div_succ (ℓ + R - 1) (by omega : 0 < R)
      simpa [N, nbIn, Nat.add_mul, Nat.mul_comm] using this
    rw [Nat.add_mul, one_mul] at hlt
    omega
  have := haux N le_rfl
  rwa [Nat.min_eq_right hN_ge] at this

lemma batChain_batches {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    BatChain R 0 (totLen θ) (batches R θ) := by
  unfold batches
  -- Prove for prefix `m ≤ K` of `finRange K`
  have haux : ∀ m (hm : m ≤ K),
      BatChain R 0 (blkStart θ m)
        (((List.finRange K).take m).flatMap (fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
          ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
            decide (b + 1 = nbIn R (θ.1 h))⟩))) := by
    intro m hm
    induction m with
    | zero => simp [BatChain, blkStart_zero]
    | succ m ih =>
      have hm_lt : m < K := by omega
      have htake : (List.finRange K).take (m + 1) = (List.finRange K).take m ++ [⟨m, hm_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm_lt])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, blkStart_succ θ hm_lt]
      exact batChain_append (ih (by omega)) (batChain_block hc0 hR hθ ⟨m, hm_lt⟩)
  have := haux K le_rfl
  rw [List.take_of_length_le (by simp)] at this
  exact this

lemma nBat_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    nBat R θ ≤ K * nbMax c0 := by
  unfold nBat batches
  rw [List.length_flatMap]
  have h1 : ((List.finRange K).map fun h =>
      ((List.range (nbIn R (θ.1 h))).map fun b =>
        (⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩ : Bat)).length).sum =
      ((List.finRange K).map fun h => nbIn R (θ.1 h)).sum := by
    congr 1; apply List.map_congr_left; intro h _; simp
  rw [h1]
  have hle : ∀ x ∈ (List.finRange K).map (fun h => nbIn R (θ.1 h)), x ≤ nbMax c0 := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨h, _, rfl⟩
    exact le_of_lt (nbIn_lt_nbMax hc0 hR (parSet_len_props hc0 hR hθ h).2.2.1)
  have hsum_le := List.sum_le_card_nsmul _ (nbMax c0) hle
  simpa using hsum_le

lemma nBat_ge_K {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    K ≤ nBat R θ := by
  unfold nBat batches
  rw [List.length_flatMap]
  have h1 : ((List.finRange K).map fun h =>
      ((List.range (nbIn R (θ.1 h))).map fun b =>
        (⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩ : Bat)).length).sum =
      ((List.finRange K).map fun h => nbIn R (θ.1 h)).sum := by
    congr 1; apply List.map_congr_left; intro h _; simp
  rw [h1]
  have hge : ∀ x ∈ (List.finRange K).map (fun h => nbIn R (θ.1 h)), 1 ≤ x := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨h, _, rfl⟩
    exact nbIn_pos hR (parSet_len_props hc0 hR hθ h).2.2.2
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hL a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      omega
  simpa using h2 _ hge

lemma batChain_get_props {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k : ℕ} (hk : k < L.length) :
    1 ≤ (L.getD k dB).len ∧ (L.getD k dB).len ≤ R ∧
      2 * R ≤ (L.getD k dB).dep ∧ (L.getD k dB).dep ≤ 3 * R := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨_, hl1, hl2, hd1, hd2, hr⟩ := h
    cases k with
    | zero => simpa using ⟨hl1, hl2, hd1, hd2⟩
    | succ k' => exact ih hr (by simpa using hk)

lemma batChain_get_start_zero {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) (hpos : 0 < L.length) : (L.getD 0 dB).start = a := by
  cases L with
  | nil => simp at hpos
  | cons B rest => simpa using h.1

lemma batChain_get_start_succ {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k : ℕ} (hk : k + 1 < L.length) :
    (L.getD k dB).start + (L.getD k dB).len = (L.getD (k + 1) dB).start := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨hs, _, _, _, _, hr⟩ := h
    cases k with
    | zero =>
      cases rest with
      | nil => simp at hk
      | cons B' rest' => simpa [hs] using hr.1.symm
    | succ k' => exact ih hr (by simpa using hk)

lemma batChain_get_last_end {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) (hpos : 0 < L.length) :
    (L.getD (L.length - 1) dB).start + (L.getD (L.length - 1) dB).len = b := by
  induction L generalizing a with
  | nil => simp at hpos
  | cons B rest ih =>
    obtain ⟨hs, _, _, _, _, hr⟩ := h
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
      unfold BatChain at hr
      omega
    | cons B' rest' =>
      have := ih hr (by simp)
      simpa using this

lemma batChain_get_start_mono {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < L.length) :
    (L.getD k₁ dB).start ≤ (L.getD k₂ dB).start := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep := batChain_get_start_succ h dB hk₂
      omega

lemma batChain_get_end_le_start {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < L.length) :
    (L.getD k₁ dB).start + (L.getD k₁ dB).len ≤ (L.getD k₂ dB).start := by
  have h1 := batChain_get_start_succ h dB (by omega : k₁ + 1 < L.length)
  have h2 := batChain_get_start_mono h dB (by omega : k₁ + 1 ≤ k₂) hk₂
  omega

lemma batChain_get_end_le_b {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k : ℕ} (hk : k < L.length) :
    (L.getD k dB).start + (L.getD k dB).len ≤ b := by
  have hlast := batChain_get_last_end h dB (by omega)
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt
  · rw [heq, hlast]
  · have h1 := batChain_get_end_le_start h dB hlt (by omega)
    omega

lemma batChain_mem_start_ge {R a b : ℕ} {L : List Bat} (h : BatChain R a b L) :
    ∀ B ∈ L, a ≤ B.start := by
  induction L generalizing a with
  | nil => simp
  | cons B rest ih =>
    obtain ⟨hs, hl1, _, _, _, hr⟩ := h
    intro B' hB'
    rcases List.mem_cons.1 hB' with rfl | hmem
    · omega
    · have := ih hr B' hmem; omega

lemma batChain_filter_len {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {k s : ℕ} (hk : k < L.length)
    (hs1 : (L.getD k dB).start ≤ s) (hs2 : s < (L.getD k dB).start + (L.getD k dB).len) :
    (L.filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨hs, hl1, _, _, _, hr⟩ := h
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at hs1 hs2
      rw [List.filter_cons, if_pos (decide_eq_true hs1)]
      have hrest : rest.filter (fun B' => decide (B'.start ≤ s)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro B' hB'
        have := batChain_mem_start_ge hr B' hB'
        simp only [decide_eq_true_eq]
        omega
      simp [hrest]
    | succ k' =>
      simp only [List.getD_cons_succ, List.length_cons] at hk hs1 hs2
      have hB_le : B.start ≤ s := by
        have hmem := batChain_mem_start_ge hr (rest.getD k' dB)
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        omega
      rw [List.filter_cons, if_pos (decide_eq_true hB_le), List.length_cons]
      rw [ih hr (by omega) hs1 hs2]

lemma batChain_exists_containing {R a b : ℕ} {L : List Bat} (h : BatChain R a b L)
    (dB : Bat) {s : ℕ} (ha : a ≤ s) (hb : s < b) :
    ∃ k < L.length, (L.getD k dB).start ≤ s ∧ s < (L.getD k dB).start + (L.getD k dB).len := by
  induction L generalizing a with
  | nil =>
    unfold BatChain at h; omega
  | cons B rest ih =>
    obtain ⟨hs, hl1, _, _, _, hr⟩ := h
    by_cases hlt : s < a + B.len
    · exact ⟨0, by simp, by simp [hs, ha], by simp [hs, hlt]⟩
    · obtain ⟨k', hk', h1, h2⟩ := ih hr (by omega)
      exact ⟨k' + 1, by simpa using Nat.succ_lt_succ hk', by simpa using h1, by simpa using h2⟩

-- Convenient wrappers specialized to `batches R θ`
section bat_wrappers

variable {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)}

lemma batAt_props (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R :=
  batChain_get_props (batChain_batches hc0 hR hθ) _ hk

lemma batAt_start_zero (hc0 : 0 < c0) (hR : 1 ≤ R) (hK : 1 ≤ K) (hθ : θ ∈ parSet c0 K R) :
    (batAt R θ 0).start = 0 :=
  batChain_get_start_zero (batChain_batches hc0 hR hθ) _
    (lt_of_lt_of_le (by omega) (nBat_ge_K hc0 hR hθ))

lemma batAt_start_succ (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k + 1 < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start :=
  batChain_get_start_succ (batChain_batches hc0 hR hθ) _ hk

lemma batAt_end_le_start (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start :=
  batChain_get_end_le_start (batChain_batches hc0 hR hθ) _ h12 hk₂

lemma batAt_end_le_totLen (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len ≤ totLen θ :=
  batChain_get_end_le_b (batChain_batches hc0 hR hθ) _ hk

lemma batOf_eq_of_mem (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k s : ℕ} (hk : k < nBat R θ) (h1 : (batAt R θ k).start ≤ s)
    (h2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  unfold batOf
  rw [batChain_filter_len (batChain_batches hc0 hR hθ) _ hk h1 h2]
  omega

lemma batOf_mem (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {s : ℕ} (hs : s < totLen θ) :
    batOf R θ s < nBat R θ ∧
      (batAt R θ (batOf R θ s)).start ≤ s ∧
      s < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len := by
  obtain ⟨k, hk, h1, h2⟩ :=
    batChain_exists_containing (batChain_batches hc0 hR hθ)
      ⟨K, totLen θ, 0, R, true⟩ (Nat.zero_le s) hs
  have heq : batOf R θ s = k := batOf_eq_of_mem hc0 hR hθ hk h1 h2
  rw [heq]
  exact ⟨hk, h1, h2⟩

lemma junction_is_start (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {s : ℕ} (hs0 : 0 < s) (hs : s < totLen θ) (hne : batOf R θ s ≠ batOf R θ (s - 1)) :
    ∃ k < nBat R θ, s = (batAt R θ k).start := by
  obtain ⟨hk, h1, h2⟩ := batOf_mem hc0 hR hθ hs
  refine ⟨batOf R θ s, hk, ?_⟩
  by_contra hne_s
  have h1' : (batAt R θ (batOf R θ s)).start ≤ s - 1 := by omega
  have h2' : s - 1 < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len := by omega
  have heq := batOf_eq_of_mem hc0 hR hθ hk h1' h2'
  exact hne heq.symm

lemma card_junctions_le (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {a b : ℕ} (hb : b ≤ totLen θ) :
    ((Ioo a b).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1))).card ≤ nBat R θ := by
  have hsub : (Ioo a b).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)) ⊆
      (range (nBat R θ)).image (fun k => (batAt R θ k).start) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range] at hs ⊢
    obtain ⟨k, hk, hsk⟩ := junction_is_start hc0 hR hθ (by omega) (by omega) hs.2
    exact ⟨k, hk, hsk.symm⟩
  calc ((Ioo a b).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1))).card
      ≤ ((range (nBat R θ)).image (fun k => (batAt R θ k).start)).card := Finset.card_le_card hsub
    _ ≤ (range (nBat R θ)).card := Finset.card_image_le
    _ = nBat R θ := Finset.card_range _

lemma batAt_start_mono (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start :=
  batChain_get_start_mono (batChain_batches hc0 hR hθ) _ h12 hk₂

end bat_wrappers

/-! ## Section 3: Route prefix-determinedness, `chkFwd` tree geometry, and `walkV` bijection -/

section route_geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma nodup_getElem_eq {α : Type*} {l : List α} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
  exact congrArg Fin.val this

lemma list_getLastD_eq_getElem {α : Type*} (l : List α) (d₀ : α) (hne : 0 < l.length) :
    l.getLastD d₀ = l[l.length - 1]'(by omega) := by
  induction l with
  | nil => simp at hne
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b r' =>
      simpa using ih (by simp)

lemma list_getLastD_append_singleton {α : Type*} (l : List α) (x d₀ : α) :
    (l ++ [x]).getLastD d₀ = x := by
  rw [list_getLastD_eq_getElem _ _ (by simp)]
  simp

lemma list_getLastD_eq_getLast {α : Type*} {l : List α} (hne : l ≠ []) (d₀ : α) :
    l.getLastD d₀ = l.getLast hne := by
  rw [list_getLastD_eq_getElem l d₀ (List.length_pos_iff.2 hne), List.getLast_eq_getElem]

lemma vtx_take (x : V) (u : List V) {s m : ℕ} (h : s < m) :
    vtx x (u.take m) s = vtx x u s := by
  unfold vtx
  by_cases hs : s < u.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
      List.getD_eq_getElem _ _ hs, List.getElem_take]
  · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
      List.getD_eq_default _ _ (by omega)]

lemma prd_take (a₀ : V) (u : List V) {s m : ℕ} (h : s ≤ m) :
    prd a₀ (u.take m) s = prd a₀ u s := by
  unfold prd
  split_ifs with h0
  · rfl
  · by_cases hs : s - 1 < u.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
        List.getD_eq_getElem _ _ hs, List.getElem_take]
    · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
        List.getD_eq_default _ _ (by omega)]

lemma vtx_append_left (x : V) (u u' : List V) {s : ℕ} (h : s < u.length) :
    vtx x (u ++ u') s = vtx x u s := by
  have h1 := vtx_take x (u ++ u') h
  rw [List.take_left] at h1
  exact h1.symm

lemma prd_append_left (a₀ : V) (u u' : List V) {s : ℕ} (h : s ≤ u.length) :
    prd a₀ (u ++ u') s = prd a₀ u s := by
  have h1 := prd_take a₀ (u ++ u') h
  rw [List.take_left] at h1
  exact h1.symm

lemma vtx_append_singleton_last (x : V) (u : List V) (w : V) :
    vtx x (u ++ [w]) u.length = w := by
  unfold vtx
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma prd_succ_eq_vtx (a₀ x : V) (u : List V) {s : ℕ} (hs : s < u.length) :
    prd a₀ u (s + 1) = vtx x u s := by
  unfold prd vtx
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hs]

lemma vtx_zero_of_head (x : V) {u : List V} (hh : u.head? = some x) :
    vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons a r => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl

lemma mem_rtPre_iff (a₀ x : V) (t : ℕ) (u : List V) :
    u ∈ rtPre G a₀ x t ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre
  rw [Finset.mem_filter, Walks.mem_pfrom]
  tauto

lemma rtPre_take {a₀ x : V} {t₁ t₂ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₂) (h12 : t₁ ≤ t₂) :
    u.take (t₁ + 1) ∈ rtPre G a₀ x t₁ := by
  rw [mem_rtPre_iff] at hu ⊢
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := hu
  refine ⟨?_, hnd.take, hch.take _, by rw [List.length_take]; omega,
    fun hmem => ha0 (List.mem_of_mem_take hmem)⟩
  cases u with
  | nil => simp at hh
  | cons a r => simp [List.take_succ_cons] at hh ⊢; exact hh

lemma rtPre_adj_prd_vtx {a₀ x : V} (hax : G.Adj a₀ x) {t s : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hs : s ≤ t) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  rw [mem_rtPre_iff] at hu
  obtain ⟨hh, _, hch, hlen, _⟩ := hu
  cases s with
  | zero =>
    unfold prd; simp only [↓reduceIte, vtx_zero_of_head x hh]; exact hax
  | succ s' =>
    rw [prd_succ_eq_vtx a₀ x u (by omega)]
    unfold vtx
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.isChain_iff_getElem.1 hch s' (by omega)

lemma rtPre_zero {a₀ x : V} (hax : G.Adj a₀ x) : rtPre G a₀ x 0 = {[x]} := by
  ext u
  rw [mem_rtPre_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hh, _, _, hlen, _⟩
    cases u with
    | nil => simp at hlen
    | cons a r =>
      cases r with
      | nil => simp at hh; subst hh; rfl
      | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨rfl, List.nodup_singleton x, List.isChain_singleton x, rfl,
      by simp [hax.ne]⟩

lemma kidsF_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {p z : V} (hpz : G.Adj p z) :
    (kidsF G p z).card ≤ d := by
  unfold kidsF
  have hmem : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).2 hpz.symm
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg z
  omega

lemma kidsF_card_eq_of_deg {d : ℕ} {p z : V} (hpz : G.Adj p z) (hdeg : G.degree z = d + 1) :
    (kidsF G p z).card = d := by
  unfold kidsF
  have hmem : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).2 hpz.symm
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

lemma rtPre_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V} (hax : G.Adj a₀ x)
    (t : ℕ) : (rtPre G a₀ x t).card ≤ d ^ t := by
  induction t with
  | zero => rw [rtPre_zero G hax]; simp
  | succ t ih =>
    have hsub : rtPre G a₀ x (t + 1) ⊆ (rtPre G a₀ x t).biUnion
        (fun u => (kidsF G (prd a₀ u t) (vtx x u t)).image (fun w => u ++ [w])) := by
      intro u' hu'
      have hu := rtPre_take G hu' (Nat.le_succ t)
      rw [mem_rtPre_iff] at hu'
      obtain ⟨hh', hnd', hch', hlen', ha0'⟩ := hu'
      set u := u'.take (t + 1)
      set w := u'[t + 1]'(by omega)
      have heq : u ++ [w] = u' := by
        have ht : u'.take (t + 1 + 1) = u' := List.take_of_length_le (by omega)
        rw [← ht, List.take_succ_eq_append_getElem (by omega)]
      have hw_adj : G.Adj (vtx x u t) w := by
        have hvt : vtx x u t = u'[t]'(by omega) := by
          unfold vtx; rw [List.getD_eq_getElem _ _ (by simp [u, hlen']), List.getElem_take]
        rw [hvt]
        exact List.isChain_iff_getElem.1 hch' t (by omega)
      have hw_ne_prd : w ≠ prd a₀ u t := by
        cases t with
        | zero =>
          unfold prd; simp only [↓reduceIte]
          intro hweq; apply ha0'
          rw [← hweq]; exact List.getElem_mem _
        | succ t' =>
          have hpr : prd a₀ u (t' + 1) = u'[t']'(by omega) := by
            unfold prd; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ (by simp [u, hlen']), List.getElem_take]
          rw [hpr]
          intro hweq
          have := nodup_getElem_eq hnd' (by omega : t' + 2 < u'.length) (by omega : t' < u'.length) hweq
          omega
      have hw_kid : w ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
        unfold kidsF
        exact Finset.mem_erase.2 ⟨hw_ne_prd, (G.mem_neighborFinset _ _).2 hw_adj⟩
      exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image.2 ⟨w, hw_kid, heq⟩⟩
    calc (rtPre G a₀ x (t + 1)).card
        ≤ ((rtPre G a₀ x t).biUnion
            (fun u => (kidsF G (prd a₀ u t) (vtx x u t)).image (fun w => u ++ [w]))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ rtPre G a₀ x t,
            ((kidsF G (prd a₀ u t) (vtx x u t)).image (fun w => u ++ [w])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ rtPre G a₀ x t, d :=
          Finset.sum_le_sum fun u hu => (Finset.card_image_le).trans
            (kidsF_card_le G hdeg (rtPre_adj_prd_vtx G hax hu le_rfl))
      _ = (rtPre G a₀ x t).card * d := by simp
      _ ≤ d ^ t * d := Nat.mul_le_mul_right d ih
      _ = d ^ (t + 1) := by rw [pow_succ]

lemma sum_rtPre_inv_pow_le_one {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} (hax : G.Adj a₀ x) (t : ℕ) :
    ∑ _u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t ≤ 1 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hd_pos1 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ t := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_one hd_pos]
  exact_mod_cast rtPre_card_le G hdeg hax t

/-! ### Prefix-invariance of batch predicates and reference messages -/

section prefix_inv

variable {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}

lemma retInt_take (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (a₀ x : V) (u : List V) {k m : ℕ} (hk : k < nBat R θ) (hm : (batAt R θ k).start ≤ m) :
    retInt G R θ a₀ x (u.take (m + 1)) k = retInt G R θ a₀ x u k := by
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  have hk'_lt : k' < k := Finset.mem_range.1 hk'
  have hend : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start :=
    batAt_end_le_start hc0 hR hθ hk'_lt hk
  rw [prd_take a₀ u (by omega), vtx_take x u (by omega),
    prd_take a₀ u (by omega), vtx_take x u (by omega)]

lemma bInt_take (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (a₀ x : V) (u : List V) {k m : ℕ} (hk : k < nBat R θ) (hm : (batAt R θ k).start ≤ m) :
    bInt G R θ a₀ x (u.take (m + 1)) k = bInt G R θ a₀ x u k := by
  unfold bInt
  rw [retInt_take G hc0 hR hθ a₀ x u hk hm,
    prd_take a₀ u (by omega), vtx_take x u (by omega)]

lemma chkPre_take (O : Finset V) (u : List V) {t m : ℕ} (h : t ≤ m) :
    chkPre O (u.take (m + 1)) t ↔ chkPre O u t := by
  unfold chkPre
  rw [List.take_take, Nat.min_eq_left (by omega)]

lemma chkAt_take (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (u : List V) {k m : ℕ}
    (hk : k < nBat R θ) (hm : (batAt R θ k).start ≤ m) :
    chkAt G d c0 W O R θ a₀ x (u.take (m + 1)) k ↔ chkAt G d c0 W O R θ a₀ x u k := by
  unfold chkAt
  rw [chkPre_take O u hm, prd_take a₀ u (by omega), vtx_take x u (by omega),
    retInt_take G hc0 hR hθ a₀ x u hk hm]

lemma liveAt_take (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (u : List V) {k m : ℕ}
    (hk : k < nBat R θ) (hm : (batAt R θ k).start ≤ m) :
    liveAt G d c0 W O R θ a₀ x (u.take (m + 1)) k ↔ liveAt G d c0 W O R θ a₀ x u k := by
  unfold liveAt
  refine forall_congr' fun k' => forall_congr' fun hk' => ?_
  have hle : (batAt R θ k').start ≤ (batAt R θ k).start :=
    batChain_get_start_mono (batChain_batches hc0 hR hθ) _ hk' hk
  exact chkAt_take G hc0 hR hθ W O a₀ x u (by omega) (by omega)

lemma stepF_take (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (lam : V → ℝ) (a₀ x : V) (u : List V) {s m : ℕ} (hs : s < m) (hst : s < totLen θ)
    (σ : V → Bool) :
    stepF G d lam R θ a₀ x (u.take (m + 1)) s σ = stepF G d lam R θ a₀ x u s σ := by
  obtain ⟨hk, hstart, _⟩ := batOf_mem hc0 hR hθ hst
  unfold stepF
  rw [bInt_take G hc0 hR hθ a₀ x u hk (by omega),
    prd_take a₀ u (by omega), vtx_take x u (by omega), vtx_take x u (by omega)]

end prefix_inv

section ref_prefix_inv

variable {d K NB : ℕ} {R : ℕ} {θ : RPar K NB}

lemma gRef_take (x : V) (u : List V) {s m : ℕ} (hs : s ≤ m) (w : V) (σ : V → Bool) :
    gRef d G R θ x (u.take (m + 1)) s w σ = gRef d G R θ x u s w σ := by
  unfold gRef
  rw [vtx_take x u (by omega)]

lemma aRef_take (a₀ x : V) (u : List V) (σ : V → Bool) {s m : ℕ} (hs : s ≤ m) :
    aRef d G R θ a₀ x (u.take (m + 1)) σ s = aRef d G R θ a₀ x u σ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold aRef
    rw [ih (by omega), prd_take a₀ u (by omega), vtx_take x u (by omega),
      vtx_take x u (by omega)]
    have hcongr : prodOne ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)))
          (fun w => gRef d G R θ x (u.take (m + 1)) s w σ) =
        prodOne ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)))
          (fun w => gRef d G R θ x u s w σ) := by
      unfold prodOne
      exact Finset.prod_congr rfl fun w _ => by dsimp only; rw [gRef_take G x u (by omega)]
    rw [hcongr]

lemma bRef_take (a₀ x : V) (u : List V) {s m : ℕ} (hs : s ≤ m) (σ : V → Bool) :
    bRef d G R θ a₀ x (u.take (m + 1)) s σ = bRef d G R θ a₀ x u s σ := by
  unfold bRef
  rw [prd_take a₀ u (by omega), vtx_take x u (by omega)]
  have hcongr : prodOne (kidsF G (prd a₀ u s) (vtx x u s))
        (fun w => gRef d G R θ x (u.take (m + 1)) s w σ) =
      prodOne (kidsF G (prd a₀ u s) (vtx x u s))
        (fun w => gRef d G R θ x u s w σ) := by
    unfold prodOne
    exact Finset.prod_congr rfl fun w _ => by dsimp only; rw [gRef_take G x u hs]
  rw [hcongr]

lemma T0Ref_take (a₀ x : V) (u : List V) {s m : ℕ} (hs : s < m) (σ : V → Bool) :
    T0Ref d G R θ a₀ x (u.take (m + 1)) s σ = T0Ref d G R θ a₀ x u s σ := by
  unfold T0Ref
  rw [aRef_take G a₀ x u σ (by omega), prd_take a₀ u (by omega),
    vtx_take x u (by omega), vtx_take x u (by omega)]
  refine congrArg (fun a : ℝ => (1 + aRef d G R θ a₀ x u σ s) * a) ?_
  refine intervalIntegral.integral_congr fun t _ => Finset.prod_congr rfl fun w _ => ?_
  rw [gRef_take G x u (by omega)]

lemma cStep_take (h : ℝ) (a₀ x : V) (u : List V) {s m : ℕ} (hs : s ≤ m) (σ : V → Bool) :
    cStep d G h R θ a₀ x (u.take (m + 1)) s σ = cStep d G h R θ a₀ x u s σ := by
  unfold cStep
  rw [bRef_take G a₀ x u hs σ, prd_take a₀ u (by omega), vtx_take x u (by omega)]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by rw [gRef_take G x u hs]

end ref_prefix_inv

/-! ### `chkFwd` tree geometry: `retInt`, `kidsF.card = d`, and forward extension -/

lemma subpath_mem_fwdPaths {a₀ x : V} (hax : G.Adj a₀ x) {t s₁ s₂ : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (h12 : s₁ ≤ s₂) (h2t : s₂ ≤ t) :
    prd a₀ u s₁ :: (u.take (s₂ + 1)).drop s₁ ∈
      SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (s₂ - s₁) ∧
      (prd a₀ u s₁ :: (u.take (s₂ + 1)).drop s₁).getLastD (prd a₀ u s₁) = vtx x u s₂ := by
  rw [mem_rtPre_iff] at hu
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := hu
  set seg := (u.take (s₂ + 1)).drop s₁
  have hseg_len : seg.length = s₂ + 1 - s₁ := by
    simp [seg, List.length_drop, List.length_take]; omega
  have hseg_get : ∀ i (hi : i < seg.length), seg[i] = u[s₁ + i]'(by omega) := by
    intro i hi
    simp [seg, List.getElem_drop, List.getElem_take]
  have hseg_head : seg[0]'(by omega) = vtx x u s₁ := by
    rw [hseg_get 0 (by omega)]
    unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]
    simp
  have hseg_last : seg[seg.length - 1]'(by omega) = vtx x u s₂ := by
    rw [hseg_get (seg.length - 1) (by omega)]
    unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have hprd_not_mem : prd a₀ u s₁ ∉ seg := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    rw [hseg_get i hi] at heq
    cases s₁ with
    | zero =>
      unfold prd at heq; simp only [↓reduceIte] at heq
      exact ha0 (heq ▸ List.getElem_mem _)
    | succ s₁' =>
      have hpr : prd a₀ u (s₁' + 1) = u[s₁']'(by omega) := by
        unfold prd; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ (by omega)]
      rw [hpr] at heq
      have := nodup_getElem_eq hnd (by omega : s₁' + 1 + i < u.length) (by omega : s₁' < u.length) heq
      omega
  have hseg_nd : seg.Nodup := (hnd.take).drop
  have hseg_ch : seg.IsChain G.Adj := (hch.take _).drop _
  have hadj0 : G.Adj (prd a₀ u s₁) (vtx x u s₁) :=
    rtPre_adj_prd_vtx G hax ((mem_rtPre_iff G a₀ x t u).2 ⟨hh, hnd, hch, hlen, ha0⟩) (by omega)
  have hch_full : (prd a₀ u s₁ :: seg).IsChain G.Adj := by
    cases hseg_eq : seg with
    | nil => simp [hseg_eq] at hseg_len; omega
    | cons a rest =>
      rw [List.isChain_cons_cons]
      have ha : a = vtx x u s₁ := by
        have := hseg_head; simp only [hseg_eq, List.getElem_cons_zero] at this; exact this
      exact ⟨ha ▸ hadj0, hseg_eq ▸ hseg_ch⟩
  have hmem_fwd : prd a₀ u s₁ :: seg ∈
      SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (s₂ - s₁) := by
    unfold SCLarge.fwdPaths
    rw [Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨rfl, List.nodup_cons.2 ⟨hprd_not_mem, hseg_nd⟩, hch_full⟩,
      by simp [hseg_len]; omega, ?_⟩
    cases hseg_eq : seg with
    | nil => simp [hseg_eq] at hseg_len; omega
    | cons a rest =>
      have ha : a = vtx x u s₁ := by
        have := hseg_head; simp only [hseg_eq, List.getElem_cons_zero] at this; exact this
      simp [ha]
  have hlast_eq : (prd a₀ u s₁ :: seg).getLastD (prd a₀ u s₁) = vtx x u s₂ := by
    have hne : seg ≠ [] := by intro h; simp [h] at hseg_len; omega
    rw [list_getLastD_eq_getLast (List.cons_ne_nil _ _), List.getLast_cons hne,
      List.getLast_eq_getElem, hseg_last]
  exact ⟨hmem_fwd, hlast_eq⟩

lemma fwdPath_append_mem {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw_adj : G.Adj (q.getLastD p) w) (hw_not : w ∉ q) :
    q ++ [w] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  unfold SCLarge.fwdPaths at hq ⊢
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq ⊢
  obtain ⟨⟨hh, hnd, hch⟩, hlen, h1⟩ := hq
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hlen], ?_⟩
  · cases q with
    | nil => simp at hh
    | cons a r => simpa using hh
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton w, fun x hx y hy hxy =>
      hw_not (by rw [List.mem_singleton.1 hy] at hxy; rwa [← hxy])⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton w, fun x hx y hy => ?_⟩
    rw [Option.mem_def] at hx hy
    rw [List.head?_singleton, Option.some.injEq] at hy
    subst hy
    have hxq : x = q.getLastD p := by
      have hne : q ≠ [] := by intro h0; subst h0; simp at hlen
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hx
      rw [← hx, list_getLastD_eq_getLast hne]
    rwa [hxq]
  · rw [List.getElem?_append_left (by omega)]
    exact h1

lemma fwdPath_take_append_mem {p v : V} {j i : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hi1 : 1 ≤ i) (hij : i < j + 1)
    {y : V} (hy_adj : G.Adj (q[i]'(by
      unfold SCLarge.fwdPaths at hq; rw [Finset.mem_filter] at hq; omega)) y)
    (hy_not : y ∉ q.take (i + 1)) :
    q.take (i + 1) ++ [y] ∈ SCLarge.fwdPaths G p v i := by
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨hh, hnd, hch⟩, hlen, h1⟩ := hq
  have htake : q.take (i + 1) ∈ SCLarge.fwdPaths G p v (i - 1) := by
    unfold SCLarge.fwdPaths
    rw [Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨?_, hnd.take, hch.take _⟩, by rw [List.length_take]; omega, ?_⟩
    · cases q with
      | nil => simp at hh
      | cons a r => simp [List.take_succ_cons] at hh ⊢; exact hh
    · rw [List.getElem?_take_of_lt (by omega)]; exact h1
  have hlast : (q.take (i + 1)).getLastD p = q[i]'(by omega) := by
    rw [list_getLastD_eq_getElem _ _ (by rw [List.length_take]; omega)]
    simp only [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length),
      Nat.add_sub_cancel, List.getElem_take]
  have hmem := fwdPath_append_mem G htake (hlast.symm ▸ hy_adj) hy_not
  rwa [Nat.sub_add_cancel hi1] at hmem

/-- Strong induction: every earlier route vertex lies in `retInt k`. -/
lemma vtx_mem_retInt_of_liveAt {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) {t : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) :
    ∀ k < nBat R θ, (batAt R θ k).start ≤ t → liveAt G d c0 W O R θ a₀ x u k →
      ∀ r < (batAt R θ k).start, vtx x u r ∈ retInt G R θ a₀ x u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hstart hlive r hr
    have hst_lt : r < totLen θ := by
      have := batAt_end_le_totLen hc0 hR hθ hk; omega
    obtain ⟨hk', hk'_lo, hk'_hi⟩ := batOf_mem hc0 hR hθ hst_lt
    set k' := batOf R θ r
    have hk'_lt_k : k' < k := by
      by_contra hge
      have hmono := batAt_start_mono hc0 hR hθ (by omega : k ≤ k') hk'
      omega
    have hk'_end_le : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start :=
      batAt_end_le_start hc0 hR hθ hk'_lt_k hk
    obtain ⟨hl1, hlR, hd2R, hd3R⟩ := batAt_props hc0 hR hθ hk'
    have hchk' := hlive k' (le_of_lt hk'_lt_k)
    have hfwd' := hchk'.2.2
    -- `vtx x u r ∈ retInt` via batch `k'`
    unfold retInt
    refine Finset.mem_biUnion.2 ⟨k', Finset.mem_range.2 hk'_lt_k, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
    · -- membership in first `fwdSet`
      unfold fwdSet
      have hsub := subpath_mem_fwdPaths G hax hu hk'_lo (by omega : r ≤ t)
      refine Finset.mem_biUnion.2 ⟨r - (batAt R θ k').start,
        Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨_, hsub.1, hsub.2⟩⟩
    · -- non-membership in second `fwdSet`
      intro hmem2
      unfold fwdSet at hmem2
      rcases Finset.mem_biUnion.1 hmem2 with ⟨j₂, hj₂_mem, hq2_img⟩
      have hj₂ : j₂ < (batAt R θ k').dep - (batAt R θ k').len := Finset.mem_range.1 hj₂_mem
      rcases Finset.mem_image.1 hq2_img with ⟨q₂, hq₂, hq₂_last⟩
      set s₁ := (batAt R θ k').start
      set e₁ := s₁ + (batAt R θ k').len
      have hspine := subpath_mem_fwdPaths G hax hu (by omega : s₁ ≤ e₁) (by omega : e₁ ≤ t)
      set spine := prd a₀ u s₁ :: (u.take (e₁ + 1)).drop s₁
      have hspine_fwd : spine ∈ SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (batAt R θ k').len := by
        simpa [spine, e₁] using hspine.1
      have hspine_len : spine.length = (batAt R θ k').len + 2 := by
        unfold SCLarge.fwdPaths at hspine_fwd; rw [Finset.mem_filter] at hspine_fwd
        exact hspine_fwd.2.1
      have hq2_props := (Finset.mem_filter.1 hq₂)
      have hq2_pfrom := Walks.mem_pfrom.1 hq2_props.1
      have hq2_len : q₂.length = j₂ + 2 := hq2_props.2.1
      have hq2_1 : q₂[1]? = some (vtx x u e₁) := hq2_props.2.2
      have hq2_0 : q₂[0]'(by omega) = prd a₀ u e₁ := by
        have hh := hq2_pfrom.1
        cases q₂ with
        | nil => simp at hh
        | cons a rest => simp at hh; exact hh
      have hq2_1' : q₂[1]'(by omega) = vtx x u e₁ := by
        have := hq2_1
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        exact this
      -- `vtx x u r ∈ spine`
      have hvr_mem_spine : vtx x u r ∈ spine := by
        refine List.mem_cons_of_mem _ ?_
        have hr_in : r - s₁ < ((u.take (e₁ + 1)).drop s₁).length := by
          have hulen := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1
          simp [List.length_drop, List.length_take]; omega
        have hget : ((u.take (e₁ + 1)).drop s₁)[r - s₁]'hr_in = vtx x u r := by
          have hulen := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1
          simp only [List.getElem_drop, List.getElem_take]
          unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]
          congr 1; omega
        rw [← hget]
        exact List.getElem_mem _
      -- `vtx x u r ≠ vtx x u e₁`, so `j₂ ≥ 1` and `q₂[j₂ + 1] ∈ spine`
      have hvr_ne_ve : vtx x u r ≠ vtx x u e₁ := by
        have hprops := (mem_rtPre_iff G a₀ x t u).1 hu
        have hulen := hprops.2.2.2.1
        unfold vtx
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        intro heq
        have := nodup_getElem_eq hprops.2.1 (by omega : r < u.length) (by omega : e₁ < u.length) heq
        omega
      have hq2_last_eq : q₂[j₂ + 1]'(by omega) = vtx x u r := by
        rw [← hq₂_last, list_getLastD_eq_getElem _ _ (by omega)]
        congr 1; omega
      have hj2_pos : 1 ≤ j₂ := by
        by_contra h0
        have hj0 : j₂ = 0 := by omega
        have : q₂[1]'(by omega) = vtx x u r := by simpa [hj0] using hq2_last_eq
        exact hvr_ne_ve (this.symm.trans hq2_1')
      -- Let `t_hit` be the least index `≥ 2` in `q₂` with `q₂[t_hit] ∈ spine`
      have hex_hit : ∃ idx, 2 ≤ idx ∧ ∃ hidx : idx < q₂.length, q₂[idx]'hidx ∈ spine :=
        ⟨j₂ + 1, by omega, by omega, hq2_last_eq ▸ hvr_mem_spine⟩
      classical
      let P : ℕ → Prop := fun idx => 2 ≤ idx ∧ ∃ hidx : idx < q₂.length, q₂[idx]'hidx ∈ spine
      have hP_ex : ∃ idx, P idx := hex_hit
      set t_hit := Nat.find hP_ex
      have ht_spec : P t_hit := Nat.find_spec hP_ex
      have ht_min : ∀ idx < t_hit, ¬ P idx := fun idx hlt => Nat.find_min hP_ex hlt
      have ht_le_j2 : t_hit ≤ j₂ + 1 :=
        Nat.find_min' hP_ex ⟨by omega, by omega, hq2_last_eq ▸ hvr_mem_spine⟩
      obtain ⟨ht2, ht_lt, ht_mem⟩ := ht_spec
      -- Build `q_concat := spine ++ (q₂.drop 2).take (t_hit - 2)`
      have hconcat : ∀ m (hm : m ≤ t_hit - 2),
          spine ++ (q₂.drop 2).take m ∈
            SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) ((batAt R θ k').len + m) ∧
          (spine ++ (q₂.drop 2).take m).getLastD (prd a₀ u s₁) =
            q₂[m + 1]'(by omega) := by
        intro m hm
        induction m with
        | zero =>
          simp only [List.take_zero, List.append_nil, add_zero]
          refine ⟨hspine_fwd, ?_⟩
          rw [hspine.2, hq2_1']
        | succ m ih_m =>
          obtain ⟨hprev_fwd, hprev_last⟩ := ih_m (by omega)
          have htake_succ : (q₂.drop 2).take (m + 1) =
              (q₂.drop 2).take m ++ [q₂[m + 2]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega)]
            simp only [List.getElem_drop, Nat.add_comm]
          rw [htake_succ, ← List.append_assoc]
          have hadj : G.Adj ((spine ++ (q₂.drop 2).take m).getLastD (prd a₀ u s₁))
              (q₂[m + 2]'(by omega)) := by
            rw [hprev_last]
            exact List.isChain_iff_getElem.1 hq2_pfrom.2.2 (m + 1) (by omega)
          have hnot_mem : q₂[m + 2]'(by omega) ∉ spine ++ (q₂.drop 2).take m := by
            rw [List.mem_append, not_or]
            constructor
            · intro hmem_sp
              exact ht_min (m + 2) (by omega) ⟨by omega, by omega, hmem_sp⟩
            · intro hmem_tk
              obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem_tk
              simp only [List.length_take, List.length_drop, List.getElem_take,
                List.getElem_drop] at hidx heq
              have := nodup_getElem_eq hq2_pfrom.2.1 (by omega : 2 + idx < q₂.length)
                (by omega : m + 2 < q₂.length) heq
              omega
          refine ⟨?_, ?_⟩
          · have := fwdPath_append_mem G hprev_fwd hadj hnot_mem
            simpa [Nat.add_assoc] using this
          · exact list_getLastD_append_singleton _ _ _
      obtain ⟨hcat_fwd, hcat_last⟩ := hconcat (t_hit - 2) le_rfl
      set q_cat := spine ++ (q₂.drop 2).take (t_hit - 2)
      have hcat_dep : (batAt R θ k').len + (t_hit - 2) ≤ 3 * R := by omega
      have hcat_dep_pos : 1 ≤ (batAt R θ k').len + (t_hit - 2) := by omega
      -- Locate `q₂[t_hit]` inside `spine`
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem ht_mem
      have hy_adj_hit : G.Adj (spine[i]'hi_lt) (q_cat.getLastD (prd a₀ u s₁)) := by
        rw [hi_eq, hcat_last]
        have hch_hit := List.isChain_iff_getElem.1 hq2_pfrom.2.2 (t_hit - 1) (by omega)
        have heq1 : t_hit - 2 + 1 = t_hit - 1 := by omega
        have heq2 : t_hit - 1 + 1 = t_hit := by omega
        simpa [heq1, heq2] using hch_hit.symm
      cases i with
      | zero =>
        -- `spine[0] = prd a₀ u s₁ ∈ insert a₀ (retInt k')`, contradicting `chkFwd` clause 3!
        have hsp0 : spine[0]'hi_lt = prd a₀ u s₁ := rfl
        have hprd_in : prd a₀ u s₁ ∈ insert a₀ (retInt G R θ a₀ x u k') := by
          by_cases hs0 : s₁ = 0
          · unfold prd; simp [hs0]
          · have hpr_eq : prd a₀ u s₁ = vtx x u (s₁ - 1) := by
              have := prd_succ_eq_vtx a₀ x u (s := s₁ - 1)
                (by have := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1; omega)
              rwa [Nat.sub_add_cancel (by omega)] at this
            rw [hpr_eq]
            refine Finset.mem_insert_of_mem ?_
            exact ih k' hk'_lt_k hk' (by omega) (fun j hj => hlive j (by omega)) (s₁ - 1) (by omega)
        have hno_adj := (hfwd'.2.2 _ hcat_dep_pos hcat_dep q_cat hcat_fwd).2.2 _ hprd_in
        rw [hsp0] at hy_adj_hit
        exact hno_adj hy_adj_hit.symm
      | succ i' =>
        -- `i = i' + 1 ≥ 1`; rule out `i = len + 1` (which is `q₂[1]`)
        have hi_lt_last : i' + 1 < (batAt R θ k').len + 1 := by
          by_contra hge
          have heq_last : i' + 1 = (batAt R θ k').len + 1 := by omega
          have hsp_last : spine[i' + 1]'hi_lt = vtx x u e₁ := by
            rw [← hspine.2, list_getLastD_eq_getElem _ _ (by omega)]
            congr 1; omega
          rw [hsp_last, ← hq2_1'] at hi_eq
          have := nodup_getElem_eq hq2_pfrom.2.1 (by omega : 1 < q₂.length) (by omega : t_hit < q₂.length) hi_eq
          omega
        -- Check `q_cat.getLastD ∉ spine.take (i' + 2)`
        set y := q_cat.getLastD (prd a₀ u s₁)
        have hy_not_in : y ∉ spine.take (i' + 2) := by
          by_cases ht_eq2 : t_hit = 2
          · have hy_eq : y = spine[(batAt R θ k').len + 1]'(by omega) := by
              simp only [y, hcat_last, ht_eq2]
              rw [hq2_1', ← hspine.2, list_getLastD_eq_getElem _ _ (by omega)]
              congr 1; omega
            intro hmem_tk
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem_tk
            simp only [List.length_take, List.getElem_take] at hidx heq
            rw [hy_eq] at heq
            have hsp_nd := (Walks.mem_pfrom.1 (Finset.mem_filter.1 hspine_fwd).1).2.1
            have := nodup_getElem_eq hsp_nd (by omega : idx < spine.length)
              (by omega : (batAt R θ k').len + 1 < spine.length) heq
            omega
          · intro hmem_tk
            have hmem_sp : y ∈ spine := List.mem_of_mem_take hmem_tk
            rw [hcat_last] at hmem_sp
            exact ht_min (t_hit - 2 + 1) (by omega) ⟨by omega, by omega, hmem_sp⟩
        have halt_fwd : spine.take (i' + 2) ++ [y] ∈
            SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (i' + 1) :=
          fwdPath_take_append_mem G hspine_fwd (by omega) (by omega) hy_adj_hit hy_not_in
        have halt_last : (spine.take (i' + 2) ++ [y]).getLastD (prd a₀ u s₁) = y :=
          list_getLastD_append_singleton _ _ _
        have huniq := hfwd'.2.1 (i' + 1) (by omega) ((batAt R θ k').len + (t_hit - 2)) hcat_dep
          (spine.take (i' + 2) ++ [y]) halt_fwd q_cat hcat_fwd halt_last
        have hlen_eq : (spine.take (i' + 2) ++ [y]).length = q_cat.length := congrArg List.length huniq
        simp only [List.length_append, List.length_take, List.length_singleton,
          List.length_drop, q_cat] at hlen_eq
        have ht_eq2 : t_hit = 2 := by omega
        have hi_eq_len : i' + 1 = (batAt R θ k').len := by omega
        -- Then `q₂[2] = spine[len] = prd a₀ u e₁ = q₂[0]`, contradicting `q₂.Nodup`!
        have hsp_prd : spine[i' + 1]'hi_lt = prd a₀ u e₁ := by
          have hulen := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1
          have hpr_eq : prd a₀ u e₁ = u[e₁ - 1]'(by omega) := by
            unfold prd
            have he1_pos : e₁ ≠ 0 := by omega
            simp only [he1_pos, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by omega)]
          rw [hpr_eq]
          simp only [spine, List.getElem_cons_succ, List.getElem_drop, List.getElem_take]
          congr 1; omega
        have hq2_eq : q₂[2]'(by omega) = q₂[0]'(by omega) := by
          rw [hq2_0, ← hsp_prd, hi_eq]
          congr 1; exact ht_eq2.symm
        have := nodup_getElem_eq hq2_pfrom.2.1 (by omega : 2 < q₂.length) (by omega : 0 < q₂.length) hq2_eq
        omega

lemma kidsF_card_eq_d_of_liveAt {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) {t s : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hst : s ≤ t) (hsN : s < totLen θ)
    (hlive : liveAt G d c0 W O R θ a₀ x u (batOf R θ s)) :
    (kidsF G (prd a₀ u s) (vtx x u s)).card = d := by
  obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hsN
  obtain ⟨_, hlR, _, _⟩ := batAt_props hc0 hR hθ hk
  have hsub := subpath_mem_fwdPaths G hax hu hk_lo hst
  have hdeg := (hlive (batOf R θ s) le_rfl).2.2.1 (s - (batAt R θ (batOf R θ s)).start)
    (by omega) _ hsub.1
  rw [hsub.2] at hdeg
  exact kidsF_card_eq_of_deg G (rtPre_adj_prd_vtx G hax hu hst) hdeg

lemma append_kid_mem_rtPre_of_liveAt {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) {s : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x s) (hsN : s < totLen θ)
    (hlive : liveAt G d c0 W O R θ a₀ x u (batOf R θ s))
    {w : V} (hw : w ∈ kidsF G (prd a₀ u s) (vtx x u s)) :
    u ++ [w] ∈ rtPre G a₀ x (s + 1) := by
  obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hsN
  set k := batOf R θ s
  set s₁ := (batAt R θ k).start
  obtain ⟨_, hlR, _, _⟩ := batAt_props hc0 hR hθ hk
  have hfwd := (hlive k le_rfl).2.2
  have hsub := subpath_mem_fwdPaths G hax hu hk_lo le_rfl
  set qs := prd a₀ u s₁ :: (u.take (s + 1)).drop s₁
  have hqs_fwd : qs ∈ SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (s - s₁) := hsub.1
  have hqs_last : qs.getLastD (prd a₀ u s₁) = vtx x u s := hsub.2
  have hqs_len : qs.length = (s - s₁) + 2 := (Finset.mem_filter.1 hqs_fwd).2.1
  have hprops := (mem_rtPre_iff G a₀ x s u).1 hu
  have hw_ne_prd : w ≠ prd a₀ u s := (Finset.mem_erase.1 hw).1
  have hw_adj : G.Adj (vtx x u s) w := (G.mem_neighborFinset _ _).1 (Finset.mem_erase.1 hw).2
  -- First show `w ∉ qs`
  have hw_not_qs : w ∉ qs := by
    intro hmem
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem
    have hi_ne_last : i ≠ s - s₁ + 1 := by
      intro hlast
      have : qs[i]'hi_lt = vtx x u s := by
        rw [← hqs_last, list_getLastD_eq_getElem _ _ (by omega)]; congr 1; omega
      rw [this] at hi_eq
      exact hw_adj.ne hi_eq
    have hi_ne_prev : i ≠ s - s₁ := by
      intro hprev
      have : qs[i]'hi_lt = prd a₀ u s := by
        cases i with
        | zero =>
          have hs1 : s = s₁ := by omega
          simp [qs, hs1]
        | succ i' =>
          have hulen := hprops.2.2.2.1
          have hpr : prd a₀ u s = u[s - 1]'(by omega) := by
            unfold prd; have : s ≠ 0 := by omega
            simp only [this, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by omega)]
          rw [hpr]
          simp only [qs, List.getElem_cons_succ, List.getElem_drop, List.getElem_take]
          congr 1; omega
      rw [this] at hi_eq
      exact hw_ne_prd hi_eq.symm
    cases i with
    | zero =>
      -- `s - s₁ ≥ 1`, and `qs[0] = prd a₀ u s₁ ∈ insert a₀ (retInt k)`, contradicting `chkFwd` clause 3
      have hsp0 : qs[0]'hi_lt = prd a₀ u s₁ := rfl
      have hprd_in : prd a₀ u s₁ ∈ insert a₀ (retInt G R θ a₀ x u k) := by
        by_cases hs0 : s₁ = 0
        · unfold prd; simp [hs0]
        · have hpr_eq : prd a₀ u s₁ = vtx x u (s₁ - 1) := by
            have := prd_succ_eq_vtx a₀ x u (s := s₁ - 1) (by omega)
            rwa [Nat.sub_add_cancel (by omega)] at this
          rw [hpr_eq]
          exact Finset.mem_insert_of_mem
            (vtx_mem_retInt_of_liveAt G hc0 hR hθ hax hu k hk hk_lo hlive (s₁ - 1) (by omega))
      have hno_adj := (hfwd.2.2 (s - s₁) (by omega) (by omega) qs hqs_fwd).2.2 _ hprd_in
      rw [hqs_last] at hno_adj
      rw [hsp0] at hi_eq
      exact hno_adj (hi_eq ▸ hw_adj)
    | succ i' =>
      -- `1 ≤ i' + 1 < s - s₁`: `qs.take (i' + 2) ++ [vtx x u s]` gives a shorter path to `vtx x u s`
      have hvs_not : vtx x u s ∉ qs.take (i' + 2) := by
        intro hmem_tk
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem_tk
        simp only [List.length_take, List.getElem_take] at hidx heq
        have hvs_eq : vtx x u s = qs[s - s₁ + 1]'(by omega) := by
          rw [← hqs_last, list_getLastD_eq_getElem _ _ (by omega)]; congr 1; omega
        rw [hvs_eq] at heq
        have hqs_nd := (Walks.mem_pfrom.1 (Finset.mem_filter.1 hqs_fwd).1).2.1
        have := nodup_getElem_eq hqs_nd (by omega : idx < qs.length)
          (by omega : s - s₁ + 1 < qs.length) heq
        omega
      have halt := fwdPath_take_append_mem G hqs_fwd (by omega) (by omega) (hi_eq.symm ▸ hw_adj.symm)
        hvs_not
      have halt_last : (qs.take (i' + 2) ++ [vtx x u s]).getLastD (prd a₀ u s₁) = vtx x u s :=
        list_getLastD_append_singleton _ _ _
      have huniq := hfwd.2.1 (i' + 1) (by omega) (s - s₁) (by omega)
        (qs.take (i' + 2) ++ [vtx x u s]) halt qs hqs_fwd (halt_last.trans hqs_last.symm)
      have hlen_eq : (qs.take (i' + 2) ++ [vtx x u s]).length = qs.length :=
        congrArg List.length huniq
      simp only [List.length_append, List.length_take, List.length_singleton] at hlen_eq
      omega
  -- Therefore `qs ++ [w] ∈ fwdPaths ... (s - s₁ + 1)`, so `w ∉ insert a₀ (retInt k)`
  have hqs1_fwd : qs ++ [w] ∈ SCLarge.fwdPaths G (prd a₀ u s₁) (vtx x u s₁) (s - s₁ + 1) :=
    fwdPath_append_mem G hqs_fwd (hqs_last.symm ▸ hw_adj) hw_not_qs
  have hw_not_inc : w ∉ insert a₀ (retInt G R θ a₀ x u k) := by
    have h := (hfwd.2.2 (s - s₁ + 1) (by omega) (by omega) (qs ++ [w]) hqs1_fwd).2.1
    rwa [list_getLastD_append_singleton] at h
  have hw_ne_a0 : w ≠ a₀ := fun h => hw_not_inc (h.symm ▸ Finset.mem_insert_self a₀ _)
  have hw_not_ret : w ∉ retInt G R θ a₀ x u k :=
    fun h => hw_not_inc (Finset.mem_insert_of_mem h)
  -- Hence `w ∉ u`
  have hw_not_u : w ∉ u := by
    intro hmem_u
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem_u
    have hvr : vtx x u r = w := by
      unfold vtx; rw [List.getD_eq_getElem _ _ hr_lt]; exact hr_eq
    by_cases hrs1 : r < s₁
    · exact hw_not_ret (hvr ▸ vtx_mem_retInt_of_liveAt G hc0 hR hθ hax hu k hk hk_lo hlive r hrs1)
    · apply hw_not_qs
      refine List.mem_cons_of_mem _ ?_
      have hulen := hprops.2.2.2.1
      have hr_in : r - s₁ < ((u.take (s + 1)).drop s₁).length := by
        simp [List.length_drop, List.length_take]; omega
      have hget : ((u.take (s + 1)).drop s₁)[r - s₁]'hr_in = w := by
        simp only [List.getElem_drop, List.getElem_take, ← hr_eq]
        congr 1; omega
      rw [← hget]
      exact List.getElem_mem _
  -- Assemble `u ++ [w] ∈ rtPre G a₀ x (s + 1)`
  rw [mem_rtPre_iff]
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := hprops
  refine ⟨?_, ?_, ?_, by simp [hlen], ?_⟩
  · cases u with
    | nil => simp at hh
    | cons a r => simpa using hh
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton w, fun y hy z hz hyz =>
      hw_not_u (by rw [List.mem_singleton.1 hz] at hyz; rwa [← hyz])⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton w, fun y hy z hz => ?_⟩
    rw [Option.mem_def] at hy hz
    rw [List.head?_singleton, Option.some.injEq] at hz
    subst hz
    have hy_eq : y = vtx x u s := by
      have hne : u ≠ [] := by intro h0; subst h0; simp at hlen
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hy
      rw [← hy, ← list_getLastD_eq_getLast hne x, list_getLastD_eq_getElem _ _ (by omega)]
      unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
    rwa [hy_eq]
  · rw [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact ha0 h
    · exact hw_ne_a0 h.symm

lemma gRef_eq_bRef_succ {d K : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) {t s : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hst : s + 1 ≤ t) (hsN : s + 1 < totLen θ)
    (hsame : batOf R θ (s + 1) = batOf R θ s)
    (hlive : liveAt G d c0 W O R θ a₀ x u (batOf R θ s)) (σ : V → Bool) :
    gRef d G R θ x u s (vtx x u (s + 1)) σ = bRef d G R θ a₀ x u (s + 1) σ := by
  obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ (by omega : s < totLen θ)
  obtain ⟨hk', hk'_lo, hk'_hi⟩ := batOf_mem hc0 hR hθ hsN
  rw [hsame] at hk'_lo hk'_hi
  obtain ⟨_, hlR, hd2R, _⟩ := batAt_props hc0 hR hθ hk
  have hulen := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1
  have hprd_eq : prd a₀ u (s + 1) = vtx x u s := prd_succ_eq_vtx a₀ x u (by omega)
  have hcard : (kidsF G (vtx x u s) (vtx x u (s + 1))).card = d := by
    rw [← hprd_eq]
    exact kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hu hst hsN (hsame ▸ hlive)
  set n := (batAt R θ (batOf R θ s)).dep - (s + 1 - (batAt R θ (batOf R θ s)).start) - 1
  have hdep_eq : (batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1 = n + 1 := by
    omega
  unfold gRef bRef
  rw [hdep_eq, hprd_eq, fwdOcc_succ_norm G hd σ n (vtx x u s) (vtx x u (s + 1)) hcard]
  have hprod_eq : prodOne (kidsF G (vtx x u s) (vtx x u (s + 1)))
        (fun w => ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ n (vtx x u (s + 1)) w) / (1 - (d : ℝ)⁻¹)) =
      prodOne (kidsF G (vtx x u s) (vtx x u (s + 1)))
        (fun w => gRef d G R θ x u (s + 1) w σ) := by
    unfold prodOne
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold gRef; simp only [hsame, n]
  rw [hprod_eq]

/-! ### Uniform kernel on `Fin d`, `walkV`, and `ex` ↔ `rtPre` bijection -/

def κUnif (d : ℕ) : List (Fin d) → Fin d → ℝ := fun _ _ => (d : ℝ)⁻¹

lemma κUnif_isKernel {d : ℕ} (hd : 1 ≤ d) :
    CriticalCounting.HardCore.Walk.Entropy.IsKernel (κUnif d) := by
  refine ⟨fun _ _ => by unfold κUnif; positivity, fun _ => ?_⟩
  unfold κUnif
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast (by omega : d ≠ 0)

lemma exW_κUnif {d : ℕ} (t : ℕ) (w : List (Fin d)) (u : Fin t → Fin d) :
    SCProb.exW (κUnif d) t w u = ((d : ℝ)⁻¹) ^ t := by
  induction t generalizing w with
  | zero => simp [SCProb.exW]
  | succ t ih => simp [SCProb.exW, κUnif, ih, pow_succ']

lemma ex_κUnif_eq_sum {d : ℕ} (t : ℕ) (F : List (Fin d) → ℝ) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) t [] F =
      ((d : ℝ)⁻¹) ^ t * ∑ u : Fin t → Fin d, F (List.ofFn u) := by
  rw [SCProb.ex_eq_sum]
  simp_rw [exW_κUnif, List.nil_append]
  rw [Finset.mul_sum]

/-- Bijection `Fin d ≃ kidsF G p z` when `(kidsF G p z).card = d`. -/
def childEquiv (d : ℕ) (p z : V) (h : (kidsF G p z).card = d) : Fin d ≃ kidsF G p z :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h)).symm

def nextKid (d : ℕ) (x p z : V) (i : Fin d) : V :=
  if h : (kidsF G p z).card = d then (childEquiv G d p z h i).1 else x

lemma nextKid_eq {d : ℕ} (x p z : V) (h : (kidsF G p z).card = d) (i : Fin d) :
    nextKid G d x p z i = (childEquiv G d p z h i).1 := by
  unfold nextKid; rw [dif_pos h]

def walkVRev (d : ℕ) (a₀ x : V) : List (Fin d) → List V
  | [] => [x]
  | i :: r =>
      let u := walkVRev d a₀ x r
      u ++ [nextKid G d x (prd a₀ u r.length) (vtx x u r.length) i]

def walkV (d : ℕ) (a₀ x : V) (w : List (Fin d)) : List V := walkVRev G d a₀ x w.reverse

@[simp] lemma walkV_nil (d : ℕ) (a₀ x : V) : walkV G d a₀ x [] = [x] := rfl

lemma walkV_concat (d : ℕ) (a₀ x : V) (w : List (Fin d)) (i : Fin d) :
    walkV G d a₀ x (w ++ [i]) =
      walkV G d a₀ x w ++
        [nextKid G d x (prd a₀ (walkV G d a₀ x w) w.length)
          (vtx x (walkV G d a₀ x w) w.length) i] := by
  unfold walkV
  simp [walkVRev]

@[simp] lemma walkV_length (d : ℕ) (a₀ x : V) (w : List (Fin d)) :
    (walkV G d a₀ x w).length = w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    rw [walkV_concat]; simp [ih]

lemma walkV_take (d : ℕ) (a₀ x : V) (w : List (Fin d)) {m : ℕ} (hm : m ≤ w.length) :
    (walkV G d a₀ x w).take (m + 1) = walkV G d a₀ x (w.take m) := by
  induction w using List.reverseRecOn with
  | nil =>
    have : m = 0 := by simpa using hm
    subst this; simp
  | append_singleton w i ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp only [List.length_append, List.length_singleton]
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
    · simp only [List.length_append, List.length_singleton] at hlt
      have hm' : m ≤ w.length := by omega
      rw [walkV_concat, List.take_append_of_le_length hm',
        List.take_append_of_le_length (by rw [walkV_length]; omega), ih hm']

lemma walkV_append_take (d : ℕ) (a₀ x : V) (w w' : List (Fin d)) :
    (walkV G d a₀ x (w ++ w')).take (w.length + 1) = walkV G d a₀ x w := by
  rw [walkV_take G d a₀ x (w ++ w') (by simp), List.take_left]

/-- All batches strictly starting before `w.length` pass `chkAt` along `walkV w`. -/
def liveUpToW (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ}
    (θ : RPar K NB) (a₀ x : V) (w : List (Fin d)) : Prop :=
  ∀ k < nBat R θ, (batAt R θ k).start < w.length →
    chkAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) k

lemma liveUpToW_prefix {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {w : List (Fin d)} {m : ℕ} (hm : m ≤ w.length)
    (h : liveUpToW G d c0 W O R θ a₀ x w) :
    liveUpToW G d c0 W O R θ a₀ x (w.take m) := by
  intro k hk hst
  have hst' : (batAt R θ k).start < m := by rw [List.length_take] at hst; omega
  rw [← walkV_take G d a₀ x w hm]
  exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x w) hk (by omega)).2
    (h k hk (by omega))

lemma walkV_mem_rtPre_of_liveUpToW {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x)
    {w : List (Fin d)} (hwN : w.length ≤ totLen θ)
    (hlive : liveUpToW G d c0 W O R θ a₀ x w) :
    walkV G d a₀ x w ∈ rtPre G a₀ x w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [walkV_nil, rtPre_zero G hax]
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton] at hwN ⊢
    have hpre : liveUpToW G d c0 W O R θ a₀ x w := by
      have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := w ++ [i]) (m := w.length) (by simp) hlive
      simpa using this
    have hu : walkV G d a₀ x w ∈ rtPre G a₀ x w.length := ih (by omega) hpre
    obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ (by omega : w.length < totLen θ)
    have hlive_k : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ w.length) := by
      intro k' hk'
      have hst_le := batAt_start_mono hc0 hR hθ hk' hk
      have h1 := hlive k' (by omega) (by simp; omega)
      rw [← walkV_append_take G d a₀ x w [i]]
      exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x (w ++ [i])) (by omega)
        (by omega)).2 h1
    have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hu le_rfl (by omega) hlive_k
    rw [walkV_concat, nextKid_eq G x _ _ hcard i]
    exact append_kid_mem_rtPre_of_liveAt G hc0 hR hθ hax hu (by omega) hlive_k
      (childEquiv G d _ _ hcard i).2

lemma liveUpToW_totLen_iff {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {w : List (Fin d)} (hw : w.length = totLen θ) :
    liveUpToW G d c0 W O R θ a₀ x w ↔ okBef G d c0 W O R θ a₀ x (walkV G d a₀ x w) (nBat R θ) := by
  unfold liveUpToW okBef
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hlt : (batAt R θ k).start < w.length := by
    have h1 := batAt_end_le_totLen hc0 hR hθ hk
    have h2 := (batAt_props hc0 hR hθ hk).1
    omega
  simp [hlt]

lemma liveUpToW_batEnd_iff {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {k : ℕ} (hk : k < nBat R θ) {w : List (Fin d)}
    (hw : w.length = (batAt R θ k).start + (batAt R θ k).len) :
    liveUpToW G d c0 W O R θ a₀ x w ↔ liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) k := by
  unfold liveUpToW liveAt
  constructor
  · intro h k' hk'
    have hst : (batAt R θ k').start < w.length := by
      have h1 := batAt_start_mono hc0 hR hθ hk' hk
      have h2 := (batAt_props hc0 hR hθ hk).1
      omega
    exact h k' (by omega) hst
  · intro h k' hk' hst
    have hle : k' ≤ k := by
      by_contra hgt
      have h1 := batAt_end_le_start hc0 hR hθ (by omega : k < k') hk'
      omega
    exact h k' hle

open Classical in
/-- Exact bijection between `ex (κUnif d) t []` on `liveUpToW` and the nominal sum over `rtPre`. -/
lemma ex_κUnif_eq_rtPre_sum {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) {a₀ x : V} (hax : G.Adj a₀ x)
    {t : ℕ} (ht : t ≤ totLen θ) (F : List V → ℝ) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) t []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then F (walkV G d a₀ x w) else 0) =
      ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if ∀ k < nBat R θ, (batAt R θ k).start < t → chkAt G d c0 W O R θ a₀ x u k then F u
          else 0) := by
  rw [ex_κUnif_eq_sum, ← Finset.mul_sum]
  congr 1
  set S_w : Finset (Fin t → Fin d) :=
    univ.filter (fun f => liveUpToW G d c0 W O R θ a₀ x (List.ofFn f))
  set S_u : Finset (List V) :=
    (rtPre G a₀ x t).filter
      (fun u => ∀ k < nBat R θ, (batAt R θ k).start < t → chkAt G d c0 W O R θ a₀ x u k)
  have hL : ∑ f : Fin t → Fin d,
        (if liveUpToW G d c0 W O R θ a₀ x (List.ofFn f) then F (walkV G d a₀ x (List.ofFn f))
          else 0) =
      ∑ f ∈ S_w, F (walkV G d a₀ x (List.ofFn f)) := by
    rw [Finset.sum_filter]
  have hR' : ∑ u ∈ rtPre G a₀ x t,
        (if ∀ k < nBat R θ, (batAt R θ k).start < t → chkAt G d c0 W O R θ a₀ x u k then F u
          else 0) =
      ∑ u ∈ S_u, F u := by
    rw [Finset.sum_filter]
  rw [hL, hR']
  refine Finset.sum_bij (fun f _ => walkV G d a₀ x (List.ofFn f)) ?_ ?_ ?_ (fun _ _ => rfl)
  · -- maps into `S_u`
    intro f hf
    have hlf : liveUpToW G d c0 W O R θ a₀ x (List.ofFn f) := (Finset.mem_filter.1 hf).2
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · have hmem := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by simp [ht]) hlf
      simpa using hmem
    · intro k hk hst
      exact hlf k hk (by simp [hst])
  · -- injective on `S_w`
    intro f₁ hf₁ f₂ hf₂ heq
    have hlf₁ : liveUpToW G d c0 W O R θ a₀ x (List.ofFn f₁) := (Finset.mem_filter.1 hf₁).2
    funext idx
    have hidx_le : idx.1 ≤ t := le_of_lt idx.2
    have hidx1_le : idx.1 + 1 ≤ t := idx.2
    have hpre_eq : walkV G d a₀ x ((List.ofFn f₁).take (idx.1 + 1)) =
        walkV G d a₀ x ((List.ofFn f₂).take (idx.1 + 1)) := by
      rw [← walkV_take G d a₀ x (List.ofFn f₁) (by simp [hidx1_le]),
        ← walkV_take G d a₀ x (List.ofFn f₂) (by simp [hidx1_le]), heq]
    have hpre0_eq : walkV G d a₀ x ((List.ofFn f₁).take idx.1) =
        walkV G d a₀ x ((List.ofFn f₂).take idx.1) := by
      rw [← walkV_take G d a₀ x (List.ofFn f₁) (by simp [hidx_le]),
        ← walkV_take G d a₀ x (List.ofFn f₂) (by simp [hidx_le]), heq]
    have htk1 : (List.ofFn f₁).take (idx.1 + 1) = (List.ofFn f₁).take idx.1 ++ [f₁ idx] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    have htk2 : (List.ofFn f₂).take (idx.1 + 1) = (List.ofFn f₂).take idx.1 ++ [f₂ idx] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    rw [htk1, htk2, walkV_concat, walkV_concat] at hpre_eq
    have hlen1 : ((List.ofFn f₁).take idx.1).length = idx.1 := by simp [hidx_le]
    have hlen2 : ((List.ofFn f₂).take idx.1).length = idx.1 := by simp [hidx_le]
    have hpre_live : liveUpToW G d c0 W O R θ a₀ x ((List.ofFn f₁).take idx.1) :=
      liveUpToW_prefix G hc0 hR hθ W O a₀ x (by simp [hidx_le]) hlf₁
    have hu_pre : walkV G d a₀ x ((List.ofFn f₁).take idx.1) ∈ rtPre G a₀ x idx.1 := by
      have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen1]; omega) hpre_live
      rwa [hlen1] at this
    obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ (by omega : idx.1 < totLen θ)
    have hlive_k : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x ((List.ofFn f₁).take idx.1))
        (batOf R θ idx.1) := by
      intro k' hk'
      have hst_le := batAt_start_mono hc0 hR hθ hk' hk
      rw [← walkV_take G d a₀ x (List.ofFn f₁) (by simp [hidx_le])]
      exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x (List.ofFn f₁)) (by omega)
        (by omega)).2 (hlf₁ k' (by omega) (by simp; omega))
    have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hu_pre le_rfl (by omega) hlive_k
    have hnext_eq : nextKid G d x
          (prd a₀ (walkV G d a₀ x ((List.ofFn f₁).take idx.1)) idx.1)
          (vtx x (walkV G d a₀ x ((List.ofFn f₁).take idx.1)) idx.1) (f₁ idx) =
        nextKid G d x
          (prd a₀ (walkV G d a₀ x ((List.ofFn f₁).take idx.1)) idx.1)
          (vtx x (walkV G d a₀ x ((List.ofFn f₁).take idx.1)) idx.1) (f₂ idx) := by
      rw [hpre0_eq, hlen1, hlen2] at hpre_eq
      rw [hpre0_eq]
      exact List.singleton_inj.1 (List.append_cancel_left hpre_eq)
    rw [nextKid_eq G x _ _ hcard, nextKid_eq G x _ _ hcard] at hnext_eq
    exact (childEquiv G d _ _ hcard).injective (Subtype.ext hnext_eq)
  · -- surjective onto `S_u`
    intro u hu_mem
    obtain ⟨hu, hchk_u⟩ := Finset.mem_filter.1 hu_mem
    -- Build `w : List (Fin d)` of length `t` with `walkV w = u` by induction on `t`
    have hex_w : ∀ m ≤ t, ∃ w : List (Fin d), w.length = m ∧ walkV G d a₀ x w = u.take (m + 1) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨[], rfl, ?_⟩
        rw [walkV_nil]
        have hprops := (mem_rtPre_iff G a₀ x t u).1 hu
        cases u with
        | nil => simp at hprops
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hprops
          simp [hprops.1]
      | succ m ih =>
        obtain ⟨w, hwlen, hwu⟩ := ih (by omega)
        have hum : u.take (m + 1) ∈ rtPre G a₀ x m := rtPre_take G hu (by omega)
        obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ (by omega : m < totLen θ)
        have hlive_m : liveAt G d c0 W O R θ a₀ x (u.take (m + 1)) (batOf R θ m) := by
          intro k' hk'
          have hst_le := batAt_start_mono hc0 hR hθ hk' hk
          exact (chkAt_take G hc0 hR hθ W O a₀ x u (by omega) (by omega)).2
            (hchk_u k' (by omega) (by omega))
        have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hum le_rfl (by omega) hlive_m
        have hprops := (mem_rtPre_iff G a₀ x t u).1 hu
        have hulen := hprops.2.2.2.1
        set nextV := u[m + 1]'(by omega)
        have hnext_kid : nextV ∈ kidsF G (prd a₀ (u.take (m + 1)) m) (vtx x (u.take (m + 1)) m) := by
          unfold kidsF
          have hadj : G.Adj (vtx x (u.take (m + 1)) m) nextV := by
            have hvt : vtx x (u.take (m + 1)) m = u[m]'(by omega) := by
              unfold vtx; rw [List.getD_eq_getElem _ _ (by simp [hulen]; omega), List.getElem_take]
            rw [hvt]
            exact List.isChain_iff_getElem.1 hprops.2.2.1 m (by omega)
          have hne : nextV ≠ prd a₀ (u.take (m + 1)) m := by
            rw [prd_take a₀ u (by omega)]
            cases m with
            | zero =>
              unfold prd; simp only [↓reduceIte]
              intro heq; exact hprops.2.2.2.2 (heq ▸ List.getElem_mem _)
            | succ m' =>
              have hpr : prd a₀ u (m' + 1) = u[m']'(by omega) := by
                unfold prd; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                rw [List.getD_eq_getElem _ _ (by omega)]
              rw [hpr]
              intro heq
              have := nodup_getElem_eq hprops.2.1 (by omega : m' + 2 < u.length)
                (by omega : m' < u.length) heq
              omega
          exact Finset.mem_erase.2 ⟨hne, (G.mem_neighborFinset _ _).2 hadj⟩
        set i : Fin d := (childEquiv G d _ _ hcard).symm ⟨nextV, hnext_kid⟩
        refine ⟨w ++ [i], by simp [hwlen], ?_⟩
        rw [walkV_concat, hwu, hwlen, nextKid_eq G x _ _ hcard i]
        simp only [i, Equiv.apply_symm_apply]
        rw [← List.take_succ_eq_append_getElem (by omega)]
    obtain ⟨w, hwlen, hwu⟩ := hex_w t le_rfl
    have hulen := (mem_rtPre_iff G a₀ x t u).1 hu |>.2.2.2.1
    rw [List.take_of_length_le (by omega)] at hwu
    set f : Fin t → Fin d := fun j => w[j.1]'(by omega)
    have hof : List.ofFn f = w := by
      refine List.ext_getElem (by simp [hwlen]) fun j hj1 hj2 => by simp [f]
    refine ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ f, ?_⟩, by rw [hof, hwu]⟩
    intro k hk hst
    rw [hof, hwu]
    exact hchk_u k hk (by simpa [hwlen] using hst)

/-! ### Lifting `hJ7` to live prefixes and `hJ8` to blocks -/

lemma j7_at_live_prefix {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {w : List (Fin d)} (hsN : w.length < totLen θ)
    (hlive : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ w.length))
    (σ : V → Bool) :
    (∀ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) w.length) (vtx x (walkV G d a₀ x w) w.length),
      |gRef d G R θ x (walkV G d a₀ x w) w.length y σ| ≤ C7 / Real.sqrt R) ∧
    |aRef d G R θ a₀ x (walkV G d a₀ x w) σ w.length| ≤ C7 / Real.sqrt R ∧
    |bRef d G R θ a₀ x (walkV G d a₀ x w) w.length σ| ≤ C7 / Real.sqrt R := by
  obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hsN
  set k := batOf R θ w.length
  set endK := (batAt R θ k).start + (batAt R θ k).len
  set w' : List (Fin d) := w ++ List.replicate (endK - w.length) ⟨0, by omega⟩
  have hw'_len : w'.length = endK := by simp [w']; omega
  have hlive_w' : liveUpToW G d c0 W O R θ a₀ x w' := by
    rw [liveUpToW_batEnd_iff G hc0 hR hθ W O a₀ x hk hw'_len]
    have heq := walkV_append_take G d a₀ x w (List.replicate (endK - w.length) ⟨0, by omega⟩)
    rw [← liveAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x w') hk hk_lo]
    rwa [heq]
  have hu' : walkV G d a₀ x w' ∈ rtPre G a₀ x endK := by
    have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax
      (by rw [hw'_len]; exact batAt_end_le_totLen hc0 hR hθ hk) hlive_w'
    rwa [hw'_len] at this
  have hlive_u' : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w') k :=
    (liveUpToW_batEnd_iff G hc0 hR hθ W O a₀ x hk hw'_len).1 hlive_w'
  have hres := hJ7_spec V G hdeg O W a₀ x hax R hR θ hθ k hk (walkV G d a₀ x w') hu' hlive_u'
    σ w.length hk_lo hk_hi
  have htake : (walkV G d a₀ x w').take (w.length + 1) = walkV G d a₀ x w :=
    walkV_append_take G d a₀ x w _
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · have hy' : y ∈ kidsF G (prd a₀ (walkV G d a₀ x w') w.length)
        (vtx x (walkV G d a₀ x w') w.length) := by
      rwa [← prd_take a₀ (walkV G d a₀ x w') (Nat.le_succ _),
        ← vtx_take x (walkV G d a₀ x w') (Nat.lt_succ_self _), htake]
    have := hres.1 y hy'
    rwa [← gRef_take G x (walkV G d a₀ x w') le_rfl y σ, htake] at this
  · have := hres.2.1
    rwa [← aRef_take G a₀ x (walkV G d a₀ x w') σ le_rfl, htake] at this
  · have := hres.2.2
    rwa [← bRef_take G a₀ x (walkV G d a₀ x w') le_rfl σ, htake] at this

lemma blkW_eq_prod_neg_stepF {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (lam : V → ℝ) (a₀ x : V) (u : List V) {i : ℕ} (hi : i < K) (σ : V → Bool) :
    blkW G d lam R θ a₀ x u i σ =
      ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), (-stepF G d lam R θ a₀ x u s σ) := by
  unfold blkW partP
  have hev : Even (θ.1 ⟨i, hi⟩) := (parSet_len_props hc0 hR hθ ⟨i, hi⟩).1
  have hcard : (Ico (blkStart θ i) (blkStart θ (i + 1))).card = θ.1 ⟨i, hi⟩ := by
    rw [Nat.card_Ico, blkStart_succ θ hi]; omega
  have hprod : ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), (-stepF G d lam R θ a₀ x u s σ) =
      (-1 : ℝ) ^ (Ico (blkStart θ i) (blkStart θ (i + 1))).card *
        ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), stepF G d lam R θ a₀ x u s σ := by
    rw [Finset.prod_neg]
  rw [hprod, hcard, Even.neg_one_pow hev, one_mul]

lemma j8_on_block {d K : ℕ} {c0 ρ κ C8 lamLo Cb : ℝ} (hc0 : 0 < c0)
    (hJ8_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x →
      ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u (nBat (Rsc G d c0 W x) θ))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) {i : ℕ} (hi : i < K) :
    |blkW G d lam (Rsc G d c0 W x) θ a₀ x u i σ -
        ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)),
          T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
      C8 * (ρ ^ blkStart θ i + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
        ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)),
          T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  set t₀ := blkStart θ i
  set t₁ := blkStart θ (i + 1)
  have ht01 : t₀ ≤ t₁ := blkStart_mono θ (Nat.le_succ i)
  have ht1N : t₁ ≤ totLen θ := blkStart_mono θ hi
  have hdiff : t₁ - t₀ ≤ Bc c0 K * R := by
    have := totLen_le_Bc_mul hc0 hR hθ; omega
  have hu1 : u.take (t₁ + 1) ∈ rtPre G a₀ x t₁ := rtPre_take G hu ht1N
  have hchk1 : ∀ k < nBat R θ, (batAt R θ k).start < t₁ →
      chkAt G d c0 W O R θ a₀ x (u.take (t₁ + 1)) k := fun k hk hst =>
    (chkAt_take G hc0 hR hθ W O a₀ x u hk (by omega)).2 (hok k hk)
  have hres := hJ8_spec V G hdeg lam O W a₀ x hrow θ hθ t₀ t₁ ht01 ht1N hdiff
    (u.take (t₁ + 1)) hu1 hchk1 σ hσ
  have heq1 : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x (u.take (t₁ + 1)) s σ) =
      blkW G d lam R θ a₀ x u i σ := by
    rw [blkW_eq_prod_neg_stepF G hc0 hR hθ lam a₀ x u hi σ]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs1 : s < t₁ := (Finset.mem_Ico.1 hs).2
    rw [stepF_take G hc0 hR hθ lam a₀ x u hs1 (by omega) σ]
  have heq2 : ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x (u.take (t₁ + 1)) s σ =
      ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs1 : s < t₁ := (Finset.mem_Ico.1 hs).2
    rw [T0Ref_take G a₀ x u hs1 σ]
  rw [heq1, heq2] at hres
  exact hres

end route_geom

/-! ## Section 4: Small `R < R₀` bound -/

section small_R

lemma abs_le_one_add_mul_abs_of_sub_le {x y A : ℝ} (hA : 0 ≤ A) (h : |x - y| ≤ A * y) :
    |x| ≤ (1 + A) * |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    calc |x| = |y + (x - y)| := by ring_nf
      _ ≤ |y| + |x - y| := abs_add_le _ _
      _ = y + |x - y| := by rw [abs_of_nonneg hy]
      _ ≤ y + A * y := by linarith
      _ = (1 + A) * y := by ring
  · have h0 : |x - y| ≤ 0 := h.trans (mul_nonpos_of_nonneg_of_nonpos hA hy.le)
    have hxy : x = y := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    rw [hxy]
    nlinarith [abs_nonneg y]

open Classical in
lemma small_R_bound {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    {lamLo Cb c0 ρ κ η C7 C8 : ℝ} (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hη : 0 < η) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ8_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x →
      ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    (R0 : ℕ) :
    ∃ C_sm : ℝ, 0 ≤ C_sm ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
        RowOK G d lamLo Cb lam O W a₀ x → Rsc G d c0 W x < R0 →
        ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        ∀ θ ∈ parSet c0 K (Rsc G d c0 W x),
          ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
            (if okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u (nBat (Rsc G d c0 W x) θ) then
              Jm G d lam (Rsc G d c0 W x) θ a₀ x u K σ ^ 2 else 0) ≤
            C_sm * ((Rsc G d c0 W x : ℝ) * (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) /
              (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) := by
  set M_step : ℝ := (1 + C7) ^ (d + 1)
  set M_prod : ℝ := M_step ^ (Bc c0 K * R0)
  set A8 : ℝ := C8 * (1 + κ⁻¹)
  set M_W : ℝ := 1 + (1 + A8) * M_prod
  set C_sm : ℝ := M_W ^ (2 * K) * Real.exp (2 * ((K - 1 : ℕ) : ℝ) * η * (R0 : ℝ))
  have hM_step_ge1 : 1 ≤ M_step := one_le_pow₀ (by linarith)
  have hM_prod_ge1 : 1 ≤ M_prod := one_le_pow₀ hM_step_ge1
  have hA8_nn : 0 ≤ A8 := by positivity
  have hM_W_nn : 0 ≤ M_W := by positivity
  refine ⟨C_sm, by positivity, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hrow hR_lt σ hσ θ hθ
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hsqrtR_ge1 : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hR)
  -- Bound `Jm ^ 2 ≤ M_W ^ (2 * K)` for every `u ∈ rtPre G a₀ x (totLen θ)` with `okBef`
  have hJm_bd : ∀ u ∈ rtPre G a₀ x (totLen θ),
      okBef G d c0 W O R θ a₀ x u (nBat R θ) →
      Jm G d lam R θ a₀ x u K σ ^ 2 ≤ M_W ^ (2 * K) := by
    intro u hu hok
    have hT0_bd : ∀ s < totLen θ, |T0Ref d G R θ a₀ x u s σ| ≤ M_step := by
      intro s hs
      obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hs
      set k := batOf R θ s
      set endK := (batAt R θ k).start + (batAt R θ k).len
      have hend_le : endK ≤ totLen θ := batAt_end_le_totLen hc0 hR hθ hk
      have hu_k : u.take (endK + 1) ∈ rtPre G a₀ x endK := rtPre_take G hu hend_le
      have hlive_k : liveAt G d c0 W O R θ a₀ x (u.take (endK + 1)) k := by
        intro k' hk'
        have hst := batAt_start_mono hc0 hR hθ hk' hk
        exact (chkAt_take G hc0 hR hθ W O a₀ x u (by omega) (by omega)).2 (hok k' (by omega))
      have hj7 := hJ7_spec V G hdeg O W a₀ x hrow.dart R hR θ hθ k hk (u.take (endK + 1)) hu_k
        hlive_k σ s hk_lo hk_hi
      have ha_le : |aRef d G R θ a₀ x u σ s| ≤ C7 := by
        have h1 := hj7.2.1
        rw [aRef_take G a₀ x u σ (by omega)] at h1
        exact h1.trans (div_le_self hC7 hsqrtR_ge1)
      have hg_le : ∀ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
          |gRef d G R θ x u s w σ| ≤ C7 := by
        intro w hw
        have hw' : w ∈ kidsF G (prd a₀ (u.take (endK + 1)) s) (vtx x (u.take (endK + 1)) s) := by
          rw [prd_take a₀ u (by omega), vtx_take x u (by omega)]
          exact Finset.mem_of_mem_erase hw
        have h1 := hj7.1 w hw'
        rw [gRef_take G x u (by omega)] at h1
        exact h1.trans (div_le_self hC7 hsqrtR_ge1)
      have hcard_le : ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))).card ≤ d :=
        (Finset.card_erase_le).trans (kidsF_card_le G hdeg (rtPre_adj_prd_vtx G hrow.dart hu (by omega)))
      unfold T0Ref
      rw [abs_mul]
      have h1a : |1 + aRef d G R θ a₀ x u σ s| ≤ 1 + C7 := by
        calc |1 + aRef d G R θ a₀ x u σ s| ≤ |1| + |aRef d G R θ a₀ x u σ s| := abs_add_le _ _
          _ = 1 + |aRef d G R θ a₀ x u σ s| := by simp
          _ ≤ 1 + C7 := by linarith
      have hint : |∫ t in (0 : ℝ)..1,
            ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
              (1 + t * gRef d G R θ x u s w σ)| ≤ (1 + C7) ^ d := by
        calc _ ≤ (1 + C7) ^ ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))).card :=
              integral_prod_abs_le _ _ hC7 hg_le
          _ ≤ (1 + C7) ^ d := pow_le_pow_right₀ (by linarith) hcard_le
      calc |1 + aRef d G R θ a₀ x u σ s| *
            |∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
              (1 + t * gRef d G R θ x u s w σ)|
          ≤ (1 + C7) * (1 + C7) ^ d := mul_le_mul h1a hint (abs_nonneg _) (by linarith)
        _ = M_step := (pow_succ' (1 + C7) d).symm
    have hblk_bd : ∀ i ∈ range K, |blkW G d lam R θ a₀ x u i σ - 1| ≤ M_W := by
      intro i hi
      have hiK : i < K := Finset.mem_range.1 hi
      have hj8 := j8_on_block G hc0 hJ8_spec hdeg hrow hθ hu hok hσ hiK
      set W0 := ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), T0Ref d G R θ a₀ x u s σ
      have hcoef_le : C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤ A8 := by
        have hρp : ρ ^ blkStart θ i ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hexp : (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ κ⁻¹ :=
          mul_exp_neg_le_inv hκ (Nat.cast_nonneg R)
        exact mul_le_mul_of_nonneg_left (by linarith) hC8
      have hcoef_nn : 0 ≤ C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
        positivity
      have hW_abs : |blkW G d lam R θ a₀ x u i σ| ≤ (1 + A8) * |W0| := by
        have h1 := abs_le_one_add_mul_abs_of_sub_le hcoef_nn hj8
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg W0))
      have hW0_abs : |W0| ≤ M_prod := by
        rw [Finset.abs_prod]
        have hlen_le : (Ico (blkStart θ i) (blkStart θ (i + 1))).card ≤ Bc c0 K * R0 := by
          rw [Nat.card_Ico]
          have h1 : blkStart θ (i + 1) ≤ totLen θ := blkStart_mono θ hiK
          have h2 : totLen θ ≤ Bc c0 K * R := totLen_le_Bc_mul hc0 hR hθ
          have h3 : Bc c0 K * R ≤ Bc c0 K * R0 := Nat.mul_le_mul_left _ (le_of_lt hR_lt)
          omega
        calc ∏ s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), |T0Ref d G R θ a₀ x u s σ|
            ≤ ∏ _s ∈ Ico (blkStart θ i) (blkStart θ (i + 1)), M_step :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s hs =>
                hT0_bd s (lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 (blkStart_mono θ hiK))
          _ = M_step ^ (Ico (blkStart θ i) (blkStart θ (i + 1))).card := by simp
          _ ≤ M_prod := pow_le_pow_right₀ hM_step_ge1 hlen_le
      calc |blkW G d lam R θ a₀ x u i σ - 1|
          ≤ |blkW G d lam R θ a₀ x u i σ| + |1| := abs_sub _ _
        _ = |blkW G d lam R θ a₀ x u i σ| + 1 := by simp
        _ ≤ (1 + A8) * M_prod + 1 := by
            have := mul_le_mul_of_nonneg_left hW0_abs (by linarith : 0 ≤ 1 + A8)
            linarith
        _ = M_W := by ring
    have hJm_abs : |Jm G d lam R θ a₀ x u K σ| ≤ M_W ^ K := by
      unfold Jm
      rw [Finset.abs_prod]
      calc ∏ i ∈ range K, |blkW G d lam R θ a₀ x u i σ - 1|
          ≤ ∏ _i ∈ range K, M_W := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hblk_bd
        _ = M_W ^ K := by simp
    calc Jm G d lam R θ a₀ x u K σ ^ 2 = |Jm G d lam R θ a₀ x u K σ| ^ 2 := (sq_abs _).symm
      _ ≤ (M_W ^ K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hJm_abs 2
      _ = M_W ^ (2 * K) := by rw [← pow_mul, Nat.mul_comm]
  -- Sum over `rtPre`
  have hLHS : ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then Jm G d lam R θ a₀ x u K σ ^ 2 else 0) ≤
      M_W ^ (2 * K) := by
    calc _ ≤ ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) * M_W ^ (2 * K) := by
          refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs with hok
          · exact hJm_bd u hu hok
          · positivity
      _ = (∑ _u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ)) * M_W ^ (2 * K) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * M_W ^ (2 * K) := mul_le_mul_of_nonneg_right
          (sum_rtPre_inv_pow_le_one G (by omega) hdeg hrow.dart (totLen θ)) (by positivity)
      _ = M_W ^ (2 * K) := one_mul _
  -- Lower bound `(R * h) ^ (2 * (K - 1))`
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
    linarith
  have hq_le1 : 1 - (d : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.2 hd_pos]
  have hRh_ge : Real.exp (-(η * (R0 : ℝ))) ≤
      (R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hRR0 : (R : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast le_of_lt hR_lt
    have hexp_le : Real.exp (-(η * (R0 : ℝ))) ≤ Real.exp (-(η * (R : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hdiv_ge : Real.exp (-(η * (R : ℝ))) ≤ Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹) :=
      le_div_self (Real.exp_pos _).le hq_pos hq_le1
    calc Real.exp (-(η * (R0 : ℝ))) ≤ Real.exp (-(η * (R : ℝ))) := hexp_le
      _ ≤ 1 * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) := by linarith
      _ ≤ (R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right hR1 (by positivity)
  have hpow_ge : Real.exp (-(2 * ((K - 1 : ℕ) : ℝ) * η * (R0 : ℝ))) ≤
      ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) := by
    calc Real.exp (-(2 * ((K - 1 : ℕ) : ℝ) * η * (R0 : ℝ)))
        = (Real.exp (-(η * (R0 : ℝ)))) ^ (2 * (K - 1)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hRh_ge _
  calc _ ≤ M_W ^ (2 * K) := hLHS
    _ = C_sm * Real.exp (-(2 * ((K - 1 : ℕ) : ℝ) * η * (R0 : ℝ))) := by
        simp only [C_sm, mul_assoc, ← Real.exp_add]
        have : 2 * (((K - 1 : ℕ) : ℝ) * (η * (R0 : ℝ))) +
            -(2 * (((K - 1 : ℕ) : ℝ) * (η * (R0 : ℝ)))) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ ≤ C_sm * ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)

end small_R

/-! ## Section 5: Large `R` — `m = 2` supermartingale moment bound and crossing conditional bound -/

section moment_m2

/-- Tighter small-input threshold so that `aNextD` also stays inside `deltaSmall d`. -/
def deltaStep (d : ℕ) : ℝ := deltaSmall d / (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1))

lemma deltaStep_pos {d : ℕ} (hd : 2 ≤ d) : 0 < deltaStep d := by
  unfold deltaStep
  have := deltaSmall_pos hd
  positivity

lemma deltaStep_le_deltaSmall {d : ℕ} (hd : 2 ≤ d) : deltaStep d ≤ deltaSmall d := by
  unfold deltaStep
  have hden : (1 : ℝ) ≤ 1 + (d : ℝ) * (2 : ℝ) ^ (d + 1) := by
    have : (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ (d + 1) := by positivity
    linarith
  exact div_le_self (deltaSmall_pos hd).le hden

lemma aNextD_le_deltaSmall {d : ℕ} (hd : 2 ≤ d) {a : ℝ} {g : Fin d → ℝ}
    (ha : |a| ≤ deltaStep d) (hg : ∀ w, |g w| ≤ deltaStep d) (v : Fin d) :
    |aNextD d a g v| ≤ deltaSmall d := by
  have hle := deltaStep_le_deltaSmall hd
  have h0 := (deltaStep_pos hd).le
  have h10 : deltaStep d ≤ (10 * (d : ℝ))⁻¹ := hle.trans deltaSmall_le_ten
  have hcontr := aNextD_contr hd h0 h10 ha hg v
  have hsum : ∑ w : Fin d, |g w| ≤ (d : ℝ) * deltaStep d := by
    calc ∑ w : Fin d, |g w| ≤ ∑ _w : Fin d, deltaStep d := Finset.sum_le_sum fun w _ => hg w
      _ = (d : ℝ) * deltaStep d := by simp
  have hden_pos : (0 : ℝ) < 1 + (d : ℝ) * (2 : ℝ) ^ (d + 1) := by positivity
  calc |aNextD d a g v| ≤ (2 / 3 : ℝ) * deltaStep d + (2 : ℝ) ^ (d + 1) * ((d : ℝ) * deltaStep d) := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by positivity
        nlinarith
    _ ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (d + 1)) * deltaStep d := by nlinarith
    _ = deltaSmall d := by unfold deltaStep; field_simp [hden_pos.ne']

-- Exact step identification: `bRef`, `aRef`, `T0Ref` on `walkV` match `Fd`, `aNextD`, `T0D`.
section step_ident

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d K NB : ℕ} {R : ℕ} {θ : RPar K NB}

lemma bRef_eq_Fd (a₀ x : V) (w : List (Fin d)) (σ : V → Bool)
    (hcard : (kidsF G (prd a₀ (walkV G d a₀ x w) w.length)
      (vtx x (walkV G d a₀ x w) w.length)).card = d) :
    bRef d G R θ a₀ x (walkV G d a₀ x w) w.length σ =
      Fd d (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x w) w.length
        (childEquiv G d _ _ hcard j).1 σ) := by
  unfold bRef Fd prodOne
  set S := kidsF G (prd a₀ (walkV G d a₀ x w) w.length) (vtx x (walkV G d a₀ x w) w.length)
  have hprod : ∏ y ∈ S, (1 + gRef d G R θ x (walkV G d a₀ x w) w.length y σ) =
      ∏ j : Fin d, (1 + gRef d G R θ x (walkV G d a₀ x w) w.length
        (childEquiv G d _ _ hcard j).1 σ) := by
    rw [← Finset.prod_coe_sort S]
    exact (Equiv.prod_comp (childEquiv G d _ _ hcard)
      (fun y : S => 1 + gRef d G R θ x (walkV G d a₀ x w) w.length y.1 σ)).symm
  rw [hprod]

lemma aRef_succ_eq_aNextD (a₀ x : V) (w : List (Fin d)) (i : Fin d) (σ : V → Bool)
    (hcard : (kidsF G (prd a₀ (walkV G d a₀ x w) w.length)
      (vtx x (walkV G d a₀ x w) w.length)).card = d) :
    aRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) σ (w.length + 1) =
      aNextD d (aRef d G R θ a₀ x (walkV G d a₀ x w) σ w.length)
        (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x w) w.length
          (childEquiv G d _ _ hcard j).1 σ) i := by
  let u := walkV G d a₀ x w
  let u' := walkV G d a₀ x (w ++ [i])
  have htake : u'.take (w.length + 1) = u := walkV_append_take G d a₀ x w [i]
  have hlen : u.length = w.length + 1 := walkV_length G d a₀ x w
  have hu'_eq : u' = u ++ [(childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard i).1] := by
    simp only [u', u, walkV_concat, nextKid_eq G x _ _ hcard i]
  have hv_next : vtx x u' (w.length + 1) =
      (childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard i).1 := by
    rw [hu'_eq, ← hlen]; exact vtx_append_singleton_last x u _
  have hprd_s : prd a₀ u' w.length = prd a₀ u w.length := by
    rw [← prd_take a₀ u' (Nat.le_succ _), htake]
  have hvtx_s : vtx x u' w.length = vtx x u w.length := by
    rw [← vtx_take x u' (Nat.lt_succ_self _), htake]
  have ha_s : aRef d G R θ a₀ x u' σ w.length = aRef d G R θ a₀ x u σ w.length := by
    rw [← aRef_take G a₀ x u' σ le_rfl, htake]
  have hg_s : ∀ y, gRef d G R θ x u' w.length y σ = gRef d G R θ x u w.length y σ := fun y => by
    rw [← gRef_take G x u' le_rfl, htake]
  conv_lhs => unfold aRef
  unfold aNextD Fd prodOne
  change (1 - (1 + aRef d G R θ a₀ x u' σ w.length) *
        ∏ y ∈ (kidsF G (prd a₀ u' w.length) (vtx x u' w.length)).erase (vtx x u' (w.length + 1)),
          (1 + gRef d G R θ x u' w.length y σ)) /
      ((d : ℝ) - 1 + (1 + aRef d G R θ a₀ x u' σ w.length) *
        ∏ y ∈ (kidsF G (prd a₀ u' w.length) (vtx x u' w.length)).erase (vtx x u' (w.length + 1)),
          (1 + gRef d G R θ x u' w.length y σ)) = _
  rw [ha_s, hprd_s, hvtx_s, hv_next]
  let e := childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard
  let S := kidsF G (prd a₀ u w.length) (vtx x u w.length)
  have hprod_eq : (1 + aRef d G R θ a₀ x u σ w.length) *
        ∏ y ∈ S.erase (e i).1, (1 + gRef d G R θ x u' w.length y σ) =
      ∏ j : Fin d, (1 + Function.update
        (fun j : Fin d => gRef d G R θ x u w.length (e j).1 σ) i
        (aRef d G R θ a₀ x u σ w.length) j) := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_bij (fun y hy => e.symm ⟨y, Finset.mem_of_mem_erase hy⟩) ?_ ?_ ?_ ?_
    · intro y hy
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 := congrArg (fun j => (e j).1) heq
      simp only [Equiv.apply_symm_apply] at h1
      exact (Finset.mem_erase.1 hy).1 h1
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := congrArg (fun j => (e j).1) heq
      simpa using h1
    · intro j hj
      refine ⟨(e j).1, Finset.mem_erase.2 ⟨?_, (e j).2⟩, by simp⟩
      intro heq
      exact (Finset.mem_erase.1 hj).1 (e.injective (Subtype.ext heq))
    · intro y hy
      have hne : e.symm ⟨y, Finset.mem_of_mem_erase hy⟩ ≠ i := by
        intro heq
        have h1 := congrArg (fun j => (e j).1) heq
        simp only [Equiv.apply_symm_apply] at h1
        exact (Finset.mem_erase.1 hy).1 h1
      simp only [Function.update_of_ne hne, Equiv.apply_symm_apply, hg_s]
  exact congrArg (fun x => (1 - x) / ((d : ℝ) - 1 + x)) hprod_eq

lemma T0Ref_eq_T0D (a₀ x : V) (w : List (Fin d)) (i : Fin d) (σ : V → Bool)
    (hcard : (kidsF G (prd a₀ (walkV G d a₀ x w) w.length)
      (vtx x (walkV G d a₀ x w) w.length)).card = d) :
    T0Ref d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) w.length σ =
      T0D d (aRef d G R θ a₀ x (walkV G d a₀ x w) σ w.length)
        (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x w) w.length
          (childEquiv G d _ _ hcard j).1 σ) i := by
  let u := walkV G d a₀ x w
  let u' := walkV G d a₀ x (w ++ [i])
  have htake : u'.take (w.length + 1) = u := walkV_append_take G d a₀ x w [i]
  have hlen : u.length = w.length + 1 := walkV_length G d a₀ x w
  have hu'_eq : u' = u ++ [(childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard i).1] := by
    simp only [u', u, walkV_concat, nextKid_eq G x _ _ hcard i]
  have hv_next : vtx x u' (w.length + 1) =
      (childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard i).1 := by
    rw [hu'_eq, ← hlen]; exact vtx_append_singleton_last x u _
  have hprd_s : prd a₀ u' w.length = prd a₀ u w.length := by
    rw [← prd_take a₀ u' (Nat.le_succ _), htake]
  have hvtx_s : vtx x u' w.length = vtx x u w.length := by
    rw [← vtx_take x u' (Nat.lt_succ_self _), htake]
  have ha_s : aRef d G R θ a₀ x u' σ w.length = aRef d G R θ a₀ x u σ w.length := by
    rw [← aRef_take G a₀ x u' σ le_rfl, htake]
  have hg_s : ∀ y, gRef d G R θ x u' w.length y σ = gRef d G R θ x u w.length y σ := fun y => by
    rw [← gRef_take G x u' le_rfl, htake]
  unfold T0Ref T0D
  change (1 + aRef d G R θ a₀ x u' σ w.length) *
      (∫ t in (0 : ℝ)..1, ∏ y ∈ (kidsF G (prd a₀ u' w.length) (vtx x u' w.length)).erase
        (vtx x u' (w.length + 1)), (1 + t * gRef d G R θ x u' w.length y σ)) = _
  rw [ha_s, hprd_s, hvtx_s, hv_next]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  let e := childEquiv G d (prd a₀ u w.length) (vtx x u w.length) hcard
  refine Finset.prod_bij (fun y hy => e.symm ⟨y, Finset.mem_of_mem_erase hy⟩) ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro heq
    have h1 := congrArg (fun j => (e j).1) heq
    simp only [Equiv.apply_symm_apply] at h1
    exact (Finset.mem_erase.1 hy).1 h1
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := congrArg (fun j => (e j).1) heq
    simpa using h1
  · intro j hj
    refine ⟨(e j).1, Finset.mem_erase.2 ⟨?_, (e j).2⟩, by simp⟩
    intro heq
    exact (Finset.mem_erase.1 hj).1 (e.injective (Subtype.ext heq))
  · intro y hy
    rw [hg_s]
    change 1 + t * gRef d G R θ x u w.length y σ =
      1 + t * gRef d G R θ x u w.length (e (e.symm ⟨y, Finset.mem_of_mem_erase hy⟩)).1 σ
    simp only [Equiv.apply_symm_apply]

end step_ident

/-- Per-step growth factor `γStep` for the `m = 2` supermartingale across batch boundaries. -/
def γStep (M2 : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB) (s : ℕ) : ℝ :=
  (if s + 1 < totLen θ ∧ batOf R θ (s + 1) ≠ batOf R θ s then (4 : ℝ) else 1) *
    (1 + M2 / (R : ℝ))

lemma γStep_pos {M2 : ℝ} (hM2 : 0 ≤ M2) {R : ℕ} (hR : 1 ≤ R) {K NB : ℕ}
    (θ : RPar K NB) (s : ℕ) : 0 < γStep M2 R θ s := by
  unfold γStep
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have h1 : (0 : ℝ) < 1 + M2 / (R : ℝ) := by positivity
  split_ifs <;> positivity

lemma prod_γStep_le {c0 M2 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R) (hM2 : 0 ≤ M2)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s₀ s₁ : ℕ} (hs : s₁ ≤ totLen θ) :
    ∏ s ∈ Ico s₀ s₁, γStep M2 R θ s ≤
      (4 : ℝ) ^ (K * nbMax c0) * Real.exp (M2 * (Bc c0 K : ℝ)) := by
  unfold γStep
  rw [Finset.prod_mul_distrib]
  set J := (Ico s₀ s₁).filter (fun s => s + 1 < totLen θ ∧ batOf R θ (s + 1) ≠ batOf R θ s)
  have hJ_card : J.card ≤ K * nbMax c0 := by
    have hsub : J.image (fun s => s + 1) ⊆
        (range (nBat R θ)).image (fun k => (batAt R θ k).start) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨s, hsJ, rfl⟩
      obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.1 hsJ
      obtain ⟨k, hk, hsk⟩ := junction_is_start hc0 hR hθ (Nat.succ_pos s) hlt hne
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hsk.symm⟩
    calc J.card = (J.image (fun s => s + 1)).card :=
          (Finset.card_image_of_injective _ Nat.succ_injective).symm
      _ ≤ ((range (nBat R θ)).image (fun k => (batAt R θ k).start)).card :=
          Finset.card_le_card hsub
      _ ≤ (range (nBat R θ)).card := Finset.card_image_le
      _ = nBat R θ := Finset.card_range _
      _ ≤ K * nbMax c0 := nBat_le hc0 hR hθ
  have h4 : ∏ s ∈ Ico s₀ s₁,
        (if s + 1 < totLen θ ∧ batOf R θ (s + 1) ≠ batOf R θ s then (4 : ℝ) else 1) ≤
      (4 : ℝ) ^ (K * nbMax c0) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) hJ_card
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlen : (Ico s₀ s₁).card ≤ Bc c0 K * R := by
    rw [Nat.card_Ico]
    have := totLen_le_Bc_mul hc0 hR hθ
    omega
  have h1M : ∏ _s ∈ Ico s₀ s₁, (1 + M2 / (R : ℝ)) ≤ Real.exp (M2 * (Bc c0 K : ℝ)) := by
    rw [Finset.prod_const]
    calc (1 + M2 / (R : ℝ)) ^ (Ico s₀ s₁).card
        ≤ Real.exp (M2 * ((Ico s₀ s₁).card : ℝ) / (R : ℝ)) :=
          one_add_div_pow_le_exp hM2 hR_pos _
      _ ≤ Real.exp (M2 * (Bc c0 K : ℝ)) := by
          refine Real.exp_le_exp.2 ?_
          have hlenR : ((Ico s₀ s₁).card : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast hlen
          rw [div_le_iff₀ hR_pos]
          nlinarith
  exact mul_le_mul h4 h1M (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

open Classical in
/-- Single-call `m = 2` supermartingale bound on any interval `[s₀, s₁) ⊆ [0, totLen θ)` from any
prefix `v` of length `s₀`. -/
lemma ex_prod_T0_sq_le {d K : ℕ} (hd : 2 ≤ d)
    {c0 C7 δ9_2 C9_2 : ℝ} (hc0 : 0 < c0) (hC7 : 0 ≤ C7) (hC9 : 0 ≤ C9_2)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_2 → (∀ w, |g w| ≤ δ9_2) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) - Hm d 2 a (Fd d g)| ≤
        C9_2 * (a ^ 2 + ∑ w, g w ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hsmall : C7 / Real.sqrt R ≤ min (deltaStep d) δ9_2)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (σ : V → Bool)
    {s₀ s₁ : ℕ} (h01 : s₀ ≤ s₁) (h1N : s₁ ≤ totLen θ)
    (v : List (Fin d)) (hv : v.length = s₀) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (s₁ - s₀) v
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 else 0) ≤
      4 * (4 : ℝ) ^ (K * nbMax c0) * Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ)) := by
  set M2 : ℝ := 2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2
  have hM2_nn : 0 ≤ M2 := by positivity
  set Γ_tot := ∏ s ∈ Ico s₀ s₁, γStep M2 R θ s
  have hΓ_pos : 0 < Γ_tot := Finset.prod_pos fun s _ => γStep_pos hM2_nn hR θ s
  have hΓ_le : Γ_tot ≤ (4 : ℝ) ^ (K * nbMax c0) * Real.exp (M2 * (Bc c0 K : ℝ)) :=
    prod_γStep_le hc0 hR hM2_nn hθ h1N
  rcases eq_or_lt_of_le h01 with rfl | hlt01
  · -- `s₀ = s₁`: trivial empty product `1`
    simp only [Nat.sub_self, SCProb.ex_zero', Finset.Ico_self, Finset.prod_empty, one_pow]
    have h4 : (1 : ℝ) ≤ 4 * (4 : ℝ) ^ (K * nbMax c0) * Real.exp (M2 * (Bc c0 K : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (K * nbMax c0) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp (M2 * (Bc c0 K : ℝ)) := Real.one_le_exp (by positivity)
      nlinarith
    split_ifs <;> linarith
  -- `s₀ < s₁`: define the compensated supermartingale `Z`
  have hδ_step : C7 / Real.sqrt R ≤ deltaStep d := hsmall.trans (min_le_left _ _)
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d := hδ_step.trans (deltaStep_le_deltaSmall hd)
  have hδ_9 : C7 / Real.sqrt R ≤ δ9_2 := hsmall.trans (min_le_right _ _)
  let W2 : List (Fin d) → ℝ := fun w =>
    (∏ s ∈ Ico s₀ w.length, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 /
      ∏ s ∈ Ico s₀ w.length, γStep M2 R θ s
  let Z : List (Fin d) → ℝ := fun w =>
    if w.length < s₁ then
      if liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ w.length) then
        W2 w * Hm d 2 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ w.length)
          (bRef d G R θ a₀ x (walkV G d a₀ x w) w.length σ)
      else 0
    else
      if liveUpToW G d c0 W O R θ a₀ x w then
        W2 w * Hm d 2 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ s₁)
          (gRef d G R θ x (walkV G d a₀ x w) (s₁ - 1) (vtx x (walkV G d a₀ x w) s₁) σ)
      else 0
  have hκ := κUnif_isKernel (d := d) (by omega)
  -- Helper: `liveAt` at `batOf s` implies `liveUpToW` for `w` of length `s < totLen θ`
  have hlive_imp_upTo : ∀ w : List (Fin d), w.length < totLen θ →
      liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ w.length) →
      liveUpToW G d c0 W O R θ a₀ x w := by
    intro w hwN hlv k' hk' hst'
    obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hwN
    have hk'_le : k' ≤ batOf R θ w.length := by
      by_contra hgt
      have h1 := batAt_end_le_start hc0 hR hθ (by omega : batOf R θ w.length < k') hk'
      omega
    exact hlv k' hk'_le
  -- Supermartingale step inequality along extensions of `v`
  have hsup : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (s₁ - s₀) v Z ≤ Z v := by
    refine SCProb.ex_le_of_supermart hκ Z (s₁ - s₀) v fun u hu => ?_
    set w := v ++ u
    have hw_len : w.length = s₀ + u.length := by simp [w, hv]
    have hws0 : s₀ ≤ w.length := by omega
    have hws1 : w.length < s₁ := by omega
    have hwN : w.length < totLen θ := by omega
    -- Rewrite `W2 (w ++ [a])`
    have hW2_step : ∀ a : Fin d,
        W2 (w ++ [a]) = W2 w * (T0Ref d G R θ a₀ x (walkV G d a₀ x (w ++ [a])) w.length σ) ^ 2 /
          γStep M2 R θ w.length := by
      intro a
      simp only [W2, List.length_append, List.length_singleton]
      have hIco : Ico s₀ (w.length + 1) = insert w.length (Ico s₀ w.length) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : w.length ∉ Ico s₀ w.length := by simp
      rw [hIco, Finset.prod_insert hnot, Finset.prod_insert hnot]
      have hprod_eq : ∏ s ∈ Ico s₀ w.length, T0Ref d G R θ a₀ x (walkV G d a₀ x (w ++ [a])) s σ =
          ∏ s ∈ Ico s₀ w.length, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hlt_s : s < w.length := (Finset.mem_Ico.1 hs).2
        rw [← T0Ref_take G a₀ x (walkV G d a₀ x (w ++ [a])) hlt_s σ, walkV_append_take]
      rw [hprod_eq, mul_pow]
      ring
    have hW2_nn : 0 ≤ W2 w := by
      unfold W2
      exact div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun s _ => (γStep_pos hM2_nn hR θ s).le)
    -- Split on whether `liveAt ... (walkV w) (batOf R θ w.length)` holds
    by_cases hlv : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ w.length)
    · -- Live case!
      have hup : liveUpToW G d c0 W O R θ a₀ x w := hlive_imp_upTo w hwN hlv
      have hrt : walkV G d a₀ x w ∈ rtPre G a₀ x w.length :=
        walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by omega) hup
      have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt le_rfl hwN hlv
      have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ hwN hlv σ
      set a_s := aRef d G R θ a₀ x (walkV G d a₀ x w) σ w.length
      set b_s := bRef d G R θ a₀ x (walkV G d a₀ x w) w.length σ
      set gV : Fin d → ℝ := fun i => gRef d G R θ x (walkV G d a₀ x w) w.length
        (childEquiv G d _ _ hcard i).1 σ
      have ha_step : |a_s| ≤ deltaStep d := hj7.2.1.trans hδ_step
      have hb_step : |b_s| ≤ deltaStep d := hj7.2.2.trans hδ_step
      have hg_step : ∀ i : Fin d, |gV i| ≤ deltaStep d := fun i =>
        (hj7.1 _ (childEquiv G d _ _ hcard i).2).trans hδ_step
      have hb_eq : b_s = Fd d gV := bRef_eq_Fd G a₀ x w σ hcard
      have hH_bounds : (1 / 2 : ℝ) ≤ Hm d 2 a_s b_s ∧ Hm d 2 a_s b_s ≤ 2 :=
        Hm_mem_half_two hd (by norm_num) le_rfl (ha_step.trans (deltaStep_le_deltaSmall hd))
          (hb_step.trans (deltaStep_le_deltaSmall hd))
      -- Bound `Z (w ++ [i])` for every child `i : Fin d`
      have hchild : ∀ i : Fin d,
          Z (w ++ [i]) ≤ W2 w / (1 + M2 / (R : ℝ)) *
            (T0D d a_s gV i ^ (2 : ℝ) * Hm d 2 (aNextD d a_s gV i) (gV i)) := by
        intro i
        have hT0_eq : T0Ref d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) w.length σ = T0D d a_s gV i :=
          T0Ref_eq_T0D G a₀ x w i σ hcard
        have ha'_eq : aRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) σ (w.length + 1) =
            aNextD d a_s gV i := aRef_succ_eq_aNextD G a₀ x w i σ hcard
        have hT0_pos : 0 < T0D d a_s gV i := by
          have := (T0D_mem_half_two hd (ha_step.trans (deltaStep_le_deltaSmall hd))
            (fun j => (hg_step j).trans (deltaStep_le_deltaSmall hd)) i).1
          linarith
        have hT0_sq : T0D d a_s gV i ^ (2 : ℝ) = T0D d a_s gV i ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hH'_bounds : (1 / 2 : ℝ) ≤ Hm d 2 (aNextD d a_s gV i) (gV i) ∧
            Hm d 2 (aNextD d a_s gV i) (gV i) ≤ 2 :=
          Hm_mem_half_two hd (by norm_num) le_rfl
            (aNextD_le_deltaSmall hd ha_step hg_step i)
            ((hg_step i).trans (deltaStep_le_deltaSmall hd))
        have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        have h1M_pos : 0 < 1 + M2 / (R : ℝ) := by positivity
        have hRHS_nn : 0 ≤ W2 w / (1 + M2 / (R : ℝ)) *
            (T0D d a_s gV i ^ (2 : ℝ) * Hm d 2 (aNextD d a_s gV i) (gV i)) := by
          rw [hT0_sq]; have := hH'_bounds.1; positivity
        rw [hT0_sq] at hRHS_nn ⊢
        by_cases hnext_lt : w.length + 1 < s₁
        · -- `w.length + 1 < s₁`
          simp only [Z, List.length_append, List.length_singleton, if_pos hnext_lt]
          by_cases hlv' : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w ++ [i]))
              (batOf R θ (w.length + 1))
          · rw [if_pos hlv', hW2_step i, hT0_eq, ha'_eq]
            by_cases hsame : batOf R θ (w.length + 1) = batOf R θ w.length
            · -- Same batch: `bRef (w.length + 1) = gV i` and `γStep = 1 + M2 / R`
              have hup' : liveUpToW G d c0 W O R θ a₀ x (w ++ [i]) :=
                hlive_imp_upTo (w ++ [i]) (by simp; omega) (by simpa using hlv')
              have hrt' : walkV G d a₀ x (w ++ [i]) ∈ rtPre G a₀ x (w.length + 1) := by
                have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by simp; omega) hup'
                simpa using this
              have hlv_s' : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w ++ [i]))
                  (batOf R θ w.length) := hsame ▸ hlv'
              have hgb := gRef_eq_bRef_succ G hd hc0 hR hθ hax hrt' le_rfl (by omega) hsame hlv_s' σ
              have hv_next : vtx x (walkV G d a₀ x (w ++ [i])) (w.length + 1) =
                  (childEquiv G d _ _ hcard i).1 := by
                rw [walkV_concat, nextKid_eq G x _ _ hcard i, ← walkV_length G d a₀ x w]
                exact vtx_append_singleton_last x _ _
              have hg_eq : gRef d G R θ x (walkV G d a₀ x (w ++ [i])) w.length
                    (vtx x (walkV G d a₀ x (w ++ [i])) (w.length + 1)) σ = gV i := by
                rw [hv_next, ← gRef_take G x (walkV G d a₀ x (w ++ [i])) le_rfl, walkV_append_take]
              rw [← hgb, hg_eq]
              have hγ_eq : γStep M2 R θ w.length = 1 + M2 / (R : ℝ) := by
                unfold γStep; rw [if_neg (fun h => h.2 hsame), one_mul]
              rw [hγ_eq]; ring_nf; exact le_rfl
            · -- Batch junction: `γStep = 4 * (1 + M2 / R)`, and `Hm(next) ≤ 2 ≤ 4 * Hm(a', gV)`
              have hj7' := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ
                (w := w ++ [i]) (by simp; omega) (by simpa using hlv') σ
              simp only [List.length_append, List.length_singleton] at hj7'
              have hHnext_le : Hm d 2 (aNextD d a_s gV i)
                    (bRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) (w.length + 1) σ) ≤ 2 := by
                rw [← ha'_eq]
                exact (Hm_mem_half_two hd (by norm_num) le_rfl
                  (hj7'.2.1.trans hδ_sm) (hj7'.2.2.trans hδ_sm)).2
              have hH_ratio : Hm d 2 (aNextD d a_s gV i)
                    (bRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) (w.length + 1) σ) ≤
                  4 * Hm d 2 (aNextD d a_s gV i) (gV i) := by linarith [hH'_bounds.1]
              have hγ_eq : γStep M2 R θ w.length = 4 * (1 + M2 / (R : ℝ)) := by
                unfold γStep; rw [if_pos ⟨by omega, hsame⟩]
              rw [hγ_eq]
              calc W2 w * T0D d a_s gV i ^ 2 / (4 * (1 + M2 / (R : ℝ))) *
                      Hm d 2 (aNextD d a_s gV i)
                        (bRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) (w.length + 1) σ)
                  ≤ W2 w * T0D d a_s gV i ^ 2 / (4 * (1 + M2 / (R : ℝ))) *
                      (4 * Hm d 2 (aNextD d a_s gV i) (gV i)) :=
                    mul_le_mul_of_nonneg_left hH_ratio (by positivity)
                _ = W2 w / (1 + M2 / (R : ℝ)) *
                      (T0D d a_s gV i ^ 2 * Hm d 2 (aNextD d a_s gV i) (gV i)) := by
                    field_simp [h1M_pos.ne']
          · rw [if_neg hlv']; exact hRHS_nn
        · -- `w.length + 1 = s₁`
          have heq_s1 : w.length + 1 = s₁ := by omega
          simp only [Z, List.length_append, List.length_singleton, if_neg hnext_lt]
          by_cases hup' : liveUpToW G d c0 W O R θ a₀ x (w ++ [i])
          · rw [if_pos hup', hW2_step i, hT0_eq]
            have h1 : aRef d G R θ a₀ x (walkV G d a₀ x (w ++ [i])) σ s₁ = aNextD d a_s gV i := by
              rw [← heq_s1]; exact ha'_eq
            have h2 : gRef d G R θ x (walkV G d a₀ x (w ++ [i])) (s₁ - 1)
                (vtx x (walkV G d a₀ x (w ++ [i])) s₁) σ = gV i := by
              have hsub1 : s₁ - 1 = w.length := by omega
              rw [hsub1, ← heq_s1]
              have hv_next : vtx x (walkV G d a₀ x (w ++ [i])) (w.length + 1) =
                  (childEquiv G d _ _ hcard i).1 := by
                rw [walkV_concat, nextKid_eq G x _ _ hcard i, ← walkV_length G d a₀ x w]
                exact vtx_append_singleton_last x _ _
              rw [hv_next, ← gRef_take G x (walkV G d a₀ x (w ++ [i])) le_rfl, walkV_append_take]
            rw [h1, h2]
            have hγ_ge : 1 + M2 / (R : ℝ) ≤ γStep M2 R θ w.length := by
              unfold γStep; split_ifs <;> linarith
            have hdiv_le : W2 w * T0D d a_s gV i ^ 2 / γStep M2 R θ w.length ≤
                W2 w * T0D d a_s gV i ^ 2 / (1 + M2 / (R : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) h1M_pos hγ_ge
            calc _ ≤ W2 w * T0D d a_s gV i ^ 2 / (1 + M2 / (R : ℝ)) *
                    Hm d 2 (aNextD d a_s gV i) (gV i) :=
                  mul_le_mul_of_nonneg_right hdiv_le (by linarith [hH'_bounds.1])
              _ = _ := by ring
          · rw [if_neg hup']; exact hRHS_nn
      -- Apply `hJ9_2` to average over `i : Fin d`
      have h9 := hJ9_2 a_s gV (hj7.2.1.trans hδ_9) (fun i => (hj7.1 _ (childEquiv G d _ _ hcard i).2).trans hδ_9)
      have h9_hi : (d : ℝ)⁻¹ * ∑ i : Fin d, T0D d a_s gV i ^ (2 : ℝ) * Hm d 2 (aNextD d a_s gV i) (gV i) ≤
          (1 + M2 / (R : ℝ)) * Hm d 2 a_s b_s := by
        have hquad : a_s ^ 2 + ∑ i : Fin d, gV i ^ 2 ≤ ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by
          have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
          have hsq : (C7 / Real.sqrt R) ^ 2 = C7 ^ 2 / (R : ℝ) := by
            rw [div_pow, Real.sq_sqrt hR_pos.le]
          have ha2 : a_s ^ 2 ≤ C7 ^ 2 / (R : ℝ) := by
            rw [← sq_abs, ← hsq]; exact pow_le_pow_left₀ (abs_nonneg _) hj7.2.1 2
          have hg2 : ∑ i : Fin d, gV i ^ 2 ≤ (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by
            calc ∑ i : Fin d, gV i ^ 2
                ≤ ∑ _i : Fin d, (C7 ^ 2 / (R : ℝ)) := Finset.sum_le_sum fun i _ => by
                  rw [← sq_abs, ← hsq]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hj7.1 _ (childEquiv G d _ _ hcard i).2) 2
              _ = (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by simp
          have hsum_eq : C7 ^ 2 / (R : ℝ) + (d : ℝ) * (C7 ^ 2 / (R : ℝ)) =
              ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by ring
          linarith
        have hrem : C9_2 * (a_s ^ 2 + ∑ i : Fin d, gV i ^ 2) ≤ (M2 / (R : ℝ)) * Hm d 2 a_s b_s := by
          have h1 : C9_2 * (a_s ^ 2 + ∑ i : Fin d, gV i ^ 2) ≤ M2 / (2 * (R : ℝ)) := by
            have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
            have : C9_2 * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) = M2 / (2 * (R : ℝ)) := by
              unfold M2; field_simp [hR_pos.ne']
            rw [← this]
            exact mul_le_mul_of_nonneg_left hquad hC9
          have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
          have hM2R_nn : 0 ≤ M2 / (R : ℝ) := by positivity
          have : M2 / (2 * (R : ℝ)) = (M2 / (R : ℝ)) * (1 / 2) := by ring
          nlinarith [h1, hH_bounds.1, this]
        rw [← hb_eq] at h9
        linarith [(abs_le.1 h9).2]
      have h1M_pos : 0 < 1 + M2 / (R : ℝ) := by
        have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
        positivity
      have hZw : Z w = W2 w * Hm d 2 a_s b_s := by simp only [Z, if_pos hws1, if_pos hlv, a_s, b_s]
      rw [hZw]
      calc ∑ i : Fin d, κUnif d w i * Z (w ++ [i])
          ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * (W2 w / (1 + M2 / (R : ℝ)) *
              (T0D d a_s gV i ^ (2 : ℝ) * Hm d 2 (aNextD d a_s gV i) (gV i))) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hchild i) (hκ.nonneg w i)
        _ = W2 w / (1 + M2 / (R : ℝ)) *
              ((d : ℝ)⁻¹ * ∑ i : Fin d, T0D d a_s gV i ^ (2 : ℝ) *
                Hm d 2 (aNextD d a_s gV i) (gV i)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ W2 w / (1 + M2 / (R : ℝ)) * ((1 + M2 / (R : ℝ)) * Hm d 2 a_s b_s) :=
            mul_le_mul_of_nonneg_left h9_hi (by positivity)
        _ = W2 w * Hm d 2 a_s b_s := by field_simp [h1M_pos.ne']
    · -- Dead case: `Z w = 0` and every `Z (w ++ [i]) = 0`
      have hZw : Z w = 0 := by simp only [Z, if_pos hws1, if_neg hlv]
      rw [hZw]
      have hzero : ∀ i : Fin d, Z (w ++ [i]) = 0 := by
        intro i
        by_cases hnext_lt : w.length + 1 < s₁
        · simp only [Z, List.length_append, List.length_singleton, if_pos hnext_lt]
          rw [if_neg]
          intro hlv'
          apply hlv
          obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hwN
          obtain ⟨hk', hk'_lo, hk'_hi⟩ := batOf_mem hc0 hR hθ (by omega : w.length + 1 < totLen θ)
          have hle_bat : batOf R θ w.length ≤ batOf R θ (w.length + 1) := by
            by_contra hgt
            have h1 := batAt_end_le_start hc0 hR hθ (by omega : batOf R θ (w.length + 1) < batOf R θ w.length) hk
            omega
          intro k' hk'
          have hst_le := batAt_start_mono hc0 hR hθ hk' hk
          rw [← walkV_append_take G d a₀ x w [i]]
          exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x (w ++ [i])) (by omega)
            (by omega)).2 (hlv' k' (by omega))
        · simp only [Z, List.length_append, List.length_singleton, if_neg hnext_lt]
          rw [if_neg]
          intro hup'
          apply hlv
          obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ hwN
          intro k' hk'
          have hst_le := batAt_start_mono hc0 hR hθ hk' hk
          rw [← walkV_append_take G d a₀ x w [i]]
          exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x (w ++ [i])) (by omega)
            (by omega)).2 (hup' k' (by omega) (by simp; omega))
      simp [hzero]
  -- Bound `Z v ≤ 2`
  have hZv : Z v ≤ 2 := by
    simp only [Z, hv, if_pos hlt01]
    split_ifs with hlv
    · have hW2v : W2 v = 1 := by simp [W2, hv]
      rw [hW2v, one_mul]
      have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ (w := v) (by omega)
        (by rwa [hv]) σ
      rw [hv] at hj7
      exact (Hm_mem_half_two hd (by norm_num) le_rfl
        (hj7.2.1.trans hδ_sm) (hj7.2.2.trans hδ_sm)).2
    · norm_num
  -- Compare terminal integrand with `2 * Γ_tot * Z w`
  have hterm : ∀ u : List (Fin d), u.length = s₁ - s₀ →
      (if liveUpToW G d c0 W O R θ a₀ x (v ++ u) then
        (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x (v ++ u)) s σ) ^ 2 else 0) ≤
      2 * Γ_tot * Z (v ++ u) := by
    intro u hu
    have hlen : (v ++ u).length = s₁ := by simp [hv, hu]; omega
    simp only [Z, hlen, lt_irrefl, ↓reduceIte]
    split_ifs with hup
    · -- Prove `Hm d 2 ≥ 1/2` at `(v ++ u)` using the last step `s₁ - 1`
      set w := v ++ u
      set w_prev := w.take (s₁ - 1)
      have hw_prev_len : w_prev.length = s₁ - 1 := by simp [w_prev, hlen]
      have hlast_idx : w[s₁ - 1]'(by omega) = w[s₁ - 1]'(by omega) := rfl
      set a_last : Fin d := w[s₁ - 1]'(by omega)
      have hw_eq : w_prev ++ [a_last] = w := by
        have h1 : w.take ((s₁ - 1) + 1) = w := List.take_of_length_le (by omega)
        rw [← h1, List.take_succ_eq_append_getElem (by omega)]
      have hlv_prev : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w_prev)
          (batOf R θ w_prev.length) := by
        obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ (by omega : w_prev.length < totLen θ)
        intro k' hk'
        have hst_le := batAt_start_mono hc0 hR hθ hk' hk
        rw [← walkV_take G d a₀ x w (by omega : s₁ - 1 ≤ w.length)]
        exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x w) (by omega)
          (by omega)).2 (hup k' (by omega) (by omega))
      have hup_prev : liveUpToW G d c0 W O R θ a₀ x w_prev :=
        liveUpToW_prefix G hc0 hR hθ W O a₀ x (by omega) hup
      have hrt_prev : walkV G d a₀ x w_prev ∈ rtPre G a₀ x w_prev.length :=
        walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by omega) hup_prev
      have hcard_prev := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt_prev le_rfl (by omega) hlv_prev
      have hj7_prev := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ (by omega) hlv_prev σ
      have ha_eq : aRef d G R θ a₀ x (walkV G d a₀ x w) σ s₁ =
          aNextD d (aRef d G R θ a₀ x (walkV G d a₀ x w_prev) σ w_prev.length)
            (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x w_prev) w_prev.length
              (childEquiv G d _ _ hcard_prev j).1 σ) a_last := by
        have hs1_eq : s₁ = w_prev.length + 1 := by omega
        conv_lhs => rw [← hw_eq, hs1_eq]
        exact aRef_succ_eq_aNextD G a₀ x w_prev a_last σ hcard_prev
      have hg_eq : gRef d G R θ x (walkV G d a₀ x w) (s₁ - 1)
            (vtx x (walkV G d a₀ x w) s₁) σ =
          gRef d G R θ x (walkV G d a₀ x w_prev) w_prev.length
            (childEquiv G d _ _ hcard_prev a_last).1 σ := by
        have hs1_eq : s₁ = w_prev.length + 1 := by omega
        have hv_next : vtx x (walkV G d a₀ x w) s₁ =
            (childEquiv G d _ _ hcard_prev a_last).1 := by
          rw [← hw_eq, hs1_eq, walkV_concat, nextKid_eq G x _ _ hcard_prev a_last,
            ← walkV_length G d a₀ x w_prev]
          exact vtx_append_singleton_last x _ _
        rw [hv_next, ← hw_eq, ← hw_prev_len, ← gRef_take G x (walkV G d a₀ x (w_prev ++ [a_last]))
          le_rfl, walkV_append_take]
      have hH_ge : (1 / 2 : ℝ) ≤ Hm d 2 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ s₁)
          (gRef d G R θ x (walkV G d a₀ x w) (s₁ - 1) (vtx x (walkV G d a₀ x w) s₁) σ) := by
        rw [ha_eq, hg_eq]
        exact (Hm_mem_half_two hd (by norm_num) le_rfl
          (aNextD_le_deltaSmall hd (hj7_prev.2.1.trans hδ_step)
            (fun j => (hj7_prev.1 _ (childEquiv G d _ _ hcard_prev j).2).trans hδ_step) a_last)
          ((hj7_prev.1 _ (childEquiv G d _ _ hcard_prev a_last).2).trans hδ_sm)).1
      have hW2_eq : 2 * Γ_tot * W2 w =
          2 * (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 := by
        have hW2' : W2 w =
            (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 / Γ_tot := by
          simp only [W2, hlen, Γ_tot]
        rw [hW2']
        field_simp [hΓ_pos.ne']
      calc (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
          ≤ (2 * (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
              Hm d 2 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ s₁)
                (gRef d G R θ x (walkV G d a₀ x w) (s₁ - 1) (vtx x (walkV G d a₀ x w) s₁) σ) := by
            nlinarith [sq_nonneg (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ)]
        _ = 2 * Γ_tot * (W2 w * Hm d 2 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ s₁)
              (gRef d G R θ x (walkV G d a₀ x w) (s₁ - 1) (vtx x (walkV G d a₀ x w) s₁) σ)) := by
            rw [← hW2_eq]; ring
    · simp
  calc CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (s₁ - s₀) v
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          (∏ s ∈ Ico s₀ s₁, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 else 0)
      ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (s₁ - s₀) v (fun w => 2 * Γ_tot * Z w) :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mono hκ (s₁ - s₀) v hterm
    _ = 2 * Γ_tot * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (s₁ - s₀) v Z :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mul_const _ _ _ _
    _ ≤ 2 * Γ_tot * 2 := mul_le_mul_of_nonneg_left (hsup.trans hZv) (by positivity)
    _ = 4 * Γ_tot := by ring
    _ ≤ 4 * ((4 : ℝ) ^ (K * nbMax c0) * Real.exp (M2 * (Bc c0 K : ℝ))) :=
        mul_le_mul_of_nonneg_left hΓ_le (by norm_num)
    _ = 4 * (4 : ℝ) ^ (K * nbMax c0) * Real.exp (M2 * (Bc c0 K : ℝ)) := by ring

/-- Partial block reference product `W^0_{m, t}` for `blkStart θ m ≤ t ≤ blkStart θ (m + 1)`. -/
def blkW0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (w : List (Fin d)) (m t : ℕ)
    (σ : V → Bool) : ℝ :=
  ∏ s ∈ Ico (blkStart θ m) t, T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ

/-- The block containing step `s` (for `s < totLen θ`): `m < K` with `blkStart θ m ≤ s < blkStart θ (m + 1)`. -/
lemma exists_blk_of_lt_totLen {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s : ℕ} (hs : s < totLen θ) :
    ∃ m < K, blkStart θ m ≤ s ∧ s < blkStart θ (m + 1) := by
  have haux : ∀ n ≤ K, s < blkStart θ n → ∃ m < n, blkStart θ m ≤ s ∧ s < blkStart θ (m + 1) := by
    intro n hn
    induction n with
    | zero => rw [blkStart_zero]; intro h; omega
    | succ n ih =>
      intro hlt
      by_cases hle : blkStart θ n ≤ s
      · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
      · obtain ⟨m, hm, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨m, by omega, h1, h2⟩
  exact haux K le_rfl hs

/-- No-crossing predicate up to step `t` along `w`: every partial block reference product
up to step `t` is at most `2`. -/
def noCrossUpTo {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (t : ℕ)
    (w : List (Fin d)) : Prop :=
  ∀ m < K, ∀ r, blkStart θ m ≤ r → r ≤ min t (blkStart θ (m + 1)) →
    blkW0 G d R θ a₀ x w m r σ ≤ 2

/-- First crossing at step `t` (`1 ≤ t ≤ totLen θ`) while live through step `t - 1`. -/
def crossAt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (t : ℕ) (w : List (Fin d)) : Prop :=
  1 ≤ t ∧ t ≤ totLen θ ∧ liveUpToW G d c0 W O R θ a₀ x (w.take t) ∧
    noCrossUpTo G d R θ a₀ x σ (t - 1) w ∧ ¬ noCrossUpTo G d R θ a₀ x σ t w

lemma blkW0_take {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (w : List (Fin d)) {m t n : ℕ}
    (htn : t ≤ n) (hnw : n ≤ w.length) (σ : V → Bool) :
    blkW0 G d R θ a₀ x (w.take n) m t σ = blkW0 G d R θ a₀ x w m t σ := by
  unfold blkW0
  refine Finset.prod_congr rfl fun s hs => ?_
  have hs_lt : s < n := lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 htn
  rw [← walkV_take G d a₀ x w hnw, T0Ref_take G a₀ x (walkV G d a₀ x w) hs_lt σ]

lemma noCrossUpTo_take {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) {t n : ℕ}
    (htn : t ≤ n) {w : List (Fin d)} (hnw : n ≤ w.length) :
    noCrossUpTo G d R θ a₀ x σ t (w.take n) ↔ noCrossUpTo G d R θ a₀ x σ t w := by
  unfold noCrossUpTo
  refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun r =>
    forall_congr' fun _ => forall_congr' fun hr => ?_
  have hrn : r ≤ n := le_trans hr ((min_le_left _ _).trans htn)
  rw [blkW0_take G R θ a₀ x w hrn hnw σ]

lemma crossAt_take {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) {t : ℕ} {w : List (Fin d)} (htw : t ≤ w.length) :
    crossAt G d c0 W O R θ a₀ x σ t (w.take t) ↔ crossAt G d c0 W O R θ a₀ x σ t w := by
  unfold crossAt
  rw [List.take_take, Nat.min_self,
    noCrossUpTo_take G R θ a₀ x σ (by omega) htw,
    noCrossUpTo_take G R θ a₀ x σ le_rfl htw]

lemma T0Ref_mem_half_two_of_liveAt {d K : ℕ} (hd : 2 ≤ d)
    {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (σ : V → Bool)
    {w : List (Fin d)} {s : ℕ} (hs_len : s < w.length) (hsN : s < totLen θ)
    (hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s)) :
    (1 / 2 : ℝ) ≤ T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ ∧
      T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ ≤ 2 := by
  have hlen_ws : (w.take s).length = s := List.length_take_of_le (le_of_lt hs_len)
  have hlv_len : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s))
      (batOf R θ (w.take s).length) := by rwa [hlen_ws]
  have hup_s : liveUpToW G d c0 W O R θ a₀ x (w.take s) := by
    intro k' hk' hst'
    rw [hlen_ws] at hst'
    obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hsN
    have hk'_le : k' ≤ batOf R θ s := by
      by_contra hgt
      have h1 := batAt_end_le_start hc0 hR hθ (by omega : batOf R θ s < k') hk'
      omega
    exact hlv_s k' hk'_le
  have hrt_s : walkV G d a₀ x (w.take s) ∈ rtPre G a₀ x s := by
    have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_ws]; omega) hup_s
    rwa [hlen_ws] at this
  have hcard_s := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt_s le_rfl hsN hlv_s
  have hcard_ws : (kidsF G (prd a₀ (walkV G d a₀ x (w.take s)) (w.take s).length)
      (vtx x (walkV G d a₀ x (w.take s)) (w.take s).length)).card = d := by
    rwa [hlen_ws]
  have hj7_s := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ
    (w := w.take s) (by rw [hlen_ws]; exact hsN) hlv_len σ
  have htake_s1 : w.take (s + 1) = w.take s ++ [w[s]'hs_len] :=
    List.take_succ_eq_append_getElem hs_len
  have hT0_eq : T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ =
      T0Ref d G R θ a₀ x (walkV G d a₀ x (w.take s ++ [w[s]'hs_len])) s σ := by
    rw [← htake_s1, ← walkV_take G d a₀ x w (by omega : s + 1 ≤ w.length),
      T0Ref_take G a₀ x (walkV G d a₀ x w) (Nat.lt_succ_self s) σ]
  have hrew : T0Ref d G R θ a₀ x (walkV G d a₀ x (w.take s ++ [w[s]'hs_len])) s σ =
      T0Ref d G R θ a₀ x (walkV G d a₀ x (w.take s ++ [w[s]'hs_len])) (w.take s).length σ := by
    rw [hlen_ws]
  rw [hT0_eq, hrew,
    T0Ref_eq_T0D G (R := R) (θ := θ) a₀ x (w.take s) (w[s]'hs_len) σ hcard_ws]
  exact T0D_mem_half_two hd (hj7_s.2.1.trans hδ_sm)
    (fun j => (hj7_s.1 _ (childEquiv G d _ _ hcard_ws j).2).trans hδ_sm) (w[s]'hs_len)

open Classical in
/-- Backward induction over trailing blocks `K - d_rem, ..., K - 1` for the `m = 2` moment. -/
lemma cond_tail_prod_le {d K : ℕ} (hd : 2 ≤ d)
    {c0 C7 δ9_2 C9_2 : ℝ} (hc0 : 0 < c0) (hC7 : 0 ≤ C7) (hC9 : 0 ≤ C9_2)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_2 → (∀ w, |g w| ≤ δ9_2) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) - Hm d 2 a (Fd d g)| ≤
        C9_2 * (a ^ 2 + ∑ w, g w ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V) (W : V → ℝ) {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hsmall : C7 / Real.sqrt R ≤ min (deltaStep d) δ9_2)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (σ : V → Bool) :
    ∀ d_rem ≤ K, ∀ (v₀ : List (Fin d)), v₀.length = blkStart θ (K - d_rem) →
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (K - d_rem)) v₀
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          ∏ i ∈ Ico (K - d_rem) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) else 0) ≤
        (1 + 4 * (4 : ℝ) ^ (K * nbMax c0) *
          Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))) ^ d_rem := by
  have hκu := κUnif_isKernel (d := d) (by omega)
  set C_sq : ℝ := 4 * (4 : ℝ) ^ (K * nbMax c0) *
    Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))
  have hCsq_nn : 0 ≤ C_sq := by positivity
  intro d_rem
  induction d_rem with
  | zero =>
    intro _ v₀ hv₀
    simp only [Nat.sub_zero, pow_zero]
    have hK_eq : blkStart θ K = totLen θ := rfl
    rw [hK_eq, Nat.sub_self, SCProb.ex_zero', Finset.Ico_self, Finset.prod_empty]
    split_ifs <;> norm_num
  | succ d_rem ih =>
    intro hd_le v₀ hv₀
    set m := K - (d_rem + 1)
    have hm_lt : m < K := by omega
    have hm1 : m + 1 = K - d_rem := by omega
    have hτ_le : blkStart θ m ≤ blkStart θ (m + 1) := blkStart_mono θ (Nat.le_succ m)
    have hτ1_le : blkStart θ (m + 1) ≤ totLen θ := blkStart_mono θ hm_lt
    have hstep_split : totLen θ - blkStart θ m =
        (blkStart θ (m + 1) - blkStart θ m) + (totLen θ - blkStart θ (m + 1)) := by omega
    rw [hstep_split, CriticalCounting.HardCore.Walk.Entropy.ex_add]
    have hinner : ∀ u₁ : List (Fin d), u₁.length = blkStart θ (m + 1) - blkStart θ m →
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (m + 1)) (v₀ ++ u₁)
          (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
            ∏ i ∈ Ico m K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) else 0) ≤
        (1 + C_sq) ^ d_rem * (if liveUpToW G d c0 W O R θ a₀ x (v₀ ++ u₁) then
          1 + blkW0 G d R θ a₀ x (v₀ ++ u₁) m (blkStart θ (m + 1)) σ ^ 2 else 0) := by
      intro u₁ hu₁
      have hv1_len : (v₀ ++ u₁).length = blkStart θ (m + 1) := by simp [hv₀, hu₁]; omega
      have hIco : Ico m K = insert m (Ico (m + 1) K) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hcongr : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (m + 1))
            (v₀ ++ u₁)
            (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
              ∏ i ∈ Ico m K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) else 0) =
          (if liveUpToW G d c0 W O R θ a₀ x (v₀ ++ u₁) then
            1 + blkW0 G d R θ a₀ x (v₀ ++ u₁) m (blkStart θ (m + 1)) σ ^ 2 else 0) *
          CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (m + 1))
            (v₀ ++ u₁)
            (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
              ∏ i ∈ Ico (m + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) else 0) := by
        rw [← CriticalCounting.HardCore.Walk.Entropy.ex_mul_const]
        refine CriticalCounting.HardCore.Walk.Entropy.ex_congr _ _ fun u₂ _ => ?_
        have hpre_imp : liveUpToW G d c0 W O R θ a₀ x ((v₀ ++ u₁) ++ u₂) →
            liveUpToW G d c0 W O R θ a₀ x (v₀ ++ u₁) := fun h => by
          have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := (v₀ ++ u₁) ++ u₂)
            (m := (v₀ ++ u₁).length) (by simp) h
          rwa [List.take_left] at this
        by_cases h2 : liveUpToW G d c0 W O R θ a₀ x ((v₀ ++ u₁) ++ u₂)
        · have h1 := hpre_imp h2
          rw [if_pos h2, if_pos h2, if_pos h1, hIco, Finset.prod_insert (by simp)]
          have := blkW0_take G R θ a₀ x ((v₀ ++ u₁) ++ u₂) (m := m) (t := blkStart θ (m + 1))
            (n := (v₀ ++ u₁).length) (by omega) (by simp) σ
          rw [List.take_left] at this
          rw [this]
        · rw [if_neg h2, if_neg h2, mul_zero]
      rw [hcongr, mul_comm]
      have hih := ih (by omega) (v₀ ++ u₁) (by rwa [← hm1])
      rw [← hm1] at hih
      exact mul_le_mul_of_nonneg_right hih (by split_ifs <;> positivity)
    calc _ ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (m + 1) - blkStart θ m) v₀
            (fun w₁ => (1 + C_sq) ^ d_rem * (if liveUpToW G d c0 W O R θ a₀ x w₁ then
              1 + blkW0 G d R θ a₀ x w₁ m (blkStart θ (m + 1)) σ ^ 2 else 0)) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu _ _ hinner
      _ = (1 + C_sq) ^ d_rem *
            CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (m + 1) - blkStart θ m) v₀
              (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                1 + blkW0 G d R θ a₀ x w₁ m (blkStart θ (m + 1)) σ ^ 2 else 0) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_mul_const _ _ _ _
      _ ≤ (1 + C_sq) ^ d_rem * (1 + C_sq) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hadd : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                (blkStart θ (m + 1) - blkStart θ m) v₀
                (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                  1 + blkW0 G d R θ a₀ x w₁ m (blkStart θ (m + 1)) σ ^ 2 else 0) ≤
              CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                (blkStart θ (m + 1) - blkStart θ m) v₀ (fun _ => (1 : ℝ)) +
              CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                (blkStart θ (m + 1) - blkStart θ m) v₀
                (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                  blkW0 G d R θ a₀ x w₁ m (blkStart θ (m + 1)) σ ^ 2 else 0) := by
            rw [← SCProb.ex_add_fun]
            refine CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu _ _ fun u₁ _ => ?_
            split_ifs <;> linarith
          rw [CriticalCounting.HardCore.Walk.Entropy.ex_const hκu] at hadd
          have hsq : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                (blkStart θ (m + 1) - blkStart θ m) v₀
                (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                  blkW0 G d R θ a₀ x w₁ m (blkStart θ (m + 1)) σ ^ 2 else 0) ≤ C_sq :=
            ex_prod_T0_sq_le hd hc0 hC7 hC9 hJ7_spec hJ9_2 G hdeg (O := O) (W := W) hax hR
              hsmall hθ σ hτ_le hτ1_le v₀ hv₀
          linarith
      _ = (1 + C_sq) ^ (d_rem + 1) := by rw [pow_succ]

set_option maxHeartbeats 650000 in
open Classical in
/-- Backward induction over blocks `m = K, ..., h + 1`, then `[t, blkStart θ (h + 1))`:
conditional expectation of `1_{okBef} * J_K^2` given `crossAt v t` is bounded by a constant `C_cross`. -/
lemma cond_J_sq_of_crossAt {d K : ℕ} (hd : 2 ≤ d)
    {lamLo Cb c0 ρ κ C7 C8 δ9_2 C9_2 : ℝ} (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hC9 : 0 ≤ C9_2)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ8_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x →
      ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_2 → (∀ w, |g w| ≤ δ9_2) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) - Hm d 2 a (Fd d g)| ≤
        C9_2 * (a ^ 2 + ∑ w, g w ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hsmall : C7 / Real.sqrt (Rsc G d c0 W x) ≤ min (deltaStep d) δ9_2)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {t : ℕ} {v : List (Fin d)} (hv : v.length = t)
    (hcross : crossAt G d c0 W O (Rsc G d c0 W x) θ a₀ x σ t v) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - t) v
        (fun w => if liveUpToW G d c0 W O (Rsc G d c0 W x) θ a₀ x w then
          Jm G d lam (Rsc G d c0 W x) θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) ≤
      (2 + 32 * (1 + C8 * (1 + κ⁻¹)) ^ 2) ^ K *
        (1 + 4 * (4 : ℝ) ^ (K * nbMax c0) *
          Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))) ^ K := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hκu := κUnif_isKernel (d := d) (by omega)
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d :=
    (hsmall.trans (min_le_left _ _)).trans (deltaStep_le_deltaSmall hd)
  set A8 : ℝ := 1 + C8 * (1 + κ⁻¹)
  set B8 : ℝ := 2 + 32 * A8 ^ 2
  set C_sq : ℝ := 4 * (4 : ℝ) ^ (K * nbMax c0) *
    Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))
  have hA8_ge1 : 1 ≤ A8 := by
    unfold A8
    have : 0 ≤ C8 * (1 + κ⁻¹) := by positivity
    linarith
  have hB8_ge2 : 2 ≤ B8 := by unfold B8; nlinarith [sq_nonneg A8]
  have hCsq_nn : 0 ≤ C_sq := by positivity
  obtain ⟨ht1, htN, hlive_v, hnc_prev, hnc_curr⟩ := hcross
  rw [List.take_of_length_le hv.le] at hlive_v
  obtain ⟨h, hhK, hτ_lo, hτ_hi⟩ := exists_blk_of_lt_totLen hc0 hR hθ (by omega : t - 1 < totLen θ)
  have hlv_of_v : ∀ s < t,
      liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (v.take s)) (batOf R θ s) := by
    intro s hst
    obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ (by omega : s < totLen θ)
    intro k' hk'
    have hst_le := batAt_start_mono hc0 hR hθ hk' hk
    rw [← walkV_take G d a₀ x v (by omega : s ≤ v.length)]
    exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x v) (by omega) (by omega)).2
      (hlive_v k' (by omega) (by omega))
  -- `blkW0` at `t` in block `h` is at most `4` (since at `t - 1` it is `≤ 2` and `T0Ref (t - 1) ≤ 2`)
  have hW0_t_le4 : |blkW0 G d R θ a₀ x v h t σ| ≤ 4 := by
    have hprev_le2 : blkW0 G d R θ a₀ x v h (t - 1) σ ≤ 2 :=
      hnc_prev h hhK (t - 1) hτ_lo (by omega)
    have hprev_nn : 0 ≤ blkW0 G d R θ a₀ x v h (t - 1) σ := by
      unfold blkW0
      refine Finset.prod_nonneg fun s hs => ?_
      have hst : s < t := by have := (Finset.mem_Ico.1 hs).2; omega
      have hb := T0Ref_mem_half_two_of_liveAt hd hc0 hJ7_spec G hdeg hrow.dart hR hδ_sm hθ σ
        (by omega : s < v.length) (by omega) (hlv_of_v s hst)
      linarith [hb.1]
    have hlast_T0 : 0 ≤ T0Ref d G R θ a₀ x (walkV G d a₀ x v) (t - 1) σ ∧
        T0Ref d G R θ a₀ x (walkV G d a₀ x v) (t - 1) σ ≤ 2 := by
      have hb := T0Ref_mem_half_two_of_liveAt hd hc0 hJ7_spec G hdeg hrow.dart hR hδ_sm hθ σ
        (by omega : t - 1 < v.length) (by omega) (hlv_of_v (t - 1) (by omega))
      exact ⟨by linarith [hb.1], hb.2⟩
    have hsplit : blkW0 G d R θ a₀ x v h t σ =
        blkW0 G d R θ a₀ x v h (t - 1) σ * T0Ref d G R θ a₀ x (walkV G d a₀ x v) (t - 1) σ := by
      unfold blkW0
      have hIco : Ico (blkStart θ h) t = insert (t - 1) (Ico (blkStart θ h) (t - 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp), mul_comm]
    rw [hsplit, abs_of_nonneg (mul_nonneg hprev_nn hlast_T0.1)]
    nlinarith
  -- Pointwise bound on `Jm ^ 2` for any extension `v ++ u` of length `totLen θ` with `liveUpToW`
  have hpt_J : ∀ u : List (Fin d), u.length = totLen θ - t →
      (if liveUpToW G d c0 W O R θ a₀ x (v ++ u) then
        Jm G d lam R θ a₀ x (walkV G d a₀ x (v ++ u)) K σ ^ 2 else 0) ≤
      B8 ^ K * (if liveUpToW G d c0 W O R θ a₀ x (v ++ u) then
        (1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
            T0Ref d G R θ a₀ x (walkV G d a₀ x (v ++ u)) s σ) ^ 2) *
          ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x (v ++ u) i (blkStart θ (i + 1)) σ ^ 2)
        else 0) := by
    intro u hu
    split_ifs with hup
    · set w := v ++ u
      have hw_len : w.length = totLen θ := by simp [w, hv, hu]; omega
      have hrt : walkV G d a₀ x w ∈ rtPre G a₀ x (totLen θ) := by
        have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hrow.dart (by omega) hup
        rwa [hw_len] at this
      have hok : okBef G d c0 W O R θ a₀ x (walkV G d a₀ x w) (nBat R θ) :=
        (liveUpToW_totLen_iff G hc0 hR hθ W O a₀ x hw_len).1 hup
      have hblk_j8 : ∀ i < K, (blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1) ^ 2 ≤
          2 + 2 * A8 ^ 2 * blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2 := by
        intro i hi
        have hj8 := j8_on_block G hc0 hJ8_spec hdeg hrow hθ hrt hok hσ hi
        have hcoef_le : C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤
            C8 * (1 + κ⁻¹) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (pow_le_one₀ hρ0.le hρ1.le) (mul_exp_neg_le_inv hκ (Nat.cast_nonneg R))) hC8
        have hcoef_nn : 0 ≤ C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
          positivity
        have hW_abs := abs_le_one_add_mul_abs_of_sub_le hcoef_nn hj8
        have hW_abs' : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ| ≤
            A8 * |blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ| := by
          exact hW_abs.trans (mul_le_mul_of_nonneg_right (by unfold A8; linarith) (abs_nonneg _))
        have hsq : blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ ^ 2 ≤
            A8 ^ 2 * blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2 := by
          calc blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ ^ 2
              = |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ| ^ 2 := (sq_abs _).symm
            _ ≤ (A8 * |blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hW_abs' 2
            _ = A8 ^ 2 * blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2 := by
                rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ + 1)]
      -- Bound each factor `(blkW i - 1)^2` for `i < h`, `i = h`, `i > h`
      have hfactor : ∀ i ∈ range K,
          (blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1) ^ 2 ≤
            B8 * (if i < h then 1 else if i = h then
              1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
            else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) := by
        intro i hi
        have hiK : i < K := Finset.mem_range.1 hi
        have hb := hblk_j8 i hiK
        split_ifs with hlt heq
        · -- `i < h`: `blkW0 ≤ 2` by `hnc_prev`
          have hτi1 : blkStart θ (i + 1) ≤ t - 1 := by
            have := blkStart_mono θ (by omega : i + 1 ≤ h); omega
          have hW0_eq : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ =
              blkW0 G d R θ a₀ x v i (blkStart θ (i + 1)) σ := by
            have := blkW0_take G R θ a₀ x w (m := i) (t := blkStart θ (i + 1)) (n := t)
              (by omega) (by omega) σ
            simpa [w, hv] using this.symm
          have hW0_le2 : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ≤ 2 := by
            rw [hW0_eq]
            exact hnc_prev i hiK (blkStart θ (i + 1)) (blkStart_mono θ (Nat.le_succ i)) (by omega)
          have hW0_nn : 0 ≤ blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ := by
            unfold blkW0
            refine Finset.prod_nonneg fun s hs => ?_
            have hst : s < totLen θ := lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 (blkStart_mono θ hiK)
            have hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s) := by
              obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ hst
              intro k' hk'
              have hst_le := batAt_start_mono hc0 hR hθ hk' hk
              rw [← walkV_take G d a₀ x w (by omega : s ≤ w.length)]
              exact (chkAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x w) (by omega) (by omega)).2
                (hup k' (by omega) (by omega))
            have hb := T0Ref_mem_half_two_of_liveAt hd hc0 hJ7_spec G hdeg hrow.dart hR hδ_sm hθ σ
              (by omega : s < w.length) hst hlv_s
            linarith [hb.1]
          have hsq4 : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2 ≤ 4 := by nlinarith
          rw [mul_one]
          unfold B8
          nlinarith [sq_nonneg A8]
        · -- `i = h`: split `blkW0` at `t`
          subst heq
          have hsplit : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ =
              blkW0 G d R θ a₀ x v i t σ *
                ∏ s ∈ Ico t (blkStart θ (i + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ := by
            unfold blkW0
            rw [← Finset.prod_Ico_consecutive _ (by omega : blkStart θ i ≤ t) (by omega : t ≤ blkStart θ (i + 1))]
            refine congrArg₂ (fun a b : ℝ => a * b) ?_ rfl
            have := blkW0_take G R θ a₀ x w (m := i) (t := t) (n := t) le_rfl (by omega) σ
            simpa [w, hv, blkW0] using this.symm
          have hsq : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2 ≤
              16 * (∏ s ∈ Ico t (blkStart θ (i + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 := by
            rw [hsplit, mul_pow]
            have h16 : blkW0 G d R θ a₀ x v i t σ ^ 2 ≤ 16 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (blkW0 G d R θ a₀ x v i t σ)]
            exact mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
          unfold B8
          nlinarith [sq_nonneg A8, sq_nonneg (∏ s ∈ Ico t (blkStart θ (i + 1)),
            T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ)]
        · -- `i > h`
          unfold B8
          nlinarith [sq_nonneg A8, sq_nonneg (blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ)]
      -- Multiply over `i ∈ range K`
      have hJm_sq : Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 =
          ∏ i ∈ range K, (blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1) ^ 2 := by
        unfold Jm; rw [Finset.prod_pow]
      rw [hJm_sq]
      calc ∏ i ∈ range K, (blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1) ^ 2
          ≤ ∏ i ∈ range K, (B8 * (if i < h then 1 else if i = h then
              1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
            else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)) :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hfactor
        _ = B8 ^ K * ∏ i ∈ range K, (if i < h then 1 else if i = h then
              1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
            else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = B8 ^ K * ((1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
              T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
            ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)) := by
            refine congrArg (fun x : ℝ => B8 ^ K * x) ?_
            have hrange : range K = range h ∪ ({h} ∪ Ico (h + 1) K) := by
              ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_Ico]; omega
            rw [hrange, Finset.prod_union (by
              rw [Finset.disjoint_left]; intro i hi
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_Ico] at hi ⊢; omega),
              Finset.prod_union (by simp)]
            have h1 : ∏ i ∈ range h, (if i < h then (1 : ℝ) else if i = h then
                1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
                else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) = 1 :=
              Finset.prod_eq_one fun i hi => by simp [Finset.mem_range.1 hi]
            have h2 : ∏ i ∈ ({h} : Finset ℕ), (if i < h then (1 : ℝ) else if i = h then
                1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
                else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) =
                1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2 := by
              simp
            have h3 : ∏ i ∈ Ico (h + 1) K, (if i < h then (1 : ℝ) else if i = h then
                1 + (∏ s ∈ Ico t (blkStart θ (h + 1)), T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2
                else 1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) =
                ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2) :=
              Finset.prod_congr rfl fun i hi => by
                have := (Finset.mem_Ico.1 hi).1
                rw [if_neg (by omega), if_neg (by omega)]
            rw [h1, h2, h3, one_mul]
    · simp
  have hback := cond_tail_prod_le hd hc0 hC7 hC9 hJ7_spec hJ9_2 G hdeg O W hrow.dart hR hsmall hθ σ
  -- Combine `[t, blkStart θ (h + 1))` with `hback (K - (h + 1))`
  have ht_le_τ1 : t ≤ blkStart θ (h + 1) := by omega
  have hτ1_le_N : blkStart θ (h + 1) ≤ totLen θ := blkStart_mono θ hhK
  have hsplit_t : totLen θ - t = (blkStart θ (h + 1) - t) + (totLen θ - blkStart θ (h + 1)) := by omega
  calc CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - t) v
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0)
      ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - t) v
          (fun w => B8 ^ K * (if liveUpToW G d c0 W O R θ a₀ x w then
            (1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
              T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
            ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)
            else 0)) :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu _ _ hpt_J
    _ = B8 ^ K * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - t) v
          (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
            (1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
              T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
            ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)
            else 0) :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mul_const _ _ _ _
    _ ≤ B8 ^ K * ((1 + C_sq) ^ (K - (h + 1)) * (1 + C_sq)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hsplit_t, CriticalCounting.HardCore.Walk.Entropy.ex_add]
        have hinner : ∀ u₁ : List (Fin d), u₁.length = blkStart θ (h + 1) - t →
            CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (h + 1))
              (v ++ u₁)
              (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
                (1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                  T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
                ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)
                else 0) ≤
            (1 + C_sq) ^ (K - (h + 1)) * (if liveUpToW G d c0 W O R θ a₀ x (v ++ u₁) then
              1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                T0Ref d G R θ a₀ x (walkV G d a₀ x (v ++ u₁)) s σ) ^ 2 else 0) := by
          intro u₁ hu₁
          have hv1_len : (v ++ u₁).length = blkStart θ (h + 1) := by simp [hv, hu₁]; omega
          have hcongr : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                (totLen θ - blkStart θ (h + 1)) (v ++ u₁)
                (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
                  (1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ) ^ 2) *
                  ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)
                  else 0) =
              (if liveUpToW G d c0 W O R θ a₀ x (v ++ u₁) then
                1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                  T0Ref d G R θ a₀ x (walkV G d a₀ x (v ++ u₁)) s σ) ^ 2 else 0) *
              CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - blkStart θ (h + 1))
                (v ++ u₁)
                (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
                  ∏ i ∈ Ico (h + 1) K, (1 + blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ^ 2)
                  else 0) := by
            rw [← CriticalCounting.HardCore.Walk.Entropy.ex_mul_const]
            refine CriticalCounting.HardCore.Walk.Entropy.ex_congr _ _ fun u₂ _ => ?_
            have hpre_imp : liveUpToW G d c0 W O R θ a₀ x ((v ++ u₁) ++ u₂) →
                liveUpToW G d c0 W O R θ a₀ x (v ++ u₁) := fun h => by
              have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := (v ++ u₁) ++ u₂)
                (m := (v ++ u₁).length) (by simp) h
              rwa [List.take_left] at this
            by_cases h2 : liveUpToW G d c0 W O R θ a₀ x ((v ++ u₁) ++ u₂)
            · rw [if_pos h2, if_pos h2, if_pos (hpre_imp h2)]
              refine congrArg₂ (fun a b : ℝ => (1 + a ^ 2) * b) ?_ rfl
              refine Finset.prod_congr rfl fun s hs => ?_
              have hlt_s : s < (v ++ u₁).length := by have := (Finset.mem_Ico.1 hs).2; omega
              rw [← T0Ref_take G a₀ x (walkV G d a₀ x ((v ++ u₁) ++ u₂)) hlt_s σ, walkV_append_take]
            · rw [if_neg h2, if_neg h2, mul_zero]
          rw [hcongr, mul_comm]
          have hsub : K - (K - (h + 1)) = h + 1 := by omega
          have hbk := hback (K - (h + 1)) (by omega) (v ++ u₁) (by rw [hsub]; exact hv1_len)
          rw [hsub] at hbk
          exact mul_le_mul_of_nonneg_right hbk (by split_ifs <;> positivity)
        calc _ ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (h + 1) - t) v
                (fun w₁ => (1 + C_sq) ^ (K - (h + 1)) * (if liveUpToW G d c0 W O R θ a₀ x w₁ then
                  1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                    T0Ref d G R θ a₀ x (walkV G d a₀ x w₁) s σ) ^ 2 else 0)) :=
              CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu _ _ hinner
          _ = (1 + C_sq) ^ (K - (h + 1)) *
                CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (h + 1) - t) v
                  (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                    1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                      T0Ref d G R θ a₀ x (walkV G d a₀ x w₁) s σ) ^ 2 else 0) :=
              CriticalCounting.HardCore.Walk.Entropy.ex_mul_const _ _ _ _
          _ ≤ (1 + C_sq) ^ (K - (h + 1)) * (1 + C_sq) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hadd : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                    (blkStart θ (h + 1) - t) v
                    (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                      1 + (∏ s ∈ Ico t (blkStart θ (h + 1)),
                        T0Ref d G R θ a₀ x (walkV G d a₀ x w₁) s σ) ^ 2 else 0) ≤
                  CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (h + 1) - t) v
                    (fun _ => (1 : ℝ)) +
                  CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (blkStart θ (h + 1) - t) v
                    (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                      (∏ s ∈ Ico t (blkStart θ (h + 1)),
                        T0Ref d G R θ a₀ x (walkV G d a₀ x w₁) s σ) ^ 2 else 0) := by
                rw [← SCProb.ex_add_fun]
                refine CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu _ _ fun u₁ _ => ?_
                split_ifs <;> linarith
              rw [CriticalCounting.HardCore.Walk.Entropy.ex_const hκu] at hadd
              have hsq : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
                    (blkStart θ (h + 1) - t) v
                    (fun w₁ => if liveUpToW G d c0 W O R θ a₀ x w₁ then
                      (∏ s ∈ Ico t (blkStart θ (h + 1)),
                        T0Ref d G R θ a₀ x (walkV G d a₀ x w₁) s σ) ^ 2 else 0) ≤ C_sq :=
                ex_prod_T0_sq_le hd hc0 hC7 hC9 hJ7_spec hJ9_2 G hdeg (O := O) (W := W) hrow.dart hR
                  hsmall hθ σ ht_le_τ1 hτ1_le_N v hv
              linarith
    _ = B8 ^ K * (1 + C_sq) ^ (K - (h + 1) + 1) := by rw [pow_succ]
    _ ≤ B8 ^ K * (1 + C_sq) ^ K := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by omega)

end moment_m2

/-! ## Section 6: Large `R` — telescoping, clipping, `OST-L2`, crossing vs no-crossing -/

section large_R

open Classical

/-! ### Block index of `batAt`, `pathSum` range identity, `liveAtStep`, and `totC` -/

lemma batAt_blk_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).blk < K ∧
      blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start ∧
      (batAt R θ k).start + (batAt R θ k).len ≤ blkStart θ ((batAt R θ k).blk + 1) := by
  have hmem : batAt R θ k ∈ batches R θ := by
    unfold nBat at hk
    unfold batAt
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨h, _, hmem2⟩
  rw [List.mem_map] at hmem2
  rcases hmem2 with ⟨b, hb, hBeq⟩
  rw [List.mem_range] at hb
  rw [← hBeq]
  dsimp only
  have hbR : b * R < θ.1 h := by
    have hmul : (b + 1) * R ≤ θ.1 h + R - 1 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < R)).1 hb
    rw [Nat.add_mul, one_mul] at hmul
    omega
  refine ⟨h.2, Nat.le_add_right _ _, ?_⟩
  rw [blkStart_succ θ h.2, Fin.eta]
  omega

lemma blk_of_batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m s : ℕ} (hm : m < K)
    (hs1 : blkStart θ m ≤ s) (hs2 : s < blkStart θ (m + 1)) :
    (batAt R θ (batOf R θ s)).blk = m := by
  have hsN : s < totLen θ := lt_of_lt_of_le hs2 (blkStart_mono θ hm)
  obtain ⟨hk, hst, hend⟩ := batOf_mem hc0 hR hθ hsN
  obtain ⟨hblkK, hlo, hhi⟩ := batAt_blk_bounds hc0 hR hθ hk
  rcases lt_trichotomy (batAt R θ (batOf R θ s)).blk m with hlt | heq | hgt
  · have := blkStart_mono θ (by omega : (batAt R θ (batOf R θ s)).blk + 1 ≤ m)
    omega
  · exact heq
  · have := blkStart_mono θ (by omega : m + 1 ≤ (batAt R θ (batOf R θ s)).blk)
    omega

lemma pathSum_eq_sum_range {α : Type*} [Fintype α] (X : List α → α → ℝ) (w : List α) :
    SCProb.pathSum X w =
      ∑ s ∈ range w.length, if h : s < w.length then X (w.take s) (w[s]'h) else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [SCProb.pathSum_concat, ih,
      show range (w ++ [a]).length = range (w.length + 1) by simp,
      Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hlt : s < w.length := Finset.mem_range.1 hs
      rw [dif_pos hlt, dif_pos (by simp; omega), List.take_append_of_le_length (le_of_lt hlt),
        List.getElem_append_left hlt]
    · rw [dif_pos (by simp), List.take_left, List.getElem_append_right le_rfl]
      simp

lemma pathSum_take_sub {α : Type*} [Fintype α] (X : List α → α → ℝ) (w : List α) {a b : ℕ}
    (hab : a ≤ b) (hbw : b ≤ w.length) :
    SCProb.pathSum X (w.take b) - SCProb.pathSum X (w.take a) =
      ∑ s ∈ Ico a b, if h : s < w.length then X (w.take s) (w[s]'h) else 0 := by
  rw [pathSum_eq_sum_range, pathSum_eq_sum_range,
    show range (w.take b).length = range b by rw [List.length_take_of_le hbw],
    show range (w.take a).length = range a by rw [List.length_take_of_le (hab.trans hbw)]]
  have hsplit : range b = range a ∪ Ico a b := by
    ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (range a) (Ico a b) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega
  have heq_b : ∀ s ∈ range b,
      (if h : s < (w.take b).length then X ((w.take b).take s) ((w.take b)[s]'h) else 0) =
        if h : s < w.length then X (w.take s) (w[s]'h) else 0 := by
    intro s hs
    have hsb : s < b := Finset.mem_range.1 hs
    rw [dif_pos (by rw [List.length_take_of_le hbw]; exact hsb), dif_pos (by omega),
      List.take_take, Nat.min_eq_left (le_of_lt hsb), List.getElem_take]
  have heq_a : ∀ s ∈ range a,
      (if h : s < (w.take a).length then X ((w.take a).take s) ((w.take a)[s]'h) else 0) =
        if h : s < w.length then X (w.take s) (w[s]'h) else 0 := by
    intro s hs
    have hsa : s < a := Finset.mem_range.1 hs
    rw [dif_pos (by rw [List.length_take_of_le (hab.trans hbw)]; exact hsa), dif_pos (by omega),
      List.take_take, Nat.min_eq_left (le_of_lt hsa), List.getElem_take]
  rw [Finset.sum_congr rfl heq_b, Finset.sum_congr rfl heq_a, hsplit,
    Finset.sum_union hdisj, add_sub_cancel_left]

lemma mul_exp_neg_le_four_div_sq {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    R * Real.exp (-(η * R)) ≤ 4 / (η ^ 2 * R) := by
  have hx : 0 ≤ η * R / 2 := by positivity
  have h1 : η * R / 2 ≤ Real.exp (η * R / 2) := by linarith [Real.add_one_le_exp (η * R / 2)]
  have h2 : (η * R / 2) ^ 2 ≤ Real.exp (η * R) := by
    have he : Real.exp (η * R) = Real.exp (η * R / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [he]
    exact pow_le_pow_left₀ hx h1 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hsq : (η * R / 2) ^ 2 = η ^ 2 * R ^ 2 / 4 := by ring
  linarith

lemma avgPar_le_const_add {c0 : ℝ} {K R : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {F G : RPar K (nbMax c0) → ℝ} (hFG : ∀ θ ∈ parSet c0 K R, F θ ≤ A + G θ) :
    avgPar c0 K R F ≤ A + avgPar c0 K R G := by
  unfold avgPar
  by_cases hcard : (parSet c0 K R).card = 0
  · simp [hcard, hA]
  · have hpos : (0 : ℝ) < ((parSet c0 K R).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    calc ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, F θ
        ≤ ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, (A + G θ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hFG) (by positivity)
      _ = ((parSet c0 K R).card : ℝ)⁻¹ * (((parSet c0 K R).card : ℝ) * A +
            ∑ θ ∈ parSet c0 K R, G θ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = A + ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, G θ := by
          field_simp [hpos.ne']

/-- Step-level liveness along a `Fin d` word: all batches up to `batOf R θ s` pass `chkAt`. -/
def liveAtStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (w : List (Fin d)) (s : ℕ) : Prop :=
  liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x w) (batOf R θ s)

lemma liveAtStep_take {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {w : List (Fin d)} {s m : ℕ}
    (hsN : s < totLen θ) (hsm : s ≤ m) (hmw : m ≤ w.length) :
    liveAtStep G d c0 W O R θ a₀ x (w.take m) s ↔ liveAtStep G d c0 W O R θ a₀ x w s := by
  unfold liveAtStep
  obtain ⟨hk, hst, _⟩ := batOf_mem hc0 hR hθ hsN
  rw [← walkV_take G d a₀ x w hmw]
  exact liveAt_take G hc0 hR hθ W O a₀ x (walkV G d a₀ x w) hk (by omega)

lemma liveAtStep_of_liveUpToW {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {w : List (Fin d)} {s t : ℕ}
    (hst : s < t) (htN : t ≤ totLen θ) (htw : t ≤ w.length)
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take t)) :
    liveAtStep G d c0 W O R θ a₀ x w s := by
  rw [← liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) (le_of_lt hst) htw]
  obtain ⟨hk, hk_lo, _⟩ := batOf_mem hc0 hR hθ (by omega : s < totLen θ)
  intro k' hk'
  have hmono := batAt_start_mono hc0 hR hθ hk' hk
  exact hup k' (by omega) (by rw [List.length_take_of_le htw]; omega)

lemma liveUpToW_of_liveAtStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) {w : List (Fin d)}
    (hwN : w.length < totLen θ) (hlv : liveAtStep G d c0 W O R θ a₀ x w w.length) :
    liveUpToW G d c0 W O R θ a₀ x w := by
  intro k' hk' hst'
  obtain ⟨hk, _, _⟩ := batOf_mem hc0 hR hθ hwN
  have hk'_le : k' ≤ batOf R θ w.length := by
    by_contra hgt
    have := batAt_end_le_start hc0 hR hθ (by omega : batOf R θ w.length < k') hk'
    have := (batOf_mem hc0 hR hθ hwN).2.2
    omega
  exact hlv k' hk'_le

lemma cStep_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ)
    (σ : V → Bool) : 0 ≤ cStep d G h R θ a₀ x u s σ := by
  unfold cStep
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

open Classical in
/-- Total accumulated truncated message squares along live steps of a route `w`. -/
def totC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) : ℝ :=
  ∑ s ∈ range (totLen θ),
    if liveAtStep G d c0 W O R θ a₀ x w s then
      cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ
    else 0

lemma totC_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) :
    0 ≤ totC G d c0 W O h R θ a₀ x σ w := by
  unfold totC
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact cStep_nonneg G d h R θ a₀ x _ s σ
  · exact le_rfl

lemma cStep_le_of_liveAtStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : ℝ) (σ : V → Bool) {w : List (Fin d)} {s : ℕ} (hs_len : s ≤ w.length) (hsN : s < totLen θ)
    (hlv : liveAtStep G d c0 W O R θ a₀ x w s) :
    cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ ≤ ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by
  have hlen_ws : (w.take s).length = s := List.length_take_of_le hs_len
  have hlv_ws : liveAtStep G d c0 W O R θ a₀ x (w.take s) s :=
    (liveAtStep_take G hc0 hR hθ W O a₀ x hsN le_rfl hs_len).2 hlv
  have hlv_len : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s))
      (batOf R θ (w.take s).length) := by
    unfold liveAtStep at hlv_ws; rwa [hlen_ws]
  have hup_ws : liveUpToW G d c0 W O R θ a₀ x (w.take s) :=
    liveUpToW_of_liveAtStep G hc0 hR hθ W O a₀ x (by rw [hlen_ws]; exact hsN)
      (by unfold liveAtStep; exact hlv_len)
  have hrt_ws : walkV G d a₀ x (w.take s) ∈ rtPre G a₀ x s := by
    have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_ws]; omega) hup_ws
    rwa [hlen_ws] at this
  have hcard_ws := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt_ws le_rfl hsN hlv_ws
  have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ
    (w := w.take s) (by rw [hlen_ws]; exact hsN) hlv_len σ
  rw [hlen_ws] at hj7
  have hc_eq : cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ =
      cStep d G h R θ a₀ x (walkV G d a₀ x (w.take s)) s σ := by
    rw [← walkV_take G d a₀ x w hs_len, cStep_take G h a₀ x (walkV G d a₀ x w) le_rfl σ]
  rw [hc_eq]
  unfold cStep
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hsq : (C7 / Real.sqrt R) ^ 2 = C7 ^ 2 / (R : ℝ) := by
    rw [div_pow, Real.sq_sqrt hR_pos.le]
  have hb2 : sharpH h (bRef d G R θ a₀ x (walkV G d a₀ x (w.take s)) s σ) ^ 2 ≤ C7 ^ 2 / (R : ℝ) := by
    rw [← hsq]
    exact pow_le_pow_left₀ (sharpH_nonneg _ _) ((sharpH_le_abs _ _).trans hj7.2.2) 2
  have hg2 : ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x (w.take s)) s)
        (vtx x (walkV G d a₀ x (w.take s)) s),
        sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s)) s y σ) ^ 2 ≤
      (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by
    calc _ ≤ ∑ _y ∈ kidsF G (prd a₀ (walkV G d a₀ x (w.take s)) s)
              (vtx x (walkV G d a₀ x (w.take s)) s), (C7 ^ 2 / (R : ℝ)) :=
          Finset.sum_le_sum fun y hy => by
            rw [← hsq]
            exact pow_le_pow_left₀ (sharpH_nonneg _ _) ((sharpH_le_abs _ _).trans (hj7.1 y hy)) 2
      _ = (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by simp [hcard_ws]
  have hsum_eq : C7 ^ 2 / (R : ℝ) + (d : ℝ) * (C7 ^ 2 / (R : ℝ)) =
      ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by ring
  linarith

lemma totC_le_const {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : ℝ) (σ : V → Bool) {w : List (Fin d)} (hw : w.length = totLen θ) :
    totC G d c0 W O h R θ a₀ x σ w ≤ (Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2 := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hterm : ∀ s ∈ range (totLen θ),
      (if liveAtStep G d c0 W O R θ a₀ x w s then
        cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0) ≤
      ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by
    intro s hs
    have hsN : s < totLen θ := Finset.mem_range.1 hs
    split_ifs with hlv
    · exact cStep_le_of_liveAtStep G hd hc0 hJ7_spec hdeg hax hR hθ h σ (by omega) hsN hlv
    · positivity
  calc totC G d c0 W O h R θ a₀ x σ w
      ≤ ∑ _s ∈ range (totLen θ), (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (totLen θ : ℝ) * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) := by simp
    _ ≤ ((Bc c0 K : ℝ) * (R : ℝ)) * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast totLen_le_Bc_mul hc0 hR hθ
    _ = (Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2 := by field_simp [hR_pos.ne']

lemma range_totLen_eq_biUnion {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    range (totLen θ) =
      (range (nBat R θ)).biUnion (fun k => Ico (batAt R θ k).start
        ((batAt R θ k).start + (batAt R θ k).len)) := by
  ext s
  simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · intro hs
    obtain ⟨hk, h1, h2⟩ := batOf_mem hc0 hR hθ hs
    exact ⟨batOf R θ s, hk, h1, h2⟩
  · rintro ⟨k, hk, _, h2⟩
    exact lt_of_lt_of_le h2 (batAt_end_le_totLen hc0 hR hθ hk)

open Classical in
lemma ex_totC_le_rhs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : ℝ) (σ : V → Bool) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (totC G d c0 W O h R θ a₀ x σ) ≤
      ∑ k ∈ range (nBat R θ),
        ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
          ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0) := by
  have hκu := κUnif_isKernel (d := d) (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(range (nBat R θ)) : Set ℕ)
      (fun k => Ico (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Ico] at hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := batAt_end_le_start hc0 hR hθ hlt hk₂; omega
    · have := batAt_end_le_start hc0 hR hθ hgt hk₁; omega
  have htot_eq : ∀ w : List (Fin d),
      totC G d c0 W O h R θ a₀ x σ w =
        ∑ k ∈ range (nBat R θ),
          ∑ s ∈ Ico (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
            if liveAtStep G d c0 W O R θ a₀ x w s then
              cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0 := by
    intro w
    unfold totC
    rw [range_totLen_eq_biUnion hc0 hR hθ, Finset.sum_biUnion hdisj]
  rw [show totC G d c0 W O h R θ a₀ x σ = fun w =>
        ∑ k ∈ range (nBat R θ),
          ∑ s ∈ Ico (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
            if liveAtStep G d c0 W O R θ a₀ x w s then
              cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0 from funext htot_eq]
  rw [CriticalCounting.HardCore.Walk.Entropy.ex_sum]
  refine Finset.sum_le_sum fun k hk_mem => ?_
  have hk : k < nBat R θ := Finset.mem_range.1 hk_mem
  set startK := (batAt R θ k).start
  set endK := (batAt R θ k).start + (batAt R θ k).len
  have hend_le : endK ≤ totLen θ := batAt_end_le_totLen hc0 hR hθ hk
  have hsplit : totLen θ = endK + (totLen θ - endK) := by omega
  rw [hsplit, CriticalCounting.HardCore.Walk.Entropy.ex_add]
  have hinner : ∀ u₁ : List (Fin d), u₁.length = endK →
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - endK) ([] ++ u₁)
        (fun w => ∑ s ∈ Ico startK endK,
          if liveAtStep G d c0 W O R θ a₀ x w s then
            cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0) ≤
      if liveUpToW G d c0 W O R θ a₀ x ([] ++ u₁) then
        ∑ s ∈ Icc startK endK, cStep d G h R θ a₀ x (walkV G d a₀ x ([] ++ u₁)) s σ else 0 := by
    intro u₁ hu₁
    simp only [List.nil_append]
    have hconst : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - endK) u₁
          (fun w => ∑ s ∈ Ico startK endK,
            if liveAtStep G d c0 W O R θ a₀ x w s then
              cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0) =
        if liveUpToW G d c0 W O R θ a₀ x u₁ then
          ∑ s ∈ Ico startK endK, cStep d G h R θ a₀ x (walkV G d a₀ x u₁) s σ else 0 := by
      have hcg := CriticalCounting.HardCore.Walk.Entropy.ex_congr (κ := κUnif d)
        (totLen θ - endK) u₁ (F := fun w => ∑ s ∈ Ico startK endK,
          if liveAtStep G d c0 W O R θ a₀ x w s then
            cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0)
        (F' := fun _ => if liveUpToW G d c0 W O R θ a₀ x u₁ then
          ∑ s ∈ Ico startK endK, cStep d G h R θ a₀ x (walkV G d a₀ x u₁) s σ else 0) fun u₂ hu₂ => by
          have hbat_eq : ∀ s ∈ Ico startK endK,
              (if liveAtStep G d c0 W O R θ a₀ x (u₁ ++ u₂) s then
                cStep d G h R θ a₀ x (walkV G d a₀ x (u₁ ++ u₂)) s σ else 0) =
              if liveUpToW G d c0 W O R θ a₀ x u₁ then
                cStep d G h R θ a₀ x (walkV G d a₀ x u₁) s σ else 0 := by
            intro s hs
            have hs1 := (Finset.mem_Ico.1 hs).1
            have hs2 := (Finset.mem_Ico.1 hs).2
            have hbo : batOf R θ s = k := batOf_eq_of_mem hc0 hR hθ hk hs1 hs2
            have hlv_iff : liveAtStep G d c0 W O R θ a₀ x (u₁ ++ u₂) s ↔
                liveUpToW G d c0 W O R θ a₀ x u₁ := by
              have h1 := liveAtStep_take G hc0 hR hθ W O a₀ x (w := u₁ ++ u₂) (s := s) (m := endK)
                (lt_of_lt_of_le hs2 hend_le) (le_of_lt hs2) (by simp [hu₁])
              rw [← hu₁, List.take_left] at h1
              rw [← h1]
              unfold liveAtStep
              rw [hbo, ← liveUpToW_batEnd_iff G hc0 hR hθ W O a₀ x hk hu₁]
            have hc_eq : cStep d G h R θ a₀ x (walkV G d a₀ x (u₁ ++ u₂)) s σ =
                cStep d G h R θ a₀ x (walkV G d a₀ x u₁) s σ := by
              rw [← walkV_append_take G d a₀ x u₁ u₂]
              exact (cStep_take G h a₀ x (walkV G d a₀ x (u₁ ++ u₂)) (by omega) σ).symm
            rw [hc_eq]
            simp only [hlv_iff]
          rw [Finset.sum_congr rfl hbat_eq]
          by_cases hup : liveUpToW G d c0 W O R θ a₀ x u₁
          · simp [hup]
          · simp [hup]
      rw [hcg, CriticalCounting.HardCore.Walk.Entropy.ex_const hκu]
    rw [hconst]
    split_ifs
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Icc_self) fun s _ _ =>
        cStep_nonneg G d h R θ a₀ x _ s σ
    · exact le_rfl
  calc CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) endK []
        (fun w' => CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - endK) w'
          (fun w => ∑ s ∈ Ico startK endK,
            if liveAtStep G d c0 W O R θ a₀ x w s then
              cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0))
      ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) endK []
          (fun w' => if liveUpToW G d c0 W O R θ a₀ x w' then
            ∑ s ∈ Icc startK endK, cStep d G h R θ a₀ x (walkV G d a₀ x w') s σ else 0) :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu endK [] hinner
    _ = ∑ u ∈ rtPre G a₀ x endK, ((d : ℝ)⁻¹) ^ endK *
          (if ∀ k' < nBat R θ, (batAt R θ k').start < endK → chkAt G d c0 W O R θ a₀ x u k' then
            ∑ s ∈ Icc startK endK, cStep d G h R θ a₀ x u s σ else 0) :=
        ex_κUnif_eq_rtPre_sum G (d := d) hc0 hR hθ W O hax hend_le
          (fun u => ∑ s ∈ Icc startK endK, cStep d G h R θ a₀ x u s σ)
    _ = ∑ u ∈ rtPre G a₀ x endK, ((d : ℝ)⁻¹) ^ endK *
          (if liveAt G d c0 W O R θ a₀ x u k then
            ∑ s ∈ Icc startK endK, cStep d G h R θ a₀ x u s σ else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : (∀ k' < nBat R θ, (batAt R θ k').start < endK → chkAt G d c0 W O R θ a₀ x u k') ↔
            liveAt G d c0 W O R θ a₀ x u k := by
          unfold liveAt
          constructor
          · intro hall k' hk'
            have h1 := batAt_start_mono hc0 hR hθ hk' hk
            have h2 := (batAt_props hc0 hR hθ hk).1
            exact hall k' (by omega) (by omega)
          · intro hlv k' hk' hst'
            have hle : k' ≤ k := by
              by_contra hgt
              have := batAt_end_le_start hc0 hR hθ (by omega : k < k') hk'
              omega
            exact hlv k' hle
        simp only [hiff]

lemma blkW0_nonneg_of_liveUpToW {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (σ : V → Bool)
    {w : List (Fin d)} {m t : ℕ} (htw : t ≤ w.length) (htN : t ≤ totLen θ)
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take t)) :
    0 ≤ blkW0 G d R θ a₀ x w m t σ := by
  unfold blkW0
  refine Finset.prod_nonneg fun s hs => ?_
  have hst : s < t := (Finset.mem_Ico.1 hs).2
  have hlv_w : liveAtStep G d c0 W O R θ a₀ x w s :=
    liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hst htN htw hup
  have hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s) :=
    (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (by omega)).2 hlv_w
  have hb := T0Ref_mem_half_two_of_liveAt hd hc0 hJ7_spec G hdeg hax hR hδ_sm hθ σ
    (by omega) (by omega) hlv_s
  linarith [hb.1]

/-! ### Predictable `vProc` recurrence and `L^2` bound -/

open Classical in
def vProc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) : ℕ → ℝ
  | 0 => 0
  | s + 1 => (2 / 3 : ℝ) * vProc G d c0 W O h R θ a₀ x σ w s +
      if liveAtStep G d c0 W O R θ a₀ x w s then
        Cg d * ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
          sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ)
      else 0

lemma vProc_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) (s : ℕ) :
    0 ≤ vProc G d c0 W O h R θ a₀ x σ w s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    unfold vProc
    refine add_nonneg (by linarith) ?_
    split_ifs
    · exact mul_nonneg (Cg_pos d).le (Finset.sum_nonneg fun _ _ => sharpH_nonneg _ _)
    · exact le_rfl

lemma vProc_take {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (h : ℝ) (a₀ x : V) (σ : V → Bool)
    {w : List (Fin d)} {s m : ℕ} (hsm : s ≤ m) (hmw : m ≤ w.length) (hsN : s ≤ totLen θ) :
    vProc G d c0 W O h R θ a₀ x σ (w.take m) s = vProc G d c0 W O h R θ a₀ x σ w s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold vProc
    rw [ih (by omega) (by omega)]
    congr 1
    have hlv := liveAtStep_take G hc0 hR hθ W O a₀ x (w := w) (s := s) (m := m)
      (by omega) (by omega) hmw
    have hprd : prd a₀ (walkV G d a₀ x (w.take m)) s = prd a₀ (walkV G d a₀ x w) s := by
      rw [← walkV_take G d a₀ x w hmw, prd_take a₀ (walkV G d a₀ x w) (by omega)]
    have hvtx : vtx x (walkV G d a₀ x (w.take m)) s = vtx x (walkV G d a₀ x w) s := by
      rw [← walkV_take G d a₀ x w hmw, vtx_take x (walkV G d a₀ x w) (by omega)]
    have hg : ∀ y, gRef d G R θ x (walkV G d a₀ x (w.take m)) s y σ =
        gRef d G R θ x (walkV G d a₀ x w) s y σ := fun y => by
      rw [← walkV_take G d a₀ x w hmw, gRef_take G x (walkV G d a₀ x w) (by omega)]
    simp only [hlv, hprd, hvtx, hg]

lemma abs_aRef_le_vProc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool)
    {w : List (Fin d)} {s : ℕ} (hsw : s ≤ w.length) (hsN : s ≤ totLen θ)
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take s)) :
    |aRef d G R θ a₀ x (walkV G d a₀ x w) σ s| ≤
      Ca d * h + vProc G d c0 W O h R θ a₀ x σ w s := by
  induction s with
  | zero =>
    simp only [aRef, abs_zero, vProc, add_zero]
    exact mul_nonneg (Ca_pos hd).le hh
  | succ s ih =>
    have hup_s : liveUpToW G d c0 W O R θ a₀ x (w.take s) := by
      have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := w.take (s + 1)) (m := s)
        (by rw [List.length_take_of_le hsw]; omega) hup
      rwa [List.take_take, Nat.min_eq_left (Nat.le_succ s)] at this
    have hih := ih (by omega) (by omega) hup_s
    have hlv_w : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x (Nat.lt_succ_self s) hsN hsw hup
    have hlv_ws : liveAtStep G d c0 W O R θ a₀ x (w.take s) s :=
      (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (by omega)).2 hlv_w
    have hlen_ws : (w.take s).length = s := List.length_take_of_le (by omega)
    have hlv_len : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s))
        (batOf R θ (w.take s).length) := by
      unfold liveAtStep at hlv_ws; rwa [hlen_ws]
    have hrt_ws : walkV G d a₀ x (w.take s) ∈ rtPre G a₀ x s := by
      have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_ws]; omega) hup_s
      rwa [hlen_ws] at this
    have hcard_s := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt_ws le_rfl (by omega) hlv_ws
    have hcard_ws : (kidsF G (prd a₀ (walkV G d a₀ x (w.take s)) (w.take s).length)
        (vtx x (walkV G d a₀ x (w.take s)) (w.take s).length)).card = d := by
      rwa [hlen_ws]
    have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ
      (w := w.take s) (by rw [hlen_ws]; omega) hlv_len σ
    have htake_s1 : w.take (s + 1) = w.take s ++ [w[s]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have ha_next_eq : aRef d G R θ a₀ x (walkV G d a₀ x w) σ (s + 1) =
        aNextD d (aRef d G R θ a₀ x (walkV G d a₀ x (w.take s)) σ (w.take s).length)
          (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length
            (childEquiv G d _ _ hcard_ws j).1 σ) (w[s]'(by omega)) := by
      have h1 : aRef d G R θ a₀ x (walkV G d a₀ x w) σ (s + 1) =
          aRef d G R θ a₀ x (walkV G d a₀ x (w.take s ++ [w[s]'(by omega)])) σ ((w.take s).length + 1) := by
        rw [hlen_ws, ← htake_s1, ← walkV_take G d a₀ x w hsw,
          aRef_take G a₀ x (walkV G d a₀ x w) σ le_rfl]
      rw [h1]
      exact aRef_succ_eq_aNextD G a₀ x (w.take s) (w[s]'(by omega)) σ hcard_ws
    rw [ha_next_eq]
    have hcontr := aNextD_contr hd (deltaSmall_pos hd).le deltaSmall_le_ten
      (hj7.2.1.trans hδ_sm) (fun j => (hj7.1 _ (childEquiv G d _ _ hcard_ws j).2).trans hδ_sm)
      (w[s]'(by omega))
    have ha_ws_eq : aRef d G R θ a₀ x (walkV G d a₀ x (w.take s)) σ (w.take s).length =
        aRef d G R θ a₀ x (walkV G d a₀ x w) σ s := by
      rw [hlen_ws, ← walkV_take G d a₀ x w (by omega), aRef_take G a₀ x (walkV G d a₀ x w) σ le_rfl]
    have hsum_g : ∑ j : Fin d, |gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length
          (childEquiv G d _ _ hcard_ws j).1 σ| ≤
        (d : ℝ) * h + ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
          sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ) := by
      have hbij : ∑ j : Fin d, sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length
            (childEquiv G d _ _ hcard_ws j).1 σ) =
          ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
            sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ) := by
        rw [Equiv.sum_comp (childEquiv G d _ _ hcard_ws)
          (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length y.1 σ)),
          Finset.sum_coe_sort (kidsF G (prd a₀ (walkV G d a₀ x (w.take s)) (w.take s).length)
            (vtx x (walkV G d a₀ x (w.take s)) (w.take s).length))
            (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length y σ))]
        have hprd : prd a₀ (walkV G d a₀ x (w.take s)) (w.take s).length =
            prd a₀ (walkV G d a₀ x w) s := by
          rw [hlen_ws, ← walkV_take G d a₀ x w (by omega), prd_take a₀ (walkV G d a₀ x w) (by omega)]
        have hvtx : vtx x (walkV G d a₀ x (w.take s)) (w.take s).length =
            vtx x (walkV G d a₀ x w) s := by
          rw [hlen_ws, ← walkV_take G d a₀ x w (by omega), vtx_take x (walkV G d a₀ x w) (by omega)]
        rw [hprd, hvtx]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hlen_ws, ← walkV_take G d a₀ x w (by omega), gRef_take G x (walkV G d a₀ x w) le_rfl]
      rw [← hbij]
      calc ∑ j : Fin d, |gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length
              (childEquiv G d _ _ hcard_ws j).1 σ|
          ≤ ∑ j : Fin d, (h + sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s)) (w.take s).length
              (childEquiv G d _ _ hcard_ws j).1 σ)) :=
            Finset.sum_le_sum fun j _ => abs_le_add_sharpH hh _
        _ = (d : ℝ) * h + ∑ j : Fin d, sharpH h (gRef d G R θ x (walkV G d a₀ x (w.take s))
              (w.take s).length (childEquiv G d _ _ hcard_ws j).1 σ) := by
            rw [Finset.sum_add_distrib]; simp
    unfold vProc
    rw [if_pos hlv_w, ha_ws_eq]
    rw [ha_ws_eq] at hcontr
    have hCa : (2 / 3 : ℝ) * Ca d + Cg d * (d : ℝ) = Ca d := by unfold Ca; ring
    have hCg : (2 : ℝ) ^ (d + 1) = Cg d := rfl
    rw [hCg] at hcontr
    have hCg0 := (Cg_pos d).le
    nlinarith [hcontr, hih, hsum_g, hCa, hCg0]

lemma sum_vProc_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} {c0 : ℝ} (hc0 : 0 < c0)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : ℝ) (σ : V → Bool) {w : List (Fin d)} (hw : w.length = totLen θ) :
    ∑ s ∈ range (totLen θ + 1), vProc G d c0 W O h R θ a₀ x σ w s ^ 2 ≤
      9 * Cg d ^ 2 * (d : ℝ) * totC G d c0 W O h R θ a₀ x σ w := by
  set N := totLen θ
  set v : ℕ → ℝ := vProc G d c0 W O h R θ a₀ x σ w
  set q : ℕ → ℝ := fun s =>
    if liveAtStep G d c0 W O R θ a₀ x w s then
      Cg d * ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
        sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ)
    else 0
  have hrec : ∀ s, v (s + 1) ^ 2 ≤ (2 / 3 : ℝ) * v s ^ 2 + 3 * q s ^ 2 := fun s => by
    have heq : v (s + 1) = (2 / 3 : ℝ) * v s + q s := rfl
    rw [heq]
    nlinarith [sq_nonneg (v s - 3 * q s)]
  have hsum_step : ∑ s ∈ range N, v (s + 1) ^ 2 ≤
      (2 / 3 : ℝ) * ∑ s ∈ range N, v s ^ 2 + 3 * ∑ s ∈ range N, q s ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hrec s
  have hshift : ∑ s ∈ range (N + 1), v s ^ 2 = ∑ s ∈ range N, v (s + 1) ^ 2 := by
    rw [Finset.sum_range_succ']
    have hv0 : v 0 = 0 := rfl
    simp [hv0]
  have hle_succ : ∑ s ∈ range N, v s ^ 2 ≤ ∑ s ∈ range (N + 1), v s ^ 2 := by
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (v N)]
  have hsum_v_le_9q : ∑ s ∈ range (N + 1), v s ^ 2 ≤ 9 * ∑ s ∈ range N, q s ^ 2 := by
    linarith
  have hq_le : ∀ s ∈ range N, q s ^ 2 ≤ Cg d ^ 2 * (d : ℝ) *
      (if liveAtStep G d c0 W O R θ a₀ x w s then
        cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0) := by
    intro s hs
    have hsN : s < N := Finset.mem_range.1 hs
    simp only [q]
    split_ifs with hlv
    · have hlen_ws : (w.take s).length = s := List.length_take_of_le (by omega)
      have hlv_ws : liveAtStep G d c0 W O R θ a₀ x (w.take s) s :=
        (liveAtStep_take G hc0 hR hθ W O a₀ x hsN le_rfl (by omega)).2 hlv
      have hlv_len : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s))
          (batOf R θ (w.take s).length) := by unfold liveAtStep at hlv_ws; rwa [hlen_ws]
      have hup_ws : liveUpToW G d c0 W O R θ a₀ x (w.take s) :=
        liveUpToW_of_liveAtStep G hc0 hR hθ W O a₀ x (by rw [hlen_ws]; exact hsN)
          (by unfold liveAtStep; exact hlv_len)
      have hrt_ws : walkV G d a₀ x (w.take s) ∈ rtPre G a₀ x s := by
        have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_ws]; omega) hup_ws
        rwa [hlen_ws] at this
      have hcard_ws := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt_ws le_rfl hsN hlv_ws
      have hcard_w : (kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s)).card = d := by
        rw [← prd_take a₀ (walkV G d a₀ x w) (by omega : s ≤ s + 1),
          ← vtx_take x (walkV G d a₀ x w) (Nat.lt_succ_self s),
          walkV_take G d a₀ x w (by omega : s ≤ w.length)]
        exact hcard_ws
      rw [mul_pow]
      have hcs := sum_sq_le_card_mul_sum_sq
        (kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s))
        (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ))
      rw [hcard_w] at hcs
      have hc_ge : ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
            sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ) ^ 2 ≤
          cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ := by
        unfold cStep; linarith [sq_nonneg (sharpH h (bRef d G R θ a₀ x (walkV G d a₀ x w) s σ))]
      calc Cg d ^ 2 * (∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s) (vtx x (walkV G d a₀ x w) s),
              sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ)) ^ 2
          ≤ Cg d ^ 2 * ((d : ℝ) * ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x w) s)
              (vtx x (walkV G d a₀ x w) s),
              sharpH h (gRef d G R θ x (walkV G d a₀ x w) s y σ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ Cg d ^ 2 * ((d : ℝ) * cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_ge (Nat.cast_nonneg d)) (sq_nonneg _)
        _ = Cg d ^ 2 * (d : ℝ) * cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ := by ring
    · simp
  calc ∑ s ∈ range (N + 1), v s ^ 2 ≤ 9 * ∑ s ∈ range N, q s ^ 2 := hsum_v_le_9q
    _ ≤ 9 * ∑ s ∈ range N, (Cg d ^ 2 * (d : ℝ) *
          (if liveAtStep G d c0 W O R θ a₀ x w s then
            cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq_le) (by norm_num)
    _ = 9 * Cg d ^ 2 * (d : ℝ) * totC G d c0 W O h R θ a₀ x σ w := by
        unfold totC; rw [← Finset.mul_sum]; ring

lemma vProc_le_sqrt_totC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} {c0 : ℝ} (hc0 : 0 < c0)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : ℝ) (σ : V → Bool) {w : List (Fin d)} (hw : w.length = totLen θ) {s : ℕ}
    (hs : s ≤ totLen θ) :
    vProc G d c0 W O h R θ a₀ x σ w s ≤
      3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt (totC G d c0 W O h R θ a₀ x σ w) := by
  have h1 : vProc G d c0 W O h R θ a₀ x σ w s ^ 2 ≤
      ∑ j ∈ range (totLen θ + 1), vProc G d c0 W O h R θ a₀ x σ w j ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  have h2 := sum_vProc_sq_le G hc0 (O := O) (W := W) hax hR hθ h σ hw
  have hsq : (3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt (totC G d c0 W O h R θ a₀ x σ w)) ^ 2 =
      9 * Cg d ^ 2 * (d : ℝ) * totC G d c0 W O h R θ a₀ x σ w := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      Real.sq_sqrt (totC_nonneg G d c0 W O h R θ a₀ x σ w)]
    ring
  have hle : vProc G d c0 W O h R θ a₀ x σ w s ^ 2 ≤
      (3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt (totC G d c0 W O h R θ a₀ x σ w)) ^ 2 := by
    rw [hsq]; exact h1.trans h2
  have hnn : 0 ≤ 3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt (totC G d c0 W O h R θ a₀ x σ w) := by
    have := (Cg_pos d).le; positivity
  nlinarith [sq_nonneg (vProc G d c0 W O h R θ a₀ x σ w s),
    vProc_nonneg G d c0 W O h R θ a₀ x σ w s]

/-! ### Step increment decomposition, clipping, and `OST-L2` -/

/-- Predictable step admission: in range, current batch live, and no crossing of 2 so far. -/
def okStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) : Prop :=
  v.length < totLen θ ∧
    liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x v) (batOf R θ v.length) ∧
    noCrossUpTo G d R θ a₀ x σ v.length v

/-- Pre-step block reference product `W^0_{m, |v|}`. -/
def Wpre {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) : ℝ :=
  blkW0 G d R θ a₀ x v (batAt R θ (batOf R θ v.length)).blk v.length σ

open Classical in
/-- Raw compensated step increment `I_v = T^0 H_1(a', g_v) - H_1(a, b)` when `okStep v`, else `0`. -/
def Iraw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  if okStep G d c0 W O R θ a₀ x σ v then
    T0Ref d G R θ a₀ x (walkV G d a₀ x (v ++ [i])) v.length σ *
      Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x (v ++ [i])) σ (v.length + 1))
        (gRef d G R θ x (walkV G d a₀ x v) v.length
          (nextKid G d x (prd a₀ (walkV G d a₀ x v) v.length)
            (vtx x (walkV G d a₀ x v) v.length) i) σ) -
    Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length)
      (bRef d G R θ a₀ x (walkV G d a₀ x v) v.length σ)
  else 0

def Iclip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  clipM (Lh d * h) (Iraw G d c0 W O R θ a₀ x σ v i)

def Irem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  remM (Lh d * h) (Iraw G d c0 W O R θ a₀ x σ v i)

def μraw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, Iraw G d c0 W O R θ a₀ x σ v i

def μclip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, Iclip G d c0 W O h R θ a₀ x σ v i

def μrem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, Irem G d c0 W O h R θ a₀ x σ v i

def Xclip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  Iclip G d c0 W O h R θ a₀ x σ v i - μclip G d c0 W O h R θ a₀ x σ v

def Xrem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  Irem G d c0 W O h R θ a₀ x σ v i - μrem G d c0 W O h R θ a₀ x σ v

open Classical in
def Xstep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) : ℝ :=
  if okStep G d c0 W O R θ a₀ x σ v then
    Wpre G d R θ a₀ x σ v * Xrem G d c0 W O h R θ a₀ x σ v i
  else 0

lemma Iraw_decomp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) :
    Iraw G d c0 W O R θ a₀ x σ v i =
      μraw G d c0 W O R θ a₀ x σ v +
        Xclip G d c0 W O h R θ a₀ x σ v i +
        Xrem G d c0 W O h R θ a₀ x σ v i := by
  unfold Xclip Xrem μraw μclip μrem Iclip Irem
  have hsum : ∑ j : Fin d, (clipM (Lh d * h) (Iraw G d c0 W O R θ a₀ x σ v j) +
        remM (Lh d * h) (Iraw G d c0 W O R θ a₀ x σ v j)) =
      ∑ j : Fin d, Iraw G d c0 W O R θ a₀ x σ v j :=
    Finset.sum_congr rfl fun j _ => clipM_add_remM _ _
  rw [Finset.sum_add_distrib] at hsum
  have hsum' := congrArg (fun z => (d : ℝ)⁻¹ * z) hsum
  rw [mul_add] at hsum'
  have h1 := clipM_add_remM (Lh d * h) (Iraw G d c0 W O R θ a₀ x σ v i)
  linarith

lemma Xstep_centered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ}
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) :
    ∑ i : Fin d, κUnif d v i * Xstep G d c0 W O h R θ a₀ x σ v i = 0 := by
  unfold Xstep
  split_ifs with hok
  · unfold κUnif Xrem μrem
    have h1 : ∑ i : Fin d, (d : ℝ)⁻¹ * (Wpre G d R θ a₀ x σ v *
          (Irem G d c0 W O h R θ a₀ x σ v i - (d : ℝ)⁻¹ * ∑ j : Fin d, Irem G d c0 W O h R θ a₀ x σ v j)) =
        Wpre G d R θ a₀ x σ v * ((d : ℝ)⁻¹ * ∑ i : Fin d, Irem G d c0 W O h R θ a₀ x σ v i -
          (d : ℝ)⁻¹ * ((d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, Irem G d c0 W O h R θ a₀ x σ v j))) := by
      have h2 : ∑ i : Fin d, (d : ℝ)⁻¹ * (Wpre G d R θ a₀ x σ v *
            (Irem G d c0 W O h R θ a₀ x σ v i - (d : ℝ)⁻¹ * ∑ j : Fin d, Irem G d c0 W O h R θ a₀ x σ v j)) =
          Wpre G d R θ a₀ x σ v * ((d : ℝ)⁻¹ * ∑ i : Fin d,
            (Irem G d c0 W O h R θ a₀ x σ v i - (d : ℝ)⁻¹ * ∑ j : Fin d, Irem G d c0 W O h R θ a₀ x σ v j)) := by
        rw [← mul_assoc, Finset.mul_sum (a := Wpre G d R θ a₀ x σ v * (d : ℝ)⁻¹)]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [h1]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    ring
  · simp

lemma noCrossUpTo_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (σ : V → Bool)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) {w : List (Fin d)}
    (h : noCrossUpTo G d R θ a₀ x σ t₂ w) :
    noCrossUpTo G d R θ a₀ x σ t₁ w := fun m hm r hr1 hr2 =>
  h m hm r hr1 (hr2.trans (min_le_min_right _ h12))

lemma noCrossUpTo_zero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (σ : V → Bool)
    (w : List (Fin d)) : noCrossUpTo G d R θ a₀ x σ 0 w := by
  intro m _ r hr1 hr2
  have hr0 : r = 0 := by omega
  have hτ0 : blkStart θ m = 0 := by omega
  unfold blkW0
  rw [hr0, hτ0, Finset.Ico_self, Finset.prod_empty]
  norm_num

lemma pathSum_Xstep_eq_of_crossAt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ)
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) {t : ℕ} {w : List (Fin d)}
    (hw : w.length = totLen θ) (hcross : crossAt G d c0 W O R θ a₀ x σ t w) :
    SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take t) =
      SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) w := by
  obtain ⟨ht1, htN, _, _, hnc⟩ := hcross
  have hsub := pathSum_take_sub (Xstep G d c0 W O h R θ a₀ x σ) w (a := t) (b := totLen θ)
    htN (by omega)
  rw [List.take_of_length_le (by omega)] at hsub
  have hzero : ∑ s ∈ Ico t (totLen θ),
      (if hs : s < w.length then Xstep G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs1 := (Finset.mem_Ico.1 hs).1
    have hs2 := (Finset.mem_Ico.1 hs).2
    rw [dif_pos (by omega)]
    unfold Xstep
    rw [if_neg]
    intro hok
    apply hnc
    have hlen_s : (w.take s).length = s := List.length_take_of_le (by omega)
    have hnc_s : noCrossUpTo G d R θ a₀ x σ s (w.take s) := by simpa [hlen_s] using hok.2.2
    have hnc_w : noCrossUpTo G d R θ a₀ x σ s w :=
      (noCrossUpTo_take G R θ a₀ x σ le_rfl (by omega)).1 hnc_s
    exact noCrossUpTo_mono G R θ a₀ x σ hs1 hnc_w
  linarith

lemma Iraw_eq_step_form {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hax : G.Adj a₀ x) (σ : V → Bool)
    {v : List (Fin d)} (hok : okStep G d c0 W O R θ a₀ x σ v)
    (hcard : (kidsF G (prd a₀ (walkV G d a₀ x v) v.length)
      (vtx x (walkV G d a₀ x v) v.length)).card = d) (i : Fin d) :
    Iraw G d c0 W O R θ a₀ x σ v i =
      T0D d (aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length)
        (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x v) v.length
          (childEquiv G d _ _ hcard j).1 σ) i *
        Hm d 1 (aNextD d (aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length)
          (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x v) v.length
            (childEquiv G d _ _ hcard j).1 σ) i)
          (gRef d G R θ x (walkV G d a₀ x v) v.length (childEquiv G d _ _ hcard i).1 σ) -
      Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length)
        (Fd d (fun j : Fin d => gRef d G R θ x (walkV G d a₀ x v) v.length
          (childEquiv G d _ _ hcard j).1 σ)) := by
  unfold Iraw
  rw [if_pos hok, T0Ref_eq_T0D G a₀ x v i σ hcard, aRef_succ_eq_aNextD G a₀ x v i σ hcard,
    bRef_eq_Fd G a₀ x v σ hcard, nextKid_eq G x _ _ hcard i]

lemma abs_μraw_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 C7 δ9_1 C9_1 : ℝ} (hc0 : 0 < c0) (hC9 : 0 ≤ C9_1)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ9_1 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_1 → (∀ w, |g w| ≤ δ9_1) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (1 : ℝ) * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
        C9_1 * (a ^ 2 + ∑ w, g w ^ 2))
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hsmall : C7 / Real.sqrt R ≤ min (deltaSmall d) δ9_1)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool)
    {v : List (Fin d)} (hok : okStep G d c0 W O R θ a₀ x σ v) :
    |μraw G d c0 W O R θ a₀ x σ v| ≤
      C9_1 * (2 * (Ca d ^ 2 + (d : ℝ)) * h ^ 2 +
        2 * vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
        2 * cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by
  have hvN : v.length < totLen θ := hok.1
  have hlv : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x v) (batOf R θ v.length) := hok.2.1
  have hup : liveUpToW G d c0 W O R θ a₀ x v := liveUpToW_of_liveAtStep G hc0 hR hθ W O a₀ x hvN hlv
  have hrt : walkV G d a₀ x v ∈ rtPre G a₀ x v.length :=
    walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (le_of_lt hvN) hup
  have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt le_rfl hvN hlv
  have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ hvN hlv σ
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d := hsmall.trans (min_le_left _ _)
  have hδ_9 : C7 / Real.sqrt R ≤ δ9_1 := hsmall.trans (min_le_right _ _)
  set a_s := aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length
  set gV : Fin d → ℝ := fun j =>
    gRef d G R θ x (walkV G d a₀ x v) v.length (childEquiv G d _ _ hcard j).1 σ
  have hμ_eq : μraw G d c0 W O R θ a₀ x σ v =
      (d : ℝ)⁻¹ * ∑ i : Fin d, T0D d a_s gV i ^ (1 : ℝ) * Hm d 1 (aNextD d a_s gV i) (gV i) -
        Hm d 1 a_s (Fd d gV) := by
    unfold μraw
    have hterm : ∀ i : Fin d, Iraw G d c0 W O R θ a₀ x σ v i =
        T0D d a_s gV i ^ (1 : ℝ) * Hm d 1 (aNextD d a_s gV i) (gV i) - Hm d 1 a_s (Fd d gV) := by
      intro i
      rw [Real.rpow_one]
      exact Iraw_eq_step_form G hc0 hR hθ hax σ hok hcard i
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
  rw [hμ_eq]
  have h9 := hJ9_1 a_s gV (hj7.2.1.trans hδ_9)
    (fun j => (hj7.1 _ (childEquiv G d _ _ hcard j).2).trans hδ_9)
  have ha_v : |a_s| ≤ Ca d * h + vProc G d c0 W O h R θ a₀ x σ v v.length := by
    have := abs_aRef_le_vProc G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh σ le_rfl (le_of_lt hvN)
      (by simpa using hup)
    exact this
  have ha_sq : a_s ^ 2 ≤ 2 * Ca d ^ 2 * h ^ 2 + 2 * vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 := by
    have h1 : a_s ^ 2 ≤ (Ca d * h + vProc G d c0 W O h R θ a₀ x σ v v.length) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha_v 2
    nlinarith [sq_nonneg (Ca d * h - vProc G d c0 W O h R θ a₀ x σ v v.length)]
  have hg_sq : ∑ j : Fin d, gV j ^ 2 ≤
      2 * (d : ℝ) * h ^ 2 + 2 * cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ := by
    have h1 : ∑ j : Fin d, gV j ^ 2 ≤ ∑ j : Fin d, (2 * h ^ 2 + 2 * sharpH h (gV j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 : gV j ^ 2 ≤ (h + sharpH h (gV j)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_add_sharpH hh _) 2
      nlinarith [sq_nonneg (h - sharpH h (gV j))]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    have hbij : ∑ j : Fin d, sharpH h (gV j) ^ 2 =
        ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x v) v.length) (vtx x (walkV G d a₀ x v) v.length),
          sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y σ) ^ 2 := by
      rw [Equiv.sum_comp (childEquiv G d _ _ hcard)
        (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y.1 σ) ^ 2),
        Finset.sum_coe_sort (kidsF G (prd a₀ (walkV G d a₀ x v) v.length) (vtx x (walkV G d a₀ x v) v.length))
          (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y σ) ^ 2)]
    have hc_ge : ∑ j : Fin d, sharpH h (gV j) ^ 2 ≤
        cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ := by
      rw [hbij]; unfold cStep
      linarith [sq_nonneg (sharpH h (bRef d G R θ a₀ x (walkV G d a₀ x v) v.length σ))]
    linarith
  calc _ ≤ C9_1 * (a_s ^ 2 + ∑ j : Fin d, gV j ^ 2) := h9
    _ ≤ C9_1 * (2 * (Ca d ^ 2 + (d : ℝ)) * h ^ 2 +
          2 * vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
          2 * cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by
        refine mul_le_mul_of_nonneg_left ?_ hC9
        linarith

lemma abs_Xclip_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {h : ℝ} (hh : 0 ≤ h)
    (R : ℕ) {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (v : List (Fin d)) (i : Fin d) :
    |Xclip G d c0 W O h R θ a₀ x σ v i| ≤ 2 * Lh d * h := by
  have hM : 0 ≤ Lh d * h := mul_nonneg (Lh_nonneg d) hh
  have h1 : |Iclip G d c0 W O h R θ a₀ x σ v i| ≤ Lh d * h := abs_clipM_le hM _
  have h2 : |μclip G d c0 W O h R θ a₀ x σ v| ≤ Lh d * h := by
    unfold μclip
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
    calc (d : ℝ)⁻¹ * |∑ j : Fin d, Iclip G d c0 W O h R θ a₀ x σ v j|
        ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, |Iclip G d c0 W O h R θ a₀ x σ v j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, (Lh d * h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => abs_clipM_le hM _) (by positivity)
      _ = Lh d * h := by simp; field_simp [hd_pos.ne']
  unfold Xclip
  calc |Iclip G d c0 W O h R θ a₀ x σ v i - μclip G d c0 W O h R θ a₀ x σ v|
      ≤ |Iclip G d c0 W O h R θ a₀ x σ v i| + |μclip G d c0 W O h R θ a₀ x σ v| := abs_sub _ _
    _ ≤ Lh d * h + Lh d * h := add_le_add h1 h2
    _ = 2 * Lh d * h := by ring

lemma Xstep_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool)
    (v : List (Fin d)) (i : Fin d) :
    Xstep G d c0 W O h R θ a₀ x σ v i ^ 2 ≤
      if liveAtStep G d c0 W O R θ a₀ x v v.length then
        48 * Lr d ^ 2 * (d : ℝ) *
          (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ)
      else 0 := by
  unfold Xstep
  by_cases hok : okStep G d c0 W O R θ a₀ x σ v
  · rw [if_pos hok]
    have hvN : v.length < totLen θ := hok.1
    have hlv : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x v) (batOf R θ v.length) := hok.2.1
    have hnc : noCrossUpTo G d R θ a₀ x σ v.length v := hok.2.2
    have hlv_step : liveAtStep G d c0 W O R θ a₀ x v v.length := hlv
    rw [if_pos hlv_step]
    have hup : liveUpToW G d c0 W O R θ a₀ x v := liveUpToW_of_liveAtStep G hc0 hR hθ W O a₀ x hvN hlv
    have hrt : walkV G d a₀ x v ∈ rtPre G a₀ x v.length :=
      walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (le_of_lt hvN) hup
    have hcard := kidsF_card_eq_d_of_liveAt G hc0 hR hθ hax hrt le_rfl hvN hlv
    have hj7 := j7_at_live_prefix G hd hc0 hJ7_spec hdeg hax hR hθ hvN hlv σ
    -- Bound `0 ≤ Wpre v ≤ 2`
    obtain ⟨hk, hk_lo, hk_hi⟩ := batOf_mem hc0 hR hθ hvN
    obtain ⟨hblkK, hlo, hhi⟩ := batAt_blk_bounds hc0 hR hθ hk
    have hWpre_le2 : Wpre G d R θ a₀ x σ v ≤ 2 :=
      hnc _ hblkK v.length (le_trans hlo hk_lo) (le_min le_rfl (le_trans (le_of_lt hk_hi) hhi))
    have hWpre_nn : 0 ≤ Wpre G d R θ a₀ x σ v :=
      blkW0_nonneg_of_liveUpToW G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ σ le_rfl (le_of_lt hvN)
        (by simpa using hup)
    have hWpre_sq : Wpre G d R θ a₀ x σ v ^ 2 ≤ 4 := by nlinarith
    -- Pointwise bound on `|Irem v j| ≤ B`
    set a_s := aRef d G R θ a₀ x (walkV G d a₀ x v) σ v.length
    set gV : Fin d → ℝ := fun j =>
      gRef d G R θ x (walkV G d a₀ x v) v.length (childEquiv G d _ _ hcard j).1 σ
    set B : ℝ := Lr d * (vProc G d c0 W O h R θ a₀ x σ v v.length +
      sharpH h (Fd d gV) + ∑ j : Fin d, sharpH h (gV j))
    have hB_nn : 0 ≤ B := mul_nonneg (Lr_nonneg d)
      (add_nonneg (add_nonneg (vProc_nonneg G d c0 W O h R θ a₀ x σ v v.length) (sharpH_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => sharpH_nonneg _ _))
    have ha_v : |a_s| ≤ Ca d * h + vProc G d c0 W O h R θ a₀ x σ v v.length :=
      abs_aRef_le_vProc G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh σ le_rfl (le_of_lt hvN)
        (by simpa using hup)
    have hb_eq : bRef d G R θ a₀ x (walkV G d a₀ x v) v.length σ = Fd d gV :=
      bRef_eq_Fd G a₀ x v σ hcard
    have hIrem_bd : ∀ j : Fin d, |Irem G d c0 W O h R θ a₀ x σ v j| ≤ B := by
      intro j
      unfold Irem
      refine abs_remM_le (mul_nonneg (Lh_nonneg d) hh) hB_nn ?_
      rw [Iraw_eq_step_form G hc0 hR hθ hax σ hok hcard j]
      exact stepI_abs_le hd hh (vProc_nonneg G d c0 W O h R θ a₀ x σ v v.length)
        (hj7.2.1.trans hδ_sm) (fun k => (hj7.1 _ (childEquiv G d _ _ hcard k).2).trans hδ_sm)
        (by rw [← hb_eq]; exact hj7.2.2.trans hδ_sm) ha_v j
    have hμrem_bd : |μrem G d c0 W O h R θ a₀ x σ v| ≤ B := by
      unfold μrem
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      calc (d : ℝ)⁻¹ * |∑ j : Fin d, Irem G d c0 W O h R θ a₀ x σ v j|
          ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, |Irem G d c0 W O h R θ a₀ x σ v j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hIrem_bd j) (by positivity)
        _ = B := by simp; field_simp [hd_pos.ne']
    have hXrem_bd : |Xrem G d c0 W O h R θ a₀ x σ v i| ≤ 2 * B := by
      unfold Xrem
      calc |Irem G d c0 W O h R θ a₀ x σ v i - μrem G d c0 W O h R θ a₀ x σ v|
          ≤ |Irem G d c0 W O h R θ a₀ x σ v i| + |μrem G d c0 W O h R θ a₀ x σ v| := abs_sub _ _
        _ ≤ B + B := add_le_add (hIrem_bd i) hμrem_bd
        _ = 2 * B := by ring
    have hB_sq : B ^ 2 ≤ 3 * Lr d ^ 2 * (d : ℝ) *
        (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
          cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by
      have hsq3 : (vProc G d c0 W O h R θ a₀ x σ v v.length +
            sharpH h (Fd d gV) + ∑ j : Fin d, sharpH h (gV j)) ^ 2 ≤
          3 * vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            3 * sharpH h (Fd d gV) ^ 2 + 3 * (∑ j : Fin d, sharpH h (gV j)) ^ 2 := by
        nlinarith [sq_nonneg (vProc G d c0 W O h R θ a₀ x σ v v.length - sharpH h (Fd d gV)),
          sq_nonneg (sharpH h (Fd d gV) - ∑ j : Fin d, sharpH h (gV j)),
          sq_nonneg (vProc G d c0 W O h R θ a₀ x σ v v.length - ∑ j : Fin d, sharpH h (gV j))]
      have hcs := sum_sq_le_card_mul_sum_sq (univ : Finset (Fin d)) (fun j => sharpH h (gV j))
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      have hbij : ∑ j : Fin d, sharpH h (gV j) ^ 2 =
          ∑ y ∈ kidsF G (prd a₀ (walkV G d a₀ x v) v.length) (vtx x (walkV G d a₀ x v) v.length),
            sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y σ) ^ 2 := by
        rw [Equiv.sum_comp (childEquiv G d _ _ hcard)
          (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y.1 σ) ^ 2),
          Finset.sum_coe_sort (kidsF G (prd a₀ (walkV G d a₀ x v) v.length) (vtx x (walkV G d a₀ x v) v.length))
            (fun y => sharpH h (gRef d G R θ x (walkV G d a₀ x v) v.length y σ) ^ 2)]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have hc_eq : cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ =
          sharpH h (Fd d gV) ^ 2 + ∑ j : Fin d, sharpH h (gV j) ^ 2 := by
        unfold cStep; rw [hb_eq, hbij]
      have hsum_bd : vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            sharpH h (Fd d gV) ^ 2 + (d : ℝ) * ∑ j : Fin d, sharpH h (gV j) ^ 2 ≤
          (d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by
        rw [hc_eq]
        nlinarith [sq_nonneg (vProc G d c0 W O h R θ a₀ x σ v v.length),
          sq_nonneg (sharpH h (Fd d gV))]
      unfold B
      rw [mul_pow]
      have hLr2 : 0 ≤ Lr d ^ 2 := sq_nonneg _
      calc Lr d ^ 2 * (vProc G d c0 W O h R θ a₀ x σ v v.length +
              sharpH h (Fd d gV) + ∑ j : Fin d, sharpH h (gV j)) ^ 2
          ≤ Lr d ^ 2 * (3 * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
              sharpH h (Fd d gV) ^ 2 + (d : ℝ) * ∑ j : Fin d, sharpH h (gV j) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hLr2
        _ ≤ Lr d ^ 2 * (3 * ((d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
              cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hLr2
        _ = 3 * Lr d ^ 2 * (d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
              cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by ring
    have hXrem_sq : Xrem G d c0 W O h R θ a₀ x σ v i ^ 2 ≤ 4 * B ^ 2 := by
      have : Xrem G d c0 W O h R θ a₀ x σ v i ^ 2 ≤ (2 * B) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hXrem_bd 2
      linarith
    rw [mul_pow]
    calc Wpre G d R θ a₀ x σ v ^ 2 * Xrem G d c0 W O h R θ a₀ x σ v i ^ 2
        ≤ 4 * (4 * B ^ 2) := mul_le_mul hWpre_sq hXrem_sq (sq_nonneg _) (by norm_num)
      _ = 16 * B ^ 2 := by ring
      _ ≤ 16 * (3 * Lr d ^ 2 * (d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ)) :=
          mul_le_mul_of_nonneg_left hB_sq (by norm_num)
      _ = 48 * Lr d ^ 2 * (d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 +
            cStep d G h R θ a₀ x (walkV G d a₀ x v) v.length σ) := by ring
  · rw [if_neg hok, zero_pow (by norm_num)]
    split_ifs
    · have := cStep_nonneg G d h R θ a₀ x (walkV G d a₀ x v) v.length σ
      have : 0 ≤ vProc G d c0 W O h R θ a₀ x σ v v.length ^ 2 := sq_nonneg _
      positivity
    · exact le_rfl

/-- Constant for the `L^2` martingale remainder bound. -/
def Crem (d : ℕ) : ℝ := 48 * Lr d ^ 2 * (d : ℝ) * (9 * Cg d ^ 2 * (d : ℝ) + 1)

lemma Crem_nonneg (d : ℕ) : 0 ≤ Crem d := by unfold Crem; positivity

lemma pathSum_Xstep_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool)
    {w : List (Fin d)} (hw : w.length = totLen θ) :
    SCProb.pathSum (fun v i => Xstep G d c0 W O h R θ a₀ x σ v i ^ 2) w ≤
      Crem d * totC G d c0 W O h R θ a₀ x σ w := by
  rw [pathSum_eq_sum_range, show range w.length = range (totLen θ) by rw [hw]]
  have hterm : ∀ s ∈ range (totLen θ),
      (if hs : s < w.length then Xstep G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) ^ 2 else 0) ≤
      48 * Lr d ^ 2 * (d : ℝ) * (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
        if liveAtStep G d c0 W O R θ a₀ x w s then
          cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0) := by
    intro s hs
    have hsN : s < totLen θ := Finset.mem_range.1 hs
    rw [dif_pos (by omega)]
    have h1 := Xstep_sq_le G hd hc0 hJ7_spec hdeg (O := O) (W := W) hax hR hδ_sm hθ hh σ
      (w.take s) (w[s]'(by omega))
    have hlen_s : (w.take s).length = s := List.length_take_of_le (by omega)
    rw [hlen_s] at h1
    have hlv_iff := liveAtStep_take G hc0 hR hθ W O a₀ x (w := w) (s := s) (m := s) hsN le_rfl (by omega)
    have hv_eq := vProc_take G hc0 hR hθ W O h a₀ x σ (w := w) (s := s) (m := s) le_rfl (by omega) (le_of_lt hsN)
    have hc_eq : cStep d G h R θ a₀ x (walkV G d a₀ x (w.take s)) s σ =
        cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ := by
      rw [← walkV_take G d a₀ x w (by omega), cStep_take G h a₀ x (walkV G d a₀ x w) le_rfl σ]
    rw [hlv_iff, hv_eq, hc_eq] at h1
    split_ifs with hlv
    · rwa [if_pos hlv] at h1
    · rw [if_neg hlv] at h1
      rw [add_zero]
      exact h1.trans (by positivity)
  calc ∑ s ∈ range (totLen θ),
        (if hs : s < w.length then Xstep G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) ^ 2 else 0)
      ≤ ∑ s ∈ range (totLen θ), (48 * Lr d ^ 2 * (d : ℝ) *
          (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
            if liveAtStep G d c0 W O R θ a₀ x w s then
              cStep d G h R θ a₀ x (walkV G d a₀ x w) s σ else 0)) := Finset.sum_le_sum hterm
    _ = 48 * Lr d ^ 2 * (d : ℝ) *
          ((∑ s ∈ range (totLen θ), vProc G d c0 W O h R θ a₀ x σ w s ^ 2) +
            totC G d c0 W O h R θ a₀ x σ w) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
    _ ≤ 48 * Lr d ^ 2 * (d : ℝ) *
          (9 * Cg d ^ 2 * (d : ℝ) * totC G d c0 W O h R θ a₀ x σ w +
            totC G d c0 W O h R θ a₀ x σ w) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        have hle : ∑ s ∈ range (totLen θ), vProc G d c0 W O h R θ a₀ x σ w s ^ 2 ≤
            ∑ s ∈ range (totLen θ + 1), vProc G d c0 W O h R θ a₀ x σ w s ^ 2 := by
          rw [Finset.sum_range_succ]; linarith [sq_nonneg (vProc G d c0 W O h R θ a₀ x σ w (totLen θ))]
        exact hle.trans (sum_vProc_sq_le G hc0 (O := O) (W := W) hax hR hθ h σ hw)
    _ = Crem d * totC G d c0 W O h R θ a₀ x σ w := by unfold Crem; ring

/-- Sum of squared martingale values at the `K + 1` block endpoints (replacing Doob maximal inequality). -/
def MstarSq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) : ℝ :=
  ∑ m ∈ range (K + 1), SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take (blkStart θ m)) ^ 2

lemma MstarSq_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ} (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) :
    0 ≤ MstarSq G d c0 W O h R θ a₀ x σ w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma abs_pathSum_Xstep_le_sqrt_MstarSq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h : ℝ) (R : ℕ) {K NB : ℕ}
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) {m : ℕ} (hm : m ≤ K) :
    |SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take (blkStart θ m))| ≤
      Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) := by
  have h1 : SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take (blkStart θ m)) ^ 2 ≤
      MstarSq G d c0 W O h R θ a₀ x σ w := by
    unfold MstarSq
    exact Finset.single_le_sum (s := range (K + 1))
      (f := fun j => SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take (blkStart θ j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

lemma ex_MstarSq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 C7 : ℝ} (hc0 : 0 < c0)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (MstarSq G d c0 W O h R θ a₀ x σ) ≤
      ((K : ℝ) + 1) * Crem d *
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (totC G d c0 W O h R θ a₀ x σ) := by
  have hκu := κUnif_isKernel (d := d) (by omega)
  unfold MstarSq
  rw [CriticalCounting.HardCore.Walk.Entropy.ex_sum]
  set X := Xstep G d c0 W O h R θ a₀ x σ
  have hterm : ∀ m ∈ range (K + 1),
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (fun w => SCProb.pathSum X (w.take (blkStart θ m)) ^ 2) ≤
      Crem d * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (totC G d c0 W O h R θ a₀ x σ) := by
    intro m hm
    have hmK : m ≤ K := by have := Finset.mem_range.1 hm; omega
    set τ := blkStart θ m
    have hτN : τ ≤ totLen θ := blkStart_mono θ hmK
    have hsplit : totLen θ = τ + (totLen θ - τ) := by omega
    have hred : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (fun w => SCProb.pathSum X (w.take τ) ^ 2) =
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) τ []
          (fun v => (SCProb.pathSum X v - SCProb.pathSum X []) ^ 2) := by
      rw [hsplit, CriticalCounting.HardCore.Walk.Entropy.ex_add]
      refine CriticalCounting.HardCore.Walk.Entropy.ex_congr τ [] fun v hv => ?_
      simp only [List.nil_append, SCProb.pathSum_nil, sub_zero]
      have hcg := CriticalCounting.HardCore.Walk.Entropy.ex_congr (κ := κUnif d)
        (totLen θ - τ) v (F := fun w => SCProb.pathSum X (w.take τ) ^ 2)
        (F' := fun _ => SCProb.pathSum X v ^ 2) fun u _ => by
          rw [← hv, List.take_left]
      rw [hcg, CriticalCounting.HardCore.Walk.Entropy.ex_const hκu]
    rw [hred]
    have host := SCProb.ost_l2 hκu X τ [] fun u _ => by
      simp only [List.nil_append]
      exact Xstep_centered G (by omega) c0 W O h R θ a₀ x σ u
    rw [host]
    have hlift : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) τ []
          (fun v => SCProb.pathSum (fun u i => X u i ^ 2) v -
            SCProb.pathSum (fun u i => X u i ^ 2) []) ≤
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (fun w => SCProb.pathSum (fun u i => X u i ^ 2) w) := by
      rw [hsplit, CriticalCounting.HardCore.Walk.Entropy.ex_add]
      refine CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu τ [] fun v hv => ?_
      simp only [List.nil_append, SCProb.pathSum_nil, sub_zero]
      have hconst : SCProb.pathSum (fun u i => X u i ^ 2) v =
          CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ - τ) v
            (fun _ => SCProb.pathSum (fun u i => X u i ^ 2) v) :=
        (CriticalCounting.HardCore.Walk.Entropy.ex_const hκu _ _ _).symm
      rw [hconst]
      refine CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu (totLen θ - τ) v fun u _ => ?_
      have hsub := SCProb.pathSum_incr_mono (fun _ _ => (0 : ℝ)) (fun u i => X u i ^ 2)
        (fun _ _ => sq_nonneg _) v u
      have h0 : ∀ z, SCProb.pathSum (fun (_ : List (Fin d)) (_ : Fin d) => (0 : ℝ)) z = 0 := fun z => by
        rw [pathSum_eq_sum_range]; simp
      rw [h0, h0] at hsub
      linarith
    calc _ ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (fun w => SCProb.pathSum (fun u i => X u i ^ 2) w) := hlift
      _ ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (fun w => Crem d * totC G d c0 W O h R θ a₀ x σ w) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu (totLen θ) [] fun w hw => by
            simp only [List.nil_append]
            exact pathSum_Xstep_sq_le G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh σ hw
      _ = Crem d * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (totC G d c0 W O h R θ a₀ x σ) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_mul_const _ _ _ _
  calc ∑ m ∈ range (K + 1), CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (fun w => SCProb.pathSum X (w.take (blkStart θ m)) ^ 2)
      ≤ ∑ _m ∈ range (K + 1), (Crem d * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d)
          (totLen θ) [] (totC G d c0 W O h R θ a₀ x σ)) := Finset.sum_le_sum hterm
    _ = ((K : ℝ) + 1) * Crem d * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (totC G d c0 W O h R θ a₀ x σ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### Telescoping identity on `[blkStart θ m, r)` and the `D_*` bound -/

lemma telescope_blkW0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (σ : V → Bool)
    {w : List (Fin d)} (hw : w.length = totLen θ) {m r : ℕ} (hm : m < K)
    (hr_lo : blkStart θ m < r) (hr_hi : r ≤ blkStart θ (m + 1))
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take r))
    (hnc : noCrossUpTo G d R θ a₀ x σ (r - 1) w) :
    blkW0 G d R θ a₀ x w m r σ *
        Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r)
          (gRef d G R θ x (walkV G d a₀ x w) (r - 1) (vtx x (walkV G d a₀ x w) r) σ) -
      Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ (blkStart θ m))
        (bRef d G R θ a₀ x (walkV G d a₀ x w) (blkStart θ m) σ) =
      (∑ s ∈ Ico (blkStart θ m) r,
        blkW0 G d R θ a₀ x w m s σ *
          (if hs : s < w.length then Iraw G d c0 W O R θ a₀ x σ (w.take s) (w[s]'hs) else 0)) +
      ∑ s ∈ (Ioo (blkStart θ m) r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
        blkW0 G d R θ a₀ x w m s σ * betaJ d *
          (bRef d G R θ a₀ x (walkV G d a₀ x w) s σ -
            gRef d G R θ x (walkV G d a₀ x w) (s - 1) (vtx x (walkV G d a₀ x w) s) σ) := by
  have hτ1N : blkStart θ (m + 1) ≤ totLen θ := blkStart_mono θ hm
  -- Helper: evaluate `Iraw` at `w.take s` and `w[s]` for `s ∈ Ico (blkStart θ m) r`
  have hIraw_at : ∀ s, blkStart θ m ≤ s → s < r →
      (if hs : s < w.length then Iraw G d c0 W O R θ a₀ x σ (w.take s) (w[s]'hs) else 0) =
        T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ *
          Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ (s + 1))
            (gRef d G R θ x (walkV G d a₀ x w) s (vtx x (walkV G d a₀ x w) (s + 1)) σ) -
        Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ s)
          (bRef d G R θ a₀ x (walkV G d a₀ x w) s σ) := by
    intro s hs1 hs2
    have hsw : s < w.length := by omega
    rw [dif_pos hsw]
    have hlen_s : (w.take s).length = s := List.length_take_of_le (le_of_lt hsw)
    have hlv_w : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hs2 (by omega) (by omega) hup
    have hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s) :=
      (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (le_of_lt hsw)).2 hlv_w
    have hok_s : okStep G d c0 W O R θ a₀ x σ (w.take s) := by
      refine ⟨by omega, by rwa [hlen_s], ?_⟩
      rw [hlen_s]
      exact (noCrossUpTo_take G R θ a₀ x σ le_rfl (le_of_lt hsw)).2
        (noCrossUpTo_mono G R θ a₀ x σ (by omega : s ≤ r - 1) hnc)
    unfold Iraw
    rw [if_pos hok_s, hlen_s]
    have htake_s1 : w.take s ++ [w[s]'hsw] = w.take (s + 1) :=
      (List.take_succ_eq_append_getElem hsw).symm
    rw [htake_s1]
    have hT0 : T0Ref d G R θ a₀ x (walkV G d a₀ x (w.take (s + 1))) s σ =
        T0Ref d G R θ a₀ x (walkV G d a₀ x w) s σ := by
      rw [← walkV_take G d a₀ x w (by omega : s + 1 ≤ w.length),
        T0Ref_take G a₀ x (walkV G d a₀ x w) (Nat.lt_succ_self s) σ]
    have ha1 : aRef d G R θ a₀ x (walkV G d a₀ x (w.take (s + 1))) σ (s + 1) =
        aRef d G R θ a₀ x (walkV G d a₀ x w) σ (s + 1) := by
      rw [← walkV_take G d a₀ x w (by omega : s + 1 ≤ w.length),
        aRef_take G a₀ x (walkV G d a₀ x w) σ le_rfl]
    have ha0 : aRef d G R θ a₀ x (walkV G d a₀ x (w.take s)) σ s =
        aRef d G R θ a₀ x (walkV G d a₀ x w) σ s := by
      rw [← walkV_take G d a₀ x w (le_of_lt hsw), aRef_take G a₀ x (walkV G d a₀ x w) σ le_rfl]
    have hb0 : bRef d G R θ a₀ x (walkV G d a₀ x (w.take s)) s σ =
        bRef d G R θ a₀ x (walkV G d a₀ x w) s σ := by
      rw [← walkV_take G d a₀ x w (le_of_lt hsw), bRef_take G a₀ x (walkV G d a₀ x w) le_rfl σ]
    have hnext : nextKid G d x (prd a₀ (walkV G d a₀ x (w.take s)) s)
        (vtx x (walkV G d a₀ x (w.take s)) s) (w[s]'hsw) = vtx x (walkV G d a₀ x w) (s + 1) := by
      have h1 : vtx x (walkV G d a₀ x (w.take (s + 1))) (s + 1) = vtx x (walkV G d a₀ x w) (s + 1) := by
        rw [← walkV_take G d a₀ x w (by omega : s + 1 ≤ w.length),
          vtx_take x (walkV G d a₀ x w) (by omega)]
      rw [← h1, ← htake_s1, walkV_concat, hlen_s]
      have hlen_u : (walkV G d a₀ x (w.take s)).length = s + 1 := by
        rw [walkV_length, hlen_s]
      rw [← hlen_u]
      exact (vtx_append_singleton_last x _ _).symm
    have hg0 : gRef d G R θ x (walkV G d a₀ x (w.take s)) s
          (nextKid G d x (prd a₀ (walkV G d a₀ x (w.take s)) s)
            (vtx x (walkV G d a₀ x (w.take s)) s) (w[s]'hsw)) σ =
        gRef d G R θ x (walkV G d a₀ x w) s (vtx x (walkV G d a₀ x w) (s + 1)) σ := by
      rw [hnext, ← walkV_take G d a₀ x w (le_of_lt hsw), gRef_take G x (walkV G d a₀ x w) le_rfl]
    rw [hT0, ha1, ha0, hb0, hg0]
  -- Induct on `n` where `r = blkStart θ m + 1 + n`
  set n := r - (blkStart θ m + 1)
  have hr_eq : r = blkStart θ m + 1 + n := by omega
  revert hr_hi hup hnc hIraw_at
  rw [hr_eq]
  clear_value n
  clear hr_lo hr_eq r
  induction n with
  | zero =>
    intro _ _ _ hIraw_at
    simp only [add_zero, Nat.add_sub_cancel]
    have hIco : Ico (blkStart θ m) (blkStart θ m + 1) = {blkStart θ m} := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hIoo : Ioo (blkStart θ m) (blkStart θ m + 1) = ∅ := by
      ext s; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hIco, hIoo, Finset.filter_empty, Finset.sum_empty, add_zero, Finset.sum_singleton]
    have hW0 : blkW0 G d R θ a₀ x w m (blkStart θ m) σ = 1 := by
      unfold blkW0; rw [Finset.Ico_self, Finset.prod_empty]
    have hW1 : blkW0 G d R θ a₀ x w m (blkStart θ m + 1) σ =
        T0Ref d G R θ a₀ x (walkV G d a₀ x w) (blkStart θ m) σ := by
      unfold blkW0; rw [hIco, Finset.prod_singleton]
    rw [hW0, hW1, one_mul, hIraw_at (blkStart θ m) le_rfl (by omega)]
  | succ n ih =>
    intro hr_hi hup hnc hIraw_at
    set r' := blkStart θ m + 1 + n
    have hup' : liveUpToW G d c0 W O R θ a₀ x (w.take r') := by
      have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := w.take (r' + 1)) (m := r')
        (by rw [List.length_take_of_le (by omega)]; omega) hup
      rwa [List.take_take, Nat.min_eq_left (Nat.le_succ r')] at this
    have hnc' : noCrossUpTo G d R θ a₀ x σ (r' - 1) w :=
      noCrossUpTo_mono G R θ a₀ x σ (by omega) hnc
    have hih := ih (by omega) hup' hnc' (fun s hs1 hs2 => hIraw_at s hs1 (by omega))
    have hIco_succ : Ico (blkStart θ m) (r' + 1) = insert r' (Ico (blkStart θ m) r') := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIoo_succ : Ioo (blkStart θ m) (r' + 1) = insert r' (Ioo (blkStart θ m) r') := by
      ext s; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hW_succ : blkW0 G d R θ a₀ x w m (r' + 1) σ =
        blkW0 G d R θ a₀ x w m r' σ * T0Ref d G R θ a₀ x (walkV G d a₀ x w) r' σ := by
      unfold blkW0
      rw [hIco_succ, Finset.prod_insert (by simp), mul_comm]
    have hstep_sum : ∑ s ∈ Ico (blkStart θ m) (r' + 1),
          blkW0 G d R θ a₀ x w m s σ *
            (if hs : s < w.length then Iraw G d c0 W O R θ a₀ x σ (w.take s) (w[s]'hs) else 0) =
        (∑ s ∈ Ico (blkStart θ m) r',
          blkW0 G d R θ a₀ x w m s σ *
            (if hs : s < w.length then Iraw G d c0 W O R θ a₀ x σ (w.take s) (w[s]'hs) else 0)) +
        blkW0 G d R θ a₀ x w m r' σ *
          (T0Ref d G R θ a₀ x (walkV G d a₀ x w) r' σ *
            Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ (r' + 1))
              (gRef d G R θ x (walkV G d a₀ x w) r' (vtx x (walkV G d a₀ x w) (r' + 1)) σ) -
          Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r')
            (bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ)) := by
      rw [hIco_succ, Finset.sum_insert (by simp), hIraw_at r' (by omega) (by omega), add_comm]
    have hjump_sum : ∑ s ∈ (Ioo (blkStart θ m) (r' + 1)).filter
            (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
          blkW0 G d R θ a₀ x w m s σ * betaJ d *
            (bRef d G R θ a₀ x (walkV G d a₀ x w) s σ -
              gRef d G R θ x (walkV G d a₀ x w) (s - 1) (vtx x (walkV G d a₀ x w) s) σ) =
        (∑ s ∈ (Ioo (blkStart θ m) r').filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
          blkW0 G d R θ a₀ x w m s σ * betaJ d *
            (bRef d G R θ a₀ x (walkV G d a₀ x w) s σ -
              gRef d G R θ x (walkV G d a₀ x w) (s - 1) (vtx x (walkV G d a₀ x w) s) σ)) +
        blkW0 G d R θ a₀ x w m r' σ *
          (Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r')
              (bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ) -
            Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r')
              (gRef d G R θ x (walkV G d a₀ x w) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ)) := by
      rw [hIoo_succ, Finset.filter_insert]
      have hHdiff : Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r')
            (bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ) -
          Hm d 1 (aRef d G R θ a₀ x (walkV G d a₀ x w) σ r')
            (gRef d G R θ x (walkV G d a₀ x w) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ) =
          betaJ d * (bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ -
            gRef d G R θ x (walkV G d a₀ x w) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ) := by
        unfold Hm; ring
      split_ifs with hne
      · rw [Finset.sum_insert (by simp), hHdiff]; ring
      · push Not at hne
        -- Same batch: `gRef (r' - 1) (vtx r') = bRef r'` by `gRef_eq_bRef_succ`
        have hlv_prev : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take r')) (batOf R θ (r' - 1)) := by
          have h1 := liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x (by omega : r' - 1 < r')
            (by omega) (by omega) hup'
          exact (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) (by omega) (by omega)).2 h1
        have hrt_r' : walkV G d a₀ x (w.take r') ∈ rtPre G a₀ x r' := by
          have hlen_r' : (w.take r').length = r' := List.length_take_of_le (by omega)
          have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_r']; omega) hup'
          rwa [hlen_r'] at this
        have hr'_eq : (r' - 1) + 1 = r' := by omega
        have hgb := gRef_eq_bRef_succ G hd hc0 hR hθ hax hrt_r' (s := r' - 1)
          (by omega) (by omega) (by rwa [hr'_eq]) hlv_prev σ
        rw [hr'_eq] at hgb
        have hg_w : gRef d G R θ x (walkV G d a₀ x w) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ =
            bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ := by
          have hv1 : vtx x (walkV G d a₀ x (w.take r')) r' = vtx x (walkV G d a₀ x w) r' := by
            rw [← walkV_take G d a₀ x w (by omega), vtx_take x (walkV G d a₀ x w) (by omega)]
          have hg1 : gRef d G R θ x (walkV G d a₀ x (w.take r')) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ =
              gRef d G R θ x (walkV G d a₀ x w) (r' - 1) (vtx x (walkV G d a₀ x w) r') σ := by
            rw [← walkV_take G d a₀ x w (by omega), gRef_take G x (walkV G d a₀ x w) (by omega)]
          have hb1 : bRef d G R θ a₀ x (walkV G d a₀ x (w.take r')) r' σ =
              bRef d G R θ a₀ x (walkV G d a₀ x w) r' σ := by
            rw [← walkV_take G d a₀ x w (by omega), bRef_take G a₀ x (walkV G d a₀ x w) le_rfl σ]
          rw [← hg1, ← hv1, hgb, hb1]
        rw [hHdiff, hg_w, sub_self, mul_zero, mul_zero, add_zero]
    rw [show blkStart θ m + 1 + (n + 1) = r' + 1 by omega, Nat.add_sub_cancel,
      hstep_sum, hjump_sum, hW_succ]
    linarith [hih]

/-- Explicit constants for `|blkW0 - 1| ≤ C_Rh * (R * h) + Dstar`. -/
def CRh (d : ℕ) (c0 : ℝ) (K : ℕ) (C9_1 : ℝ) : ℝ :=
  5 * (|alphaJ d| * Ca d + |betaJ d|) +
    4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| +
    4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) +
    4 * Lh d * (Bc c0 K : ℝ)

def CDstar (d : ℕ) (c0 : ℝ) (K : ℕ) (C7 C9_1 : ℝ) : ℝ :=
  5 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) +
    4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| +
    4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
      Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) + 2

lemma CRh_nonneg (d : ℕ) (c0 : ℝ) (K : ℕ) {C9_1 : ℝ} (hC9 : 0 ≤ C9_1) :
    0 ≤ CRh d c0 K C9_1 := by
  unfold CRh
  have h1 := Lh_nonneg d
  have h2 : 0 ≤ Ca d := by unfold Ca Cg; positivity
  positivity

lemma CDstar_nonneg (d : ℕ) (c0 : ℝ) (K : ℕ) (C7 : ℝ) {C9_1 : ℝ} (hC9 : 0 ≤ C9_1) :
    0 ≤ CDstar d c0 K C7 C9_1 := by
  unfold CDstar
  have h1 := (Cg_pos d).le
  positivity

def Dstar {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h C7 C9_1 : ℝ) (R : ℕ) {K NB : ℕ}
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) : ℝ :=
  CDstar d c0 K C7 C9_1 *
    (Real.sqrt (totC G d c0 W O h R θ a₀ x σ w) +
      Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w))

lemma Dstar_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (h C7 : ℝ) {C9_1 : ℝ} (hC9 : 0 ≤ C9_1)
    (R : ℕ) {K NB : ℕ} (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (w : List (Fin d)) :
    0 ≤ Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by
  unfold Dstar
  exact mul_nonneg (CDstar_nonneg d c0 K C7 hC9) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma ex_Dstar_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) {c0 C7 C9_1 : ℝ} (hc0 : 0 < c0) (hC9 : 0 ≤ C9_1)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh : 0 ≤ h) (σ : V → Bool) :
    CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) ≤
      2 * CDstar d c0 K C7 C9_1 ^ 2 * (1 + ((K : ℝ) + 1) * Crem d) *
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (totC G d c0 W O h R θ a₀ x σ) := by
  have hκu := κUnif_isKernel (d := d) (by omega)
  have hpt : ∀ u : List (Fin d), u.length = totLen θ →
      Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ ([] ++ u) ^ 2 ≤
        2 * CDstar d c0 K C7 C9_1 ^ 2 *
          (totC G d c0 W O h R θ a₀ x σ ([] ++ u) + MstarSq G d c0 W O h R θ a₀ x σ ([] ++ u)) := by
    intro u _
    unfold Dstar
    rw [mul_pow]
    have h1 : (Real.sqrt (totC G d c0 W O h R θ a₀ x σ ([] ++ u)) +
          Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ ([] ++ u))) ^ 2 ≤
        2 * (Real.sqrt (totC G d c0 W O h R θ a₀ x σ ([] ++ u)) ^ 2 +
          Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ ([] ++ u)) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (totC G d c0 W O h R θ a₀ x σ ([] ++ u)) -
        Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ ([] ++ u)))]
    rw [Real.sq_sqrt (totC_nonneg G d c0 W O h R θ a₀ x σ _),
      Real.sq_sqrt (MstarSq_nonneg G d c0 W O h R θ a₀ x σ _)] at h1
    nlinarith [sq_nonneg (CDstar d c0 K C7 C9_1)]
  calc CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
        (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2)
      ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
          (fun w => 2 * CDstar d c0 K C7 C9_1 ^ 2 *
            (totC G d c0 W O h R θ a₀ x σ w + MstarSq G d c0 W O h R θ a₀ x σ w)) :=
        CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu (totLen θ) [] hpt
    _ = 2 * CDstar d c0 K C7 C9_1 ^ 2 *
          (CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (totC G d c0 W O h R θ a₀ x σ) +
           CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (MstarSq G d c0 W O h R θ a₀ x σ)) := by
        rw [CriticalCounting.HardCore.Walk.Entropy.ex_mul_const, SCProb.ex_add_fun]
    _ ≤ 2 * CDstar d c0 K C7 C9_1 ^ 2 *
          (CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (totC G d c0 W O h R θ a₀ x σ) +
           ((K : ℝ) + 1) * Crem d *
            CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
              (totC G d c0 W O h R θ a₀ x σ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
        exact ex_MstarSq_le G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh σ
    _ = 2 * CDstar d c0 K C7 C9_1 ^ 2 * (1 + ((K : ℝ) + 1) * Crem d) *
          CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (totLen θ) []
            (totC G d c0 W O h R θ a₀ x σ) := by ring

/-- Bound on the predictable `μraw` sum along `[blkStart θ m, r)`. -/
lemma blkW0_μraw_sum_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 δ9_1 C9_1 : ℝ} (hc0 : 0 < c0)
    (hC9 : 0 ≤ C9_1)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ9_1 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_1 → (∀ w, |g w| ≤ δ9_1) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (1 : ℝ) * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
        C9_1 * (a ^ 2 + ∑ w, g w ^ 2))
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hsmall : C7 / Real.sqrt R ≤ min (deltaSmall d) δ9_1)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (σ : V → Bool) {w : List (Fin d)} (hw : w.length = totLen θ) {m r : ℕ} (hm : m < K)
    (hr_lo : blkStart θ m < r) (hr_hi : r ≤ blkStart θ (m + 1))
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take r))
    (hnc : noCrossUpTo G d R θ a₀ x σ (r - 1) w)
    (hW_le2 : ∀ s, blkStart θ m ≤ s → s < r →
      0 ≤ blkW0 G d R θ a₀ x w m s σ ∧ blkW0 G d R θ a₀ x w m s σ ≤ 2)
    (htc_sqrt : totC G d c0 W O h R θ a₀ x σ w ≤
      Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) *
        Real.sqrt (totC G d c0 W O h R θ a₀ x σ w)) :
    |∑ s ∈ Ico (blkStart θ m) r,
        blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)| ≤
      4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) * ((R : ℝ) * h) +
      4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
        Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) *
        Real.sqrt (totC G d c0 W O h R θ a₀ x σ w) := by
  have hτ1N : blkStart θ (m + 1) ≤ totLen θ := blkStart_mono θ hm
  set N := totLen θ
  set u := walkV G d a₀ x w
  set τ := blkStart θ m
  set tc := totC G d c0 W O h R θ a₀ x σ w
  have hterm : ∀ s ∈ Ico τ r,
      |blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)| ≤
      4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h +
        4 * C9_1 * (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
          if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) := by
    intro s hs
    have hs1 := (Finset.mem_Ico.1 hs).1
    have hs2 := (Finset.mem_Ico.1 hs).2
    have hsw : s < w.length := by omega
    have hlen_s : (w.take s).length = s := List.length_take_of_le (le_of_lt hsw)
    have hlv_w : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hs2 (by omega) (by omega) hup
    have hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s) :=
      (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (le_of_lt hsw)).2 hlv_w
    have hok_s : okStep G d c0 W O R θ a₀ x σ (w.take s) := by
      refine ⟨by omega, by rwa [hlen_s], ?_⟩
      rw [hlen_s]
      exact (noCrossUpTo_take G R θ a₀ x σ le_rfl (le_of_lt hsw)).2
        (noCrossUpTo_mono G R θ a₀ x σ (by omega : s ≤ r - 1) hnc)
    have hμ := abs_μraw_le G hd hc0 hC9 hJ7_spec hJ9_1 hdeg hax hR hsmall hθ hh0 σ hok_s
    rw [hlen_s] at hμ
    have hv_eq := vProc_take G hc0 hR hθ W O h a₀ x σ (w := w) (s := s) (m := s) le_rfl (le_of_lt hsw) (by omega)
    have hc_eq : cStep d G h R θ a₀ x (walkV G d a₀ x (w.take s)) s σ = cStep d G h R θ a₀ x u s σ := by
      rw [← walkV_take G d a₀ x w (le_of_lt hsw), cStep_take G h a₀ x u le_rfl σ]
    rw [hv_eq, hc_eq] at hμ
    have hWs := hW_le2 s hs1 hs2
    rw [abs_mul, abs_of_nonneg hWs.1, if_pos hlv_w]
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hμ_nn := abs_nonneg (μraw G d c0 W O R θ a₀ x σ (w.take s))
    calc blkW0 G d R θ a₀ x w m s σ * |μraw G d c0 W O R θ a₀ x σ (w.take s)|
        ≤ 2 * (C9_1 * (2 * (Ca d ^ 2 + (d : ℝ)) * h ^ 2 +
            2 * vProc G d c0 W O h R θ a₀ x σ w s ^ 2 + 2 * cStep d G h R θ a₀ x u s σ)) :=
          mul_le_mul hWs.2 hμ hμ_nn (by norm_num)
      _ = 4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h ^ 2 +
            4 * C9_1 * (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 + cStep d G h R θ a₀ x u s σ) := by ring
      _ ≤ 4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h +
            4 * C9_1 * (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 + cStep d G h R θ a₀ x u s σ) :=
          add_le_add (mul_le_mul_of_nonneg_left hh2 (by positivity)) le_rfl
  have hcard_le : (Ico τ r).card ≤ Bc c0 K * R := by
    rw [Nat.card_Ico]; have := totLen_le_Bc_mul hc0 hR hθ; omega
  have hsub_range : Ico τ r ⊆ range N := by
    intro s hs; rw [Finset.mem_range]; have := (Finset.mem_Ico.1 hs).2; omega
  have hsum_vc : ∑ s ∈ Ico τ r, (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
        if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) ≤
      (9 * Cg d ^ 2 * (d : ℝ) + 1) * tc := by
    calc _ ≤ ∑ s ∈ range N, (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
              if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun s _ _ =>
              add_nonneg (sq_nonneg _) (by split_ifs; exact cStep_nonneg G d h R θ a₀ x u s σ; exact le_rfl)
      _ = (∑ s ∈ range N, vProc G d c0 W O h R θ a₀ x σ w s ^ 2) + tc := by
            rw [Finset.sum_add_distrib]; rfl
      _ ≤ 9 * Cg d ^ 2 * (d : ℝ) * tc + tc := by
            refine add_le_add ?_ le_rfl
            have hle : ∑ s ∈ range N, vProc G d c0 W O h R θ a₀ x σ w s ^ 2 ≤
                ∑ s ∈ range (N + 1), vProc G d c0 W O h R θ a₀ x σ w s ^ 2 := by
              rw [Finset.sum_range_succ]; linarith [sq_nonneg (vProc G d c0 W O h R θ a₀ x σ w N)]
            exact hle.trans (sum_vProc_sq_le G hc0 (O := O) (W := W) hax hR hθ h σ hw)
      _ = (9 * Cg d ^ 2 * (d : ℝ) + 1) * tc := by ring
  calc _ ≤ ∑ s ∈ Ico τ r, |blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Ico τ r, (4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h +
          4 * C9_1 * (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
            if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0)) :=
        Finset.sum_le_sum hterm
    _ = ((Ico τ r).card : ℝ) * (4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h) +
          4 * C9_1 * ∑ s ∈ Ico τ r, (vProc G d c0 W O h R θ a₀ x σ w s ^ 2 +
            if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ ((Bc c0 K : ℝ) * (R : ℝ)) * (4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * h) +
          4 * C9_1 * ((9 * Cg d ^ 2 * (d : ℝ) + 1) * tc) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsum_vc (by positivity))
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_le
    _ = 4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) * ((R : ℝ) * h) +
          4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) * tc := by ring
    _ ≤ 4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) * ((R : ℝ) * h) +
          4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
            Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc := by
        refine add_le_add le_rfl ?_
        rw [mul_assoc (4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1))]
        exact mul_le_mul_of_nonneg_left htc_sqrt (by positivity)

/-- Key bound on `|blkW0 w m r - 1|` at a block endpoint `r = blkStart θ (m + 1)` or crossing `r`. -/
lemma blkW0_sub_one_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} (hd : 2 ≤ d) {c0 C7 δ9_1 C9_1 : ℝ} (hc0 : 0 < c0)
    (hC9 : 0 ≤ C9_1)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ9_1 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_1 → (∀ w, |g w| ≤ δ9_1) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (1 : ℝ) * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
        C9_1 * (a ^ 2 + ∑ w, g w ^ 2))
    (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {R : ℕ} (hR : 1 ≤ R) (hsmall : C7 / Real.sqrt R ≤ min (deltaSmall d) δ9_1)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (σ : V → Bool) {w : List (Fin d)} (hw : w.length = totLen θ) {m r : ℕ} (hm : m < K)
    (hr_lo : blkStart θ m < r) (hr_hi : r ≤ blkStart θ (m + 1))
    (hup : liveUpToW G d c0 W O R θ a₀ x (w.take r))
    (hnc : noCrossUpTo G d R θ a₀ x σ (r - 1) w)
    (hend_or : r = blkStart θ (m + 1) ∨ crossAt G d c0 W O R θ a₀ x σ r w) :
    |blkW0 G d R θ a₀ x w m r σ - 1| ≤
      CRh d c0 K C9_1 * ((R : ℝ) * h) + Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d := hsmall.trans (min_le_left _ _)
  have hτ1N : blkStart θ (m + 1) ≤ totLen θ := blkStart_mono θ hm
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hh_le_Rh : h ≤ (R : ℝ) * h := by nlinarith
  set N := totLen θ
  set u := walkV G d a₀ x w
  set τ := blkStart θ m
  set tc := totC G d c0 W O h R θ a₀ x σ w
  have htc_nn : 0 ≤ tc := totC_nonneg G d c0 W O h R θ a₀ x σ w
  have htc_le : tc ≤ (Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2 :=
    totC_le_const G hd hc0 hJ7_spec hdeg hax hR hθ h σ hw
  have htc_sqrt : tc ≤ Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc := by
    have h1 : Real.sqrt tc ≤ Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) :=
      Real.sqrt_le_sqrt htc_le
    calc tc = Real.sqrt tc * Real.sqrt tc := (Real.mul_self_sqrt htc_nn).symm
      _ ≤ Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  -- Helper: `sharpH h (bRef s) ≤ √tc` and `sharpH h (gRef s (vtx (s+1))) ≤ √tc` for `s ∈ Ico τ r`
  have hsh_b_le : ∀ s, τ ≤ s → s < r → sharpH h (bRef d G R θ a₀ x u s σ) ≤ Real.sqrt tc := by
    intro s hs1 hs2
    have hlv : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hs2 (by omega) (by omega) hup
    have h1 : sharpH h (bRef d G R θ a₀ x u s σ) ^ 2 ≤
        if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0 := by
      rw [if_pos hlv]; unfold cStep
      linarith [Finset.sum_nonneg fun y (_ : y ∈ kidsF G (prd a₀ u s) (vtx x u s)) =>
        sq_nonneg (sharpH h (gRef d G R θ x u s y σ))]
    have h2 : (if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) ≤ tc := by
      unfold tc totC
      exact Finset.single_le_sum (s := range (totLen θ))
        (f := fun j => if liveAtStep G d c0 W O R θ a₀ x w j then cStep d G h R θ a₀ x u j σ else 0)
        (fun j _ => by
          split_ifs
          · exact cStep_nonneg G d h R θ a₀ x u j σ
          · exact le_rfl)
        (Finset.mem_range.2 (by omega))
    rw [← Real.sqrt_sq (sharpH_nonneg _ _)]
    exact Real.sqrt_le_sqrt (h1.trans h2)
  have hsh_g_le : ∀ s, τ ≤ s → s < r →
      sharpH h (gRef d G R θ x u s (vtx x u (s + 1)) σ) ≤ Real.sqrt tc := by
    intro s hs1 hs2
    have hlv : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hs2 (by omega) (by omega) hup
    have hrt_r : walkV G d a₀ x (w.take r) ∈ rtPre G a₀ x r := by
      have hlen_r : (w.take r).length = r := List.length_take_of_le (by omega)
      have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hax (by rw [hlen_r]; omega) hup
      rwa [hlen_r] at this
    have hv_kid : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) := by
      have hprops := (mem_rtPre_iff G a₀ x r (walkV G d a₀ x (w.take r))).1 hrt_r
      have htake_r := walkV_take G d a₀ x w (by omega : r ≤ w.length)
      have hlen_ur : (walkV G d a₀ x (w.take r)).length = r + 1 := hprops.2.2.2.1
      have hv_s : vtx x u s = (walkV G d a₀ x (w.take r))[s]'(by omega) := by
        rw [← vtx_take x u (by omega : s < r + 1), htake_r]
        unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]
      have hv_s1 : vtx x u (s + 1) = (walkV G d a₀ x (w.take r))[s + 1]'(by omega) := by
        rw [← vtx_take x u (by omega : s + 1 < r + 1), htake_r]
        unfold vtx; rw [List.getD_eq_getElem _ _ (by omega)]
      have hadj : G.Adj (vtx x u s) (vtx x u (s + 1)) := by
        rw [hv_s, hv_s1]
        exact List.isChain_iff_getElem.1 hprops.2.2.1 s (by omega)
      have hne : vtx x u (s + 1) ≠ prd a₀ u s := by
        rw [← prd_take a₀ u (by omega : s ≤ r + 1), htake_r]
        cases s with
        | zero =>
          unfold prd; simp only [↓reduceIte]; rw [hv_s1]
          intro heq
          have hmem : (walkV G d a₀ x (w.take r))[0 + 1]'(by omega) ∈ walkV G d a₀ x (w.take r) :=
            List.getElem_mem _
          rw [heq] at hmem
          exact hprops.2.2.2.2 hmem
        | succ s' =>
          have hpr : prd a₀ (walkV G d a₀ x (w.take r)) (s' + 1) =
              (walkV G d a₀ x (w.take r))[s']'(by omega) := by
            unfold prd; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ (by omega)]
          rw [hv_s1, hpr]
          intro heq
          have := nodup_getElem_eq hprops.2.1 (by omega : s' + 2 < (walkV G d a₀ x (w.take r)).length)
            (by omega : s' < (walkV G d a₀ x (w.take r)).length) heq
          omega
      unfold kidsF
      exact Finset.mem_erase.2 ⟨hne, (G.mem_neighborFinset _ _).2 hadj⟩
    have h1 : sharpH h (gRef d G R θ x u s (vtx x u (s + 1)) σ) ^ 2 ≤
        if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0 := by
      rw [if_pos hlv]; unfold cStep
      have hsin := Finset.single_le_sum
        (fun y (_ : y ∈ kidsF G (prd a₀ u s) (vtx x u s)) =>
          sq_nonneg (sharpH h (gRef d G R θ x u s y σ))) hv_kid
      linarith [sq_nonneg (sharpH h (bRef d G R θ a₀ x u s σ))]
    have h2 : (if liveAtStep G d c0 W O R θ a₀ x w s then cStep d G h R θ a₀ x u s σ else 0) ≤ tc := by
      unfold tc totC
      exact Finset.single_le_sum (s := range (totLen θ))
        (f := fun j => if liveAtStep G d c0 W O R θ a₀ x w j then cStep d G h R θ a₀ x u j σ else 0)
        (fun j _ => by
          split_ifs
          · exact cStep_nonneg G d h R θ a₀ x u j σ
          · exact le_rfl)
        (Finset.mem_range.2 (by omega))
    rw [← Real.sqrt_sq (sharpH_nonneg _ _)]
    exact Real.sqrt_le_sqrt (h1.trans h2)
  -- Helper: `0 ≤ blkW0 w m s ≤ 2` for `s ∈ Ico τ r` and `0 ≤ blkW0 w m r ≤ 4`
  have hW_le2 : ∀ s, τ ≤ s → s < r → 0 ≤ blkW0 G d R θ a₀ x w m s σ ∧ blkW0 G d R θ a₀ x w m s σ ≤ 2 := by
    intro s hs1 hs2
    have hup_s : liveUpToW G d c0 W O R θ a₀ x (w.take s) := by
      have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := w.take r) (m := s)
        (by rw [List.length_take_of_le (by omega)]; omega) hup
      rwa [List.take_take, Nat.min_eq_left (le_of_lt hs2)] at this
    exact ⟨blkW0_nonneg_of_liveUpToW G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ σ
        (by omega) (by omega) hup_s,
      hnc m hm s hs1 (by omega)⟩
  have hWr_le4 : |blkW0 G d R θ a₀ x w m r σ| ≤ 4 := by
    have hprev := hW_le2 (r - 1) (by omega) (by omega)
    have hlv_last : liveAtStep G d c0 W O R θ a₀ x w (r - 1) :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x (by omega : r - 1 < r) (by omega) (by omega) hup
    have hlv_last_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take (r - 1))) (batOf R θ (r - 1)) :=
      (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (by omega)).2 hlv_last
    have hT := T0Ref_mem_half_two_of_liveAt hd hc0 hJ7_spec G hdeg hax hR hδ_sm hθ σ
      (by omega) (by omega) hlv_last_s
    have hsplit : blkW0 G d R θ a₀ x w m r σ =
        blkW0 G d R θ a₀ x w m (r - 1) σ * T0Ref d G R θ a₀ x u (r - 1) σ := by
      unfold blkW0
      have hIco : Ico τ r = insert (r - 1) (Ico τ (r - 1)) := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp), mul_comm]
    rw [hsplit, abs_of_nonneg (mul_nonneg hprev.1 (by linarith [hT.1]))]
    nlinarith [hprev.1, hprev.2, hT.1, hT.2]
  -- Telescoping identity
  have htel := telescope_blkW0 G hd hc0 hax hR hθ σ hw hm hr_lo hr_hi hup hnc
  have hid : blkW0 G d R θ a₀ x w m r σ - 1 =
      (blkW0 G d R θ a₀ x w m r σ *
        Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) -
        Hm d 1 (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ)) -
      blkW0 G d R θ a₀ x w m r σ *
        (Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) - 1) +
      (Hm d 1 (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ) - 1) := by ring
  rw [hid, htel]
  -- Bound piece 1: `|Hm(τ) - 1|`
  have hP1 : |Hm d 1 (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ) - 1| ≤
      (|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
      (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc := by
    have h0 := Hm_sub_one_abs_le d zero_le_one (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ)
    rw [one_mul] at h0
    have hup_τ : liveUpToW G d c0 W O R θ a₀ x (w.take τ) := by
      have := liveUpToW_prefix G hc0 hR hθ W O a₀ x (w := w.take r) (m := τ)
        (by rw [List.length_take_of_le (by omega)]; omega) hup
      rwa [List.take_take, Nat.min_eq_left (le_of_lt hr_lo)] at this
    have ha_τ := abs_aRef_le_vProc G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh0 σ
      (by omega) (by omega) hup_τ
    have hv_τ := vProc_le_sqrt_totC G hc0 (O := O) (W := W) hax hR hθ h σ hw (by omega : τ ≤ N)
    have hb_τ : |bRef d G R θ a₀ x u τ σ| ≤ h + Real.sqrt tc :=
      (abs_le_add_sharpH hh0 _).trans (add_le_add le_rfl (hsh_b_le τ le_rfl hr_lo))
    have ha_bd : |aRef d G R θ a₀ x u σ τ| ≤
        Ca d * ((R : ℝ) * h) + 3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt tc := by
      have h1 : Ca d * h ≤ Ca d * ((R : ℝ) * h) := mul_le_mul_of_nonneg_left hh_le_Rh (Ca_pos hd).le
      linarith [ha_τ, hv_τ]
    have hb_bd : |bRef d G R θ a₀ x u τ σ| ≤ (R : ℝ) * h + Real.sqrt tc := by
      linarith [hb_τ, hh_le_Rh]
    calc |Hm d 1 (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ) - 1|
        ≤ |alphaJ d| * |aRef d G R θ a₀ x u σ τ| + |betaJ d| * |bRef d G R θ a₀ x u τ σ| := h0
      _ ≤ |alphaJ d| * (Ca d * ((R : ℝ) * h) + 3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt tc) +
            |betaJ d| * ((R : ℝ) * h + Real.sqrt tc) :=
          add_le_add (mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hb_bd (abs_nonneg _))
      _ = _ := by ring
  -- Bound piece 2: `|blkW0 r * (Hm(r) - 1)|`
  have hP2 : |blkW0 G d R θ a₀ x w m r σ *
        (Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) - 1)| ≤
      4 * (|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
      4 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc := by
    rw [abs_mul]
    have h0 := Hm_sub_one_abs_le d zero_le_one (aRef d G R θ a₀ x u σ r)
      (gRef d G R θ x u (r - 1) (vtx x u r) σ)
    rw [one_mul] at h0
    have ha_r := abs_aRef_le_vProc G hd hc0 hJ7_spec hdeg hax hR hδ_sm hθ hh0 σ
      (by omega) (by omega) hup
    have hv_r := vProc_le_sqrt_totC G hc0 (O := O) (W := W) hax hR hθ h σ hw (by omega : r ≤ N)
    have hg_r : |gRef d G R θ x u (r - 1) (vtx x u r) σ| ≤ h + Real.sqrt tc := by
      have hr1 : (r - 1) + 1 = r := by omega
      have hsh := hsh_g_le (r - 1) (by omega) (by omega)
      rw [hr1] at hsh
      exact (abs_le_add_sharpH hh0 _).trans (add_le_add le_rfl hsh)
    have ha_bd : |aRef d G R θ a₀ x u σ r| ≤
        Ca d * ((R : ℝ) * h) + 3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt tc := by
      have h1 : Ca d * h ≤ Ca d * ((R : ℝ) * h) := mul_le_mul_of_nonneg_left hh_le_Rh (Ca_pos hd).le
      linarith [ha_r, hv_r]
    have hg_bd : |gRef d G R θ x u (r - 1) (vtx x u r) σ| ≤ (R : ℝ) * h + Real.sqrt tc := by
      linarith [hg_r, hh_le_Rh]
    have hH_bd : |Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) - 1| ≤
        (|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
        (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc := by
      calc _ ≤ |alphaJ d| * |aRef d G R θ a₀ x u σ r| +
            |betaJ d| * |gRef d G R θ x u (r - 1) (vtx x u r) σ| := h0
        _ ≤ |alphaJ d| * (Ca d * ((R : ℝ) * h) + 3 * Cg d * Real.sqrt (d : ℝ) * Real.sqrt tc) +
              |betaJ d| * ((R : ℝ) * h + Real.sqrt tc) :=
            add_le_add (mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _))
        _ = _ := by ring
    calc |blkW0 G d R θ a₀ x w m r σ| *
          |Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) - 1|
        ≤ 4 * ((|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
            (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc) :=
          mul_le_mul hWr_le4 hH_bd (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  -- Bound piece 3: junction sum
  have hP3 : |∑ s ∈ (Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
        blkW0 G d R θ a₀ x w m s σ * betaJ d *
          (bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ)| ≤
      4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * ((R : ℝ) * h) +
      4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * Real.sqrt tc := by
    have hcard : ((Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1))).card ≤
        K * nbMax c0 :=
      (card_junctions_le hc0 hR hθ (by omega)).trans (nBat_le hc0 hR hθ)
    have hterm : ∀ s ∈ (Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
        |blkW0 G d R θ a₀ x w m s σ * betaJ d *
          (bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ)| ≤
        4 * |betaJ d| * ((R : ℝ) * h) + 4 * |betaJ d| * Real.sqrt tc := by
      intro s hs
      have hs_ioo := (Finset.mem_filter.1 hs).1
      have hs1 := (Finset.mem_Ioo.1 hs_ioo).1
      have hs2 := (Finset.mem_Ioo.1 hs_ioo).2
      have hWs := hW_le2 s (le_of_lt hs1) hs2
      have hb_s : |bRef d G R θ a₀ x u s σ| ≤ h + Real.sqrt tc :=
        (abs_le_add_sharpH hh0 _).trans (add_le_add le_rfl (hsh_b_le s (le_of_lt hs1) hs2))
      have hg_s : |gRef d G R θ x u (s - 1) (vtx x u s) σ| ≤ h + Real.sqrt tc := by
        have hsh := hsh_g_le (s - 1) (by omega) (by omega)
        rw [show s - 1 + 1 = s by omega] at hsh
        exact (abs_le_add_sharpH hh0 _).trans (add_le_add le_rfl hsh)
      have hdiff : |bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ| ≤
          2 * ((R : ℝ) * h) + 2 * Real.sqrt tc := by
        calc _ ≤ |bRef d G R θ a₀ x u s σ| + |gRef d G R θ x u (s - 1) (vtx x u s) σ| := abs_sub _ _
          _ ≤ (h + Real.sqrt tc) + (h + Real.sqrt tc) := add_le_add hb_s hg_s
          _ ≤ 2 * ((R : ℝ) * h) + 2 * Real.sqrt tc := by linarith [hh_le_Rh]
      rw [abs_mul, abs_mul, abs_of_nonneg hWs.1]
      calc blkW0 G d R θ a₀ x w m s σ * |betaJ d| *
            |bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ|
          ≤ (2 * |betaJ d|) * (2 * ((R : ℝ) * h) + 2 * Real.sqrt tc) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hWs.2 (abs_nonneg _)) hdiff (abs_nonneg _)
              (by positivity)
        _ = 4 * |betaJ d| * ((R : ℝ) * h) + 4 * |betaJ d| * Real.sqrt tc := by ring
    calc _ ≤ ∑ s ∈ (Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
            |blkW0 G d R θ a₀ x w m s σ * betaJ d *
              (bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ (Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
            (4 * |betaJ d| * ((R : ℝ) * h) + 4 * |betaJ d| * Real.sqrt tc) :=
          Finset.sum_le_sum hterm
      _ = (((Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1))).card : ℝ) *
            (4 * |betaJ d| * ((R : ℝ) * h) + 4 * |betaJ d| * Real.sqrt tc) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * (nbMax c0 : ℝ)) *
            (4 * |betaJ d| * ((R : ℝ) * h) + 4 * |betaJ d| * Real.sqrt tc) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = 4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * ((R : ℝ) * h) +
            4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * Real.sqrt tc := by ring
  -- Split the `Iraw` sum into `μraw + Xclip + Xrem`
  have hIraw_split : ∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ *
        (if hs : s < w.length then Iraw G d c0 W O R θ a₀ x σ (w.take s) (w[s]'hs) else 0) =
      (∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)) +
      (∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ *
        (if hs : s < w.length then Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0)) +
      (SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take r) -
        SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take τ)) := by
    rw [pathSum_take_sub _ w (le_of_lt hr_lo) (by omega)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 := (Finset.mem_Ico.1 hs).1
    have hs2 := (Finset.mem_Ico.1 hs).2
    have hsw : s < w.length := by omega
    rw [dif_pos hsw, dif_pos hsw, dif_pos hsw]
    have hlen_s : (w.take s).length = s := List.length_take_of_le (le_of_lt hsw)
    have hlv_w : liveAtStep G d c0 W O R θ a₀ x w s :=
      liveAtStep_of_liveUpToW G hc0 hR hθ W O a₀ x hs2 (by omega) (by omega) hup
    have hlv_s : liveAt G d c0 W O R θ a₀ x (walkV G d a₀ x (w.take s)) (batOf R θ s) :=
      (liveAtStep_take G hc0 hR hθ W O a₀ x (by omega) le_rfl (le_of_lt hsw)).2 hlv_w
    have hok_s : okStep G d c0 W O R θ a₀ x σ (w.take s) := by
      refine ⟨by omega, by rwa [hlen_s], ?_⟩
      rw [hlen_s]
      exact (noCrossUpTo_take G R θ a₀ x σ le_rfl (le_of_lt hsw)).2
        (noCrossUpTo_mono G R θ a₀ x σ (by omega : s ≤ r - 1) hnc)
    have hXstep_eq : Xstep G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hsw) =
        blkW0 G d R θ a₀ x w m s σ * Xrem G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hsw) := by
      unfold Xstep Wpre
      rw [if_pos hok_s, hlen_s, blk_of_batOf_eq hc0 hR hθ hm hs1 (lt_of_lt_of_le hs2 hr_hi),
        blkW0_take G R θ a₀ x w le_rfl (le_of_lt hsw) σ]
    rw [hXstep_eq, Iraw_decomp G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hsw)]
    ring
  -- Bound piece 4: predictable `μraw` sum
  have hP4 : |∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)| ≤
      4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) * ((R : ℝ) * h) +
      4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
        Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc :=
    blkW0_μraw_sum_le G hd hc0 hC9 hJ7_spec hJ9_1 hdeg hax hR hsmall hθ hh0 hh1 σ hw hm
      hr_lo hr_hi hup hnc hW_le2 htc_sqrt
  -- Bound piece 5: clipped centered sum
  have hP5 : |∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ *
        (if hs : s < w.length then Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0)| ≤
      4 * Lh d * (Bc c0 K : ℝ) * ((R : ℝ) * h) := by
    have hcard_le : (Ico τ r).card ≤ Bc c0 K * R := by
      rw [Nat.card_Ico]; have := totLen_le_Bc_mul hc0 hR hθ; omega
    have hterm : ∀ s ∈ Ico τ r,
        |blkW0 G d R θ a₀ x w m s σ *
          (if hs : s < w.length then Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0)| ≤
        4 * Lh d * h := by
      intro s hs
      have hs1 := (Finset.mem_Ico.1 hs).1
      have hs2 := (Finset.mem_Ico.1 hs).2
      have hsw : s < w.length := by omega
      rw [dif_pos hsw, abs_mul]
      have hWs := hW_le2 s hs1 hs2
      rw [abs_of_nonneg hWs.1]
      have hXc := abs_Xclip_le G (by omega) c0 W O hh0 R θ a₀ x σ (w.take s) (w[s]'hsw)
      calc blkW0 G d R θ a₀ x w m s σ * |Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hsw)|
          ≤ 2 * (2 * Lh d * h) := mul_le_mul hWs.2 hXc (abs_nonneg _) (by norm_num)
        _ = 4 * Lh d * h := by ring
    calc _ ≤ ∑ s ∈ Ico τ r, |blkW0 G d R θ a₀ x w m s σ *
            (if hs : s < w.length then Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Ico τ r, (4 * Lh d * h) := Finset.sum_le_sum hterm
      _ = ((Ico τ r).card : ℝ) * (4 * Lh d * h) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Bc c0 K : ℝ) * (R : ℝ)) * (4 * Lh d * h) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num) (Lh_nonneg d)) hh0)
          exact_mod_cast hcard_le
      _ = 4 * Lh d * (Bc c0 K : ℝ) * ((R : ℝ) * h) := by ring
  -- Bound piece 6: martingale sum `|pathSum Xstep (w.take r) - pathSum Xstep (w.take τ)| ≤ 2 √MstarSq`
  have hP6 : |SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take r) -
        SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take τ)| ≤
      2 * Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) := by
    have hτ_bd := abs_pathSum_Xstep_le_sqrt_MstarSq G d c0 W O h R θ a₀ x σ w (le_of_lt hm)
    have hr_bd : |SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take r)| ≤
        Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) := by
      rcases hend_or with rfl | hcross
      · exact abs_pathSum_Xstep_le_sqrt_MstarSq G d c0 W O h R θ a₀ x σ w (by omega)
      · rw [pathSum_Xstep_eq_of_crossAt G c0 W O h R θ a₀ x σ hw hcross]
        have hK_eq : w.take (blkStart θ K) = w := List.take_of_length_le (by rw [hw]; exact le_rfl)
        simpa [hK_eq] using abs_pathSum_Xstep_le_sqrt_MstarSq G d c0 W O h R θ a₀ x σ w le_rfl
    calc _ ≤ |SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take r)| +
          |SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take τ)| := abs_sub _ _
      _ ≤ _ := by linarith
  -- Combine all 6 pieces
  rw [hIraw_split]
  set S_μ := ∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ * μraw G d c0 W O R θ a₀ x σ (w.take s)
  set S_c := ∑ s ∈ Ico τ r, blkW0 G d R θ a₀ x w m s σ *
    (if hs : s < w.length then Xclip G d c0 W O h R θ a₀ x σ (w.take s) (w[s]'hs) else 0)
  set S_m := SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take r) -
    SCProb.pathSum (Xstep G d c0 W O h R θ a₀ x σ) (w.take τ)
  set S_j := ∑ s ∈ (Ioo τ r).filter (fun s => batOf R θ s ≠ batOf R θ (s - 1)),
    blkW0 G d R θ a₀ x w m s σ * betaJ d *
      (bRef d G R θ a₀ x u s σ - gRef d G R θ x u (s - 1) (vtx x u s) σ)
  set E_r := blkW0 G d R θ a₀ x w m r σ *
    (Hm d 1 (aRef d G R θ a₀ x u σ r) (gRef d G R θ x u (r - 1) (vtx x u r) σ) - 1)
  set E_τ := Hm d 1 (aRef d G R θ a₀ x u σ τ) (bRef d G R θ a₀ x u τ σ) - 1
  have htri : |(S_μ + S_c + S_m + S_j) - E_r + E_τ| ≤
      |S_μ| + |S_c| + |S_m| + |S_j| + |E_r| + |E_τ| := by
    have h1 := abs_add_le ((S_μ + S_c + S_m + S_j) - E_r) E_τ
    have h2 := abs_sub (S_μ + S_c + S_m + S_j) E_r
    have h3 := abs_add_le (S_μ + S_c + S_m) S_j
    have h4 := abs_add_le (S_μ + S_c) S_m
    have h5 := abs_add_le S_μ S_c
    linarith
  have hD_ge2 : 2 ≤ CDstar d c0 K C7 C9_1 := by
    unfold CDstar
    have h1 := (Cg_pos d).le
    have h2 : 0 ≤ 5 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) := by positivity
    have h3 : 0 ≤ 4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| := by positivity
    have h4 : 0 ≤ 4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
        Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) := by positivity
    linarith
  have hCRh_eq : CRh d c0 K C9_1 * ((R : ℝ) * h) =
      (|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
      4 * (|alphaJ d| * Ca d + |betaJ d|) * ((R : ℝ) * h) +
      4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * ((R : ℝ) * h) +
      4 * C9_1 * (Ca d ^ 2 + (d : ℝ)) * (Bc c0 K : ℝ) * ((R : ℝ) * h) +
      4 * Lh d * (Bc c0 K : ℝ) * ((R : ℝ) * h) := by
    unfold CRh; ring
  have hD_le :
      (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
      4 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
      4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * Real.sqrt tc +
      4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
        Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc +
      2 * Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) ≤
      Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by
    have h1 : (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
        4 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
        4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * Real.sqrt tc +
        4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
          Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc ≤
        CDstar d c0 K C7 C9_1 * Real.sqrt tc := by
      have hdiff : CDstar d c0 K C7 C9_1 * Real.sqrt tc -
          ((|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
          4 * (|alphaJ d| * 3 * Cg d * Real.sqrt (d : ℝ) + |betaJ d|) * Real.sqrt tc +
          4 * ((K : ℝ) * (nbMax c0 : ℝ)) * |betaJ d| * Real.sqrt tc +
          4 * C9_1 * (9 * Cg d ^ 2 * (d : ℝ) + 1) *
            Real.sqrt ((Bc c0 K : ℝ) * ((d : ℝ) + 1) * C7 ^ 2) * Real.sqrt tc) =
          2 * Real.sqrt tc := by unfold CDstar; ring
      linarith [Real.sqrt_nonneg tc]
    have h2 : 2 * Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) ≤
        CDstar d c0 K C7 C9_1 * Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) :=
      mul_le_mul_of_nonneg_right hD_ge2 (Real.sqrt_nonneg _)
    have hD_eq : Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w =
        CDstar d c0 K C7 C9_1 * Real.sqrt tc +
        CDstar d c0 K C7 C9_1 * Real.sqrt (MstarSq G d c0 W O h R θ a₀ x σ w) := by
      unfold Dstar; rw [mul_add]
    linarith
  linarith [htri, hP1, hP2, hP3, hP4, hP5, hP6, hCRh_eq, hD_le]

/-! ### Crossing event extraction, uniqueness, and large-`R` bound -/

lemma crossAt_extract_blk {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ)
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) {t : ℕ} {w : List (Fin d)}
    (hcross : crossAt G d c0 W O R θ a₀ x σ t w) :
    ∃ m < K, blkStart θ m < t ∧ t ≤ blkStart θ (m + 1) ∧ 2 < blkW0 G d R θ a₀ x w m t σ := by
  obtain ⟨ht1, htN, _, hnc_prev, hnc_curr⟩ := hcross
  unfold noCrossUpTo at hnc_curr
  push Not at hnc_curr
  rcases hnc_curr with ⟨m, hmK, r, hr1, hr2, hgt2⟩
  have hrt : r = t := by
    by_contra hne
    have hr_le : r ≤ min (t - 1) (blkStart θ (m + 1)) := by omega
    linarith [hnc_prev m hmK r hr1 hr_le]
  subst hrt
  have hlt : blkStart θ m < r := by
    rcases eq_or_lt_of_le hr1 with heq | hlt
    · exfalso
      have : blkW0 G d R θ a₀ x w m r σ = 1 := by
        unfold blkW0; rw [heq, Finset.Ico_self, Finset.prod_empty]
      linarith
    · exact hlt
  exact ⟨m, hmK, hlt, le_trans hr2 (min_le_right _ _), hgt2⟩

lemma crossAt_unique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) {t₁ t₂ : ℕ} {w : List (Fin d)}
    (h1 : crossAt G d c0 W O R θ a₀ x σ t₁ w) (h2 : crossAt G d c0 W O R θ a₀ x σ t₂ w) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd (noCrossUpTo_mono G R θ a₀ x σ (by omega : t₁ ≤ t₂ - 1) h2.2.2.2.1) h1.2.2.2.2
  · exact heq
  · exact absurd (noCrossUpTo_mono G R θ a₀ x σ (by omega : t₂ ≤ t₁ - 1) h1.2.2.2.1) h2.2.2.2.2

lemma exists_crossAt_of_not_noCross {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d K : ℕ} {c0 : ℝ} {R : ℕ} {θ : RPar K (nbMax c0)}
    (hc0 : 0 < c0) (hR : 1 ≤ R) (hθ : θ ∈ parSet c0 K R)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (σ : V → Bool) {w : List (Fin d)}
    (hw : w.length = totLen θ) (hup : liveUpToW G d c0 W O R θ a₀ x w)
    (hnc : ¬ noCrossUpTo G d R θ a₀ x σ (totLen θ) w) :
    ∃ t ∈ Icc 1 (totLen θ), crossAt G d c0 W O R θ a₀ x σ t w := by
  classical
  have hex : ∃ t, ¬ noCrossUpTo G d R θ a₀ x σ t w := ⟨totLen θ, hnc⟩
  set t := Nat.find hex
  have ht_not : ¬ noCrossUpTo G d R θ a₀ x σ t w := Nat.find_spec hex
  have ht_le : t ≤ totLen θ := Nat.find_min' hex hnc
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_not
    exact ht_not (noCrossUpTo_zero G R θ a₀ x σ w)
  have ht_prev : noCrossUpTo G d R θ a₀ x σ (t - 1) w := by
    by_contra hbad
    exact Nat.find_min hex (by omega : t - 1 < t) hbad
  have hup_t : liveUpToW G d c0 W O R θ a₀ x (w.take t) :=
    liveUpToW_prefix G hc0 hR hθ W O a₀ x (by omega) hup
  exact ⟨t, Finset.mem_Icc.2 ⟨ht1, ht_le⟩, ht1, ht_le, hup_t, ht_prev, ht_not⟩

open Classical in
/-- Pointwise no-crossing bound for `Jm ^ 2` at a fixed parameter `θ ∈ parSet c0 K R`. -/
lemma large_R_nocross_pt {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    {lamLo Cb c0 ρ κ η C7 C8 δ9_1 C9_1 : ℝ}
    (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ)
    (hη0 : 0 < η) (hη_κ : η ≤ κ) (hη_ρ : η ≤ 5 * (-Real.log ρ) / c0)
    (hC8 : 0 ≤ C8) (hC9_1 : 0 ≤ C9_1)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ8_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x →
      ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    (hJ9_1 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_1 → (∀ w, |g w| ≤ δ9_1) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (1 : ℝ) * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
        C9_1 * (a ^ 2 + ∑ w, g w ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hsmall1 : C7 / Real.sqrt (Rsc G d c0 W x) ≤ min (deltaSmall d) δ9_1)
    (hh_le1 : Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹) ≤ 1)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {w : List (Fin d)} (hw : w.length = totLen θ)
    (hup : liveUpToW G d c0 W O (Rsc G d c0 W x) θ a₀ x w)
    (hnc : noCrossUpTo G d (Rsc G d c0 W x) θ a₀ x σ (totLen θ) w) :
    Jm G d lam (Rsc G d c0 W x) θ a₀ x (walkV G d a₀ x w) K σ ^ 2 ≤
      (2 * C8 * (1 + κ⁻¹) + 1) ^ 2 * (4 * C8 + CRh d c0 K C9_1 + 1) ^ (2 * (K - 1)) *
        ((Rsc G d c0 W x : ℝ) *
          (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) +
      (2 * C8 * (1 + κ⁻¹) + 1) ^ (2 * (K - 1)) * (4 * C8 + CRh d c0 K C9_1 + 1) ^ 2 *
        Dstar G d c0 W O (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹))
          C7 C9_1 (Rsc G d c0 W x) θ a₀ x σ w ^ 2 := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
    linarith
  have hq_le1 : 1 - (d : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.2 hd_pos]
  set h := Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)
  have hh0 : 0 ≤ h := by positivity
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d := hsmall1.trans (min_le_left _ _)
  set N := totLen θ
  set M0 : ℝ := 2 * C8 * (1 + κ⁻¹) + 1
  set C1 : ℝ := 4 * C8 + CRh d c0 K C9_1 + 1
  have hM0_nn : 0 ≤ M0 := by unfold M0; positivity
  have hC1_nn : 0 ≤ C1 := by
    unfold C1
    have := CRh_nonneg d c0 K hC9_1
    positivity
  have hrt : walkV G d a₀ x w ∈ rtPre G a₀ x N := by
    have := walkV_mem_rtPre_of_liveUpToW G hc0 hR hθ hrow.dart (by omega) hup
    rwa [hw] at this
  have hok : okBef G d c0 W O R θ a₀ x (walkV G d a₀ x w) (nBat R θ) :=
    (liveUpToW_totLen_iff G hc0 hR hθ W O a₀ x hw).1 hup
  -- Universal bound `|blkW i - 1| ≤ M0` for all `i < K`
  have hblk_M0 : ∀ i < K, |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ≤ M0 := by
    intro i hi
    have hW0_le2 : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ≤ 2 :=
      hnc i hi (blkStart θ (i + 1)) (blkStart_mono θ (Nat.le_succ i))
        (le_min (blkStart_mono θ hi) le_rfl)
    have hup_i : liveUpToW G d c0 W O R θ a₀ x (w.take (blkStart θ (i + 1))) :=
      liveUpToW_prefix G hc0 hR hθ W O a₀ x (by rw [hw]; exact blkStart_mono θ hi) hup
    have hW0_nn : 0 ≤ blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ :=
      blkW0_nonneg_of_liveUpToW G hd hc0 hJ7_spec hdeg hrow.dart hR hδ_sm hθ σ
        (by rw [hw]; exact blkStart_mono θ hi) (blkStart_mono θ hi) hup_i
    have hj8 := j8_on_block G hc0 hJ8_spec hdeg hrow hθ hrt hok hσ hi
    have hcoef : C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤ C8 * (1 + κ⁻¹) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_one₀ hρ0.le hρ1.le) (mul_exp_neg_le_inv hκ (Nat.cast_nonneg R))) hC8
    have hdiff_j8 : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ -
        blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ| ≤ 2 * C8 * (1 + κ⁻¹) := by
      calc _ ≤ C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ := hj8
        _ ≤ (C8 * (1 + κ⁻¹)) * 2 :=
            mul_le_mul hcoef hW0_le2 hW0_nn (by positivity)
        _ = 2 * C8 * (1 + κ⁻¹) := by ring
    have hW0_sub1 : |blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1|
        = |(blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ -
            blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ) +
            (blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ - 1)| := by ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * C8 * (1 + κ⁻¹) + 1 := add_le_add hdiff_j8 hW0_sub1
  -- Sharper bound for `1 ≤ i < K`
  have hblk_sharp : ∀ i, 1 ≤ i → i < K →
      |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ≤
        (4 * C8 + CRh d c0 K C9_1) * ((R : ℝ) * h) + Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by
    intro i hi1 hiK
    have hW0_le2 : blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ ≤ 2 :=
      hnc i hiK (blkStart θ (i + 1)) (blkStart_mono θ (Nat.le_succ i))
        (le_min (blkStart_mono θ hiK) le_rfl)
    have hup_i : liveUpToW G d c0 W O R θ a₀ x (w.take (blkStart θ (i + 1))) :=
      liveUpToW_prefix G hc0 hR hθ W O a₀ x (by rw [hw]; exact blkStart_mono θ hiK) hup
    have hW0_nn : 0 ≤ blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ :=
      blkW0_nonneg_of_liveUpToW G hd hc0 hJ7_spec hdeg hrow.dart hR hδ_sm hθ σ
        (by rw [hw]; exact blkStart_mono θ hiK) (blkStart_mono θ hiK) hup_i
    have hj8 := j8_on_block G hc0 hJ8_spec hdeg hrow hθ hrt hok hσ hiK
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hρ_le : ρ ^ blkStart θ i ≤ (R : ℝ) * h := by
      have hst_ge := blkStart_ge_of_pos hc0 hR (by omega) hθ hi1
      have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
      have hpow_eq : ρ ^ blkStart θ i = Real.exp ((blkStart θ i : ℝ) * Real.log ρ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
      have hexp_le : Real.exp ((blkStart θ i : ℝ) * Real.log ρ) ≤ Real.exp (-(η * (R : ℝ))) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (blkStart θ i : ℝ) * Real.log ρ ≤ (5 * (R : ℝ) / c0) * Real.log ρ :=
          mul_le_mul_of_nonpos_right hst_ge hlog_neg.le
        have h2 : (5 * (R : ℝ) / c0) * Real.log ρ = -(5 * (-Real.log ρ) / c0) * (R : ℝ) := by ring
        have h3 : η * (R : ℝ) ≤ (5 * (-Real.log ρ) / c0) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right hη_ρ (Nat.cast_nonneg R)
        linarith
      have hdiv_ge : Real.exp (-(η * (R : ℝ))) ≤ h :=
        le_div_self (Real.exp_pos _).le hq_pos hq_le1
      rw [hpow_eq]
      calc Real.exp ((blkStart θ i : ℝ) * Real.log ρ) ≤ h := hexp_le.trans hdiv_ge
        _ ≤ (R : ℝ) * h := by nlinarith [hh0]
    have hκ_le : (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ (R : ℝ) * h := by
      have hexp : Real.exp (-(κ * (R : ℝ))) ≤ Real.exp (-(η * (R : ℝ))) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hη_κ (Nat.cast_nonneg (α := ℝ) R)
        linarith
      have hdiv : Real.exp (-(η * (R : ℝ))) ≤ h :=
        le_div_self (Real.exp_pos _).le hq_pos hq_le1
      exact mul_le_mul_of_nonneg_left (hexp.trans hdiv) (Nat.cast_nonneg R)
    have hdiff_j8 : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ -
        blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ| ≤ 4 * C8 * ((R : ℝ) * h) := by
      calc _ ≤ C8 * (ρ ^ blkStart θ i + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ := hj8
        _ ≤ (C8 * ((R : ℝ) * h + (R : ℝ) * h)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hρ_le hκ_le) hC8)
              hW0_le2 hW0_nn (by positivity)
        _ = 4 * C8 * ((R : ℝ) * h) := by ring
    have hlo_i : blkStart θ i < blkStart θ (i + 1) := by
      rw [blkStart_succ θ hiK]
      have := (parSet_len_props hc0 hR hθ ⟨i, hiK⟩).2.2.2
      omega
    have hnc_i : noCrossUpTo G d R θ a₀ x σ (blkStart θ (i + 1) - 1) w :=
      noCrossUpTo_mono G R θ a₀ x σ (by have hle : blkStart θ (i + 1) ≤ totLen θ := blkStart_mono θ hiK; omega) hnc
    have hW0_bd := blkW0_sub_one_le G hd hc0 hC9_1 hJ7_spec hJ9_1 hdeg hrow.dart hR hsmall1
      hθ hh0 hh_le1 σ hw hiK hlo_i le_rfl hup_i hnc_i (Or.inl rfl)
    calc |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1|
        = |(blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ -
            blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ) +
            (blkW0 G d R θ a₀ x w i (blkStart θ (i + 1)) σ - 1)| := by ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * C8 * ((R : ℝ) * h) + (CRh d c0 K C9_1 * ((R : ℝ) * h) +
            Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w) := add_le_add hdiff_j8 hW0_bd
      _ = (4 * C8 + CRh d c0 K C9_1) * ((R : ℝ) * h) +
            Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by ring
  -- Split on `Dstar ≤ R * h` vs `R * h < Dstar`
  have hJm_sq : Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 =
      ∏ i ∈ range K, |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ^ 2 := by
    unfold Jm
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (sq_abs _).symm
  rw [hJm_sq]
  rcases le_or_gt (Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w) ((R : ℝ) * h) with hD_le | hD_gt
  · have hrange : range K = insert 0 (Ico 1 K) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.prod_insert (by simp)]
    have h0_sq : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) 0 σ - 1| ^ 2 ≤ M0 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hblk_M0 0 (by omega)) 2
    have hrest_sq : ∏ i ∈ Ico 1 K, |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ^ 2 ≤
        (C1 * ((R : ℝ) * h)) ^ (2 * (K - 1)) := by
      calc _ ≤ ∏ _i ∈ Ico 1 K, (C1 * ((R : ℝ) * h)) ^ 2 := by
            refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i hi => ?_
            have hi1 := (Finset.mem_Ico.1 hi).1
            have hiK := (Finset.mem_Ico.1 hi).2
            have hb := hblk_sharp i hi1 hiK
            have hb' : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ≤ C1 * ((R : ℝ) * h) := by
              have hC1_eq : C1 * ((R : ℝ) * h) =
                  (4 * C8 + CRh d c0 K C9_1) * ((R : ℝ) * h) + (R : ℝ) * h := by unfold C1; ring
              linarith
            exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
        _ = ((C1 * ((R : ℝ) * h)) ^ 2) ^ (K - 1) := by
            rw [Finset.prod_const, Nat.card_Ico]
        _ = (C1 * ((R : ℝ) * h)) ^ (2 * (K - 1)) := by rw [← pow_mul]
    have hprod_le : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) 0 σ - 1| ^ 2 *
          ∏ i ∈ Ico 1 K, |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ^ 2 ≤
        M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) := by
      calc _ ≤ M0 ^ 2 * (C1 * ((R : ℝ) * h)) ^ (2 * (K - 1)) :=
            mul_le_mul h0_sq hrest_sq (Finset.prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) := by
            rw [mul_pow]; ring
    have h2nd_nn : 0 ≤ M0 ^ (2 * (K - 1)) * C1 ^ 2 *
        Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2 := by positivity
    linarith
  · have h1_mem : 1 ∈ range K := Finset.mem_range.2 (by omega)
    rw [← Finset.mul_prod_erase (range K) _ h1_mem]
    have h1_bd : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) 1 σ - 1| ≤
        C1 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by
      have hb := hblk_sharp 1 le_rfl (by omega)
      have h4C : 0 ≤ 4 * C8 + CRh d c0 K C9_1 := by
        have := CRh_nonneg d c0 K hC9_1; linarith
      have hmul : (4 * C8 + CRh d c0 K C9_1) * ((R : ℝ) * h) ≤
          (4 * C8 + CRh d c0 K C9_1) * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w :=
        mul_le_mul_of_nonneg_left hD_gt.le h4C
      have hC1_eq : C1 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w =
          (4 * C8 + CRh d c0 K C9_1) * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w +
          Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by unfold C1; ring
      linarith
    have h1_sq : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) 1 σ - 1| ^ 2 ≤
        C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1_bd 2
    have hrest_sq : ∏ i ∈ (range K).erase 1,
          |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ^ 2 ≤ M0 ^ (2 * (K - 1)) := by
      calc _ ≤ ∏ _i ∈ (range K).erase 1, M0 ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i hi =>
              pow_le_pow_left₀ (abs_nonneg _)
                (hblk_M0 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))) 2
        _ = (M0 ^ 2) ^ (K - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem h1_mem, Finset.card_range]
        _ = M0 ^ (2 * (K - 1)) := by rw [← pow_mul]
    have hprod_le : |blkW G d lam R θ a₀ x (walkV G d a₀ x w) 1 σ - 1| ^ 2 *
          ∏ i ∈ (range K).erase 1, |blkW G d lam R θ a₀ x (walkV G d a₀ x w) i σ - 1| ^ 2 ≤
        M0 ^ (2 * (K - 1)) * C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2 := by
      calc _ ≤ (C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) * M0 ^ (2 * (K - 1)) :=
            mul_le_mul h1_sq hrest_sq (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = M0 ^ (2 * (K - 1)) * C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2 := by ring
    have h1st_nn : 0 ≤ M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) := by positivity
    linarith

open Classical in
/-- Large-`R` bound for a fixed parameter choice `θ ∈ parSet c0 K R`. -/
lemma large_R_bound {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    {lamLo Cb c0 ρ κ η C7 C8 δ9_1 C9_1 δ9_2 C9_2 : ℝ}
    (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ)
    (hη0 : 0 < η) (hη_κ : η ≤ κ) (hη_ρ : η ≤ 5 * (-Real.log ρ) / c0)
    (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hC9_1 : 0 ≤ C9_1) (hC9_2 : 0 ≤ C9_2)
    (hJ7_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (a₀ x : V), G.Adj a₀ x →
      ∀ R : ℕ, 1 ≤ R → ∀ θ ∈ parSet c0 K R, ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ, (batAt R θ k).start ≤ s →
        s < (batAt R θ k).start + (batAt R θ k).len →
          (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R ∧
          |bRef d G R θ a₀ x u s σ| ≤ C7 / Real.sqrt R)
    (hJ8_spec : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
      RowOK G d lamLo Cb lam O W a₀ x →
      ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    (hJ9_1 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_1 → (∀ w, |g w| ≤ δ9_1) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (1 : ℝ) * Hm d 1 (aNextD d a g v) (g v) - Hm d 1 a (Fd d g)| ≤
        C9_1 * (a ^ 2 + ∑ w, g w ^ 2))
    (hJ9_2 : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ9_2 → (∀ w, |g w| ≤ δ9_2) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ (2 : ℝ) * Hm d 2 (aNextD d a g v) (g v) - Hm d 2 a (Fd d g)| ≤
        C9_2 * (a ^ 2 + ∑ w, g w ^ 2))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hsmall : C7 / Real.sqrt (Rsc G d c0 W x) ≤ min (deltaStep d) (min δ9_1 δ9_2))
    (hRh_half : CRh d c0 K C9_1 * ((Rsc G d c0 W x : ℝ) *
      (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹))) ≤ 1 / 2)
    (hh_le1 : Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹) ≤ 1)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
      (if okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u (nBat (Rsc G d c0 W x) θ) then
        Jm G d lam (Rsc G d c0 W x) θ a₀ x u K σ ^ 2 else 0) ≤
    ((2 * C8 * (1 + κ⁻¹) + 1) ^ 2 * (4 * C8 + CRh d c0 K C9_1 + 1) ^ (2 * (K - 1)) +
      ((2 * C8 * (1 + κ⁻¹) + 1) ^ (2 * (K - 1)) * (4 * C8 + CRh d c0 K C9_1 + 1) ^ 2 +
        4 * (2 + 32 * (1 + C8 * (1 + κ⁻¹)) ^ 2) ^ K *
          (1 + 4 * (4 : ℝ) ^ (K * nbMax c0) *
            Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))) ^ K) *
        (2 * CDstar d c0 K C7 C9_1 ^ 2 * (1 + ((K : ℝ) + 1) * Crem d))) *
      (((Rsc G d c0 W x : ℝ) * (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) /
        (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) +
       ∑ k ∈ range (nBat (Rsc G d c0 W x) θ),
        ∑ u ∈ rtPre G a₀ x ((batAt (Rsc G d c0 W x) θ k).start +
            (batAt (Rsc G d c0 W x) θ k).len),
          ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W x) θ k).start +
            (batAt (Rsc G d c0 W x) θ k).len) *
          (if liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k then
            ∑ s ∈ Icc (batAt (Rsc G d c0 W x) θ k).start
                ((batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len),
              cStep d G (Real.exp (-(η * (Rsc G d c0 W x : ℝ))) / (1 - (d : ℝ)⁻¹))
                (Rsc G d c0 W x) θ a₀ x u s σ
          else 0)) := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hκu := κUnif_isKernel (d := d) (by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
    linarith
  have hq_le1 : 1 - (d : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.2 hd_pos]
  set h := Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)
  have hh0 : 0 ≤ h := by positivity
  have hδ_step : C7 / Real.sqrt R ≤ deltaStep d := hsmall.trans (min_le_left _ _)
  have hδ_sm : C7 / Real.sqrt R ≤ deltaSmall d := hδ_step.trans (deltaStep_le_deltaSmall hd)
  have hsmall1 : C7 / Real.sqrt R ≤ min (deltaSmall d) δ9_1 :=
    le_min hδ_sm ((hsmall.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hsmall2 : C7 / Real.sqrt R ≤ min (deltaStep d) δ9_2 :=
    le_min hδ_step ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _))
  set N := totLen θ
  set M0 : ℝ := 2 * C8 * (1 + κ⁻¹) + 1
  set C1 : ℝ := 4 * C8 + CRh d c0 K C9_1 + 1
  have hM0_nn : 0 ≤ M0 := by unfold M0; positivity
  have hC1_nn : 0 ≤ C1 := by
    unfold C1
    have := CRh_nonneg d c0 K hC9_1
    positivity
  set C_cross : ℝ := (2 + 32 * (1 + C8 * (1 + κ⁻¹)) ^ 2) ^ K *
    (1 + 4 * (4 : ℝ) ^ (K * nbMax c0) *
      Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))) ^ K
  set C_Dsq : ℝ := 2 * CDstar d c0 K C7 C9_1 ^ 2 * (1 + ((K : ℝ) + 1) * Crem d)
  have hM0_ge1 : 1 ≤ M0 := by
    unfold M0
    have : 0 ≤ 2 * C8 * (1 + κ⁻¹) := by positivity
    linarith
  have hC1_ge1 : 1 ≤ C1 := by
    unfold C1; have := CRh_nonneg d c0 K hC9_1; linarith
  have hCcross_nn : 0 ≤ C_cross := by positivity
  have hCDsq_nn : 0 ≤ C_Dsq := by
    unfold C_Dsq; have := Crem_nonneg d; positivity
  -- Rewrite LHS as `ex (κUnif d) N []`
  have hLHS_ex : ∑ u ∈ rtPre G a₀ x N, ((d : ℝ)⁻¹) ^ N *
        (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then Jm G d lam R θ a₀ x u K σ ^ 2 else 0) =
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) := by
    dsimp only [N]
    rw [ex_κUnif_eq_rtPre_sum G (d := d) hc0 hR hθ W O hrow.dart le_rfl
      (fun u => Jm G d lam R θ a₀ x u K σ ^ 2)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : (∀ k < nBat R θ, (batAt R θ k).start < totLen θ → chkAt G d c0 W O R θ a₀ x u k) ↔
        okBef G d c0 W O R θ a₀ x u (nBat R θ) := by
      unfold okBef
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      have h1 := batAt_end_le_totLen hc0 hR hθ hk
      have h2 := (batAt_props hc0 hR hθ hk).1
      simp [show (batAt R θ k).start < totLen θ by omega]
    simp only [hiff]
  rw [hLHS_ex]
  -- Split `ex` into no-crossing + crossing
  have hsplit_pt : ∀ w : List (Fin d), w.length = N →
      (if liveUpToW G d c0 W O R θ a₀ x ([] ++ w) then
        Jm G d lam R θ a₀ x (walkV G d a₀ x ([] ++ w)) K σ ^ 2 else 0) ≤
      (if liveUpToW G d c0 W O R θ a₀ x ([] ++ w) ∧ noCrossUpTo G d R θ a₀ x σ N ([] ++ w) then
        Jm G d lam R θ a₀ x (walkV G d a₀ x ([] ++ w)) K σ ^ 2 else 0) +
      ∑ t ∈ Icc 1 N, (if crossAt G d c0 W O R θ a₀ x σ t ([] ++ w) ∧
          liveUpToW G d c0 W O R θ a₀ x ([] ++ w) then
        Jm G d lam R θ a₀ x (walkV G d a₀ x ([] ++ w)) K σ ^ 2 else 0) := by
    intro w hw
    simp only [List.nil_append]
    by_cases hup : liveUpToW G d c0 W O R θ a₀ x w
    · by_cases hnc : noCrossUpTo G d R θ a₀ x σ N w
      · rw [if_pos hup, if_pos ⟨hup, hnc⟩]
        have hsum_nn : 0 ≤ ∑ t ∈ Icc 1 N, (if crossAt G d c0 W O R θ a₀ x σ t w ∧
            liveUpToW G d c0 W O R θ a₀ x w then
            Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        linarith
      · rw [if_pos hup, if_neg (fun hp => hnc hp.2), zero_add]
        obtain ⟨t, ht_mem, ht_cr⟩ := exists_crossAt_of_not_noCross G hc0 hR hθ W O a₀ x σ hw hup hnc
        have hsin := Finset.single_le_sum
          (fun s (_ : s ∈ Icc 1 N) => show 0 ≤ (if crossAt G d c0 W O R θ a₀ x σ s w ∧
              liveUpToW G d c0 W O R θ a₀ x w then
              Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) by
            split_ifs <;> positivity) ht_mem
        simpa [ht_cr, hup] using hsin
    · rw [if_neg hup, if_neg (fun hp => hup hp.1), zero_add]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hsplit_ex : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) ≤
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w ∧ noCrossUpTo G d R θ a₀ x σ N w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) +
      CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => ∑ t ∈ Icc 1 N, (if crossAt G d c0 W O R θ a₀ x σ t w ∧
            liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0)) := by
    rw [← SCProb.ex_add_fun]
    exact CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu N [] hsplit_pt
  -- Term A: Crossing part bounded by `4 * C_cross * ex (Dstar ^ 2)`
  have hTermA : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => ∑ t ∈ Icc 1 N, (if crossAt G d c0 W O R θ a₀ x σ t w ∧
            liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0)) ≤
      4 * C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) := by
    rw [CriticalCounting.HardCore.Walk.Entropy.ex_sum]
    have hstep_t : ∀ t ∈ Icc 1 N,
        CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
          (fun w => if crossAt G d c0 W O R θ a₀ x σ t w ∧ liveUpToW G d c0 W O R θ a₀ x w then
            Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) ≤
        C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
          (fun w => if crossAt G d c0 W O R θ a₀ x σ t w then (1 : ℝ) else 0) := by
      intro t ht
      have ht1 := (Finset.mem_Icc.1 ht).1
      have htN := (Finset.mem_Icc.1 ht).2
      have hsp : N = t + (N - t) := by omega
      rw [hsp, CriticalCounting.HardCore.Walk.Entropy.ex_add,
        CriticalCounting.HardCore.Walk.Entropy.ex_add,
        ← CriticalCounting.HardCore.Walk.Entropy.ex_mul_const]
      refine CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu t [] fun v hv => ?_
      simp only [List.nil_append]
      have hcr_iff : ∀ u : List (Fin d), u.length = N - t →
          (crossAt G d c0 W O R θ a₀ x σ t (v ++ u) ↔ crossAt G d c0 W O R θ a₀ x σ t v) := by
        intro u _
        have := crossAt_take G c0 W O R θ a₀ x σ (w := v ++ u) (t := t) (by simp [hv])
        have htk : (v ++ u).take t = v := by rw [← hv, List.take_left]
        rw [htk] at this
        exact this.symm
      by_cases hcr : crossAt G d c0 W O R θ a₀ x σ t v
      · have hL : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (N - t) v
              (fun w => if crossAt G d c0 W O R θ a₀ x σ t w ∧ liveUpToW G d c0 W O R θ a₀ x w then
                Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) =
            CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (N - t) v
              (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
                Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_congr (N - t) v fun u hu => by
            simp [(hcr_iff u hu).2 hcr]
        have hR' : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (N - t) v
              (fun w => if crossAt G d c0 W O R θ a₀ x σ t w then (1 : ℝ) else 0) = 1 := by
          rw [CriticalCounting.HardCore.Walk.Entropy.ex_congr (N - t) v
            (F' := fun _ => (1 : ℝ)) fun u hu => by simp [(hcr_iff u hu).2 hcr],
            CriticalCounting.HardCore.Walk.Entropy.ex_const hκu]
        rw [hL, hR', mul_one]
        exact cond_J_sq_of_crossAt hd hc0 hρ0 hρ1 hκ hC7 hC8 hC9_2 hJ7_spec hJ8_spec hJ9_2
          G hdeg hrow hsmall2 hθ hσ hv hcr
      · have hL : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) (N - t) v
              (fun w => if crossAt G d c0 W O R θ a₀ x σ t w ∧ liveUpToW G d c0 W O R θ a₀ x w then
                Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) = 0 := by
          rw [CriticalCounting.HardCore.Walk.Entropy.ex_congr (N - t) v
            (F' := fun _ => (0 : ℝ)) fun u hu => by
              have : ¬ crossAt G d c0 W O R θ a₀ x σ t (v ++ u) := fun h' => hcr ((hcr_iff u hu).1 h')
              simp [this],
            CriticalCounting.HardCore.Walk.Entropy.ex_const hκu]
        rw [hL]
        refine mul_nonneg hCcross_nn ?_
        exact CriticalCounting.HardCore.Walk.Entropy.ex_nonneg hκu (N - t) v fun _ _ => by
          split_ifs <;> norm_num
    have hpt_cross : ∀ w : List (Fin d), w.length = N →
        (∑ t ∈ Icc 1 N, if crossAt G d c0 W O R θ a₀ x σ t ([] ++ w) then (1 : ℝ) else 0) ≤
        4 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ ([] ++ w) ^ 2 := by
      intro w hw
      simp only [List.nil_append]
      by_cases hex : ∃ t ∈ Icc 1 N, crossAt G d c0 W O R θ a₀ x σ t w
      · rcases hex with ⟨t, ht_mem, hcr⟩
        have hsum1 : (∑ s ∈ Icc 1 N, if crossAt G d c0 W O R θ a₀ x σ s w then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single t]
          · simp [hcr]
          · intro s _ hsne
            rw [if_neg]
            intro hcr'
            exact hsne (crossAt_unique G c0 W O R θ a₀ x σ hcr' hcr)
          · intro hnot; exact absurd ht_mem hnot
        rw [hsum1]
        obtain ⟨m, hmK, hlo, hhi, hgt2⟩ := crossAt_extract_blk G c0 W O R θ a₀ x σ hcr
        have hbd := blkW0_sub_one_le G hd hc0 hC9_1 hJ7_spec hJ9_1 hdeg hrow.dart hR hsmall1
          hθ hh0 hh_le1 σ hw hmK hlo hhi hcr.2.2.1 hcr.2.2.2.1 (Or.inr hcr)
        have hgt1 : 1 < |blkW0 G d R θ a₀ x w m t σ - 1| := by
          rw [abs_of_pos (by linarith)]; linarith
        have hD_ge : 1 / 2 ≤ Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w := by linarith
        nlinarith [Dstar_nonneg G d c0 W O h C7 hC9_1 R θ a₀ x σ w]
      · push Not at hex
        have hsum0 : (∑ s ∈ Icc 1 N, if crossAt G d c0 W O R θ a₀ x σ s w then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun s hs => if_neg (hex s hs)
        rw [hsum0]
        positivity
    calc ∑ t ∈ Icc 1 N, CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
          (fun w => if crossAt G d c0 W O R θ a₀ x σ t w ∧ liveUpToW G d c0 W O R θ a₀ x w then
            Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0)
        ≤ ∑ t ∈ Icc 1 N, (C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (fun w => if crossAt G d c0 W O R θ a₀ x σ t w then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum hstep_t
      _ = C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (fun w => ∑ t ∈ Icc 1 N, if crossAt G d c0 W O R θ a₀ x σ t w then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, CriticalCounting.HardCore.Walk.Entropy.ex_sum]
      _ ≤ C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (fun w => 4 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) :=
          mul_le_mul_of_nonneg_left (CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu N [] hpt_cross) hCcross_nn
      _ = 4 * C_cross * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) := by
          rw [CriticalCounting.HardCore.Walk.Entropy.ex_mul_const]; ring
  -- Term B: No-crossing part bounded pointwise by `M0^2 * C1^(2(K-1)) * (R*h)^(2(K-1)) + M0^(2(K-1)) * C1^2 * Dstar^2`
  have hTermB_pt : ∀ w : List (Fin d), w.length = N →
      (if liveUpToW G d c0 W O R θ a₀ x ([] ++ w) ∧ noCrossUpTo G d R θ a₀ x σ N ([] ++ w) then
        Jm G d lam R θ a₀ x (walkV G d a₀ x ([] ++ w)) K σ ^ 2 else 0) ≤
      M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) +
        M0 ^ (2 * (K - 1)) * C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ ([] ++ w) ^ 2 := by
    intro w hw
    simp only [List.nil_append]
    split_ifs with hp
    · exact large_R_nocross_pt hd hK hc0 hρ0 hρ1 hκ hη0 hη_κ hη_ρ hC8 hC9_1
        hJ7_spec hJ8_spec hJ9_1 G hdeg hrow hsmall1 hh_le1 hθ hσ hw hp.1 hp.2
    · positivity
  have hTermB : CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w ∧ noCrossUpTo G d R θ a₀ x σ N w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0) ≤
      M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) +
        M0 ^ (2 * (K - 1)) * C1 ^ 2 * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
          (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) := by
    calc _ ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (fun w => M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) +
              M0 ^ (2 * (K - 1)) * C1 ^ 2 * Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) :=
          CriticalCounting.HardCore.Walk.Entropy.ex_mono hκu N [] hTermB_pt
      _ = M0 ^ 2 * C1 ^ (2 * (K - 1)) * ((R : ℝ) * h) ^ (2 * (K - 1)) +
            M0 ^ (2 * (K - 1)) * C1 ^ 2 * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
              (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) := by
          rw [SCProb.ex_add_fun, CriticalCounting.HardCore.Walk.Entropy.ex_const hκu,
            CriticalCounting.HardCore.Walk.Entropy.ex_mul_const]
  -- Combine Term A + Term B + `ex_Dstar_sq_le` + `ex_totC_le_rhs`
  have hDsq := ex_Dstar_sq_le G hd hc0 hC9_1 hJ7_spec hdeg (O := O) (W := W) hrow.dart hR hδ_sm hθ hh0 σ
  have htotC_rhs := ex_totC_le_rhs G hd hc0 (O := O) (W := W) hrow.dart hR hθ h σ
  have htotC_nn : 0 ≤ CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
      (totC G d c0 W O h R θ a₀ x σ) :=
    CriticalCounting.HardCore.Walk.Entropy.ex_nonneg hκu N [] fun w _ =>
      totC_nonneg G d c0 W O h R θ a₀ x σ ([] ++ w)
  have hRh_pow_nn : 0 ≤ ((R : ℝ) * h) ^ (2 * (K - 1)) := by positivity
  set A_c : ℝ := M0 ^ 2 * C1 ^ (2 * (K - 1))
  set B_c : ℝ := (M0 ^ (2 * (K - 1)) * C1 ^ 2 + 4 * C_cross) * C_Dsq
  have hAc_nn : 0 ≤ A_c := by positivity
  have hBc_nn : 0 ≤ B_c := by positivity
  calc CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
        (fun w => if liveUpToW G d c0 W O R θ a₀ x w then
          Jm G d lam R θ a₀ x (walkV G d a₀ x w) K σ ^ 2 else 0)
      ≤ A_c * ((R : ℝ) * h) ^ (2 * (K - 1)) +
          (M0 ^ (2 * (K - 1)) * C1 ^ 2 + 4 * C_cross) *
            CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
              (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) := by
        rw [add_mul]; unfold A_c; linarith [hsplit_ex, hTermA, hTermB]
    _ ≤ A_c * ((R : ℝ) * h) ^ (2 * (K - 1)) +
          B_c * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (totC G d c0 W O h R θ a₀ x σ) := by
        have h1 : (M0 ^ (2 * (K - 1)) * C1 ^ 2 + 4 * C_cross) *
              CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
                (fun w => Dstar G d c0 W O h C7 C9_1 R θ a₀ x σ w ^ 2) ≤
            B_c * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
              (totC G d c0 W O h R θ a₀ x σ) := by
          calc _ ≤ (M0 ^ (2 * (K - 1)) * C1 ^ 2 + 4 * C_cross) *
                  (C_Dsq * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
                    (totC G d c0 W O h R θ a₀ x σ)) :=
                mul_le_mul_of_nonneg_left hDsq (by positivity)
            _ = _ := by unfold B_c; ring
        linarith
    _ ≤ (A_c + B_c) * (((R : ℝ) * h) ^ (2 * (K - 1)) +
          CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (totC G d c0 W O h R θ a₀ x σ)) := by
        have h1 : 0 ≤ A_c * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
            (totC G d c0 W O h R θ a₀ x σ) := mul_nonneg hAc_nn htotC_nn
        have h2 : 0 ≤ B_c * ((R : ℝ) * h) ^ (2 * (K - 1)) := mul_nonneg hBc_nn hRh_pow_nn
        have heq : (A_c + B_c) * (((R : ℝ) * h) ^ (2 * (K - 1)) +
              CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
                (totC G d c0 W O h R θ a₀ x σ)) =
            A_c * ((R : ℝ) * h) ^ (2 * (K - 1)) +
            B_c * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
              (totC G d c0 W O h R θ a₀ x σ) +
            A_c * CriticalCounting.HardCore.Walk.Entropy.ex (κUnif d) N []
              (totC G d c0 W O h R θ a₀ x σ) +
            B_c * ((R : ℝ) * h) ^ (2 * (K - 1)) := by ring
        linarith
    _ ≤ (A_c + B_c) * (((R : ℝ) * h) ^ (2 * (K - 1)) +
          ∑ k ∈ range (nBat R θ),
            ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
              ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
              (if liveAt G d c0 W O R θ a₀ x u k then
                ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                  cStep d G h R θ a₀ x u s σ
              else 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl htotC_rhs) (by positivity)
    _ = _ := by
        congr 1
        unfold B_c C_cross
        ring

end large_R

end j10_aux

/-- **[J10] The block product** (`proof/batches.md:142-167`, `SCBatchesNodes.lean:54`). -/
theorem j10_proof {d : ℕ} (hd : 2 ≤ d) (hJ7 : J7Stmt d) (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) :
    J10Stmt d := by
  classical
  intro lamLo Cb hlo hCb
  obtain ⟨c0s, hc0s, H8⟩ := hJ8 lamLo Cb hlo hCb
  refine ⟨c0s, hc0s, fun c0 hc0 hc0le => ?_⟩
  obtain ⟨ρ, κ, hρ0, hρ1, hκ, H8K⟩ := H8 c0 hc0 hc0le
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlog_pos : 0 < -Real.log ρ := by linarith
  set η0 : ℝ := min κ (5 * (-Real.log ρ) / c0)
  have hη0_pos : 0 < η0 := lt_min hκ (by positivity)
  refine ⟨η0, hη0_pos, fun η hη hηle K hK => ?_⟩
  have hη_κ : η ≤ κ := hηle.trans (min_le_left _ _)
  have hη_ρ : η ≤ 5 * (-Real.log ρ) / c0 := hηle.trans (min_le_right _ _)
  obtain ⟨C7, hC7, hJ7_spec⟩ := hJ7 c0 K hc0
  obtain ⟨C8, hC8, hJ8_spec⟩ := H8K K
  obtain ⟨δ9_1, C9_1, hδ9_1, hC9_1, hJ9_1⟩ := hJ9 1 zero_lt_one
  obtain ⟨δ9_2, C9_2, hδ9_2, hC9_2, hJ9_2⟩ := hJ9 2 (by norm_num)
  set δmin : ℝ := min (j10_aux.deltaStep d) (min δ9_1 δ9_2)
  have hδmin_pos : 0 < δmin := lt_min (j10_aux.deltaStep_pos hd) (lt_min hδ9_1 hδ9_2)
  set R0 : ℕ := max (⌈C7 ^ 2 / δmin ^ 2⌉₊ + 1)
    (⌈16 * (j10_aux.CRh d c0 K C9_1 + 1) / η ^ 2⌉₊ + 1)
  obtain ⟨C_sm, hCsm_nn, hsm⟩ :=
    j10_aux.small_R_bound hd hK hc0 hρ0 hρ1 hκ hη hC7 hC8 hJ7_spec hJ8_spec R0
  set C_lg : ℝ :=
    (2 * C8 * (1 + κ⁻¹) + 1) ^ 2 * (4 * C8 + j10_aux.CRh d c0 K C9_1 + 1) ^ (2 * (K - 1)) +
      ((2 * C8 * (1 + κ⁻¹) + 1) ^ (2 * (K - 1)) * (4 * C8 + j10_aux.CRh d c0 K C9_1 + 1) ^ 2 +
        4 * (2 + 32 * (1 + C8 * (1 + κ⁻¹)) ^ 2) ^ K *
          (1 + 4 * (4 : ℝ) ^ (K * nbMax c0) *
            Real.exp (2 * C9_2 * ((d : ℝ) + 1) * C7 ^ 2 * (Bc c0 K : ℝ))) ^ K) *
        (2 * j10_aux.CDstar d c0 K C7 C9_1 ^ 2 * (1 + ((K : ℝ) + 1) * j10_aux.Crem d))
  have hClg_nn : 0 ≤ C_lg := by
    unfold C_lg
    have h1 := j10_aux.CRh_nonneg d c0 K hC9_1
    have h2 := j10_aux.Crem_nonneg d
    positivity
  refine ⟨max C_sm C_lg, le_max_of_le_left hCsm_nn, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hrow σ hσ
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_ge_half : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
    linarith
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by linarith
  set h := Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)
  set C := max C_sm C_lg
  have hC_nn : 0 ≤ C := le_max_of_le_left hCsm_nn
  by_cases hR_lt : R < R0
  · -- Small `R < R0` case
    have hθ_bd : ∀ θ ∈ parSet c0 K R,
        ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then Jm G d lam R θ a₀ x u K σ ^ 2 else 0) ≤
        C * ((R : ℝ) * h) ^ (2 * (K - 1)) +
          C * ∑ k ∈ range (nBat R θ),
            ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
              ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
              (if liveAt G d c0 W O R θ a₀ x u k then
                ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                  cStep d G h R θ a₀ x u s σ else 0) := by
      intro θ hθ
      have h1 := hsm V G hdeg lam O W a₀ x hrow hR_lt σ hσ θ hθ
      have h2 : C_sm * ((R : ℝ) * h) ^ (2 * (K - 1)) ≤ C * ((R : ℝ) * h) ^ (2 * (K - 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h3 : 0 ≤ C * ∑ k ∈ range (nBat R θ),
          ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0) := by
        refine mul_nonneg hC_nn (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun u _ =>
          mul_nonneg (by positivity) ?_)
        split_ifs
        · exact Finset.sum_nonneg fun s _ => j10_aux.cStep_nonneg G d h R θ a₀ x u s σ
        · exact le_rfl
      linarith
    have havg := j10_aux.avgPar_le_const_add (by positivity) hθ_bd
    have hpull : avgPar c0 K R (fun θ => C * ∑ k ∈ range (nBat R θ),
          ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0)) =
        C * avgPar c0 K R (fun θ => ∑ k ∈ range (nBat R θ),
          ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0)) := by
      unfold avgPar; rw [← Finset.mul_sum]; ring
    rw [hpull] at havg
    linarith
  · -- Large `R ≥ R0` case
    have hR_ge : R0 ≤ R := Nat.le_of_not_lt hR_lt
    have hsmall : C7 / Real.sqrt R ≤ δmin := by
      have h1 : C7 ^ 2 / δmin ^ 2 ≤ (R : ℝ) := by
        have hnat : ⌈C7 ^ 2 / δmin ^ 2⌉₊ ≤ R := le_trans (Nat.le_succ _) ((le_max_left _ _).trans hR_ge)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hsq : (C7 / Real.sqrt R) ^ 2 ≤ δmin ^ 2 := by
        rw [div_pow, Real.sq_sqrt hR_pos.le, div_le_iff₀ hR_pos]
        rw [div_le_iff₀ (sq_pos_of_pos hδmin_pos)] at h1
        linarith
      nlinarith [div_nonneg hC7 (Real.sqrt_nonneg (R : ℝ)), hδmin_pos]
    have hRh_bd : (R : ℝ) * h ≤ 1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1)) := by
      have h1 : 16 * (j10_aux.CRh d c0 K C9_1 + 1) / η ^ 2 ≤ (R : ℝ) := by
        have hnat : ⌈16 * (j10_aux.CRh d c0 K C9_1 + 1) / η ^ 2⌉₊ ≤ R :=
          le_trans (Nat.le_succ _) ((le_max_right _ _).trans hR_ge)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hCRh0 := j10_aux.CRh_nonneg d c0 K hC9_1
      have hden_pos : (0 : ℝ) < 2 * (j10_aux.CRh d c0 K C9_1 + 1) := by positivity
      have hexp := j10_aux.mul_exp_neg_le_four_div_sq hη hR_pos
      have hq_inv : (1 - (d : ℝ)⁻¹)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith
      have hRh_le : (R : ℝ) * h ≤ 8 / (η ^ 2 * (R : ℝ)) := by
        calc (R : ℝ) * h = ((R : ℝ) * Real.exp (-(η * (R : ℝ)))) * (1 - (d : ℝ)⁻¹)⁻¹ := by
              unfold h; ring
          _ ≤ (4 / (η ^ 2 * (R : ℝ))) * 2 :=
              mul_le_mul hexp hq_inv (inv_nonneg.2 hq_pos.le) (by positivity)
          _ = 8 / (η ^ 2 * (R : ℝ)) := by ring
      have h2 : 8 / (η ^ 2 * (R : ℝ)) ≤ 1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1)) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        rw [div_le_iff₀ (sq_pos_of_pos hη)] at h1
        linarith
      exact hRh_le.trans h2
    have hCRh0 := j10_aux.CRh_nonneg d c0 K hC9_1
    have hRh_half : j10_aux.CRh d c0 K C9_1 * ((R : ℝ) * h) ≤ 1 / 2 := by
      have h1 : j10_aux.CRh d c0 K C9_1 * ((R : ℝ) * h) ≤
          j10_aux.CRh d c0 K C9_1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1)) := by
        calc _ ≤ j10_aux.CRh d c0 K C9_1 * (1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1))) :=
              mul_le_mul_of_nonneg_left hRh_bd hCRh0
          _ = _ := by ring
      have h2 : j10_aux.CRh d c0 K C9_1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact h1.trans h2
    have hh_le1 : h ≤ 1 := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hh0 : 0 ≤ h := by positivity
      have h1 : h ≤ (R : ℝ) * h := by nlinarith
      have h2 : 1 / (2 * (j10_aux.CRh d c0 K C9_1 + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact h1.trans (hRh_bd.trans h2)
    have hθ_bd : ∀ θ ∈ parSet c0 K R,
        ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then Jm G d lam R θ a₀ x u K σ ^ 2 else 0) ≤
        C * ((R : ℝ) * h) ^ (2 * (K - 1)) +
          C * ∑ k ∈ range (nBat R θ),
            ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
              ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
              (if liveAt G d c0 W O R θ a₀ x u k then
                ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                  cStep d G h R θ a₀ x u s σ else 0) := by
      intro θ hθ
      have hlg := j10_aux.large_R_bound hd hK hc0 hρ0 hρ1 hκ hη hη_κ hη_ρ hC7 hC8 hC9_1 hC9_2
        hJ7_spec hJ8_spec hJ9_1 hJ9_2 G hdeg hrow hsmall hRh_half hh_le1 hθ hσ
      have hsum_nn : 0 ≤ ((R : ℝ) * h) ^ (2 * (K - 1)) +
          ∑ k ∈ range (nBat R θ),
            ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
              ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
              (if liveAt G d c0 W O R θ a₀ x u k then
                ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                  cStep d G h R θ a₀ x u s σ else 0) := by
        refine add_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
          Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) ?_)
        split_ifs
        · exact Finset.sum_nonneg fun s _ => j10_aux.cStep_nonneg G d h R θ a₀ x u s σ
        · exact le_rfl
      have hC_le : C_lg * _ ≤ C * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
      linarith [hlg.trans hC_le]
    have havg := j10_aux.avgPar_le_const_add (by positivity) hθ_bd
    have hpull : avgPar c0 K R (fun θ => C * ∑ k ∈ range (nBat R θ),
          ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0)) =
        C * avgPar c0 K R (fun θ => ∑ k ∈ range (nBat R θ),
          ∑ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
                cStep d G h R θ a₀ x u s σ else 0)) := by
      unfold avgPar; rw [← Finset.mul_sum]; ring
    rw [hpull] at havg
    linarith

end CritFPTAS.SCBatches.N
