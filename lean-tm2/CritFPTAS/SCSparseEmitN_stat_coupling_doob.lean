import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [STAT-COUPLING-DOOB] `stat_coupling_doob` (PROVED)

Proves `StatCouplingDoobStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:258–259`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH SCProb
open CriticalCounting.HardCore.Walk.Entropy (ex)

private lemma statKer_nonneg {d : ℕ} (hd : 2 ≤ d) (v : List Bool) (a : Bool) :
    0 ≤ statKer d v a := by
  unfold statKer
  cases v.getLast? with
  | none => exact AH.chainInit_nonneg hd a
  | some x => exact AH.chainTrans_nonneg hd x a

private lemma statKer_sum_one {d : ℕ} (hd : 2 ≤ d) (v : List Bool) :
    ∑ a : Bool, statKer d v a = 1 := by
  unfold statKer
  cases v.getLast? with
  | none => rw [Fintype.sum_bool]; simp [AH.chainInit]
  | some x =>
    rw [Fintype.sum_bool]
    cases x with
    | true => simp [AH.chainTrans]
    | false =>
      simp only [AH.chainTrans, Bool.false_eq_true, if_false, if_true]
      exact AH.pd_add_qd (by omega)

private lemma ex_statKer_diff_same_last {d : ℕ} (hd : 2 ≤ d) {c : ℝ} :
    ∀ (m : ℕ) (w₁ w₂ : List Bool) (x : Bool) (F : List Bool → ℝ),
      w₁.getLast? = some x → w₂.getLast? = some x →
      (∀ u : List Bool, u.length = m → |F (w₁ ++ u) - F (w₂ ++ u)| ≤ c) →
      |ex (statKer d) m w₁ F - ex (statKer d) m w₂ F| ≤ c
  | 0, w₁, w₂, _, F, _, _, hbd => by
    simpa [ex] using hbd [] rfl
  | m + 1, w₁, w₂, x, F, hw₁, hw₂, hbd => by
    simp only [ex]
    have hker : ∀ a : Bool, statKer d w₁ a = statKer d w₂ a := fun a => by
      unfold statKer; rw [hw₁, hw₂]
    simp_rw [← hker, ← Finset.sum_sub_distrib, ← mul_sub]
    calc |∑ a : Bool, statKer d w₁ a * (ex (statKer d) m (w₁ ++ [a]) F - ex (statKer d) m (w₂ ++ [a]) F)|
        ≤ ∑ a : Bool, |statKer d w₁ a * (ex (statKer d) m (w₁ ++ [a]) F - ex (statKer d) m (w₂ ++ [a]) F)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, statKer d w₁ a * c := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (statKer_nonneg hd w₁ a)]
          refine mul_le_mul_of_nonneg_left ?_ (statKer_nonneg hd w₁ a)
          refine ex_statKer_diff_same_last hd m (w₁ ++ [a]) (w₂ ++ [a]) a F (by simp) (by simp) ?_
          intro u hu
          have h1 := hbd (a :: u) (by simp [hu])
          simpa [List.append_assoc] using h1
      _ = (∑ a : Bool, statKer d w₁ a) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by rw [statKer_sum_one hd w₁, one_mul]

private lemma seqOfList_flip_at {t : ℕ} (v u : List Bool) (hv : v.length < t) :
    SCProb.seqOfList (n := t) false (v ++ [true] ++ u) =
      Function.update (SCProb.seqOfList (n := t) false (v ++ [false] ++ u)) ⟨v.length, hv⟩ true := by
  funext i
  by_cases hi : i.1 = v.length
  · have hidx : i = ⟨v.length, hv⟩ := Fin.ext hi
    subst hidx
    simp only [SCProb.seqOfList, Function.update_self, List.getD_eq_getElem?_getD,
      List.append_assoc, List.getElem?_append_right (le_refl v.length), Nat.sub_self,
      List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some]
  · have hne : i ≠ ⟨v.length, hv⟩ := fun h => hi (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp only [SCProb.seqOfList, List.getD_eq_getElem?_getD, List.append_assoc]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hle : v.length ≤ i.1 := hgt.le
      rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
      have hpos : 0 < i.1 - v.length := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [List.cons_append, List.nil_append, hk, List.getElem?_cons_succ]

private lemma coupling_diff_aux {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (h : (Fin t → Bool) → ℝ) (C : ℕ → ℝ)
    (hC0 : ∀ k, 0 ≤ C k)
    (hbd : ∀ (I : Fin t → Bool) (l : Fin t) (b : Bool), |h (Function.update I l b) - h I| ≤ C l.1) :
    ∀ (m : ℕ) (v : List Bool), v.length + 1 + m = t →
      |ex (statKer d) m (v ++ [true]) (fun l => h (SCProb.seqOfList false l)) -
        ex (statKer d) m (v ++ [false]) (fun l => h (SCProb.seqOfList false l))| ≤
        ∑ k ∈ range (m + 1), (AH.pd d) ^ k * C (v.length + k)
  | 0, v, hv => by
    have hlt : v.length < t := by omega
    simp only [ex, Nat.zero_add, range_one, sum_singleton, pow_zero, one_mul, add_zero]
    have hflip := seqOfList_flip_at (t := t) v [] hlt
    simp only [List.append_nil] at hflip
    rw [hflip]
    exact hbd _ ⟨v.length, hlt⟩ true
  | m + 1, v, hv => by
    have hlt : v.length < t := by omega
    let F : List Bool → ℝ := fun l => h (SCProb.seqOfList false l)
    have hT : ex (statKer d) (m + 1) (v ++ [true]) F =
        ex (statKer d) m (v ++ [true, false]) F := by
      simp only [ex, Fintype.sum_bool, statKer, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, AH.chainTrans, if_true, Bool.false_eq_true, if_false, zero_mul,
        one_mul, zero_add, List.append_assoc, List.singleton_append]
    have hF : ex (statKer d) (m + 1) (v ++ [false]) F =
        AH.pd d * ex (statKer d) m (v ++ [false, true]) F +
          (1 - AH.pd d) * ex (statKer d) m (v ++ [false, false]) F := by
      have hqd : qd d = 1 - AH.pd d := by linarith [AH.pd_add_qd (d := d) (by omega)]
      simp only [ex, Fintype.sum_bool, statKer, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, AH.chainTrans, if_true, Bool.false_eq_true, if_false, hqd,
        List.append_assoc, List.singleton_append]
    have hsplit : ex (statKer d) (m + 1) (v ++ [true]) F - ex (statKer d) (m + 1) (v ++ [false]) F =
        (ex (statKer d) m (v ++ [true, false]) F - ex (statKer d) m (v ++ [false, false]) F) +
          AH.pd d * (ex (statKer d) m (v ++ [false, false]) F - ex (statKer d) m (v ++ [false, true]) F) := by
      rw [hT, hF]; ring
    have hterm1 : |ex (statKer d) m (v ++ [true, false]) F -
        ex (statKer d) m (v ++ [false, false]) F| ≤ C v.length := by
      refine ex_statKer_diff_same_last hd m (v ++ [true, false]) (v ++ [false, false]) false F
        (by simp) (by simp) ?_
      intro u _
      have hflip := seqOfList_flip_at (t := t) v (false :: u) hlt
      have heq1 : v ++ [true, false] ++ u = v ++ [true] ++ (false :: u) := by simp
      have heq2 : v ++ [false, false] ++ u = v ++ [false] ++ (false :: u) := by simp
      dsimp only [F]
      rw [heq1, heq2, hflip]
      exact hbd _ ⟨v.length, hlt⟩ true
    have hih := coupling_diff_aux hd t h C hC0 hbd m (v ++ [false]) (by simp; omega)
    have hterm2 : |ex (statKer d) m (v ++ [false, false]) F -
        ex (statKer d) m (v ++ [false, true]) F| ≤
        ∑ k ∈ range (m + 1), (AH.pd d) ^ k * C (v.length + 1 + k) := by
      rw [abs_sub_comm]
      simpa [F, List.append_assoc] using hih
    have hp0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    rw [show ex (statKer d) (m + 1) (v ++ [true]) (fun l => h (SCProb.seqOfList false l)) -
        ex (statKer d) (m + 1) (v ++ [false]) (fun l => h (SCProb.seqOfList false l)) =
        (ex (statKer d) m (v ++ [true, false]) F - ex (statKer d) m (v ++ [false, false]) F) +
          AH.pd d * (ex (statKer d) m (v ++ [false, false]) F - ex (statKer d) m (v ++ [false, true]) F)
      from hsplit]
    calc _ ≤ |ex (statKer d) m (v ++ [true, false]) F - ex (statKer d) m (v ++ [false, false]) F| +
            |AH.pd d * (ex (statKer d) m (v ++ [false, false]) F -
              ex (statKer d) m (v ++ [false, true]) F)| := abs_add_le _ _
      _ = |ex (statKer d) m (v ++ [true, false]) F - ex (statKer d) m (v ++ [false, false]) F| +
            AH.pd d * |ex (statKer d) m (v ++ [false, false]) F -
              ex (statKer d) m (v ++ [false, true]) F| := by rw [abs_mul, abs_of_nonneg hp0]
      _ ≤ C v.length + AH.pd d * ∑ k ∈ range (m + 1), (AH.pd d) ^ k * C (v.length + 1 + k) := by
            linarith [mul_le_mul_of_nonneg_left hterm2 hp0]
      _ = ∑ k ∈ range (m + 2), (AH.pd d) ^ k * C (v.length + k) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_range_succ']
            simp only [pow_zero, one_mul, add_zero]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_succ', mul_assoc, show v.length + 1 + k = v.length + (k + 1) by omega]

/-- Doob increment bound `≤ Σ_k p^k C_{l+k}` by Markov coupling (`proof/sparse.md:258–259`). -/
theorem stat_coupling_doob_proof {d : ℕ} (hd : 2 ≤ d) : StatCouplingDoobStmt d := by
  intro t h C hC0 hbd v hv a
  set m := t - (v.length + 1)
  have hlen : t - v.length = m + 1 := by omega
  have hvm : v.length + 1 + m = t := by omega
  rw [hlen]
  let F : List Bool → ℝ := fun l => h (SCProb.seqOfList false l)
  set qT := statKer d v true
  set qF := statKer d v false
  have hqT0 : 0 ≤ qT := statKer_nonneg hd v true
  have hqF0 : 0 ≤ qF := statKer_nonneg hd v false
  have hsum : qT + qF = 1 := by
    have := statKer_sum_one hd v
    rw [Fintype.sum_bool] at this
    exact this
  have hex : ex (statKer d) (m + 1) v F =
      qT * ex (statKer d) m (v ++ [true]) F + qF * ex (statKer d) m (v ++ [false]) F := by
    simp only [ex, Fintype.sum_bool, qT, qF]
  have hdiff := coupling_diff_aux hd t h C hC0 hbd m v hvm
  have hle : |ex (statKer d) m (v ++ [a]) F - ex (statKer d) (m + 1) v F| ≤
      |ex (statKer d) m (v ++ [true]) F - ex (statKer d) m (v ++ [false]) F| := by
    rw [hex]
    cases a with
    | true =>
      have e : ex (statKer d) m (v ++ [true]) F -
          (qT * ex (statKer d) m (v ++ [true]) F + qF * ex (statKer d) m (v ++ [false]) F) =
          qF * (ex (statKer d) m (v ++ [true]) F - ex (statKer d) m (v ++ [false]) F) := by
        linear_combination (ex (statKer d) m (v ++ [true]) F) * hsum.symm
      rw [e, abs_mul, abs_of_nonneg hqF0]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    | false =>
      have e : ex (statKer d) m (v ++ [false]) F -
          (qT * ex (statKer d) m (v ++ [true]) F + qF * ex (statKer d) m (v ++ [false]) F) =
          -(qT * (ex (statKer d) m (v ++ [true]) F - ex (statKer d) m (v ++ [false]) F)) := by
        linear_combination (ex (statKer d) m (v ++ [false]) F) * hsum.symm
      rw [e, abs_neg, abs_mul, abs_of_nonneg hqT0]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact hle.trans hdiff

end N
end SCSparseEmit
end CritFPTAS
