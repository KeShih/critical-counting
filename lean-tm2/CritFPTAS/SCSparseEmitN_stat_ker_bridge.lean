import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [STAT-KER-BRIDGE] `stat_ker_bridge` (PROVED)

Proves `StatKerBridgeStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:258`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH SCProb

private lemma exW_statKer_of_last {d : ℕ} :
    ∀ (n : ℕ) (w : List Bool) (x : Bool) (u : Fin n → Bool),
      w.getLast? = some x →
      SCProb.exW (statKer d) n w u =
        match n, u with
        | 0, _ => 1
        | k + 1, u => AH.chainTrans d x (u 0) *
            ∏ j : Fin k, AH.chainTrans d (u j.castSucc) (u j.succ)
  | 0, _, _, _, _ => by simp [SCProb.exW]
  | k + 1, w, x, u, hw => by
    simp only [SCProb.exW]
    have hstep : statKer d w (u 0) = AH.chainTrans d x (u 0) := by
      unfold statKer; rw [hw]
    rw [hstep]
    have hlast : (w ++ [u 0]).getLast? = some (u 0) := by simp
    rw [exW_statKer_of_last k (w ++ [u 0]) (u 0) (Fin.tail u) hlast]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      rfl

private lemma exW_statKer_nil {d : ℕ} :
    ∀ (t : ℕ) (u : Fin t → Bool),
      SCProb.exW (statKer d) t [] u = AH.statLaw d t u
  | 0, _ => by simp [SCProb.exW, AH.statLaw]
  | t + 1, u => by
    simp only [SCProb.exW, statKer, List.getLast?_nil, List.nil_append]
    rw [exW_statKer_of_last t [u 0] (u 0) (Fin.tail u) (by simp)]
    cases t with
    | zero => simp [AH.statLaw]
    | succ k =>
      simp only [AH.statLaw]
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      rfl

/-- `statKer d` is a probability kernel whose `ex` matches `statChainExp` (`proof/sparse.md:258`). -/
theorem stat_ker_bridge_proof {d : ℕ} (hd : 2 ≤ d) : StatKerBridgeStmt d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v a
    unfold statKer
    cases v.getLast? with
    | none => exact AH.chainInit_nonneg hd a
    | some x => exact AH.chainTrans_nonneg hd x a
  · intro v
    unfold statKer
    cases v.getLast? with
    | none =>
      rw [Fintype.sum_bool]
      simp [AH.chainInit]
    | some x =>
      rw [Fintype.sum_bool]
      cases x with
      | true => simp [AH.chainTrans]
      | false =>
        simp only [AH.chainTrans, Bool.false_eq_true, if_false, if_true]
        exact AH.pd_add_qd (by omega)
  · intro t h
    rw [SCProb.ex_eq_sum]
    unfold statChainExp
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [exW_statKer_nil t u]
    congr 2
    funext i
    simp [SCProb.seqOfList]

end N
end SCSparseEmit
end CritFPTAS
