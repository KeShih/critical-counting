import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `stat_marginal_mean`: exact marginal mean `p₀` of `AH.statLaw` (`proof/chain.md:50`, `proof/pivots.md:83–85`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private lemma sum_chainTrans {d : ℕ} (hd : 2 ≤ d) (x : Bool) :
    ∑ y : Bool, AH.chainTrans d x y = 1 := by
  rw [Fintype.sum_bool]
  cases x <;> simp only [AH.chainTrans, if_true, if_false, Bool.false_eq_true]
  · linarith [pd_add_qd (d := d) (by omega)]
  · norm_num

private lemma sum_chainTrans_tail {d : ℕ} (hd : 2 ≤ d) :
    ∀ (n : ℕ) (x : Bool),
      ∑ a : Fin (n + 1) → Bool,
        AH.chainTrans d x (a 0) * ∏ k : Fin n, AH.chainTrans d (a k.castSucc) (a k.succ) = 1
  | 0, x => by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun y => AH.chainTrans d x y)
      (fun a => by simp)]
    exact sum_chainTrans hd x
  | n + 1, x => by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 2) => Bool)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (y : Bool) (a : Fin (n + 1) → Bool),
        AH.chainTrans d x (Fin.consEquiv (fun _ => Bool) (y, a) 0) *
          ∏ k : Fin (n + 1), AH.chainTrans d (Fin.consEquiv (fun _ => Bool) (y, a) k.castSucc)
            (Fin.consEquiv (fun _ => Bool) (y, a) k.succ) =
        AH.chainTrans d x y *
          (AH.chainTrans d y (a 0) *
            ∏ k : Fin n, AH.chainTrans d (a k.castSucc) (a k.succ)) := fun y a => by
      simp only [Fin.consEquiv_apply]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_succ]
      rfl
    simp_rw [hstep, ← Finset.mul_sum, sum_chainTrans_tail hd n, mul_one]
    exact sum_chainTrans hd x

private lemma stat_marginal_mean_aux {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (k : Fin t), ∑ I : Fin t → Bool, AH.statLaw d t I * AH.b2r (I k) = AH.p0 d
  | 0, k => k.elim0
  | 1, k => by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun x => AH.chainInit d x * AH.b2r x) (fun I => by simp [AH.statLaw])]
    rw [Fintype.sum_bool]
    simp [AH.chainInit, AH.b2r]
  | t + 2, k => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (t + 2) => Bool)]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : Bool,
          ∑ a : Fin (t + 1) → Bool,
            AH.statLaw d (t + 2) (Fin.consEquiv (fun _ => Bool) (x, a)) *
              AH.b2r (Fin.consEquiv (fun _ => Bool) (x, a) 0) =
            AH.chainInit d x * AH.b2r x := fun x => by
        have hrew : ∀ a : Fin (t + 1) → Bool,
            AH.statLaw d (t + 2) (Fin.consEquiv (fun _ => Bool) (x, a)) *
                AH.b2r (Fin.consEquiv (fun _ => Bool) (x, a) 0) =
              (AH.chainInit d x * AH.b2r x) *
                (AH.chainTrans d x (a 0) * ∏ j : Fin t, AH.chainTrans d (a j.castSucc) (a j.succ)) := by
          intro a
          simp only [Fin.consEquiv_apply, Fin.cons_zero]
          have heq : Fin.consEquiv (fun _ : Fin (t + 2) => Bool) (x, a) = Fin.cons x a := rfl
          rw [heq, AH.statLaw_cons]; ring
        simp_rw [hrew, ← Finset.mul_sum, sum_chainTrans_tail hd t x, mul_one]
      simp_rw [hterm]
      rw [Fintype.sum_bool]
      simp [AH.chainInit, AH.b2r]
    · rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (t + 2) => Bool)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ a : Fin (t + 1) → Bool,
          ∑ x : Bool,
            AH.statLaw d (t + 2) (Fin.consEquiv (fun _ => Bool) (x, a)) *
              AH.b2r (Fin.consEquiv (fun _ => Bool) (x, a) k'.succ) =
            AH.statLaw d (t + 1) a * AH.b2r (a k') := fun a => by
        have hrew : ∀ x : Bool,
            AH.statLaw d (t + 2) (Fin.consEquiv (fun _ => Bool) (x, a)) *
                AH.b2r (Fin.consEquiv (fun _ => Bool) (x, a) k'.succ) =
              (AH.chainInit d x * AH.chainTrans d x (a 0)) *
                ((∏ j : Fin t, AH.chainTrans d (a j.castSucc) (a j.succ)) * AH.b2r (a k')) := fun x => by
          simp only [Fin.consEquiv_apply, Fin.cons_succ]
          have heq : Fin.consEquiv (fun _ : Fin (t + 2) => Bool) (x, a) = Fin.cons x a := rfl
          rw [heq, AH.statLaw_cons]; ring
        simp_rw [hrew, ← Finset.sum_mul, AH.chainInit_stationary hd (a 0)]
        simp [AH.statLaw, mul_assoc]
      simp_rw [hterm]
      exact stat_marginal_mean_aux hd (t + 1) k'

/-- Exact marginal mean `p₀` for every coordinate of the stationary pivot chain `AH.statLaw` (`proof/chain.md:50`, `proof/pivots.md:83–85`). -/
theorem stat_marginal_mean_proof {d : ℕ} (hd : 2 ≤ d) : StatMarginalMeanStmt d :=
  stat_marginal_mean_aux hd

end N
end SCV6
end CritFPTAS
