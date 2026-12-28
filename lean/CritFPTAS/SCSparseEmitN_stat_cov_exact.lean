import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [STAT-COV-EXACT] `stat_cov_exact` (PROVED)

Proves `StatCovExactStmt` (`SCSparseEmitDefs.lean`, `proof/chain.md:50`, `proof/sparse.md:257`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH

private lemma sum_chainTrans {d : ℕ} (hd : 2 ≤ d) (x : Bool) :
    ∑ y : Bool, AH.chainTrans d x y = 1 := by
  rw [Fintype.sum_bool]
  cases x with
  | true => simp [AH.chainTrans]
  | false =>
    simp only [AH.chainTrans, Bool.false_eq_true, if_false, if_true]
    exact AH.pd_add_qd (by omega)

private lemma sum_chainTrans_centered {d : ℕ} (hd : 2 ≤ d) (x : Bool) :
    ∑ y : Bool, AH.chainTrans d x y * (AH.b2r y - AH.p0 d) =
      -(AH.pd d) * (AH.b2r x - AH.p0 d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hqd : qd d = 1 - AH.pd d := by linarith [AH.pd_add_qd (d := d) (by omega)]
  rw [Fintype.sum_bool]
  cases x <;>
    simp only [AH.chainTrans, AH.b2r, hqd, AH.pd, AH.p0, if_true, if_false,
      Bool.false_eq_true] <;>
    field_simp <;> ring

private lemma statChainExp_init {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (f : (Fin (t + 1) → Bool) → ℝ) :
    statChainExp d (t + 2) (fun I => f (Fin.init I)) = statChainExp d (t + 1) f := by
  unfold statChainExp
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (t + 2) => Bool)
    (fun p => AH.statLaw d (t + 2) (Fin.snoc p.2 p.1) * f p.2) _
    (fun p => by
      change AH.statLaw d (t + 2) (Fin.snoc p.2 p.1) * f p.2 =
        AH.statLaw d (t + 2) (Fin.snoc p.2 p.1) *
          f (Fin.init (Fin.snoc p.2 p.1 : Fin (t + 2) → Bool))
      have hi : Fin.init (Fin.snoc p.2 p.1 : Fin (t + 2) → Bool) = p.2 := by
        funext i; simp only [Fin.init, Fin.snoc_castSucc]
      rw [hi])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp_rw [AH.statLaw_snoc]
  have hrew : ∀ y : Bool,
      AH.statLaw d (t + 1) I * AH.chainTrans d (I (Fin.last t)) y * f I =
        (AH.statLaw d (t + 1) I * f I) * AH.chainTrans d (I (Fin.last t)) y :=
    fun y => by ring
  simp_rw [hrew, ← Finset.mul_sum, sum_chainTrans hd, mul_one]

private lemma statChainExp_tail {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (f : (Fin (t + 1) → Bool) → ℝ) :
    statChainExp d (t + 2) (fun I => f (Fin.tail I)) = statChainExp d (t + 1) f := by
  unfold statChainExp
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t + 2) => Bool)
    (fun p => AH.statLaw d (t + 2) (Fin.cons p.1 p.2) * f p.2) _
    (fun p => by
      change AH.statLaw d (t + 2) (Fin.cons p.1 p.2) * f p.2 =
        AH.statLaw d (t + 2) (Fin.cons p.1 p.2) *
          f (Fin.tail (Fin.cons p.1 p.2 : Fin (t + 2) → Bool))
      have ht : Fin.tail (Fin.cons p.1 p.2 : Fin (t + 2) → Bool) = p.2 := by
        funext i; simp only [Fin.tail, Fin.cons_succ]
      rw [ht])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrew : ∀ x : Bool,
      AH.statLaw d (t + 2) (Fin.cons x a) * f a =
        (AH.chainInit d x * AH.chainTrans d x (a 0)) *
          ((∏ k : Fin t, AH.chainTrans d (a k.castSucc) (a k.succ)) * f a) := fun x => by
    rw [AH.statLaw_cons]; ring
  simp_rw [hrew, ← Finset.sum_mul, AH.chainInit_stationary hd (a 0)]
  simp only [AH.statLaw, mul_assoc]

private lemma stat_mean {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (l : Fin t), statChainExp d t (fun I => AH.b2r (I l)) = AH.p0 d
  | 0, l => l.elim0
  | 1, l => by
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    unfold statChainExp
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun x => AH.chainInit d x * AH.b2r x) (fun I => by simp [AH.statLaw])]
    rw [Fintype.sum_bool]
    simp [AH.chainInit, AH.b2r]
  | t + 2, l => by
    refine Fin.cases ?_ (fun l' => ?_) l
    · have hfn : (fun I : Fin (t + 2) → Bool => AH.b2r (I 0)) =
          fun I => AH.b2r (Fin.init I 0) := by
        funext I; rfl
      rw [hfn, statChainExp_init hd t (fun I => AH.b2r (I 0))]
      exact stat_mean hd (t + 1) 0
    · have hfn : (fun I : Fin (t + 2) → Bool => AH.b2r (I l'.succ)) =
          fun I => AH.b2r (Fin.tail I l') := by
        funext I; rfl
      rw [hfn, statChainExp_tail hd t (fun I => AH.b2r (I l'))]
      exact stat_mean hd (t + 1) l'

private lemma stat_cov_endpoints {d : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ,
      statChainExp d (k + 1)
          (fun I => (AH.b2r (I 0) - AH.p0 d) * (AH.b2r (I (Fin.last k)) - AH.p0 d)) =
        AH.p0 d * (1 - AH.p0 d) * (-(AH.pd d)) ^ k
  | 0 => by
    unfold statChainExp
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun x => AH.chainInit d x * ((AH.b2r x - AH.p0 d) * (AH.b2r x - AH.p0 d)))
      (fun I => by simp [AH.statLaw])]
    rw [Fintype.sum_bool]
    simp only [AH.chainInit, AH.b2r, if_true, if_false, Bool.false_eq_true, pow_zero]
    ring
  | k + 1 => by
    unfold statChainExp
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 2) => Bool)
      (fun p => AH.statLaw d (k + 2) (Fin.snoc p.2 p.1) *
        ((AH.b2r (p.2 0) - AH.p0 d) * (AH.b2r p.1 - AH.p0 d))) _
      (fun p => by
        change AH.statLaw d (k + 2) (Fin.snoc p.2 p.1) *
            ((AH.b2r (p.2 0) - AH.p0 d) * (AH.b2r p.1 - AH.p0 d)) =
          AH.statLaw d (k + 2) (Fin.snoc p.2 p.1) *
            ((AH.b2r ((Fin.snoc p.2 p.1 : Fin (k + 2) → Bool) 0) - AH.p0 d) *
              (AH.b2r ((Fin.snoc p.2 p.1 : Fin (k + 2) → Bool) (Fin.last (k + 1))) - AH.p0 d))
        have h0 : (Fin.snoc p.2 p.1 : Fin (k + 2) → Bool) 0 = p.2 0 := by
          rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
        rw [h0, Fin.snoc_last])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ I0 : Fin (k + 1) → Bool,
        ∑ y : Bool, AH.statLaw d (k + 2) (Fin.snoc I0 y) *
            ((AH.b2r (I0 0) - AH.p0 d) * (AH.b2r y - AH.p0 d)) =
          (-(AH.pd d)) * (AH.statLaw d (k + 1) I0 *
            ((AH.b2r (I0 0) - AH.p0 d) * (AH.b2r (I0 (Fin.last k)) - AH.p0 d))) := fun I0 => by
      have hrew : ∀ y : Bool,
          AH.statLaw d (k + 2) (Fin.snoc I0 y) *
              ((AH.b2r (I0 0) - AH.p0 d) * (AH.b2r y - AH.p0 d)) =
            (AH.statLaw d (k + 1) I0 * (AH.b2r (I0 0) - AH.p0 d)) *
              (AH.chainTrans d (I0 (Fin.last k)) y * (AH.b2r y - AH.p0 d)) := fun y => by
        rw [AH.statLaw_snoc]; ring
      simp_rw [hrew, ← Finset.mul_sum, sum_chainTrans_centered hd]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have ih := stat_cov_endpoints hd k
    unfold statChainExp at ih
    rw [ih, pow_succ]
    ring

private lemma stat_cov_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (l l' : Fin t), l.1 ≤ l'.1 →
      statChainExp d t (fun I => (AH.b2r (I l) - AH.p0 d) * (AH.b2r (I l') - AH.p0 d)) =
        AH.p0 d * (1 - AH.p0 d) * (-(AH.pd d)) ^ (l'.1 - l.1)
  | 0, l, _, _ => l.elim0
  | 1, l, l', _ => by
    have hl : l = 0 := Subsingleton.elim _ _
    have hl' : l' = 0 := Subsingleton.elim _ _
    subst hl; subst hl'
    simpa using stat_cov_endpoints hd 0
  | t + 2, l, l', hle => by
    by_cases hl' : l'.1 < t + 1
    · let l0 : Fin (t + 1) := ⟨l.1, by omega⟩
      let l0' : Fin (t + 1) := ⟨l'.1, hl'⟩
      have hfn : (fun I : Fin (t + 2) → Bool =>
            (AH.b2r (I l) - AH.p0 d) * (AH.b2r (I l') - AH.p0 d)) =
          fun I => (AH.b2r (Fin.init I l0) - AH.p0 d) * (AH.b2r (Fin.init I l0') - AH.p0 d) := by
        funext I
        have e1 : l = l0.castSucc := Fin.ext rfl
        have e2 : l' = l0'.castSucc := Fin.ext rfl
        rw [e1, e2]; rfl
      rw [hfn, statChainExp_init hd t
        (fun I => (AH.b2r (I l0) - AH.p0 d) * (AH.b2r (I l0') - AH.p0 d))]
      exact stat_cov_le hd (t + 1) l0 l0' hle
    · by_cases hl : 0 < l.1
      · let l0 : Fin (t + 1) := ⟨l.1 - 1, by omega⟩
        let l0' : Fin (t + 1) := ⟨l'.1 - 1, by omega⟩
        have hfn : (fun I : Fin (t + 2) → Bool =>
              (AH.b2r (I l) - AH.p0 d) * (AH.b2r (I l') - AH.p0 d)) =
            fun I => (AH.b2r (Fin.tail I l0) - AH.p0 d) * (AH.b2r (Fin.tail I l0') - AH.p0 d) := by
          funext I
          have e1 : l = l0.succ := Fin.ext (by simp [l0]; omega)
          have e2 : l' = l0'.succ := Fin.ext (by simp [l0']; omega)
          rw [e1, e2]; rfl
        rw [hfn, statChainExp_tail hd t
          (fun I => (AH.b2r (I l0) - AH.p0 d) * (AH.b2r (I l0') - AH.p0 d))]
        have hsub : l0'.1 - l0.1 = l'.1 - l.1 := by simp [l0, l0']; omega
        rw [← hsub]
        exact stat_cov_le hd (t + 1) l0 l0' (by simp [l0, l0']; omega)
      · have e1 : l = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have e2 : l' = Fin.last (t + 1) := Fin.ext (by simp; omega)
        have hsub : l'.1 - l.1 = t + 1 := by omega
        rw [hsub, e1, e2]
        exact stat_cov_endpoints hd (t + 1)

/-- Exact mean `p₀` and covariance `p₀(1−p₀)(−p)^{|l−l'|}` of `AH.statLaw` (`proof/chain.md:50`). -/
theorem stat_cov_exact_proof {d : ℕ} (hd : 2 ≤ d) : StatCovExactStmt d := by
  intro t l l'
  refine ⟨stat_mean hd t l, ?_⟩
  rcases le_total l.1 l'.1 with hle | hle
  · rw [natDist_of_le hle]
    exact stat_cov_le hd t l l' hle
  · rw [natDist_symm, natDist_of_le hle]
    have hcomm : (fun I : Fin t → Bool => (AH.b2r (I l) - AH.p0 d) * (AH.b2r (I l') - AH.p0 d)) =
        fun I => (AH.b2r (I l') - AH.p0 d) * (AH.b2r (I l) - AH.p0 d) := by
      funext I; ring
    rw [hcomm]
    exact stat_cov_le hd t l' l hle

end N
end SCSparseEmit
end CritFPTAS
