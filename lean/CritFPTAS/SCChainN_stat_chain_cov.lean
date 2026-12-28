import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `stat_chain_cov` (`proof/chain.md:49–50`), proved sorry-free

Mean `p₀` and geometric covariance `p₀(1 - p₀)(-p)^{|j-k|}` of `AH.statLaw`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

private lemma chainTrans_sum_one {d : ℕ} (hd : 2 ≤ d) (x : Bool) :
    ∑ y : Bool, chainTrans d x y = 1 := by
  have hpq := pd_add_qd (d := d) (by omega)
  rw [Fintype.sum_bool]
  cases x <;> simp [chainTrans, hpq]

private lemma chainTrans_centered_step {d : ℕ} (hd : 2 ≤ d) (x : Bool) :
    ∑ y : Bool, chainTrans d x y * (b2r y - p0 d) = -(pd d) * (b2r x - p0 d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  rw [Fintype.sum_bool]
  cases x <;> simp only [chainTrans, b2r, pd, qd, p0, if_true, if_false,
    Bool.false_eq_true] <;> field_simp <;> ring

private lemma statLaw_snoc {d : ℕ} (t : ℕ) (a : Fin (t + 1) → Bool) (y : Bool) :
    statLaw d (t + 2) (Fin.snoc a y) = statLaw d (t + 1) a * chainTrans d (a (Fin.last t)) y := by
  simp only [statLaw]
  rw [Fin.prod_univ_castSucc, ← mul_assoc]
  have h0 : (Fin.snoc a y : Fin (t + 2) → Bool) 0 = a 0 := by simp
  rw [h0]
  congr 1
  · congr 1
    refine prod_congr rfl fun k _ => ?_
    have h1 : (Fin.snoc a y : Fin (t + 2) → Bool) k.castSucc.castSucc = a k.castSucc :=
      Fin.snoc_castSucc (α := fun _ => Bool) y a k.castSucc
    have h2 : (Fin.snoc a y : Fin (t + 2) → Bool) k.castSucc.succ = a k.succ := by
      rw [← Fin.castSucc_succ]
      exact Fin.snoc_castSucc (α := fun _ => Bool) y a k.succ
    rw [h1, h2]
  · have h1 : (Fin.snoc a y : Fin (t + 2) → Bool) (Fin.last t).castSucc = a (Fin.last t) :=
      Fin.snoc_castSucc (α := fun _ => Bool) y a (Fin.last t)
    have h2 : (Fin.snoc a y : Fin (t + 2) → Bool) (Fin.last t).succ = y := by
      simp [Fin.succ_last, Fin.snoc_last]
    rw [h1, h2]

private lemma statExp_drop_last {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (g : (Fin (t + 1) → Bool) → ℝ) :
    statExp d (t + 2) (fun a => g (fun i => a i.castSucc)) = statExp d (t + 1) g := by
  unfold statExp
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool)
    (fun p => statLaw d (t + 2) (Fin.snoc p.2 p.1) *
      g (fun i => (Fin.snoc p.2 p.1 : Fin (t + 2) → Bool) i.castSucc)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hcast : ∀ y : Bool,
      (fun i : Fin (t + 1) => (Fin.snoc a y : Fin (t + 2) → Bool) i.castSucc) = a :=
    fun y => by funext i; exact Fin.snoc_castSucc (α := fun _ => Bool) y a i
  simp_rw [statLaw_snoc, hcast, mul_assoc, ← mul_sum, ← sum_mul, chainTrans_sum_one hd, one_mul]

private lemma statExp_drop_head {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (g : (Fin (t + 1) → Bool) → ℝ) :
    statExp d (t + 2) (fun a => g (fun i => a i.succ)) = statExp d (t + 1) g := by
  unfold statExp
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun p => statLaw d (t + 2) (Fin.cons p.1 p.2) *
      g (fun i => (Fin.cons p.1 p.2 : Fin (t + 2) → Bool) i.succ)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hsucc : ∀ x : Bool, (fun i : Fin (t + 1) => (Fin.cons x a : Fin (t + 2) → Bool) i.succ) = a :=
    fun x => by funext i; exact Fin.cons_succ (α := fun _ => Bool) x a i
  simp_rw [statLaw_cons, hsucc, ← sum_mul, chainInit_stationary hd]
  rfl

private lemma boolSeq_fin_eq {t : ℕ} (a : Fin t → Bool) (j : Fin t) :
    boolSeq a j.val = b2r (a j) := by
  simp [boolSeq, b2r, j.isLt]

private lemma statExp_mean_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ t : ℕ, statExp d (t + 1) (fun a => b2r (a 0)) = p0 d
  | 0 => by
    unfold statExp
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun x => chainInit d x * b2r x)
      (fun a => by simp [statLaw])]
    rw [Fintype.sum_bool]
    simp [chainInit, b2r]
  | t + 1 => by
    have h := statExp_drop_last hd t (fun a => b2r (a 0))
    simpa [statExp_mean_zero hd t] using h

private lemma statExp_mean {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (j : Fin t), statExp d t (fun a => b2r (a j)) = p0 d
  | 0, j => j.elim0
  | 1, j => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact statExp_mean_zero hd 0
  | t + 2, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact statExp_mean_zero hd (t + 1)
    · have h := statExp_drop_head hd t (fun a => b2r (a j'))
      simpa [statExp_mean hd (t + 1) j'] using h

private lemma statExp_cov_zero_last {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, statExp d (m + 1) (fun a => (b2r (a 0) - p0 d) * (b2r (a (Fin.last m)) - p0 d)) =
      p0 d * (1 - p0 d) * (-(pd d)) ^ m
  | 0 => by
    unfold statExp
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun x => chainInit d x * ((b2r x - p0 d) * (b2r x - p0 d)))
      (fun a => by simp [statLaw, Fin.last])]
    rw [Fintype.sum_bool]
    simp only [chainInit, b2r, if_true, if_false, Bool.false_eq_true, pow_zero, mul_one]
    ring
  | m + 1 => by
    have ih := statExp_cov_zero_last hd m
    unfold statExp at ih ⊢
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool)
      (fun p => statLaw d (m + 2) (Fin.snoc p.2 p.1) *
        ((b2r ((Fin.snoc p.2 p.1 : Fin (m + 2) → Bool) 0) - p0 d) *
          (b2r ((Fin.snoc p.2 p.1 : Fin (m + 2) → Bool) (Fin.last (m + 1))) - p0 d))) _
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ a : Fin (m + 1) → Bool,
        ∑ y : Bool, statLaw d (m + 2) (Fin.snoc a y) *
          ((b2r ((Fin.snoc a y : Fin (m + 2) → Bool) 0) - p0 d) *
            (b2r ((Fin.snoc a y : Fin (m + 2) → Bool) (Fin.last (m + 1))) - p0 d)) =
        -(pd d) * (statLaw d (m + 1) a *
          ((b2r (a 0) - p0 d) * (b2r (a (Fin.last m)) - p0 d))) := by
      intro a
      have hsnoc0 : ∀ y : Bool, (Fin.snoc a y : Fin (m + 2) → Bool) 0 = a 0 := fun y => by simp
      have hsnocl : ∀ y : Bool, (Fin.snoc a y : Fin (m + 2) → Bool) (Fin.last (m + 1)) = y :=
        fun y => Fin.snoc_last (α := fun _ => Bool) y a
      calc ∑ y : Bool, statLaw d (m + 2) (Fin.snoc a y) *
            ((b2r ((Fin.snoc a y : Fin (m + 2) → Bool) 0) - p0 d) *
              (b2r ((Fin.snoc a y : Fin (m + 2) → Bool) (Fin.last (m + 1))) - p0 d))
          = (statLaw d (m + 1) a * (b2r (a 0) - p0 d)) *
              ∑ y : Bool, chainTrans d (a (Fin.last m)) y * (b2r y - p0 d) := by
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [statLaw_snoc, hsnoc0 y, hsnocl y]
            ring
        _ = (statLaw d (m + 1) a * (b2r (a 0) - p0 d)) *
              (-(pd d) * (b2r (a (Fin.last m)) - p0 d)) := by
            rw [chainTrans_centered_step hd]
        _ = -(pd d) * (statLaw d (m + 1) a *
              ((b2r (a 0) - p0 d) * (b2r (a (Fin.last m)) - p0 d))) := by ring
    simp_rw [hstep, ← mul_sum, ih]
    rw [pow_succ]
    ring

private lemma statExp_cov_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (k : Fin (t + 1)),
      statExp d (t + 1) (fun a => (b2r (a 0) - p0 d) * (b2r (a k) - p0 d)) =
        p0 d * (1 - p0 d) * (-(pd d)) ^ k.val
  | 0, k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    exact statExp_cov_zero_last hd 0
  | t + 1, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simpa using statExp_cov_zero_last hd (t + 1)
    · have h := statExp_drop_last hd t (fun a => (b2r (a 0) - p0 d) * (b2r (a k') - p0 d))
      simpa [statExp_cov_zero hd t k'] using h

private lemma statExp_cov_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (j k : Fin t), j.val ≤ k.val →
      statExp d t (fun a => (b2r (a j) - p0 d) * (b2r (a k) - p0 d)) =
        p0 d * (1 - p0 d) * (-(pd d)) ^ (k.val - j.val)
  | 0, j, _, _ => j.elim0
  | 1, j, k, _ => by
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst hj; subst hk
    exact statExp_cov_zero hd 0 0
  | t + 2, j, k, hjk => by
    revert hjk
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      simpa using statExp_cov_zero hd (t + 1) k
    · refine Fin.cases ?_ (fun k' => ?_) k
      · intro hjk; simp at hjk
      · intro hjk
        have h := statExp_drop_head hd t (fun a => (b2r (a j') - p0 d) * (b2r (a k') - p0 d))
        have hjk' : j'.val ≤ k'.val := by simpa using hjk
        have heq : k'.succ.val - j'.succ.val = k'.val - j'.val := by simp
        rw [heq]
        simpa [statExp_cov_le hd (t + 1) j' k' hjk'] using h

/-- Node 7 (`proof/chain.md:49–50`): mean `p₀` and geometric covariance `p₀(1 - p₀)(-p)^{|j-k|}` of `AH.statLaw`. -/
theorem stat_chain_cov_proof {d : ℕ} (hd : 2 ≤ d) : StatChainCovStmt d := by
  intro t j k
  simp_rw [boolSeq_fin_eq]
  refine ⟨statExp_mean hd t j, ?_⟩
  rcases le_total j.val k.val with hjk | hkj
  · have hdist : idxDist j.val k.val = k.val - j.val := by unfold idxDist; omega
    rw [hdist]
    exact statExp_cov_le hd t j k hjk
  · have hdist : idxDist j.val k.val = j.val - k.val := by unfold idxDist; omega
    rw [hdist]
    have hcomm : (fun I : Fin t → Bool => (b2r (I j) - p0 d) * (b2r (I k) - p0 d)) =
        fun I => (b2r (I k) - p0 d) * (b2r (I j) - p0 d) := by funext I; ring
    rw [hcomm]
    exact statExp_cov_le hd t k j hkj

end N
end SCChain
end CritFPTAS
