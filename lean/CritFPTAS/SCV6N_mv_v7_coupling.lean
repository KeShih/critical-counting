import CritFPTAS.SCV6Defs
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# SC-V6 node `mv_v7_coupling`: multivariate extension of `AH.v7_coupling` (`proof/pivots.md:61–72,77–78`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset MvPolynomial AH

private lemma degreeOf_eval_C_finSuccEquiv {M D : ℕ} (P : MvPolynomial (Fin (M + 1)) ℂ)
    (hP : ∀ q : Fin (M + 1), P.degreeOf q ≤ D) (y : ℂ) (q : Fin M) :
    (Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv ℂ M P)).degreeOf q ≤ D := by
  set p' := MvPolynomial.finSuccEquiv ℂ M P
  rw [Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le q _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i _
  refine (MvPolynomial.degreeOf_mul_le q _ _).trans ?_
  have hC : (MvPolynomial.C y ^ i : MvPolynomial (Fin M) ℂ).degreeOf q = 0 := by
    rw [← map_pow, MvPolynomial.degreeOf_C]
  rw [hC, add_zero]
  exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P q i).trans (hP q.succ)

private lemma eval_eval_C_finSuccEquiv {M : ℕ} (P : MvPolynomial (Fin (M + 1)) ℂ)
    (y : ℂ) (s : Fin M → ℂ) :
    MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv ℂ M P)) =
      MvPolynomial.eval (Fin.cons y s) P := by
  rw [MvPolynomial.eval_eq_eval_mv_eval']
  set p' := MvPolynomial.finSuccEquiv ℂ M P
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C]

private lemma mv_v7_coupling_aux (D N : ℕ) (wt : Fin N → ℝ) (bt : Fin N → ℂ) (ζ : ℂ)
    (h1d : ∀ Q : Polynomial ℂ, Q.natDegree ≤ D →
      ∑ j : Fin N, (wt j : ℂ) * Q.eval (bt j) = (1 - ζ) * Q.eval 0 + ζ * Q.eval 1) :
    ∀ (M : ℕ) (P : MvPolynomial (Fin M) ℂ), (∀ q : Fin M, P.degreeOf q ≤ D) →
      ∑ ξ : Fin M → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
          MvPolynomial.eval (fun q => bt (ξ q)) P =
        ∑ β : Fin M → Bool, (∏ q : Fin M, if β q then ζ else 1 - ζ) *
          MvPolynomial.eval (fun q => AH.b2c (β q)) P
  | 0, P, _ => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [indepLaw, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
    congr 2
    funext q
    exact q.elim0
  | M + 1, P, hP => by
    set p' := MvPolynomial.finSuccEquiv ℂ M P
    -- Split the sum over `ξ : Fin (M + 1) → Fin N` into `(j, ξ')`.
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (M + 1) => Fin N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    -- Factor out `indepLaw ξ'` and apply the 1D coupling over `j : Fin N`.
    have hinner : ∀ ξ' : Fin M → Fin N,
        ∑ j : Fin N, ((indepLaw (fun _ => wt) (Fin.consEquiv (fun _ => Fin N) (j, ξ')) : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (Fin.consEquiv (fun _ => Fin N) (j, ξ') q)) P =
          ((indepLaw (fun _ => wt) ξ' : ℝ) : ℂ) *
            ((1 - ζ) * MvPolynomial.eval (fun q => bt (ξ' q))
                (Polynomial.eval (MvPolynomial.C 0) p') +
             ζ * MvPolynomial.eval (fun q => bt (ξ' q))
                (Polynomial.eval (MvPolynomial.C 1) p')) := fun ξ' => by
      set s : Fin M → ℂ := fun q => bt (ξ' q)
      set Q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval s) p'
      have hQdeg : Q.natDegree ≤ D := by
        calc Q.natDegree ≤ p'.natDegree := Polynomial.natDegree_map_le
          _ = P.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P
          _ ≤ D := hP 0
      have hterm : ∀ j : Fin N,
          ((indepLaw (fun _ => wt) (Fin.consEquiv (fun _ => Fin N) (j, ξ')) : ℝ) : ℂ) *
              MvPolynomial.eval (fun q => bt (Fin.consEquiv (fun _ => Fin N) (j, ξ') q)) P =
            ((indepLaw (fun _ => wt) ξ' : ℝ) : ℂ) * ((wt j : ℂ) * Q.eval (bt j)) := fun j => by
        have heq : Fin.consEquiv (fun _ : Fin (M + 1) => Fin N) (j, ξ') = Fin.cons j ξ' := rfl
        rw [heq]
        have hind : indepLaw (fun _ => wt) (Fin.cons j ξ') = wt j * indepLaw (fun _ => wt) ξ' := by
          unfold indepLaw
          rw [Fin.prod_univ_succ]
          rfl
        have hcons : (fun q : Fin (M + 1) => bt (Fin.cons (α := fun _ => Fin N) j ξ' q)) =
            Fin.cons (bt j) s := by
          funext q; cases q using Fin.cases <;> rfl
        rw [hind, hcons, MvPolynomial.eval_eq_eval_mv_eval']
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, h1d Q hQdeg]
      congr 1
      have h0 : Q.eval 0 = MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C 0) p') := by
        rw [eval_eval_C_finSuccEquiv, MvPolynomial.eval_eq_eval_mv_eval']
      have h1 : Q.eval 1 = MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C 1) p') := by
        rw [eval_eval_C_finSuccEquiv, MvPolynomial.eval_eq_eval_mv_eval']
      rw [h0, h1]
    simp_rw [hinner]
    have hsplit : ∑ ξ' : Fin M → Fin N,
          ((indepLaw (fun _ => wt) ξ' : ℝ) : ℂ) *
            ((1 - ζ) * MvPolynomial.eval (fun q => bt (ξ' q))
                (Polynomial.eval (MvPolynomial.C 0) p') +
             ζ * MvPolynomial.eval (fun q => bt (ξ' q))
                (Polynomial.eval (MvPolynomial.C 1) p')) =
        (1 - ζ) * (∑ ξ' : Fin M → Fin N, ((indepLaw (fun _ => wt) ξ' : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ' q)) (Polynomial.eval (MvPolynomial.C 0) p')) +
        ζ * (∑ ξ' : Fin M → Fin N, ((indepLaw (fun _ => wt) ξ' : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ' q)) (Polynomial.eval (MvPolynomial.C 1) p')) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ξ' _ => by ring
    rw [hsplit,
      mv_v7_coupling_aux D N wt bt ζ h1d M (Polynomial.eval (MvPolynomial.C 0) p')
        (degreeOf_eval_C_finSuccEquiv P hP 0),
      mv_v7_coupling_aux D N wt bt ζ h1d M (Polynomial.eval (MvPolynomial.C 1) p')
        (degreeOf_eval_C_finSuccEquiv P hP 1)]
    -- Reassemble the RHS sum over `β : Fin (M + 1) → Bool` via `Fin.consEquiv`.
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (M + 1) => Bool)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hbool : ∀ (b0 : Bool) (β' : Fin M → Bool),
        (∏ q : Fin (M + 1), if Fin.consEquiv (fun _ => Bool) (b0, β') q then ζ else 1 - ζ) *
            MvPolynomial.eval (fun q => AH.b2c (Fin.consEquiv (fun _ => Bool) (b0, β') q)) P =
          (if b0 then ζ else 1 - ζ) *
            ((∏ q : Fin M, if β' q then ζ else 1 - ζ) *
              MvPolynomial.eval (fun q => AH.b2c (β' q))
                (Polynomial.eval (MvPolynomial.C (AH.b2c b0)) p')) := fun b0 β' => by
      have heq : Fin.consEquiv (fun _ : Fin (M + 1) => Bool) (b0, β') = Fin.cons b0 β' := rfl
      rw [heq, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hcons : (fun q : Fin (M + 1) => AH.b2c (Fin.cons (α := fun _ => Bool) b0 β' q)) =
          Fin.cons (AH.b2c b0) (fun q => AH.b2c (β' q)) := by
        funext q; cases q using Fin.cases <;> rfl
      rw [hcons, ← eval_eval_C_finSuccEquiv]
      ring
    simp_rw [hbool, ← Finset.mul_sum]
    simp only [Bool.false_eq_true, ↓reduceIte, AH.b2c]
    ring

/-- Multivariate extension of `AH.v7_coupling` to independent raw bits of individual degree `≤ D` (`proof/pivots.md:61–72,77–78`). -/
theorem mv_v7_coupling_proof : MvV7CouplingStmt :=
  fun M D N wt bt ζ h1d P hP => mv_v7_coupling_aux D N wt bt ζ h1d M P hP

end N
end SCV6
end CritFPTAS
