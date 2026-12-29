import CritFPTAS.ConcreteADefs
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # ConcreteA node N-CPOLY (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open Finset MvPolynomial CritFPTAS.AH

private lemma degreeOf_bitW_le (x : Bool) (i : Fin 3) :
    (bitW x).degreeOf i ≤ if i = 0 then 1 else 0 := by
  unfold bitW
  cases x
  · refine (degreeOf_sub_le i 1 (X 0)).trans ?_
    simp [degreeOf_X]
  · simp [degreeOf_X]

private lemma degreeOf_sideFac_le {d : ℕ} (Bk ak D E σ : ℝ) (i : Fin 3) :
    (sideFac (d := d) Bk ak D E σ).degreeOf i ≤ if i = 0 then 0 else 1 := by
  have hL : (C D * X 1 + C E * X 2 : MvPolynomial (Fin 3) ℝ).degreeOf i ≤
      if i = 0 then 0 else 1 := by
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_C_mul_le _ i D).trans ?_
      fin_cases i <;> simp [degreeOf_X]
    · refine (degreeOf_C_mul_le _ i E).trans ?_
      fin_cases i <;> simp [degreeOf_X]
  unfold sideFac
  refine (degreeOf_add_le i 1 _).trans (max_le (by simp) ?_)
  refine (degreeOf_mul_C_le _ i _).trans ?_
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_C_mul_le _ i Bk).trans ?_
    exact (degreeOf_add_le i _ _).trans (max_le (by simp) hL)
  · exact (degreeOf_C_mul_le _ i _).trans ((degreeOf_C_mul_le _ i _).trans hL)

private lemma degreeOf_cIntegrand_le {V : Type*} [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m)
    (I : Finset V) (b : Fin (t + R) → Bool) (i : Fin 3) :
    (cIntegrand P Qd R w ρ I b).degreeOf i ≤ if i = 0 then 0 else t * d := by
  unfold cIntegrand
  refine (degreeOf_C_mul_le _ i _).trans ?_
  refine (degreeOf_prod_le i _ _).trans ?_
  have hstep : ∀ k : Fin t,
      (∏ s ∈ sideSlots (letterAt w k), sideFac (d := d) (winB R (boolSeq b) k)
        (spinV I (pivAt P w k)) (Qd.node (ρ (Fin.rev k)) - p0 d)
        (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)))
        (spinO I (slotAt P w k s))).degreeOf i ≤ if i = 0 then 0 else d := by
    intro k
    refine (degreeOf_prod_le i _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => degreeOf_sideFac_le _ _ _ _ _ i).trans ?_
    split_ifs
    · simp
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_univ _).trans (by simp)
  refine (Finset.sum_le_sum fun k _ => hstep k).trans ?_
  split_ifs <;> simp

/-- N-CPOLY: the support of `𝒞` lies in the box `t·d + t + R` (`pivots.md:20–27`; `AHPivotData.lean:207`). -/
theorem ncpolyDeg_proof : NCpolyDeg := by
  intro V _ d m t P Qd R degU w ρ hdeg
  have hC : ∀ i : Fin 3, (Cpoly P Qd R t w ρ).degreeOf i ≤ cpolyDegA d t R := by
    intro i
    unfold Cpoly cpolyDegA
    split_ifs
    · simp
    · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun I _ => ?_)
      refine (degreeOf_C_mul_le _ i _).trans ?_
      refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
      refine (degreeOf_mul_le i _ _).trans ?_
      have hb : (∏ q : Fin (t + R), bitW (b q)).degreeOf i ≤ if i = 0 then t + R else 0 := by
        refine (degreeOf_prod_le i _ _).trans ?_
        refine (Finset.sum_le_sum fun q _ => degreeOf_bitW_le (b q) i).trans ?_
        split_ifs <;> simp
      have hc := degreeOf_cIntegrand_le P Qd R w ρ I b i
      have hsum := Nat.add_le_add hb hc
      split_ifs at hsum <;> omega
    · simp
  intro μ hμ
  exact ⟨((monomial_le_degreeOf 0 hμ).trans (hC 0)).trans hdeg,
    ((monomial_le_degreeOf 1 hμ).trans (hC 1)).trans hdeg,
    ((monomial_le_degreeOf 2 hμ).trans (hC 2)).trans hdeg⟩

end CritFPTAS.ConcreteA
