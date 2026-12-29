import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [PROD-AZUMA] `prod_azuma` (PROVED)

Proves `ProdAzumaStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:259–260`, `proof/pivots.md:85–88`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH SCProb

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Sub-Gaussian concentration for block-Lipschitz functionals of `(I, ξ)` (`proof/sparse.md:259–260`, `proof/pivots.md:85–88`). -/
theorem prod_azuma_proof (hStat : StatAzumaStmt d) : ProdAzumaStmt d := by
  intro t R β _ ν hν f C hC0 hLip s
  let h : (Fin t → Bool) → ℝ := fun I => ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * f (I, ξ)
  let D : Fin (t + R) → ℝ := fun q =>
    ∑ l ∈ Finset.univ.filter (fun l : Fin t => l.1 ≤ q.1 ∧ q.1 < l.1 + R), C l
  have hm : prodChainExp d t R ν f = statChainExp d t h := rfl
  have hD_sq : ∑ q : Fin (t + R), D q ^ 2 ≤ (R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2 := by
    have hcard_l : ∀ q : Fin (t + R),
        ((Finset.univ : Finset (Fin t)).filter (fun l => l.1 ≤ q.1 ∧ q.1 < l.1 + R)).card ≤ R := by
      intro q
      calc ((Finset.univ : Finset (Fin t)).filter (fun l => l.1 ≤ q.1 ∧ q.1 < l.1 + R)).card
          ≤ (Finset.range R).card := by
            refine Finset.card_le_card_of_injOn (fun l : Fin t => q.1 - l.1) ?_ ?_
            · intro l hl
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              simp only [Finset.mem_coe, Finset.mem_range]
              omega
            · intro l₁ hl₁ l₂ hl₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
              exact Fin.ext (by dsimp only at heq; omega)
        _ = R := Finset.card_range R
    have hcard_q : ∀ l : Fin t,
        ((Finset.univ : Finset (Fin (t + R))).filter (fun q => l.1 ≤ q.1 ∧ q.1 < l.1 + R)).card ≤ R := by
      intro l
      calc ((Finset.univ : Finset (Fin (t + R))).filter (fun q => l.1 ≤ q.1 ∧ q.1 < l.1 + R)).card
          ≤ (Finset.range R).card := by
            refine Finset.card_le_card_of_injOn (fun q : Fin (t + R) => q.1 - l.1) ?_ ?_
            · intro q hq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              simp only [Finset.mem_coe, Finset.mem_range]
              omega
            · intro q₁ hq₁ q₂ hq₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
              exact Fin.ext (by dsimp only at heq; omega)
        _ = R := Finset.card_range R
    calc ∑ q : Fin (t + R), D q ^ 2
        ≤ ∑ q : Fin (t + R),
            (R : ℝ) * ∑ l ∈ (Finset.univ : Finset (Fin t)).filter (fun l => l.1 ≤ q.1 ∧ q.1 < l.1 + R),
              C l ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine sq_sum_le_card_mul_sum_sq.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast hcard_l q
      _ = (R : ℝ) * ∑ q : Fin (t + R), ∑ l : Fin t,
            if l.1 ≤ q.1 ∧ q.1 < l.1 + R then C l ^ 2 else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
      _ = (R : ℝ) * ∑ l : Fin t, ∑ q : Fin (t + R),
            if l.1 ≤ q.1 ∧ q.1 < l.1 + R then C l ^ 2 else 0 := by
          rw [Finset.sum_comm]
      _ = (R : ℝ) * ∑ l : Fin t,
            (((Finset.univ : Finset (Fin (t + R))).filter (fun q => l.1 ≤ q.1 ∧ q.1 < l.1 + R)).card : ℝ) *
              C l ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * ∑ l : Fin t, (R : ℝ) * C l ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (Nat.cast_nonneg R)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast hcard_q l
      _ = (R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hinner : ∀ I : Fin t → Bool,
      ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * Real.exp (s * (f (I, ξ) - h I)) ≤
        Real.exp (s ^ 2 * ((R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2) / 2) := by
    intro I
    have hmc := SCProb.mcdiarmid ν hν.1 hν.2 (fun ξ => f (I, ξ)) D (hLip.2 I) s
    refine hmc.trans (Real.exp_le_exp.2 ?_)
    have hsq : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have hh_lip : ∀ (I : Fin t → Bool) (l : Fin t) (b : Bool),
      |h (Function.update I l b) - h I| ≤ C l := by
    intro I l b
    calc |h (Function.update I l b) - h I|
        = |∑ ξ : Fin (t + R) → β, indepLaw ν ξ * (f (Function.update I l b, ξ) - f (I, ξ))| := by
          simp only [h, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ ξ : Fin (t + R) → β, |indepLaw ν ξ * (f (Function.update I l b, ξ) - f (I, ξ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * C l := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [abs_mul, abs_of_nonneg (indepLaw_nonneg hν ξ)]
          exact mul_le_mul_of_nonneg_left (hLip.1 I ξ l b) (indepLaw_nonneg hν ξ)
      _ = C l := by rw [← Finset.sum_mul, sum_indepLaw hν, one_mul]
  have houter := hStat t h C hC0 hh_lip s
  calc prodChainExp d t R ν (fun p => Real.exp (s * (f p - prodChainExp d t R ν f)))
      = ∑ I : Fin t → Bool, AH.statLaw d t I *
          (Real.exp (s * (h I - statChainExp d t h)) *
            ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * Real.exp (s * (f (I, ξ) - h I))) := by
        rw [hm]
        unfold prodChainExp
        refine Finset.sum_congr rfl fun I _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        dsimp only
        rw [← mul_assoc, mul_comm (Real.exp _) (indepLaw ν ξ), mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ ∑ I : Fin t → Bool, AH.statLaw d t I *
          (Real.exp (s * (h I - statChainExp d t h)) *
            Real.exp (s ^ 2 * ((R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2) / 2)) := by
        refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (AH.statLaw_nonneg hd t I)
        exact mul_le_mul_of_nonneg_left (hinner I) (Real.exp_pos _).le
    _ = statChainExp d t (fun I => Real.exp (s * (h I - statChainExp d t h))) *
          Real.exp (s ^ 2 * ((R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2) / 2) := by
        unfold statChainExp
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ => by ring
    _ ≤ Real.exp (s ^ 2 * ((qd d)⁻¹ ^ 2 * ∑ l : Fin t, C l ^ 2) / 2) *
          Real.exp (s ^ 2 * ((R : ℝ) ^ 2 * ∑ l : Fin t, C l ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
    _ = Real.exp (s ^ 2 * (((R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2) * ∑ l : Fin t, C l ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring

end Degree

end N
end SCSparseEmit
end CritFPTAS
