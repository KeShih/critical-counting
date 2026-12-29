import CritFPTAS.SCStopsLib

/-!
# scstops node `u3_low` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u3_low`; proved here as
`CritFPTAS.SCStops.N.u3_low` with the verbatim type. Source `stops.md:42` ("This sums to `CZ` by
(N5) with `b₊M < β`"). Proof: swap the sums, count with (N5) at `h = N_{1+m+C_B}`, and
`N_{1+m+C_B} = (M(2+C_B)+N_*) + Mm` (`Ng_gOf`): a geometric series in `m` of ratio
`e^{-(2β − b₊M)} < 1`. `Clow = 4C₅ e^{b₊(M(2+C_B)+N_*)}/(1 − e^{-(2β−b₊M)})`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg)

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem sum_ind_eq_card {ι : Type} (I : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ I, ind (p i) = ((I.filter p).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> simp [ind, h]

theorem u3_low (CB M Nst : ℕ) (β bp C5 : ℝ) (hβ : 0 ≤ β) (hbp : bp * M < β) (hC5 : 0 ≤ C5) :
    ∃ Clow : ℝ, 0 ≤ Clow ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι)
        (Z : ℝ), 0 ≤ Z → X.FCount I bp C5 Z → ∑ i ∈ I, X.dlo CB M Nst β i ^ 2 ≤ Clow * Z := by
  set a := 2 * β - bp * M with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set q := Real.exp (-a) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-a) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  set E0 := Real.exp (bp * ((M * (2 + CB) + Nst : ℕ) : ℝ)) with hE0
  refine ⟨4 * C5 * E0 / (1 - q), ?_, ?_⟩
  · have : 0 < 1 - q := by linarith
    positivity
  intro Ω ι Λ Y Ex P K _ _ X I Z hZ hF
  set Sm : ι → ℝ := fun i => ∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
    ind (X.F i < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞)) with hSm
  have hS0 : ∀ i, 0 ≤ Sm i := fun i =>
    sum_nonneg fun m _ => mul_nonneg (Real.exp_pos _).le (ind_nonneg _)
  have hdlo : ∀ i, X.dlo CB M Nst β i ^ 2 = 4 * Sm i := by
    intro i; unfold Sys.dlo; rw [mul_pow, Real.sq_sqrt (hS0 i)]; norm_num
  have hterm : ∀ m : ℕ, Real.exp (-(2 * β * m)) * (C5 * Real.exp (bp * (Ng M Nst (gOf CB m) : ℕ))
      * Z) = C5 * E0 * Z * q ^ m := by
    intro m
    rw [Ng_gOf, hE0, hq, ← Real.exp_nat_mul]
    have : Real.exp (-(2 * β * m)) * (C5 * Real.exp (bp * ((M * (2 + CB) + Nst + M * m : ℕ) : ℝ))
        * Z) = C5 * Z * Real.exp (-(2 * β * m) + bp * ((M * (2 + CB) + Nst + M * m : ℕ) : ℝ)) := by
      rw [Real.exp_add]; ring
    rw [this]
    have e : -(2 * β * m) + bp * ((M * (2 + CB) + Nst + M * m : ℕ) : ℝ) =
        bp * ((M * (2 + CB) + Nst : ℕ) : ℝ) + m * -a := by
      rw [ha]; push_cast; ring
    rw [e, Real.exp_add]; ring
  calc ∑ i ∈ I, X.dlo CB M Nst β i ^ 2 = 4 * ∑ i ∈ I, Sm i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => hdlo i
    _ = 4 * ∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
          ∑ i ∈ I, ind (X.F i < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞)) := by
        rw [hSm]; simp only
        rw [sum_comm]; congr 1
        exact sum_congr rfl fun m _ => by rw [mul_sum]
    _ ≤ 4 * ∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
          (C5 * Real.exp (bp * (Ng M Nst (gOf CB m) : ℕ)) * Z) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [sum_ind_eq_card]
        exact hF _
    _ = 4 * (C5 * E0 * Z) * ∑ m ∈ X.sizes, q ^ m := by
        rw [sum_congr rfl fun m _ => hterm m, ← mul_sum]; ring
    _ ≤ 4 * (C5 * E0 * Z) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_finset_geom _ hq0.le hq1) (by positivity)
    _ = 4 * C5 * E0 / (1 - q) * Z := by ring

end CritFPTAS.SCStops.N
