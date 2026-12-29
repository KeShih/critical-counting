import CritFPTAS.SCB25Defs
import CritFPTAS.SCB25N_pred_supermart_raw
import CritFPTAS.SCB26N_bareE_kernel_bridge

/-!
# SC-B25 node `b29_from_b27` (`proof/combination.md:86`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SCProb (pathSum)
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr ex_mono ex_nonneg)

private theorem wordToList_wordOfList {d : ℕ} (u : List (Letter d)) :
    wordToList (SCProb.wordOfList u) = u := by
  apply List.ext_getElem
  · simp [wordToList]
  · intro n h₁ h₂
    simp [wordToList, AH.letterAt, SCProb.wordOfList, Fin.rev]
    congr 1
    omega

private theorem sum_sq_le_of_atom_sq {ι : Type*} [Fintype ι] (p A B : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hA0 : ∀ i, 0 ≤ A i)
    (hAB : ∀ i, A i ^ 2 ≤ B i) :
    (∑ i, p i * A i) ^ 2 ≤ ∑ i, p i * B i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * A i)
  have eL : ∑ i, Real.sqrt (p i) * (Real.sqrt (p i) * A i) = ∑ i, p i * A i :=
    sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp0 i)]
  have eR1 : ∑ i, Real.sqrt (p i) ^ 2 = 1 := by
    rw [sum_congr rfl fun i _ => Real.sq_sqrt (hp0 i), hp1]
  have eR2 : ∑ i, (Real.sqrt (p i) * A i) ^ 2 = ∑ i, p i * A i ^ 2 :=
    sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp0 i)]
  rw [eL, eR1, one_mul, eR2] at hcs
  exact hcs.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAB i) (hp0 i))

private theorem integral_le_sqrt_of_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hA0 : ∀ ω, 0 ≤ A ω)
    (hAB : ∀ ω, A ω ^ 2 ≤ B ω) :
    ∫ ω, A ω ∂μ ≤ Real.sqrt (∫ ω, B ω ∂μ) := by
  set I := ∫ ω, A ω ∂μ with hIdef
  set X := ∫ ω, B ω ∂μ with hXdef
  have hI0 : 0 ≤ I := integral_nonneg hA0
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => (sq_nonneg (A ω)).trans (hAB ω)
  have hX0 : 0 ≤ X := integral_nonneg hB0
  have hpt : ∀ ω, 2 * I * A ω ≤ I ^ 2 + B ω := fun ω => by
    have := hAB ω
    nlinarith [sq_nonneg (I - A ω)]
  have hmono := integral_mono (hA.const_mul (2 * I)) ((integrable_const (I ^ 2)).add hB) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (integrable_const (I ^ 2)) hB, integral_const] at hmono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hsq : I ^ 2 ≤ X := by dsimp [I, X] at hmono ⊢; nlinarith
  exact (Real.le_sqrt hI0 hX0).2 hsq

private theorem bareE_sq_le {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} (η₀ : Hid0) (a : A20)
    (score : Word d t → Hid0 → A20 → ℝ) (hE0 : ∀ w η₀ a, 0 ≤ score w η₀ a)
    (lpred : Hid0 → A20 → List (Letter d) → Fin d → ℂ)
    {cStar ξ χ'' : ℝ} (hconst : 8 * ((d : ℝ) ^ 2 * ξ) + 4 * χ'' ≤ cStar)
    (hB28 : ∀ η₀ a (w : Word d t), (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      pathSum (fun v _ => Bj (fun _ => True) (lpred η₀ a) v ^ 2) (wordToList w) ≤
        (d : ℝ) ^ 2 * ξ * score w η₀ a) :
    (AH.bareE P Qd n T t (fun w _ =>
      Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
        2 * χ'' * score w η₀ a))) ^ 2 ≤
      AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a)) := by
  obtain ⟨hκ, hunif, hbridge, -, -⟩ := SCB26.N.bareE_kernel_bridge_proof hd
  let S : List (Letter d) → ℝ := pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a))
  let Q : List (Letter d) → ℝ := pathSum (fun v _ => Bj (fun _ => True) (lpred η₀ a) v ^ 2)
  let E : List (Letter d) → ℝ := fun u =>
    if hu : u.length = t then score (hu ▸ SCProb.wordOfList u) η₀ a else 0
  let M : List (Letter d) → ℝ := SCB26.bareMaskInd P n T
  let f : List (Letter d) → ℝ := fun u => Real.exp (2 * S u - 4 * Q u)
  let g : List (Letter d) → ℝ := fun u => M u * Real.exp (4 * Q u + 2 * χ'' * E u)
  have hA : AH.bareE P Qd n T t (fun w _ =>
      Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
        2 * χ'' * score w η₀ a)) =
      ex (SCProb.unifK d) t [] (fun u => M u * Real.exp (2 * S u + 2 * χ'' * E u)) := by
    have hb := hbridge V m P Qd n T t (fun tt w => if h : tt = t then
      Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a))
          (wordToList (h ▸ w)) + 2 * χ'' * score (h ▸ w) η₀ a) else 0)
    simp at hb
    rw [hb]
    apply ex_congr t []
    intro u hu
    simp only [List.nil_append]
    subst t
    by_cases hbare : (P.bareRun (SCProb.wordOfList u)).isSome <;>
      simp [M, E, S, SCProb.liftFn, SCB26.bareMaskFn, SCB26.bareMaskInd,
        hbare, wordToList_wordOfList]
  have hB : AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a)) =
      ex (SCProb.unifK d) t [] (fun u => M u * Real.exp (cStar * E u)) := by
    have hb := hbridge V m P Qd n T t (fun tt w => if h : tt = t then
      Real.exp (cStar * score (h ▸ w) η₀ a) else 0)
    simp at hb
    rw [hb]
    apply ex_congr t []
    intro u hu
    simp only [List.nil_append]
    subst t
    by_cases hbare : (P.bareRun (SCProb.wordOfList u)).isSome <;>
      simp [M, E, SCProb.liftFn, SCB26.bareMaskFn, SCB26.bareMaskInd, hbare]
  have hraw : (fun _ : List (Letter d) => rawLaw d) = SCProb.unifK d := by
    funext u ℓ
    simpa [rawLaw] using (hunif u ℓ).symm
  have hsuper := pred_supermart_raw_proof (d := d) (by omega) (fun _ => True) (lpred η₀ a) 2 t
  rw [hraw] at hsuper
  have hfg : ex (SCProb.unifK d) t [] (fun u => M u * Real.exp (2 * S u + 2 * χ'' * E u)) =
      ex (SCProb.unifK d) t [] (fun u => f u * g u) := by
    apply ex_congr t []
    intro u hu
    simp only [List.nil_append, f, g]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hf2 : ex (SCProb.unifK d) t [] (fun u => f u ^ 2) ≤ 1 := by
    refine le_of_eq_of_le (ex_congr t [] fun u hu => ?_) hsuper
    simp only [List.nil_append, f, S, Q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hg2 : ex (SCProb.unifK d) t [] (fun u => g u ^ 2) ≤
      ex (SCProb.unifK d) t [] (fun u => M u * Real.exp (cStar * E u)) := by
    refine le_trans (ex_mono hκ t [] fun u hu => ?_) le_rfl
    simp only [List.nil_append, g] at hu ⊢
    obtain ⟨hm0, hm1⟩ := SCB26.bareMaskInd_bounds P n T u
    have hm0' : 0 ≤ M u := hm0
    have hm1' : M u ≤ 1 := hm1
    rw [mul_pow, ← Real.exp_nat_mul]
    rcases hm0'.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp
    · subst t
      have hbare : (P.bareRun (SCProb.wordOfList u)).isSome = true := by
        by_cases hb : (P.bareRun (SCProb.wordOfList u)).isSome
        · exact hb
        · simp [M, SCB26.bareMaskInd, SCProb.liftFn, hb] at hpos
      have hmask : AH.maskBare P n T (SCProb.wordOfList u) ≠ 0 := by
        intro hm
        simp [M, SCB26.bareMaskInd, SCProb.liftFn, hbare, hm] at hpos
      have hQ : Q u ≤ (d : ℝ) ^ 2 * ξ * E u := by
        have h := hB28 η₀ a (SCProb.wordOfList u) hbare hmask
        simpa [Q, E, wordToList_wordOfList] using h
      have hE : 0 ≤ E u := by
        simpa [E] using hE0 (SCProb.wordOfList u) η₀ a
      have hexp : Real.exp ((2 : ℕ) * (4 * Q u + 2 * χ'' * E u)) ≤
          Real.exp (cStar * E u) := by
        apply Real.exp_le_exp.mpr
        have h2 : (8 * ((d : ℝ) ^ 2 * ξ) + 4 * χ'') * E u ≤ cStar * E u :=
          mul_le_mul_of_nonneg_right hconst hE
        have h4 : 4 * Q u ≤ 4 * ((d : ℝ) ^ 2 * ξ * E u) :=
          mul_le_mul_of_nonneg_left hQ (by norm_num)
        push_cast
        nlinarith
      have hmm : M u ^ 2 ≤ M u := by nlinarith
      exact mul_le_mul hmm hexp (Real.exp_pos _).le hm0'
  rw [hA, hB, hfg]
  calc ex (SCProb.unifK d) t [] (fun u => f u * g u) ^ 2
      ≤ ex (SCProb.unifK d) t [] (fun u => f u ^ 2) *
        ex (SCProb.unifK d) t [] (fun u => g u ^ 2) := SCProb.ex_sq_mul_le hκ t [] f g
    _ ≤ 1 * ex (SCProb.unifK d) t [] (fun u => g u ^ 2) :=
      mul_le_mul_of_nonneg_right hf2 (ex_nonneg hκ t [] fun u _ => sq_nonneg (g u))
    _ ≤ ex (SCProb.unifK d) t [] (fun u => M u * Real.exp (cStar * E u)) := by
      rw [one_mul]
      exact hg2

/-- Proof of node `b29_from_b27` (`proof/combination.md:86`). -/
theorem b29_from_b27_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] (μ0 : Measure Hid0) [IsProbabilityMeasure μ0]
    [Fintype A20] (a20Law : A20 → ℝ) (ha0 : ∀ a, 0 ≤ a20Law a) (ha1 : ∑ a, a20Law a = 1)
    (score : Word d t → Hid0 → A20 → ℝ) (hE0 : ∀ w η₀ a, 0 ≤ score w η₀ a)
    (lpred : Hid0 → A20 → List (Letter d) → Fin d → ℂ)
    {cStar C26 ξ χ'' : ℝ} (hC26 : 0 ≤ C26) (hconst : 8 * ((d : ℝ) ^ 2 * ξ) + 4 * χ'' ≤ cStar)
    (hB28 : ∀ η₀ a (w : Word d t), (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      pathSum (fun v _ => Bj (fun _ => True) (lpred η₀ a) v ^ 2) (wordToList w) ≤
        (d : ℝ) ^ 2 * ξ * score w η₀ a)
    (hB26 : B26IntIface P Qd n T μ0 a20Law score cStar C26)
    (hint : Integrable (fun η₀ => ∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) μ0) :
    ∫ η₀, (∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
          2 * χ'' * score w η₀ a))) ∂μ0 ≤
      Real.sqrt (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) := by
  let A : Hid0 → A20 → ℝ := fun η₀ a => AH.bareE P Qd n T t (fun w _ =>
    Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a)) (wordToList w) +
      2 * χ'' * score w η₀ a))
  let B : Hid0 → A20 → ℝ := fun η₀ a =>
    AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))
  have hA0 : ∀ η₀ a, 0 ≤ A η₀ a := fun η₀ a =>
    AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le
  have hmix : ∀ η₀, (∑ a, a20Law a * A η₀ a) ^ 2 ≤ ∑ a, a20Law a * B η₀ a := by
    intro η₀
    exact sum_sq_le_of_atom_sq a20Law (A η₀) (B η₀) ha0 ha1 (hA0 η₀)
      (fun a => bareE_sq_le hd P Qd n T η₀ a score hE0 lpred hconst hB28)
  have hmain : ∫ η₀, (∑ a, a20Law a * A η₀ a) ∂μ0 ≤
      Real.sqrt (∫ η₀, (∑ a, a20Law a * B η₀ a) ∂μ0) := by
    exact integral_le_sqrt_of_sq_le μ0 hint hB26.1
      (fun η₀ => sum_nonneg fun a _ => mul_nonneg (ha0 a) (hA0 η₀ a)) hmix
  exact hmain.trans (Real.sqrt_le_sqrt hB26.2)

end CritFPTAS.SCB25
