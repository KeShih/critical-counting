import CriticalCounting.HardCore.Product.Composite

/-!
# The step inputs are satisfiable (exact-information instance)

A conditional theorem is vacuous if its hypotheses are contradictory.  This file checks that the
structure `StepInputs` of `Composite.lean` (the hypotheses of `nonlin_step` / `nonlin_of_inputs`)
is inhabited, with `δ = δ' = εG = 0`, by the *exact-information* choice:

* point-indicator tests `φ_a = 1_{a}` at both times (so every function is a combination),
* `ν = μ` (exact Gram matching), the exact pushforward `μ'` (hypothesis `push`),
* exact projections: `p = F(y)` (`y = Y ∘ pull`), `g = Y`, `v_i(z) = R_i(z, y)`, fine = coarse,

whenever the true angle satisfies the recursion `Y = F(y)` on the support of `μ` (as the true
angle does on live records, `trueGibbs` in `Main.lean`).  It is only a consistency check: it uses
`|Ω|` tests and no projection.

* `exactInputs`: the instance; `kappaStep_exact`: its `κ` is `0`.
* `exact_nonlin`: `nonlin_step` applied to it (the empirical identity holds exactly).
* `stepInputs_nonempty`: a concrete two-record example with live slots (`false ↦ true` through every slot,
  `true` has only failed slots), where `push` and the recursion are checked, so
  `StepInputs` is nonempty with a nonzero live law, live pulls, and `κ = 0`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Product

open Complex Finset Set CriticalCounting.Nonlinear

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Point-indicator tests `φ_a(ω) = 1_{a = ω}`. -/
def ptTest (a ω : Ω) : ℝ := if a = ω then 1 else 0

omit [Fintype Ω] in
lemma abs_ptTest_le (a ω : Ω) : |ptTest a ω| ≤ 1 := by
  unfold ptTest; split_ifs <;> simp

lemma fit_ptTest (c : Ω → ℝ) (ω : Ω) : fit ptTest c ω = c ω := by
  simp [fit, ptTest]

lemma cfit_ptTest (c : Ω → ℂ) (ω : Ω) : cfit ptTest c ω = c ω := by
  unfold cfit ptTest
  rw [Finset.sum_eq_single ω (fun b _ hb => by rw [if_neg hb]; simp)
    (fun h => absurd (Finset.mem_univ ω) h)]
  simp

omit [DecidableEq Ω] in
lemma wnorm_eq_zero_of_support {μ : Ω → ℝ} {f : Ω → ℝ} (h : ∀ ω, μ ω ≠ 0 → f ω = 0) :
    wnorm μ f = 0 := by
  have hs : ∑ ω, μ ω * f ω ^ 2 = 0 := Finset.sum_eq_zero fun ω _ => by
    by_cases hω : μ ω = 0
    · rw [hω, zero_mul]
    · rw [h ω hω]; ring
  unfold wnorm
  rw [hs, Real.sqrt_zero]

/-- The coefficient bound of the exact instance: `|Ω| ((8d)^d + 2) + 1`. -/
def exactB (d : ℕ) (Ω : Type*) [Fintype Ω] : ℝ := Fintype.card Ω * ((8 * (d : ℝ)) ^ d + 2) + 1

omit [DecidableEq Ω] in
lemma sum_abs_le_exactB {d : ℕ} (c : Ω → ℝ) (hc : ∀ ω, |c ω| ≤ 2) :
    ∑ ω, |c ω| ≤ exactB d Ω := by
  have h1 : ∑ ω, |c ω| ≤ ∑ _ω : Ω, (2 : ℝ) := Finset.sum_le_sum fun ω _ => hc ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ Fintype.card Ω * (8 * (d : ℝ)) ^ d := by positivity
  unfold exactB
  nlinarith

omit [DecidableEq Ω] in
lemma one_le_exactB (d : ℕ) : 1 ≤ exactB d Ω := by
  unfold exactB
  have : (0 : ℝ) ≤ Fintype.card Ω * ((8 * (d : ℝ)) ^ d + 2) := by positivity
  linarith

/-- **The exact-information step inputs** (`δ = δ' = εG = 0`, `ν = μ`, point indicators). -/
def exactInputs {d : ℕ} (hd : 2 ≤ d) (μ μ' : Ω → ℝ) (pull : Ω → Fin d → Option Ω)
    (push : ∀ f : Ω → ℝ, pullSq μ pull f = wnorm μ' f ^ 2)
    (Y : Ω → ℝ) (hY : ∀ ω, Y ω ∈ Icc (0 : ℝ) 2)
    (hrec : ∀ ω, μ ω ≠ 0 → Y ω = angF (lamC d) (childAng pull Y ω)) :
    StepInputs d μ μ' μ pull ptTest ptTest (fun a => angF (lamC d) (childAng pull Y a)) Y
      0 0 (exactB d Ω) (exactB d Ω) 0 (∑ ω, μ ω) (∑ ω, μ ω) where
  Y := Y
  Y_mem := hY
  push := push
  test_cur := abs_ptTest_le
  test_next := abs_ptTest_le
  cs := sAng Y
  cs' := sAng Y
  cv := fun i x a => exactReadout (childAng pull Y) i x a
  cwY := fun a => angF (lamC d) (childAng pull Y a)
  cws := sAng Y
  cwY' := Y
  cws' := sAng Y
  forecast_p := by
    rw [wnorm_eq_zero_of_support fun ω hω => by rw [fit_ptTest, hrec ω hω, sub_self]]
  forecast_s := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  forecast_g := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  forecast_s' := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  forecast_v := fun x _ i _ => by
    simp [cfit_ptTest, l2]
  fine_Y := by
    rw [wnorm_eq_zero_of_support fun ω hω => by rw [fit_ptTest, hrec ω hω, sub_self]]
  fine_s := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  fine_Y' := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  fine_s' := by
    rw [wnorm_eq_zero_of_support fun ω _ => by rw [fit_ptTest, sub_self]]
  coeff_p := sum_abs_le_exactB _ fun ω =>
    abs_le_two_of_mem ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩
  coeff_g := sum_abs_le_exactB _ fun ω => abs_le_two_of_mem (hY ω)
  coeff_s := sum_abs_le_exactB _ fun ω => (abs_sAng_le Y ω).trans (by norm_num)
  coeff_s' := sum_abs_le_exactB _ fun ω => (abs_sAng_le Y ω).trans (by norm_num)
  coeff_v := fun x hx i _ => by
    have h1 : cl1 (fun a => exactReadout (childAng pull Y) i x a)
        ≤ ∑ _a : Ω, (8 * (d : ℝ)) ^ d := Finset.sum_le_sum fun a _ =>
      norm_exactReadout_le hd _ (fun ω j => pullFn_mem pull hY j ω) hx i a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
    unfold exactB
    nlinarith
  one_le_B := one_le_exactB d
  coeff_wY := sum_abs_le_exactB _ fun ω =>
    abs_le_two_of_mem ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩
  coeff_ws := sum_abs_le_exactB _ fun ω => (abs_sAng_le Y ω).trans (by norm_num)
  coeff_wY' := sum_abs_le_exactB _ fun ω => abs_le_two_of_mem (hY ω)
  coeff_ws' := sum_abs_le_exactB _ fun ω => (abs_sAng_le Y ω).trans (by norm_num)
  mass_ν := le_rfl
  mass_μ := le_rfl
  gram_list := fun A A' => by rw [sub_self, abs_zero]
  cont_v := fun a => by
    have e : (fun x => exactReadout (childAng pull Y) 0 x a)
        = fun x => readout x (childAng pull Y a) := by
      funext x; exact exactReadout_zero _ x a
    rw [e]
    exact continuousOn_readout hd _ fun j => pullFn_mem pull hY j a
  lin_p := fun a => by
    have e : (fun x => angFc (lamC d) x * exactReadout (childAng pull Y) 0 x a)
        = fun x => angFc (lamC d) x * ∏ j, (x j - (childAng pull Y a j : ℂ))⁻¹ := by
      funext x; rw [exactReadout_zero]; rfl
    rw [e, angF_eq_iterRect hd (childAng pull Y a) fun j => pullFn_mem pull hY j a]

/-- The `κ` of the exact instance vanishes. -/
theorem kappaStep_exact (d : ℕ) (m M B B' : ℝ) : kappaStep d m M 0 0 B B' 0 = 0 := by
  simp [kappaStep, slotErr, clipBound]

/-- `nonlin_step` on the exact instance: the empirical nonlinear identity holds exactly. -/
theorem exact_nonlin {d : ℕ} (hd : 2 ≤ d) (μ μ' : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (pull : Ω → Fin d → Option Ω) (push : ∀ f : Ω → ℝ, pullSq μ pull f = wnorm μ' f ^ 2)
    (Y : Ω → ℝ) (hY : ∀ ω, Y ω ∈ Icc (0 : ℝ) 2)
    (hrec : ∀ ω, μ ω ≠ 0 → Y ω = angF (lamC d) (childAng pull Y ω)) :
    wnorm μ (fun ω => response d pull (fit ptTest Y) ω
      - fit ptTest (fun a => angF (lamC d) (childAng pull Y a)) ω) ≤ 0 := by
  have h := (exactInputs hd μ μ' pull push Y hY hrec).nonlin_step hd hμ hμ
  rwa [kappaStep_exact] at h

/-! ### A concrete instance with live slots -/

/-- Two records: `false` (time `t`) pulls to `true` (time `t + 1`) through every slot; `true` has
only failed slots. -/
def boolPull (d : ℕ) : Bool → Fin d → Option Bool
  | false, _ => some true
  | true, _ => none

/-- The live law at time `t` (mass one on `false`) and at time `t + 1` (mass one on `true`). -/
def boolMu : Bool → ℝ := fun b => if b then 0 else 1

def boolMu' : Bool → ℝ := fun b => if b then 1 else 0

/-- The true angles: `Y(true) = F(0)`, `Y(false) = F(Y(true), …, Y(true))`. -/
def boolY (d : ℕ) : Bool → ℝ := fun b =>
  if b then angF (lamC d) (fun _ : Fin d => (0 : ℝ))
  else angF (lamC d) (fun _ : Fin d => angF (lamC d) (fun _ : Fin d => (0 : ℝ)))

lemma boolPush {d : ℕ} (hd : 0 < d) (f : Bool → ℝ) :
    pullSq boolMu (boolPull d) f = wnorm boolMu' f ^ 2 := by
  have h0 : ∀ ω, 0 ≤ boolMu ω := fun ω => by unfold boolMu; split_ifs <;> norm_num
  have h0' : ∀ ω, 0 ≤ boolMu' ω := fun ω => by unfold boolMu'; split_ifs <;> norm_num
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold pullSq
  simp only [wnorm_sq h0, wnorm_sq h0', Fintype.sum_bool, boolMu, boolMu', if_true,
    Bool.false_eq_true, if_false, zero_mul, one_mul, add_zero, zero_add, pullFn, boolPull]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma boolY_mem {d : ℕ} (hd : 2 ≤ d) (b : Bool) : boolY d b ∈ Icc (0 : ℝ) 2 := by
  unfold boolY
  split_ifs
  · exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩
  · exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩

lemma boolRec {d : ℕ} (b : Bool) (hb : boolMu b ≠ 0) :
    boolY d b = angF (lamC d) (childAng (boolPull d) (boolY d) b) := by
  cases b
  · rfl
  · simp [boolMu] at hb

/-- **Non-vacuity**: `StepInputs` is inhabited with a nonzero live law and live pulls, with
`δ = δ' = εG = 0` and `κ = 0`. -/
theorem stepInputs_nonempty {d : ℕ} (hd : 2 ≤ d) :
    Nonempty (StepInputs d boolMu boolMu' boolMu (boolPull d) ptTest ptTest
      (fun a => angF (lamC d) (childAng (boolPull d) (boolY d) a)) (boolY d)
      0 0 (exactB d Bool) (exactB d Bool) 0 (∑ ω, boolMu ω) (∑ ω, boolMu ω)) ∧
    (∑ ω, boolMu ω) = 1 ∧ kappaStep d 1 1 0 0 (exactB d Bool) (exactB d Bool) 0 = 0 :=
  ⟨⟨exactInputs hd boolMu boolMu' (boolPull d) (boolPush (by omega)) (boolY d) (boolY_mem hd)
    boolRec⟩, by simp [boolMu], kappaStep_exact _ _ _ _ _⟩

end CriticalCounting.Product
