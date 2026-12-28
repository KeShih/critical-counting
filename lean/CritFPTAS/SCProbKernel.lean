import CriticalCounting.HardCore.Walk.Entropy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SCPROB vocabulary: finite filtered probability spaces as history trees (kernel model)

Design: `formalization/reports/SCPROB-design.md` §2 (the model) and §5 (the DAG).

All consumers of the probability bundle (MART/AZUMA-W, MAXIMAL, OST-L2; see the design report §6)
work on finite **sequential** probability spaces: a history of letters from a finite alphabet is
extended one letter at a time, and the law of the next letter is given by a kernel depending on the
whole history (slots of the bare walk, route choices, states of a finite Markov chain, independent
marks).  This is the "finite filtered probability space (𝔽_j)" of `G8 S2`, written fibrewise:
conditioning on `𝔽_j` is fixing the history of length `j`.

**Reused (not restated).** The kernel model of the previous project,
`CriticalCounting.HardCore.Walk.Entropy`:
* `IsKernel κ` (nonnegative weights of total mass one, `κ : List α → α → ℝ`);
* `ex κ n w F`, the expectation of `F` after `n` more letters drawn from the history `w`
  (oldest letter first; extension is `w ++ [a]`);
* `ex_congr`, `ex_mono`, `ex_const`, `ex_mul_const`, `ex_sub`, `ex_sum`, `ex_nonneg`, `ex_add`
  (the tower property).

The main-line `CritFPTAS.condE` (uniform letters, `Word d t = Fin t → Letter d`, newest letter first)
is the special case `κ = uniform` after `w ↦ (List.ofFn w).reverse` (`List.reverse_cons`); the
bridge is the separate node `condE_eq_ex` (design report §2 and §12).

## Contents (all definitions sorry-free; all lemmas here are proved)

* `pathSum X w = Σ_{i<|w|} X (w.take i) (w[i])`, `pathProd`, `runMax x m w` (the running maximum
  of `x` over the prefixes of `w` of length `≥ m`, floored at `0`), with their extension equations.
* `ex_le_of_supermart`, `ex_eq_of_mart`: a (super)martingale along all extensions of `w` for `n`
  steps has `ex κ n w Z ≤ Z w` (resp. `=`); `ex_pathSum_centered`.
* `exW`, `ex_eq_sum`: the explicit weights of `ex` on `Fin n → α`; `ex_sq_mul_le` (Cauchy–Schwarz)
  and `ex_rpow_mul_le` (Jensen on a fibre) transferred from finite weighted sums.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr ex_mono ex_const ex_mul_const
  ex_sub ex_sum ex_nonneg ex_add)

variable {α : Type*} [Fintype α]

/-! ## Path functionals (oldest letter first) -/

/-- Auxiliary: the step sum along a **reversed** history. -/
def revSum (X : List α → α → ℝ) : List α → ℝ
  | [] => 0
  | a :: r => revSum X r + X r.reverse a

/-- `pathSum X w = Σ_{i<|w|} X (w.take i) (w[i])`: the sum of the step functional `X` along the
history `w` (`X v a` is the increment when the letter `a` follows the history `v`). -/
def pathSum (X : List α → α → ℝ) (w : List α) : ℝ := revSum X w.reverse

/-- Auxiliary: the step product along a reversed history. -/
def revProd (G : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | a :: r => revProd G r * G r.reverse a

/-- `pathProd G w = ∏_{i<|w|} G (w.take i) (w[i])`. -/
def pathProd (G : List α → α → ℝ) (w : List α) : ℝ := revProd G w.reverse

/-- Auxiliary: running maximum along a reversed history. -/
def revMax (x : List α → ℝ) (m : ℕ) : List α → ℝ
  | [] => if m = 0 then max 0 (x []) else 0
  | a :: r => if m ≤ r.length + 1 then max (revMax x m r) (x (a :: r).reverse) else 0

/-- `runMax x m w = max (0, max {x v : v a prefix of w, m ≤ |v|})`: the running maximum of the
process `x` over the prefixes of `w` of length at least `m`. -/
def runMax (x : List α → ℝ) (m : ℕ) (w : List α) : ℝ := revMax x m w.reverse

variable {X G : List α → α → ℝ} {x : List α → ℝ}

@[simp] theorem pathSum_nil : pathSum X [] = 0 := rfl

@[simp] theorem pathSum_concat (w : List α) (a : α) :
    pathSum X (w ++ [a]) = pathSum X w + X w a := by
  simp [pathSum, revSum]

@[simp] theorem pathProd_nil : pathProd G [] = 1 := rfl

@[simp] theorem pathProd_concat (w : List α) (a : α) :
    pathProd G (w ++ [a]) = pathProd G w * G w a := by
  simp [pathProd, revProd]

theorem pathProd_nonneg (hG : ∀ v a, 0 ≤ G v a) (w : List α) : 0 ≤ pathProd G w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => rw [pathProd_concat]; exact mul_nonneg ih (hG w a)

theorem exp_pathSum (X : List α → α → ℝ) (w : List α) :
    Real.exp (pathSum X w) = pathProd (fun v a => Real.exp (X v a)) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => rw [pathSum_concat, pathProd_concat, Real.exp_add, ih]

theorem runMax_concat {m : ℕ} (w : List α) (a : α) (hm : m ≤ w.length + 1) :
    runMax x m (w ++ [a]) = max (runMax x m w) (x (w ++ [a])) := by
  simp [runMax, revMax, hm]

theorem runMax_of_length_lt {m : ℕ} (w : List α) (h : w.length < m) : runMax x m w = 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [runMax, List.reverse_nil, revMax]
    rw [if_neg (by simp at h; omega)]
  | append_singleton w a _ =>
    simp only [runMax, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, revMax, List.length_reverse]
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [if_neg (by omega)]

theorem runMax_nonneg {m : ℕ} (w : List α) : 0 ≤ runMax x m w := by
  induction w using List.reverseRecOn with
  | nil => simp only [runMax, List.reverse_nil, revMax]; split_ifs <;> simp
  | append_singleton w a ih =>
    simp only [runMax, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, revMax, List.length_reverse] at ih ⊢
    split_ifs
    · exact le_max_of_le_left ih
    · exact le_rfl

/-- At the first admissible length the running maximum is the current value. -/
theorem runMax_eq_self {m : ℕ} (w : List α) (hx : 0 ≤ x w) (h : w.length = m) :
    runMax x m w = x w := by
  rcases w.eq_nil_or_concat with rfl | ⟨w', a, rfl⟩
  · simp only [List.length_nil] at h; subst h
    simp [runMax, revMax, hx]
  · simp only [List.concat_eq_append, List.length_append, List.length_cons,
      List.length_nil] at h hx ⊢
    rw [runMax_concat w' a (by omega), runMax_of_length_lt w' (by omega), max_eq_right hx]

/-- The running maximum dominates every admissible prefix value. -/
theorem le_runMax {m : ℕ} (w u : List α) (hm : m ≤ w.length) :
    x w ≤ runMax x m (w ++ u) := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    rcases w.eq_nil_or_concat with rfl | ⟨w', a, rfl⟩
    · simp only [List.length_nil, Nat.le_zero] at hm; subst hm
      simp [runMax, revMax]
    · simp only [List.concat_eq_append, List.length_append, List.length_cons,
        List.length_nil] at hm ⊢
      rw [runMax_concat w' a (by omega)]; exact le_max_right _ _
  | append_singleton u a ih =>
    rw [← List.append_assoc, runMax_concat _ a (by simp; omega)]
    exact le_max_of_le_left ih

/-! ## Expectation facts in the kernel model -/

variable {κ : List α → α → ℝ}

@[simp] theorem ex_zero' (w : List α) (F : List α → ℝ) : ex κ 0 w F = F w := rfl

theorem ex_succ' (n : ℕ) (w : List α) (F : List α → ℝ) :
    ex κ (n + 1) w F = ∑ a, κ w a * ex κ n (w ++ [a]) F := rfl

theorem ex_add_fun (n : ℕ) (w : List α) (F F' : List α → ℝ) :
    ex κ n w (fun v => F v + F' v) = ex κ n w F + ex κ n w F' := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [ex_succ', ih, mul_add, sum_add_distrib]

/-- **Supermartingale bound from any prefix.** If `Z` is a supermartingale along every extension
of `w` during the next `n` steps, then `E[Z(P_{|w|+n}) | P_{|w|} = w] ≤ Z w`. -/
theorem ex_le_of_supermart (hκ : IsKernel κ) (Z : List α → ℝ) (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)) :
    ex κ n w Z ≤ Z w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ex_succ']
    calc ∑ a, κ w a * ex κ n (w ++ [a]) Z ≤ ∑ a, κ w a * Z (w ++ [a]) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hκ.nonneg w a)
          refine ih (w ++ [a]) fun u hu => ?_
          have := hZ (a :: u) (by simp; omega)
          simpa [List.append_assoc] using this
      _ ≤ Z w := by simpa using hZ [] (by simp)

/-- **Martingale identity from any prefix.** -/
theorem ex_eq_of_mart (Z : List α → ℝ) (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) = Z (w ++ u)) :
    ex κ n w Z = Z w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [ex_succ']
    calc ∑ a, κ w a * ex κ n (w ++ [a]) Z = ∑ a, κ w a * Z (w ++ [a]) := by
          refine sum_congr rfl fun a _ => ?_
          rw [ih (w ++ [a]) fun u hu => by
            have := hZ (a :: u) (by simp; omega)
            simpa [List.append_assoc] using this]
      _ = Z w := by simpa using hZ [] (by simp)

/-- Sums of centered increments are martingales: `E[Σ X | P = w] = Σ X (w)`. -/
theorem ex_pathSum_centered (hκ : IsKernel κ) (X : List α → α → ℝ) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * X (w ++ u) a = 0) :
    ex κ n w (pathSum X) = pathSum X w := by
  refine ex_eq_of_mart _ n w fun u hu => ?_
  simp only [pathSum_concat, mul_add, sum_add_distrib, ← sum_mul, hκ.sum_one, one_mul,
    hcent u hu, add_zero]

/-! ## Explicit weights and transferred inequalities -/

/-- The weight of the continuation `u` (first new letter `u 0`) from the history `w`. -/
def exW (κ : List α → α → ℝ) : (n : ℕ) → List α → (Fin n → α) → ℝ
  | 0, _, _ => 1
  | n + 1, w, u => κ w (u 0) * exW κ n (w ++ [u 0]) (Fin.tail u)

theorem exW_nonneg (hκ : IsKernel κ) (n : ℕ) (w : List α) (u : Fin n → α) : 0 ≤ exW κ n w u := by
  induction n generalizing w with
  | zero => simp [exW]
  | succ n ih => exact mul_nonneg (hκ.nonneg _ _) (ih _ _)

/-- `ex` as an explicit finite weighted sum over the continuations. -/
theorem ex_eq_sum (n : ℕ) (w : List α) (F : List α → ℝ) :
    ex κ n w F = ∑ u : Fin n → α, exW κ n w u * F (w ++ List.ofFn u) := by
  induction n generalizing w with
  | zero => simp [exW]
  | succ n ih =>
    rw [ex_succ']
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp [Fin.consEquiv, exW, List.ofFn_succ, mul_assoc]

theorem sum_exW (hκ : IsKernel κ) (n : ℕ) (w : List α) : ∑ u : Fin n → α, exW κ n w u = 1 := by
  have := ex_eq_sum (κ := κ) n w (fun _ => 1)
  rw [ex_const hκ] at this
  simpa using this.symm

/-- **Cauchy–Schwarz** for `ex`. -/
theorem ex_sq_mul_le (hκ : IsKernel κ) (n : ℕ) (w : List α) (f g : List α → ℝ) :
    ex κ n w (fun v => f v * g v) ^ 2 ≤ ex κ n w (fun v => f v ^ 2) * ex κ n w (fun v => g v ^ 2) := by
  simp only [ex_eq_sum]
  have hW := exW_nonneg hκ n w
  set F : (Fin n → α) → ℝ := fun u => Real.sqrt (exW κ n w u) * f (w ++ List.ofFn u) with hF
  set G : (Fin n → α) → ℝ := fun u => Real.sqrt (exW κ n w u) * g (w ++ List.ofFn u) with hG
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → α)) F G
  have e1 : ∑ u, exW κ n w u * (f (w ++ List.ofFn u) * g (w ++ List.ofFn u)) =
      ∑ u, F u * G u := sum_congr rfl fun u _ => by
    simp only [hF, hG]
    have := Real.mul_self_sqrt (hW u)
    calc exW κ n w u * (f (w ++ List.ofFn u) * g (w ++ List.ofFn u))
        = (Real.sqrt (exW κ n w u) * Real.sqrt (exW κ n w u)) *
            (f (w ++ List.ofFn u) * g (w ++ List.ofFn u)) := by rw [this]
      _ = _ := by ring
  have e2 : ∑ u, exW κ n w u * f (w ++ List.ofFn u) ^ 2 = ∑ u, F u ^ 2 :=
    sum_congr rfl fun u _ => by simp only [hF]; rw [mul_pow, Real.sq_sqrt (hW u)]
  have e3 : ∑ u, exW κ n w u * g (w ++ List.ofFn u) ^ 2 = ∑ u, G u ^ 2 :=
    sum_congr rfl fun u _ => by simp only [hG]; rw [mul_pow, Real.sq_sqrt (hW u)]
  rw [e1, e2, e3]; exact h

/-- **Jensen on a fibre** for `ex`: `(E[f g])^s ≤ (E g)^{s-1} E[f^s g]` for `f, g ≥ 0`, `s ≥ 1`. -/
theorem ex_rpow_mul_le (hκ : IsKernel κ) (n : ℕ) (w : List α) (f g : List α → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) {s : ℝ} (hs : 1 ≤ s) :
    ex κ n w (fun v => f v * g v) ^ s ≤
      ex κ n w g ^ (s - 1) * ex κ n w (fun v => f v ^ s * g v) := by
  simp only [ex_eq_sum]
  have hW := exW_nonneg hκ n w
  set m : (Fin n → α) → ℝ := fun u => exW κ n w u * g (w ++ List.ofFn u) with hm_def
  have hm : ∀ u, 0 ≤ m u := fun u => mul_nonneg (hW u) (hg _)
  set M := ∑ u, m u with hM
  have hM0 : 0 ≤ M := sum_nonneg fun u _ => hm u
  have e1 : ∑ u, exW κ n w u * (f (w ++ List.ofFn u) * g (w ++ List.ofFn u)) =
      ∑ u, m u * f (w ++ List.ofFn u) := sum_congr rfl fun u _ => by simp only [hm_def]; ring
  have e2 : ∑ u, exW κ n w u * (f (w ++ List.ofFn u) ^ s * g (w ++ List.ofFn u)) =
      ∑ u, m u * f (w ++ List.ofFn u) ^ s := sum_congr rfl fun u _ => by simp only [hm_def]; ring
  rw [e1, e2]
  rcases hM0.eq_or_lt with hM0' | hMpos
  · have hz : ∀ u, m u = 0 := fun u =>
      (sum_eq_zero_iff_of_nonneg fun u _ => hm u).1 hM0'.symm u (mem_univ u)
    simp only [hz, zero_mul, sum_const_zero]
    rw [Real.zero_rpow (by linarith)]
    exact mul_nonneg (Real.rpow_nonneg hM0 _) le_rfl
  · have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Fin n → α))
      (fun u => m u / M) (fun u => f (w ++ List.ofFn u))
      (fun u _ => div_nonneg (hm u) hM0) (by rw [← sum_div, div_self hMpos.ne'])
      (fun u _ => hf _) hs
    have h1 : ∑ u, m u / M * f (w ++ List.ofFn u) = (∑ u, m u * f (w ++ List.ofFn u)) / M := by
      rw [sum_div]; exact sum_congr rfl fun u _ => by ring
    have h2 : ∑ u, m u / M * f (w ++ List.ofFn u) ^ s =
        (∑ u, m u * f (w ++ List.ofFn u) ^ s) / M := by
      rw [sum_div]; exact sum_congr rfl fun u _ => by ring
    rw [h1, h2, Real.div_rpow (sum_nonneg fun u _ => mul_nonneg (hm u) (hf _)) hM0,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hMpos s) hMpos] at hJ
    have hMs : M ^ s = M ^ (s - 1) * M := by
      rw [← Real.rpow_add_one hMpos.ne']; ring_nf
    rw [hMs] at hJ
    have hMs1 : 0 < M ^ (s - 1) := Real.rpow_pos_of_pos hMpos _
    nlinarith [hJ]

end CritFPTAS.SCProb
