import CriticalCounting.Walks.Prop31.Lift.PerturbM
import CriticalCounting.Walks.Prop31.Lift.Shift
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Walks Prop 3.1, lane L6: lifted masks (eq:J) (blueprint B2 S6.8)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 491–495):

> Write `s̄ = Σ_j 𝔼 A_j` and `J_z = 1_{z ∈ U}`. An addition difference of `J_z` vanishes unless
> every added word covers `z`, and has modulus at most one. Independence gives
> `b_k² ≤ c_k² s̄(z)^k/k!` for this single multiplier, hence `‖J̃_z − J_z‖ ≲ α √(s̄(z))`.  (eq:J)

Blueprint B2 S6.8 (EXPANDED), with R-B2 (S6.8 MINOR: the bound is stated with the coverage mass,
`p_z = Σ_j ℙ[z ∈ D_j] ≤ s̄(z)`; the user supplies any upper bound `P ≥ p_z`).

## Contents

* `mask Dw D z a = 1[z ∈ D ∪ U(a)]` (`D = ∅` is the paper's `J_z`).
* `cover`: all words of `a` cover `z`; `norm_mdiff_mask_sq_le`: `|∂_e J(∅)|² ≤ 1[every word of e
  covers z]` for `e ≠ ∅` (an addition difference vanishes unless every added word covers `z`, and
  has modulus at most one).
* `sum_cover_le`: `Σ_{|e| = k} π(e) 1[every word of e covers z] ≤ p^k/k!` (independence; induction
  with the count `sum_add_word`).
* **`mask_perturb`** (eq:J): for both signs,
  `‖(J̃_z − J_z) u‖² ≤ (e^{α√P} − 1)² ‖u‖²` on `ℋ_s`, whenever `Σ_j Σ_ω ρ_j(ω) 1[z ∈ D_j(ω)] ≤ P`;
  `mask_perturb_lin`: `≤ ((e − 1) α √P)² ‖u‖²` if `α √P ≤ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {V : Type*} [DecidableEq V]

/-- The vacancy-set indicator `E ↦ 1[z ∈ E]`. -/
def ind1 (z : V) : Finset V → ℂ := fun E => if z ∈ E then 1 else 0

/-- The mask `J_z(a) = 1[z ∈ D ∪ U(a)]` (B2 O12; the paper's `J_z` is `D = ∅`). -/
def mask (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) : Asg Ω → ℂ :=
  priorFn Dw (ind1 z) D

/-- Every word of `a` covers `z`. -/
def cover (Dw : ∀ j, Ω j → Finset V) (z : V) (a : Asg Ω) : ℝ :=
  if ∀ j ω, a j = some ω → z ∈ Dw j ω then 1 else 0

lemma cover_nonneg (Dw : ∀ j, Ω j → Finset V) (z : V) (a : Asg Ω) : 0 ≤ cover Dw z a := by
  unfold cover; split_ifs <;> norm_num

lemma cover_update (Dw : ∀ j, Ω j → Finset V) (z : V) {a : Asg Ω} {j : ι} (ha : a j = none)
    (ω : Ω j) : cover Dw z (update a j (some ω)) = cover Dw z a * (if z ∈ Dw j ω then 1 else 0) := by
  unfold cover
  by_cases hz : z ∈ Dw j ω
  · rw [if_pos hz, mul_one]
    congr 1
    apply propext
    constructor
    · intro h i ω' hi
      by_cases hij : i = j
      · subst hij; rw [ha] at hi; cases hi
      · exact h i ω' (by rw [update_of_ne hij]; exact hi)
    · intro h i ω' hi
      by_cases hij : i = j
      · subst hij; rw [update_self] at hi; cases hi; exact hz
      · rw [update_of_ne hij] at hi; exact h i ω' hi
  · rw [if_neg hz, mul_zero, if_neg]
    intro h; exact hz (h j ω (by rw [update_self]))

/-- **An addition difference of `J_z` vanishes unless every added word covers `z`, and has
modulus at most one** (for `e ≠ ∅`). -/
theorem norm_mdiff_mask_sq_le (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) {e : Asg Ω}
    (he : e ≠ emp) : ‖mdiff (mask Dw D z) emp e‖ ^ 2 ≤ cover Dw z e := by
  by_cases hc : ∀ j ω, e j = some ω → z ∈ Dw j ω
  · rw [cover, if_pos hc]
    -- all words cover: `J(c) = 1[z ∈ D ∨ c ≠ ∅]`
    have hJ : ∀ c ∈ subs e, mask Dw D z c = if z ∈ D ∨ c ≠ emp then 1 else 0 := by
      intro c hcs
      simp only [mask, priorFn, ind1, mem_union]
      congr 1
      apply propext
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right; rintro rfl; simp at h
      · rintro (h | h)
        · exact Or.inl h
        · right
          have : ∃ j, c j ≠ none := by
            by_contra hn; push Not at hn; exact h (funext hn)
          obtain ⟨j, hj⟩ := this
          obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.mp hj
          have hω' : e j = some ω := by
            rcases (mem_subs.mp hcs) j with h' | h'
            · exact absurd h' hj
            · rw [← h', hω]
          simp only [U, mem_biUnion, mem_univ, true_and]
          exact ⟨j, by rw [hω]; exact hc j ω hω'⟩
    have hsum : mdiff (mask Dw D z) emp e
        = ∑ c ∈ ivl emp e, (-1 : ℂ) ^ (sz e + sz c) * (if z ∈ D ∨ c ≠ emp then 1 else 0) := by
      rw [mdiff]
      refine sum_congr rfl fun c hc' => ?_
      rw [hJ c (by rw [← ivl_emp]; exact hc')]
    have h0 := sum_ivl_sign' (emp_sub e)
    by_cases hD : z ∈ D
    · rw [hsum]
      simp only [hD, true_or, if_true, mul_one]
      rw [h0, if_neg (Ne.symm he)]; simp
    · rw [hsum]
      simp only [hD, false_or, ne_eq, ite_not, mul_ite, mul_zero, mul_one]
      rw [sum_ite, sum_const_zero, zero_add]
      have : ∑ c ∈ (ivl emp e).filter (fun c => ¬ c = emp), (-1 : ℂ) ^ (sz e + sz c)
          = ∑ c ∈ ivl emp e, (-1 : ℂ) ^ (sz e + sz c) - (-1 : ℂ) ^ (sz e + sz (emp : Asg Ω)) := by
        rw [← sum_filter_add_sum_filter_not (ivl emp e) (fun c => c = emp)]
        have : (ivl emp e).filter (fun c => c = emp) = {emp} := by
          ext c; simp only [mem_filter, mem_ivl, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨⟨sub_refl _, emp_sub e⟩, rfl⟩
        rw [this, sum_singleton]; ring
      rw [this, h0, if_neg (Ne.symm he), zero_sub, norm_neg, norm_pow, norm_neg, norm_one, one_pow,
        one_pow]
  · rw [cover, if_neg hc]
    push Not at hc
    obtain ⟨j, ω, hjω, hz⟩ := hc
    -- the word `j` does not cover `z`: the difference vanishes
    set e' := update e j none
    have he' : e' j = none := by simp [e']
    have hee : update e' j (some ω) = e := by
      simp only [e', update_idem]; rw [← hjω, update_eq_self]
    have : mdiff (mask Dw D z) emp e = 0 := by
      rw [mdiff, ivl_emp, ← hee, sum_subs_update he', sz_update_some he', ← sum_add_distrib]
      refine sum_eq_zero fun c hc' => ?_
      have hcj := sub_none_of_sub he' (mem_subs.mp hc')
      rw [sz_update_some hcj]
      have hm : mask Dw D z (update c j (some ω)) = mask Dw D z c := by
        simp only [mask, priorFn, ind1, U_update_some Dw hcj, mem_union]
        congr 1; apply propext; tauto
      rw [hm, show sz e' + 1 + (sz c + 1) = sz e' + 1 + sz c + 1 by ring, pow_succ]; ring
    rw [this, norm_zero]; norm_num

/-- **Independence**: `Σ_{|e| = k} π(e) 1[every word of e covers z] ≤ p^k / k!`. -/
theorem sum_cover_le (ρ : ∀ j, Ω j → ℝ) (hρ : ∀ j ω, 0 ≤ ρ j ω) (Dw : ∀ j, Ω j → Finset V)
    (z : V) {P : ℝ} (hP : ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ P) :
    ∀ k : ℕ, ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k), wt ρ e * cover Dw z e
      ≤ P ^ k / k.factorial := by
  have hwt : ∀ a : Asg Ω, 0 ≤ wt ρ a := fun a => prod_nonneg fun j _ => by
    cases h : a j with
    | none => simp [optW]
    | some ω => simpa [optW] using hρ j ω
  have hP0 : 0 ≤ P := le_trans (sum_nonneg fun j _ => sum_nonneg fun ω _ =>
    mul_nonneg (hρ j ω) (by split_ifs <;> norm_num)) hP
  intro k
  induction k with
  | zero =>
    have : univ.filter (fun e : Asg Ω => sz e = 0) = {emp} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; exact (eq_of_sub_of_sz (emp_sub e) (by simp [h])).symm
      · rintro rfl; simp
    rw [this, sum_singleton, wt_emp]
    simp [cover, emp]
  | succ k ih =>
    have hcount := sum_add_word ρ (k + 1) (cover Dw z)
    have hle : ∑ j, ∑ ω, ρ j ω * ∑ a ∈ univ.filter (fun a : Asg Ω => sz a + 1 = k + 1 ∧ a j = none),
        wt ρ a * cover Dw z (update a j (some ω))
        ≤ P * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k), wt ρ e * cover Dw z e := by
      calc _ ≤ ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) *
            ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k), wt ρ e * cover Dw z e := by
            refine sum_le_sum fun j _ => sum_le_sum fun ω _ => ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hρ j ω)
            rw [mul_sum]
            refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_))
              (sum_le_sum_of_subset_of_nonneg (fun a ha => by
                simp only [mem_filter, mem_univ, true_and] at ha ⊢; omega) fun e _ _ =>
                mul_nonneg (by split_ifs <;> norm_num)
                  (mul_nonneg (hwt e) (cover_nonneg Dw z e)))
            simp only [mem_filter, mem_univ, true_and] at ha
            rw [cover_update Dw z ha.2]; ring
        _ ≤ P * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k), wt ρ e * cover Dw z e := by
            simp only [← sum_mul]
            exact mul_le_mul_of_nonneg_right hP
              (sum_nonneg fun e _ => mul_nonneg (hwt e) (cover_nonneg Dw z e))
    rw [hcount] at hle
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h2 := mul_le_mul_of_nonneg_left ih hP0
    have h3 := hle.trans h2
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, le_div_iff₀ (by positivity)]
    push_cast at h3 ⊢
    calc (∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k + 1), wt ρ e * cover Dw z e)
          * (((k : ℝ) + 1) * k.factorial)
        = (((k : ℝ) + 1) * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k + 1),
            wt ρ e * cover Dw z e) * k.factorial := by ring
      _ ≤ (P * (P ^ k / k.factorial)) * k.factorial := mul_le_mul_of_nonneg_right h3 hf.le
      _ = P ^ k * P := by field_simp

/-- `Σ_{k=1}^s x^k/k! ≤ e^x − 1` for `x ≥ 0`. -/
lemma sum_Icc_pow_div_le {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    ∑ k ∈ Icc 1 s, x ^ k / k.factorial ≤ Real.exp x - 1 := by
  have e : Icc 1 s = (range (s + 1)).erase 0 := by
    ext k; simp only [mem_Icc, mem_erase, mem_range]; omega
  rw [e, sum_erase_eq_sub (mem_range.mpr (by omega))]
  have := Real.sum_le_exp_of_nonneg hx (s + 1)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

/-- **(eq:J)**: `‖(J̃_z − J_z) u‖² ≤ (e^{α√P} − 1)² ‖u‖²` on `ℋ_s`, both signs, whenever the
coverage mass `Σ_j ℙ[z ∈ D_j]` is at most `P`. -/
theorem mask_perturb {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ)
    (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) {P : ℝ}
    (hP : ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ P) (σ : Sgn) (u : Asg Ω → ℂ) :
    nrm2 ρ s (fun a => lift ρ α s σ (mask Dw D z) u a - mulF (mask Dw D z) u a)
      ≤ (Real.exp (α * √P) - 1) ^ 2 * nrm2 ρ s u := by
  have hP0 : 0 ≤ P := le_trans (sum_nonneg fun j _ => sum_nonneg fun ω _ =>
    mul_nonneg (hρ j ω).le (by split_ifs <;> norm_num)) hP
  have hx : 0 ≤ α * √P := mul_nonneg hα.le (Real.sqrt_nonneg _)
  set bk : ℕ → ℝ := fun k => (α * √P) ^ k / k.factorial
  have hb : ∀ k, 0 ≤ bk k := fun k => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  have H : DiagH ρ α s ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => mask Dw D z) bk := by
    intro a ha k hk1 hks
    rw [sum_singleton, one_mul]
    have h1 := sum_sups_priorFn_le ρ hρ Dw (ind1 z) D a k
    have h2 : ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
        wt ρ e * ‖mdiff (priorFn Dw (ind1 z) (D ∪ U Dw a)) emp e‖ ^ 2 ≤ P ^ k / k.factorial := by
      refine le_trans (sum_le_sum fun e he => ?_) (sum_cover_le ρ (fun j ω => (hρ j ω).le) Dw z hP k)
      refine mul_le_mul_of_nonneg_left ?_ (wt_pos hρ e).le
      have hne : e ≠ emp := by
        rintro rfl; simp only [mem_filter, mem_univ, true_and, sz_emp] at he; omega
      exact norm_mdiff_mask_sq_le Dw (D ∪ U Dw a) z hne
    calc cK α k ^ 2 * ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
          wt ρ a' * ‖mdiff (mask Dw D z) a a'‖ ^ 2
        ≤ cK α k ^ 2 * (wt ρ a * (P ^ k / k.factorial)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (wt_pos hρ a).le))
            (sq_nonneg _)
      _ = bk k ^ 2 * wt ρ a := by
          have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
          have e1 : bk k ^ 2 = α ^ (2 * k) * P ^ k / (k.factorial : ℝ) ^ 2 := by
            simp only [bk]
            rw [div_pow, ← pow_mul, mul_pow, pow_mul' (√P), Real.sq_sqrt hP0, mul_comm k 2]
          rw [e1, cK_sq]
          field_simp
  have h := diag_perturb hρ hα {()} (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun _ => mask Dw D z) bk hb H σ u
  rw [sum_singleton, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (nrm2_nonneg hρ s u))
  exact pow_le_pow_left₀ (sum_nonneg fun k _ => hb k) (sum_Icc_pow_div_le hx s) 2

/-- **(eq:J), linear form**: if `α √P ≤ 1` then `‖(J̃_z − J_z) u‖ ≤ (e − 1) α √P ‖u‖`. -/
theorem mask_perturb_lin {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    (s : ℕ) (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) {P : ℝ}
    (hP : ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ P) (hαP : α * √P ≤ 1) (σ : Sgn)
    (u : Asg Ω → ℂ) :
    nrm2 ρ s (fun a => lift ρ α s σ (mask Dw D z) u a - mulF (mask Dw D z) u a)
      ≤ ((Real.exp 1 - 1) * (α * √P)) ^ 2 * nrm2 ρ s u := by
  refine (mask_perturb hρ hα s Dw D z hP σ u).trans
    (mul_le_mul_of_nonneg_right ?_ (nrm2_nonneg hρ s u))
  have hx : 0 ≤ α * √P := mul_nonneg hα.le (Real.sqrt_nonneg _)
  have h1 : 0 ≤ Real.exp (α * √P) - 1 := by linarith [Real.add_one_le_exp (α * √P)]
  refine pow_le_pow_left₀ h1 ?_ 2
  -- convexity of `exp` on `[0, 1]`
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr hαP) hx
    (by ring : (1 - α * √P) + α * √P = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at this
  linarith
