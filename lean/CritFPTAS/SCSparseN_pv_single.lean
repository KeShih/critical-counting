import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_a7_unus
import CritFPTAS.SCArmsN_a5_forest
import CritFPTAS.SCArmsN_a5_sq
import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCGenAPI
import CritFPTAS.SCAngSSM
import CritFPTAS.PoweredContraction
import CritFPTAS.SCClkRowsDefs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SPARSE-CORE sub-node [PV-SINGLE] `pv_single`

Proves `PVSingleStmt d` (`SCSparseDefsPlan.lean:158`; `proof/sparse.md` §5, `proof/chain.md` (R1))
from `S8Stmt d` and `S7Stmt d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Section 1: Elementary real, complex, and (S10) inequalities -/

section elem

private lemma pv_single_two_sq_unit {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |X * Y - 1| ≤ |X ^ 2 - 1| + |Y ^ 2 - 1| := by
  by_cases hXY : 1 ≤ X * Y
  · rw [abs_of_nonneg (sub_nonneg.2 hXY)]
    have h1 : 2 * (X * Y) ≤ X ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have h2 : X ^ 2 - 1 ≤ |X ^ 2 - 1| := le_abs_self _
    have h3 : Y ^ 2 - 1 ≤ |Y ^ 2 - 1| := le_abs_self _
    linarith [abs_nonneg (X ^ 2 - 1), abs_nonneg (Y ^ 2 - 1)]
  · push Not at hXY
    rw [abs_of_neg (sub_neg.2 hXY), neg_sub]
    by_cases hX1 : X ≤ 1
    · have hXsq : 1 - X ≤ |X ^ 2 - 1| := by
        rw [abs_of_nonpos (by nlinarith : X ^ 2 - 1 ≤ 0)]
        nlinarith
      by_cases hY1 : Y ≤ 1
      · have hYsq : 1 - Y ≤ |Y ^ 2 - 1| := by
          rw [abs_of_nonpos (by nlinarith : Y ^ 2 - 1 ≤ 0)]
          nlinarith
        have hdecomp : 1 - X * Y = (1 - X) + X * (1 - Y) := by ring
        have hmul : X * (1 - Y) ≤ 1 - Y := by nlinarith
        linarith
      · push Not at hY1
        have : 1 - X * Y ≤ 1 - X := by nlinarith
        linarith [abs_nonneg (Y ^ 2 - 1)]
    · push Not at hX1
      have hY1 : Y ≤ 1 := by nlinarith
      have hYsq : 1 - Y ≤ |Y ^ 2 - 1| := by
        rw [abs_of_nonpos (by nlinarith : Y ^ 2 - 1 ≤ 0)]
        nlinarith
      have : 1 - X * Y ≤ 1 - Y := by nlinarith
      linarith [abs_nonneg (X ^ 2 - 1)]

private lemma pv_single_two_sq {u v a b R : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b)
    (hR1 : a ≤ R * b) (hR2 : b ≤ R * a) :
    |u * v - a * b| ≤ R * (|u ^ 2 - a ^ 2| + |v ^ 2 - b ^ 2|) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hunit := pv_single_two_sq_unit (div_nonneg hu ha.le) (div_nonneg hv hb.le)
  have hL : |u * v - a * b| = a * b * |(u / a) * (v / b) - 1| := by
    have heq : u * v - a * b = a * b * ((u / a) * (v / b) - 1) := by field_simp
    rw [heq, abs_mul, abs_of_pos hab]
  have hA : a * b * |(u / a) ^ 2 - 1| = (b / a) * |u ^ 2 - a ^ 2| := by
    have heq : (u / a) ^ 2 - 1 = (u ^ 2 - a ^ 2) / a ^ 2 := by field_simp
    rw [heq, abs_div, abs_of_pos (sq_pos_of_pos ha)]
    field_simp
  have hB : a * b * |(v / b) ^ 2 - 1| = (a / b) * |v ^ 2 - b ^ 2| := by
    have heq : (v / b) ^ 2 - 1 = (v ^ 2 - b ^ 2) / b ^ 2 := by field_simp
    rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hb)]
    field_simp
  have hba : b / a ≤ R := (div_le_iff₀ ha).2 hR2
  have hab' : a / b ≤ R := (div_le_iff₀ hb).2 hR1
  rw [hL]
  calc a * b * |(u / a) * (v / b) - 1|
      ≤ a * b * (|(u / a) ^ 2 - 1| + |(v / b) ^ 2 - 1|) :=
        mul_le_mul_of_nonneg_left hunit hab.le
    _ = (b / a) * |u ^ 2 - a ^ 2| + (a / b) * |v ^ 2 - b ^ 2| := by rw [mul_add, hA, hB]
    _ ≤ R * |u ^ 2 - a ^ 2| + R * |v ^ 2 - b ^ 2| :=
        add_le_add (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hab' (abs_nonneg _))
    _ = R * (|u ^ 2 - a ^ 2| + |v ^ 2 - b ^ 2|) := by ring

private lemma pv_single_exp_mul_sub_one_le {lam u : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu : 0 ≤ u) : Real.exp (lam * u) - 1 ≤ lam * (Real.exp u - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u) (sub_nonneg.2 hl1) hl0
    (by ring : (1 - lam) + lam = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  linarith

private lemma pv_single_norm_cexp_sub_one_mul {z : ℂ} {lam u : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu : 0 ≤ u) (hz : ‖z‖ ≤ lam * u) :
    ‖Complex.exp z - 1‖ ≤ 3 * lam * (Real.exp u - 1) := by
  have huexp : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  by_cases h1 : ‖z‖ ≤ 1
  · have h2 := Complex.norm_exp_sub_one_le h1
    have h3 : 2 * ‖z‖ ≤ 2 * (lam * u) := by linarith
    have h4 : lam * u ≤ lam * (Real.exp u - 1) := mul_le_mul_of_nonneg_left huexp hl0
    have h5 : 0 ≤ lam * (Real.exp u - 1) := mul_nonneg hl0 (by linarith)
    linarith
  · push Not at h1
    have hlu1 : 1 ≤ lam * u := le_trans h1.le hz
    have he2 : 2 ≤ Real.exp (lam * u) := by
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (lam * u) := Real.exp_le_exp.2 hlu1
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hexpz : ‖Complex.exp z‖ ≤ Real.exp (lam * u) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (hre.trans hz)
    have htri : ‖Complex.exp z - 1‖ ≤ Real.exp (lam * u) + 1 := by
      calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖Complex.exp z‖ + 1 := by simp
        _ ≤ Real.exp (lam * u) + 1 := by linarith
    have hconv := pv_single_exp_mul_sub_one_le hl0 hl1 hu
    linarith

private lemma pv_single_exp_mul_exp_sub_one {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) :
    Real.exp v * (Real.exp u - 1) ≤ Real.exp (v + u) - 1 := by
  rw [mul_sub, mul_one, ← Real.exp_add]
  linarith [Real.one_le_exp hv]

private lemma pv_single_g_prod_exp_bound {gx gz ax az αx αz C' A R : ℝ}
    (hgx : 0 ≤ gx) (hgz : 0 ≤ gz) (hax : 0 < ax) (haz : 0 < az)
    (hαx : 0 ≤ αx) (hαz : 0 ≤ αz) (hC' : 0 ≤ C') (hA : 2 * C' ≤ A)
    (hR1 : ax ≤ R * az) (hR2 : az ≤ R * ax) :
    gx * gz * (Real.exp (C' * (αx + αz)) - 1) ≤
      2 * R * ((|gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1)) +
        (|gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (A * αz) - 1))) := by
  have hR0 : 0 ≤ R := by
    have : 0 ≤ R * az := le_trans hax.le hR1
    exact nonneg_of_mul_nonneg_left this haz
  have h1 := pv_single_two_sq (mul_nonneg hgx (Real.exp_pos (C' * αx)).le)
    (mul_nonneg hgz (Real.exp_pos (C' * αz)).le) hax haz hR1 hR2
  have h2 := pv_single_two_sq hgx hgz hax haz hR1 hR2
  have hdiff : gx * gz * (Real.exp (C' * (αx + αz)) - 1) =
      ((gx * Real.exp (C' * αx)) * (gz * Real.exp (C' * αz)) - ax * az) - (gx * gz - ax * az) := by
    rw [mul_add, Real.exp_add]; ring
  have htri : gx * gz * (Real.exp (C' * (αx + αz)) - 1) ≤
      |(gx * Real.exp (C' * αx)) * (gz * Real.exp (C' * αz)) - ax * az| + |gx * gz - ax * az| := by
    rw [hdiff]
    calc ((gx * Real.exp (C' * αx)) * (gz * Real.exp (C' * αz)) - ax * az) - (gx * gz - ax * az)
        ≤ |((gx * Real.exp (C' * αx)) * (gz * Real.exp (C' * αz)) - ax * az) -
            (gx * gz - ax * az)| := le_abs_self _
      _ ≤ _ := abs_sub _ _
  have hsqx : |(gx * Real.exp (C' * αx)) ^ 2 - ax ^ 2| ≤
      |gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1) := by
    have he : (gx * Real.exp (C' * αx)) ^ 2 - ax ^ 2 =
        (gx ^ 2 - ax ^ 2) + gx ^ 2 * (Real.exp (2 * C' * αx) - 1) := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [he]
    have hexp0 : 0 ≤ Real.exp (2 * C' * αx) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have hexpA : Real.exp (2 * C' * αx) ≤ Real.exp (A * αx) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hαx)
    calc |(gx ^ 2 - ax ^ 2) + gx ^ 2 * (Real.exp (2 * C' * αx) - 1)|
        ≤ |gx ^ 2 - ax ^ 2| + |gx ^ 2 * (Real.exp (2 * C' * αx) - 1)| := abs_add_le _ _
      _ = |gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (2 * C' * αx) - 1) := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hexp0)]
      _ ≤ |gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1) := by
          gcongr
  have hsqz : |(gz * Real.exp (C' * αz)) ^ 2 - az ^ 2| ≤
      |gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (A * αz) - 1) := by
    have he : (gz * Real.exp (C' * αz)) ^ 2 - az ^ 2 =
        (gz ^ 2 - az ^ 2) + gz ^ 2 * (Real.exp (2 * C' * αz) - 1) := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [he]
    have hexp0 : 0 ≤ Real.exp (2 * C' * αz) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have hexpA : Real.exp (2 * C' * αz) ≤ Real.exp (A * αz) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hαz)
    calc |(gz ^ 2 - az ^ 2) + gz ^ 2 * (Real.exp (2 * C' * αz) - 1)|
        ≤ |gz ^ 2 - az ^ 2| + |gz ^ 2 * (Real.exp (2 * C' * αz) - 1)| := abs_add_le _ _
      _ = |gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (2 * C' * αz) - 1) := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hexp0)]
      _ ≤ |gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (A * αz) - 1) := by
          gcongr
  have hA0 : 0 ≤ A := by linarith
  have hexpx0 : 0 ≤ gx ^ 2 * (Real.exp (A * αx) - 1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαx)))
  have hexpz0 : 0 ≤ gz ^ 2 * (Real.exp (A * αz) - 1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαz)))
  have hcomb : R * (|(gx * Real.exp (C' * αx)) ^ 2 - ax ^ 2| +
        |(gz * Real.exp (C' * αz)) ^ 2 - az ^ 2|) +
      R * (|gx ^ 2 - ax ^ 2| + |gz ^ 2 - az ^ 2|) ≤
      2 * R * ((|gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1)) +
        (|gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (A * αz) - 1))) := by
    have hsum : (|(gx * Real.exp (C' * αx)) ^ 2 - ax ^ 2| +
          |(gz * Real.exp (C' * αz)) ^ 2 - az ^ 2|) +
        (|gx ^ 2 - ax ^ 2| + |gz ^ 2 - az ^ 2|) ≤
        2 * ((|gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1)) +
          (|gz ^ 2 - az ^ 2| + gz ^ 2 * (Real.exp (A * αz) - 1))) := by
      linarith
    have := mul_le_mul_of_nonneg_left hsum hR0
    linarith
  linarith

/-- Inline (S10) identity (`proof/sparse.md:150`). -/
private lemma pv_single_s10 (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) =
      Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) := by
  have hpos : ∀ k ≤ m, 0 < p k ∧ 0 < 1 - p k := fun k hk => ⟨(hp k hk).1, by linarith [(hp k hk).2]⟩
  have hV : ∀ k ≤ m, 0 < varB (p k) := fun k hk => mul_pos (hpos k hk).1 (hpos k hk).2
  have hsq : ∀ n ≤ m,
      varB (p n) * ∏ h ∈ range n, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) =
        varB (p 0) * ∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      obtain ⟨h0, h1⟩ := hpos n (by omega)
      obtain ⟨h0', h1'⟩ := hpos (n + 1) hn
      rw [prod_range_succ, prod_range_succ]
      have hstep : varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))) =
          varB (p n) * (p (n + 1) / (1 - p n)) ^ 2 := by
        unfold varB; field_simp
      calc varB (p (n + 1)) * ((∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) *
            (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))))
          = (varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1))))) *
              (∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by ring
        _ = (p (n + 1) / (1 - p n)) ^ 2 *
              (varB (p n) * ∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by
            rw [hstep]; ring
        _ = varB (p 0) * ((∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2) *
              (p (n + 1) / (1 - p n)) ^ 2) := by rw [ih']; ring
  have hL : 0 ≤ varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) :=
    mul_nonneg (hV 0 (Nat.zero_le _)).le (prod_nonneg fun h hh =>
      div_nonneg (hpos (h + 1) (by have := mem_range.1 hh; omega)).1.le
        (hpos h (by have := mem_range.1 hh; omega)).2.le)
  have hR : 0 ≤ Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hq : ∀ h ∈ range m, 0 ≤ p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))) := fun h hh =>
    div_nonneg (mul_nonneg (hpos h (by have := mem_range.1 hh; omega)).1.le
        (hpos (h + 1) (by have := mem_range.1 hh; omega)).1.le)
      (mul_nonneg (hpos h (by have := mem_range.1 hh; omega)).2.le
        (hpos (h + 1) (by have := mem_range.1 hh; omega)).2.le)
  have heq : (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h))) ^ 2 =
      (Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))) ^ 2 := by
    rw [mul_pow, ← prod_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (hV 0 (Nat.zero_le _)).le (hV m le_rfl).le), ← prod_pow,
      show ∏ h ∈ range m, kFac (p h) (p (h + 1)) ^ 2 =
          ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) from
        prod_congr rfl fun h hh => by rw [kFac, Real.sq_sqrt (hq h hh)]]
    have := hsq m le_rfl
    linear_combination varB (p 0) * this.symm
  exact (sq_eq_sq₀ hL hR).1 heq

private lemma pv_single_log_cosh_lip (a b : ℝ) :
    |Real.log (Real.cosh a) - Real.log (Real.cosh b)| ≤ |a - b| := by
  have hlin : ∀ r : ℝ, HasDerivAt (fun r => b + r * (a - b)) (a - b) r := fun r => by
    simpa using ((hasDerivAt_id r).mul_const (a - b)).const_add b
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.log (Real.cosh (b + r * (a - b))))
      (Real.sinh (b + r * (a - b)) * (a - b) / Real.cosh (b + r * (a - b))) r := fun r =>
    ((hlin r).cosh).log (Real.cosh_pos _).ne'
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * |a - b|) |a - b| r := fun r => by
    simpa using (hasDerivAt_id r).mul_const |a - b|
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    have he : Real.sinh (b + r * (a - b)) * (a - b) / Real.cosh (b + r * (a - b)) =
        Real.tanh (b + r * (a - b)) * (a - b) := by
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    rw [he, abs_mul]
    have ht := (Real.abs_tanh_lt_one (b + r * (a - b))).le
    nlinarith [abs_nonneg (a - b)])
  simpa using hcmp

/-- Minkowski inequality for a finite sum of nonnegative functions in `ℓ²`. -/
private lemma pv_single_l2_sum_le {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ t, 0 ≤ f i x) :
    Real.sqrt (∑ x ∈ t, (∑ i ∈ s, f i x) ^ 2) ≤ ∑ i ∈ s, Real.sqrt (∑ x ∈ t, f i x ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [Real.sqrt_zero]
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hfa : ∀ x ∈ t, 0 ≤ f a x := hf a (mem_insert_self a s)
    have hfs : ∀ x ∈ t, 0 ≤ ∑ i ∈ s, f i x := fun x hx =>
      sum_nonneg fun i hi => hf i (mem_insert_of_mem hi) x hx
    simp_rw [sum_insert ha]
    have h2 : Real.sqrt (∑ x ∈ t, (f a x + ∑ i ∈ s, f i x) ^ 2) ≤
        Real.sqrt (∑ x ∈ t, f a x ^ 2) + Real.sqrt (∑ x ∈ t, (∑ i ∈ s, f i x) ^ 2) := by
      have hlp := Real.Lp_add_le t (f := f a) (g := fun x => ∑ i ∈ s, f i x) (p := 2) (by norm_num)
      have hconv : ∀ (g : κ → ℝ), (∀ x ∈ t, 0 ≤ g x) →
          (∑ x ∈ t, |g x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∑ x ∈ t, g x ^ 2) := by
        intro g hg
        rw [Real.sqrt_eq_rpow]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        rw [abs_of_nonneg (hg x hx), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hconv (fun x => f a x + ∑ i ∈ s, f i x) (fun x hx => add_nonneg (hfa x hx) (hfs x hx)),
        hconv (f a) hfa, hconv (fun x => ∑ i ∈ s, f i x) hfs] at hlp
      exact hlp
    linarith

end elem

/-! ## Section 2: `SCGen.opaths`, `nChords`, and single-crossing structure -/

section paths

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pv_single_countP_eq_one {α : Type*} {p : α → Bool} :
    ∀ (l : List α), l.countP p = 1 →
      ∃ s : ℕ, ∃ hs : s < l.length, p l[s] = true ∧
        ∀ r : ℕ, ∀ hr : r < l.length, r ≠ s → p l[r] = false
  | [], h => by simp at h
  | a :: l, h => by
    rw [List.countP_cons] at h
    cases hpa : p a with
    | true =>
      simp only [hpa, ↓reduceIte] at h
      have hl0 : l.countP p = 0 := by omega
      refine ⟨0, by simp, by simpa using hpa, ?_⟩
      intro r hr hr0
      cases r with
      | zero => exact absurd rfl hr0
      | succ r =>
        have hmem : l[r]'(by simp at hr; omega) ∈ l := List.getElem_mem _
        have hnot := (List.countP_eq_zero.1 hl0) _ hmem
        simpa using hnot
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨s, hs, hps, hrest⟩ := pv_single_countP_eq_one l h
      refine ⟨s + 1, by simp; omega, by simpa using hps, ?_⟩
      intro r hr hrs
      cases r with
      | zero => simpa using hpa
      | succ r => exact hrest r (by simp at hr; omega) (by omega)

/-- Build a walk whose support equals a given `IsChain` vertex list. -/
private lemma pv_single_walk_of_chain {G : SimpleGraph V} :
    ∀ (u v : V) (rest : List V), (u :: rest).IsChain G.Adj →
      (u :: rest).getLast (List.cons_ne_nil _ _) = v →
      ∃ p : G.Walk u v, p.support = u :: rest
  | u, v, [], _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    exact ⟨Walk.nil, rfl⟩
  | u, v, a :: rest, hch, hlast => by
    rw [List.isChain_cons_cons] at hch
    rw [List.getLast_cons (List.cons_ne_nil a rest)] at hlast
    obtain ⟨q, hq⟩ := pv_single_walk_of_chain a v rest hch.2 hlast
    exact ⟨Walk.cons hch.1 q, by simp [hq]⟩

private lemma pv_single_isNBW_of_nodup_chain {G : SimpleGraph V} :
    ∀ (l : List V), l ≠ [] → l.Nodup → l.IsChain G.Adj →
      CritFPTAS.IntersectionBound.IsNBW G l
  | [], hne, _, _ => absurd rfl hne
  | [_], _, _, _ => trivial
  | [a, b], _, _, hch => (List.isChain_cons_cons.1 hch).1
  | a :: b :: c :: rest, _, hnd, hch => by
    rw [List.isChain_cons_cons] at hch
    have hne : a ≠ c := by
      have := (List.nodup_cons.1 hnd).1
      intro h; subst h; exact this (List.mem_cons_of_mem b List.mem_cons_self)
    exact ⟨hch.1, hne, pv_single_isNBW_of_nodup_chain (b :: c :: rest)
      (List.cons_ne_nil _ _) (List.nodup_cons.1 hnd).2 hch.2⟩

private lemma pv_single_kids_map_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

private lemma pv_single_kids_mem_sdiff {R : Finset V} {l : List V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids R l) {w : V} (hwR : w ∈ R) (hwp : w ∉ p.1) : w ∈ l := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at hp
  | cons u l ih =>
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact absurd hwR hwp
    · by_cases hwu : w = u
      · subst hwu; exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (ih hp (mem_erase.2 ⟨hwu, hwR⟩))

/-- Structural invariant of paths in `SCGen.opathsN`: vertex chains, containment, nodup, and
deletion characterization. -/
private lemma pv_single_opathsN_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V), i ∈ T →
      (SCGen.opathsN ord n T i j).Nodup ∧
      (∀ Γ₁ ∈ SCGen.opathsN ord n T i j, ∀ Γ₂ ∈ SCGen.opathsN ord n T i j,
        Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂) ∧
      ∀ Γ ∈ SCGen.opathsN ord n T i j,
        (∀ p ∈ Γ, p.1 ⊆ T.erase i ∧ p.2 ∈ p.1) ∧
        (opVerts i Γ).Nodup ∧ (opVerts i Γ).IsChain H.Adj ∧
        (opVerts i Γ).getLast (List.cons_ne_nil _ _) = j ∧
        ∀ (h : ℕ) (hh : h < Γ.length),
          let vs := opVerts i Γ
          Γ[h].1 ⊆ T.erase (vs[h]'(by simp [vs, opVerts]; omega)) ∧
          ∀ w ∈ T.erase (vs[h]'(by simp [vs, opVerts]; omega)), w ∉ Γ[h].1 →
            ∃ r : ℕ, ∃ hr : r ≤ h,
              w = vs[r]'(by simp [vs, opVerts]; omega) ∨
              H.Adj (vs[r]'(by simp [vs, opVerts]; omega)) w := by
  intro n
  induction n with
  | zero =>
    intro T i j _
    exact ⟨List.nodup_nil, fun _ h => by simp [SCGen.opathsN] at h,
      fun _ h => by simp [SCGen.opathsN] at h⟩
  | succ n ih =>
    intro T i j hiT
    unfold SCGen.opathsN
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine ⟨List.nodup_singleton _, fun Γ₁ h₁ Γ₂ h₂ _ => ?_, fun Γ hΓ => ?_⟩
      · simp only [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]
      · simp only [List.mem_singleton] at hΓ; subst hΓ
        exact ⟨fun _ h => by simp at h, List.nodup_singleton _, List.isChain_singleton _, rfl,
          fun _ hh => by simp at hh⟩
    · rw [if_neg hij]
      have hkids_snd : (SCGen.kids (T.erase i) (ord T i)).map Prod.snd = ord T i :=
        pv_single_kids_map_snd _ _
      have hkids_inj : ∀ p₁ ∈ SCGen.kids (T.erase i) (ord T i),
          ∀ p₂ ∈ SCGen.kids (T.erase i) (ord T i), p₁.2 = p₂.2 → p₁ = p₂ := by
        have hnd : ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd).Nodup := by
          rw [hkids_snd]; exact (hord T i).1
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hp₂
        have hk : k₁ = k₂ := by
          have := (hnd.getElem_inj_iff (i := k₁) (j := k₂) (hi := by simpa using hk₁)
            (hj := by simpa using hk₂)).1 (by simpa using heq)
          exact this
        subst hk; rfl
      have hchild_mem : ∀ p ∈ SCGen.kids (T.erase i) (ord T i),
          p.1 ⊆ T.erase i ∧ p.2 ∈ p.1 ∧ H.Adj i p.2 := by
        intro p hp
        obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
        have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord T i).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
        exact ⟨h1, hroot, (((hord T i).2 p.2).1 h2).2.2⟩
      have hinj : ∀ Γ₁ ∈ (SCGen.kids (T.erase i) (ord T i)).flatMap
            (fun p => (SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ)),
          ∀ Γ₂ ∈ (SCGen.kids (T.erase i) (ord T i)).flatMap
            (fun p => (SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ)),
          Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
        intro Γ₁ h₁ Γ₂ h₂ hmap
        rw [List.mem_flatMap] at h₁ h₂
        obtain ⟨p₁, hp₁, hγ₁⟩ := h₁
        obtain ⟨p₂, hp₂, hγ₂⟩ := h₂
        rw [List.mem_map] at hγ₁ hγ₂
        obtain ⟨γ₁, hγ₁, rfl⟩ := hγ₁
        obtain ⟨γ₂, hγ₂, rfl⟩ := hγ₂
        simp only [List.map_cons, List.cons.injEq] at hmap
        have hp_eq : p₁ = p₂ := hkids_inj p₁ hp₁ p₂ hp₂ hmap.1
        subst hp_eq
        have hγ_eq := (ih p₁.1 p₁.2 j (hchild_mem p₁ hp₁).2.1).2.1 γ₁ hγ₁ γ₂ hγ₂ hmap.2
        rw [hγ_eq]
      have hnd_out : ((SCGen.kids (T.erase i) (ord T i)).flatMap
          (fun p => (SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ))).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun p hp => ?_, ?_⟩
        · exact ((ih p.1 p.2 j (hchild_mem p hp).2.1).1).map (fun _ _ h => (List.cons.inj h).2)
        · have hkids_nd : (SCGen.kids (T.erase i) (ord T i)).Nodup := by
            have hnd : ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd).Nodup := by
              rw [hkids_snd]; exact (hord T i).1
            exact hnd.of_map Prod.snd
          refine hkids_nd.imp_of_mem fun {p₁ p₂} _ _ hne => List.disjoint_left.2 fun Γ hΓ₁ hΓ₂ => ?_
          rw [List.mem_map] at hΓ₁ hΓ₂
          obtain ⟨γ₁, _, rfl⟩ := hΓ₁
          obtain ⟨γ₂, _, hcons⟩ := hΓ₂
          exact hne (List.cons.inj hcons).1.symm
      refine ⟨hnd_out, hinj, fun Γ hΓ => ?_⟩
      rw [List.mem_flatMap] at hΓ
      obtain ⟨p, hp, hγ⟩ := hΓ
      rw [List.mem_map] at hγ
      obtain ⟨γ, hγ, rfl⟩ := hγ
      obtain ⟨hp1, hproot, hpadj⟩ := hchild_mem p hp
      obtain ⟨hsub, hnd, hch, hlast, hdel⟩ := (ih p.1 p.2 j hproot).2.2 γ hγ
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hp1, hproot⟩
        · obtain ⟨hq1, hq2⟩ := hsub q hq
          exact ⟨hq1.trans ((erase_subset _ _).trans hp1), hq2⟩
      · show (i :: opVerts p.2 γ).Nodup
        refine List.nodup_cons.2 ⟨fun hi_in => ?_, hnd⟩
        rcases List.mem_cons.1 hi_in with rfl | hi_in
        · exact H.loopless.irrefl _ hpadj
        · rw [List.mem_map] at hi_in
          obtain ⟨q, hq, hq2⟩ := hi_in
          have hqi : q.2 ∈ T.erase i := hp1 ((erase_subset _ _) ((hsub q hq).1 (hsub q hq).2))
          exact (mem_erase.1 hqi).1 hq2
      · show (i :: opVerts p.2 γ).IsChain H.Adj
        exact List.isChain_cons_cons.2 ⟨hpadj, hch⟩
      · show (i :: p.2 :: γ.map Prod.snd).getLast (List.cons_ne_nil _ _) = j
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        exact hlast
      · intro h hh
        cases h with
        | zero =>
          refine ⟨hp1, fun w hwT hwp => ?_⟩
          have hw_ord : w ∈ ord T i := pv_single_kids_mem_sdiff hp hwT hwp
          exact ⟨0, le_rfl, Or.inr (((hord T i).2 w).1 hw_ord).2.2⟩
        | succ h =>
          have hh' : h < γ.length := by simp at hh; omega
          obtain ⟨hsub_h, hdel_h⟩ := hdel h hh'
          refine ⟨hsub_h.trans (erase_subset_erase _ (hp1.trans (erase_subset i T))),
            fun w hwT hw_not => ?_⟩
          have hw_ne : w ≠ (opVerts p.2 γ)[h]'(by simp [opVerts]; omega) := (mem_erase.1 hwT).1
          have hwT' : w ∈ T := (mem_erase.1 hwT).2
          by_cases hwp : w ∈ p.1
          · obtain ⟨r, hr, hwr⟩ := hdel_h w (mem_erase.2 ⟨hw_ne, hwp⟩) hw_not
            exact ⟨r + 1, by omega, hwr⟩
          · by_cases hwi : w = i
            · exact ⟨0, Nat.zero_le _, Or.inl hwi⟩
            · have hw_ord : w ∈ ord T i := pv_single_kids_mem_sdiff hp (mem_erase.2 ⟨hwi, hwT'⟩) hwp
              exact ⟨0, Nat.zero_le _, Or.inr (((hord T i).2 w).1 hw_ord).2.2⟩

/-- Forest-edge step implies `par` moves up along a simple forest chain starting at a root. -/
private lemma pv_single_forest_prefix {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {vs : List V} (hnd : vs.Nodup) (hch : vs.IsChain H.Adj)
    {s : ℕ} (hs : s < vs.length) (hi : vs[0]'(by omega) ∈ X)
    (hfe : ∀ r : ℕ, ∀ hr : r < s,
      IsForestEdge par s(vs[r]'(by omega), vs[r + 1]'(by omega))) :
    ∀ r : ℕ, ∀ hr : r < s, par (vs[r + 1]'(by omega)) = some (vs[r]'(by omega)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    obtain ⟨a, b, heq, hab⟩ := hfe 0 hr
    have h0none : par (vs[0]'(by omega)) = none := (hpar _).2 (Or.inl hi)
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0none] at hab; simp at hab
    · exact hab
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    obtain ⟨a, b, heq, hab⟩ := hfe (r + 1) hr
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hprev] at hab
      have heq' : vs[r]'(by omega) = vs[r + 2]'(by omega) := Option.some.inj hab
      have : r = r + 2 := (hnd.getElem_inj_iff (i := r) (j := r + 2) (hi := by omega)
        (hj := by omega)).1 heq'
      omega
    · exact hab

private lemma pv_single_forest_prefix_arm {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {vs : List V} (hnd : vs.Nodup) (hch : vs.IsChain H.Adj)
    {s : ℕ} (hs : s < vs.length) (hi : vs[0]'(by omega) ∈ X)
    (hfe : ∀ r : ℕ, ∀ hr : r < s,
      IsForestEdge par s(vs[r]'(by omega), vs[r + 1]'(by omega))) :
    (∀ r : ℕ, ∀ hr : r ≤ s, Rooted H X (vs[r]'(by omega)) ∧
      depth H X (vs[r]'(by omega)) = r ∧
      treeRoot H X par (vs[r]'(by omega)) = vs[0]'(by omega)) ∧
    (∀ t : ℕ, ∀ ht : t ≤ s,
      armAt H X par (vs[s]'hs) t = vs[s - t]'(by omega)) ∧
    armSet H X par (vs[s]'hs) =
      univ.image (fun r : Fin (s + 1) => vs[r.1]'(by omega)) := by
  have hstep := pv_single_forest_prefix hpar hnd hch hs hi hfe
  have hroot : ∀ r : ℕ, ∀ hr : r ≤ s, Rooted H X (vs[r]'(by omega)) ∧
      depth H X (vs[r]'(by omega)) = r ∧
      treeRoot H X par (vs[r]'(by omega)) = vs[0]'(by omega) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hr0 : Rooted H X (vs[0]'(by omega)) := ⟨vs[0]'(by omega), hi, Reachable.refl _⟩
      have hd0 : depth H X (vs[0]'(by omega)) = 0 := SCForest.N.fd_depth_mem hi
      exact ⟨hr0, hd0, by simp [treeRoot, hd0]⟩
    | succ r ih =>
      intro hr
      obtain ⟨hrr, hdr, htrr⟩ := ih (by omega)
      have hpr : par (vs[r + 1]'(by omega)) = some (vs[r]'(by omega)) := hstep r (by omega)
      have hne_none : par (vs[r + 1]'(by omega)) ≠ none := by rw [hpr]; simp
      have hroot_not : ¬ (vs[r + 1]'(by omega) ∈ X ∨ ¬ Rooted H X (vs[r + 1]'(by omega))) :=
        fun h => hne_none ((hpar _).2 h)
      push Not at hroot_not
      obtain ⟨p, hp, hadj, hdep⟩ := (hpar _).1 ⟨hroot_not.2, hroot_not.1⟩
      rw [hpr] at hp
      have hp_eq : vs[r]'(by omega) = p := Option.some.inj hp
      rw [← hp_eq] at hdep
      have hdr1 : depth H X (vs[r + 1]'(by omega)) = r + 1 := by omega
      have htr1 := SCForest.N.fd_treeRoot_step hpr hdep
      exact ⟨hroot_not.2, hdr1, htr1.trans htrr⟩
  have hds : depth H X (vs[s]'hs) = s := (hroot s le_rfl).2.1
  have harm : ∀ t : ℕ, ∀ ht : t ≤ s, armAt H X par (vs[s]'hs) t = vs[s - t]'(by omega) := by
    intro t
    induction t with
    | zero => intro _; simp [armAt]
    | succ t ih =>
      intro ht
      have iht := ih (by omega)
      unfold armAt at iht ⊢
      rw [hds, Nat.min_eq_left ht]
      rw [hds, Nat.min_eq_left (by omega : t ≤ s)] at iht
      rw [Function.iterate_succ_apply', iht]
      have hidx : s - (t + 1) + 1 = s - t := by omega
      have hp := hstep (s - (t + 1)) (by omega)
      simp only [hidx] at hp
      simp [hp]
  refine ⟨hroot, harm, ?_⟩
  unfold armSet
  rw [hds]
  ext v
  simp only [mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨s - t, by omega⟩, (harm t (by omega)).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨s - r.1, by omega, ?_⟩
    rw [harm (s - r.1) (by omega)]
    congr 1; omega

/-- Every edge between rooted vertices is either a forest edge or a chord. -/
private lemma pv_single_forestEdge_or_chord {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {a b : V} (hab : H.Adj a b) (ha : Rooted H X a) (hb : Rooted H X b) :
    IsForestEdge par s(a, b) ∨ s(a, b) ∈ chords H X par := by
  classical
  by_cases hfe : IsForestEdge par s(a, b)
  · exact Or.inl hfe
  · right
    rw [chords, mem_filter]
    refine ⟨mem_univ _, (mem_edgeSet H).2 hab, fun z hz => ?_, hfe⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption

/-- Full structure theorem for a single-crossing ordered path `Γ ∈ opaths ord J i j`. -/
private lemma pv_single_crossing_struct {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {J Y' : Finset V} {i j : V}
    (hiX : i ∈ X) (hjX : j ∈ X) (hiY' : i ∈ Y') (hjY' : j ∈ Y') (hiJ : i ∈ J) (hij : i ≠ j)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord J i j)
    (h1 : nChords H X par i Γ = 1) :
    ∃ (s : ℕ) (hs : s < Γ.length),
      let vs := opVerts i Γ
      let x := vs[s]'(by simp [vs, opVerts]; omega)
      let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
      (x, z) ∈ chordPairs H X par ∧
      (z, x) ∈ chordPairs H X par ∧
      Usable H X par J Y' (x, z) ∧
      Usable H X par J Y' (z, x) ∧
      treeRoot H X par x = i ∧
      treeRoot H X par z = j ∧
      depth H X x = s ∧
      depth H X z = Γ.length - 1 - s ∧
      (∀ t : ℕ, ∀ ht : t ≤ s, armAt H X par x t = vs[s - t]'(by simp [vs, opVerts]; omega)) ∧
      (∀ t : ℕ, ∀ ht : t ≤ Γ.length - 1 - s,
        armAt H X par z t = vs[s + 1 + t]'(by simp [vs, opVerts]; omega)) ∧
      (∀ r : ℕ, ∀ hr : r < Γ.length, r ≠ s →
        IsForestEdge par s(vs[r]'(by simp [vs, opVerts]; omega),
          vs[r + 1]'(by simp [vs, opVerts]; omega))) ∧
      (∀ r : ℕ, ∀ hr : r < vs.length, Rooted H X (vs[r]'hr) ∧ vs[r]'hr ∈ J ∧
        (treeRoot H X par (vs[r]'hr) = i ∨ treeRoot H X par (vs[r]'hr) = j)) ∧
      vs.toFinset = armSet H X par x ∪ armSet H X par z ∧
      Disjoint (armSet H X par x) (armSet H X par z) ∧
      vs = (SCForest.N.fdArm par (depth H X x) x).reverse ++
        SCForest.N.fdArm par (depth H X z) z := by
  classical
  obtain ⟨hsub, hnd, hch, hlast, _⟩ := (pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.2 Γ hΓ
  set vs := opVerts i Γ with hvs_def
  have hvs_len : vs.length = Γ.length + 1 := by simp [hvs_def, opVerts]
  have hΓ_pos : 0 < Γ.length := by
    by_contra h0
    have hΓnil : Γ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hΓnil
    exact hij (by simpa [opVerts] using hlast)
  have hvs_memJ : ∀ r : ℕ, ∀ hr : r < vs.length, vs[r]'hr ∈ J := by
    intro r hr
    cases r with
    | zero => simpa [hvs_def, opVerts] using hiJ
    | succ r =>
      have hr' : r < Γ.length := by omega
      have hmem : Γ[r]'hr' ∈ Γ := List.getElem_mem _
      have := hsub _ hmem
      have hv_eq : vs[r + 1]'hr = (Γ[r]'hr').2 := by simp [hvs_def, opVerts]
      rw [hv_eq]
      exact (mem_erase.1 (this.1 this.2)).2
  have hvs_rooted : ∀ r : ℕ, ∀ hr : r < vs.length, Rooted H X (vs[r]'hr) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have : vs[0]'hr = i := by simp [hvs_def, opVerts]
      rw [this]; exact ⟨i, hiX, Reachable.refl _⟩
    | succ r ih =>
      intro hr
      have hadj : H.Adj (vs[r]'(by omega)) (vs[r + 1]'hr) :=
        List.isChain_iff_getElem.1 hch r (by omega)
      exact SCForest.N.fd_rooted_of_adj (ih (by omega)) hadj.symm
  -- Find the unique chord position s
  set pairs := vs.zip (Γ.map Prod.snd) with hpairs_def
  have hpairs_len : pairs.length = Γ.length := by simp [hpairs_def, hvs_len]
  have hpairs_get : ∀ r : ℕ, ∀ hr : r < pairs.length,
      pairs[r]'hr = (vs[r]'(by omega), vs[r + 1]'(by omega)) := by
    intro r hr
    simp only [hpairs_def, List.getElem_zip, List.getElem_map]
    simp [hvs_def, opVerts]
  have hcp : pairs.countP (fun e => decide (s(e.1, e.2) ∈ chords H X par)) = 1 := h1
  obtain ⟨s, hs_p, hps, hrest⟩ := pv_single_countP_eq_one pairs hcp
  have hs : s < Γ.length := by omega
  have hchord_s : s(vs[s]'(by omega), vs[s + 1]'(by omega)) ∈ chords H X par := by
    rw [hpairs_get s hs_p] at hps
    exact of_decide_eq_true hps
  have hfe : ∀ r : ℕ, ∀ hr : r < Γ.length, r ≠ s →
      IsForestEdge par s(vs[r]'(by omega), vs[r + 1]'(by omega)) := by
    intro r hr hrs
    have hadj : H.Adj (vs[r]'(by omega)) (vs[r + 1]'(by omega)) :=
      List.isChain_iff_getElem.1 hch r (by omega)
    rcases pv_single_forestEdge_or_chord hadj (hvs_rooted r (by omega))
        (hvs_rooted (r + 1) (by omega)) with h | hc
    · exact h
    · exfalso
      have hf := hrest r (by omega) hrs
      rw [hpairs_get r (by omega)] at hf
      exact (of_decide_eq_false hf) hc
  -- Prefix arm for x = vs[s]
  have hi0 : vs[0]'(by omega) ∈ X := by simpa [hvs_def, opVerts] using hiX
  obtain ⟨hpref_root, hpref_arm, hpref_set⟩ :=
    pv_single_forest_prefix_arm hpar hnd hch (by omega : s < vs.length) hi0
      (fun r hr => hfe r (by omega) (by omega))
  -- Suffix arm for z = vs[s+1] via vs.reverse
  set vsR := vs.reverse with hvsR_def
  have hvsR_len : vsR.length = Γ.length + 1 := by simp [hvsR_def, hvs_len]
  have hvsR_nd : vsR.Nodup := List.nodup_reverse.2 hnd
  have hvsR_ch : vsR.IsChain H.Adj := by
    rw [hvsR_def, List.isChain_reverse]
    exact hch.imp (fun _ _ h => h.symm)
  have hvsR_get : ∀ t : ℕ, ∀ ht : t < vsR.length,
      vsR[t]'ht = vs[Γ.length - t]'(by omega) := by
    intro t ht
    simp only [hvsR_def, List.getElem_reverse]
    congr 1; omega
  have hgl : vs[Γ.length]'(by omega) = j := by
    have h1' : vs.getLast (by rw [hvs_def]; exact List.cons_ne_nil _ _) = j := hlast
    rw [List.getLast_eq_getElem] at h1'
    simpa [hvs_len] using h1'
  have hj0 : vsR[0]'(by omega) ∈ X := by
    rw [hvsR_get 0 (by omega)]
    have : vs[Γ.length - 0]'(by omega) = vs[Γ.length]'(by omega) := rfl
    rw [this, hgl]; exact hjX
  set sR := Γ.length - 1 - s with hsR_def
  have hfeR : ∀ r : ℕ, ∀ hr : r < sR,
      IsForestEdge par s(vsR[r]'(by omega), vsR[r + 1]'(by omega)) := by
    intro r hr
    rw [hvsR_get r (by omega), hvsR_get (r + 1) (by omega)]
    have hidx : Γ.length - (r + 1) + 1 = Γ.length - r := by omega
    have hfe' := hfe (Γ.length - (r + 1)) (by omega) (by omega)
    rw [Sym2.eq_swap]
    simpa [hidx] using hfe'
  obtain ⟨hsuff_root, hsuff_arm, hsuff_set⟩ :=
    pv_single_forest_prefix_arm hpar hvsR_nd hvsR_ch (by omega : sR < vsR.length) hj0 hfeR
  -- Match z = vsR[sR] = vs[s+1]
  have hz_eq : vsR[sR]'(by omega) = vs[s + 1]'(by omega) := by
    rw [hvsR_get sR (by omega)]; congr 1; omega
  have hj_eq : vsR[0]'(by omega) = j := by
    rw [hvsR_get 0 (by omega)]
    exact hgl
  have hi_eq : vs[0]'(by omega) = i := by simp [hvs_def, opVerts]
  set x := vs[s]'(by omega) with hx_def
  set z := vs[s + 1]'(by omega) with hz_def
  have hdx : depth H X x = s := (hpref_root s le_rfl).2.1
  have hdz : depth H X z = sR := by rw [← hz_eq]; exact (hsuff_root sR le_rfl).2.1
  have htrx : treeRoot H X par x = i := by rw [← hi_eq]; exact (hpref_root s le_rfl).2.2
  have htrz : treeRoot H X par z = j := by
    rw [← hz_eq, ← hj_eq]; exact (hsuff_root sR le_rfl).2.2
  have hcp_xz : (x, z) ∈ chordPairs H X par := by
    rw [chordPairs, mem_filter]; exact ⟨mem_univ _, hchord_s⟩
  have hcp_zx : (z, x) ∈ chordPairs H X par := by
    rw [chordPairs, mem_filter]; exact ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hchord_s⟩
  have harmx_sub : armSet H X par x ⊆ J := by
    rw [hpref_set]
    intro v hv
    obtain ⟨r, _, rfl⟩ := mem_image.1 hv
    exact hvs_memJ r.1 (by omega)
  have harmz_eq : armSet H X par z =
      univ.image (fun t : Fin (sR + 1) => vs[s + 1 + t.1]'(by omega)) := by
    rw [← hz_eq, hsuff_set]
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨⟨sR - r.1, by omega⟩, ?_⟩
      dsimp only
      rw [hvsR_get r.1 (by omega)]; congr 1; omega
    · rintro ⟨t, rfl⟩
      refine ⟨⟨sR - t.1, by omega⟩, ?_⟩
      dsimp only
      rw [hvsR_get (sR - t.1) (by omega)]; congr 1; omega
  have harmz_sub : armSet H X par z ⊆ J := by
    rw [harmz_eq]
    intro v hv
    obtain ⟨t, _, rfl⟩ := mem_image.1 hv
    exact hvs_memJ (s + 1 + t.1) (by omega)
  have huxz : Usable H X par J Y' (x, z) :=
    ⟨hvs_memJ s (by omega), hvs_memJ (s + 1) (by omega), harmx_sub, by rw [htrx]; exact hiY'⟩
  have huzx : Usable H X par J Y' (z, x) :=
    ⟨hvs_memJ (s + 1) (by omega), hvs_memJ s (by omega), harmz_sub, by rw [htrz]; exact hjY'⟩
  have harmz_at : ∀ t : ℕ, ∀ ht : t ≤ sR, armAt H X par z t = vs[s + 1 + t]'(by omega) := by
    intro t ht
    rw [← hz_eq, hsuff_arm t ht, hvsR_get (sR - t) (by omega)]
    congr 1; omega
  have hvs_tr : ∀ r : ℕ, ∀ hr : r < vs.length,
      Rooted H X (vs[r]'hr) ∧ vs[r]'hr ∈ J ∧
      (treeRoot H X par (vs[r]'hr) = i ∨ treeRoot H X par (vs[r]'hr) = j) := by
    intro r hr
    refine ⟨hvs_rooted r hr, hvs_memJ r hr, ?_⟩
    by_cases hrs : r ≤ s
    · exact Or.inl ((hpref_root r hrs).2.2.trans hi_eq)
    · right
      have h1' : Γ.length - r ≤ sR := by omega
      have h2' := (hsuff_root (Γ.length - r) h1').2.2.trans hj_eq
      rw [hvsR_get (Γ.length - r) (by omega)] at h2'
      have hidx : Γ.length - (Γ.length - r) = r := by omega
      simpa [hidx] using h2'
  have hfinset : vs.toFinset = armSet H X par x ∪ armSet H X par z := by
    rw [hpref_set, harmz_eq]
    ext v
    simp only [List.mem_toFinset, mem_union, mem_image, mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      by_cases hrs : r ≤ s
      · exact Or.inl ⟨⟨r, by omega⟩, rfl⟩
      · refine Or.inr ⟨⟨r - (s + 1), by omega⟩, ?_⟩
        dsimp only
        congr 1; omega
    · rintro (⟨r, rfl⟩ | ⟨t, rfl⟩)
      · exact List.getElem_mem _
      · exact List.getElem_mem _
  have hdisj : Disjoint (armSet H X par x) (armSet H X par z) := by
    rw [Finset.disjoint_left, hpref_set, harmz_eq]
    intro v hv1 hv2
    obtain ⟨r, _, rfl⟩ := mem_image.1 hv1
    obtain ⟨t, _, heq⟩ := mem_image.1 hv2
    have htr1 : treeRoot H X par (vs[r.1]'(by omega)) = i :=
      (hpref_root r.1 (by omega)).2.2.trans hi_eq
    have htr2 : treeRoot H X par (vs[s + 1 + t.1]'(by omega)) = j := by
      have h1' : Γ.length - (s + 1 + t.1) ≤ sR := by omega
      have h2' := (hsuff_root (Γ.length - (s + 1 + t.1)) h1').2.2.trans hj_eq
      rw [hvsR_get (Γ.length - (s + 1 + t.1)) (by omega)] at h2'
      have hidx : Γ.length - (Γ.length - (s + 1 + t.1)) = s + 1 + t.1 := by omega
      simpa [hidx] using h2'
    exact hij (htr1.symm.trans (heq ▸ htr2))
  -- Link `armAt` with `fdArm`
  have hfdArm_get : ∀ (u : V) (k : ℕ), depth H X u = k →
      SCForest.N.fdArm par k u = List.ofFn (fun t : Fin (k + 1) => armAt H X par u t.1) := by
    intro u k
    induction k generalizing u with
    | zero =>
      intro h0
      simp [SCForest.N.fdArm, armAt, List.ofFn_succ]
    | succ k ih =>
      intro hk
      have hne_none : par u ≠ none := by
        intro hn
        have : depth H X u = 0 := by
          by_cases hu : Rooted H X u
          · by_cases huX : u ∈ X
            · exact SCForest.N.fd_depth_mem huX
            · obtain ⟨p, hp, _, _⟩ := (hpar u).1 ⟨hu, huX⟩
              rw [hn] at hp; simp at hp
          · unfold depth
            have hemp : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk u i, p.length = r} = ∅ := by
              ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
                not_and]
              intro i hi p _; exact hu ⟨i, hi, ⟨p⟩⟩
            rw [hemp, Nat.sInf_empty]
        omega
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne_none
      have huR : Rooted H X u ∧ u ∉ X := by
        by_contra hc
        have : u ∈ X ∨ ¬ Rooted H X u := by tauto
        have := (hpar u).2 this
        rw [hp] at this; simp at this
      obtain ⟨p', hp', _, hdep'⟩ := (hpar u).1 huR
      rw [hp] at hp'
      have hpp : p = p' := Option.some.inj hp'
      subst hpp
      have hpk : depth H X p = k := by omega
      rw [SCForest.N.fdArm, hp, Option.getD_some, ih p hpk]
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      cases t with
      | zero => simp [armAt]
      | succ t =>
        simp only [List.length_cons, List.length_ofFn] at ht1
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        unfold armAt
        rw [hk, hpk, Nat.min_eq_left (by omega : t + 1 ≤ k + 1),
          Nat.min_eq_left (by omega : t ≤ k), Function.iterate_succ_apply]
        simp [hp]
  have hvs_eq : vs = (SCForest.N.fdArm par (depth H X x) x).reverse ++
      SCForest.N.fdArm par (depth H X z) z := by
    rw [hdx, hdz, hfdArm_get x s hdx, hfdArm_get z sR hdz]
    refine List.ext_getElem (by simp [hvs_len, hsR_def]; omega) fun r hr1 hr2 => ?_
    by_cases hrs : r ≤ s
    · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      rw [show s + 1 - 1 - r = s - r by omega, hpref_arm (s - r) (by omega)]
      congr 1; omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn]
      rw [harmz_at (r - (s + 1)) (by omega)]
      congr 1; omega
  exact ⟨s, hs, hcp_xz, hcp_zx, huxz, huzx, htrx, htrz, hdx, hdz, hpref_arm, harmz_at, hfe,
    hvs_tr, hfinset, hdisj, hvs_eq⟩

end paths

/-! ## Section 3: Topology of single-crossing paths (S8 distance and S11/S12 chord-touching) -/

section topo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The BFS forest graph `F_par` as a `SimpleGraph`. -/
private def pv_forestG (H : SimpleGraph V) (par : V → Option V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ IsForestEdge par s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

/-- The augmented forest `F_par ∪ {s(x, z)}` for a single chord `s(x, z)`. -/
private def pv_fPlusG (H : SimpleGraph V) (par : V → Option V) (x z : V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (IsForestEdge par s(u, v) ∨ s(u, v) = s(x, z))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

private lemma pv_single_forestEdge_treeRoot_eq {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {u v : V} (h : IsForestEdge par s(u, v)) :
    treeRoot H X par u = treeRoot H X par v := by
  obtain ⟨a, b, heq, hab⟩ := h
  have hroot : Rooted H X a ∧ a ∉ X := by
    by_contra hc
    have : a ∈ X ∨ ¬ Rooted H X a := by tauto
    have := (hpar a).2 this
    rw [hab] at this; simp at this
  obtain ⟨b', hb', _, hdep⟩ := (hpar a).1 hroot
  rw [hab] at hb'
  have hbb : b = b' := Option.some.inj hb'
  subst hbb
  have htr := SCForest.N.fd_treeRoot_step hab hdep
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact htr
  · exact htr.symm

private lemma pv_single_forestG_walk_treeRoot {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {u v : V}
    (p : (pv_forestG H par).Walk u v) : treeRoot H X par u = treeRoot H X par v := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (pv_single_forestEdge_treeRoot_eq hpar hadj.2).trans ih

private lemma pv_single_forestEdge_depth_ne {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {u v : V} (h : IsForestEdge par s(u, v))
    (hle : depth H X v ≤ depth H X u) : par u = some v := by
  obtain ⟨a, b, heq, hab⟩ := h
  have hroot : Rooted H X a ∧ a ∉ X := by
    by_contra hc
    have : a ∈ X ∨ ¬ Rooted H X a := by tauto
    have := (hpar a).2 this
    rw [hab] at this; simp at this
  obtain ⟨b', hb', _, hdep⟩ := (hpar a).1 hroot
  rw [hab] at hb'
  have hbb : b = b' := Option.some.inj hb'
  subst hbb
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · omega

/-- The BFS forest graph `F_par` is acyclic. -/
private lemma pv_single_forestG_acyclic {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) : (pv_forestG H par).IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  -- Pick a vertex of maximum depth on `c.support`
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.2 c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := exists_max_image c.support.toFinset (depth H X) hne
  have hws : w ∈ c.support := List.mem_toFinset.1 hw_mem
  -- Rotate the cycle to start at w
  let c' := c.rotate w hws
  have hc' : c'.IsCycle := hc.rotate hws
  have hc'ne : ¬ c'.Nil := hc'.not_nil
  have hadj1 : (pv_forestG H par).Adj w c'.snd := c'.adj_snd hc'ne
  have hadj2 : (pv_forestG H par).Adj c'.penultimate w := c'.adj_penultimate hc'ne
  have hsnd_mem : c'.snd ∈ c.support := by
    have : c'.snd ∈ c'.support := List.mem_of_mem_tail (c'.snd_mem_tail_support hc'ne)
    exact (c.mem_support_rotate_iff w hws).1 this
  have hpen_mem : c'.penultimate ∈ c.support := by
    have : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    exact (c.mem_support_rotate_iff w hws).1 this
  have hle1 : depth H X c'.snd ≤ depth H X w := hw_max _ (List.mem_toFinset.2 hsnd_mem)
  have hle2 : depth H X c'.penultimate ≤ depth H X w := hw_max _ (List.mem_toFinset.2 hpen_mem)
  have hp1 : par w = some c'.snd := pv_single_forestEdge_depth_ne hpar hadj1.2 hle1
  have hp2 : par w = some c'.penultimate :=
    pv_single_forestEdge_depth_ne hpar (by rw [Sym2.eq_swap]; exact hadj2.2) hle2
  rw [hp1] at hp2
  exact hc'.snd_ne_penultimate (Option.some.inj hp2)

/-- Adding one chord `s(x, z)` between different trees keeps the graph acyclic. -/
private lemma pv_single_fPlusG_acyclic {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x z : V} (hne : treeRoot H X par x ≠ treeRoot H X par z) :
    (pv_fPlusG H par x z).IsAcyclic := by
  intro u c hc
  by_cases he : s(x, z) ∈ c.edges
  · -- Directly walk through `c.edges` to find the dart crossing `s(x, z)`.
    have hfind : ∀ {a b : V} (p : (pv_fPlusG H par x z).Walk a b),
        s(x, z) ∈ p.edges →
        ∃ (v₁ v₂ : V) (h12 : (pv_fPlusG H par x z).Adj v₁ v₂)
          (p₁ : (pv_fPlusG H par x z).Walk a v₁) (p₂ : (pv_fPlusG H par x z).Walk v₂ b),
          s(v₁, v₂) = s(x, z) ∧ p = p₁.append (Walk.cons h12 p₂) := by
      intro a b p
      induction p with
      | nil => intro h; simp at h
      | @cons a b' c' hadj q ih =>
        intro hmem
        simp only [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact ⟨a, b', hadj, Walk.nil, q, heq.symm, rfl⟩
        · obtain ⟨v₁, v₂, h12, p₁, p₂, heq, rfl⟩ := ih hmem
          exact ⟨v₁, v₂, h12, Walk.cons hadj p₁, p₂, heq, rfl⟩
    obtain ⟨v₁, v₂, h12, p₁, p₂, hv12, hceq⟩ := hfind c he
    -- The walk `q := p₂.append p₁ : Walk v₂ v₁` does not use the edge `s(x, z)`
    let q : (pv_fPlusG H par x z).Walk v₂ v₁ := p₂.append p₁
    have hq_not : s(x, z) ∉ q.edges := by
      have hed_nd : c.edges.Nodup := hc.edges_nodup
      rw [hceq, Walk.edges_append, Walk.edges_cons] at hed_nd
      rw [List.nodup_append] at hed_nd
      obtain ⟨hnd1, hnd2, hdisj⟩ := hed_nd
      rw [List.nodup_cons] at hnd2
      rw [Walk.edges_append, List.mem_append, not_or]
      constructor
      · intro h; rw [← hv12] at h; exact hnd2.1 h
      · intro h; exact hdisj s(v₁, v₂) (hv12.symm ▸ h) s(v₁, v₂) List.mem_cons_self rfl
    -- Every edge of `q` is in `pv_forestG H par`
    have hq_lift : ∀ {a b : V} (w : (pv_fPlusG H par x z).Walk a b),
        s(x, z) ∉ w.edges → ∃ w' : (pv_forestG H par).Walk a b, True := by
      intro a b w
      induction w with
      | nil => intro _; exact ⟨Walk.nil, trivial⟩
      | @cons a b' c' hadj r ih =>
        intro hnot
        simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hfe : IsForestEdge par s(a, b') := by
          rcases hadj.2 with h | h
          · exact h
          · exact absurd h.symm hnot.1
        obtain ⟨r', _⟩ := ih hnot.2
        exact ⟨Walk.cons ⟨hadj.1, hfe⟩ r', trivial⟩
    obtain ⟨q', _⟩ := hq_lift q hq_not
    have htr := pv_single_forestG_walk_treeRoot hpar q'
    rcases Sym2.eq_iff.1 hv12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne htr.symm
    · exact hne htr
  · -- `c` uses no `s(x, z)`, so it lifts to a cycle in `pv_forestG H par`
    have hlift : ∀ {a b : V} (w : (pv_fPlusG H par x z).Walk a b),
        s(x, z) ∉ w.edges →
        ∃ w' : (pv_forestG H par).Walk a b, w'.support = w.support ∧ w'.edges = w.edges := by
      intro a b w
      induction w with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons a b' c' hadj r ih =>
        intro hnot
        simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hfe : IsForestEdge par s(a, b') := by
          rcases hadj.2 with h | h
          · exact h
          · exact absurd h.symm hnot.1
        obtain ⟨r', hr1, hr2⟩ := ih hnot.2
        have hadjF : (pv_forestG H par).Adj a b' := ⟨hadj.1, hfe⟩
        exact ⟨Walk.cons hadjF r', by rw [Walk.support_cons, Walk.support_cons, hr1],
          by rw [Walk.edges_cons, Walk.edges_cons, hr2]⟩
    obtain ⟨c', hc's, hc'e⟩ := hlift c he
    have hc'_cyc : c'.IsCycle := by
      have htrail : c'.IsTrail := ⟨by rw [hc'e]; exact hc.edges_nodup⟩
      have hne : c' ≠ Walk.nil := by
        intro hnil
        have hlen1 : c'.support.length = 1 := by rw [hnil]; rfl
        rw [hc's, Walk.length_support] at hlen1
        have := hc.three_le_length; omega
      have hnd : c'.support.tail.Nodup := by
        rw [hc's]; exact hc.support_nodup
      exact ⟨⟨htrail, hne⟩, hnd⟩
    exact pv_single_forestG_acyclic hpar c' hc'_cyc

/-- Walk crossing lemma: if `P` is false at the start and true at the end, some edge crosses. -/
private lemma pv_single_walk_cross {G : SimpleGraph V} (P : V → Prop) :
    ∀ {a b : V} (p : G.Walk a b), ¬ P a → P b →
      ∃ u v : V, u ∈ p.support ∧ v ∈ p.support ∧ G.Adj u v ∧ ¬ P u ∧ P v
  | _, _, Walk.nil, hna, hb => absurd hb hna
  | a, _, Walk.cons (v := b') hadj q, hna, hb => by
    by_cases hPb : P b'
    · exact ⟨a, b', Walk.start_mem_support _,
        List.mem_cons_of_mem a (Walk.start_mem_support _), hadj, hna, hPb⟩
    · obtain ⟨u, v, hu, hv, huv, hnu, hpv⟩ := pv_single_walk_cross P q hPb hb
      exact ⟨u, v, List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv, huv, hnu, hpv⟩

/-- **Lemma 3A (S8 distance)**: on a single-crossing path between `i, j ∈ Y'` with chord `s(x, z)`,
every simple path in `H[T_h]` (`T_h ⊆ J`) from a vertex `v` in tree `i` or `j` to `Ch = Y' \ {i, j}`
crosses `W_* \ {x, z}` and then travels distance `≥ m` to `Ch` under `ChordFar m`. -/
private lemma pv_single_pathFar_of_chordFar {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {J Y' : Finset V} (hY'X : Y' ⊆ X) {i j x z : V} (hij : i ≠ j)
    (htrx : treeRoot H X par x = i) (htrz : treeRoot H X par z = j)
    {m : ℕ} (hCF : ChordFar H X par Y' m)
    {T : Finset V} (hTJ : T ⊆ J) {v : V}
    (hv_tr : treeRoot H X par v = i ∨ treeRoot H X par v = j) :
    let Ch := (Y'.erase i).erase j
    let B := wStar H X par J \ {x, z}
    (setEDist H v B = ⊤ → ∀ M : ℕ, PathFar H T v Ch M) ∧
    (setEDist H v B ≠ ⊤ → PathFar H T v Ch ((setEDist H v B).toNat + m)) := by
  classical
  intro Ch B
  have hmain : ∀ r ∈ Ch, ∀ p : H.Walk v r, p.IsPath → (∀ w ∈ p.support, w ∈ T) →
      setEDist H v B ≠ ⊤ ∧ (setEDist H v B).toNat + m ≤ p.length := by
    intro r hr p hp hsupp
    have hr_ne_j : r ≠ j := (mem_erase.1 hr).1
    have hr_ne_i : r ≠ i := (mem_erase.1 (mem_erase.1 hr).2).1
    have hrY' : r ∈ Y' := (mem_erase.1 (mem_erase.1 hr).2).2
    have hrX : r ∈ X := hY'X hrY'
    have htr_r : treeRoot H X par r = r := by
      simp [treeRoot, SCForest.N.fd_depth_mem hrX]
    let P : V → Prop := fun u => treeRoot H X par u ≠ i ∧ treeRoot H X par u ≠ j
    have hnv : ¬ P v := by intro h; rcases hv_tr with h1 | h2; exact h.1 h1; exact h.2 h2
    have hpr : P r := by simp only [P, htr_r]; exact ⟨hr_ne_i, hr_ne_j⟩
    obtain ⟨u₁, u₂, hu₁, hu₂, hadj, hnu₁, hpu₂⟩ := pv_single_walk_cross P p hnv hpr
    -- `u₁, u₂` are rooted (connected to `r ∈ X` via `p`)
    have hu₂_root : Rooted H X u₂ := ⟨r, hrX, ⟨p.dropUntil u₂ hu₂⟩⟩
    have hu₁_root : Rooted H X u₁ := SCForest.N.fd_rooted_of_adj hu₂_root hadj
    -- `s(u₁, u₂)` cannot be a forest edge since `treeRoot` changes
    have htr_ne : treeRoot H X par u₁ ≠ treeRoot H X par u₂ := by
      intro heq
      apply hnu₁
      dsimp only [P]
      rw [heq]; exact hpu₂
    have hchord : s(u₁, u₂) ∈ chords H X par := by
      rcases pv_single_forestEdge_or_chord hadj hu₁_root hu₂_root with hfe | hc
      · exact absurd (pv_single_forestEdge_treeRoot_eq hpar hfe) htr_ne
      · exact hc
    have hu₁J : u₁ ∈ J := hTJ (hsupp u₁ hu₁)
    have hu₂J : u₂ ∈ J := hTJ (hsupp u₂ hu₂)
    have hu₂_wStar : u₂ ∈ wStar H X par J := by
      rw [wStar, mem_filter]
      refine ⟨mem_univ _, s(u₁, u₂), hchord, fun w hw => ?_, Sym2.mem_mk_right _ _⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
    have hu₂_B : u₂ ∈ B := by
      rw [mem_sdiff]
      refine ⟨hu₂_wStar, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hpu₂.1 (h ▸ htrx), fun h => hpu₂.2 (h ▸ htrz)⟩
    -- Split `p` at `u₂`
    have hlen_split : (p.takeUntil u₂ hu₂).length + (p.dropUntil u₂ hu₂).length = p.length := by
      have hspec := p.take_spec hu₂
      rw [← Walk.length_append, hspec]
    have hed1 : setEDist H v B ≤ ((p.takeUntil u₂ hu₂).length : ℕ∞) :=
      le_trans (SCArms.N.a7_unus_setEDist_le hu₂_B) (SimpleGraph.edist_le (p.takeUntil u₂ hu₂))
    have hne_top : setEDist H v B ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed1
    have hd1 : (setEDist H v B).toNat ≤ (p.takeUntil u₂ hu₂).length :=
      ENat.toNat_le_of_le_natCast hed1
    have hd2 : m ≤ (p.dropUntil u₂ hu₂).length := by
      have := hCF r hrY' s(u₁, u₂) hchord u₂ (Sym2.mem_mk_right _ _) (p.dropUntil u₂ hu₂).reverse
      simpa using this
    exact ⟨hne_top, by omega⟩
  refine ⟨fun htop M r hr p hp hsupp => absurd htop (hmain r hr p hp hsupp).1,
    fun _ r hr p hp hsupp => (hmain r hr p hp hsupp).2⟩

/-- **Lemma 3B (S11/S12 chord-touching)**: along a single-crossing path `Γ = (v_0, …, v_k)` with
chord `s(x, z)`, every simple path `γ` in `H[J]` from `v_h` to `w ∈ D_h` avoiding `v_{h-1}` either
hits `B = W_* \ {x, z}` or ends at a neighbor of `B`; hence `d_B(v_h) + d_B(w) ≤ |γ| + 2`. -/
private lemma pv_single_deletion_path_near_B {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {J : Finset V} {vs : List V} (hnd : vs.Nodup) (hch : vs.IsChain H.Adj)
    {s : ℕ} (hs : s + 1 < vs.length)
    (hfe : ∀ r : ℕ, ∀ hr : r + 1 < vs.length, r ≠ s →
      IsForestEdge par s(vs[r]'(by omega), vs[r + 1]'(by omega)))
    (hroot_vs : ∀ r : ℕ, ∀ hr : r < vs.length, Rooted H X (vs[r]'hr) ∧ vs[r]'hr ∈ J)
    (htr_ne : treeRoot H X par (vs[s]'(by omega)) ≠ treeRoot H X par (vs[s + 1]'(by omega)))
    {h : ℕ} (hh : h + 1 < vs.length)
    {w : V} (hwJ : w ∈ J) (hw_ne_vh : w ≠ vs[h + 1]'hh) (hw_ne_prev : w ≠ vs[h]'(by omega))
    (hw_del : ∃ r : ℕ, ∃ hr : r ≤ h,
      w = vs[r]'(by omega) ∨ H.Adj (vs[r]'(by omega)) w)
    {γ : H.Walk (vs[h + 1]'hh) w} (hγ_path : γ.IsPath)
    (hγ_J : ∀ u ∈ γ.support, u ∈ J)
    (hγ_avoid : vs[h]'(by omega) ∉ γ.support) :
    let x := vs[s]'(by omega)
    let z := vs[s + 1]'(by omega)
    let B := wStar H X par J \ {x, z}
    setEDist H (vs[h + 1]'hh) B ≠ ⊤ ∧ setEDist H w B ≠ ⊤ ∧
      (setEDist H (vs[h + 1]'hh) B).toNat + (setEDist H w B).toNat ≤ γ.length + 2 := by
  classical
  set x := vs[s]'(by omega)
  set z := vs[s + 1]'(by omega)
  set B := wStar H X par J \ {x, z}
  -- First show `∃ u ∈ B, u ∈ γ.support ∨ H.Adj w u`
  have hex : ∃ u ∈ B, u ∈ γ.support ∨ H.Adj w u := by
    by_contra hno
    push Not at hno
    -- Helper: any edge `s(a, b)` in `H` with `a, b ∈ J` rooted and `a, b ∉ B` must lie in `pv_fPlusG`
    have hedge_fp : ∀ {a b : V}, H.Adj a b → Rooted H X a → Rooted H X b →
        a ∈ J → b ∈ J → a ∉ B → b ∉ B → (pv_fPlusG H par x z).Adj a b := by
      intro a b hab haR hbR haJ hbJ haB hbB
      refine ⟨hab, ?_⟩
      rcases pv_single_forestEdge_or_chord hab haR hbR with hfe' | hc
      · exact Or.inl hfe'
      · right
        have haW : a ∈ wStar H X par J := by
          rw [wStar, mem_filter]
          refine ⟨mem_univ _, s(a, b), hc, fun u hu => ?_, Sym2.mem_mk_left _ _⟩
          rcases Sym2.mem_iff.1 hu with rfl | rfl <;> assumption
        have hbW : b ∈ wStar H X par J := by
          rw [wStar, mem_filter]
          refine ⟨mem_univ _, s(a, b), hc, fun u hu => ?_, Sym2.mem_mk_right _ _⟩
          rcases Sym2.mem_iff.1 hu with rfl | rfl <;> assumption
        have ha_xz : a = x ∨ a = z := by
          by_contra h; push Not at h
          exact haB (mem_sdiff.2 ⟨haW, by simp [h.1, h.2]⟩)
        have hb_xz : b = x ∨ b = z := by
          by_contra h; push Not at h
          exact hbB (mem_sdiff.2 ⟨hbW, by simp [h.1, h.2]⟩)
        have hab_ne : a ≠ b := hab.ne
        rcases ha_xz with rfl | rfl <;> rcases hb_xz with rfl | rfl
        · exact absurd rfl hab_ne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab_ne
    -- Every vertex of `γ` is rooted
    have hγ_root : ∀ u ∈ γ.support, Rooted H X u := fun u hu =>
      ⟨(hroot_vs (h + 1) hh).1.choose, (hroot_vs (h + 1) hh).1.choose_spec.1,
        SimpleGraph.Reachable.trans ⟨(γ.takeUntil u hu).reverse⟩
          (hroot_vs (h + 1) hh).1.choose_spec.2⟩
    -- Lift `γ` to `pv_fPlusG H par x z`
    have hlift_γ : ∀ {a b : V} (p : H.Walk a b),
        (∀ u ∈ p.support, Rooted H X u ∧ u ∈ J ∧ u ∉ B) →
        ∃ p' : (pv_fPlusG H par x z).Walk a b, p'.support = p.support := by
      intro a b p
      induction p with
      | nil => intro _; exact ⟨Walk.nil, rfl⟩
      | @cons a b' c' hadj q ih =>
        intro hp
        have ha := hp a (Walk.start_mem_support _)
        have hb := hp b' (List.mem_cons_of_mem a (Walk.start_mem_support _))
        obtain ⟨q', hq'⟩ := ih (fun u hu => hp u (List.mem_cons_of_mem a hu))
        exact ⟨Walk.cons (hedge_fp hadj ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2) q', by simp [hq']⟩
    obtain ⟨γ_F, hγF_supp⟩ := hlift_γ γ (fun u hu =>
      ⟨hγ_root u hu, hγ_J u hu, fun huB => (hno u huB).1 hu⟩)
    have hγF_path : γ_F.IsPath := by
      rw [Walk.isPath_def, hγF_supp]; exact hγ_path.support_nodup
    -- Build the reversed subpath of `vs` from `h + 1` down to any `r ≤ h` in `pv_fPlusG`
    have hsubpath : ∀ (r : ℕ) (hr : r ≤ h),
        ∃ p : (pv_fPlusG H par x z).Walk (vs[h + 1]'hh) (vs[r]'(by omega)),
          p.support = ((vs.take (h + 2)).drop r).reverse := by
      intro r hr
      set seg := ((vs.take (h + 2)).drop r).reverse with hseg_def
      have hseg_len : seg.length = h + 2 - r := by
        simp [hseg_def, List.length_reverse, List.length_drop, List.length_take]
        omega
      have hseg_get : ∀ t : ℕ, ∀ ht : t < seg.length,
          seg[t]'ht = vs[h + 1 - t]'(by omega) := by
        intro t ht
        simp only [hseg_def, List.getElem_reverse, List.getElem_drop, List.getElem_take]
        congr 1
        simp only [List.length_drop, List.length_take]
        omega
      have hseg_ne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hseg_head : seg = (vs[h + 1]'hh) :: seg.tail := by
        cases hsc : seg with
        | nil => exact absurd hsc hseg_ne
        | cons a rest =>
          have ha : a = vs[h + 1]'hh := by
            have := hseg_get 0 (by omega)
            simpa [hsc] using this
          simp [ha]
      have hseg_ch : seg.IsChain (pv_fPlusG H par x z).Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        rw [hseg_get t (by omega), hseg_get (t + 1) ht]
        have hidx1 : h + 1 - (t + 1) = h - t := by omega
        have hidx2 : h - t + 1 = h + 1 - t := by omega
        have hadj : H.Adj (vs[h + 1 - (t + 1)]'(by omega)) (vs[h + 1 - t]'(by omega)) := by
          have := List.isChain_iff_getElem.1 hch (h - t) (by omega)
          simpa only [hidx1, hidx2] using this
        refine ⟨hadj.symm, ?_⟩
        by_cases hts : h - t = s
        · right
          rw [Sym2.eq_swap]
          have h1e : vs[h + 1 - (t + 1)]'(by omega) = x := by
            show vs[h + 1 - (t + 1)]'(by omega) = vs[s]'(by omega); congr 1; omega
          have h2e : vs[h + 1 - t]'(by omega) = z := by
            show vs[h + 1 - t]'(by omega) = vs[s + 1]'(by omega); congr 1; omega
          rw [h1e, h2e]
        · left
          rw [Sym2.eq_swap]
          have := hfe (h - t) (by omega) hts
          simpa only [hidx1, hidx2] using this
      have hseg_last : seg.getLast hseg_ne = vs[r]'(by omega) := by
        rw [List.getLast_eq_getElem, hseg_get (seg.length - 1) (by omega)]
        congr 1; omega
      have hch' : ((vs[h + 1]'hh) :: seg.tail).IsChain (pv_fPlusG H par x z).Adj := by
        rwa [← hseg_head]
      have hlast' : ((vs[h + 1]'hh) :: seg.tail).getLast (List.cons_ne_nil _ _) =
          vs[r]'(by omega) := by
        simpa only [← hseg_head] using hseg_last
      obtain ⟨p, hp⟩ := pv_single_walk_of_chain (vs[h + 1]'hh) (vs[r]'(by omega)) seg.tail
        hch' hlast'
      exact ⟨p, by rw [hp, ← hseg_head]⟩
    have hacyc := pv_single_fPlusG_acyclic hpar htr_ne
    -- Either `w` appears among `vs[0..h]` or `w` does not appear among `vs[0..h]`
    by_cases hw_in : ∃ r : ℕ, ∃ hr : r ≤ h, w = vs[r]'(by omega)
    · obtain ⟨r, hr, hwr⟩ := hw_in
      obtain ⟨p, hp⟩ := hsubpath r hr
      have hp_nd : p.support.Nodup := by
        rw [hp]
        exact List.nodup_reverse.2 hnd.take.drop
      have hp_copy_path : (p.copy rfl hwr.symm).IsPath :=
        (p.copy rfl hwr.symm).isPath_def.2 (by rw [Walk.support_copy]; exact hp_nd)
      have hp_eq : γ_F = p.copy rfl hwr.symm :=
        congrArg Subtype.val
          ((hacyc.subsingleton_path (vs[h + 1]'hh) w).elim ⟨γ_F, hγF_path⟩
            ⟨p.copy rfl hwr.symm, hp_copy_path⟩)
      have hvh_in : vs[h]'(by omega) ∈ p.support := by
        rw [hp, List.mem_reverse]
        have hlt : h - r < ((vs.take (h + 2)).drop r).length := by
          simp only [List.length_drop, List.length_take]; omega
        have hget : ((vs.take (h + 2)).drop r)[h - r]'hlt = vs[h]'(by omega) := by
          simp only [List.getElem_drop, List.getElem_take]
          congr 1; omega
        rw [← hget]
        exact List.getElem_mem hlt
      have hvh_in_γ : vs[h]'(by omega) ∈ γ.support := by
        rw [← hγF_supp, hp_eq, Walk.support_copy]
        exact hvh_in
      exact hγ_avoid hvh_in_γ
    · push Not at hw_in
      obtain ⟨r, hr, hwr⟩ := hw_del
      have hadj_rw : H.Adj (vs[r]'(by omega)) w := hwr.resolve_left (hw_in r hr)
      -- Show `s(vs[r], w)` lies in `pv_fPlusG`
      have hvr_notB : vs[r]'(by omega) ∉ B := fun hB => (hno _ hB).2 hadj_rw.symm
      have hw_notB : w ∉ B := fun hB => (hno _ hB).1 γ.end_mem_support
      have hw_root : Rooted H X w := hγ_root w γ.end_mem_support
      have hadj_fp : (pv_fPlusG H par x z).Adj (vs[r]'(by omega)) w :=
        hedge_fp hadj_rw (hroot_vs r (by omega)).1 hw_root (hroot_vs r (by omega)).2 hwJ
          hvr_notB hw_notB
      obtain ⟨p, hp⟩ := hsubpath r hr
      let q := p.concat hadj_fp
      have hw_not_p : w ∉ p.support := by
        rw [hp, List.mem_reverse]
        intro hmem
        obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem
        simp only [List.length_drop, List.length_take] at ht
        simp only [List.getElem_drop, List.getElem_take] at hget
        by_cases htr1 : r + t ≤ h
        · exact hw_in (r + t) htr1 hget.symm
        · have : r + t = h + 1 := by omega
          exact hw_ne_vh (by simpa [this] using hget.symm)
      have hp_path : p.IsPath :=
        p.isPath_def.2 (by rw [hp]; exact List.nodup_reverse.2 hnd.take.drop)
      have hq_path : q.IsPath := hp_path.concat hw_not_p hadj_fp
      have hq_eq : γ_F = q := congrArg Subtype.val
        ((hacyc.subsingleton_path (vs[h + 1]'hh) w).elim ⟨γ_F, hγF_path⟩ ⟨q, hq_path⟩)
      have hvh_in : vs[h]'(by omega) ∈ p.support := by
        rw [hp, List.mem_reverse]
        have hlt : h - r < ((vs.take (h + 2)).drop r).length := by
          simp only [List.length_drop, List.length_take]; omega
        have hget : ((vs.take (h + 2)).drop r)[h - r]'hlt = vs[h]'(by omega) := by
          simp only [List.getElem_drop, List.getElem_take]
          congr 1; omega
        rw [← hget]
        exact List.getElem_mem hlt
      have hvh_in_γ : vs[h]'(by omega) ∈ γ.support := by
        rw [← hγF_supp, hq_eq]
        exact Walk.support_subset_support_concat p hadj_fp hvh_in
      exact hγ_avoid hvh_in_γ
  -- Deduce distance bound from `u ∈ B`
  obtain ⟨u, huB, hu_case⟩ := hex
  rcases hu_case with hu_supp | hu_adj
  · have hlen : (γ.takeUntil u hu_supp).length + (γ.dropUntil u hu_supp).length = γ.length := by
      rw [← Walk.length_append, γ.take_spec hu_supp]
    have hed1 : setEDist H (vs[h + 1]'hh) B ≤ ((γ.takeUntil u hu_supp).length : ℕ∞) :=
      le_trans (SCArms.N.a7_unus_setEDist_le huB) (SimpleGraph.edist_le (γ.takeUntil u hu_supp))
    have hed2 : setEDist H w B ≤ ((γ.dropUntil u hu_supp).length : ℕ∞) := by
      refine le_trans (SCArms.N.a7_unus_setEDist_le huB) ?_
      have := SimpleGraph.edist_le (γ.dropUntil u hu_supp).reverse
      simpa using this
    have hne1 : setEDist H (vs[h + 1]'hh) B ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed1
    have hne2 : setEDist H w B ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed2
    have hd1 : (setEDist H (vs[h + 1]'hh) B).toNat ≤ (γ.takeUntil u hu_supp).length :=
      ENat.toNat_le_of_le_natCast hed1
    have hd2 : (setEDist H w B).toNat ≤ (γ.dropUntil u hu_supp).length :=
      ENat.toNat_le_of_le_natCast hed2
    exact ⟨hne1, hne2, by change (setEDist H (vs[h + 1]'hh) B).toNat + (setEDist H w B).toNat ≤ _; omega⟩
  · have hed2 : setEDist H w B ≤ (1 : ℕ∞) :=
      le_trans (SCArms.N.a7_unus_setEDist_le huB) (le_of_eq (edist_eq_one_iff_adj.2 hu_adj))
    have hed1 : setEDist H (vs[h + 1]'hh) B ≤ ((γ.length + 1 : ℕ) : ℕ∞) := by
      refine le_trans (SCArms.N.a7_unus_setEDist_le huB) ?_
      have := SimpleGraph.edist_le (γ.concat hu_adj)
      simpa using this
    have hne1 : setEDist H (vs[h + 1]'hh) B ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed1
    have hne2 : setEDist H w B ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed2
    have hd1 : (setEDist H (vs[h + 1]'hh) B).toNat ≤ γ.length + 1 :=
      ENat.toNat_le_of_le_natCast hed1
    have hd2 : (setEDist H w B).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast (by simpa using hed2)
    exact ⟨hne1, hne2, by change (setEDist H (vs[h + 1]'hh) B).toNat + (setEDist H w B).toNat ≤ _; omega⟩

end topo

/-! ## Section 4: `(S12)` — Log occupancy change under deletion via MVT + `powered_contraction` + `psh_uniform` -/

section s12

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-step MVT for `CriticalCounting.angF` along a segment in `[0, A₀]^d`. -/
private lemma pv_single_angF_mvt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : lam ≤ lamc d) (z₁ z₂ : Fin d → ℝ)
    (hz₁ : ∀ i, 0 ≤ z₁ i ∧ z₁ i ≤ am_A0 d) (hz₂ : ∀ i, 0 ≤ z₂ i ∧ z₂ i ≤ am_A0 d) :
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1 - 1 / (1 + lamc d)) ∧
      (∀ i, z₁ i = 0 → z₂ i = 0 → p i = 0) ∧
      |CriticalCounting.angF lam z₂ - CriticalCounting.angF lam z₁| ≤
        ∑ i : Fin d, Real.sqrt (parentOcc lam p * p i) * |z₂ i - z₁ i| := by
  let δ : Fin d → ℝ := fun i => z₂ i - z₁ i
  let f : ℝ → ℝ := fun t => CriticalCounting.angF lam (fun i => z₁ i + t * δ i)
  have hderiv : ∀ t : ℝ, HasDerivAt f
      ((Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (z₁ i + t * δ i))⁻¹) ^ 2))⁻¹ *
        (Real.sqrt lam * ((∏ i, (Real.cosh (z₁ i + t * δ i))⁻¹) *
          -∑ i, Real.tanh (z₁ i + t * δ i) * δ i))) t :=
    CriticalCounting.hasDerivAt_angF_line lam z₁ δ
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one hcont
    (fun t _ => hderiv t)
  have hθ0 : 0 ≤ θ := hθ_mem.1.le
  have hθ1 : θ ≤ 1 := hθ_mem.2.le
  let zθ : Fin d → ℝ := fun i => z₁ i + θ * δ i
  let pθ : Fin d → ℝ := fun i => Real.tanh (zθ i) ^ 2
  have hzθ_rng : ∀ i, 0 ≤ zθ i ∧ zθ i ≤ am_A0 d := by
    intro i
    have heq : zθ i = (1 - θ) * z₁ i + θ * z₂ i := by simp only [zθ, δ]; ring
    rw [heq]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (hz₁ i).1) (mul_nonneg hθ0 (hz₂ i).1)
    · calc (1 - θ) * z₁ i + θ * z₂ i ≤ (1 - θ) * am_A0 d + θ * am_A0 d :=
            add_le_add (mul_le_mul_of_nonneg_left (hz₁ i).2 (by linarith))
              (mul_le_mul_of_nonneg_left (hz₂ i).2 hθ0)
        _ = am_A0 d := by ring
  have hpθ_rng : ∀ i, 0 ≤ pθ i ∧ pθ i ≤ 1 - 1 / (1 + lamc d) := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    have h1sub : 1 - pθ i = ((Real.cosh (zθ i))⁻¹) ^ 2 :=
      CriticalCounting.one_sub_tanh_sq (zθ i)
    have hcosh : Real.cosh (zθ i) ^ 2 ≤ 1 + lamc d := by
      rw [← cs_cosh_A0_sq hd]
      have hcle : Real.cosh (zθ i) ≤ Real.cosh (am_A0 d) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (hzθ_rng i).1,
          abs_of_nonneg (cs_A0_pos hd).le]
        exact (hzθ_rng i).2
      exact pow_le_pow_left₀ (Real.cosh_pos _).le hcle 2
    have hinv : 1 / (1 + lamc d) ≤ 1 - pθ i := by
      rw [h1sub, inv_pow, one_div]
      exact inv_anti₀ (by positivity) hcosh
    linarith
  have hpθ_zero : ∀ i, z₁ i = 0 → z₂ i = 0 → pθ i = 0 := by
    intro i h1 h2; simp [pθ, zθ, δ, h1, h2]
  -- Relate the derivative prefactor to `Real.sqrt (parentOcc lam pθ)`
  set P := ∏ i, (Real.cosh (zθ i))⁻¹ with hP_def
  have hP_pos : 0 < P := prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
  set S := Real.sqrt lam * P with hS_def
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP_pos.le
  have hU : ∏ i, (1 - pθ i)⁻¹ = P⁻¹ ^ 2 := by
    rw [inv_pow, ← prod_pow, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [CriticalCounting.one_sub_tanh_sq, inv_pow, inv_inv]
  have hS_sq : S ^ 2 / (1 + S ^ 2) = parentOcc lam pθ := by
    unfold parentOcc
    rw [hU, hS_def, mul_pow, Real.sq_sqrt hl0, inv_pow]
    have hP2 : P ^ 2 ≠ 0 := (pow_pos hP_pos 2).ne'
    field_simp
  have hpref : (Real.sqrt (1 + S ^ 2))⁻¹ * S = Real.sqrt (parentOcc lam pθ) := by
    have hL0 : 0 ≤ (Real.sqrt (1 + S ^ 2))⁻¹ * S := by positivity
    rw [← hS_sq, ← Real.sqrt_sq hL0]
    congr 1
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  have hf_diff : f 1 - f 0 = CriticalCounting.angF lam z₂ - CriticalCounting.angF lam z₁ := by
    simp [f, δ]
  have hslope : CriticalCounting.angF lam z₂ - CriticalCounting.angF lam z₁ =
      -((Real.sqrt (1 + S ^ 2))⁻¹ * S) * ∑ i, Real.tanh (zθ i) * δ i := by
    rw [← hf_diff]
    have := hθ_eq
    rw [sub_zero, div_one] at this
    rw [← this]
    change (Real.sqrt (1 + S ^ 2))⁻¹ * (Real.sqrt lam * (P * -∑ i, Real.tanh (zθ i) * δ i)) = _
    rw [hS_def]; ring
  refine ⟨pθ, hpθ_rng, hpθ_zero, ?_⟩
  rw [hslope, neg_mul, abs_neg, abs_mul, hpref, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (parentOcc lam pθ) * |∑ i, Real.tanh (zθ i) * δ i|
      ≤ Real.sqrt (parentOcc lam pθ) * ∑ i, |Real.tanh (zθ i) * δ i| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ = ∑ i, Real.sqrt (parentOcc lam pθ * pθ i) * |δ i| := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have ht0 : 0 ≤ Real.tanh (zθ i) := cs_tanh_nonneg (hzθ_rng i).1
        have hp_nn : 0 ≤ parentOcc lam pθ := by
          rw [← hS_sq]; positivity
        rw [abs_mul, abs_of_nonneg ht0, Real.sqrt_mul hp_nn, show Real.sqrt (pθ i) =
          Real.tanh (zθ i) from Real.sqrt_sq ht0]
        ring

private lemma pv_single_kids_inter (A R₁ : Finset V) (l : List V) :
    SCGen.kids (A ∩ R₁) l = (SCGen.kids A l).map (fun p => (p.1 ∩ R₁, p.2)) := by
  induction l generalizing A with
  | nil => rfl
  | cons u l ih =>
    have he : (A ∩ R₁).erase u = (A.erase u) ∩ R₁ := by
      ext x; simp only [mem_erase, mem_inter]; tauto
    simp only [SCGen.kids, List.map_cons, he, ih]

private lemma pv_single_sdiff_ord_inter {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (U R₁ : Finset V) (w : V) :
    ((U ∩ R₁).erase w) \ (ord U w).toFinset = delN H (U ∩ R₁) w := by
  ext x
  have h := (hord U w).2 x
  simp only [mem_sdiff, mem_erase, mem_inter, List.mem_toFinset, h, delN, mem_filter]
  tauto

/-- `opState` along a word of length `m` shrinks the vertex set by at least `m`. -/
private lemma pv_single_opState_card_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q → q.1.card + γ.length ≤ p.1.card
  | [], p, q, _, h => by simp only [SCGen.opState, Option.some.injEq] at h; subst h; simp
  | k :: γ, p, q, hp, h => by
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hsub := (SCGen.mem_kids hmem).1
      have hroot : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have ih := pv_single_opState_card_le hord γ p' q hroot h
      have hcard : p'.1.card + 1 ≤ p.1.card := by
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hp] at h1
        have := card_pos.2 ⟨p.2, hp⟩
        omega
      simp only [List.length_cons]
      omega

/-- The vertex list visited by `opState` along `γ` (starting with `p.2`). -/
private def pv_wordVerts {d : ℕ} (ord : Finset V → V → List V) :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => p.2 :: pv_wordVerts ord p' γ
      | none => [p.2]

private lemma pv_single_wordVerts_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q →
      let c := pv_wordVerts ord p γ
      c.length = γ.length + 1 ∧ c.head? = some p.2 ∧ c.getLast? = some q.2 ∧
      c.Nodup ∧ c.IsChain (SCClkRows.restr H p.1).Adj ∧ (∀ v ∈ c, v ∈ p.1)
  | [], p, q, hp, h => by
    simp only [SCGen.opState, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, List.isChain_singleton _, fun v hv => ?_⟩
    simp only [pv_wordVerts, List.mem_singleton] at hv; exact hv ▸ hp
  | k :: γ, p, q, hp, h => by
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      obtain ⟨hsub, hp'ord⟩ := SCGen.mem_kids hmem
      have hroot : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have hadj : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hp'ord).2.2
      obtain ⟨hlen, hhead, hlast, hnd, hch, hmemp'⟩ :=
        pv_single_wordVerts_spec hord γ p' q hroot h
      have hsubp : p'.1 ⊆ p.1 := hsub.trans (erase_subset _ _)
      have hcw : pv_wordVerts ord p (k :: γ) = p.2 :: pv_wordVerts ord p' γ := by
        simp [pv_wordVerts, hk]
      have hne' : pv_wordVerts ord p' γ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead_cons : ∃ rest, pv_wordVerts ord p' γ = p'.2 :: rest := by
        cases hc : pv_wordVerts ord p' γ with
        | nil => exact absurd hc hne'
        | cons a rest =>
          rw [hc, List.head?_cons, Option.some.injEq] at hhead
          exact ⟨rest, by rw [hhead]⟩
      obtain ⟨rest, hrest⟩ := hhead_cons
      rw [hcw]
      refine ⟨by simp [hlen], rfl, by rw [hrest, List.getLast?_cons_cons, ← hrest, hlast], ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
        exact (mem_erase.1 (hsub (hmemp' _ hm))).1 rfl
      · rw [hrest] at hch ⊢
        refine List.isChain_cons_cons.2 ⟨⟨hadj, hp, hsubp hroot⟩, ?_⟩
        exact hch.imp (fun a b hab => ⟨hab.1, hsubp hab.2.1, hsubp hab.2.2⟩)
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hp
        · exact hsubp (hmemp' v hv)

private lemma pv_single_wordVerts_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ₁ γ₂ : List (Fin d)) (p : Finset V × V),
      (SCGen.opState ord p γ₁).isSome → (SCGen.opState ord p γ₂).isSome →
      pv_wordVerts ord p γ₁ = pv_wordVerts ord p γ₂ → γ₁ = γ₂
  | [], [], _, _, _, _ => rfl
  | [], k :: γ₂, p, _, h2, heq => by
    simp only [SCGen.opState] at h2
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h2; simp at h2
    | some p' =>
      rw [hk] at h2
      have hne : pv_wordVerts ord p' γ₂ ≠ [] := by
        cases γ₂ with
        | nil => simp [pv_wordVerts]
        | cons _ _ =>
          unfold pv_wordVerts
          split <;> simp
      simp only [pv_wordVerts, hk, List.cons.injEq] at heq
      exact absurd heq.2.symm hne
  | k :: γ₁, [], p, h1, _, heq => by
    simp only [SCGen.opState] at h1
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h1; simp at h1
    | some p' =>
      rw [hk] at h1
      have hne : pv_wordVerts ord p' γ₁ ≠ [] := by
        cases γ₁ with
        | nil => simp [pv_wordVerts]
        | cons _ _ =>
          unfold pv_wordVerts
          split <;> simp
      simp only [pv_wordVerts, hk, List.cons.injEq] at heq
      exact absurd heq.2 hne
  | k₁ :: γ₁, k₂ :: γ₂, p, h1, h2, heq => by
    simp only [SCGen.opState] at h1 h2
    cases hk1 : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
    | none => rw [hk1] at h1; simp at h1
    | some p₁ =>
      cases hk2 : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
      | none => rw [hk2] at h2; simp at h2
      | some p₂ =>
        rw [hk1] at h1; rw [hk2] at h2
        simp only [pv_wordVerts, hk1, hk2, List.cons.injEq] at heq
        have hp1_head : (pv_wordVerts ord p₁ γ₁).head? = some p₁.2 := by
          cases γ₁ with
          | nil => rfl
          | cons _ _ => unfold pv_wordVerts; split <;> rfl
        have hp2_head : (pv_wordVerts ord p₂ γ₂).head? = some p₂.2 := by
          cases γ₂ with
          | nil => rfl
          | cons _ _ => unfold pv_wordVerts; split <;> rfl
        have hp_snd : p₁.2 = p₂.2 := by
          have := congrArg List.head? heq.2
          rw [hp1_head, hp2_head] at this
          exact Option.some.inj this
        have hlt1 : (k₁ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length := by
          by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hk1; simp at hk1
        have hlt2 : (k₂ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length := by
          by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hk2; simp at hk2
        have hnd : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).Nodup := by
          rw [pv_single_kids_map_snd]; exact (hord p.1 p.2).1
        have heq1 : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₁ : ℕ)]'(by simpa using hlt1) =
            p₁.2 := by
          rw [List.getElem_map]
          have := (List.getElem?_eq_some_iff.1 hk1).2
          rw [this]
        have heq2 : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₂ : ℕ)]'(by simpa using hlt2) =
            p₂.2 := by
          rw [List.getElem_map]
          have := (List.getElem?_eq_some_iff.1 hk2).2
          rw [this]
        have hk_val : (k₁ : ℕ) = (k₂ : ℕ) :=
          (hnd.getElem_inj_iff (i := (k₁ : ℕ)) (j := (k₂ : ℕ)) (hi := by simpa using hlt1)
            (hj := by simpa using hlt2)).1 (by rw [heq1, heq2, hp_snd])
        have hk_eq : k₁ = k₂ := Fin.ext hk_val
        subst hk_eq
        rw [hk1] at hk2
        have hp_eq : p₁ = p₂ := Option.some.inj hk2
        subst hp_eq
        rw [pv_single_wordVerts_inj hord γ₁ γ₂ p₁ h1 h2 heq.2]

/-- **(S12)** (`proof/sparse.md:162`): log-occupancy change under deleting `D_del = R₂ \ R₁` from
`R₂` at a vertex `v₀ ∈ R₁` with `≤ d` alive neighbors in `R₂`. -/
private lemma pv_single_s12 {d : ℕ} (hd : 2 ≤ d) :
    ∃ (pstar C12 : ℝ), 2 < pstar ∧ 0 ≤ C12 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v, H.degree v ≤ d + 1) →
        ∀ (act : V → ℝ), (∀ v, 0 ≤ act v ∧ act v ≤ lamc d) →
        ∀ (R₁ R₂ : Finset V), R₁ ⊆ R₂ → ∀ v₀ ∈ R₁, 0 < act v₀ →
        (∃ u₀ : V, u₀ ∉ R₂ ∧ H.Adj u₀ v₀) →
        ∃ (Pset : Finset (List V)),
          (∀ c ∈ Pset, 2 ≤ c.length ∧ c.length ≤ R₂.card + 1 ∧ c.head? = some v₀ ∧
            (∃ w ∈ R₂ \ R₁, c.getLast? = some w) ∧
            c.Nodup ∧ c.IsChain (SCClkRows.restr H R₂).Adj ∧
            (∀ v ∈ c, v ∈ R₂)) ∧
          |Real.log (hcOcc H act R₁ v₀) - Real.log (hcOcc H act R₂ v₀)| ≤
            C12 * (∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1)) ^ (1 - pstar⁻¹) := by
  have hlpos := lamc_pos hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set pbar : ℝ := 1 - 1 / (1 + lamc d) with hpbar_def
  have hpbar0 : 0 ≤ pbar := by
    rw [hpbar_def, sub_nonneg, div_le_one (by linarith)]; linarith
  have hpbar1 : pbar < 1 := by rw [hpbar_def]; linarith [show (0 : ℝ) < 1 / (1 + lamc d) by positivity]
  obtain ⟨s_c5, hs_c5, hpc⟩ := powered_contraction hd hpbar0 hpbar1
  set pstar : ℝ := 2 + 2 * s_c5 with hpstar_def
  have hpstar2 : 2 < pstar := by linarith
  have hpstar1 : 1 ≤ pstar := by linarith
  have hexp_pos : 0 ≤ 1 - pstar⁻¹ := by
    have : pstar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpstar1
    linarith
  set C12 : ℝ := 2 * (1 + (d : ℝ) * (d : ℝ) ^ (1 - pstar⁻¹)) * am_A0 d with hC12_def
  have hC12_nn : 0 ≤ C12 := mul_nonneg (mul_nonneg zero_le_two (by positivity)) (cs_A0_pos hd).le
  refine ⟨pstar, C12, hpstar2, hC12_nn, ?_⟩
  intro V _ _ H _ hdeg act hact R₁ R₂ hR12 v₀ hv₀ hact0 ⟨u₀, hu₀R₂, hu₀adj⟩
  classical
  let ord : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  have hv₀R₂ : v₀ ∈ R₂ := hR12 hv₀
  have hact_nn : ∀ v, 0 ≤ act v := fun v => (hact v).1
  have hact_le : ∀ v, act v ≤ lamc d := fun v => (hact v).2
  -- Root has at most `d` slots in `R₂` because `u₀ ∉ R₂` is adjacent to `v₀`
  have hroot_len : (ord R₂ v₀).length ≤ d := by
    rw [← List.toFinset_card_of_nodup (hord R₂ v₀).1]
    have hs : (ord R₂ v₀).toFinset ⊆ (H.neighborFinset v₀).erase u₀ := by
      intro x hx
      rw [List.mem_toFinset, (hord R₂ v₀).2 x] at hx
      exact mem_erase.2 ⟨fun h => hu₀R₂ (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hu₀adj.symm),
      H.card_neighborFinset_eq_degree] at hc
    have := hdeg v₀
    omega
  -- Common angle functions `y₂, y₁` on `List (Fin d)`
  let y₂ : List (Fin d) → ℝ := fun γ =>
    match SCGen.opState ord (R₂, v₀) γ with
    | some p => am_ang (SCGen.vacf H act p.1 p.2)
    | none => 0
  let y₁ : List (Fin d) → ℝ := fun γ =>
    match SCGen.opState ord (R₂, v₀) γ with
    | some p => am_ang (SCGen.vacf H act (p.1 ∩ R₁) p.2)
    | none => 0
  have hy_rng : ∀ γ : List (Fin d), (0 ≤ y₂ γ ∧ y₂ γ ≤ am_A0 d) ∧ (0 ≤ y₁ γ ∧ y₁ γ ≤ am_A0 d) := by
    intro γ
    simp only [y₂, y₁]
    cases hst : SCGen.opState ord (R₂, v₀) γ with
    | none => exact ⟨⟨le_rfl, (cs_A0_pos hd).le⟩, ⟨le_rfl, (cs_A0_pos hd).le⟩⟩
    | some p =>
      have hv2 := SCGen.vacf_bounds (G := H) hact_nn hact_le p.1 p.2
      have hv1 := SCGen.vacf_bounds (G := H) hact_nn hact_le (p.1 ∩ R₁) p.2
      refine ⟨⟨am_ang_nonneg _, ?_⟩, ⟨am_ang_nonneg _, ?_⟩⟩
      · exact am_ang_le hd hv2.1
      · exact am_ang_le hd hv1.1
  -- Recursion at every node `γ` with `opState = some p` and `p.2 ∈ R₁`
  have hy_rec : ∀ γ : List (Fin d), ∀ p : Finset V × V,
      SCGen.opState ord (R₂, v₀) γ = some p → p.2 ∈ R₁ →
      y₂ γ = CriticalCounting.angF (act p.2) (fun k => y₂ (γ ++ [k])) ∧
      y₁ γ = CriticalCounting.angF (act p.2) (fun k => y₁ (γ ++ [k])) := by
    intro γ p hst hpR₁
    obtain ⟨hproot, -⟩ := SCGen.opState_inv hord γ (R₂, v₀) p hv₀R₂ hst
    have hlen : (ord p.1 p.2).length ≤ d := SCGen.opState_len_le hord hdeg R₂ v₀ hroot_len γ p hst
    have hZ : ∀ T : Finset V, SCGen.Zf H act T ≠ 0 :=
      fun T => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact_nn T)).ne'
    have hchild2 : ∀ k : Fin d, y₂ (γ ++ [k]) =
        am_ang ((((SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]?).map
          (fun q => SCGen.vacf H act q.1 q.2)).getD 1) := by
      intro k
      simp only [y₂, SCGen.opState_append, hst, Option.bind_some]
      cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | none => simp only [Option.map_none, Option.getD_none, am_ang_one]
      | some q => rfl
    have hchild1 : ∀ k : Fin d, y₁ (γ ++ [k]) =
        am_ang ((((SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]?).map
          (fun q => SCGen.vacf H act (q.1 ∩ R₁) q.2)).getD 1) := by
      intro k
      simp only [y₁, SCGen.opState_append, hst, Option.bind_some]
      cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | none => simp only [Option.map_none, Option.getD_none, am_ang_one]
      | some q => rfl
    have hrec2 : 1 / SCGen.vacf H act p.1 p.2 =
        1 + act p.2 * ∏ k : Fin d,
          (((SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]?).map
            (fun q => SCGen.vacf H act q.1 q.2)).getD 1 := by
      rw [SCGen.prod_fin_pad _ _ (by rw [SCGen.length_kids]; exact hlen)]
      exact SCGen.op_rec (G := H) act hproot (ord p.1 p.2) (SCGen.sdiff_ord_eq_delN hord p.1 p.2)
        (fun R _ => hZ R)
    have hrec1 : 1 / SCGen.vacf H act (p.1 ∩ R₁) p.2 =
        1 + act p.2 * ∏ k : Fin d,
          (((SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]?).map
            (fun q => SCGen.vacf H act (q.1 ∩ R₁) q.2)).getD 1 := by
      rw [SCGen.prod_fin_pad _ _ (by rw [SCGen.length_kids]; exact hlen)]
      have he : (p.1 ∩ R₁).erase p.2 = p.1.erase p.2 ∩ R₁ := by
        ext x; simp only [mem_erase, mem_inter]; tauto
      have hop := SCGen.op_rec (G := H) act (mem_inter.2 ⟨hproot, hpR₁⟩) (ord p.1 p.2)
        (pv_single_sdiff_ord_inter hord p.1 R₁ p.2) (fun R _ => hZ R)
      rw [he, pv_single_kids_inter, List.map_map] at hop
      exact hop
    constructor
    · simp_rw [hchild2]
      simp only [y₂, hst]
      refine (SCAng.angF_ang (hact_nn p.2) _ ?_ ?_ hrec2).symm
      · intro k
        cases hq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
        | none => exact zero_lt_one
        | some q =>
          exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (1 + lamc d))
            (SCGen.vacf_bounds (G := H) hact_nn hact_le q.1 q.2).1
      · intro k
        cases hq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
        | none => exact le_rfl
        | some q => exact (SCGen.vacf_bounds (G := H) hact_nn hact_le q.1 q.2).2
    · simp_rw [hchild1]
      simp only [y₁, hst]
      refine (SCAng.angF_ang (hact_nn p.2) _ ?_ ?_ hrec1).symm
      · intro k
        cases hq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
        | none => exact zero_lt_one
        | some q =>
          exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (1 + lamc d))
            (SCGen.vacf_bounds (G := H) hact_nn hact_le (q.1 ∩ R₁) q.2).1
      · intro k
        cases hq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
        | none => exact le_rfl
        | some q => exact (SCGen.vacf_bounds (G := H) hact_nn hact_le (q.1 ∩ R₁) q.2).2
  -- Choose MVT edge weights `a : List (Fin d) → Fin d → ℝ` at every node
  have ha_ex : ∀ γ : List (Fin d),
      ∃ w : Fin d → ℝ, (∀ k, 0 ≤ w k) ∧
        (d : ℝ)⁻¹ * ∑ k : Fin d, ((d : ℝ) * w k) ^ pstar ≤ 1 ∧
        ((∀ p, SCGen.opState ord (R₂, v₀) γ = some p → p.2 ∈ R₁) →
          |y₂ γ - y₁ γ| ≤ ∑ k : Fin d, w k * |y₂ (γ ++ [k]) - y₁ (γ ++ [k])|) := by
    intro γ
    cases hst : SCGen.opState ord (R₂, v₀) γ with
    | none =>
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_, fun _ => by simp [y₂, y₁, hst]⟩
      have hp0 : (pstar : ℝ) ≠ 0 := by linarith
      simp [Real.zero_rpow hp0]
    | some p =>
      by_cases hpR₁ : p.2 ∈ R₁
      · obtain ⟨r2, r1⟩ := hy_rec γ p hst hpR₁
        obtain ⟨pθ, hpθ_rng, -, hmvt⟩ := pv_single_angF_mvt hd (hact_nn p.2) (hact_le p.2)
          (fun k => y₁ (γ ++ [k])) (fun k => y₂ (γ ++ [k]))
          (fun k => (hy_rng _).2) (fun k => (hy_rng _).1)
        refine ⟨fun k => Real.sqrt (parentOcc (act p.2) pθ * pθ k),
          fun _ => Real.sqrt_nonneg _, ?_, fun _ => by rw [r2, r1]; exact hmvt⟩
        have hpc' := hpc (act p.2) (hact_nn p.2) (hact_le p.2) pθ
          (fun k => (hpθ_rng k).1) (fun k => (hpθ_rng k).2)
        have hP0 : 0 ≤ parentOcc (act p.2) pθ :=
          SCAng.parentOcc_nonneg (hact_nn p.2) (fun k => lt_of_le_of_lt (hpθ_rng k).2 hpbar1)
        have heq : ∀ k : Fin d, ((d : ℝ) * Real.sqrt (parentOcc (act p.2) pθ * pθ k)) ^ pstar =
            ((d : ℝ) ^ 2 * parentOcc (act p.2) pθ * pθ k) ^ (1 + s_c5) := by
          intro k
          have hnn : 0 ≤ (d : ℝ) * Real.sqrt (parentOcc (act p.2) pθ * pθ k) := by positivity
          rw [show pstar = (2 : ℝ) * (1 + s_c5) by rw [hpstar_def]; ring,
            Real.rpow_mul hnn, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            mul_pow, Real.sq_sqrt (mul_nonneg hP0 (hpθ_rng k).1)]
          ring_nf
        simp_rw [heq]
        simpa [one_div] using hpc'
      · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, fun h => absurd (h p rfl) hpR₁⟩
        have hp0 : (pstar : ℝ) ≠ 0 := by linarith
        simp [Real.zero_rpow hp0]
  choose a ha_nn ha_c5 ha_mvt using ha_ex
  -- Define the finite prefix-free first-hit stopping set `S_hit`
  let hitsD : List (Fin d) → Prop := fun γ =>
    ∃ p, SCGen.opState ord (R₂, v₀) γ = some p ∧ p.2 ∉ R₁
  let allWords : Finset (List (Fin d)) :=
    (range (R₂.card + 1)).biUnion (fun m => (univ : Finset (Fin m → Fin d)).image List.ofFn)
  let S_hit : Finset (List (Fin d)) :=
    allWords.filter (fun γ => hitsD γ ∧ ∀ τ, τ <+: γ → τ ≠ γ → ¬ hitsD τ)
  have hS_pf : SCAng.PrefixFree S_hit := by
    intro σ₁ h₁ σ₂ h₂ hpre
    by_contra hne
    exact ((mem_filter.1 h₂).2.2 σ₁ hpre hne) (mem_filter.1 h₁).2.1
  have hS_len : ∀ σ ∈ S_hit, σ.length ≤ R₂.card := by
    intro σ hσ
    obtain ⟨m, hm, hmem⟩ := mem_biUnion.1 (mem_filter.1 hσ).1
    obtain ⟨f, _, rfl⟩ := mem_image.1 hmem
    simp only [List.length_ofFn]
    have := mem_range.1 hm; omega
  have hS_nil : ([] : List (Fin d)) ∉ S_hit := by
    intro h0
    obtain ⟨p, hp, hpnot⟩ := (mem_filter.1 h0).2.1
    simp only [SCGen.opState, Option.some.injEq] at hp
    subst hp; exact hpnot hv₀
  have hdepth_none : ∀ γ : List (Fin d), γ.length = R₂.card + 1 →
      SCGen.opState ord (R₂, v₀) γ = none := by
    intro γ hγ
    cases hst : SCGen.opState ord (R₂, v₀) γ with
    | none => rfl
    | some p =>
      exfalso
      have hcard := pv_single_opState_card_le hord γ (R₂, v₀) p hv₀R₂ hst
      simp only at hcard
      omega
  have hmem_all : ∀ γ : List (Fin d), γ.length ≤ R₂.card → γ ∈ allWords := by
    intro γ hγ
    refine mem_biUnion.2 ⟨γ.length, mem_range.2 (by omega), mem_image.2 ⟨fun i => γ[i.1],
      mem_univ _, List.ofFn_getElem⟩⟩
  have hno_hit_of_no_pre : ∀ γ : List (Fin d), γ.length ≤ R₂.card →
      (∀ σ ∈ S_hit, ¬ σ <+: γ) → ¬ hitsD γ := by
    intro γ hγ hno hhit
    -- Take shortest prefix of `γ` satisfying `hitsD`
    have hex_k : ∃ k ≤ γ.length, hitsD (γ.take k) := ⟨γ.length, le_rfl, by simpa using hhit⟩
    let k₀ := Nat.find hex_k
    obtain ⟨hk₀_le, hk₀_hit⟩ := Nat.find_spec hex_k
    have hτ_in : γ.take k₀ ∈ S_hit := by
      refine mem_filter.2 ⟨hmem_all _ (by rw [List.length_take]; omega), hk₀_hit, ?_⟩
      intro τ hτ_pre hτ_ne hτ_hit
      have hτ_len : τ.length < k₀ := by
        have hle := hτ_pre.length_le
        have htk : (γ.take k₀).length = k₀ := List.length_take_of_le hk₀_le
        by_contra hge
        have heq : τ.length = (γ.take k₀).length := by omega
        exact hτ_ne (hτ_pre.eq_of_length heq)
      have hτ_eq : τ = γ.take τ.length := by
        obtain ⟨r, rfl⟩ := hτ_pre.trans (List.take_prefix k₀ γ)
        simp
      exact Nat.find_min hex_k hτ_len ⟨by omega, hτ_eq ▸ hτ_hit⟩
    exact hno _ hτ_in (List.take_prefix k₀ γ)
  -- Apply `superMean_le` + `psh_uniform` at the root `[]`
  have hdiff_le_A0 : ∀ γ : List (Fin d), |y₂ γ - y₁ γ| ≤ am_A0 d := by
    intro γ
    obtain ⟨⟨h20, h2A⟩, ⟨h10, h1A⟩⟩ := hy_rng γ
    rw [abs_le]; constructor <;> linarith
  have hroot_diff : |y₂ [] - y₁ []| ≤ am_A0 d * (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) := by
    have hsup := SCAng.superMean_le (R₂.card + 1) a (fun γ => |y₂ γ - y₁ γ|) S_hit ha_nn hS_pf
      (fun σ hσ => Nat.le_succ_of_le (hS_len σ hσ))
      (fun γ hγ hno => ha_mvt γ (fun p hst => by
        by_contra hpR₁
        exact hno_hit_of_no_pre γ (by omega) hno ⟨p, hst, hpR₁⟩))
      (fun γ hγ _ => by simp [y₂, y₁, hdepth_none γ hγ])
    have hpsh := SCAng.psh_uniform a ha_nn hd_pos hpstar1 le_rfl (ha_c5 []) (fun γ _ => ha_c5 γ)
      S_hit hS_pf
    rw [Real.one_rpow, one_mul] at hpsh
    calc |y₂ [] - y₁ []| ≤ ∑ σ ∈ S_hit, SCAng.pathW a σ * |y₂ σ - y₁ σ| := hsup
      _ ≤ ∑ σ ∈ S_hit, SCAng.pathW a σ * am_A0 d :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hdiff_le_A0 σ) (SCAng.pathW_nonneg ha_nn σ)
      _ = am_A0 d * ∑ σ ∈ S_hit, SCAng.pathW a σ := by rw [← sum_mul, mul_comm]
      _ ≤ am_A0 d * (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) :=
          mul_le_mul_of_nonneg_left hpsh (cs_A0_pos hd).le
  -- Apply `superMean_le` + `psh_uniform` at each child `[k]`
  have hchild_diff : ∀ k : Fin d,
      |y₂ [k] - y₁ [k]| ≤
        am_A0 d * (d : ℝ) ^ (1 - pstar⁻¹) *
          (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) := by
    intro k
    set Sk := SCAng.sub S_hit k with hSk_def
    have hSk_pf : SCAng.PrefixFree Sk := SCAng.sub_prefixFree hS_pf k
    have hSk_len : ∀ τ ∈ Sk, τ.length ≤ R₂.card := fun τ hτ => by
      have := hS_len (k :: τ) (SCAng.mem_sub.1 hτ); simp at this; omega
    have hsup_k := SCAng.superMean_le R₂.card (SCAng.shift a k) (SCAng.shift (fun γ => |y₂ γ - y₁ γ|) k)
      Sk (fun δ j => ha_nn (k :: δ) j) hSk_pf hSk_len
      (fun δ hδ hno => ha_mvt (k :: δ) (fun p hst => by
        by_contra hpR₁
        have hno' : ∀ σ ∈ S_hit, ¬ σ <+: k :: δ := by
          intro σ hσ hpre
          cases σ with
          | nil => exact hS_nil hσ
          | cons g σ =>
            obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.1 hpre
            exact hno σ (SCAng.mem_sub.2 hσ) hpre'
        exact hno_hit_of_no_pre (k :: δ) (by simp; omega) hno' ⟨p, hst, hpR₁⟩))
      (fun δ hδ _ => by
        have h1 : (k :: δ).length = R₂.card + 1 := by simp [hδ]
        simp [SCAng.shift, y₂, y₁, hdepth_none (k :: δ) h1])
    have hpsh_k := SCAng.psh_uniform (SCAng.shift a k) (fun δ j => ha_nn (k :: δ) j) hd_pos hpstar1
      le_rfl (ha_c5 [k]) (fun δ _ => ha_c5 (k :: δ)) Sk hSk_pf
    rw [Real.one_rpow, one_mul] at hpsh_k
    have hSk_sum : ∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ τ.length ≤
        (d : ℝ) * ∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length := by
      have hsub_le : ∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ (k :: τ).length ≤
          ∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length := by
        rw [SCAng.sum_split hS_nil]
        exact single_le_sum (f := fun i : Fin d => ∑ τ ∈ SCAng.sub S_hit i, ((d : ℝ)⁻¹) ^ (i :: τ).length)
          (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ k)
      have heq : ∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ (k :: τ).length =
          (d : ℝ)⁻¹ * ∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ τ.length := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => by simp only [List.length_cons, pow_succ]; ring
      rw [heq] at hsub_le
      have := mul_le_mul_of_nonneg_left hsub_le hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at this
    have hSk_nn : 0 ≤ ∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ τ.length := sum_nonneg fun _ _ => by positivity
    have hS_nn : 0 ≤ ∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length := sum_nonneg fun _ _ => by positivity
    calc |y₂ [k] - y₁ [k]|
        ≤ ∑ τ ∈ Sk, SCAng.pathW (SCAng.shift a k) τ * |y₂ (k :: τ) - y₁ (k :: τ)| := hsup_k
      _ ≤ ∑ τ ∈ Sk, SCAng.pathW (SCAng.shift a k) τ * am_A0 d :=
          sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hdiff_le_A0 _)
            (SCAng.pathW_nonneg (fun δ j => ha_nn (k :: δ) j) τ)
      _ = am_A0 d * ∑ τ ∈ Sk, SCAng.pathW (SCAng.shift a k) τ := by rw [← sum_mul, mul_comm]
      _ ≤ am_A0 d * (∑ τ ∈ Sk, ((d : ℝ)⁻¹) ^ τ.length) ^ (1 - pstar⁻¹) :=
          mul_le_mul_of_nonneg_left hpsh_k (cs_A0_pos hd).le
      _ ≤ am_A0 d * ((d : ℝ) * ∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hSk_nn hSk_sum hexp_pos) (cs_A0_pos hd).le
      _ = am_A0 d * (d : ℝ) ^ (1 - pstar⁻¹) *
            (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) := by
          rw [Real.mul_rpow hd_pos.le hS_nn]; ring
  -- Express `log (hcOcc H act R₁ v₀) - log (hcOcc H act R₂ v₀)` via `log cosh` of `y₁, y₂`
  have hlog_eq : ∀ (U : Finset V) (hvU : v₀ ∈ U) (ys : List (Fin d) → ℝ),
      ys [] = am_ang (SCGen.vacf H act U v₀) →
      (∀ k : Fin d, ys [k] = am_ang ((((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
        (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1)) →
      U ⊆ R₂ →
      Real.log (hcOcc H act U v₀) = Real.log (act v₀) - 2 * Real.log (Real.cosh (ys [])) -
        2 * ∑ k : Fin d, Real.log (Real.cosh (ys [k])) := by
    intro U hvU ys hys0 hysk hUR₂
    have hZ : ∀ T : Finset V, 0 < SCGen.Zf H act T :=
      fun T => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact_nn T)
    have hocc_eq : hcOcc H act U v₀ = act v₀ * SCGen.vacf H act U v₀ *
        ∏ k : Fin d, (((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
          (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1 := by
      rw [← SCGen.occf_eq_hcOcc, SCGen.occf_self (G := H) act hvU, SCGen.vacf]
      rw [SCGen.prod_fin_pad _ _ (by rw [SCGen.length_kids]; exact hroot_len)]
      have he : U.erase v₀ = R₂.erase v₀ ∩ U := by
        ext x; simp only [mem_erase, mem_inter]; exact ⟨fun h => ⟨⟨h.1, hUR₂ h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      have hsd : U.erase v₀ \ (ord R₂ v₀).toFinset = delN H U v₀ := by
        have h := pv_single_sdiff_ord_inter hord R₂ U v₀
        rwa [inter_eq_right.2 hUR₂] at h
      have hprod := SCGen.vacf_kids_prod (G := H) act (T := U) (v := v₀) (ord R₂ v₀) hsd
        (fun R _ => (hZ R).ne')
      rw [he, pv_single_kids_inter, List.map_map] at hprod
      rw [hprod]
      have hZ1 := (hZ U).ne'
      have hZ2 := (hZ (U.erase v₀)).ne'
      have he2 : R₂.erase v₀ ∩ U = U.erase v₀ := he.symm
      rw [he2]
      simp only [Function.comp_def]
      field_simp
    have hvac_log : ∀ {z : ℝ}, 0 < z → z ≤ 1 → Real.log z = -2 * Real.log (Real.cosh (am_ang z)) := by
      intro z hz0 hz1
      have hcs := am_cosh_ang_sq hz0 hz1
      have hcp := Real.cosh_pos (am_ang z)
      have hz_eq : z = (Real.cosh (am_ang z) ^ 2)⁻¹ := by
        rw [hcs, one_div, inv_inv]
      conv_lhs => rw [hz_eq]
      rw [Real.log_inv, Real.log_pow]
      push_cast; ring
    have hv0_bd := SCGen.vacf_bounds (G := H) hact_nn hact_le U v₀
    have hv0_pos : 0 < SCGen.vacf H act U v₀ := lt_of_lt_of_le (by positivity) hv0_bd.1
    have hvk_bd : ∀ k : Fin d,
        0 < (((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
          (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1 ∧
        (((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
          (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1 ≤ 1 := by
      intro k
      cases hq : (SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]? with
      | none => exact ⟨zero_lt_one, le_rfl⟩
      | some q =>
        have hb := SCGen.vacf_bounds (G := H) hact_nn hact_le (q.1 ∩ U) q.2
        exact ⟨lt_of_lt_of_le (by positivity) hb.1, hb.2⟩
    have hprod_pos : 0 < ∏ k : Fin d, (((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
        (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1 :=
      prod_pos fun k _ => (hvk_bd k).1
    rw [hocc_eq, Real.log_mul (mul_pos hact0 hv0_pos).ne' hprod_pos.ne',
      Real.log_mul hact0.ne' hv0_pos.ne',
      Real.log_prod (fun k _ => (hvk_bd k).1.ne'),
      hvac_log hv0_pos hv0_bd.2, ← hys0]
    have hsum : ∑ k : Fin d, Real.log ((((SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]?).map
        (fun q => SCGen.vacf H act (q.1 ∩ U) q.2)).getD 1) =
        -2 * ∑ k : Fin d, Real.log (Real.cosh (ys [k])) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hvac_log (hvk_bd k).1 (hvk_bd k).2, ← hysk k]
    rw [hsum]; ring
  have hlog2 := hlog_eq R₂ hv₀R₂ y₂ (by simp [y₂, SCGen.opState]) (fun k => by
    simp only [y₂, SCGen.opState]
    cases hq : (SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]? with
    | none => simp only [Option.map_none, Option.getD_none, am_ang_one]
    | some q =>
      have hsub := (SCGen.mem_kids (List.mem_of_getElem? hq)).1.trans (erase_subset _ _)
      simp [inter_eq_left.2 hsub]) subset_rfl
  have hlog1 := hlog_eq R₁ hv₀ y₁ (by simp [y₁, SCGen.opState, inter_eq_right.2 hR12]) (fun k => by
    simp only [y₁, SCGen.opState]
    cases hq : (SCGen.kids (R₂.erase v₀) (ord R₂ v₀))[(k : ℕ)]? with
    | none => simp only [Option.map_none, Option.getD_none, am_ang_one]
    | some q => simp) hR12
  have hlog_bd : |Real.log (hcOcc H act R₁ v₀) - Real.log (hcOcc H act R₂ v₀)| ≤
      C12 * (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) := by
    rw [hlog1, hlog2]
    have heq : (Real.log (act v₀) - 2 * Real.log (Real.cosh (y₁ [])) -
          2 * ∑ k : Fin d, Real.log (Real.cosh (y₁ [k]))) -
        (Real.log (act v₀) - 2 * Real.log (Real.cosh (y₂ [])) -
          2 * ∑ k : Fin d, Real.log (Real.cosh (y₂ [k]))) =
        2 * (Real.log (Real.cosh (y₂ [])) - Real.log (Real.cosh (y₁ []))) +
          2 * ∑ k : Fin d, (Real.log (Real.cosh (y₂ [k])) - Real.log (Real.cosh (y₁ [k]))) := by
      rw [sum_sub_distrib]; ring
    rw [heq]
    calc |2 * (Real.log (Real.cosh (y₂ [])) - Real.log (Real.cosh (y₁ []))) +
            2 * ∑ k : Fin d, (Real.log (Real.cosh (y₂ [k])) - Real.log (Real.cosh (y₁ [k])))|
        ≤ |2 * (Real.log (Real.cosh (y₂ [])) - Real.log (Real.cosh (y₁ [])))| +
          |2 * ∑ k : Fin d, (Real.log (Real.cosh (y₂ [k])) - Real.log (Real.cosh (y₁ [k])))| :=
          abs_add_le _ _
      _ ≤ 2 * |y₂ [] - y₁ []| + 2 * ∑ k : Fin d, |y₂ [k] - y₁ [k]| := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
          refine add_le_add (mul_le_mul_of_nonneg_left (pv_single_log_cosh_lip _ _) zero_le_two)
            (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          exact (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun k _ => pv_single_log_cosh_lip _ _)
      _ ≤ 2 * (am_A0 d * (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)) +
          2 * ∑ _k : Fin d, am_A0 d * (d : ℝ) ^ (1 - pstar⁻¹) *
            (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hroot_diff zero_le_two)
            (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hchild_diff k) zero_le_two)
      _ = C12 * (∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hC12_def]; ring
  -- Image `Pset := S_hit.image (pv_wordVerts ord (R₂, v₀))`
  let Pset : Finset (List V) := S_hit.image (pv_wordVerts ord (R₂, v₀))
  have hinj : Set.InjOn (pv_wordVerts ord (R₂, v₀)) (S_hit : Set (List (Fin d))) := by
    intro σ₁ h₁ σ₂ h₂ heq
    obtain ⟨p₁, hp₁, _⟩ := (mem_filter.1 h₁).2.1
    obtain ⟨p₂, hp₂, _⟩ := (mem_filter.1 h₂).2.1
    exact pv_single_wordVerts_inj hord σ₁ σ₂ (R₂, v₀) (by rw [hp₁]; rfl) (by rw [hp₂]; rfl) heq
  have hsum_eq : ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) =
      ∑ σ ∈ S_hit, ((d : ℝ)⁻¹) ^ σ.length := by
    rw [sum_image hinj]
    refine sum_congr rfl fun σ hσ => ?_
    obtain ⟨p, hp, _⟩ := (mem_filter.1 hσ).2.1
    have hlen := (pv_single_wordVerts_spec hord σ (R₂, v₀) p hv₀R₂ hp).1
    simp [hlen]
  refine ⟨Pset, ?_, by rw [hsum_eq]; exact hlog_bd⟩
  intro c hc
  obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hc
  obtain ⟨p, hp, hpnot⟩ := (mem_filter.1 hσ).2.1
  obtain ⟨hlen, hhead, hlast, hnd, hch, hmem⟩ := pv_single_wordVerts_spec hord σ (R₂, v₀) p hv₀R₂ hp
  have hσ_pos : 1 ≤ σ.length := by
    by_contra h0
    have : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact hS_nil hσ
  have hp_in : p.2 ∈ R₂ \ R₁ := by
    obtain ⟨hproot, hpsub⟩ := SCGen.opState_inv hord σ (R₂, v₀) p hv₀R₂ hp
    exact mem_sdiff.2 ⟨hpsub hproot, hpnot⟩
  exact ⟨by omega, by have := hS_len σ hσ; omega, hhead, ⟨p.2, hp_in, hlast⟩, hnd, hch, hmem⟩

end s12

/-! ## Section 5: `(S11)` at one crossing from `(S12)` and `(S7)` -/

section s11

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing an adjacent vertex `v` divides the occupancy of `w` by `1 - p_v`. -/
private lemma pv_single_hcOcc_erase_adj {H : SimpleGraph V} [DecidableRel H.Adj]
    {act : V → ℝ} (hact : ∀ v, 0 ≤ act v) {J : Finset V} {v w : V}
    (hvJ : v ∈ J) (hwJ : w ∈ J) (hadj : H.Adj v w) :
    hcOcc H act (J.erase v) w = hcOcc H act J w / (1 - hcOcc H act J v) := by
  have hfilt : (indepSets H (J.erase v)).filter (fun I => w ∈ I) =
      (indepSets H J).filter (fun I => w ∈ I) := by
    ext I
    simp only [mem_filter, SCClock.mem_indepSets]
    constructor
    · rintro ⟨⟨hsub, hind⟩, hwI⟩
      exact ⟨⟨hsub.trans (erase_subset v J), hind⟩, hwI⟩
    · rintro ⟨⟨hsub, hind⟩, hwI⟩
      refine ⟨⟨fun u hu => mem_erase.2 ⟨fun huv => ?_, hsub hu⟩, hind⟩, hwI⟩
      exact hind u hu w hwI (huv ▸ hadj)
  have hZpos : 0 < Zw H act J := Zw_pos hact J
  have h1sub : 0 < 1 - hcOcc H act J v := by
    rw [SCArms.N.a5_forest_one_sub_hcOcc hact hvJ]
    exact div_pos (Zw_pos hact _) hZpos
  rw [← SCGen.occf_eq_hcOcc, ← SCGen.occf_eq_hcOcc]
  unfold SCGen.occf
  rw [SCGen.Zf_eq_Zw, SCGen.Zf_eq_Zw, hfilt, SCArms.N.a5_forest_Zw_erase_eq hact J v]
  have hZne : Zw H act J ≠ 0 := hZpos.ne'
  have h1ne : 1 - hcOcc H act J v ≠ 0 := h1sub.ne'
  field_simp

private lemma pv_single_expDistWt_mono {H : SimpleGraph V} {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂)
    (v : V) (B : Finset V) : expDistWt H κ₂ v B ≤ expDistWt H κ₁ v B := by
  unfold expDistWt
  split_ifs
  · exact le_rfl
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hκ) (Nat.cast_nonneg _))

private lemma pv_single_expDistWt_rpow {H : SimpleGraph V} {κ α : ℝ} (hα : 0 < α)
    (v : V) (B : Finset V) : expDistWt H κ v B ^ α = expDistWt H (α * κ) v B := by
  unfold expDistWt
  split_ifs
  · exact Real.zero_rpow hα.ne'
  · rw [← Real.exp_mul]; congr 1; ring

private lemma pv_single_expDistWt_adj_le {H : SimpleGraph V} {η : ℝ} (hη : 0 ≤ η)
    {u w : V} (hadj : H.Adj u w) (B : Finset V) :
    expDistWt H η w B ≤ Real.exp η * expDistWt H η u B := by
  unfold expDistWt
  by_cases hw : setEDist H w B = ⊤
  · rw [if_pos hw]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
  · rw [if_neg hw]
    have hBne : B.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp; exact hw (by simp [setEDist])
    obtain ⟨b₀, hb₀, hinf⟩ := Finset.exists_mem_eq_inf B hBne (fun z => H.edist w z)
    have hwb : H.edist w b₀ = setEDist H w B := hinf.symm
    have hub : setEDist H u B ≤ setEDist H w B + 1 := by
      calc setEDist H u B ≤ H.edist u b₀ := SCArms.N.a7_unus_setEDist_le hb₀
        _ ≤ H.edist u w + H.edist w b₀ := SimpleGraph.edist_triangle
        _ = 1 + setEDist H w B := by rw [edist_eq_one_iff_adj.2 hadj, hwb]
        _ = setEDist H w B + 1 := add_comm _ _
    have hu : setEDist H u B ≠ ⊤ := by
      intro htop
      rw [htop] at hub
      have : setEDist H w B + 1 ≠ ⊤ := by
        intro h2
        rcases ENat.add_eq_top.1 h2 with h3 | h3
        · exact hw h3
        · simp at h3
      exact this (top_unique hub)
    rw [if_neg hu, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hnat : (setEDist H u B).toNat ≤ (setEDist H w B).toNat + 1 := by
      have h1 : (setEDist H u B) ≤ (((setEDist H w B).toNat + 1 : ℕ) : ℕ∞) := by
        have hcoe : ((setEDist H w B).toNat : ℕ∞) = setEDist H w B := ENat.natCast_toNat hw
        simpa [Nat.cast_add, hcoe] using hub
      exact ENat.toNat_le_of_le_natCast h1
    have hreal : ((setEDist H u B).toNat : ℝ) ≤ ((setEDist H w B).toNat : ℝ) + 1 := by
      exact_mod_cast hnat
    nlinarith

private lemma pv_single_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h1 := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
      linarith
    exact hun.trans (add_le_add le_rfl ih)

private lemma pv_single_sum_fib_pair {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (Y' : Finset V) (tr : V → V) (term : V × V → ℝ)
    (hterm : ∀ xz ∈ U, 0 ≤ term xz) :
    ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ∑ xz ∈ U.filter (fun xz => tr xz.1 = i ∧ tr xz.2 = j), term xz ≤
      ∑ xz ∈ U, term xz := by
  calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ∑ xz ∈ U.filter (fun xz => tr xz.1 = i ∧ tr xz.2 = j), term xz
      ≤ ∑ i ∈ Y', ∑ j ∈ Y',
          ∑ xz ∈ U.filter (fun xz => tr xz.1 = i ∧ tr xz.2 = j), term xz :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i Y')
          fun j _ _ => sum_nonneg fun xz hxz => hterm xz (mem_filter.1 hxz).1
    _ = ∑ ij ∈ Y' ×ˢ Y', ∑ xz ∈ U.filter (fun xz => (tr xz.1, tr xz.2) = ij), term xz := by
        rw [sum_product]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        congr 1; ext xz; simp only [mem_filter, Prod.mk.injEq]
    _ = ∑ ij ∈ Y' ×ˢ Y',
          ∑ xz ∈ (U.filter (fun xz => (tr xz.1, tr xz.2) ∈ Y' ×ˢ Y')).filter
            (fun xz => (tr xz.1, tr xz.2) = ij), term xz := by
        refine sum_congr rfl fun ij hij => ?_
        congr 1; ext xz; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hij⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    _ = ∑ xz ∈ U.filter (fun xz => (tr xz.1, tr xz.2) ∈ Y' ×ˢ Y'), term xz :=
        sum_fiberwise_of_maps_to (fun xz hxz => (mem_filter.1 hxz).2) term
    _ ≤ ∑ xz ∈ U, term xz :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun xz hxz _ => hterm xz hxz)

private lemma pv_single_sum_fin_cons {V : Type*} (vs : List V) {n : ℕ} (hlen : vs.length = n + 1)
    (φ : V → ℝ) :
    φ (vs[0]'(by omega)) + ∑ h : Fin n, φ (vs[h.1 + 1]'(by omega)) =
      ∑ r : Fin vs.length, φ (vs[r.1]) := by
  have hfin : ∑ r : Fin vs.length, φ (vs[r.1]) =
      ∑ r : Fin (n + 1), φ (vs[r.1]'(by omega)) :=
    Fintype.sum_equiv (finCongr hlen) (fun r : Fin vs.length => φ (vs[r.1]))
      (fun r : Fin (n + 1) => φ (vs[r.1]'(by omega))) (fun r => by simp [finCongr])
  rw [hfin, Fin.sum_univ_succ]; rfl

open Classical in
/-- Step 1 of `(S11)`: bound the `(S12)` path sum at step `h` by `exp(2η) f(v_{h+1}) (P'f)(v_{h+1})`. -/
private lemma pv_single_s11_pterm {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {J : Finset V} {vs : List V} (hnd_vs : vs.Nodup) (hch_vs : vs.IsChain H.Adj)
    {s : ℕ} (hs_lt : s + 1 < vs.length)
    (hfe : ∀ r : ℕ, ∀ hr : r + 1 < vs.length, r ≠ s →
      IsForestEdge par s(vs[r]'(by omega), vs[r + 1]'hr))
    (hvs_tr : ∀ r : ℕ, ∀ hr : r < vs.length, Rooted H X (vs[r]'hr) ∧ vs[r]'hr ∈ J)
    (htr_ne : treeRoot H X par (vs[s]'(by omega)) ≠ treeRoot H X par (vs[s + 1]'hs_lt))
    {η : ℝ} (hη_pos : 0 < η) {h : ℕ} (hh : h + 1 < vs.length)
    {R₁ : Finset V} (hv_in_R1 : vs[h + 1]'hh ∈ R₁)
    (hdel_h : ∀ w ∈ J.erase (vs[h]'(by omega)), w ∉ R₁ →
      ∃ r : ℕ, ∃ hr : r ≤ h, w = vs[r]'(by omega) ∨ H.Adj (vs[r]'(by omega)) w)
    {Pset : Finset (List V)}
    (hPset_spec : ∀ c ∈ Pset, 2 ≤ c.length ∧ c.length ≤ (J.erase (vs[h]'(by omega))).card + 1 ∧
      c.head? = some (vs[h + 1]'hh) ∧ (∃ w ∈ J.erase (vs[h]'(by omega)) \ R₁, c.getLast? = some w) ∧
      c.Nodup ∧ c.IsChain (SCClkRows.restr H (J.erase (vs[h]'(by omega)))).Adj ∧
      (∀ v ∈ c, v ∈ J.erase (vs[h]'(by omega)))) :
    let B : Finset V := wStar H X par J \ {vs[s]'(by omega), vs[s + 1]'hs_lt}
    let T_root : Finset V := J.filter (Rooted H X)
    let f : V → ℝ := fun v => expDistWt H η v B
    let Y_Γ : Finset V := T_root.filter (fun w => w ∈ vs ∨ ∃ u ∈ vs, H.Adj u w)
    let g : V → ℝ := fun w => if w ∈ Y_Γ then f w else 0
    let P'f : V → ℝ := fun v =>
      ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
        ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w
    ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) ≤
      Real.exp (2 * η) * f (vs[h + 1]'hh) * P'f (vs[h + 1]'hh) := by
  classical
  intro B T_root f Y_Γ g P'f
  have hf_nn : ∀ v, 0 ≤ f v := fun v => SCArms.expDistWt_nonneg H η v B
  have hg_nn : ∀ w, 0 ≤ g w := fun w => by
    simp only [g]; split_ifs <;> [exact hf_nn w; exact le_rfl]
  have hPset_nb : ∀ c ∈ Pset,
      c.length - 1 ∈ Icc 1 (Fintype.card V) ∧
      ∃ w ∈ Y_Γ, c.getLast? = some w ∧
        c ∈ (SCGen.nbw (SCClkRows.restr H T_root) (c.length - 1)).filter
          (fun c' => c'.head? = some (vs[h + 1]'hh) ∧ c'.getLast? = some w) ∧
        1 ≤ Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
          f (vs[h + 1]'hh) * g w := by
    intro c hc
    obtain ⟨hclen2, _, hchead, ⟨w, hw_sdiff, hclast⟩, hcnd, hcch, hcmem⟩ := hPset_spec c hc
    have hc_card : c.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hcnd]; exact Finset.card_le_univ _
    have hl_mem : c.length - 1 ∈ Icc 1 (Fintype.card V) := mem_Icc.2 ⟨by omega, by omega⟩
    have hw_er : w ∈ J.erase (vs[h]'(by omega)) := (mem_sdiff.1 hw_sdiff).1
    have hw_not_R1 : w ∉ R₁ := (mem_sdiff.1 hw_sdiff).2
    have hw_del := hdel_h w hw_er hw_not_R1
    have hwJ : w ∈ J := (mem_erase.1 hw_er).2
    have hw_ne_prev : w ≠ vs[h]'(by omega) := (mem_erase.1 hw_er).1
    have hw_ne_vh : w ≠ vs[h + 1]'hh := fun heq => hw_not_R1 (heq ▸ hv_in_R1)
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc_cons : c = (vs[h + 1]'hh) :: c.tail := by
      cases hcc : c with
      | nil => exact absurd hcc hc_ne
      | cons a rest =>
        rw [hcc, List.head?_cons, Option.some.injEq] at hchead
        simp [hchead]
    have hc_chH : c.IsChain H.Adj := hcch.imp (fun _ _ h' => h'.1)
    have hc_last_eq : c.getLast hc_ne = w := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hc_ne, hclast]
    obtain ⟨γ, hγ_supp⟩ := pv_single_walk_of_chain (vs[h + 1]'hh) w c.tail
      (by rwa [← hc_cons]) (by simpa only [← hc_cons] using hc_last_eq)
    have hγ_supp' : γ.support = c := by rw [hγ_supp, ← hc_cons]
    have hγ_len : γ.length = c.length - 1 := by
      have := γ.length_support; rw [hγ_supp'] at this; omega
    have hγ_path : γ.IsPath := γ.isPath_def.2 (by rw [hγ_supp']; exact hcnd)
    have hγ_J : ∀ u ∈ γ.support, u ∈ J := fun u hu =>
      (mem_erase.1 (hcmem u (hγ_supp' ▸ hu))).2
    have hγ_avoid : vs[h]'(by omega) ∉ γ.support := fun hm =>
      (mem_erase.1 (hcmem _ (hγ_supp' ▸ hm))).1 rfl
    have hc_T : ∀ u ∈ c, u ∈ T_root := fun u hu => by
      refine mem_filter.2 ⟨hγ_J u (hγ_supp' ▸ hu), ?_⟩
      obtain ⟨r₀, hr₀X, hr₀⟩ := (hvs_tr (h + 1) hh).1
      exact ⟨r₀, hr₀X, SimpleGraph.Reachable.trans ⟨(γ.takeUntil u (hγ_supp' ▸ hu)).reverse⟩ hr₀⟩
    have hw_YΓ : w ∈ Y_Γ := by
      refine mem_filter.2 ⟨hc_T w (hγ_supp' ▸ γ.end_mem_support), ?_⟩
      obtain ⟨r, hr, hwr⟩ := hw_del
      rcases hwr with rfl | hadj_rw
      · exact Or.inl (List.getElem_mem (by omega))
      · exact Or.inr ⟨vs[r]'(by omega), List.getElem_mem (by omega), hadj_rw⟩
    have hc_chT : c.IsChain (SCClkRows.restr H T_root).Adj := by
      rw [List.isChain_iff_getElem]
      intro t ht
      exact ⟨List.isChain_iff_getElem.1 hc_chH t ht,
        hc_T _ (List.getElem_mem (by omega)), hc_T _ (List.getElem_mem ht)⟩
    have hc_nbw : c ∈ SCGen.nbw (SCClkRows.restr H T_root) (c.length - 1) := by
      rw [SCGen.nbw, mem_filter]
      refine ⟨mem_image.2 ⟨fun t : Fin (c.length - 1 + 1) => c[t.1]'(by omega), mem_univ _, ?_⟩,
        pv_single_isNBW_of_nodup_chain c hc_ne hcnd hc_chT⟩
      refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => by rw [List.getElem_ofFn]
    obtain ⟨hne1, hne2, hdist_le⟩ := pv_single_deletion_path_near_B hpar hnd_vs hch_vs hs_lt hfe
      hvs_tr htr_ne hh hwJ hw_ne_vh hw_ne_prev hw_del hγ_path hγ_J hγ_avoid
    rw [hγ_len] at hdist_le
    refine ⟨hl_mem, w, hw_YΓ, hclast, mem_filter.2 ⟨hc_nbw, hchead, hclast⟩, ?_⟩
    change 1 ≤ Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
      expDistWt H η (vs[h + 1]'hh) B * (if w ∈ Y_Γ then expDistWt H η w B else 0)
    rw [if_pos hw_YΓ]
    unfold expDistWt
    rw [if_neg hne1, if_neg hne2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.2
    have hreal : ((setEDist H (vs[h + 1]'hh) B).toNat : ℝ) +
        ((setEDist H w B).toNat : ℝ) ≤ ((c.length - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hdist_le
    nlinarith
  have h1_le : ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) ≤
      ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) *
        (Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
          f (vs[h + 1]'hh) * g (c.getLast?.getD (vs[h + 1]'hh))) := by
    refine sum_le_sum fun c hc => ?_
    obtain ⟨_, w, _, hlast, _, hge1⟩ := hPset_nb c hc
    rw [hlast, Option.getD_some]
    exact le_mul_of_one_le_right (by positivity) hge1
  have hmaps_l : ∀ c ∈ Pset, c.length - 1 ∈ Icc 1 (Fintype.card V) :=
    fun c hc => (hPset_nb c hc).1
  calc ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1)
      ≤ ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) *
          (Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
            f (vs[h + 1]'hh) * g (c.getLast?.getD (vs[h + 1]'hh))) := h1_le
    _ = ∑ l ∈ Icc 1 (Fintype.card V), ∑ c ∈ Pset.filter (fun c => c.length - 1 = l),
          ((d : ℝ)⁻¹) ^ (c.length - 1) *
            (Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
              f (vs[h + 1]'hh) * g (c.getLast?.getD (vs[h + 1]'hh))) :=
        (sum_fiberwise_of_maps_to hmaps_l _).symm
    _ ≤ ∑ l ∈ Icc 1 (Fintype.card V),
          Real.exp (2 * η) * f (vs[h + 1]'hh) *
            (Real.exp (η * (l : ℝ)) *
              ∑ w : V, nbP (SCClkRows.restr H T_root) d l (vs[h + 1]'hh) w * g w) := by
        refine sum_le_sum fun l _ => ?_
        have hfib_w : ∑ c ∈ Pset.filter (fun c => c.length - 1 = l),
            ((d : ℝ)⁻¹) ^ (c.length - 1) *
              (Real.exp (2 * η) * Real.exp (η * ((c.length - 1 : ℕ) : ℝ)) *
                f (vs[h + 1]'hh) * g (c.getLast?.getD (vs[h + 1]'hh))) =
            ∑ w : V, ∑ c ∈ (Pset.filter (fun c => c.length - 1 = l)).filter
                (fun c => c.getLast?.getD (vs[h + 1]'hh) = w),
              ((d : ℝ)⁻¹) ^ l *
                (Real.exp (2 * η) * Real.exp (η * (l : ℝ)) *
                  f (vs[h + 1]'hh) * g w) := by
          rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun c : List V => c.getLast?.getD (vs[h + 1]'hh))
            (fun _ _ => mem_univ _)]
          refine sum_congr rfl fun w _ => sum_congr rfl fun c hc => ?_
          rw [(mem_filter.1 (mem_filter.1 hc).1).2, (mem_filter.1 hc).2]
        rw [hfib_w, mul_sum, mul_sum]
        refine sum_le_sum fun w _ => ?_
        rw [sum_const, nsmul_eq_mul]
        have hcard_le : (((Pset.filter (fun c => c.length - 1 = l)).filter
            (fun c => c.getLast?.getD (vs[h + 1]'hh) = w)).card : ℝ) ≤
            (((SCGen.nbw (SCClkRows.restr H T_root) l).filter
              (fun c => c.head? = some (vs[h + 1]'hh) ∧ c.getLast? = some w)).card : ℝ) := by
          exact_mod_cast card_le_card fun c hc => by
            have hc1 := mem_filter.1 hc
            have hc2 := mem_filter.1 hc1.1
            obtain ⟨_, w', _, hlast, hnb, _⟩ := hPset_nb c hc2.1
            rw [hlast, Option.getD_some] at hc1
            rw [hc2.2, hc1.2] at hnb
            exact hnb
        have hfac_nn : 0 ≤ Real.exp (2 * η) * f (vs[h + 1]'hh) * Real.exp (η * (l : ℝ)) * g w :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn _))
            (Real.exp_pos _).le) (hg_nn w)
        have hdinv_nn : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
        have hnb_le : (((Pset.filter (fun c => c.length - 1 = l)).filter
            (fun c => c.getLast?.getD (vs[h + 1]'hh) = w)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l ≤ nbP (SCClkRows.restr H T_root) d l (vs[h + 1]'hh) w := by
          unfold nbP; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_le hdinv_nn
        calc (((Pset.filter (fun c => c.length - 1 = l)).filter
                (fun c => c.getLast?.getD (vs[h + 1]'hh) = w)).card : ℝ) *
              (((d : ℝ)⁻¹) ^ l *
                (Real.exp (2 * η) * Real.exp (η * (l : ℝ)) * f (vs[h + 1]'hh) * g w))
            = ((((Pset.filter (fun c => c.length - 1 = l)).filter
                (fun c => c.getLast?.getD (vs[h + 1]'hh) = w)).card : ℝ) * ((d : ℝ)⁻¹) ^ l) *
              (Real.exp (2 * η) * f (vs[h + 1]'hh) * Real.exp (η * (l : ℝ)) * g w) := by ring
          _ ≤ nbP (SCClkRows.restr H T_root) d l (vs[h + 1]'hh) w *
              (Real.exp (2 * η) * f (vs[h + 1]'hh) * Real.exp (η * (l : ℝ)) * g w) :=
              mul_le_mul_of_nonneg_right hnb_le hfac_nn
          _ = Real.exp (2 * η) * f (vs[h + 1]'hh) *
              (Real.exp (η * (l : ℝ)) *
                (nbP (SCClkRows.restr H T_root) d l (vs[h + 1]'hh) w * g w)) := by ring
    _ = Real.exp (2 * η) * f (vs[h + 1]'hh) * P'f (vs[h + 1]'hh) := by rw [← mul_sum]

/-- Steps 2–3 of `(S11)`: `ℓ²` bound on `P'f` from `(S7)` at `q = 2`. -/
private lemma pv_single_s11_l2 {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) {T_root B : Finset V} {vs : List V}
    {c_s7 C_s7 δ1 : ℝ} (hc_s7 : 0 < c_s7) (hC_s7 : 0 ≤ C_s7) (hδ1_le : δ1 ≤ c_s7)
    (hS7_T : ∀ (l : ℕ) (g : V → ℝ), (∀ v, 0 ≤ g v) →
      ∑ x, (∑ y, nbP (SCClkRows.restr H T_root) d l x y * g y) ^ (2 : ℝ) ≤
        (C_s7 * Real.exp (-(c_s7 * (l : ℝ)))) ^ (2 : ℝ) * ∑ y, g y ^ (2 : ℝ)) :
    let η : ℝ := c_s7 / 2
    let C_P : ℝ := C_s7 / (1 - Real.exp (-η))
    let f : V → ℝ := fun v => expDistWt H η v B
    let Y_Γ : Finset V := T_root.filter (fun w => w ∈ vs ∨ ∃ u ∈ vs, H.Adj u w)
    let g : V → ℝ := fun w => if w ∈ Y_Γ then f w else 0
    let P'f : V → ℝ := fun v =>
      ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
        ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w
    ∑ v : V, P'f v ^ 2 ≤
      C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) *
        ∑ u ∈ vs.toFinset, expDistWt H δ1 u B := by
  classical
  intro η C_P f Y_Γ g P'f
  have hη_pos : 0 < η := by positivity
  have h1exp_pos : 0 < 1 - Real.exp (-η) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hf_nn : ∀ v, 0 ≤ f v := fun v => SCArms.expDistWt_nonneg H η v B
  have hg_nn : ∀ w, 0 ≤ g w := fun w => by
    simp only [g]; split_ifs <;> [exact hf_nn w; exact le_rfl]
  have hnbP_nn : ∀ l v w, 0 ≤ nbP (SCClkRows.restr H T_root) d l v w := fun l v w => by
    unfold nbP; exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hP'f_l2 : Real.sqrt (∑ v : V, P'f v ^ 2) ≤ C_P * Real.sqrt (∑ w : V, g w ^ 2) := by
    have hmink := pv_single_l2_sum_le (Icc 1 (Fintype.card V)) (univ : Finset V)
      (fun l v => Real.exp (η * (l : ℝ)) * ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w)
      (fun l _ v _ => mul_nonneg (Real.exp_pos _).le
        (sum_nonneg fun w _ => mul_nonneg (hnbP_nn l v w) (hg_nn w)))
    have hlayer : ∀ l ∈ Icc 1 (Fintype.card V),
        Real.sqrt (∑ v : V, (Real.exp (η * (l : ℝ)) *
            ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2) ≤
          C_s7 * (Real.exp (-η)) ^ l * Real.sqrt (∑ w : V, g w ^ 2) := by
      intro l _
      have hs7 := hS7_T l g hg_nn
      have hrpow2 : ∀ {t : ℝ}, 0 ≤ t → t ^ (2 : ℝ) = t ^ 2 := fun ht => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsum_sq : ∑ v : V, (∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2 ≤
          (C_s7 * Real.exp (-(c_s7 * (l : ℝ)))) ^ 2 * ∑ w : V, g w ^ 2 := by
        convert hs7 using 1
        · refine sum_congr rfl fun v _ => (hrpow2 (sum_nonneg fun w _ =>
            mul_nonneg (hnbP_nn l v w) (hg_nn w))).symm
        · rw [hrpow2 (mul_nonneg hC_s7 (Real.exp_pos _).le)]
          congr 1; refine sum_congr rfl fun w _ => (hrpow2 (hg_nn w)).symm
      have hfactor : ∑ v : V, (Real.exp (η * (l : ℝ)) *
            ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2 =
          Real.exp (η * (l : ℝ)) ^ 2 *
            ∑ v : V, (∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun v _ => mul_pow _ _ 2
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
      have hsq_le : Real.sqrt (∑ v : V, (∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2) ≤
          C_s7 * Real.exp (-(c_s7 * (l : ℝ))) * Real.sqrt (∑ w : V, g w ^ 2) := by
        calc Real.sqrt (∑ v : V, (∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2)
            ≤ Real.sqrt ((C_s7 * Real.exp (-(c_s7 * (l : ℝ)))) ^ 2 * ∑ w : V, g w ^ 2) :=
              Real.sqrt_le_sqrt hsum_sq
          _ = C_s7 * Real.exp (-(c_s7 * (l : ℝ))) * Real.sqrt (∑ w : V, g w ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC_s7 (Real.exp_pos _).le)]
      calc Real.exp (η * (l : ℝ)) *
            Real.sqrt (∑ v : V, (∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2)
          ≤ Real.exp (η * (l : ℝ)) *
              (C_s7 * Real.exp (-(c_s7 * (l : ℝ))) * Real.sqrt (∑ w : V, g w ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
        _ = C_s7 * (Real.exp (η * (l : ℝ)) * Real.exp (-(c_s7 * (l : ℝ)))) *
              Real.sqrt (∑ w : V, g w ^ 2) := by ring
        _ = C_s7 * (Real.exp (-η)) ^ l * Real.sqrt (∑ w : V, g w ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 3; simp only [η]; ring
    have hgeom : ∑ l ∈ Icc 1 (Fintype.card V), (Real.exp (-η)) ^ l ≤ 1 / (1 - Real.exp (-η)) := by
      have hsub_icc : Icc 1 (Fintype.card V) ⊆ range (Fintype.card V + 1) :=
        fun l hl => mem_range.2 (by have := (mem_Icc.1 hl).2; omega)
      have hlt1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      calc ∑ l ∈ Icc 1 (Fintype.card V), (Real.exp (-η)) ^ l
          ≤ ∑ l ∈ range (Fintype.card V + 1), (Real.exp (-η)) ^ l :=
            sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
        _ = (1 - (Real.exp (-η)) ^ (Fintype.card V + 1)) / (1 - Real.exp (-η)) := by
            rw [geom_sum_eq hlt1.ne, ← neg_sub 1 _, ← neg_sub 1 (Real.exp (-η)), neg_div_neg_eq]
        _ ≤ 1 / (1 - Real.exp (-η)) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-η)).le (Fintype.card V + 1)])
              h1exp_pos.le
    calc Real.sqrt (∑ v : V, P'f v ^ 2)
        ≤ ∑ l ∈ Icc 1 (Fintype.card V), Real.sqrt (∑ v : V, (Real.exp (η * (l : ℝ)) *
            ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w) ^ 2) := hmink
      _ ≤ ∑ l ∈ Icc 1 (Fintype.card V), C_s7 * (Real.exp (-η)) ^ l * Real.sqrt (∑ w : V, g w ^ 2) :=
          sum_le_sum hlayer
      _ = C_s7 * Real.sqrt (∑ w : V, g w ^ 2) * ∑ l ∈ Icc 1 (Fintype.card V), (Real.exp (-η)) ^ l := by
          rw [mul_sum]; refine sum_congr rfl fun l _ => by ring
      _ ≤ C_s7 * Real.sqrt (∑ w : V, g w ^ 2) * (1 / (1 - Real.exp (-η))) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC_s7 (Real.sqrt_nonneg _))
      _ = C_P * Real.sqrt (∑ w : V, g w ^ 2) := by simp only [C_P]; ring
  have hg_sq_le : ∑ w : V, g w ^ 2 ≤ ((d : ℝ) + 2) * Real.exp (2 * η) * ∑ u ∈ vs.toFinset, f u ^ 2 := by
    have hY_sub : Y_Γ ⊆ vs.toFinset.biUnion (fun u => insert u (H.neighborFinset u)) := by
      intro w hw
      rcases (mem_filter.1 hw).2 with hw_in | ⟨u, hu, hadj⟩
      · exact mem_biUnion.2 ⟨w, List.mem_toFinset.2 hw_in, mem_insert_self _ _⟩
      · exact mem_biUnion.2 ⟨u, List.mem_toFinset.2 hu,
          mem_insert_of_mem ((H.mem_neighborFinset _ _).2 hadj)⟩
    have hg_eq : ∑ w : V, g w ^ 2 = ∑ w ∈ Y_Γ, f w ^ 2 := by
      rw [← sum_filter_add_sum_filter_not univ (fun w => w ∈ Y_Γ)]
      have h1 : ∑ w ∈ univ.filter (fun w => w ∈ Y_Γ), g w ^ 2 = ∑ w ∈ Y_Γ, f w ^ 2 := by
        rw [show univ.filter (fun w => w ∈ Y_Γ) = Y_Γ by ext w; simp]
        exact sum_congr rfl fun w hw => by simp [g, hw]
      have h2 : ∑ w ∈ univ.filter (fun w => w ∉ Y_Γ), g w ^ 2 = 0 :=
        sum_eq_zero fun w hw => by simp [g, (mem_filter.1 hw).2]
      rw [h1, h2, add_zero]
    rw [hg_eq]
    calc ∑ w ∈ Y_Γ, f w ^ 2
        ≤ ∑ w ∈ vs.toFinset.biUnion (fun u => insert u (H.neighborFinset u)), f w ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hY_sub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ u ∈ vs.toFinset, ∑ w ∈ insert u (H.neighborFinset u), f w ^ 2 :=
          pv_single_sum_biUnion_le _ _ (fun _ => sq_nonneg _)
      _ ≤ ∑ u ∈ vs.toFinset, ((d : ℝ) + 2) * Real.exp (2 * η) * f u ^ 2 := by
          refine sum_le_sum fun u _ => ?_
          have hfw : ∀ w ∈ insert u (H.neighborFinset u), f w ^ 2 ≤ Real.exp (2 * η) * f u ^ 2 := by
            intro w hw
            have hle : f w ≤ Real.exp η * f u := by
              rcases mem_insert.1 hw with rfl | hnbr
              · exact le_mul_of_one_le_left (hf_nn _) (Real.one_le_exp hη_pos.le)
              · exact pv_single_expDistWt_adj_le hη_pos.le ((H.mem_neighborFinset _ _).1 hnbr) B
            calc f w ^ 2 ≤ (Real.exp η * f u) ^ 2 := pow_le_pow_left₀ (hf_nn w) hle 2
              _ = Real.exp (2 * η) * f u ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
          have hcard : ((insert u (H.neighborFinset u)).card : ℝ) ≤ (d : ℝ) + 2 := by
            have h1 : (insert u (H.neighborFinset u)).card ≤ (H.neighborFinset u).card + 1 :=
              card_insert_le _ _
            rw [H.card_neighborFinset_eq_degree] at h1
            have := hdeg u
            exact_mod_cast (by omega : (insert u (H.neighborFinset u)).card ≤ d + 2)
          calc ∑ w ∈ insert u (H.neighborFinset u), f w ^ 2
              ≤ ∑ _w ∈ insert u (H.neighborFinset u), Real.exp (2 * η) * f u ^ 2 := sum_le_sum hfw
            _ = ((insert u (H.neighborFinset u)).card : ℝ) * (Real.exp (2 * η) * f u ^ 2) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 2) * (Real.exp (2 * η) * f u ^ 2) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            _ = ((d : ℝ) + 2) * Real.exp (2 * η) * f u ^ 2 := by ring
      _ = ((d : ℝ) + 2) * Real.exp (2 * η) * ∑ u ∈ vs.toFinset, f u ^ 2 := by rw [← mul_sum]
  have hf_sq_le_A : ∑ u ∈ vs.toFinset, f u ^ 2 ≤ ∑ u ∈ vs.toFinset, expDistWt H δ1 u B := by
    refine sum_le_sum fun u _ => ?_
    have hsq : f u ^ 2 = expDistWt H (2 * η) u B := by
      rw [show f u ^ 2 = f u ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        pv_single_expDistWt_rpow two_pos]
    rw [hsq]
    exact pv_single_expDistWt_mono (by simp only [η]; linarith) u B
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP'f_l2 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h1
  calc ∑ v : V, P'f v ^ 2
      ≤ C_P ^ 2 * ∑ w : V, g w ^ 2 := h1
    _ ≤ C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η) * ∑ u ∈ vs.toFinset, f u ^ 2) :=
        mul_le_mul_of_nonneg_left hg_sq_le (sq_nonneg _)
    _ ≤ C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η) * ∑ u ∈ vs.toFinset, expDistWt H δ1 u B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_sq_le_A (by positivity)) (sq_nonneg _)
    _ = C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) * ∑ u ∈ vs.toFinset, expDistWt H δ1 u B := by ring

/-- Step 4 of `(S11)`: Hölder combination of the `p₁` and `q₁` sums along `vs`. -/
private lemma pv_single_s11_holder {d : ℕ} {H : SimpleGraph V} {B : Finset V}
    {vs : List V} (hnd_vs : vs.Nodup) {n : ℕ} (hvs_len : vs.length = n + 1)
    {b η C_P C12 : ℝ} (hb_gt1 : 1 < b) (hη_pos : 0 < η) (hCP_nn : 0 ≤ C_P) (hC12_nn : 0 ≤ C12)
    {P'f : V → ℝ} (hP'f_nn : ∀ v, 0 ≤ P'f v)
    (hP'f_sq_le : ∑ v : V, P'f v ^ 2 ≤
      C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) *
        ∑ u ∈ vs.toFinset, expDistWt H ((2 / (2 * b - 1)) * η) u B) :
    C12 * Real.exp (2 * η / b) *
        ∑ h : Fin n, expDistWt H η (vs[h.1 + 1]'(by omega)) B ^ (1 / b) *
          P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b) ≤
      (C12 * Real.exp (2 * η / b) * C_P ^ (1 / b) *
          (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b))) *
        ∑ u ∈ vs.toFinset, expDistWt H ((2 / (2 * b - 1)) * η) u B := by
  set δ1 : ℝ := (2 / (2 * b - 1)) * η with hδ1_def
  set A_sum : ℝ := ∑ u ∈ vs.toFinset, expDistWt H δ1 u B with hAsum_def
  have hAsum_nn : 0 ≤ A_sum := sum_nonneg fun u _ => SCArms.expDistWt_nonneg H δ1 u B
  set p₁ : ℝ := 2 * b / (2 * b - 1) with hp1_def
  set q₁ : ℝ := 2 * b with hq1_def
  have hp1_pos : 0 < p₁ := by rw [hp1_def]; exact div_pos (by linarith) (by linarith)
  have hq1_pos : 0 < q₁ := by rw [hq1_def]; linarith
  have hinv_sum : 1 / p₁ + 1 / q₁ = 1 := by rw [hp1_def, hq1_def]; field_simp; ring
  have hconj : p₁.HolderConjugate q₁ := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [hp1_def, one_lt_div (by linarith)]; linarith, ?_⟩
    simpa [one_div] using hinv_sum
  have hinj_vs : Function.Injective (fun h : Fin n => vs[h.1 + 1]'(by omega)) := by
    intro h₁ h₂ heq
    have hidx : h₁.1 + 1 = h₂.1 + 1 :=
      (hnd_vs.getElem_inj_iff (i := h₁.1 + 1) (j := h₂.1 + 1) (hi := by omega)
        (hj := by omega)).1 heq
    exact Fin.ext (by omega)
  let Fh : Fin n → ℝ := fun h => expDistWt H η (vs[h.1 + 1]'(by omega)) B ^ (1 / b)
  let Gh : Fin n → ℝ := fun h => P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b)
  have hFh_nn : ∀ h ∈ (univ : Finset (Fin n)), 0 ≤ Fh h :=
    fun h _ => Real.rpow_nonneg (SCArms.expDistWt_nonneg H η _ B) _
  have hGh_nn : ∀ h ∈ (univ : Finset (Fin n)), 0 ≤ Gh h :=
    fun h _ => Real.rpow_nonneg (hP'f_nn _) _
  have hF_sum : ∑ h : Fin n, Fh h ^ p₁ ≤ A_sum := by
    have hpow_eq : ∀ h : Fin n, Fh h ^ p₁ = expDistWt H δ1 (vs[h.1 + 1]'(by omega)) B := by
      intro h
      dsimp only [Fh]
      rw [← Real.rpow_mul (SCArms.expDistWt_nonneg H η _ B),
        pv_single_expDistWt_rpow (mul_pos (div_pos one_pos (by linarith)) hp1_pos)]
      congr 1; rw [hp1_def, hδ1_def, hq1_def]; field_simp
    simp_rw [hpow_eq]
    calc ∑ h : Fin n, expDistWt H δ1 (vs[h.1 + 1]'(by omega)) B
        = ∑ u ∈ univ.image (fun h : Fin n => vs[h.1 + 1]'(by omega)), expDistWt H δ1 u B :=
          (sum_image (f := fun u => expDistWt H δ1 u B)
            (g := fun h : Fin n => vs[h.1 + 1]'(by omega))
            (fun a _ b _ hab => hinj_vs hab)).symm
      _ ≤ A_sum :=
          sum_le_sum_of_subset_of_nonneg (fun u hu => by
            obtain ⟨h, _, rfl⟩ := mem_image.1 hu
            exact List.mem_toFinset.2 (List.getElem_mem _))
            (fun u _ _ => SCArms.expDistWt_nonneg H δ1 u B)
  have hG_sum : ∑ h : Fin n, Gh h ^ q₁ ≤ ∑ v : V, P'f v ^ 2 := by
    have hpow_eq : ∀ h : Fin n, Gh h ^ q₁ = P'f (vs[h.1 + 1]'(by omega)) ^ 2 := by
      intro h
      dsimp only [Gh]
      rw [← Real.rpow_mul (hP'f_nn _), hq1_def,
        show (1 / b) * (2 * b) = ((2 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_natCast]
    simp_rw [hpow_eq]
    calc ∑ h : Fin n, P'f (vs[h.1 + 1]'(by omega)) ^ 2
        = ∑ v ∈ univ.image (fun h : Fin n => vs[h.1 + 1]'(by omega)), P'f v ^ 2 :=
          (sum_image (f := fun v => P'f v ^ 2)
            (g := fun h : Fin n => vs[h.1 + 1]'(by omega))
            (fun a _ b _ hab => hinj_vs hab)).symm
      _ ≤ ∑ v : V, P'f v ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) (f := Fh) (g := Gh) hconj
    hFh_nn hGh_nn
  have h1 : (∑ h : Fin n, Fh h ^ p₁) ^ (1 / p₁) ≤ A_sum ^ (1 / p₁) :=
    Real.rpow_le_rpow (sum_nonneg fun h _ => Real.rpow_nonneg (hFh_nn h (mem_univ h)) _)
      hF_sum (div_nonneg zero_le_one hp1_pos.le)
  have h2 : (∑ h : Fin n, Gh h ^ q₁) ^ (1 / q₁) ≤
      (C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) * A_sum) ^ (1 / q₁) :=
    Real.rpow_le_rpow (sum_nonneg fun h _ => Real.rpow_nonneg (hGh_nn h (mem_univ h)) _)
      (hG_sum.trans hP'f_sq_le) (div_nonneg zero_le_one hq1_pos.le)
  have hd2_nn : 0 ≤ ((d : ℝ) + 2) * Real.exp (2 * η) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have h3 : (C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) * A_sum) ^ (1 / q₁) =
      C_P ^ (1 / b) * (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) * A_sum ^ (1 / q₁) := by
    rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) hd2_nn) hAsum_nn,
      Real.mul_rpow (sq_nonneg _) hd2_nn,
      show C_P ^ 2 = C_P ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_mul hCP_nn, hq1_def, show (2 : ℝ) * (1 / (2 * b)) = 1 / b by field_simp]
  have hApow : A_sum ^ (1 / p₁) * A_sum ^ (1 / q₁) = A_sum := by
    rcases hAsum_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (div_ne_zero one_ne_zero hp1_pos.ne'), zero_mul]
    · rw [← Real.rpow_add hpos, hinv_sum, Real.rpow_one]
  have hprod_bound : (∑ h : Fin n, Fh h ^ p₁) ^ (1 / p₁) *
      (∑ h : Fin n, Gh h ^ q₁) ^ (1 / q₁) ≤
      C_P ^ (1 / b) * (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) * A_sum := by
    calc (∑ h : Fin n, Fh h ^ p₁) ^ (1 / p₁) * (∑ h : Fin n, Gh h ^ q₁) ^ (1 / q₁)
        ≤ A_sum ^ (1 / p₁) * (C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) * A_sum) ^ (1 / q₁) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (sum_nonneg fun h _ =>
            Real.rpow_nonneg (hGh_nn h (mem_univ h)) _) _) (Real.rpow_nonneg hAsum_nn _)
      _ = C_P ^ (1 / b) * (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) *
            (A_sum ^ (1 / p₁) * A_sum ^ (1 / q₁)) := by rw [h3]; ring
      _ = C_P ^ (1 / b) * (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) * A_sum := by rw [hApow]
  calc C12 * Real.exp (2 * η / b) * ∑ h : Fin n, Fh h * Gh h
      ≤ C12 * Real.exp (2 * η / b) *
          (C_P ^ (1 / b) * (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) * A_sum) :=
        mul_le_mul_of_nonneg_left (hholder.trans hprod_bound)
          (mul_nonneg hC12_nn (Real.exp_pos _).le)
    _ = _ := by ring

/-- **(S11)** at one crossing (`proof/sparse.md:155–178`): for any single-crossing ordered path
`Γ ∈ opaths ord J i j` with unique chord `s(x, z)`, `∑_h |log(p_h^ord / p_h^*)| ≤ C11 (α_x + α_z)`. -/
private lemma pv_single_s11 {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) :
    ∃ (δ1 C11 : ℝ) (L₀ : ℕ), 0 < δ1 ∧ 0 ≤ C11 ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
        ∀ (act : V → ℝ), (∀ v, 0 ≤ act v ∧ act v ≤ lamc d) →
        ∀ (ω : Finset V) (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
        ∀ (Y' : Finset V), Y' ⊆ X →
        ∀ (i j : V), i ∈ Y' → j ∈ Y' → i ≠ j →
        let J := jSet H act (crowdSet H X par L) ω
        i ∈ J →
        ∀ Γ ∈ SCGen.opaths ord J i j, nChords H X par i Γ = 1 →
        ∀ (s : ℕ) (hs : s < Γ.length),
          let vs := opVerts i Γ
          let x := vs[s]'(by simp [vs, opVerts]; omega)
          let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
          s(x, z) ∈ chords H X par →
          let p := hcOcc H act J
          ∑ h : Fin Γ.length,
            |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
              Real.log (p (vs[h.1 + 1]'(by simp [vs, opVerts])) /
                (1 - p (vs[h.1]'(by simp [vs, opVerts]))))| ≤
          C11 * (alphaArm H X par δ1 (wStar H X par J) x z +
            alphaArm H X par δ1 (wStar H X par J) z x) := by
  obtain ⟨pstar, C12, hpstar2, hC12_nn, hS12⟩ := pv_single_s12 hd
  obtain ⟨L₀_s7, c_s7, C_s7, hc_s7, hC_s7, hS7⟩ := H_s7_nb 2 (by norm_num)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set b : ℝ := 1 / (1 - pstar⁻¹) with hb_def
  have hpstar_inv_lt : pstar⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hpstar_inv_pos : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
  have h1sub_pos : 0 < 1 - pstar⁻¹ := by linarith
  have hb_gt1 : 1 < b := by rw [hb_def, one_lt_div h1sub_pos]; linarith
  have hb_lt2 : b < 2 := by rw [hb_def, div_lt_iff₀ h1sub_pos]; linarith
  have hbinv : 1 / b = 1 - pstar⁻¹ := by rw [hb_def, one_div_one_div]
  set η : ℝ := c_s7 / 2 with hη_def
  have hη_pos : 0 < η := by positivity
  set δ1 : ℝ := (2 / (2 * b - 1)) * η with hδ1_def
  have h2bm1 : 1 < 2 * b - 1 := by linarith
  have hδ1_pos : 0 < δ1 := by positivity
  have hδ1_le_cs7 : δ1 ≤ c_s7 := by
    rw [hδ1_def, hη_def]
    have : 2 / (2 * b - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  set C_P : ℝ := C_s7 / (1 - Real.exp (-η)) with hCP_def
  have h1exp_pos : 0 < 1 - Real.exp (-η) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hCP_nn : 0 ≤ C_P := div_nonneg hC_s7 h1exp_pos.le
  set C11 : ℝ := C12 * Real.exp (2 * η / b) * C_P ^ (1 / b) *
      (((d : ℝ) + 2) * Real.exp (2 * η)) ^ (1 / (2 * b)) with hC11_def
  have hC11_nn : 0 ≤ C11 := by positivity
  refine ⟨δ1, C11, L₀_s7, hδ1_pos, hC11_nn, ?_⟩
  intro L hL V _ _ H _ X par hdeg hpar act hact ω ord hord Y' hY'X i j hiY' hjY' hij J hiJ
    Γ hΓ h1 s hs vs x z hxz_chord p
  classical
  have hact_nn : ∀ v, 0 ≤ act v := fun v => (hact v).1
  obtain ⟨s', hs', hcp_xz', _, _, _, htrx', htrz', _, _, _, _, hfe', hvs_tr', hfinset', hdisj', _⟩ :=
    pv_single_crossing_struct hpar hord (hY'X hiY') (hY'X hjY') hiY' hjY' hiJ hij hΓ h1
  have hs_eq : s = s' := by
    by_contra hne
    have hfe_s := hfe' s hs hne
    have hch_s : IsChord H X par s(x, z) := (mem_filter.1 hxz_chord).2
    exact hch_s.2.2 hfe_s
  subst hs_eq
  obtain ⟨hsub_op, hnd_vs, hch_vs, _, hdel_op⟩ :=
    (pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.2 Γ hΓ
  have hvs_len : vs.length = Γ.length + 1 := by simp only [vs, opVerts, List.length_cons, List.length_map]
  have hop_len : (opVerts i Γ).length = Γ.length + 1 := hvs_len
  let B : Finset V := wStar H X par J \ {x, z}
  let T_root : Finset V := J.filter (Rooted H X)
  have hT_cond : ∀ v ∈ T_root, Rooted H X v ∧ v ∉ crowdSet H X par L := by
    intro v hv
    have hv' := mem_filter.1 hv
    exact ⟨hv'.2, (mem_filter.1 hv'.1).2.1⟩
  let f : V → ℝ := fun v => expDistWt H η v B
  have hf_nn : ∀ v, 0 ≤ f v := fun v => SCArms.expDistWt_nonneg H η v B
  let Y_Γ : Finset V := T_root.filter (fun w => w ∈ vs ∨ ∃ u ∈ vs, H.Adj u w)
  let g : V → ℝ := fun w => if w ∈ Y_Γ then f w else 0
  have hg_nn : ∀ w, 0 ≤ g w := fun w => by dsimp only [g]; split_ifs <;> [exact hf_nn w; exact le_rfl]
  let P'f : V → ℝ := fun v =>
    ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
      ∑ w, nbP (SCClkRows.restr H T_root) d l v w * g w
  have hnbP_nn : ∀ l v w, 0 ≤ nbP (SCClkRows.restr H T_root) d l v w := fun l v w => by
    unfold nbP; exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hP'f_nn : ∀ v, 0 ≤ P'f v := fun v =>
    sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le
      (sum_nonneg fun w _ => mul_nonneg (hnbP_nn l v w) (hg_nn w))
  have hterm : ∀ h : Fin Γ.length,
      |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
        Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))| ≤
      C12 * Real.exp (2 * η / b) * (f (vs[h.1 + 1]'(by omega)) ^ (1 / b) *
        P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b)) := by
    intro h
    have hvh_eq : (Γ[h.1]).2 = vs[h.1 + 1]'(by omega) := by
      simp only [vs, opVerts, List.getElem_cons_succ, List.getElem_map]
    have hadj_h : H.Adj (vs[h.1]'(by omega)) (vs[h.1 + 1]'(by omega)) :=
      List.isChain_iff_getElem.1 hch_vs h.1 (by omega)
    have hv_prev_J : vs[h.1]'(by omega) ∈ J := (hvs_tr' h.1 (by omega)).2.1
    have hv_cur_J : vs[h.1 + 1]'(by omega) ∈ J := (hvs_tr' (h.1 + 1) (by omega)).2.1
    have hp_star : p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))) =
        hcOcc H act (J.erase (vs[h.1]'(by omega))) (vs[h.1 + 1]'(by omega)) :=
      (pv_single_hcOcc_erase_adj hact_nn hv_prev_J hv_cur_J hadj_h).symm
    rw [hvh_eq, hp_star]
    obtain ⟨hR12, hdel_h⟩ := hdel_op h.1 h.2
    have hv_in_R1 : vs[h.1 + 1]'(by omega) ∈ (Γ[h.1]).1 := by
      rw [← hvh_eq]; exact (hsub_op _ (List.getElem_mem h.2)).2
    have hact_pos : 0 < act (vs[h.1 + 1]'(by omega)) :=
      lt_of_le_of_ne (hact_nn _) (Ne.symm (mem_filter.1 hv_cur_J).2.2.1)
    obtain ⟨Pset, hPset_spec, hlog_le⟩ := hS12 V H hdeg act hact (Γ[h.1]).1
      (J.erase (vs[h.1]'(by omega))) hR12 (vs[h.1 + 1]'(by omega)) hv_in_R1 hact_pos
      ⟨vs[h.1]'(by omega), notMem_erase _ _, hadj_h⟩
    have hPset_sum : ∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1) ≤
        Real.exp (2 * η) * f (vs[h.1 + 1]'(by omega)) * P'f (vs[h.1 + 1]'(by omega)) :=
      pv_single_s11_pterm hpar hnd_vs hch_vs (by omega : s + 1 < vs.length)
        (fun r hr hrs => hfe' r (by omega) hrs)
        (fun r hr => ⟨(hvs_tr' r hr).1, (hvs_tr' r hr).2.1⟩)
        (by rw [htrx', htrz']; exact hij) hη_pos (by omega : h.1 + 1 < vs.length)
        hv_in_R1 hdel_h hPset_spec
    have hpow_le : (∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1)) ^ (1 - pstar⁻¹) ≤
        Real.exp (2 * η / b) * (f (vs[h.1 + 1]'(by omega)) ^ (1 / b) *
          P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b)) := by
      rw [← hbinv]
      have h1 := Real.rpow_le_rpow (z := 1 / b) (sum_nonneg fun _ _ => by positivity) hPset_sum
        (div_nonneg zero_le_one (by linarith))
      rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (hf_nn _)) (hP'f_nn _),
        Real.mul_rpow (Real.exp_pos _).le (hf_nn _), ← Real.exp_mul,
        show 2 * η * (1 / b) = 2 * η / b by ring, mul_assoc] at h1
      exact h1
    calc |Real.log (hcOcc H act (Γ[h.1]).1 (vs[h.1 + 1]'(by omega))) -
            Real.log (hcOcc H act (J.erase (vs[h.1]'(by omega))) (vs[h.1 + 1]'(by omega)))|
        ≤ C12 * (∑ c ∈ Pset, ((d : ℝ)⁻¹) ^ (c.length - 1)) ^ (1 - pstar⁻¹) := hlog_le
      _ ≤ C12 * (Real.exp (2 * η / b) * (f (vs[h.1 + 1]'(by omega)) ^ (1 / b) *
            P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b))) :=
          mul_le_mul_of_nonneg_left hpow_le hC12_nn
      _ = _ := by ring
  have hP'f_sq_le : ∑ v : V, P'f v ^ 2 ≤
      C_P ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * η)) * ∑ u ∈ vs.toFinset, expDistWt H δ1 u B :=
    pv_single_s11_l2 hdeg hc_s7 hC_s7 hδ1_le_cs7 (hS7 L hL V H X par hdeg hpar T_root hT_cond)
  have hsum_A : ∑ u ∈ vs.toFinset, expDistWt H δ1 u B =
      alphaArm H X par δ1 (wStar H X par J) x z + alphaArm H X par δ1 (wStar H X par J) z x := by
    rw [hfinset', sum_union hdisj']
    unfold alphaArm
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.pair_comm z x]
  rw [← hsum_A]
  calc ∑ h : Fin Γ.length,
        |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
          Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))|
      ≤ ∑ h : Fin Γ.length, C12 * Real.exp (2 * η / b) *
          (f (vs[h.1 + 1]'(by omega)) ^ (1 / b) * P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b)) :=
        sum_le_sum fun h _ => hterm h
    _ = C12 * Real.exp (2 * η / b) *
          ∑ h : Fin Γ.length, f (vs[h.1 + 1]'(by omega)) ^ (1 / b) *
            P'f (vs[h.1 + 1]'(by omega)) ^ (1 / b) := by rw [← mul_sum]
    _ ≤ C11 * ∑ u ∈ vs.toFinset, expDistWt H δ1 u B :=
        pv_single_s11_holder hnd_vs hvs_len hb_gt1 hη_pos hCP_nn hC12_nn hP'f_nn hP'f_sq_le

end s11

/-! ## Section 6: Complex-to-real bridges and `(S8)` along a single-crossing path -/

section s8bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pv_single_crowdSet_mono {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) : crowdSet H X par L₁ ⊆ crowdSet H X par L₂ := by
  classical
  intro v hv
  obtain ⟨e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hplen⟩, hve⟩ := (mem_filter.1 hv).2
  exact mem_filter.2 ⟨mem_univ _, e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hplen.trans hL⟩, hve⟩

private lemma pv_single_rootActC_ofReal (d : ℕ) (r : ℝ) :
    rootActC d (r : ℂ) = (rootAct d r : ℂ) := by
  unfold rootActC rootAct
  push_cast; rfl

private lemma pv_single_actLab_eq_actC {d : ℕ} {X Y' : Finset V} (hY'X : Y' ⊆ X)
    (u : V → ℝ) {i j : V} (y : V → ℂ) (hyi : y i = cl u i) (hyj : y j = cl u j) :
    actLab X d u Y' y = actC d (extAct d X u) ((Y'.erase i).erase j) y := by
  funext v
  unfold actLab actC
  by_cases hv : v ∈ Y'
  · rw [if_pos hv]
    by_cases hvj : v = j
    · subst hvj
      rw [if_neg (notMem_erase _ _), hyj, cl, pv_single_rootActC_ofReal, extAct, if_pos (hY'X hv)]
    · by_cases hvi : v = i
      · subst hvi
        rw [if_neg (fun h => (notMem_erase v Y') (mem_erase.1 h).2), hyi, cl,
          pv_single_rootActC_ofReal, extAct, if_pos (hY'X hv)]
      · rw [if_pos (mem_erase.2 ⟨hvj, mem_erase.2 ⟨hvi, hv⟩⟩)]
  · rw [if_neg hv, if_neg (fun h => hv (mem_erase.1 (mem_erase.1 h).2).2)]

private lemma pv_single_actLab_cl_eq_ofReal {d : ℕ} {X Y' : Finset V} (hY'X : Y' ⊆ X)
    (u : V → ℝ) : actLab X d u Y' (cl u) = fun v => (extAct d X u v : ℂ) := by
  funext v
  unfold actLab
  split_ifs with hv
  · rw [cl, pv_single_rootActC_ofReal, extAct, if_pos (hY'X hv)]
  · rfl

private lemma pv_single_Zf_ofReal {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℝ)
    (T : Finset V) : SCGen.Zf H (fun v => (b v : ℂ)) T = ((SCGen.Zf H b T : ℝ) : ℂ) := by
  unfold SCGen.Zf; push_cast; rfl

private lemma pv_single_occf_ofReal {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℝ)
    (T : Finset V) (v : V) : SCGen.occf H (fun u => (b u : ℂ)) T v = (hcOcc H b T v : ℂ) := by
  rw [← SCGen.occf_eq_hcOcc]
  simp only [SCGen.occf, pv_single_Zf_ofReal]
  push_cast; rfl

private lemma pv_single_varf_ofReal {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℝ)
    (T : Finset V) (v : V) :
    SCGen.varf H (fun u => (b u : ℂ)) T v = (varB (hcOcc H b T v) : ℂ) := by
  unfold SCGen.varf varB
  rw [pv_single_occf_ofReal]
  push_cast; rfl

private lemma pv_single_opathW_eq_prod {H : SimpleGraph V} [DecidableRel H.Adj] {K : Type*} [Field K]
    (b : V → K) (Γ : List (Finset V × V)) :
    SCGen.opathW H b Γ = ∏ h : Fin Γ.length, (-SCGen.occf H b (Γ[h.1]).1 (Γ[h.1]).2) := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, ih, Fin.prod_univ_succ]
    rfl

private lemma pv_single_eq_of_exp_decay {a b : ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ M : ℕ, ∃ ℓ : ℂ, ‖ℓ‖ ≤ C * Real.exp (-(c * (M : ℝ))) ∧ a = b * Complex.exp ℓ) :
    a = b := by
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- Pick `M` so that `C * exp(-c M) ≤ 1` and `2 * ‖b‖ * C * exp(-c M) < ‖a - b‖`
  set K : ℝ := max (C + 1) ((2 * ‖b‖ + 1) * (C + 1) / ‖a - b‖) with hK_def
  have hK1 : C + 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by linarith) hK1
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log K / c)
  have hcM : Real.log K < c * (M : ℝ) := by have := (div_lt_iff₀ hc).1 hM; linarith
  have hexp_lt : Real.exp (-(c * (M : ℝ))) < K⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log hKpos, inv_lt_inv₀ (Real.exp_pos _) (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 hcM
  obtain ⟨ℓ, hℓ_le, hab⟩ := h M
  have hCexp_lt : C * Real.exp (-(c * (M : ℝ))) < ‖a - b‖ / (2 * ‖b‖ + 1) := by
    have hK_ge : (2 * ‖b‖ + 1) * (C + 1) / ‖a - b‖ ≤ K := le_max_right _ _
    have hinv_le : K⁻¹ ≤ ‖a - b‖ / ((2 * ‖b‖ + 1) * (C + 1)) := by
      rw [inv_le_comm₀ hKpos (by positivity), inv_div]
      exact hK_ge
    calc C * Real.exp (-(c * (M : ℝ)))
        ≤ (C + 1) * Real.exp (-(c * (M : ℝ))) := by nlinarith [Real.exp_pos (-(c * (M : ℝ)))]
      _ < (C + 1) * K⁻¹ := mul_lt_mul_of_pos_left hexp_lt (by linarith)
      _ ≤ (C + 1) * (‖a - b‖ / ((2 * ‖b‖ + 1) * (C + 1))) :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ = ‖a - b‖ / (2 * ‖b‖ + 1) := by field_simp
  have hCexp_le1 : C * Real.exp (-(c * (M : ℝ))) ≤ 1 := by
    have hinv1 : K⁻¹ ≤ (C + 1)⁻¹ := inv_anti₀ (by linarith) hK1
    calc C * Real.exp (-(c * (M : ℝ)))
        ≤ (C + 1) * Real.exp (-(c * (M : ℝ))) := by nlinarith [Real.exp_pos (-(c * (M : ℝ)))]
      _ ≤ (C + 1) * K⁻¹ := mul_le_mul_of_nonneg_left hexp_lt.le (by linarith)
      _ ≤ (C + 1) * (C + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv1 (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hℓ1 : ‖ℓ‖ ≤ 1 := hℓ_le.trans hCexp_le1
  have hdiff : ‖a - b‖ ≤ 2 * ‖b‖ * (C * Real.exp (-(c * (M : ℝ)))) := by
    rw [hab, show b * Complex.exp ℓ - b = b * (Complex.exp ℓ - 1) by ring, norm_mul]
    calc ‖b‖ * ‖Complex.exp ℓ - 1‖
        ≤ ‖b‖ * (2 * ‖ℓ‖) := mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hℓ1) (norm_nonneg _)
      _ ≤ ‖b‖ * (2 * (C * Real.exp (-(c * (M : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ_le zero_le_two) (norm_nonneg _)
      _ = 2 * ‖b‖ * (C * Real.exp (-(c * (M : ℝ)))) := by ring
  have hlt : 2 * ‖b‖ * (C * Real.exp (-(c * (M : ℝ)))) < ‖a - b‖ := by
    have h1 : 2 * ‖b‖ * (C * Real.exp (-(c * (M : ℝ)))) ≤
        (2 * ‖b‖ + 1) * (C * Real.exp (-(c * (M : ℝ)))) := by
      nlinarith [mul_nonneg hC (Real.exp_pos (-(c * (M : ℝ)))).le]
    have h2 : (2 * ‖b‖ + 1) * (C * Real.exp (-(c * (M : ℝ)))) < ‖a - b‖ := by
      have := mul_lt_mul_of_pos_left hCexp_lt (by positivity : (0 : ℝ) < 2 * ‖b‖ + 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  linarith

end s8bridge

/-! ## Section 7 & 8: Assembly and main theorem `pv_single_proof` / `N.pv_single` -/

section main

private lemma pv_single_peBudget_ge_s9Lhs {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) (A δ κ : ℝ) (ω : Finset V) :
    s9Lhs H X d par u Y' Y D A δ ω ≤ peBudget H X d par u Y' Y D A δ κ ω := by
  unfold peBudget
  have hcw : ∀ t : ℕ, 0 ≤ crowdW H X d par t := fun t => by
    unfold crowdW
    refine sum_nonneg fun e _ => ?_
    split_ifs
    · exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    · exact le_rfl
  have hsum_nn : 0 ≤ ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t :=
    sum_nonneg fun t _ => mul_nonneg (Real.exp_pos (-(κ * (t : ℝ)))).le (hcw t)
  linarith

private lemma pv_single_kappaC_norm_le {d : ℕ} (hd : 2 ≤ d) {a r : ℝ} (ha : 0 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 - a) :
    ‖kappaC d (r : ℂ)‖ ≤ 1 / a + 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1r : a ≤ 1 - r := by linarith
  have hd1r : 1 ≤ ((d : ℝ) - 1) + r := by linarith
  have hreal : kappaC d (r : ℂ) = ((-(1 / (1 - r)) - 1 / (((d : ℝ) - 1) + r) : ℝ) : ℂ) := by
    unfold kappaC; push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by
      have h1 : 0 < 1 / (1 - r) := div_pos one_pos (by linarith)
      have h2 : 0 < 1 / (((d : ℝ) - 1) + r) := div_pos one_pos (by linarith)
      linarith)]
  have h1 : 1 / (1 - r) ≤ 1 / a := one_div_le_one_div_of_le ha h1r
  have h2 : 1 / (((d : ℝ) - 1) + r) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hd1r
  linarith

private lemma pv_single_cRef_bounds {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    let a' := min a 1
    let cmin := Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d))
    let cmax := Real.sqrt (1 / varB (pZero d))
    0 < cmin ∧ cmin ≤ cmax ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 - a → cmin ≤ cRef d r ∧ cRef d r ≤ cmax := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hVp0 : 0 < varB (pZero d) := by
    unfold varB pZero
    have h1 : 0 < 1 / ((d : ℝ) + 1) := by positivity
    have h2 : 0 < 1 - 1 / ((d : ℝ) + 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact mul_pos h1 h2
  set a' : ℝ := min a 1 with ha'_def
  have ha'0 : 0 < a' := lt_min ha one_pos
  have ha'1 : a' ≤ 1 := min_le_right _ _
  have ha'a : a' ≤ a := min_le_left _ _
  refine ⟨Real.sqrt_pos.2 (by positivity), Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (by rw [div_le_one (by positivity)]; linarith) hVp0.le), fun r hr0 hr1 => ?_⟩
  unfold cRef
  have hb0 : a' / (d : ℝ) ≤ bRef d r := by
    unfold bRef; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hb1 : bRef d r ≤ 1 / 2 := by
    unfold bRef; rw [div_le_div_iff₀ hd_pos two_pos]; linarith
  have hVb_lo : a' / (2 * (d : ℝ)) ≤ varB (bRef d r) := by
    unfold varB
    have h1 : 1 / 2 ≤ 1 - bRef d r := by linarith
    calc a' / (2 * (d : ℝ)) = (a' / (d : ℝ)) * (1 / 2) := by ring
      _ ≤ bRef d r * (1 - bRef d r) :=
          mul_le_mul hb0 h1 (by positivity) (le_trans (by positivity) hb0)
  have hVb_hi : varB (bRef d r) ≤ 1 := by
    unfold varB
    have hnn : 0 ≤ bRef d r := le_trans (by positivity) hb0
    nlinarith
  exact ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hVb_lo hVp0.le),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hVb_hi hVp0.le)⟩

/-- `(S10)` arm-product bound on a single-crossing vertex sequence `vs`. -/
private lemma pv_single_s10_arm_bound {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} {act : V → ℝ}
    (hact_mem : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d) {J : Finset V}
    {vs : List V} {n s : ℕ} (hvs_len : vs.length = n + 1) (hs : s < n)
    (hp_01 : ∀ r : ℕ, ∀ hr : r < vs.length, 0 < hcOcc H act J (vs[r]'hr) ∧ hcOcc H act J (vs[r]'hr) < 1)
    (hdx : depth H X (vs[s]'(by omega)) = s)
    (hdz : depth H X (vs[s + 1]'(by omega)) = n - 1 - s)
    (harmx_at : ∀ t : ℕ, ∀ ht : t ≤ s, armAt H X par (vs[s]'(by omega)) t = vs[s - t]'(by omega))
    (harmz_at : ∀ t : ℕ, ∀ ht : t ≤ n - 1 - s,
      armAt H X par (vs[s + 1]'(by omega)) t = vs[s + 1 + t]'(by omega)) :
    let p := hcOcc H act J
    let x := vs[s]'(by omega)
    let z := vs[s + 1]'(by omega)
    varB (p (vs[0]'(by omega))) * ∏ h : Fin n,
        (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega)))) ≤
      lamc d * (gArm H X par p x * gArm H X par p z) := by
  intro p x z
  have hlam_pos : 0 < lamc d := lamc_pos hd
  have hact_nn : ∀ v, 0 ≤ act v := fun v => (hact_mem v).1
  have hact_le : ∀ v, act v ≤ lamc d := fun v => (hact_mem v).2
  have hgArm_nn : ∀ v, 0 ≤ gArm H X par p v := fun v => prod_nonneg fun _ _ => Real.sqrt_nonneg _
  let pSeq : ℕ → ℝ := fun r => if hr : r < vs.length then p (vs[r]'hr) else 1 / 2
  have hpSeq_01 : ∀ r ≤ n, 0 < pSeq r ∧ pSeq r < 1 := by
    intro r hr; simp only [pSeq, dif_pos (by omega : r < vs.length)]; exact hp_01 r (by omega)
  have hs10 := pv_single_s10 n pSeq hpSeq_01
  have hL_s10 : varB (p (vs[0]'(by omega))) * ∏ h : Fin n,
      (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega)))) =
      varB (pSeq 0) * ∏ h ∈ range n, (pSeq (h + 1) / (1 - pSeq h)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hp0 : varB (p (vs[0]'(by omega))) = varB (pSeq 0) := by
      change varB (p (vs[0]'(by omega))) = varB (if hr : 0 < vs.length then p (vs[0]'hr) else 1 / 2)
      rw [dif_pos (by omega : 0 < vs.length)]
    rw [hp0]
    congr 1
    refine prod_congr rfl fun h _ => ?_
    change p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))) =
      (if hr : h.1 + 1 < vs.length then p (vs[h.1 + 1]'hr) else 1 / 2) /
        (1 - if hr : h.1 < vs.length then p (vs[h.1]'hr) else 1 / 2)
    rw [dif_pos (by omega : h.1 + 1 < vs.length), dif_pos (by omega : h.1 < vs.length)]
  have hkEdge_symm : ∀ a b : V, kEdge p a b = kEdge p b a := fun a b => by
    unfold kEdge; rw [mul_comm (p a), mul_comm (1 - p a)]
  have hR_prod : ∏ h ∈ range n, kFac (pSeq h) (pSeq (h + 1)) =
      gArm H X par p x * kEdge p x z * gArm H X par p z := by
    have hlen_split : n = s + (1 + (n - 1 - s)) := by omega
    have hsplit1 : ∏ h ∈ range n, kFac (pSeq h) (pSeq (h + 1)) =
        (∏ h ∈ range s, kFac (pSeq h) (pSeq (h + 1))) *
        (kFac (pSeq s) (pSeq (s + 1)) *
          ∏ t ∈ range (n - 1 - s), kFac (pSeq (s + 1 + t)) (pSeq (s + 1 + t + 1))) := by
      conv_lhs => rw [hlen_split]
      rw [prod_range_add, prod_range_add, prod_range_one]
      congr 1; congr 1
      refine prod_congr rfl fun t _ => by congr 1 <;> congr 1 <;> omega
    rw [hsplit1]
    have hpart1 : ∏ h ∈ range s, kFac (pSeq h) (pSeq (h + 1)) = gArm H X par p x := by
      unfold gArm; rw [hdx, ← Finset.prod_range_reflect]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.1 ht
      have h1 : s - 1 - t < vs.length := by omega
      have h2 : s - 1 - t + 1 < vs.length := by omega
      simp only [pSeq, dif_pos h1, dif_pos h2]
      rw [harmx_at t (by omega), harmx_at (t + 1) (by omega), hkEdge_symm]
      show kEdge p (vs[s - 1 - t]'h1) (vs[s - 1 - t + 1]'h2) =
        kEdge p (vs[s - (t + 1)]'(by omega)) (vs[s - t]'(by omega))
      congr 1 <;> congr 1 <;> omega
    have hpart2 : kFac (pSeq s) (pSeq (s + 1)) = kEdge p x z := by
      simp only [pSeq, dif_pos (by omega : s < vs.length), dif_pos (by omega : s + 1 < vs.length)]
      rfl
    have hpart3 : ∏ t ∈ range (n - 1 - s), kFac (pSeq (s + 1 + t)) (pSeq (s + 1 + t + 1)) =
        gArm H X par p z := by
      unfold gArm; rw [hdz]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.1 ht
      simp only [pSeq, dif_pos (by omega : s + 1 + t < vs.length),
        dif_pos (by omega : s + 1 + t + 1 < vs.length)]
      rw [harmz_at t (by omega), harmz_at (t + 1) (by omega)]
      rfl
    rw [hpart1, hpart2, hpart3]; ring
  have hsqrtV : Real.sqrt (varB (pSeq 0) * varB (pSeq n)) ≤ 1 := by
    have hv1 : varB (pSeq 0) ≤ 1 := by
      obtain ⟨h0, h1⟩ := hpSeq_01 0 (Nat.zero_le _); unfold varB; nlinarith
    have hv2 : varB (pSeq n) ≤ 1 := by
      obtain ⟨h0, h1⟩ := hpSeq_01 n le_rfl; unfold varB; nlinarith
    have hv10 : 0 ≤ varB (pSeq 0) := by
      obtain ⟨h0, h1⟩ := hpSeq_01 0 (Nat.zero_le _); unfold varB; positivity
    have hv20 : 0 ≤ varB (pSeq n) := by
      obtain ⟨h0, h1⟩ := hpSeq_01 n le_rfl; unfold varB; positivity
    calc Real.sqrt (varB (pSeq 0) * varB (pSeq n))
        ≤ Real.sqrt (1 * 1) := Real.sqrt_le_sqrt (mul_le_mul hv1 hv2 hv20 zero_le_one)
      _ = 1 := by simp
  have hkxz_le : kEdge p x z ≤ lamc d := by
    have hpx := SCArms.N.a5_sq_occ_le (G := H) hact_nn hact_le J x
    have hpz := SCArms.N.a5_sq_occ_le (G := H) hact_nn hact_le J z
    have hfrac : ∀ v, 0 ≤ p v → p v ≤ 1 - 1 / (1 + lamc d) → p v / (1 - p v) ≤ lamc d := by
      intro v h0 h1
      have hden : 1 / (1 + lamc d) ≤ 1 - p v := by linarith
      have hden_pos : 0 < 1 - p v := lt_of_lt_of_le (by positivity) hden
      rw [div_le_iff₀ hden_pos]
      have h2 : lamc d * (1 / (1 + lamc d)) = 1 - 1 / (1 + lamc d) := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hden hlam_pos.le]
    unfold kEdge
    rw [(div_mul_div_comm (p x) (1 - p x) (p z) (1 - p z)).symm]
    calc Real.sqrt ((p x / (1 - p x)) * (p z / (1 - p z)))
        ≤ Real.sqrt (lamc d * lamc d) :=
          Real.sqrt_le_sqrt (mul_le_mul (hfrac x hpx.1 hpx.2) (hfrac z hpz.1 hpz.2)
            (div_nonneg hpz.1 (by linarith [hpz.2, show (0 : ℝ) < 1 / (1 + lamc d) by positivity]))
            hlam_pos.le)
      _ = lamc d := Real.sqrt_mul_self hlam_pos.le
  rw [hL_s10, hs10, hR_prod]
  have hg_nn : 0 ≤ gArm H X par p x * gArm H X par p z := mul_nonneg (hgArm_nn _) (hgArm_nn _)
  calc Real.sqrt (varB (pSeq 0) * varB (pSeq n)) *
        (gArm H X par p x * kEdge p x z * gArm H X par p z)
      ≤ 1 * (gArm H X par p x * kEdge p x z * gArm H X par p z) :=
        mul_le_mul_of_nonneg_right hsqrtV (mul_nonneg (mul_nonneg (hgArm_nn _)
          (Real.sqrt_nonneg _)) (hgArm_nn _))
    _ = kEdge p x z * (gArm H X par p x * gArm H X par p z) := by ring
    _ ≤ lamc d * (gArm H X par p x * gArm H X par p z) :=
        mul_le_mul_of_nonneg_right hkxz_le hg_nn

/-- Reference path-weight norm bound via `(S10)` and `(S11)` on one single-crossing path. -/
private lemma pv_single_ref_norm_bound {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} {act : V → ℝ}
    (hact_mem : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {D ω : Finset V} {i j : V}
    (hiJ : i ∈ jSet H act D ω)
    {Γ : List (Finset V × V)}
    (hΓ_in : Γ ∈ SCGen.opaths ord (jSet H act D ω) i j)
    {s : ℕ} (hs : s < Γ.length)
    (hdx : depth H X ((opVerts i Γ)[s]'(by simp [opVerts]; omega)) = s)
    (hdz : depth H X ((opVerts i Γ)[s + 1]'(by simp [opVerts]; omega)) = Γ.length - 1 - s)
    (harmx_at : ∀ t : ℕ, ∀ ht : t ≤ s,
      armAt H X par ((opVerts i Γ)[s]'(by simp [opVerts]; omega)) t =
        (opVerts i Γ)[s - t]'(by simp [opVerts]; omega))
    (harmz_at : ∀ t : ℕ, ∀ ht : t ≤ Γ.length - 1 - s,
      armAt H X par ((opVerts i Γ)[s + 1]'(by simp [opVerts]; omega)) t =
        (opVerts i Γ)[s + 1 + t]'(by simp [opVerts]; omega))
    (hvs_tr : ∀ r : ℕ, ∀ hr : r < (opVerts i Γ).length, (opVerts i Γ)[r]'hr ∈ jSet H act D ω)
    {δ1 C11 δ : ℝ} (hC11_nn : 0 ≤ C11) (hδ_δ1 : δ ≤ δ1)
    (hS11_bd :
      let J := jSet H act D ω
      let vs := opVerts i Γ
      let x := vs[s]'(by simp [vs, opVerts]; omega)
      let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
      let p := hcOcc H act J
      ∑ h : Fin Γ.length,
        |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
          Real.log (p (vs[h.1 + 1]'(by simp [vs, opVerts])) /
            (1 - p (vs[h.1]'(by simp [vs, opVerts]))))| ≤
      C11 * (alphaArm H X par δ1 (wStar H X par J) x z +
        alphaArm H X par δ1 (wStar H X par J) z x)) :
    let J := jSet H act D ω
    let W := wStar H X par J
    let p := hcOcc H act J
    let vs := opVerts i Γ
    let x := vs[s]'(by simp [vs, opVerts]; omega)
    let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
    ‖SCGen.varf H (fun v => (act v : ℂ)) J i *
        SCGen.opathW H (fun v => (act v : ℂ)) Γ‖ ≤
      lamc d * (gArm H X par p x * gArm H X par p z) *
        Real.exp (C11 * (alphaArm H X par δ W x z + alphaArm H X par δ W z x)) := by
  classical
  intro J W p vs x z
  have hlam_pos : 0 < lamc d := lamc_pos hd
  have hact_nn : ∀ v, 0 ≤ act v := fun v => (hact_mem v).1
  have hact_le : ∀ v, act v ≤ lamc d := fun v => (hact_mem v).2
  have hvs_len : vs.length = Γ.length + 1 := by simp only [vs, opVerts, List.length_cons, List.length_map]
  have hop_len : (opVerts i Γ).length = Γ.length + 1 := hvs_len
  have h0_eq : vs[0]'(by omega) = i := by simp only [vs, opVerts, List.getElem_cons_zero]
  have hgArm_nn : ∀ v, 0 ≤ gArm H X par p v := fun v => prod_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [pv_single_varf_ofReal, pv_single_opathW_eq_prod]
  have hocc_r : ∀ h : Fin Γ.length,
      -SCGen.occf H (fun v => (act v : ℂ)) (Γ[h.1]).1 (Γ[h.1]).2 =
        ((-hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2 : ℝ) : ℂ) := by
    intro h; rw [pv_single_occf_ofReal]; push_cast; rfl
  simp_rw [hocc_r, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod,
    Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hp_01 : ∀ r : ℕ, ∀ hr : r < vs.length, 0 < p (vs[r]'hr) ∧ p (vs[r]'hr) < 1 := by
    intro r hr
    have hvJ := hvs_tr r hr
    have hact0 : 0 < act (vs[r]'hr) :=
      lt_of_le_of_ne (hact_nn _) (Ne.symm (mem_filter.1 hvJ).2.2.1)
    exact ⟨SCArms.N.a5_forest_hcOcc_pos hact_nn hvJ hact0,
      SCArms.N.a5_forest_hcOcc_lt_one hact_nn hact_le J _⟩
  have hp_ord_pos : ∀ h : Fin Γ.length, 0 < hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2 := by
    intro h
    have hsub := ((pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.2 Γ hΓ_in).1
      _ (List.getElem_mem h.2)
    have hvh : (Γ[h.1]).2 = vs[h.1 + 1]'(by omega) := by
      simp only [vs, opVerts, List.getElem_cons_succ, List.getElem_map]
    have hact0 : 0 < act (Γ[h.1]).2 := by
      rw [hvh]; exact lt_of_le_of_ne (hact_nn _) (Ne.symm (mem_filter.1 (hvs_tr _ (by omega))).2.2.1)
    exact SCArms.N.a5_forest_hcOcc_pos hact_nn hsub.2 hact0
  have hp_star_pos : ∀ h : Fin Γ.length,
      0 < p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))) := fun h =>
    div_pos (hp_01 (h.1 + 1) (by omega)).1 (by linarith [(hp_01 h.1 (by omega)).2])
  have hVi_pos : 0 < varB (p i) := by
    rw [← h0_eq]; unfold varB
    exact mul_pos (hp_01 0 (by omega)).1 (by linarith [(hp_01 0 (by omega)).2])
  rw [abs_of_pos hVi_pos]
  simp_rw [fun h : Fin Γ.length => abs_of_pos (hp_ord_pos h)]
  have hprod_ord : ∏ h : Fin Γ.length, hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2 ≤
      (∏ h : Fin Γ.length, (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))) *
        Real.exp (∑ h : Fin Γ.length,
          |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
            Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))|) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod (fun h _ => (hp_ord_pos h).le) fun h _ => ?_
    have h1 : hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2 =
        (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega)))) *
          Real.exp (Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
            Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))) := by
      rw [Real.exp_sub, Real.exp_log (hp_ord_pos h), Real.exp_log (hp_star_pos h),
        mul_div_cancel₀ _ (hp_star_pos h).ne']
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_abs_self _)) (hp_star_pos h).le
  have hs10_le : varB (p i) * ∏ h : Fin Γ.length,
      (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega)))) ≤
      lamc d * (gArm H X par p x * gArm H X par p z) := by
    have hraw := pv_single_s10_arm_bound hd hact_mem hvs_len hs hp_01 hdx hdz harmx_at harmz_at
    rwa [h0_eq] at hraw
  have hα_mono : alphaArm H X par δ1 W x z + alphaArm H X par δ1 W z x ≤
      alphaArm H X par δ W x z + alphaArm H X par δ W z x :=
    add_le_add (sum_le_sum fun _ _ => pv_single_expDistWt_mono hδ_δ1 _ _)
      (sum_le_sum fun _ _ => pv_single_expDistWt_mono hδ_δ1 _ _)
  calc varB (p i) * ∏ h : Fin Γ.length, hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2
      ≤ varB (p i) * ((∏ h : Fin Γ.length,
          (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))) *
          Real.exp (∑ h : Fin Γ.length,
            |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
              Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))|)) :=
        mul_le_mul_of_nonneg_left hprod_ord hVi_pos.le
    _ = (varB (p i) * ∏ h : Fin Γ.length,
          (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))) *
          Real.exp (∑ h : Fin Γ.length,
            |Real.log (hcOcc H act (Γ[h.1]).1 (Γ[h.1]).2) -
              Real.log (p (vs[h.1 + 1]'(by omega)) / (1 - p (vs[h.1]'(by omega))))|) :=
        (mul_assoc _ _ _).symm
    _ ≤ (lamc d * (gArm H X par p x * gArm H X par p z)) *
          Real.exp (C11 * (alphaArm H X par δ W x z + alphaArm H X par δ W z x)) :=
        mul_le_mul hs10_le (Real.exp_le_exp.2 (hS11_bd.trans
          (mul_le_mul_of_nonneg_left hα_mono hC11_nn))) (Real.exp_pos _).le
          (mul_nonneg hlam_pos.le (mul_nonneg (hgArm_nn _) (hgArm_nn _)))

/-- Factorwise `(S8)` ratio along one single-crossing ordered path. -/
private lemma pv_single_s8_path_ratio {d : ℕ}
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {Y' : Finset V} (hY'X : Y' ⊆ X) {u : V → ℝ}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {m L L₀_s8 : ℕ} (hL_s8 : L₀_s8 ≤ L) (hCF : ChordFar H X par Y' m)
    {ω : Finset V} {i j : V} (hij : i ≠ j)
    {y : V → ℂ} (hyi : y i = cl u i) (hyj : y j = cl u j)
    {c_s8 C_s8 δ : ℝ} (hc_s8 : 0 < c_s8) (hC_s8 : 0 ≤ C_s8) (hδ_cs8 : δ ≤ c_s8)
    (hact_nn : ∀ v, 0 ≤ extAct d X u v)
    (hS8_Ch : ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L₀_s8) →
      ∀ v ∈ T, v ∉ (Y'.erase i).erase j → 0 < extAct d X u v →
        ∀ k : ℕ, PathFar H T v ((Y'.erase i).erase j) k →
          ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C_s8 * Real.exp (-(c_s8 * (k : ℝ))) ∧
            ‖ℓ₂‖ ≤ C_s8 * Real.exp (-(c_s8 * (k : ℝ))) ∧
            SCGen.occf H (actC d (extAct d X u) ((Y'.erase i).erase j) y) T v =
              SCGen.occf H (actC d (extAct d X u) ((Y'.erase i).erase j) (cl u)) T v * Complex.exp ℓ₁ ∧
            SCGen.varf H (actC d (extAct d X u) ((Y'.erase i).erase j) y) T v =
              SCGen.varf H (actC d (extAct d X u) ((Y'.erase i).erase j) (cl u)) T v * Complex.exp ℓ₂)
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {Γ : List (Finset V × V)}
    (hΓ_in : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    {s : ℕ} (hs : s < Γ.length)
    (htrx : treeRoot H X par ((opVerts i Γ)[s]'(by simp [opVerts]; omega)) = i)
    (htrz : treeRoot H X par ((opVerts i Γ)[s + 1]'(by simp [opVerts]; omega)) = j)
    (hvs_tr : ∀ r : ℕ, ∀ hr : r < (opVerts i Γ).length,
      (opVerts i Γ)[r]'hr ∈ jSet H (extAct d X u) (crowdSet H X par L) ω ∧
      (treeRoot H X par ((opVerts i Γ)[r]'hr) = i ∨ treeRoot H X par ((opVerts i Γ)[r]'hr) = j))
    (hfinset : (opVerts i Γ).toFinset =
      armSet H X par ((opVerts i Γ)[s]'(by simp [opVerts]; omega)) ∪
        armSet H X par ((opVerts i Γ)[s + 1]'(by simp [opVerts]; omega)))
    (hdisj : Disjoint (armSet H X par ((opVerts i Γ)[s]'(by simp [opVerts]; omega)))
      (armSet H X par ((opVerts i Γ)[s + 1]'(by simp [opVerts]; omega)))) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let W := wStar H X par J
    let vs := opVerts i Γ
    let x := vs[s]'(by simp [vs, opVerts]; omega)
    let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
    ∃ S_ℓ : ℂ,
      ‖S_ℓ‖ ≤ Real.exp (-(c_s8 * (m : ℝ))) *
        (C_s8 * (alphaArm H X par δ W x z + alphaArm H X par δ W z x)) ∧
      SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ =
        (SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ) *
          Complex.exp S_ℓ := by
  classical
  intro J W vs x z
  let act := extAct d X u
  let Ch := (Y'.erase i).erase j
  have hChX : Ch ⊆ X := fun v hv => hY'X (mem_erase.1 (mem_erase.1 hv).2).2
  have hb_y : actLab X d u Y' y = actC d act Ch y :=
    pv_single_actLab_eq_actC hY'X u y hyi hyj
  have hb_u_c : actLab X d u Y' (cl u) = actC d act Ch (cl u) :=
    pv_single_actLab_eq_actC hY'X u (cl u) rfl rfl
  have hvs_len : vs.length = Γ.length + 1 := by simp only [vs, opVerts, List.length_cons, List.length_map]
  have hs8_at : ∀ (T : Finset V) (hTJ : T ⊆ J) (r : ℕ) (hr : r < vs.length),
      vs[r]'hr ∈ T →
      ∃ ℓ₁ ℓ₂ : ℂ,
        ‖ℓ₁‖ ≤ C_s8 * Real.exp (-(c_s8 * (m : ℝ))) * expDistWt H c_s8 (vs[r]'hr) (W \ {x, z}) ∧
        ‖ℓ₂‖ ≤ C_s8 * Real.exp (-(c_s8 * (m : ℝ))) * expDistWt H c_s8 (vs[r]'hr) (W \ {x, z}) ∧
        SCGen.occf H (actC d act Ch y) T (vs[r]'hr) =
          SCGen.occf H (actC d act Ch (cl u)) T (vs[r]'hr) * Complex.exp ℓ₁ ∧
        SCGen.varf H (actC d act Ch y) T (vs[r]'hr) =
          SCGen.varf H (actC d act Ch (cl u)) T (vs[r]'hr) * Complex.exp ℓ₂ := by
    intro T hTJ r hr hvT
    have hT_D0 : ∀ v ∈ T, v ∉ crowdSet H X par L₀_s8 := fun v hv hvD =>
      (mem_filter.1 (hTJ hv)).2.1 (pv_single_crowdSet_mono hL_s8 hvD)
    have hv_notCh : vs[r]'hr ∉ Ch := by
      intro hvCh
      have hvX : vs[r]'hr ∈ X := hChX hvCh
      have htr_self : treeRoot H X par (vs[r]'hr) = vs[r]'hr := by
        simp [treeRoot, SCForest.N.fd_depth_mem hvX]
      rcases (hvs_tr r hr).2 with h1 | h2
      · exact (mem_erase.1 (mem_erase.1 hvCh).2).1 (htr_self.symm.trans h1)
      · exact (mem_erase.1 hvCh).1 (htr_self.symm.trans h2)
    have hact_pos : 0 < act (vs[r]'hr) :=
      lt_of_le_of_ne (hact_nn _) (Ne.symm (mem_filter.1 (hvs_tr r hr).1).2.2.1)
    have hS8_T := hS8_Ch T hT_D0 (vs[r]'hr) hvT hv_notCh hact_pos
    have hpf := pv_single_pathFar_of_chordFar hpar hY'X hij htrx htrz hCF hTJ (hvs_tr r hr).2
    by_cases htop : setEDist H (vs[r]'hr) (W \ {x, z}) = ⊤
    · have hall := hpf.1 htop
      have hocc_eq := pv_single_eq_of_exp_decay hc_s8 hC_s8 (fun M => by
        obtain ⟨ℓ₁, _, h1, _, hoc, _⟩ := hS8_T M (hall M)
        exact ⟨ℓ₁, h1, hoc⟩)
      have hvar_eq := pv_single_eq_of_exp_decay hc_s8 hC_s8 (fun M => by
        obtain ⟨_, ℓ₂, _, h2, _, hva⟩ := hS8_T M (hall M)
        exact ⟨ℓ₂, h2, hva⟩)
      exact ⟨0, 0, by simp [expDistWt, htop], by simp [expDistWt, htop],
        by rw [Complex.exp_zero, mul_one]; exact hocc_eq,
        by rw [Complex.exp_zero, mul_one]; exact hvar_eq⟩
    · obtain ⟨ℓ₁, ℓ₂, h1, h2, hoc, hva⟩ := hS8_T _ (hpf.2 htop)
      have hexp_eq : Real.exp (-(c_s8 * (((setEDist H (vs[r]'hr) (W \ {x, z})).toNat + m : ℕ) : ℝ))) =
          Real.exp (-(c_s8 * (m : ℝ))) * expDistWt H c_s8 (vs[r]'hr) (W \ {x, z}) := by
        unfold expDistWt
        rw [if_neg htop, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hexp_eq, ← mul_assoc] at h1 h2
      exact ⟨ℓ₁, ℓ₂, h1, h2, hoc, hva⟩
  have h0_eq : vs[0]'(by omega) = i := by simp only [vs, opVerts, List.getElem_cons_zero]
  obtain ⟨_, ℓ₀, _, hℓ₀_bd, _, hvar_eq⟩ := hs8_at J subset_rfl 0 (by omega) (by rw [h0_eq]; exact hiJ)
  rw [h0_eq] at hvar_eq
  have hℓ_step : ∀ h : Fin Γ.length,
      ∃ ℓ : ℂ, ‖ℓ‖ ≤ C_s8 * Real.exp (-(c_s8 * (m : ℝ))) *
          expDistWt H c_s8 (vs[h.1 + 1]'(by omega)) (W \ {x, z}) ∧
        SCGen.occf H (actC d act Ch y) (Γ[h.1]).1 (Γ[h.1]).2 =
          SCGen.occf H (actC d act Ch (cl u)) (Γ[h.1]).1 (Γ[h.1]).2 * Complex.exp ℓ := by
    intro h
    have hsub := ((pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.2 Γ hΓ_in).1
      _ (List.getElem_mem h.2)
    have hvh : (Γ[h.1]).2 = vs[h.1 + 1]'(by omega) := by
      simp only [vs, opVerts, List.getElem_cons_succ, List.getElem_map]
    obtain ⟨ℓ, _, h1, _, hoc, _⟩ := hs8_at (Γ[h.1]).1 (hsub.1.trans (erase_subset _ _))
      (h.1 + 1) (by omega) (hvh ▸ hsub.2)
    exact ⟨ℓ, h1, by rwa [hvh]⟩
  choose ℓ_arr hℓ_bd hocc_eq using hℓ_step
  set S_ℓ : ℂ := ℓ₀ + ∑ h : Fin Γ.length, ℓ_arr h with hSℓ_def
  refine ⟨S_ℓ, ?_, ?_⟩
  · have hα_sum_eq : ∑ r : Fin vs.length, expDistWt H δ (vs[r.1]) (W \ {x, z}) =
        alphaArm H X par δ W x z + alphaArm H X par δ W z x := by
      have hinj : Function.Injective (fun r : Fin vs.length => vs[r.1]) := by
        intro r₁ r₂ heq
        have hnd := ((pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.2 Γ hΓ_in).2.1
        exact Fin.ext ((hnd.getElem_inj_iff (i := r₁.1) (j := r₂.1) (hi := r₁.2) (hj := r₂.2)).1 heq)
      have himg : univ.image (fun r : Fin vs.length => vs[r.1]) = vs.toFinset := by
        ext v; simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨r, rfl⟩; exact List.getElem_mem r.2
        · intro hv; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv; exact ⟨⟨r, hr⟩, rfl⟩
      rw [← sum_image (f := fun v => expDistWt H δ v (W \ {x, z}))
        (g := fun r : Fin vs.length => vs[r.1]) (fun a _ b _ hab => hinj hab),
        himg, hfinset, sum_union hdisj]
      unfold alphaArm
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [Finset.pair_comm z x]
    calc ‖S_ℓ‖ ≤ ‖ℓ₀‖ + ∑ h : Fin Γ.length, ‖ℓ_arr h‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ C_s8 * Real.exp (-(c_s8 * (m : ℝ))) * expDistWt H c_s8 (vs[0]'(by omega)) (W \ {x, z}) +
          ∑ h : Fin Γ.length, C_s8 * Real.exp (-(c_s8 * (m : ℝ))) *
            expDistWt H c_s8 (vs[h.1 + 1]'(by omega)) (W \ {x, z}) :=
          add_le_add hℓ₀_bd (sum_le_sum fun h _ => hℓ_bd h)
      _ = C_s8 * Real.exp (-(c_s8 * (m : ℝ))) *
            (expDistWt H c_s8 (vs[0]'(by omega)) (W \ {x, z}) +
              ∑ h : Fin Γ.length, expDistWt H c_s8 (vs[h.1 + 1]'(by omega)) (W \ {x, z})) := by
          rw [← mul_sum, ← mul_add]
      _ = C_s8 * Real.exp (-(c_s8 * (m : ℝ))) *
            ∑ r : Fin vs.length, expDistWt H c_s8 (vs[r.1]) (W \ {x, z}) := by
          rw [pv_single_sum_fin_cons vs hvs_len (fun v => expDistWt H c_s8 v (W \ {x, z}))]
      _ ≤ C_s8 * Real.exp (-(c_s8 * (m : ℝ))) *
            ∑ r : Fin vs.length, expDistWt H δ (vs[r.1]) (W \ {x, z}) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => pv_single_expDistWt_mono hδ_cs8 _ _)
            (mul_nonneg hC_s8 (Real.exp_pos _).le)
      _ = Real.exp (-(c_s8 * (m : ℝ))) *
            (C_s8 * (alphaArm H X par δ W x z + alphaArm H X par δ W z x)) := by
          rw [hα_sum_eq]; ring
  · rw [hb_y, hb_u_c, pv_single_opathW_eq_prod, pv_single_opathW_eq_prod, hSℓ_def,
      Complex.exp_add, Complex.exp_sum]
    have hprod : ∏ h : Fin Γ.length, (-SCGen.occf H (actC d act Ch y) (Γ[h.1]).1 (Γ[h.1]).2) =
        (∏ h : Fin Γ.length, (-SCGen.occf H (actC d act Ch (cl u)) (Γ[h.1]).1 (Γ[h.1]).2)) *
          ∏ h : Fin Γ.length, Complex.exp (ℓ_arr h) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun h _ => by rw [hocc_eq h]; ring
    rw [hprod, hvar_eq]; ring

open Classical in
/-- Per-path difference bound combining `(S8)`, `(S10)`, and `(S11)` on one single-crossing path. -/
private lemma pv_single_path_diff_bound {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {Y' : Finset V} (hY'X : Y' ⊆ X) {u : V → ℝ}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {m L L₀_s8 : ℕ} (hL_s8 : L₀_s8 ≤ L) (hCF : ChordFar H X par Y' m)
    {ω : Finset V} {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y') (hij : i ≠ j)
    {y : V → ℂ} (hyi : y i = cl u i) (hyj : y j = cl u j)
    {c_s8 C_s8 δ1 C11 δ : ℝ} (hc_s8 : 0 < c_s8) (hC_s8 : 0 ≤ C_s8) (hC11_nn : 0 ≤ C11)
    (hδ_cs8 : δ ≤ c_s8) (hδ_δ1 : δ ≤ δ1)
    (hact_mem : ∀ v, 0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d)
    (hS8_Ch : ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L₀_s8) →
      ∀ v ∈ T, v ∉ (Y'.erase i).erase j → 0 < extAct d X u v →
        ∀ k : ℕ, PathFar H T v ((Y'.erase i).erase j) k →
          ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C_s8 * Real.exp (-(c_s8 * (k : ℝ))) ∧
            ‖ℓ₂‖ ≤ C_s8 * Real.exp (-(c_s8 * (k : ℝ))) ∧
            SCGen.occf H (actC d (extAct d X u) ((Y'.erase i).erase j) y) T v =
              SCGen.occf H (actC d (extAct d X u) ((Y'.erase i).erase j) (cl u)) T v * Complex.exp ℓ₁ ∧
            SCGen.varf H (actC d (extAct d X u) ((Y'.erase i).erase j) y) T v =
              SCGen.varf H (actC d (extAct d X u) ((Y'.erase i).erase j) (cl u)) T v * Complex.exp ℓ₂)
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {Γ : List (Finset V × V)}
    (hΓ_in : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    (hΓ_1 : nChords H X par i Γ = 1)
    (hS11_Γ : ∀ (s : ℕ) (hs : s < Γ.length),
      let J := jSet H (extAct d X u) (crowdSet H X par L) ω
      let vs := opVerts i Γ
      let x := vs[s]'(by simp [vs, opVerts]; omega)
      let z := vs[s + 1]'(by simp [vs, opVerts]; omega)
      s(x, z) ∈ chords H X par →
      let p := hcOcc H (extAct d X u) J
      ∑ h : Fin Γ.length,
        |Real.log (hcOcc H (extAct d X u) (Γ[h.1]).1 (Γ[h.1]).2) -
          Real.log (p (vs[h.1 + 1]'(by simp [vs, opVerts])) /
            (1 - p (vs[h.1]'(by simp [vs, opVerts]))))| ≤
      C11 * (alphaArm H X par δ1 (wStar H X par J) x z +
        alphaArm H X par δ1 (wStar H X par J) z x)) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let W := wStar H X par J
    let p := hcOcc H (extAct d X u) J
    let Uboth := (chordPairs H X par).filter
      (fun xz => Usable H X par J Y' xz ∧ Usable H X par J Y' (xz.2, xz.1))
    ∃ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
      opVerts i Γ = (SCForest.N.fdArm par (depth H X xz.1) xz.1).reverse ++
        SCForest.N.fdArm par (depth H X xz.2) xz.2 ∧
      ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
        SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
      3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
        (gArm H X par p xz.1 * gArm H X par p xz.2 *
          (Real.exp ((C11 + C_s8) *
            (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)) := by
  classical
  intro J W p Uboth
  have hlam_pos : 0 < lamc d := lamc_pos hd
  have hact_nn : ∀ v, 0 ≤ extAct d X u v := fun v => (hact_mem v).1
  have hb_u_r : actLab X d u Y' (cl u) = fun v => (extAct d X u v : ℂ) :=
    pv_single_actLab_cl_eq_ofReal hY'X u
  have hgArm_nn : ∀ v, 0 ≤ gArm H X par p v := fun v => prod_nonneg fun _ _ => Real.sqrt_nonneg _
  obtain ⟨s, hs, hcp_xz, hcp_zx, huxz, huzx, htrx, htrz, hdx, hdz, harmx_at, harmz_at,
    hfe, hvs_tr, hfinset, hdisj, hvs_fd⟩ :=
    pv_single_crossing_struct hpar hord (hY'X hiY') (hY'X hjY') hiY' hjY' hiJ hij hΓ_in hΓ_1
  let vs := opVerts i Γ
  have hvs_len : vs.length = Γ.length + 1 := by simp only [vs, opVerts, List.length_cons, List.length_map]
  let x := vs[s]'(by omega)
  let z := vs[s + 1]'(by omega)
  have hxz_U : (x, z) ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j) :=
    mem_filter.2 ⟨mem_filter.2 ⟨hcp_xz, huxz, huzx⟩, htrx, htrz⟩
  refine ⟨(x, z), hxz_U, hvs_fd, ?_⟩
  obtain ⟨S_ℓ, hSℓ_norm, hW_ratio⟩ := pv_single_s8_path_ratio hpar hY'X hord hL_s8 hCF hij
    hyi hyj hc_s8 hC_s8 hδ_cs8 hact_nn hS8_Ch hiJ hΓ_in hs htrx htrz
    (fun r hr => ⟨(hvs_tr r hr).2.1, (hvs_tr r hr).2.2⟩) hfinset hdisj
  have hW_ref_norm : ‖SCGen.varf H (actLab X d u Y' (cl u)) J i *
        SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
      lamc d * (gArm H X par p x * gArm H X par p z) *
        Real.exp (C11 * (alphaArm H X par δ W x z + alphaArm H X par δ W z x)) := by
    rw [hb_u_r]
    exact pv_single_ref_norm_bound hd hact_mem hord hiJ hΓ_in hs hdx hdz harmx_at harmz_at
      (fun r hr => (hvs_tr r hr).2.1) hC11_nn hδ_δ1 (hS11_Γ s hs (mem_filter.1 hcp_xz).2)
  set αsum : ℝ := alphaArm H X par δ W x z + alphaArm H X par δ W z x with hαsum_def
  have hαsum_nn : 0 ≤ αsum :=
    add_nonneg (SCArms.alphaArm_nonneg H X par δ W _ _) (SCArms.alphaArm_nonneg H X par δ W _ _)
  have hlam_le1 : Real.exp (-(c_s8 * (m : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hc_s8, Nat.cast_nonneg (α := ℝ) m])
  have hexp_diff := pv_single_norm_cexp_sub_one_mul (Real.exp_pos _).le hlam_le1
    (mul_nonneg hC_s8 hαsum_nn) hSℓ_norm
  have hsub_eq : SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
        SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ =
      (SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ) *
        (Complex.exp S_ℓ - 1) := by
    rw [hW_ratio]; ring
  rw [hsub_eq, norm_mul]
  have hpref1_nn : 0 ≤ lamc d * (gArm H X par p x * gArm H X par p z) * Real.exp (C11 * αsum) :=
    mul_nonneg (mul_nonneg hlam_pos.le (mul_nonneg (hgArm_nn _) (hgArm_nn _))) (Real.exp_pos _).le
  have hpref2_nn : 0 ≤ 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) * (gArm H X par p x * gArm H X par p z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) (Real.exp_pos _).le)
      (mul_nonneg (hgArm_nn _) (hgArm_nn _))
  calc ‖SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ *
        ‖Complex.exp S_ℓ - 1‖
      ≤ (lamc d * (gArm H X par p x * gArm H X par p z) * Real.exp (C11 * αsum)) *
          (3 * Real.exp (-(c_s8 * (m : ℝ))) * (Real.exp (C_s8 * αsum) - 1)) :=
        mul_le_mul hW_ref_norm hexp_diff (norm_nonneg _) hpref1_nn
    _ = 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) * (gArm H X par p x * gArm H X par p z) *
          (Real.exp (C11 * αsum) * (Real.exp (C_s8 * αsum) - 1)) := by ring
    _ ≤ 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) * (gArm H X par p x * gArm H X par p z) *
          (Real.exp (C11 * αsum + C_s8 * αsum) - 1) :=
        mul_le_mul_of_nonneg_left (pv_single_exp_mul_exp_sub_one (mul_nonneg hC11_nn hαsum_nn)
          (mul_nonneg hC_s8 hαsum_nn)) hpref2_nn
    _ = 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
          (gArm H X par p x * gArm H X par p z * (Real.exp ((C11 + C_s8) * αsum) - 1)) := by ring_nf

open Classical in
/-- Two-square summation bound over symmetric usable chords `Uboth`. -/
private lemma pv_single_uboth_sum_le {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} {Y' Y D ω : Finset V}
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {C' A δ cmin cmax : ℝ} (hC'_nn : 0 ≤ C') (hA_pos : 0 < A) (hA_ge2 : 2 * C' ≤ A)
    (hcmin_pos : 0 < cmin) (hcmin_le : cmin ≤ cmax)
    (hcRef_bd : ∀ r : ℝ, 0 ≤ r → r ≤ 1 - a → cmin ≤ cRef d r ∧ cRef d r ≤ cmax) :
    let J := jSet H (extAct d X u) D ω
    let W := wStar H X par J
    let p := hcOcc H (extAct d X u) J
    let Uboth := (chordPairs H X par).filter
      (fun xz => Usable H X par J Y' xz ∧ Usable H X par J Y' (xz.2, xz.1))
    let R := (cmax / cmin) * (d : ℝ)
    ∑ xz ∈ Uboth,
      gArm H X par p xz.1 * gArm H X par p xz.2 *
        (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) ≤
      4 * R * s9Lhs H X d par u Y' Y D A δ ω := by
  classical
  intro J W p Uboth R
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hcmin_pos hcmin_le
  have hR_pos : 0 < R := mul_pos (div_pos hcmax_pos hcmin_pos) hd_pos
  have hgArm_nn : ∀ v, 0 ≤ gArm H X par p v := fun v => prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hpt : ∀ xz ∈ Uboth,
      gArm H X par p xz.1 * gArm H X par p xz.2 *
        (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) ≤
      2 * R * (s9Term H X d par u p W A δ xz + s9Term H X d par u p W A δ (xz.2, xz.1)) := by
    intro xz hxz
    have hxz_m := mem_filter.1 hxz
    obtain ⟨hadj, hrx, hrz⟩ := SCArms.N.a7_unus_chordPair hxz_m.1
    have htr1Y' : treeRoot H X par xz.1 ∈ Y' := hxz_m.2.1.2.2.2
    have htr2Y' : treeRoot H X par xz.2 ∈ Y' := hxz_m.2.2.2.2.2
    obtain ⟨hc1_lo, hc1_hi⟩ := hcRef_bd (u (treeRoot H X par xz.1)) (hu.1 _ htr1Y').1 (hu.1 _ htr1Y').2
    obtain ⟨hc2_lo, hc2_hi⟩ := hcRef_bd (u (treeRoot H X par xz.2)) (hu.1 _ htr2Y').1 (hu.1 _ htr2Y').2
    set ax := cRef d (u (treeRoot H X par xz.1)) * ((d : ℝ)⁻¹) ^ depth H X xz.1
    set az := cRef d (u (treeRoot H X par xz.2)) * ((d : ℝ)⁻¹) ^ depth H X xz.2
    have hax_pos : 0 < ax := mul_pos (lt_of_lt_of_le hcmin_pos hc1_lo) (by positivity)
    have haz_pos : 0 < az := mul_pos (lt_of_lt_of_le hcmin_pos hc2_lo) (by positivity)
    have hd1 : depth H X xz.1 ≤ depth H X xz.2 + 1 := SCForest.N.fd_depth_adj_le hrz hadj
    have hd2' : depth H X xz.2 ≤ depth H X xz.1 + 1 := SCForest.N.fd_depth_adj_le hrx hadj.symm
    have hpow_ratio : ∀ n₁ n₂ : ℕ, n₂ ≤ n₁ + 1 →
        ((d : ℝ)⁻¹) ^ n₁ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n₂ := by
      intro n₁ n₂ hn
      calc ((d : ℝ)⁻¹) ^ n₁ = (d : ℝ) * ((d : ℝ)⁻¹) ^ (n₁ + 1) := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n₂ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by linarith)) hn) hd_pos.le
    have hR1 : ax ≤ R * az := by
      calc cRef d (u (treeRoot H X par xz.1)) * ((d : ℝ)⁻¹) ^ depth H X xz.1
          ≤ cmax * ((d : ℝ) * ((d : ℝ)⁻¹) ^ depth H X xz.2) :=
            mul_le_mul hc1_hi (hpow_ratio _ _ hd2') (by positivity) hcmax_pos.le
        _ = R * (cmin * ((d : ℝ)⁻¹) ^ depth H X xz.2) := by
            simp only [R]; field_simp [hcmin_pos.ne']
        _ ≤ R * (cRef d (u (treeRoot H X par xz.2)) * ((d : ℝ)⁻¹) ^ depth H X xz.2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2_lo (by positivity)) hR_pos.le
    have hR2 : az ≤ R * ax := by
      calc cRef d (u (treeRoot H X par xz.2)) * ((d : ℝ)⁻¹) ^ depth H X xz.2
          ≤ cmax * ((d : ℝ) * ((d : ℝ)⁻¹) ^ depth H X xz.1) :=
            mul_le_mul hc2_hi (hpow_ratio _ _ hd1) (by positivity) hcmax_pos.le
        _ = R * (cmin * ((d : ℝ)⁻¹) ^ depth H X xz.1) := by
            simp only [R]; field_simp [hcmin_pos.ne']
        _ ≤ R * (cRef d (u (treeRoot H X par xz.1)) * ((d : ℝ)⁻¹) ^ depth H X xz.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1_lo (by positivity)) hR_pos.le
    have hgb := pv_single_g_prod_exp_bound (hgArm_nn xz.1) (hgArm_nn xz.2) hax_pos haz_pos
      (SCArms.alphaArm_nonneg H X par δ W xz.1 xz.2) (SCArms.alphaArm_nonneg H X par δ W xz.2 xz.1)
      hC'_nn hA_ge2 hR1 hR2
    have hax2 : ax ^ 2 = cRef d (u (treeRoot H X par xz.1)) ^ 2 *
        ((d : ℝ)⁻¹) ^ (2 * depth H X xz.1) := by
      simp only [ax, mul_pow, ← pow_mul]; ring_nf
    have haz2 : az ^ 2 = cRef d (u (treeRoot H X par xz.2)) ^ 2 *
        ((d : ℝ)⁻¹) ^ (2 * depth H X xz.2) := by
      simp only [az, mul_pow, ← pow_mul]; ring_nf
    have hs1 : |gArm H X par p xz.1 ^ 2 - ax ^ 2| +
        gArm H X par p xz.1 ^ 2 * (Real.exp (A * alphaArm H X par δ W xz.1 xz.2) - 1) ≤
        s9Term H X d par u p W A δ xz := by
      rw [hax2]; unfold s9Term
      have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xz.1) *
          (|p xz.1 - pZero d| + |p (treeRoot H X par xz.1) - bRef d (u (treeRoot H X par xz.1))|) :=
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith
    have hs2 : |gArm H X par p xz.2 ^ 2 - az ^ 2| +
        gArm H X par p xz.2 ^ 2 * (Real.exp (A * alphaArm H X par δ W xz.2 xz.1) - 1) ≤
        s9Term H X d par u p W A δ (xz.2, xz.1) := by
      rw [haz2]; unfold s9Term
      have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xz.2) *
          (|p xz.2 - pZero d| + |p (treeRoot H X par xz.2) - bRef d (u (treeRoot H X par xz.2))|) :=
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith
    exact hgb.trans (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity))
  have hswap : ∑ xz ∈ Uboth, s9Term H X d par u p W A δ (xz.2, xz.1) =
      ∑ xz ∈ Uboth, s9Term H X d par u p W A δ xz := by
    refine sum_bij (fun xz _ => (xz.2, xz.1)) ?_ ?_ ?_ ?_
    · intro xz hxz
      have hm := mem_filter.1 hxz
      refine mem_filter.2 ⟨?_, hm.2.2, hm.2.1⟩
      rw [chordPairs, mem_filter] at hm ⊢
      exact ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hm.1.2⟩
    · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro xz hxz
      have hm := mem_filter.1 hxz
      refine ⟨(xz.2, xz.1), mem_filter.2 ⟨?_, hm.2.2, hm.2.1⟩, rfl⟩
      rw [chordPairs, mem_filter] at hm ⊢
      exact ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hm.1.2⟩
    · intro _ _; rfl
  have hU_sub : ∑ xz ∈ Uboth, s9Term H X d par u p W A δ xz ≤
      s9Lhs H X d par u Y' Y D A δ ω := by
    unfold s9Lhs
    have h1 : ∑ xz ∈ Uboth, s9Term H X d par u p W A δ xz ≤
        ∑ xz ∈ (chordPairs H X par).filter (Usable H X par J Y'),
          s9Term H X d par u p W A δ xz := by
      refine sum_le_sum_of_subset_of_nonneg (fun xz hxz => ?_)
        (fun xz _ _ => SCArms.s9Term_nonneg H X d par u p W hA_pos.le δ xz)
      have hm := mem_filter.1 hxz
      exact mem_filter.2 ⟨hm.1, hm.2.1⟩
    have h2 : 0 ≤ ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
        ¬ Usable H X par J Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := sum_nonneg fun _ _ => by positivity
    exact h1.trans (le_add_of_nonneg_right h2)
  calc ∑ xz ∈ Uboth, gArm H X par p xz.1 * gArm H X par p xz.2 *
        (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)
      ≤ ∑ xz ∈ Uboth, 2 * R * (s9Term H X d par u p W A δ xz +
          s9Term H X d par u p W A δ (xz.2, xz.1)) := sum_le_sum hpt
    _ = 2 * R * (∑ xz ∈ Uboth, s9Term H X d par u p W A δ xz +
          ∑ xz ∈ Uboth, s9Term H X d par u p W A δ (xz.2, xz.1)) := by
        rw [← mul_sum, sum_add_distrib]
    _ = 4 * R * ∑ xz ∈ Uboth, s9Term H X d par u p W A δ xz := by rw [hswap]; ring
    _ ≤ 4 * R * s9Lhs H X d par u Y' Y D A δ ω :=
        mul_le_mul_of_nonneg_left hU_sub (by positivity)

/-- **[PV-SINGLE]** (`SCSparseDefsPlan.lean:158`; `proof/sparse.md` §5, `proof/chain.md` (R1)). -/
theorem pv_single_proof {d : ℕ} (hd : 2 ≤ d)
    (H_s8_decay : S8Stmt d)
    (H_s7_nb : S7Stmt d) :
    PVSingleStmt d := by
  intro a ha
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlam_pos : 0 < lamc d := lamc_pos hd
  obtain ⟨δ1, C11, L₀_s11, hδ1_pos, hC11_nn, hS11⟩ := pv_single_s11 hd H_s7_nb
  obtain ⟨L₀_s8, hS8_L⟩ := H_s8_decay a ha
  obtain ⟨τ_s8, c_s8, C_s8, hτ_s8, hc_s8, hC_s8, hS8⟩ := hS8_L L₀_s8 le_rfl
  set C' : ℝ := C11 + C_s8 with hC'_def
  have hC'_nn : 0 ≤ C' := add_nonneg hC11_nn hC_s8
  refine ⟨max 1 (2 * C'), min c_s8 δ1, lt_of_lt_of_le one_pos (le_max_left _ _),
    lt_min hc_s8 hδ1_pos, ?_⟩
  intro A δ hA_ge hδ_pos hδ_le
  have hA_ge2 : 2 * C' ≤ A := le_trans (le_max_right _ _) hA_ge
  have hA_pos : 0 < A := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hA_ge
  have hδ_cs8 : δ ≤ c_s8 := le_trans hδ_le (min_le_left _ _)
  have hδ_δ1 : δ ≤ δ1 := le_trans hδ_le (min_le_right _ _)
  refine ⟨1, one_pos, max L₀_s11 L₀_s8, ?_⟩
  intro L hL
  have hL_s11 : L₀_s11 ≤ L := le_of_max_le_left hL
  have hL_s8 : L₀_s8 ≤ L := le_of_max_le_right hL
  obtain ⟨hcmin_pos, hcmin_le, hcRef_bd⟩ := pv_single_cRef_bounds hd ha
  let a' : ℝ := min a 1
  let cmin : ℝ := Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d))
  let cmax : ℝ := Real.sqrt (1 / varB (pZero d))
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hcmin_pos hcmin_le
  let R : ℝ := (cmax / cmin) * (d : ℝ)
  have hR_pos : 0 < R := mul_pos (div_pos hcmax_pos hcmin_pos) hd_pos
  set C_pre : ℝ := (1 / a + 1) ^ 2 * (3 * lamc d) with hCpre_def
  have hCpre_nn : 0 ≤ C_pre := by positivity
  refine ⟨τ_s8, c_s8, C_pre * (4 * R), hτ_s8, hc_s8, by positivity, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hFar u hu ω ord hord m hCF
  classical
  set D := crowdSet H X par L with hD_def
  set act := extAct d X u with hact_def
  set J := jSet H act D ω with hJ_def
  set W := wStar H X par J with hW_def
  set p := hcOcc H act J with hp_def
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hact_mem : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d := SCArms.extAct_mem hd ha hu
  let Uboth : Finset (V × V) :=
    (chordPairs H X par).filter (fun xz => Usable H X par J Y' xz ∧ Usable H X par J Y' (xz.2, xz.1))
  let Ev : V → V → ℝ := fun i j =>
    if i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j then
      C_pre * Real.exp (-(c_s8 * (m : ℝ))) *
        ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
          gArm H X par p xz.1 * gArm H X par p xz.2 *
            (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)
    else 0
  have hgArm_nn : ∀ v, 0 ≤ gArm H X par p v := fun v =>
    prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hterm_nn : ∀ xz : V × V,
      0 ≤ gArm H X par p xz.1 * gArm H X par p xz.2 *
        (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) := by
    intro xz
    have hα : 0 ≤ alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1 :=
      add_nonneg (SCArms.alphaArm_nonneg H X par δ W _ _) (SCArms.alphaArm_nonneg H X par δ W _ _)
    exact mul_nonneg (mul_nonneg (hgArm_nn _) (hgArm_nn _))
      (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hC'_nn hα)))
  refine ⟨Ev, ?_, ?_, ?_⟩
  · intro i j
    simp only [Ev]
    split_ifs
    · exact mul_nonneg (mul_nonneg hCpre_nn (Real.exp_pos _).le) (sum_nonneg fun xz _ => hterm_nn xz)
    · exact le_rfl
  · intro i hiY' j hjY' hij y hy_dom hyi hyj
    have hij_cond : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j := ⟨hiY', hjY', hij⟩
    simp only [Ev, if_pos hij_cond]
    have hiJ : i ∈ J := by
      rw [hJ_def, jSet, mem_filter]
      refine ⟨mem_univ _, fun hiD => (hFar i hiY' i hiD).1 rfl, ?_,
        fun z hzD _ => (hFar i hiY' z hzD).2⟩
      obtain ⟨hu0, hu1⟩ := hu.1 i hiY'
      exact SCArms.N.a7_unus_act_ne_zero hd ha (hY'X hiY') hu0 hu1
    set Ch := (Y'.erase i).erase j with hCh_def
    have hChX : Ch ⊆ X := fun v hv => hY'X (mem_erase.1 (mem_erase.1 hv).2).2
    have huCh : ∀ r ∈ Ch, 0 ≤ u r ∧ u r ≤ 1 - a := fun r hr =>
      hu.1 r (mem_erase.1 (mem_erase.1 hr).2).2
    have hyCh : InDom τ_s8 Ch y := fun r hr => hy_dom r (mem_erase.1 (mem_erase.1 hr).2).2
    set Sij := (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1) with hSij_def
    have hcov_diff : covSingle H X d par (actLab X d u Y' y) ord J y i j -
          covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j =
        kappaC d (cl u i) * kappaC d (cl u j) *
          (Sij.map (fun Γ => SCGen.varf H (actLab X d u Y' y) J i *
              SCGen.opathW H (actLab X d u Y' y) Γ -
            SCGen.varf H (actLab X d u Y' (cl u)) J i *
              SCGen.opathW H (actLab X d u Y' (cl u)) Γ)).sum := by
      unfold covSingle
      rw [hyi, hyj, ← hSij_def]
      have hmap_sub : ∀ (A B : List (Finset V × V) → ℂ) (L : List (List (Finset V × V))),
          (L.map (fun Γ => A Γ - B Γ)).sum = (L.map A).sum - (L.map B).sum := by
        intro A B L
        induction L with
        | nil => simp
        | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hmap_mul : ∀ (c : ℂ) (F : List (Finset V × V) → ℂ) (L : List (List (Finset V × V))),
          (L.map (fun Γ => c * F Γ)).sum = c * (L.map F).sum := by
        intro c F L
        induction L with
        | nil => simp
        | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmap_sub, hmap_mul, hmap_mul]; ring
    have hpath_bd : ∀ Γ ∈ Sij,
        ∃ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
          opVerts i Γ = (SCForest.N.fdArm par (depth H X xz.1) xz.1).reverse ++
            SCForest.N.fdArm par (depth H X xz.2) xz.2 ∧
          ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
            SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
          3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
            (gArm H X par p xz.1 * gArm H X par p xz.2 *
              (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)) := by
      intro Γ hΓ_mem
      have hΓ_in : Γ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 hΓ_mem).1
      have hΓ_1 : nChords H X par i Γ = 1 := of_decide_eq_true (List.mem_filter.1 hΓ_mem).2
      exact pv_single_path_diff_bound hd hpar hY'X hord hL_s8 hCF hiY' hjY' hij hyi hyj
        hc_s8 hC_s8 hC11_nn hδ_cs8 hδ_δ1 hact_mem
        (fun T hTD => (hS8 V H X par hdeg hpar T hTD act hact_mem Ch hChX u huCh y hyCh).1)
        hiJ hΓ_in hΓ_1
        (hS11 L hL_s11 V H X par hdeg hpar act hact_mem ω ord hord Y' hY'X i j hiY' hjY' hij
          hiJ Γ hΓ_in hΓ_1)
    have hSij_nd : Sij.Nodup :=
      ((pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).1).filter _
    have hpath_choose : ∀ Γ : List (Finset V × V),
        ∃ xz : V × V, Γ ∈ Sij →
          xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j) ∧
          opVerts i Γ = (SCForest.N.fdArm par (depth H X xz.1) xz.1).reverse ++
            SCForest.N.fdArm par (depth H X xz.2) xz.2 ∧
          ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
            SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
          3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
            (gArm H X par p xz.1 * gArm H X par p xz.2 *
              (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)) := by
      intro Γ
      by_cases hΓ : Γ ∈ Sij
      · obtain ⟨xz, h1, h2, h3⟩ := hpath_bd Γ hΓ
        exact ⟨xz, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨(i, j), fun h => absurd h hΓ⟩
    choose chordOf hchordOf using hpath_choose
    have hchordOf_inj : Set.InjOn chordOf (Sij.toFinset : Set (List (Finset V × V))) := by
      intro Γ₁ h₁ Γ₂ h₂ heq
      have h₁' := List.mem_toFinset.1 h₁
      have h₂' := List.mem_toFinset.1 h₂
      have hv1 := (hchordOf Γ₁ h₁').2.1
      have hv2 := (hchordOf Γ₂ h₂').2.1
      rw [heq] at hv1
      have hverts_eq : opVerts i Γ₁ = opVerts i Γ₂ := hv1.trans hv2.symm
      have hmap_eq : Γ₁.map Prod.snd = Γ₂.map Prod.snd := (List.cons.inj hverts_eq).2
      exact (pv_single_opathsN_spec hord (J.card + 1) J i j hiJ).2.1
        Γ₁ (List.mem_filter.1 h₁').1 Γ₂ (List.mem_filter.1 h₂').1 hmap_eq
    have hsum_Sij : ‖(Sij.map (fun Γ => SCGen.varf H (actLab X d u Y' y) J i *
            SCGen.opathW H (actLab X d u Y' y) Γ -
          SCGen.varf H (actLab X d u Y' (cl u)) J i *
            SCGen.opathW H (actLab X d u Y' (cl u)) Γ)).sum‖ ≤
        3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
          ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
            gArm H X par p xz.1 * gArm H X par p xz.2 *
              (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) := by
      have hlist_tri : ∀ (L : List (List (Finset V × V))) (f : List (Finset V × V) → ℂ),
          ‖(L.map f).sum‖ ≤ (L.map (fun Γ => ‖f Γ‖)).sum := by
        intro L f
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      calc ‖(Sij.map _).sum‖
          ≤ (Sij.map (fun Γ => ‖SCGen.varf H (actLab X d u Y' y) J i *
              SCGen.opathW H (actLab X d u Y' y) Γ -
            SCGen.varf H (actLab X d u Y' (cl u)) J i *
              SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖)).sum := hlist_tri Sij _
        _ = ∑ Γ ∈ Sij.toFinset, ‖SCGen.varf H (actLab X d u Y' y) J i *
              SCGen.opathW H (actLab X d u Y' y) Γ -
            SCGen.varf H (actLab X d u Y' (cl u)) J i *
              SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ :=
            (List.sum_toFinset _ hSij_nd).symm
        _ ≤ ∑ Γ ∈ Sij.toFinset, 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
              (gArm H X par p (chordOf Γ).1 * gArm H X par p (chordOf Γ).2 *
                (Real.exp (C' * (alphaArm H X par δ W (chordOf Γ).1 (chordOf Γ).2 +
                  alphaArm H X par δ W (chordOf Γ).2 (chordOf Γ).1)) - 1)) :=
            sum_le_sum fun Γ hΓ => (hchordOf Γ (List.mem_toFinset.1 hΓ)).2.2
        _ = 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
              ∑ xz ∈ Sij.toFinset.image chordOf,
                gArm H X par p xz.1 * gArm H X par p xz.2 *
                  (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 +
                    alphaArm H X par δ W xz.2 xz.1)) - 1) := by
            rw [← mul_sum, sum_image hchordOf_inj]
        _ ≤ 3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
              ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
                gArm H X par p xz.1 * gArm H X par p xz.2 *
                  (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 +
                    alphaArm H X par δ W xz.2 xz.1)) - 1) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
              (fun xz _ _ => hterm_nn xz)) (by positivity)
            intro xz hxz
            obtain ⟨Γ, hΓ, rfl⟩ := mem_image.1 hxz
            exact (hchordOf Γ (List.mem_toFinset.1 hΓ)).1
    have hki := pv_single_kappaC_norm_le hd ha (hu.1 i hiY').1 (hu.1 i hiY').2
    have hkj := pv_single_kappaC_norm_le hd ha (hu.1 j hjY').1 (hu.1 j hjY').2
    rw [hcov_diff, norm_mul, norm_mul]
    calc ‖kappaC d (cl u i)‖ * ‖kappaC d (cl u j)‖ * ‖(Sij.map _).sum‖
        ≤ (1 / a + 1) * (1 / a + 1) *
            (3 * lamc d * Real.exp (-(c_s8 * (m : ℝ))) *
              ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
                gArm H X par p xz.1 * gArm H X par p xz.2 *
                  (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 +
                    alphaArm H X par δ W xz.2 xz.1)) - 1)) :=
          mul_le_mul (mul_le_mul hki hkj (norm_nonneg _) (by positivity)) hsum_Sij
            (norm_nonneg _) (by positivity)
      _ = C_pre * Real.exp (-(c_s8 * (m : ℝ))) *
            ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
              gArm H X par p xz.1 * gArm H X par p xz.2 *
                (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 +
                  alphaArm H X par δ W xz.2 xz.1)) - 1) := by
          rw [hCpre_def]; ring
  · have hsum_fib : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
            gArm H X par p xz.1 * gArm H X par p xz.2 *
              (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) ≤
        ∑ xz ∈ Uboth,
          gArm H X par p xz.1 * gArm H X par p xz.2 *
            (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) :=
      pv_single_sum_fib_pair Uboth Y' (treeRoot H X par)
        (fun xz => gArm H X par p xz.1 * gArm H X par p xz.2 *
          (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1))
        (fun xz _ => hterm_nn xz)
    have hUboth_le := pv_single_uboth_sum_le hd ha hu hC'_nn hA_pos hA_ge2 hcmin_pos hcmin_le hcRef_bd
      (H := H) (par := par) (D := D) (ω := ω) (δ := δ)
    have hsum_Ev : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j =
        C_pre * Real.exp (-(c_s8 * (m : ℝ))) *
          ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
            ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
              gArm H X par p xz.1 * gArm H X par p xz.2 *
                (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_erase.1 hj
      have hcond : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j := ⟨hi, hj'.2, hj'.1.symm⟩
      simp only [Ev, if_pos hcond]
    rw [hsum_Ev]
    calc C_pre * Real.exp (-(c_s8 * (m : ℝ))) *
          ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
            ∑ xz ∈ Uboth.filter (fun xz => treeRoot H X par xz.1 = i ∧ treeRoot H X par xz.2 = j),
              gArm H X par p xz.1 * gArm H X par p xz.2 *
                (Real.exp (C' * (alphaArm H X par δ W xz.1 xz.2 + alphaArm H X par δ W xz.2 xz.1)) - 1)
        ≤ C_pre * Real.exp (-(c_s8 * (m : ℝ))) * (4 * R * s9Lhs H X d par u Y' Y D A δ ω) :=
          mul_le_mul_of_nonneg_left (hsum_fib.trans hUboth_le) (mul_nonneg hCpre_nn (Real.exp_pos _).le)
      _ ≤ C_pre * Real.exp (-(c_s8 * (m : ℝ))) * (4 * R * peBudget H X d par u Y' Y D A δ 1 ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pv_single_peBudget_ge_s9Lhs H X d par u Y' Y D A δ 1 ω) (by positivity))
            (mul_nonneg hCpre_nn (Real.exp_pos _).le)
      _ = C_pre * (4 * R) * Real.exp (-(c_s8 * (m : ℝ))) * peBudget H X d par u Y' Y D A δ 1 ω := by ring

end main

namespace N

/-- **[PV-SINGLE]** `N.pv_single` (`SCSparseSubNodes.lean:45`, `PlanSigs.lean:105`). -/
theorem pv_single {d : ℕ} (hd : 2 ≤ d)
    (H_s8_decay : S8Stmt d)
    (H_zf_near : ZFStmt d)
    (H_root_paths : RPCStmt d)
    (H_s7_nb : S7Stmt d) :
    PVSingleStmt d :=
  pv_single_proof hd H_s8_decay H_s7_nb

end N

end SCSparse
end CritFPTAS
