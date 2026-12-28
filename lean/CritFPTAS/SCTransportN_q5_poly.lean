import CritFPTAS.SCTransportStmts
import CritFPTAS.WalksSpectral
import CritFPTAS.ScaleMain

/-!
# SC-TRANSPORT-A node [Q5P] `q5_poly`: proof

Statement verbatim the frozen node `SCTransport.q5_poly` (`SCTransportNodes.lean:376`, sha
`bc8fbc2d…`; here `q5_poly_proof`, and `q5_poly_stmt : Q5PStmt d`). Source: transport.md §3: "If
`m_j` is the nearest nonnegative integer to `Δj/(d−1)` of parity `j`, then
`Σ_{j≥0} |Q_j(z) − z^{m_j}|² ≤ C(1−z)` (`−1 ≤ z ≤ 1`)."
No node inputs, no hypotheses. The constant is `C = 40000`, uniform in `d ≥ 2`.

## Route (AI work, not human-reviewed)

Write `b = 1/d ∈ (0, 1/2]`, `τ = (1+b) z` (the recurrence is `Q_{j+2} = τ Q_{j+1} − b Q_j`),
`ε = 1 − z`.

1. `Q_j = u_{j+1} − b z u_j` with `u = Walks.uu b τ` (`u_0 = 0`, `u_1 = 1`, same recurrence)
   (`qPoly_eq_Qb`).
2. Evenness: `Q_j(−z) = (−1)^j Q_j(z)` and `m_j ≡ j (mod 2)`, so the `j`-th term is even in `z`
   (`term_neg`). It suffices to treat `0 ≤ z ≤ 1`, since `1 − |z| ≤ 1 − z`.
3. `z = 1`: `Q_j(1) = 1 = 1^{m_j}`.
4. Regime I, `12(1+b)z ≤ 9 + 16b` (then `1 − z ≥ 1/18`). Here `|u_{k+1}| ≤ (k+1)(3/4)^k`
   (`uu_regI`): from `Walks.uu_bound` when `τ² ≤ 4b`, and from the real roots `0 ≤ t ≤ r ≤ 3/4`
   otherwise. So every term is `≤ 16·C(j+2,2)(9/16)^j + 2z^j`, and the sum is `≤ 228`.
5. Regime II, `12(1+b)z ≥ 9 + 16b`, `z < 1` (`regII_roots`). The roots are real, with
   `r ≥ 3/4`, `t ≤ 4b/3 ≤ 2/3`, `r ≤ z` and `(1−r)(1−t) = (1+b)(1−z)`. Hence `δ = 1−r ≤ (9/2)ε`
   and `(1−b)δ − (1+b)ε = tδ²`; this identity is the second-order matching of `r` with
   `z^{(1+b)/(1−b)}`.
   * `Q_j − r^j = (z − r) u_j` and `0 ≤ u_j ≤ 12 r^j`, so `|Q_j − r^j| ≤ 54 ε z^j` (`regII_Q`).
   * `tf_log1` gives `|log x − (x−1)| ≤ 2(x−1)²`, hence `|(1−b) log r − (1+b) log z| ≤ 44ε²`.
     Combine it with `|(1+b)j − (1−b)m_j| ≤ 1−b` (`mIdx_dev_b`) and `|e^a − e^c| ≤ |a−c| e^M`
     (`a, c ≤ M = j log z`) to get `|r^j − z^{m_j}| ≤ (88 j ε² + (3/2)ε) z^j` (`regII_pow`).
   * So each term is `≤ 32400 ε⁴ C(j+2,2) z^j + 6272 ε² z^j` (`regII_term`), and the sum is
     `≤ 38672 ε`.

Reused (exact names):
- `Walks.uu`, `Walks.uu_bound` (`WalksSpectral`, root).
- `CritFPTAS.tf_log1` (`ScaleTaylor`, root) and `CritFPTAS.pr_exp_sub_le` (`ScaleMain`, root).
- Mathlib: `summable_choose_mul_geometric_of_norm_lt_one`, `tsum_choose_mul_geometric_of_norm_lt_one`,
  `summable_geometric_of_lt_one`, `tsum_geometric_of_lt_one`, `Summable.of_nonneg_of_le`,
  `Summable.tsum_le_tsum`, `Summable.tsum_add`, `tsum_mul_left`, `Real.exp_nat_mul`, `Real.exp_log`,
  `Real.log_le_log`, `Real.log_nonpos`, `Real.sq_sqrt`, `Real.sqrt_le_left`, `Nat.cast_choose_two`,
  `Nat.div_mul_le_self`, `Nat.lt_div_mul_add`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport
namespace Q5P

open Finset Walks

/-! ### The sequence `uu` with real roots -/

lemma uu_succ_eq {b τ r s : ℝ} (hsum : r + s = τ) (hprod : r * s = b) (k : ℕ) :
    uu b τ (k + 1) = s * uu b τ k + r ^ k := by
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    have h : uu b τ (k + 2) = τ * uu b τ (k + 1) - b * uu b τ k := rfl
    rw [show k + 1 + 1 = k + 2 from rfl, h]
    linear_combination r * ih - uu b τ (k + 1) * hsum + uu b τ k * hprod

lemma uu_closed {b τ r s : ℝ} (hsum : r + s = τ) (hprod : r * s = b) (k : ℕ) :
    (r - s) * uu b τ k = r ^ k - s ^ k := by
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    rw [uu_succ_eq hsum hprod k]
    linear_combination s * ih

lemma uu_real {b τ r s : ℝ} (hsum : r + s = τ) (hprod : r * s = b) (hs : 0 ≤ s) (hsr : s ≤ r)
    (k : ℕ) : 0 ≤ uu b τ k ∧ uu b τ (k + 1) ≤ (k + 1) * r ^ k := by
  have hr : 0 ≤ r := hs.trans hsr
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e1 := uu_succ_eq hsum hprod k
    have e2 := uu_succ_eq hsum hprod (k + 1)
    have hnn : 0 ≤ uu b τ (k + 1) := by rw [e1]; positivity
    refine ⟨hnn, ?_⟩
    rw [e2]
    have h1 : s * uu b τ (k + 1) ≤ r * uu b τ (k + 1) := mul_le_mul_of_nonneg_right hsr hnn
    have h2 : r * uu b τ (k + 1) ≤ r * ((k + 1) * r ^ k) := mul_le_mul_of_nonneg_left ih2 hr
    push_cast
    calc s * uu b τ (k + 1) + r ^ (k + 1) ≤ r * ((k + 1) * r ^ k) + r ^ (k + 1) := by linarith
      _ = (k + 1 + 1) * r ^ (k + 1) := by ring

/-! ### `Q_j` through `uu` -/

/-- The scalar polynomial in the `b`-normalization. -/
noncomputable def Qb (b z : ℝ) (j : ℕ) : ℝ :=
  uu b ((1 + b) * z) (j + 1) - b * z * uu b ((1 + b) * z) j

lemma qPoly_eq_Qb {d : ℕ} (hd : d ≠ 0) (z : ℝ) (j : ℕ) :
    qPoly d j z = Qb (d : ℝ)⁻¹ z j := by
  have hD : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hτ : (d : ℝ)⁻¹ * (((d : ℝ) + 1) * z) = (1 + (d : ℝ)⁻¹) * z := by
    field_simp
  unfold Qb
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [qPoly, uu]
    | 1, _ =>
      have e2 : uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) 2 = (1 + (d : ℝ)⁻¹) * z *
          uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) 1 - (d : ℝ)⁻¹ * uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) 0 :=
        rfl
      rw [show (1 : ℕ) + 1 = 2 from rfl, e2]
      simp [qPoly, uu]
      ring
    | (j + 2), ih =>
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      have e3 : uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) (j + 3) = (1 + (d : ℝ)⁻¹) * z *
          uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) (j + 2) -
            (d : ℝ)⁻¹ * uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) (j + 1) := rfl
      have e2 : uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) (j + 2) = (1 + (d : ℝ)⁻¹) * z *
          uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) (j + 1) -
            (d : ℝ)⁻¹ * uu (d : ℝ)⁻¹ ((1 + (d : ℝ)⁻¹) * z) j := rfl
      have hq : qPoly d (j + 2) z = (d : ℝ)⁻¹ * (((d : ℝ) + 1) * z * qPoly d (j + 1) z -
          qPoly d j z) := rfl
      rw [hq, h1, h0, show j + 1 + 1 = j + 2 from rfl, show j + 2 + 1 = j + 3 from rfl, e3, e2]
      field_simp
      ring

/-! ### Evenness -/

lemma qPoly_neg (d j : ℕ) (z : ℝ) : qPoly d j (-z) = (-1) ^ j * qPoly d j z := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [qPoly]
    | 1, _ => simp [qPoly]
    | (j + 2), ih =>
      have hq : ∀ w : ℝ, qPoly d (j + 2) w = (d : ℝ)⁻¹ * (((d : ℝ) + 1) * w * qPoly d (j + 1) w -
          qPoly d j w) := fun w => rfl
      rw [hq, hq, ih (j + 1) (by omega), ih j (by omega)]
      ring

lemma neg_pow_mIdx (d j : ℕ) (z : ℝ) : (-z) ^ mIdx d j = (-1) ^ j * z ^ mIdx d j := by
  unfold mIdx
  rw [neg_pow]
  congr 1
  rw [pow_add, pow_mul]
  norm_num

lemma term_neg (d j : ℕ) (z : ℝ) :
    (qPoly d j (-z) - (-z) ^ mIdx d j) ^ 2 = (qPoly d j z - z ^ mIdx d j) ^ 2 := by
  rw [qPoly_neg, neg_pow_mIdx]
  have h : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ((-1 : ℝ) ^ j * qPoly d j z - (-1) ^ j * z ^ mIdx d j) ^ 2
      = ((-1 : ℝ) ^ j) ^ 2 * (qPoly d j z - z ^ mIdx d j) ^ 2 := by ring
    _ = (qPoly d j z - z ^ mIdx d j) ^ 2 := by rw [h, one_mul]

/-! ### The exponents `m_j` -/

lemma le_mIdx (d j : ℕ) : j ≤ mIdx d j := by unfold mIdx; omega

lemma mIdx_dev {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    |((d : ℝ) + 1) * j - ((d : ℝ) - 1) * (mIdx d j : ℝ)| ≤ (d : ℝ) - 1 := by
  have hpos : 0 < 2 * (d - 1) := by omega
  have h1 : (2 * j + (d - 1)) / (2 * (d - 1)) * (2 * (d - 1)) ≤ 2 * j + (d - 1) :=
    Nat.div_mul_le_self _ _
  have h2 : 2 * j + (d - 1) < (2 * j + (d - 1)) / (2 * (d - 1)) * (2 * (d - 1)) + 2 * (d - 1) :=
    Nat.lt_div_mul_add hpos
  have hm : mIdx d j = j + 2 * ((2 * j + (d - 1)) / (2 * (d - 1))) := rfl
  set q := (2 * j + (d - 1)) / (2 * (d - 1))
  have hK : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have h1' : (q : ℝ) * (2 * ((d : ℝ) - 1)) ≤ 2 * j + ((d : ℝ) - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hK] at this
    exact this
  have h2' : 2 * (j : ℝ) + ((d : ℝ) - 1) < (q : ℝ) * (2 * ((d : ℝ) - 1)) + 2 * ((d : ℝ) - 1) := by
    have := (Nat.cast_lt (α := ℝ)).2 h2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hK] at this
    exact this
  rw [hm]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

/-- The `b`-normalized deviation: `|(1+b)j − (1−b)m_j| ≤ 1−b` with `b = 1/d`. -/
lemma mIdx_dev_b {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    |(1 + (d : ℝ)⁻¹) * j - (1 - (d : ℝ)⁻¹) * (mIdx d j : ℝ)| ≤ 1 - (d : ℝ)⁻¹ := by
  have hD : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h := mIdx_dev hd j
  have e : (1 + (d : ℝ)⁻¹) * j - (1 - (d : ℝ)⁻¹) * (mIdx d j : ℝ) =
      (d : ℝ)⁻¹ * (((d : ℝ) + 1) * j - ((d : ℝ) - 1) * (mIdx d j : ℝ)) := by
    field_simp
  have e2 : 1 - (d : ℝ)⁻¹ = (d : ℝ)⁻¹ * ((d : ℝ) - 1) := by field_simp
  rw [e, e2, abs_mul, abs_of_pos (inv_pos.2 hD)]
  exact mul_le_mul_of_nonneg_left h (inv_pos.2 hD).le

/-! ### Summation -/

lemma sq_le_choose (j : ℕ) : ((j : ℝ) + 1) ^ 2 ≤ 2 * (((j + 2).choose 2 : ℕ) : ℝ) := by
  rw [Nat.cast_choose_two]
  push_cast
  have e : (2 : ℝ) * (((j : ℝ) + 2) * ((j : ℝ) + 2 - 1) / 2) = ((j : ℝ) + 2) * ((j : ℝ) + 1) := by
    ring
  rw [e]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma sq_le_choose' (j : ℕ) : (j : ℝ) ^ 2 ≤ 2 * (((j + 2).choose 2 : ℕ) : ℝ) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h := sq_le_choose j
  have h2 : (j : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
  exact h2.trans h

lemma sum_bound {q w A B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hw0 : 0 ≤ w) (hw1 : w < 1)
    {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ A * ((((j + 2).choose 2 : ℕ) : ℝ) * q ^ j) + B * w ^ j) :
    Summable f ∧ ∑' j, f j ≤ A * (1 / (1 - q) ^ (2 + 1)) + B * (1 - w)⁻¹ := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have s1 : Summable (fun j : ℕ => (((j + 2).choose 2 : ℕ) : ℝ) * q ^ j) :=
    summable_choose_mul_geometric_of_norm_lt_one 2 hq
  have s2 : Summable (fun j : ℕ => w ^ j) := summable_geometric_of_lt_one hw0 hw1
  set g : ℕ → ℝ := fun j => A * ((((j + 2).choose 2 : ℕ) : ℝ) * q ^ j) + B * w ^ j with hg
  have sg : Summable g := (s1.mul_left A).add (s2.mul_left B)
  have sf : Summable f := Summable.of_nonneg_of_le hf0 hf sg
  refine ⟨sf, ?_⟩
  have t1 : ∑' j : ℕ, (((j + 2).choose 2 : ℕ) : ℝ) * q ^ j = 1 / (1 - q) ^ (2 + 1) :=
    tsum_choose_mul_geometric_of_norm_lt_one 2 hq
  have t2 : ∑' j : ℕ, w ^ j = (1 - w)⁻¹ := tsum_geometric_of_lt_one hw0 hw1
  have tg : ∑' j, g j = A * (1 / (1 - q) ^ (2 + 1)) + B * (1 - w)⁻¹ := by
    rw [hg, (s1.mul_left A).tsum_add (s2.mul_left B), tsum_mul_left, tsum_mul_left, t1, t2]
  rw [← tg]
  exact sf.tsum_le_tsum hf sg

/-! ### Regime I: `12(1+b)z ≤ 9 + 16b` -/

lemma uu_regI {b z : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 1 / 2) (hz0 : 0 ≤ z)
    (hzI : 12 * (1 + b) * z ≤ 9 + 16 * b) (k : ℕ) :
    |uu b ((1 + b) * z) (k + 1)| ≤ (k + 1) * (3 / 4 : ℝ) ^ k := by
  set τ := (1 + b) * z with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  by_cases hτ : τ ^ 2 ≤ 4 * b
  · have h := uu_bound hb0.le hτ (k + 1)
    have hs0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
    have hs34 : Real.sqrt b ≤ 3 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h' : Real.sqrt b * |uu b τ (k + 1)| ≤ Real.sqrt b * ((k + 1) * Real.sqrt b ^ k) := by
      calc Real.sqrt b * |uu b τ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt b ^ (k + 1) := h
        _ = Real.sqrt b * ((k + 1) * Real.sqrt b ^ k) := by push_cast; ring
    have h'' := le_of_mul_le_mul_left h' hs0
    calc |uu b τ (k + 1)| ≤ (k + 1) * Real.sqrt b ^ k := h''
      _ ≤ (k + 1) * (3 / 4 : ℝ) ^ k := by gcongr
  · push Not at hτ
    set s := Real.sqrt (τ ^ 2 - 4 * b) with hsdef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = τ ^ 2 - 4 * b := Real.sq_sqrt (by linarith)
    have hsτ : s ≤ τ := by nlinarith
    have h3τ : 3 * τ ≤ 9 / 4 + 4 * b := by rw [hτdef]; linarith
    have hτ32 : τ ≤ 3 / 2 := by rw [hτdef]; nlinarith
    have hs32 : s ≤ 3 / 2 - τ := by nlinarith
    have hsum : (τ + s) / 2 + (τ - s) / 2 = τ := by ring
    have hprod : (τ + s) / 2 * ((τ - s) / 2) = b := by nlinarith
    have key := (uu_real hsum hprod (by linarith) (by linarith) k).2
    have hr34 : (τ + s) / 2 ≤ 3 / 4 := by linarith
    have hr0 : 0 ≤ (τ + s) / 2 := by linarith
    have hnn := (uu_real hsum hprod (by linarith) (by linarith) (k + 1)).1
    rw [abs_of_nonneg hnn]
    calc uu b τ (k + 1) ≤ (k + 1) * ((τ + s) / 2) ^ k := key
      _ ≤ (k + 1) * (3 / 4 : ℝ) ^ k := by gcongr

lemma regI_term {b z : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 1 / 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hzI : 12 * (1 + b) * z ≤ 9 + 16 * b) {j m : ℕ} (hm : j ≤ m) :
    (Qb b z j - z ^ m) ^ 2 ≤ 16 * ((((j + 2).choose 2 : ℕ) : ℝ) * (9 / 16 : ℝ) ^ j) + 2 * z ^ j := by
  set τ := (1 + b) * z with hτdef
  have hu := uu_regI hb0 hb2 hz0 hzI
  have hu' : (3 / 4 : ℝ) * |uu b τ j| ≤ j * (3 / 4 : ℝ) ^ j := by
    cases j with
    | zero => simp [uu]
    | succ n =>
      have := hu n
      calc (3 / 4 : ℝ) * |uu b τ (n + 1)| ≤ (3 / 4) * ((n + 1) * (3 / 4 : ℝ) ^ n) := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) := by push_cast; ring
  have hbz0 : 0 ≤ b * z := by positivity
  have hbz : b * z ≤ 1 / 2 := by nlinarith
  have hρ0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ j := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hQ : |Qb b z j| ≤ 2 * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by
    unfold Qb
    have h1 := hu j
    have h2 : |b * z * uu b τ j| ≤ (2 / 3) * j * (3 / 4 : ℝ) ^ j := by
      rw [abs_mul, abs_of_nonneg hbz0]
      have hnn : 0 ≤ |uu b τ j| := abs_nonneg _
      nlinarith
    calc |uu b τ (j + 1) - b * z * uu b τ j| ≤ |uu b τ (j + 1)| + |b * z * uu b τ j| :=
          abs_sub _ _
      _ ≤ (j + 1) * (3 / 4 : ℝ) ^ j + (2 / 3) * j * (3 / 4 : ℝ) ^ j := add_le_add h1 h2
      _ ≤ 2 * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by nlinarith
  have hzm0 : 0 ≤ z ^ m := pow_nonneg hz0 m
  have hzm1 : z ^ m ≤ 1 := pow_le_one₀ hz0 hz1
  have hzmj : z ^ m ≤ z ^ j := pow_le_pow_of_le_one hz0 hz1 hm
  have hQ2 : Qb b z j ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 * (9 / 16 : ℝ) ^ j := by
    have h := sq_le_sq' (neg_le_of_abs_le hQ) (le_of_abs_le hQ)
    calc Qb b z j ^ 2 ≤ (2 * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) ^ 2 := h
      _ = 4 * ((j : ℝ) + 1) ^ 2 * (9 / 16 : ℝ) ^ j := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  have hc := sq_le_choose j
  have hq0 : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ j := by positivity
  calc (Qb b z j - z ^ m) ^ 2 ≤ 2 * Qb b z j ^ 2 + 2 * (z ^ m) ^ 2 := by
        nlinarith [sq_nonneg (Qb b z j + z ^ m)]
    _ ≤ 2 * (4 * ((j : ℝ) + 1) ^ 2 * (9 / 16 : ℝ) ^ j) + 2 * z ^ j := by
        have : (z ^ m) ^ 2 ≤ z ^ j := by nlinarith
        linarith
    _ ≤ 16 * ((((j + 2).choose 2 : ℕ) : ℝ) * (9 / 16 : ℝ) ^ j) + 2 * z ^ j := by
        nlinarith

/-! ### Logarithm and exponential estimates -/

/-- Bridge to the root lemma `CritFPTAS.tf_log1` (`ScaleTaylor`): `|log x − (x−1)| ≤ 2(x−1)²`
for `|x − 1| ≤ 1/2`. -/
lemma log_sub_le {x : ℝ} (hx : 3 / 4 ≤ x) (hx1 : x ≤ 1) : |Real.log x - (x - 1)| ≤ 2 * (x - 1) ^ 2 := by
  have hu : |x - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have h := tf_log1 hu
  rwa [show 1 + (x - 1) = x by ring] at h

/-- `|e^a − e^c| ≤ |a − c| e^M` for `a, c ≤ M`, from the root lemma `CritFPTAS.pr_exp_sub_le`
(`ScaleMain`: `e^b − e^a ≤ e^b (b − a)`). -/
lemma abs_exp_sub_exp_le {a c M : ℝ} (ha : a ≤ M) (hc : c ≤ M) :
    |Real.exp a - Real.exp c| ≤ |a - c| * Real.exp M := by
  wlog h : a ≤ c generalizing a c
  · rw [abs_sub_comm, abs_sub_comm a c]; exact this hc ha (le_of_not_ge h)
  have hea : Real.exp a ≤ Real.exp c := Real.exp_le_exp.2 h
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  have h1 := pr_exp_sub_le a c
  have h3 : Real.exp c ≤ Real.exp M := Real.exp_le_exp.2 hc
  have h5 : Real.exp c * (c - a) ≤ Real.exp M * (c - a) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith

/-! ### Regime II: `12(1+b)z ≥ 9 + 16b`, real roots near `1` and `b` -/

lemma regII_roots {b z : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 1 / 2) (hz1 : z ≤ 1)
    (hzII : 9 + 16 * b ≤ 12 * (1 + b) * z) :
    ∃ r t : ℝ, r + t = (1 + b) * z ∧ r * t = b ∧ 0 ≤ t ∧ t ≤ 4 / 3 * b ∧ 3 / 4 ≤ r ∧ r ≤ z ∧
      (1 - r) * (1 - t) = (1 + b) * (1 - z) := by
  have hz34 : 3 / 4 ≤ z := by nlinarith
  set τ := (1 + b) * z with hτdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; nlinarith
  have h3τ : 9 / 4 + 4 * b ≤ 3 * τ := by rw [hτdef]; linarith
  have hdisc : 0 ≤ τ ^ 2 - 4 * b := by nlinarith [sq_nonneg (τ - 3 / 2)]
  set s := Real.sqrt (τ ^ 2 - 4 * b) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = τ ^ 2 - 4 * b := Real.sq_sqrt hdisc
  have hsτ : s ≤ τ := by nlinarith
  have hr34 : 3 / 2 - τ ≤ s := by nlinarith
  have hw0 : 0 ≤ 2 * z - τ := by rw [hτdef]; nlinarith
  have hkey : (2 * z - τ) ^ 2 - s ^ 2 = 4 * b * (1 - z ^ 2) := by rw [hss, hτdef]; ring
  have hpos : 0 ≤ 4 * b * (1 - z ^ 2) := by
    have : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  have hsw : s ≤ 2 * z - τ := by nlinarith
  refine ⟨(τ + s) / 2, (τ - s) / 2, by ring, by linear_combination (-1 / 4 : ℝ) * hss,
    by linarith, ?_, by linarith, by linarith, ?_⟩
  · have hprod : (τ + s) / 2 * ((τ - s) / 2) = b := by linear_combination (-1 / 4 : ℝ) * hss
    have ht0 : 0 ≤ (τ - s) / 2 := by linarith
    have hr : 3 / 4 ≤ (τ + s) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hr ht0]
  · have hprod : (τ + s) / 2 * ((τ - s) / 2) = b := by linear_combination (-1 / 4 : ℝ) * hss
    linear_combination hprod - hτdef

section regII

variable {b z r t : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 1 / 2) (hz1 : z ≤ 1)
  (hsum : r + t = (1 + b) * z) (hprod : r * t = b) (ht0 : 0 ≤ t) (ht43 : t ≤ 4 / 3 * b)
  (hr34 : 3 / 4 ≤ r) (hrz : r ≤ z) (hF : (1 - r) * (1 - t) = (1 + b) * (1 - z))
include hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF

lemma regII_delta : 1 - r ≤ 9 / 2 * (1 - z) := by
  have ht23 : t ≤ 2 / 3 := by linarith
  have hδ0 : 0 ≤ 1 - r := by linarith
  have h1 : (1 - r) * (1 / 3) ≤ (1 - r) * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) hδ0
  have h2 : (1 + b) * (1 - z) ≤ 3 / 2 * (1 - z) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

lemma regII_Q (j : ℕ) : |Qb b z j - r ^ j| ≤ 54 * (1 - z) * z ^ j := by
  have htr : t ≤ r := by linarith
  have hdiff : Qb b z j - r ^ j = (z - r) * uu b ((1 + b) * z) j := by
    unfold Qb
    rw [uu_succ_eq hsum hprod j]
    linear_combination uu b ((1 + b) * z) j * hsum
  have hu0 := (uu_real hsum hprod ht0 htr j).1
  have hcl := uu_closed hsum hprod j
  have htj : 0 ≤ t ^ j := pow_nonneg ht0 j
  have hu12 : uu b ((1 + b) * z) j ≤ 12 * r ^ j := by
    have h : (1 / 12 : ℝ) * uu b ((1 + b) * z) j ≤ (r - t) * uu b ((1 + b) * z) j :=
      mul_le_mul_of_nonneg_right (by linarith) hu0
    linarith
  have hrj : r ^ j ≤ z ^ j := pow_le_pow_left₀ (by linarith) hrz j
  have hδ := regII_delta hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF
  rw [hdiff, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
  have hzr : z - r ≤ 9 / 2 * (1 - z) := by linarith
  have hzj : 0 ≤ z ^ j := pow_nonneg (by linarith) j
  calc (z - r) * uu b ((1 + b) * z) j ≤ (9 / 2 * (1 - z)) * (12 * z ^ j) := by
        apply mul_le_mul hzr (hu12.trans (by linarith)) hu0 (by linarith)
    _ = 54 * (1 - z) * z ^ j := by ring

lemma regII_pow {j m : ℕ} (hm1 : j ≤ m) (hm2 : |(1 + b) * j - (1 - b) * (m : ℝ)| ≤ 1 - b) :
    |r ^ j - z ^ m| ≤ (88 * j * (1 - z) ^ 2 + 3 / 2 * (1 - z)) * z ^ j := by
  have hz34 : 3 / 4 ≤ z := hr34.trans hrz
  have hr0 : 0 < r := by linarith
  have hz0 : 0 < z := by linarith
  have hδ := regII_delta hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF
  set ε := 1 - z with hεdef
  have hε0 : 0 ≤ ε := by linarith
  have hε14 : ε ≤ 1 / 4 := by linarith
  have hδ0 : 0 ≤ 1 - r := by linarith
  have hδ2 : (1 - b) * (1 - r) - (1 + b) * ε = t * (1 - r) ^ 2 := by
    linear_combination (1 - r) * hprod + hF
  set L₁ := Real.log r with hL₁
  set L₂ := Real.log z with hL₂
  have e₁ := log_sub_le hr34 (hrz.trans hz1)
  have e₂ := log_sub_le hz34 hz1
  have hr1 : (r - 1) ^ 2 = (1 - r) ^ 2 := by ring
  have hz1' : (z - 1) ^ 2 = ε ^ 2 := by rw [hεdef]; ring
  rw [hr1] at e₁
  rw [hz1'] at e₂
  have hδsq : (1 - r) ^ 2 ≤ 81 / 4 * ε ^ 2 := by nlinarith
  -- `|(1-b)L₁ − (1+b)L₂| ≤ 44 ε²`
  have hA : |(1 - b) * L₁ - (1 + b) * L₂| ≤ 44 * ε ^ 2 := by
    have eq : (1 - b) * L₁ - (1 + b) * L₂ = (1 - b) * (L₁ - (r - 1)) - (1 + b) * (L₂ - (z - 1)) -
        t * (1 - r) ^ 2 := by
      rw [← hδ2, hεdef]; ring
    rw [eq]
    have hb1 : 0 ≤ 1 - b := by linarith
    have hb1' : 0 ≤ 1 + b := by linarith
    have htd : t * (1 - r) ^ 2 ≤ 4 / 3 * b * (1 - r) ^ 2 :=
      mul_le_mul_of_nonneg_right ht43 (sq_nonneg _)
    have htd0 : 0 ≤ t * (1 - r) ^ 2 := by positivity
    calc |(1 - b) * (L₁ - (r - 1)) - (1 + b) * (L₂ - (z - 1)) - t * (1 - r) ^ 2|
        ≤ |(1 - b) * (L₁ - (r - 1))| + |(1 + b) * (L₂ - (z - 1))| + |t * (1 - r) ^ 2| := by
          have h1 := abs_sub ((1 - b) * (L₁ - (r - 1)) - (1 + b) * (L₂ - (z - 1)))
            (t * (1 - r) ^ 2)
          have h2 := abs_sub ((1 - b) * (L₁ - (r - 1))) ((1 + b) * (L₂ - (z - 1)))
          linarith
      _ = (1 - b) * |L₁ - (r - 1)| + (1 + b) * |L₂ - (z - 1)| + t * (1 - r) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb1, abs_of_nonneg hb1', abs_of_nonneg htd0]
      _ ≤ (1 - b) * (2 * (1 - r) ^ 2) + (1 + b) * (2 * ε ^ 2) +
            4 / 3 * b * (1 - r) ^ 2 := by
          gcongr
      _ ≤ 44 * ε ^ 2 := by
          nlinarith [mul_nonneg hb0.le (sq_nonneg (1 - r)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - b) (sq_nonneg ε)]
  -- `|L₂| ≤ (3/2) ε`
  have hB : |L₂| ≤ 3 / 2 * ε := by
    have h := abs_add_le (L₂ - (z - 1)) (z - 1)
    have h' : |z - 1| = ε := by rw [hεdef, abs_sub_comm, abs_of_nonneg hε0]
    have h'' : L₂ - (z - 1) + (z - 1) = L₂ := by ring
    rw [h'', h'] at h
    nlinarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- `|j L₁ − m L₂| ≤ 88 j ε² + (3/2) ε`
  have hC : |(j : ℝ) * L₁ - (m : ℝ) * L₂| ≤ 88 * j * ε ^ 2 + 3 / 2 * ε := by
    have eq : (1 - b) * ((j : ℝ) * L₁ - (m : ℝ) * L₂) =
        j * ((1 - b) * L₁ - (1 + b) * L₂) + ((1 + b) * j - (1 - b) * (m : ℝ)) * L₂ := by ring
    have h1 : (1 - b) * |(j : ℝ) * L₁ - (m : ℝ) * L₂| ≤ j * (44 * ε ^ 2) + (1 - b) * (3 / 2 * ε) := by
      have hb1 : 0 ≤ 1 - b := by linarith
      rw [← abs_of_nonneg hb1, ← abs_mul, eq, abs_of_nonneg hb1]
      calc |(j : ℝ) * ((1 - b) * L₁ - (1 + b) * L₂) + ((1 + b) * j - (1 - b) * (m : ℝ)) * L₂|
          ≤ |(j : ℝ) * ((1 - b) * L₁ - (1 + b) * L₂)| +
              |((1 + b) * j - (1 - b) * (m : ℝ)) * L₂| := abs_add_le _ _
        _ = j * |(1 - b) * L₁ - (1 + b) * L₂| + |(1 + b) * j - (1 - b) * (m : ℝ)| * |L₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hj0]
        _ ≤ j * (44 * ε ^ 2) + (1 - b) * (3 / 2 * ε) := by
          gcongr
    have hb12 : 1 / 2 ≤ 1 - b := by linarith
    have h2 : j * (44 * ε ^ 2) ≤ (1 - b) * (88 * j * ε ^ 2) := by
      have : 0 ≤ (j : ℝ) * ε ^ 2 := by positivity
      nlinarith
    have h3 : (1 - b) * |(j : ℝ) * L₁ - (m : ℝ) * L₂| ≤ (1 - b) * (88 * j * ε ^ 2 + 3 / 2 * ε) := by
      linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  -- exponentials
  have hrj : r ^ j = Real.exp ((j : ℝ) * L₁) := by rw [Real.exp_nat_mul, hL₁, Real.exp_log hr0]
  have hzm : z ^ m = Real.exp ((m : ℝ) * L₂) := by rw [Real.exp_nat_mul, hL₂, Real.exp_log hz0]
  have hzj : z ^ j = Real.exp ((j : ℝ) * L₂) := by rw [Real.exp_nat_mul, hL₂, Real.exp_log hz0]
  have hL12 : L₁ ≤ L₂ := Real.log_le_log hr0 hrz
  have hL20 : L₂ ≤ 0 := Real.log_nonpos hz0.le hz1
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hm1
  have ha : (j : ℝ) * L₁ ≤ (j : ℝ) * L₂ := mul_le_mul_of_nonneg_left hL12 hj0
  have hc : (m : ℝ) * L₂ ≤ (j : ℝ) * L₂ := by nlinarith
  rw [hrj, hzm, hzj]
  calc |Real.exp ((j : ℝ) * L₁) - Real.exp ((m : ℝ) * L₂)|
      ≤ |(j : ℝ) * L₁ - (m : ℝ) * L₂| * Real.exp ((j : ℝ) * L₂) := abs_exp_sub_exp_le ha hc
    _ ≤ (88 * j * ε ^ 2 + 3 / 2 * ε) * Real.exp ((j : ℝ) * L₂) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

lemma regII_term {j m : ℕ} (hm1 : j ≤ m) (hm2 : |(1 + b) * j - (1 - b) * (m : ℝ)| ≤ 1 - b) :
    (Qb b z j - z ^ m) ^ 2 ≤
      32400 * (1 - z) ^ 4 * ((((j + 2).choose 2 : ℕ) : ℝ) * z ^ j) + 6272 * (1 - z) ^ 2 * z ^ j := by
  have hz0 : 0 ≤ z := by linarith
  have h1 := regII_Q hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF j
  have h2 := regII_pow hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF hm1 hm2
  have hzj : 0 ≤ z ^ j := pow_nonneg hz0 j
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hε0 : 0 ≤ 1 - z := by linarith
  have habs : |Qb b z j - z ^ m| ≤ (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) * z ^ j := by
    have h3 := abs_add_le (Qb b z j - r ^ j) (r ^ j - z ^ m)
    have e : Qb b z j - r ^ j + (r ^ j - z ^ m) = Qb b z j - z ^ m := by ring
    rw [e] at h3
    have : 0 ≤ (j : ℝ) * (1 - z) ^ 2 * z ^ j := by positivity
    nlinarith
  have hX0 : 0 ≤ (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) * z ^ j := by positivity
  have hsq : (Qb b z j - z ^ m) ^ 2 ≤ ((90 * j * (1 - z) ^ 2 + 56 * (1 - z)) * z ^ j) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
  have hz2 : (z ^ j) ^ 2 ≤ z ^ j := by
    have : z ^ j ≤ 1 := pow_le_one₀ hz0 hz1
    nlinarith
  have hc := sq_le_choose' j
  have hfac : ((90 * j * (1 - z) ^ 2 + 56 * (1 - z)) * z ^ j) ^ 2 ≤
      (16200 * (j : ℝ) ^ 2 * (1 - z) ^ 4 + 6272 * (1 - z) ^ 2) * z ^ j := by
    have hA : (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) ^ 2 ≤
        16200 * (j : ℝ) ^ 2 * (1 - z) ^ 4 + 6272 * (1 - z) ^ 2 := by
      nlinarith [sq_nonneg (90 * j * (1 - z) ^ 2 - 56 * (1 - z))]
    have hA0 : 0 ≤ (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) ^ 2 := sq_nonneg _
    calc ((90 * j * (1 - z) ^ 2 + 56 * (1 - z)) * z ^ j) ^ 2
        = (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) ^ 2 * (z ^ j) ^ 2 := by ring
      _ ≤ (90 * j * (1 - z) ^ 2 + 56 * (1 - z)) ^ 2 * z ^ j :=
          mul_le_mul_of_nonneg_left hz2 hA0
      _ ≤ (16200 * (j : ℝ) ^ 2 * (1 - z) ^ 4 + 6272 * (1 - z) ^ 2) * z ^ j :=
          mul_le_mul_of_nonneg_right hA hzj
  have hε4 : 0 ≤ (1 - z) ^ 4 * z ^ j := by positivity
  calc (Qb b z j - z ^ m) ^ 2 ≤ (16200 * (j : ℝ) ^ 2 * (1 - z) ^ 4 + 6272 * (1 - z) ^ 2) * z ^ j :=
        hsq.trans hfac
    _ ≤ 32400 * (1 - z) ^ 4 * ((((j + 2).choose 2 : ℕ) : ℝ) * z ^ j) +
          6272 * (1 - z) ^ 2 * z ^ j := by
        nlinarith [mul_le_mul_of_nonneg_right hc hε4]

end regII

/-! ### The scalar theorem on `[0, 1]` -/

theorem scalar_main {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 1 / 2) (m : ℕ → ℕ) (hm1 : ∀ j, j ≤ m j)
    (hm2 : ∀ j, |(1 + b) * j - (1 - b) * (m j : ℝ)| ≤ 1 - b) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun j => (Qb b z j - z ^ m j) ^ 2) ∧
      ∑' j, (Qb b z j - z ^ m j) ^ 2 ≤ 40000 * (1 - z) := by
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · have h0 : ∀ j, (Qb b 1 j - (1 : ℝ) ^ m j) ^ 2 = 0 := by
      intro j
      unfold Qb
      rw [uu_succ_eq (r := 1) (s := b) (by ring) (by ring) j]
      simp
    simp only [h0]
    exact ⟨summable_zero, by simp⟩
  by_cases hI : 12 * (1 + b) * z ≤ 9 + 16 * b
  · have hz17 : z ≤ 17 / 18 := by nlinarith
    obtain ⟨hs, ht⟩ := sum_bound (q := 9 / 16) (w := z) (A := 16) (B := 2) (by norm_num)
      (by norm_num) hz0 hz1' (fun j => sq_nonneg _)
      (fun j => regI_term hb0 hb2 hz0 hz1 hI (hm1 j))
    refine ⟨hs, ht.trans ?_⟩
    have hinv : (1 - z)⁻¹ ≤ 18 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    norm_num
    nlinarith
  · push Not at hI
    obtain ⟨r, t, hsum, hprod, ht0, ht43, hr34, hrz, hF⟩ :=
      regII_roots hb0 hb2 hz1 hI.le
    obtain ⟨hs, ht⟩ := sum_bound (q := z) (w := z) (A := 32400 * (1 - z) ^ 4)
      (B := 6272 * (1 - z) ^ 2) hz0 hz1' hz0 hz1' (fun j => sq_nonneg _)
      (fun j => regII_term hb0 hb2 hz1 hsum hprod ht0 ht43 hr34 hrz hF (hm1 j) (hm2 j))
    refine ⟨hs, ht.trans ?_⟩
    have hε : 0 < 1 - z := by linarith
    have e1 : 32400 * (1 - z) ^ 4 * (1 / (1 - z) ^ (2 + 1)) = 32400 * (1 - z) := by
      field_simp
    have e2 : 6272 * (1 - z) ^ 2 * (1 - z)⁻¹ = 6272 * (1 - z) := by
      field_simp
    rw [e1, e2]
    linarith

end Q5P

open Q5P in
/-- **[Q5P]** (proof of the frozen node `q5_poly`). -/
theorem q5_poly_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
    Summable (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) ∧
      ∑' j : ℕ, (qPoly d j z - z ^ mIdx d j) ^ 2 ≤ C * (1 - z) := by
  refine ⟨40000, by norm_num, ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < (d : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hb2 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    have : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [this]; exact hD
  have main : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Summable (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) ∧
        ∑' j : ℕ, (qPoly d j z - z ^ mIdx d j) ^ 2 ≤ 40000 * (1 - z) := by
    intro z h0 h1
    have e : (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) =
        (fun j : ℕ => (Qb (d : ℝ)⁻¹ z j - z ^ mIdx d j) ^ 2) := by
      funext j; rw [qPoly_eq_Qb hd0]
    rw [e]
    exact scalar_main hb0 hb2 (mIdx d) (le_mIdx d) (mIdx_dev_b hd) h0 h1
  intro z hz1 hz2
  by_cases h : 0 ≤ z
  · exact main z h hz2
  · push Not at h
    obtain ⟨hs, ht⟩ := main (-z) (by linarith) (by linarith)
    have e : (fun j : ℕ => (qPoly d j (-z) - (-z) ^ mIdx d j) ^ 2) =
        (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) := funext fun j => term_neg d j z
    rw [e] at hs ht
    exact ⟨hs, ht.trans (by linarith)⟩

/-- The proof has exactly the frozen statement's type (`Q5PStmt`, `SCTransportStmts.lean`). -/
theorem q5_poly_stmt {d : ℕ} (hd : 2 ≤ d) : Q5PStmt d := q5_poly_proof hd

end SCTransport
end CritFPTAS
