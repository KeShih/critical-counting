import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCGenAPI
import CritFPTAS.snclockFinal

/-!
# SIB-MAJ node `presc_drift_exp` ([PRESC-EXP]): proof (sorry-free)

Proves `PrescDriftExpStmt d` (`SCClkSibMajDefs.lean:1680`, `SCClkSibMajNodes.lean:33`;
`proof/clocks.md:229-252` (C18); `paper/parts/prescribed.tex:32-58`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP SCClock

/-! ## §1. Elementary algebraic expansion helpers -/

/-- Second-order bound `|(1 + x)^a - (1 + a x)| ≤ a^2 M^a x^2` for `|1 + x| ≤ M`, `1 ≤ M`. -/
private theorem presc_drift_exp_pow_one_add_le {x M : ℝ} (hM : 1 ≤ M) (hx : |1 + x| ≤ M) :
    ∀ a : ℕ, |(1 + x) ^ a - (1 + (a : ℝ) * x)| ≤ (a : ℝ) ^ 2 * M ^ a * x ^ 2
  | 0 => by simp
  | a + 1 => by
    have ih := presc_drift_exp_pow_one_add_le hM hx a
    have hid : (1 + x) ^ (a + 1) - (1 + ((a + 1 : ℕ) : ℝ) * x) =
        (1 + x) * ((1 + x) ^ a - (1 + (a : ℝ) * x)) + (a : ℝ) * x ^ 2 := by
      push_cast; rw [pow_succ']; ring
    rw [hid]
    have hM0 : 0 ≤ M := by linarith
    have hMa1 : 1 ≤ M ^ (a + 1) := one_le_pow₀ hM
    have h1 : |(1 + x) * ((1 + x) ^ a - (1 + (a : ℝ) * x))| ≤
        M * ((a : ℝ) ^ 2 * M ^ a * x ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) hM0
    have h2 : |(a : ℝ) * x ^ 2| = (a : ℝ) * x ^ 2 :=
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg a) (sq_nonneg x))
    have h3 : (a : ℝ) * x ^ 2 ≤ (a : ℝ) * M ^ (a + 1) * x ^ 2 := by
      calc (a : ℝ) * x ^ 2 = ((a : ℝ) * x ^ 2) * 1 := by ring
        _ ≤ ((a : ℝ) * x ^ 2) * M ^ (a + 1) :=
          mul_le_mul_of_nonneg_left hMa1 (mul_nonneg (Nat.cast_nonneg a) (sq_nonneg x))
        _ = (a : ℝ) * M ^ (a + 1) * x ^ 2 := by ring
    have h4 : M * ((a : ℝ) ^ 2 * M ^ a * x ^ 2) + (a : ℝ) * M ^ (a + 1) * x ^ 2 ≤
        ((a + 1 : ℕ) : ℝ) ^ 2 * M ^ (a + 1) * x ^ 2 := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hcoef : (a : ℝ) ^ 2 + (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      calc M * ((a : ℝ) ^ 2 * M ^ a * x ^ 2) + (a : ℝ) * M ^ (a + 1) * x ^ 2
          = ((a : ℝ) ^ 2 + (a : ℝ)) * (M ^ (a + 1) * x ^ 2) := by rw [pow_succ']; ring
        _ ≤ ((a + 1 : ℕ) : ℝ) ^ 2 * (M ^ (a + 1) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hM0 _) (sq_nonneg x))
        _ = ((a + 1 : ℕ) : ℝ) ^ 2 * M ^ (a + 1) * x ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Second-order bound `|∏ (1 + y_i) - (1 + ∑ y_i)| ≤ |s|^2 (1 + Y)^|s| Y^2` for `|y_i| ≤ Y`. -/
private theorem presc_drift_exp_prod_one_add_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (y : ι → ℝ) {Y : ℝ} (hY : 0 ≤ Y) (hy : ∀ i ∈ s, |y i| ≤ Y) :
    |∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i)| ≤
      (s.card : ℝ) ^ 2 * (1 + Y) ^ s.card * Y ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hys : ∀ i ∈ s, |y i| ≤ Y := fun i hi => hy i (mem_insert_of_mem hi)
    have hyj : |y j| ≤ Y := hy j (mem_insert_self j s)
    have hih := ih hys
    rw [prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have hid : (1 + y j) * (∏ i ∈ s, (1 + y i)) - (1 + (y j + ∑ i ∈ s, y i)) =
        (1 + y j) * (∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i)) + y j * ∑ i ∈ s, y i := by ring
    rw [hid]
    have h1Y : 1 ≤ 1 + Y := by linarith
    have h1Y0 : 0 ≤ 1 + Y := by linarith
    have h1yj : |1 + y j| ≤ 1 + Y := (abs_add_le 1 (y j)).trans (by rw [abs_one]; linarith)
    have hsum : |∑ i ∈ s, y i| ≤ (s.card : ℝ) * Y := by
      calc |∑ i ∈ s, y i| ≤ ∑ i ∈ s, |y i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, Y := sum_le_sum fun i hi => hys i hi
        _ = (s.card : ℝ) * Y := by rw [sum_const, nsmul_eq_mul]
    have h1 : |(1 + y j) * (∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i))| ≤
        (1 + Y) * ((s.card : ℝ) ^ 2 * (1 + Y) ^ s.card * Y ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul h1yj hih (abs_nonneg _) h1Y0
    have h2 : |y j * ∑ i ∈ s, y i| ≤ (s.card : ℝ) * Y ^ 2 := by
      rw [abs_mul]
      calc |y j| * |∑ i ∈ s, y i| ≤ Y * ((s.card : ℝ) * Y) :=
            mul_le_mul hyj hsum (abs_nonneg _) hY
        _ = (s.card : ℝ) * Y ^ 2 := by ring
    have hpow : 1 ≤ (1 + Y) ^ (s.card + 1) := one_le_pow₀ h1Y
    have h3 : (s.card : ℝ) * Y ^ 2 ≤ (s.card : ℝ) * (1 + Y) ^ (s.card + 1) * Y ^ 2 := by
      calc (s.card : ℝ) * Y ^ 2 = ((s.card : ℝ) * Y ^ 2) * 1 := by ring
        _ ≤ ((s.card : ℝ) * Y ^ 2) * (1 + Y) ^ (s.card + 1) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg Y))
        _ = (s.card : ℝ) * (1 + Y) ^ (s.card + 1) * Y ^ 2 := by ring
    have h4 : (1 + Y) * ((s.card : ℝ) ^ 2 * (1 + Y) ^ s.card * Y ^ 2) +
        (s.card : ℝ) * (1 + Y) ^ (s.card + 1) * Y ^ 2 ≤
        ((s.card + 1 : ℕ) : ℝ) ^ 2 * (1 + Y) ^ (s.card + 1) * Y ^ 2 := by
      have hm : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
      have hcoef : (s.card : ℝ) ^ 2 + (s.card : ℝ) ≤ ((s.card + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc (1 + Y) * ((s.card : ℝ) ^ 2 * (1 + Y) ^ s.card * Y ^ 2) +
            (s.card : ℝ) * (1 + Y) ^ (s.card + 1) * Y ^ 2
          = ((s.card : ℝ) ^ 2 + (s.card : ℝ)) * ((1 + Y) ^ (s.card + 1) * Y ^ 2) := by
            rw [pow_succ']; ring
        _ ≤ ((s.card + 1 : ℕ) : ℝ) ^ 2 * ((1 + Y) ^ (s.card + 1) * Y ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg h1Y0 _) (sq_nonneg Y))
        _ = ((s.card + 1 : ℕ) : ℝ) ^ 2 * (1 + Y) ^ (s.card + 1) * Y ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Lipschitz bound `|u^a - v^a| ≤ a M^a |u - v|` for `|u|, |v| ≤ M`, `1 ≤ M`. -/
private theorem presc_drift_exp_abs_pow_sub_le {u v M : ℝ} (hM : 1 ≤ M) (hu : |u| ≤ M)
    (hv : |v| ≤ M) :
    ∀ a : ℕ, |u ^ a - v ^ a| ≤ (a : ℝ) * M ^ a * |u - v|
  | 0 => by simp
  | a + 1 => by
    have ih := presc_drift_exp_abs_pow_sub_le hM hu hv a
    have hid : u ^ (a + 1) - v ^ (a + 1) = u * (u ^ a - v ^ a) + (u - v) * v ^ a := by
      rw [pow_succ', pow_succ']; ring
    rw [hid]
    have hM0 : 0 ≤ M := by linarith
    have h1 : |u * (u ^ a - v ^ a)| ≤ M * ((a : ℝ) * M ^ a * |u - v|) := by
      rw [abs_mul]
      exact mul_le_mul hu ih (abs_nonneg _) hM0
    have hva : |v ^ a| ≤ M ^ a := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hv a
    have h2 : |(u - v) * v ^ a| ≤ |u - v| * M ^ a := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hva (abs_nonneg _)
    have hMa : M ^ a ≤ M ^ (a + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_left (pow_nonneg hM0 a) hM
    have h3 : |u - v| * M ^ a ≤ M ^ (a + 1) * |u - v| := by
      have := mul_le_mul_of_nonneg_right hMa (abs_nonneg (u - v))
      linarith
    have h4 : M * ((a : ℝ) * M ^ a * |u - v|) + M ^ (a + 1) * |u - v| =
        ((a + 1 : ℕ) : ℝ) * M ^ (a + 1) * |u - v| := by
      push_cast; rw [pow_succ']; ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Product difference bound `|∏ f_i - ∏ g_i| ≤ |s| B^|s| δ` for `|f_i|, |g_i| ≤ B`, `1 ≤ B`. -/
private theorem presc_drift_exp_abs_prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hf : ∀ i ∈ s, |f i| ≤ B)
    (hg : ∀ i ∈ s, |g i| ≤ B) (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * B ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfs : ∀ i ∈ s, |f i| ≤ B := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, |g i| ≤ B := fun i hi => hg i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, |f i - g i| ≤ δ := fun i hi => hfg i (mem_insert_of_mem hi)
    have hih := ih hfs hgs hfgs
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have hid : f j * (∏ i ∈ s, f i) - g j * (∏ i ∈ s, g i) =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [hid]
    have hB0 : 0 ≤ B := by linarith
    have h1 : |f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| ≤
        B * ((s.card : ℝ) * B ^ s.card * δ) := by
      rw [abs_mul]
      exact mul_le_mul (hf j (mem_insert_self j s)) hih (abs_nonneg _) hB0
    have hpg : |∏ i ∈ s, g i| ≤ B ^ s.card := by
      rw [abs_prod]
      calc ∏ i ∈ s, |g i| ≤ ∏ _i ∈ s, B := prod_le_prod₀ (fun _ _ => abs_nonneg _) hgs
        _ = B ^ s.card := prod_const B
    have h2 : |(f j - g j) * ∏ i ∈ s, g i| ≤ δ * B ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul (hfg j (mem_insert_self j s)) hpg (abs_nonneg _) hδ
    have hBs : B ^ s.card ≤ B ^ (s.card + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_left (pow_nonneg hB0 _) hB
    have h3 : δ * B ^ s.card ≤ B ^ (s.card + 1) * δ := by
      have := mul_le_mul_of_nonneg_left hBs hδ
      linarith
    have h4 : B * ((s.card : ℝ) * B ^ s.card * δ) + B ^ (s.card + 1) * δ =
        ((s.card + 1 : ℕ) : ℝ) * B ^ (s.card + 1) * δ := by
      push_cast; rw [pow_succ']; ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Expanding `∏ i ∈ s, (u i)^(a i)` to first order when `u i = 1 + ε d i + O(ε^2)`. -/
private theorem presc_drift_exp_prod_pow_exp (Bd C1 : ℝ) (Nmax Emax : ℕ)
    (hBd0 : 0 ≤ Bd) (hC1_0 : 0 ≤ C1) :
    ∃ CR0 : ℝ, 0 ≤ CR0 ∧
      ∀ {ι : Type*} [DecidableEq ι] (s : Finset ι) (u d : ι → ℝ) (a : ι → ℕ) {ε : ℝ},
        0 ≤ ε → ε ≤ 1 → s.card ≤ Nmax → (∀ i ∈ s, a i ≤ Emax) →
        (∀ i ∈ s, |d i| ≤ Bd) → (∀ i ∈ s, |u i - (1 + ε * d i)| ≤ C1 * ε ^ 2) →
        |∏ i ∈ s, (u i) ^ (a i) - (1 + ε * ∑ i ∈ s, (a i : ℝ) * d i)| ≤ CR0 * ε ^ 2 := by
  let Er : ℝ := (Emax : ℝ)
  let nL : ℝ := (Nmax : ℝ)
  let M1 : ℝ := 1 + Bd + C1
  let G1 : ℝ := Er * Bd
  let D1 : ℝ := Er ^ 2 * M1 ^ Emax * (Bd + C1) ^ 2 + Er * C1
  let Q1 : ℝ := 1 + (G1 + D1)
  let CR0 : ℝ := nL ^ 2 * Q1 ^ Nmax * (G1 + D1) ^ 2 + nL * D1
  have hEr0 : 0 ≤ Er := Nat.cast_nonneg _
  have hnL0 : 0 ≤ nL := Nat.cast_nonneg _
  have hM1_1 : 1 ≤ M1 := by dsimp only [M1]; linarith
  have hM1_0 : 0 ≤ M1 := by linarith
  have hG1_0 : 0 ≤ G1 := mul_nonneg hEr0 hBd0
  have hD1_0 : 0 ≤ D1 :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Er) (pow_nonneg hM1_0 Emax)) (sq_nonneg _))
      (mul_nonneg hEr0 hC1_0)
  have hGD0 : 0 ≤ G1 + D1 := add_nonneg hG1_0 hD1_0
  have hQ1_1 : 1 ≤ Q1 := by dsimp only [Q1]; linarith
  have hQ1_0 : 0 ≤ Q1 := by linarith
  have hCR0_0 : 0 ≤ CR0 :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg nL) (pow_nonneg hQ1_0 Nmax)) (sq_nonneg _))
      (mul_nonneg hnL0 hD1_0)
  refine ⟨CR0, hCR0_0, ?_⟩
  intro ι _ s u d a ε hε0 hε1 hcard ha_le hd hu
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  set y : ι → ℝ := fun i => (u i) ^ (a i) - 1
  have hy_exp : ∀ i ∈ s, |y i - ε * ((a i : ℝ) * d i)| ≤ D1 * ε ^ 2 ∧ |y i| ≤ (G1 + D1) * ε := by
    intro i hi
    set x := u i - 1
    have hx_diff : |x - ε * d i| ≤ C1 * ε ^ 2 := by
      have : x - ε * d i = u i - (1 + ε * d i) := by simp only [x]; ring
      rw [this]; exact hu i hi
    have hx_le : |x| ≤ (Bd + C1) * ε := by
      have h1 : x = (x - ε * d i) + ε * d i := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ε (d i), abs_of_nonneg hε0]
      have hC1ε : C1 * ε ^ 2 ≤ C1 * ε := mul_le_mul_of_nonneg_left hε2 hC1_0
      have hBdε : ε * |d i| ≤ Bd * ε := by
        have := mul_le_mul_of_nonneg_left (hd i hi) hε0; linarith
      linarith
    have h1x : |1 + x| ≤ M1 := by
      refine (abs_add_le 1 x).trans ?_
      rw [abs_one]
      have hle : (Bd + C1) * ε ≤ Bd + C1 := mul_le_of_le_one_right (add_nonneg hBd0 hC1_0) hε1
      calc 1 + |x| ≤ 1 + (Bd + C1) := add_le_add le_rfl (hx_le.trans hle)
        _ = M1 := by dsimp only [M1]; ring
    have hpow := presc_drift_exp_pow_one_add_le hM1_1 h1x (a i)
    have hai : (a i : ℝ) ≤ Er := Nat.cast_le.mpr (ha_le i hi)
    have hM1pow : M1 ^ a i ≤ M1 ^ Emax := pow_le_pow_right₀ hM1_1 (ha_le i hi)
    have h1 : |y i - ε * ((a i : ℝ) * d i)| ≤ D1 * ε ^ 2 := by
      have hsplit_y : y i - ε * ((a i : ℝ) * d i) =
          ((1 + x) ^ a i - (1 + (a i : ℝ) * x)) + (a i : ℝ) * (x - ε * d i) := by
        simp only [y, x]; ring
      rw [hsplit_y]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |(1 + x) ^ a i - (1 + (a i : ℝ) * x)| ≤
          Er ^ 2 * M1 ^ Emax * (Bd + C1) ^ 2 * ε ^ 2 := by
        have hx2 : x ^ 2 ≤ ((Bd + C1) * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
        have ha2 : (a i : ℝ) ^ 2 ≤ Er ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hai 2
        have hM2 : (a i : ℝ) ^ 2 * M1 ^ a i ≤ Er ^ 2 * M1 ^ Emax :=
          mul_le_mul ha2 hM1pow (pow_nonneg hM1_0 _) (sq_nonneg Er)
        have h3 : (a i : ℝ) ^ 2 * M1 ^ a i * x ^ 2 ≤
            Er ^ 2 * M1 ^ Emax * ((Bd + C1) * ε) ^ 2 :=
          mul_le_mul hM2 hx2 (sq_nonneg x) (mul_nonneg (sq_nonneg Er) (pow_nonneg hM1_0 _))
        calc |(1 + x) ^ a i - (1 + (a i : ℝ) * x)|
            ≤ (a i : ℝ) ^ 2 * M1 ^ a i * x ^ 2 := hpow
          _ ≤ Er ^ 2 * M1 ^ Emax * ((Bd + C1) * ε) ^ 2 := h3
          _ = Er ^ 2 * M1 ^ Emax * (Bd + C1) ^ 2 * ε ^ 2 := by ring
      have ht2 : |(a i : ℝ) * (x - ε * d i)| ≤ Er * C1 * ε ^ 2 := by
        rw [abs_mul (a i : ℝ), abs_of_nonneg (Nat.cast_nonneg _)]
        calc (a i : ℝ) * |x - ε * d i| ≤ Er * (C1 * ε ^ 2) :=
              mul_le_mul hai hx_diff (abs_nonneg _) hEr0
          _ = Er * C1 * ε ^ 2 := by ring
      calc |(1 + x) ^ a i - (1 + (a i : ℝ) * x)| + |(a i : ℝ) * (x - ε * d i)|
          ≤ Er ^ 2 * M1 ^ Emax * (Bd + C1) ^ 2 * ε ^ 2 + Er * C1 * ε ^ 2 := add_le_add ht1 ht2
        _ = D1 * ε ^ 2 := by dsimp only [D1]; ring
    refine ⟨h1, ?_⟩
    have hy_split : y i = (y i - ε * ((a i : ℝ) * d i)) + ε * ((a i : ℝ) * d i) := by ring
    rw [hy_split]
    refine (abs_add_le _ _).trans ?_
    have hterm2 : |ε * ((a i : ℝ) * d i)| ≤ G1 * ε := by
      rw [abs_mul ε, abs_of_nonneg hε0, abs_mul (a i : ℝ), abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : (a i : ℝ) * |d i| ≤ G1 := mul_le_mul hai (hd i hi) (abs_nonneg _) hEr0
      calc ε * ((a i : ℝ) * |d i|) ≤ ε * G1 := mul_le_mul_of_nonneg_left h2 hε0
        _ = G1 * ε := mul_comm _ _
    have h3 : D1 * ε ^ 2 ≤ D1 * ε := mul_le_mul_of_nonneg_left hε2 hD1_0
    calc |y i - ε * ((a i : ℝ) * d i)| + |ε * ((a i : ℝ) * d i)|
        ≤ D1 * ε ^ 2 + G1 * ε := add_le_add h1 hterm2
      _ ≤ D1 * ε + G1 * ε := add_le_add h3 le_rfl
      _ = (G1 + D1) * ε := by ring
  have hprod_eq : ∏ i ∈ s, (u i) ^ (a i) = ∏ i ∈ s, (1 + y i) :=
    prod_congr rfl fun i _ => by simp only [y]; ring
  rw [hprod_eq]
  have hsplit_R : ∏ i ∈ s, (1 + y i) - (1 + ε * ∑ i ∈ s, (a i : ℝ) * d i) =
      (∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i)) +
        ∑ i ∈ s, (y i - ε * ((a i : ℝ) * d i)) := by
    rw [Finset.sum_sub_distrib (f := y), ← mul_sum]; ring
  rw [hsplit_R]
  refine (abs_add_le _ _).trans ?_
  have hY_nn : 0 ≤ (G1 + D1) * ε := mul_nonneg hGD0 hε0
  have hprod := presc_drift_exp_prod_one_add_le s y hY_nn (fun i hi => (hy_exp i hi).2)
  have hQ_le : 1 + (G1 + D1) * ε ≤ Q1 :=
    add_le_add le_rfl (mul_le_of_le_one_right hGD0 hε1)
  have hQ_pow : (1 + (G1 + D1) * ε) ^ s.card ≤ Q1 ^ Nmax :=
    (pow_le_pow_left₀ (by linarith) hQ_le _).trans (pow_le_pow_right₀ hQ1_1 hcard)
  have hcard_r : (s.card : ℝ) ≤ nL := Nat.cast_le.mpr hcard
  have ht1 : |∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i)| ≤
      nL ^ 2 * Q1 ^ Nmax * (G1 + D1) ^ 2 * ε ^ 2 := by
    refine hprod.trans ?_
    have hsq : (s.card : ℝ) ^ 2 ≤ nL ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 2
    have hmul := mul_le_mul hsq hQ_pow (pow_nonneg (by linarith) _) (sq_nonneg nL)
    calc (s.card : ℝ) ^ 2 * (1 + (G1 + D1) * ε) ^ s.card * ((G1 + D1) * ε) ^ 2
        ≤ nL ^ 2 * Q1 ^ Nmax * ((G1 + D1) * ε) ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = nL ^ 2 * Q1 ^ Nmax * (G1 + D1) ^ 2 * ε ^ 2 := by ring
  have ht2 : |∑ i ∈ s, (y i - ε * ((a i : ℝ) * d i))| ≤ nL * D1 * ε ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |y i - ε * ((a i : ℝ) * d i)|
        ≤ ∑ _i ∈ s, (D1 * ε ^ 2) := sum_le_sum fun i hi => (hy_exp i hi).1
      _ = (s.card : ℝ) * (D1 * ε ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ nL * (D1 * ε ^ 2) := mul_le_mul_of_nonneg_right hcard_r (mul_nonneg hD1_0 (sq_nonneg ε))
      _ = nL * D1 * ε ^ 2 := by ring
  calc |∏ i ∈ s, (1 + y i) - (1 + ∑ i ∈ s, y i)| + |∑ i ∈ s, (y i - ε * ((a i : ℝ) * d i))|
      ≤ nL ^ 2 * Q1 ^ Nmax * (G1 + D1) ^ 2 * ε ^ 2 + nL * D1 * ε ^ 2 := add_le_add ht1 ht2
    _ = CR0 * ε ^ 2 := by dsimp only [CR0]; ring

/-- Splitting a powerset sum into `|N| = 0`, `|N| = 1`, and `|N| ≥ 2` (`SCClockEst.lean:445`). -/
private theorem presc_drift_exp_sum_powerset_split {V : Type*} [DecidableEq V] (T : Finset V)
    (F : Finset V → ℝ) :
    ∑ N ∈ T.powerset, F N =
      F ∅ + ∑ z ∈ T, F {z} + ∑ N ∈ T.powerset, if 2 ≤ N.card then F N else 0 := by
  have hpt : ∀ N ∈ T.powerset, F N = (if N.card = 0 then F N else 0) +
      (if N.card = 1 then F N else 0) + (if 2 ≤ N.card then F N else 0) := by
    intro N _
    rcases Nat.lt_or_ge N.card 2 with h | h
    · have : N.card = 0 ∨ N.card = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
  congr 2
  · rw [← sum_filter]
    have h0 : T.powerset.filter (fun N => N.card = 0) = {∅} := by
      ext N
      simp only [mem_filter, mem_powerset, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨empty_subset _, rfl⟩⟩
    rw [h0, sum_singleton]
  · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
    rfl

/-! ## §2. Basic bounds on `presM`, occupancies, covariances, and `presY` -/

section Basic

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ)

/-- Ratio `presY (N :: r) / presY r` on active pivots. -/
private def presRatio (M : ClockData V) (L : PresList V) (kt : ℕ → ℕ) (A : Finset V) (k : ℕ)
    (N : Finset V) : ℝ :=
  ∏ n ∈ presAct L kt k, (presOcc M L n (A ∪ N) (k + 1) / presOcc M L n A k) ^ L.ex n

private theorem presc_drift_exp_presM_valid (hbT : ∀ x ∈ T, 0 < b x) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (presM G T b ε).Valid where
  a_nonneg v := by
    change 0 ≤ rdA T b v
    unfold rdA; split_ifs with h
    · exact (hbT v h).le
    · norm_num
  eps_nonneg := hε0
  eps_le_one := hε1

private theorem presc_drift_exp_hcOcc_mem_Icc {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (S : Finset V)
    (z : V) : 0 ≤ hcOcc G c S z ∧ hcOcc G c S z ≤ 1 := by
  have hZ := Zw_pos (G := G) hc S
  unfold hcOcc hcE
  constructor
  · exact div_nonneg (sum_nonneg fun J _ =>
      mul_nonneg (prod_nonneg fun v _ => hc v) (by unfold occ; split_ifs <;> norm_num)) hZ.le
  · rw [div_le_one hZ]
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have hw := prod_nonneg fun v (_ : v ∈ J) => hc v
    unfold occ; split_ifs <;> linarith

private theorem presc_drift_exp_abs_hcCov_le_one {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (S : Finset V)
    (x z : V) : |hcCov G c S (occ x) (occ z)| ≤ 1 := by
  have hZ := Zw_pos (G := G) hc S
  have h1 : 0 ≤ hcE G c S (fun J => occ x J * occ z J) ∧
      hcE G c S (fun J => occ x J * occ z J) ≤ 1 := by
    unfold hcE
    constructor
    · exact div_nonneg (sum_nonneg fun J _ =>
        mul_nonneg (prod_nonneg fun v _ => hc v)
          (mul_nonneg (by unfold occ; split_ifs <;> norm_num)
            (by unfold occ; split_ifs <;> norm_num))) hZ.le
    · rw [div_le_one hZ]
      unfold Zw
      refine sum_le_sum fun J _ => ?_
      have hw := prod_nonneg fun v (_ : v ∈ J) => hc v
      dsimp only
      unfold occ; split_ifs <;> linarith
  have hx := presc_drift_exp_hcOcc_mem_Icc G hc S x
  have hz := presc_drift_exp_hcOcc_mem_Icc G hc S z
  have h2 : 0 ≤ hcOcc G c S x * hcOcc G c S z ∧ hcOcc G c S x * hcOcc G c S z ≤ 1 :=
    ⟨mul_nonneg hx.1 hz.1, by nlinarith⟩
  unfold hcCov
  change |hcE G c S (fun J => occ x J * occ z J) - hcOcc G c S x * hcOcc G c S z| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem presc_drift_exp_hcCov_of_notMem {c : V → ℝ} (S : Finset V) (x z : V)
    (hz : z ∉ S) : hcCov G c S (occ x) (occ z) = 0 := by
  unfold hcCov
  have h1 : hcE G c S (fun J => occ x J * occ z J) = 0 := by
    unfold hcE
    rw [sum_eq_zero fun J hJ => ?_, zero_div]
    have hzJ : z ∉ J := fun h => hz ((mem_indepSets.mp hJ).1 h)
    simp [occ, hzJ]
  have h2 : hcE G c S (occ z) = 0 := hcOcc_of_notMem c hz
  rw [h1, h2, mul_zero, sub_zero]

private theorem presc_drift_exp_hcOcc_pos_iff {c : V → ℝ} (hc : ∀ v, 0 < c v) (S : Finset V)
    (z : V) : 0 < hcOcc G c S z ↔ z ∈ S := by
  constructor
  · intro hpos
    by_contra hz
    rw [hcOcc_of_notMem c hz] at hpos
    exact lt_irrefl 0 hpos
  · intro hz
    have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
    rw [hcOcc_eq hc0 hz]
    have hZ1 := Zw_pos (G := G) hc0 (delN G S z)
    have hZ2 := Zw_pos (G := G) hc0 S
    have hcz := hc z
    positivity

private theorem presc_drift_exp_actK_bounds (hbT : ∀ x ∈ T, 0 < b x) :
    ∃ pmin : ℝ, 0 < pmin ∧ pmin ≤ 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, gridT ε k ≤ 1 →
        (∀ v, 0 < (presM G T b ε).actK k v) ∧
        ∀ (S : Finset V) (z : V), z ∈ S → pmin ≤ hcOcc G ((presM G T b ε).actK k) S z := by
  obtain ⟨a0, ha0, ha0_le⟩ := rd_amin (T := T) hbT
  set amin := min a0 1
  set amax : ℝ := 1 + ∑ v : V, rdA T b v
  set pmin := amin * Real.exp (-1) / ((1 + amax) ^ (Fintype.card V + 1) + amax)
  have hamin0 : 0 < amin := lt_min ha0 one_pos
  have hamin1 : amin ≤ 1 := min_le_right _ _
  have hrd_nn : ∀ v, 0 ≤ rdA T b v := fun v => by
    unfold rdA; split_ifs with h
    · exact (hbT v h).le
    · norm_num
  have hamax1 : 1 ≤ amax := by
    have : 0 ≤ ∑ v : V, rdA T b v := sum_nonneg fun v _ => hrd_nn v
    linarith
  have hden : 0 < (1 + amax) ^ (Fintype.card V + 1) + amax := by positivity
  have hpmin0 : 0 < pmin := div_pos (mul_pos hamin0 (Real.exp_pos _)) hden
  have hpmin1 : pmin ≤ 1 := by
    rw [div_le_one hden]
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpow1 : 1 ≤ (1 + amax) ^ (Fintype.card V + 1) := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨pmin, hpmin0, hpmin1, ?_⟩
  intro ε hε0 hεhalf k hgrid
  have hε1 : ε < 1 := by linarith
  have hpow_eq : (1 - ε) ^ k = Real.exp (-(gridT ε k)) := one_sub_pow_eq_exp_gridT hε1 k
  have hpow_lb : Real.exp (-1) ≤ (1 - ε) ^ k := by
    rw [hpow_eq]; exact Real.exp_le_exp.mpr (by linarith)
  have hpow_ub : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hact : ∀ v, amin * Real.exp (-1) ≤ (presM G T b ε).actK k v ∧
      (presM G T b ε).actK k v ≤ amax ∧ 0 < (presM G T b ε).actK k v := by
    intro v
    have hv_lo : amin ≤ rdA T b v := (min_le_left _ _).trans (ha0_le v)
    have hv_hi : rdA T b v ≤ amax := by
      have := single_le_sum (fun u _ => hrd_nn u) (mem_univ v)
      linarith
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hlb : amin * Real.exp (-1) ≤ (presM G T b ε).actK k v := by
      unfold ClockData.actK
      change amin * Real.exp (-1) ≤ if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v
      split_ifs
      · exact mul_le_mul hv_lo hpow_lb (Real.exp_pos _).le (by linarith)
      · nlinarith
    have hub : (presM G T b ε).actK k v ≤ amax := by
      unfold ClockData.actK
      change (if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v) ≤ amax
      split_ifs
      · exact (mul_le_of_le_one_right (hrd_nn v) hpow_ub).trans hv_hi
      · exact hv_hi
    exact ⟨hlb, hub, lt_of_lt_of_le (mul_pos hamin0 (Real.exp_pos _)) hlb⟩
  refine ⟨fun v => (hact v).2.2, fun S z hz => ?_⟩
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V + 1 := fun v =>
    (G.degree_lt_card_verts v).le.trans (Nat.le_succ _)
  have hlow := rd_occ_lower G hdeg (fun v => (hact v).2.2.le) (fun v => (hact v).2.1) hz
  exact (div_le_div_of_nonneg_right (hact z).1 hden.le).trans hlow

private theorem presc_drift_exp_presK_subset_avail (M : ClockData V) (L : PresList V) (n : ℕ)
    (A : Finset V) : presK M L n A ⊆ M.avail A := by
  unfold presK
  cases L.u n with
  | none => exact Subset.rfl
  | some y => exact erase_subset y _

private theorem presc_drift_exp_presK_union_subset (M : ClockData V) (L : PresList V) (n : ℕ)
    (A N : Finset V) : presK M L n (A ∪ N) ⊆ presK M L n A := by
  have hav : M.avail (A ∪ N) ⊆ M.avail A := by
    intro u hu
    rw [ClockData.mem_avail] at hu ⊢
    exact ⟨hu.1, fun h => hu.2.1 (mem_union_left N h),
      fun v hv => hu.2.2 v (mem_union_left N hv)⟩
  unfold presK
  cases L.u n with
  | none => exact hav
  | some y => exact erase_subset_erase y hav

private theorem presc_drift_exp_presK_union_singleton (M : ClockData V) (L : PresList V) (n : ℕ)
    (A : Finset V) (z : V) :
    presK M L n (A ∪ {z}) = delN M.G (presK M L n A) z := by
  have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
  rw [hAz]
  unfold presK
  rw [ClockData.avail_insert]
  cases L.u n with
  | none => rfl
  | some y =>
    ext u
    simp only [delN, mem_erase, mem_filter]
    tauto

private theorem presc_drift_exp_postMean_eq_presP {M : ClockData V} (hM : M.Valid)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {z : V} (hzA : z ∉ A) :
    M.postMean A k z = presP M A k z := by
  unfold ClockData.postMean presP
  rw [SCGen.occf_eq_hcOcc, ClockData.postE_eq_hcE hM hA k]
  unfold hcOcc
  congr 1; funext J; unfold occ; simp [mem_union, hzA]

private theorem presc_drift_exp_presY_split (d : ℕ) (M : ClockData V) (L : PresList V)
    (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hr : r ∈ M.recs k) :
    ∃ Yin : ℝ,
      presY d M L kt r =
        Yin * ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (annSet r) k) ^ L.ex n ∧
      ∀ N : Finset V, presY d M L kt (N :: r) =
        Yin * ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (annSet r ∪ N) (k + 1)) ^ L.ex n := by
  have hlen : r.length = k := ClockData.length_of_mem_recs hr
  refine ⟨∏ n ∈ (range L.N).filter (fun n => ¬ k < kt n),
      ((d : ℝ) * presOcc M L n (annSet (recPre r (min k (kt n)))) (min k (kt n))) ^ L.ex n, ?_, ?_⟩
  · unfold presY presAct
    rw [← prod_filter_mul_prod_filter_not (range L.N) (fun n => k < kt n), mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl fun n _ => by rw [hlen])
      (prod_congr rfl fun n hn => ?_)
    have hk : k < kt n := (mem_filter.mp hn).2
    have hmin : min r.length (kt n) = k := by rw [hlen]; exact min_eq_left hk.le
    have hpre : recPre r k = r := by unfold recPre; rw [hlen, Nat.sub_self, List.drop_zero]
    rw [hmin, hpre]
  · intro N
    unfold presY presAct
    rw [← prod_filter_mul_prod_filter_not (range L.N) (fun n => k < kt n), mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl fun n hn => ?_) (prod_congr rfl fun n hn => ?_)
    · have hk : kt n ≤ k := not_lt.mp (mem_filter.mp hn).2
      have hlen' : (N :: r).length = k + 1 := by simp [hlen]
      have hmin1 : min (N :: r).length (kt n) = kt n := by rw [hlen']; exact min_eq_right (by omega)
      have hmin2 : min k (kt n) = kt n := min_eq_right hk
      have hpre : recPre (N :: r) (kt n) = recPre r (kt n) := by
        unfold recPre
        rw [hlen', hlen, show k + 1 - kt n = (k - kt n) + 1 by omega, List.drop_succ_cons]
      rw [hmin1, hmin2, hpre]
    · have hk : k < kt n := (mem_filter.mp hn).2
      have hlen' : (N :: r).length = k + 1 := by simp [hlen]
      have hmin : min (N :: r).length (kt n) = k + 1 := by rw [hlen']; exact min_eq_left hk
      have hpre : recPre (N :: r) (k + 1) = N :: r := by
        unfold recPre; rw [hlen', Nat.sub_self, List.drop_zero]
      rw [hmin, hpre]; rfl

private theorem presc_drift_exp_presY_nonneg (d : ℕ) {M : ClockData V} (hM : M.Valid)
    (L : PresList V) (kt : ℕ → ℕ) (r : List (Finset V)) : 0 ≤ presY d M L kt r := by
  unfold presY
  refine prod_nonneg fun n _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg d) ?_) _
  unfold presOcc
  rw [SCGen.occf_eq_hcOcc]
  exact (presc_drift_exp_hcOcc_mem_Icc M.G (ClockData.actK_nonneg hM _) _ _).1

private theorem presc_drift_exp_presY_zero_case {d : ℕ} (hd : 2 ≤ d) (hbT : ∀ x ∈ T, 0 < b x)
    {L : PresList V} (hLex : ∀ n < L.N, 1 ≤ L.ex n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hr : r ∈ (presM G T b ε).recs k)
    (hY0 : presY d (presM G T b ε) L kt r = 0) (N : Finset V) :
    presY d (presM G T b ε) L kt (N :: r) = 0 := by
  set M := presM G T b ε
  obtain ⟨Yin, hYr, hYnr⟩ := presc_drift_exp_presY_split d M L kt hr
  rw [hYr] at hY0
  rw [hYnr N]
  rcases mul_eq_zero.mp hY0 with hYin | hAct
  · rw [hYin, zero_mul]
  · obtain ⟨n, hn, hfac⟩ := prod_eq_zero_iff.mp hAct
    have hnN : n < L.N := mem_range.mp (mem_filter.mp hn).1
    have hex : L.ex n ≠ 0 := Nat.pos_iff_ne_zero.mp (hLex n hnN)
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hmul0 : (d : ℝ) * presOcc M L n (annSet r) k = 0 := eq_zero_of_pow_eq_zero hfac
    have hocc0 : presOcc M L n (annSet r) k = 0 := (mul_eq_zero.mp hmul0).resolve_left hd0
    have hact_pos : ∀ v, 0 < M.actK k v := fun v => by
      unfold ClockData.actK
      change 0 < if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v
      have h1ε : 0 < 1 - ε := by linarith
      split_ifs with hv
      · exact mul_pos (by unfold rdA; simp [hv, hbT v hv]) (pow_pos h1ε k)
      · unfold rdA; simp [hv]
    have hnotmem : L.x n ∉ presK M L n (annSet r) := by
      intro hmem
      have hpos : 0 < presOcc M L n (annSet r) k := by
        unfold presOcc; rw [SCGen.occf_eq_hcOcc]
        exact (presc_drift_exp_hcOcc_pos_iff G hact_pos _ _).mpr hmem
      linarith
    have hnotmem' : L.x n ∉ presK M L n (annSet r ∪ N) := fun h =>
      hnotmem (presc_drift_exp_presK_union_subset M L n (annSet r) N h)
    have hocc0' : presOcc M L n (annSet r ∪ N) (k + 1) = 0 := by
      unfold presOcc; exact SCGen.occf_of_notMem _ hnotmem'
    have hprod0 : ∏ m ∈ presAct L kt k,
        ((d : ℝ) * presOcc M L m (annSet r ∪ N) (k + 1)) ^ L.ex m = 0 :=
      prod_eq_zero hn (by rw [hocc0', mul_zero, zero_pow hex])
    rw [hprod0, mul_zero]

private theorem presc_drift_exp_presY_ratio {d : ℕ} (hbT : ∀ x ∈ T, 0 < b x)
    {L : PresList V} (hLex : ∀ n < L.N, 1 ≤ L.ex n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hr : r ∈ (presM G T b ε).recs k)
    (hYne : presY d (presM G T b ε) L kt r ≠ 0) :
    (∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n (annSet r) ∧
      0 < presOcc (presM G T b ε) L n (annSet r) k) ∧
    ∀ N : Finset V, presY d (presM G T b ε) L kt (N :: r) =
      presY d (presM G T b ε) L kt r * presRatio (presM G T b ε) L kt (annSet r) k N := by
  set M := presM G T b ε
  have hM := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  obtain ⟨Yin, hYr, hYnr⟩ := presc_drift_exp_presY_split d M L kt hr
  rw [hYr] at hYne
  have hAct_ne : ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (annSet r) k) ^ L.ex n ≠ 0 :=
    right_ne_zero_of_mul hYne
  have hmem_pos : ∀ n ∈ presAct L kt k,
      L.x n ∈ presK M L n (annSet r) ∧ 0 < presOcc M L n (annSet r) k := by
    intro n hn
    have hnN : n < L.N := mem_range.mp (mem_filter.mp hn).1
    have hex : L.ex n ≠ 0 := Nat.pos_iff_ne_zero.mp (hLex n hnN)
    have hfac_ne : ((d : ℝ) * presOcc M L n (annSet r) k) ^ L.ex n ≠ 0 := by
      intro h0; exact hAct_ne (prod_eq_zero hn h0)
    have hocc_ne : presOcc M L n (annSet r) k ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_pow hex] at hfac_ne
      exact hfac_ne rfl
    have hocc_nn : 0 ≤ presOcc M L n (annSet r) k := by
      unfold presOcc; rw [SCGen.occf_eq_hcOcc]
      exact (presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM k) _ _).1
    have hocc_pos : 0 < presOcc M L n (annSet r) k := lt_of_le_of_ne hocc_nn (Ne.symm hocc_ne)
    have hmem : L.x n ∈ presK M L n (annSet r) := by
      by_contra hnm
      have h0 : presOcc M L n (annSet r) k = 0 := SCGen.occf_of_notMem _ hnm
      linarith
    exact ⟨hmem, hocc_pos⟩
  refine ⟨hmem_pos, fun N => ?_⟩
  rw [hYr, hYnr N, presRatio, mul_assoc, ← prod_mul_distrib]
  refine congrArg (Yin * ·) (prod_congr rfl fun n hn => ?_)
  have hocc_ne : presOcc M L n (annSet r) k ≠ 0 := (hmem_pos n hn).2.ne'
  rw [← mul_pow]
  refine congrArg (· ^ L.ex n) ?_
  rw [mul_assoc, mul_div_cancel₀ _ hocc_ne]

private theorem presc_drift_exp_presRatio_bounds {L : PresList V} {pmin : ℝ} (hpmin0 : 0 < pmin)
    (hpmin1 : pmin ≤ 1) {ε : ℝ} (hM : (presM G T b ε).Valid) (kt : ℕ → ℕ) {k : ℕ} {A : Finset V}
    (hocc_lb : ∀ n ∈ presAct L kt k, pmin ≤ presOcc (presM G T b ε) L n A k) (N : Finset V) :
    0 ≤ presRatio (presM G T b ε) L kt A k N ∧
      presRatio (presM G T b ε) L kt A k N ≤ (pmin⁻¹) ^ (∑ n ∈ range L.N, L.ex n) := by
  set M := presM G T b ε
  have hMr1 : 1 ≤ pmin⁻¹ := (one_le_inv₀ hpmin0).mpr hpmin1
  have hfac : ∀ n ∈ presAct L kt k,
      0 ≤ presOcc M L n (A ∪ N) (k + 1) / presOcc M L n A k ∧
      presOcc M L n (A ∪ N) (k + 1) / presOcc M L n A k ≤ pmin⁻¹ := by
    intro n hn
    have h1 : 0 ≤ presOcc M L n (A ∪ N) (k + 1) ∧ presOcc M L n (A ∪ N) (k + 1) ≤ 1 := by
      unfold presOcc; rw [SCGen.occf_eq_hcOcc]
      exact presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM (k + 1)) _ _
    have hpos : 0 < presOcc M L n A k := lt_of_lt_of_le hpmin0 (hocc_lb n hn)
    refine ⟨div_nonneg h1.1 hpos.le, ?_⟩
    calc presOcc M L n (A ∪ N) (k + 1) / presOcc M L n A k
        ≤ 1 / pmin := div_le_div₀ zero_le_one h1.2 hpmin0 (hocc_lb n hn)
      _ = pmin⁻¹ := one_div pmin
  have hex_sum : ∑ n ∈ presAct L kt k, L.ex n ≤ ∑ n ∈ range L.N, L.ex n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  refine ⟨prod_nonneg fun n hn => pow_nonneg (hfac n hn).1 _, ?_⟩
  unfold presRatio
  calc ∏ n ∈ presAct L kt k, (presOcc M L n (A ∪ N) (k + 1) / presOcc M L n A k) ^ L.ex n
      ≤ ∏ n ∈ presAct L kt k, (pmin⁻¹) ^ L.ex n :=
        prod_le_prod₀ (fun n hn => pow_nonneg (hfac n hn).1 _)
          (fun n hn => pow_le_pow_left₀ (hfac n hn).1 (hfac n hn).2 _)
    _ = (pmin⁻¹) ^ (∑ n ∈ presAct L kt k, L.ex n) := prod_pow_eq_pow_sum _ _ _
    _ ≤ (pmin⁻¹) ^ (∑ n ∈ range L.N, L.ex n) := pow_le_pow_right₀ hMr1 hex_sum

/-! ## §3. Drift identity and exact single-announcement conditioning -/

private theorem presc_drift_exp_presDrift_eq (hbT : ∀ x ∈ T, 0 < b x) (L : PresList V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (kt : ℕ → ℕ) {k : ℕ} {A : Finset V}
    (hA : A ∈ indepSets G T) (hact_mem : ∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A) :
    presDrift (presM G T b ε) L kt none A k =
      (∑ z ∈ (presM G T b ε).avail A,
        presP (presM G T b ε) A k z * presJ (presM G T b ε) L kt none A k z) -
      (presM G T b ε).unannOcc A k -
      ∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
        (∑ z ∈ T, hcCov G ((presM G T b ε).actK k) (presK (presM G T b ε) L n A)
          (occ (L.x n)) (occ z) / presOcc (presM G T b ε) L n A k) := by
  set M := presM G T b ε
  have hMG : M.G = G := rfl
  have hM := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hact_pos : ∀ v, 0 < M.actK k v := fun v => by
    unfold ClockData.actK
    change 0 < if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v
    have h1ε : 0 < 1 - ε := by linarith
    split_ifs with hv
    · exact mul_pos (by unfold rdA; simp [hv, hbT v hv]) (pow_pos h1ε k)
    · unfold rdA; simp [hv]
  have hterm_zero : ∀ z : V, z ∉ M.avail A → presTerm M L kt none A k z = 0 := by
    intro z hz
    have hp0 : presP M A k z = 0 := SCGen.occf_of_notMem _ hz
    have hu0 : ∀ n, presUR M L none n A k z = 0 := fun n => by
      have hzk : z ∉ presK M L n A := fun h => hz (presc_drift_exp_presK_subset_avail M L n A h)
      simp [presUR, presU, hzk]
    unfold presTerm
    simp [hp0, hu0]
  have hsum_avail : presDrift M L kt none A k =
      ∑ z ∈ M.avail A, presTerm M L kt none A k z := by
    unfold presDrift
    symm
    exact sum_subset (subset_univ _) fun z _ hz => hterm_zero z hz
  have hterm_alg : ∀ z : V, presTerm M L kt none A k z =
      presP M A k z * presJ M L kt none A k z - presP M A k z -
        ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presPv M L n A k z * presU M L n A k z := by
    intro z
    unfold presTerm presUR
    have e1 : ∑ n ∈ presAct L kt k,
        (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) * presU M L n A k z =
        presP M A k z * (∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presU M L n A k z) -
          ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presPv M L n A k z * presU M L n A k z := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => by ring
    rw [e1]; ring
  rw [hsum_avail, sum_congr rfl fun z _ => hterm_alg z, sum_sub_distrib, sum_sub_distrib]
  have hP_eq : ∑ z ∈ M.avail A, presP M A k z = M.unannOcc A k := by
    rw [ClockData.unannOcc_eq hM hA k]
    have havT : M.avail A ⊆ M.B := fun u hu => (ClockData.mem_avail.mp hu).1
    calc ∑ z ∈ M.avail A, presP M A k z
        = ∑ z ∈ M.avail A, hcOcc G (M.actK k) (M.avail A) z :=
          sum_congr rfl fun z _ => SCGen.occf_eq_hcOcc _ _ _
      _ = ∑ z ∈ M.B, hcOcc G (M.actK k) (M.avail A) z :=
          sum_subset havT fun z _ hz => hcOcc_of_notMem _ hz
  have hU_eq : ∑ z ∈ M.avail A, ∑ n ∈ presAct L kt k,
        (L.ex n : ℝ) * presPv M L n A k z * presU M L n A k z =
      ∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
        (∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) /
          presOcc M L n A k) := by
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hmul : ∀ z, (L.ex n : ℝ) * presPv M L n A k z * presU M L n A k z =
        (L.ex n : ℝ) * (presPv M L n A k z * presU M L n A k z) := fun z => by ring
    rw [sum_congr rfl fun z _ => hmul z, ← mul_sum]
    congr 1
    have hK_av : presK M L n A ⊆ M.avail A := presc_drift_exp_presK_subset_avail M L n A
    have hK_T : presK M L n A ⊆ T := hK_av.trans (fun u hu => (ClockData.mem_avail.mp hu).1)
    have h1 : ∑ z ∈ M.avail A, presPv M L n A k z * presU M L n A k z =
        ∑ z ∈ presK M L n A, presPv M L n A k z * presU M L n A k z := by
      symm
      exact sum_subset hK_av fun z _ hz => by simp [presU, hz]
    have h2 : ∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) /
          presOcc M L n A k =
        ∑ z ∈ presK M L n A, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) /
          presOcc M L n A k := by
      symm
      exact sum_subset hK_T fun z _ hz => by rw [presc_drift_exp_hcCov_of_notMem G _ _ _ hz, zero_div]
    rw [h1, h2]
    refine sum_congr rfl fun z hz => ?_
    have hpv_pos : 0 < presPv M L n A k z := by
      unfold presPv; rw [SCGen.occf_eq_hcOcc]
      exact (presc_drift_exp_hcOcc_pos_iff G hact_pos _ _).mpr hz
    have hpv_ne : presPv M L n A k z ≠ 0 := hpv_pos.ne'
    have hocc_pos : 0 < presOcc M L n A k := by
      unfold presOcc; rw [SCGen.occf_eq_hcOcc]
      exact (presc_drift_exp_hcOcc_pos_iff G hact_pos _ _).mpr (hact_mem n hn)
    have hocc_ne : presOcc M L n A k ≠ 0 := hocc_pos.ne'
    unfold presU
    rw [if_pos hz, SCGen.covf_eq_hcCov]
    change presPv M L n A k z *
        (hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) /
          (presOcc M L n A k * presPv M L n A k z)) =
      hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) / presOcc M L n A k
    field_simp
  rw [hP_eq, hU_eq]

/-- Exact single-announcement ratio at step `k` (before the discount):
`presOcc(A ∪ {z}, k) / presOcc(A, k) = 1 + presU(z)` when `z` does not kill pivot `n`. -/
private theorem presc_drift_exp_single_pin_eq (hbT : ∀ x ∈ T, 0 < b x) {L : PresList V}
    (hL : ∀ n < L.N, L.x n ∈ T ∧ 1 ≤ L.ex n ∧ ∀ y, L.u n = some y → G.Adj y (L.x n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {k n : ℕ} (hn : n < L.N) {A : Finset V} {z : V}
    (hz : z ∈ (presM G T b ε).avail A) (hxK : L.x n ∈ presK (presM G T b ε) L n A)
    (hnkill : ¬ (restr G T).edist (L.x n) z ≤ 1) :
    presOcc (presM G T b ε) L n (A ∪ {z}) k / presOcc (presM G T b ε) L n A k =
      1 + presU (presM G T b ε) L n A k z := by
  set M := presM G T b ε
  have hM := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hzT : z ∈ T := (ClockData.mem_avail.mp hz).1
  have hxT : L.x n ∈ T := (hL n hn).1
  have hnot_adj_eq : ¬ G.Adj (L.x n) z ∧ L.x n ≠ z := by
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq, not_or] at hnkill
    refine ⟨fun hadj => hnkill.1 ⟨hadj, hxT, hzT⟩, hnkill.2⟩
  have hzK : z ∈ presK M L n A := by
    unfold presK
    cases hu : L.u n with
    | none => exact hz
    | some y =>
      refine mem_erase.mpr ⟨?_, hz⟩
      intro hzy
      subst hzy
      exact hnot_adj_eq.1 ((hL n hn).2.2 z hu).symm
  have hact_pos : ∀ v, 0 < M.actK k v := fun v => by
    unfold ClockData.actK
    change 0 < if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v
    have h1ε : 0 < 1 - ε := by linarith
    split_ifs with hv
    · exact mul_pos (by unfold rdA; simp [hv, hbT v hv]) (pow_pos h1ε k)
    · unfold rdA; simp [hv]
  have hocc_pos : 0 < presOcc M L n A k := by
    unfold presOcc; rw [SCGen.occf_eq_hcOcc]
    exact (presc_drift_exp_hcOcc_pos_iff G hact_pos _ _).mpr hxK
  have hpv_pos : 0 < presPv M L n A k z := by
    unfold presPv; rw [SCGen.occf_eq_hcOcc]
    exact (presc_drift_exp_hcOcc_pos_iff G hact_pos _ _).mpr hzK
  have hpin := hcE_occ_mul (G := G) (ClockData.actK_nonneg hM k) hzK (occ (L.x n))
  have hocc_ins : (fun J => occ (L.x n) (insert z J)) = occ (L.x n) := by
    funext J; unfold occ; simp [mem_insert, hnot_adj_eq.2]
  rw [hocc_ins] at hpin
  have hcomm : (fun J => occ (L.x n) J * occ z J) = (fun J => occ z J * occ (L.x n) J) := by
    funext J; ring
  have hdel : delN G (presK M L n A) z = presK M L n (A ∪ {z}) :=
    (presc_drift_exp_presK_union_singleton M L n A z).symm
  have hcov : SCGen.covf M.G (M.actK k) (presK M L n A) (L.x n) z =
      presPv M L n A k z * presOcc M L n (A ∪ {z}) k -
        presOcc M L n A k * presPv M L n A k z := by
    change SCGen.covf G (M.actK k) (presK M L n A) (L.x n) z = _
    rw [SCGen.covf_eq_hcCov]
    unfold hcCov
    rw [hcomm, hpin]
    change hcOcc G (M.actK k) (presK M L n A) z *
        hcOcc G (M.actK k) (delN G (presK M L n A) z) (L.x n) -
        hcOcc G (M.actK k) (presK M L n A) (L.x n) *
        hcOcc G (M.actK k) (presK M L n A) z = _
    rw [hdel]
    unfold presOcc presPv
    rw [SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc]
    rfl
  unfold presU
  rw [if_pos hzK, hcov]
  have h1 : presOcc M L n A k ≠ 0 := hocc_pos.ne'
  have h2 : presPv M L n A k z ≠ 0 := hpv_pos.ne'
  field_simp
  ring

/-- Killing single announcement sets the ratio product to `0` (`presJ = 0`). -/
private theorem presc_drift_exp_single_kill {L : PresList V}
    (hL : ∀ n < L.N, L.x n ∈ T ∧ 1 ≤ L.ex n ∧ ∀ y, L.u n = some y → G.Adj y (L.x n))
    (ε : ℝ) (kt : ℕ → ℕ) (k : ℕ) {A : Finset V} {z : V}
    (hkill : ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1) :
    presRatio (presM G T b ε) L kt A k {z} = 0 := by
  set M := presM G T b ε
  obtain ⟨n, hn, hed⟩ := hkill
  have hnN : n < L.N := mem_range.mp (mem_filter.mp hn).1
  have hnotmem : L.x n ∉ presK M L n (A ∪ {z}) := by
    intro hmem
    have hav := presc_drift_exp_presK_subset_avail M L n (A ∪ {z}) hmem
    rw [ClockData.mem_avail] at hav
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
    rcases hed with hadj | heq
    · exact hav.2.2 z (mem_union_right A (mem_singleton_self z)) hadj.1.symm
    · exact hav.2.1 (mem_union_right A (mem_singleton.mpr heq))
  have hocc0 : presOcc M L n (A ∪ {z}) (k + 1) = 0 := SCGen.occf_of_notMem _ hnotmem
  have hex : L.ex n ≠ 0 := Nat.pos_iff_ne_zero.mp (hL n hnN).2.1
  unfold presRatio
  exact prod_eq_zero hn (by rw [hocc0, zero_div, zero_pow hex])

/-! ## §4. Modular bounds: coarse regime and the three fine pieces -/

/-- Coarse regime (`2 |T| ε > 1`): bounded ratio and bounded drift yield `O(ε^2)`. -/
private theorem presc_drift_exp_coarse (hbT : ∀ x ∈ T, 0 < b x) (L : PresList V)
    {pmin : ℝ} (hpmin0 : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (hact_occ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, gridT ε k ≤ 1 →
      (∀ v, 0 < (presM G T b ε).actK k v) ∧
      ∀ (S : Finset V) (z : V), z ∈ S → pmin ≤ hcOcc G ((presM G T b ε).actK k) S z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ¬ 2 * (T.card : ℝ) * ε ≤ 1 →
      ∀ (kt : ℕ → ℕ) (k : ℕ), gridT ε k ≤ 1 → ∀ {A : Finset V}, A ∈ indepSets G T →
        (∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A) →
        |∑ N ∈ T.powerset, (presM G T b ε).transProb A k N *
              presRatio (presM G T b ε) L kt A k N -
            (1 + ε * presDrift (presM G T b ε) L kt none A k)| ≤ K * ε ^ 2 := by
  let Mr : ℝ := pmin⁻¹
  let E : ℕ := ∑ n ∈ range L.N, L.ex n
  let Cdrift : ℝ := (Fintype.card V : ℝ) * ((1 + Mr ^ 2) ^ E + 1 + 2 * (E : ℝ) * Mr ^ 2)
  let Ccoarse : ℝ := Mr ^ E + 1 + Cdrift
  have hMr0 : 0 ≤ Mr := inv_nonneg.mpr hpmin0.le
  have hCdrift0 : 0 ≤ Cdrift :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (pow_nonneg (add_nonneg zero_le_one (sq_nonneg Mr)) E) zero_le_one)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg E)) (sq_nonneg Mr)))
  have hCcoarse0 : 0 ≤ Ccoarse := add_nonneg (add_nonneg (pow_nonneg hMr0 E) zero_le_one) hCdrift0
  refine ⟨4 * (T.card : ℝ) ^ 2 * Ccoarse,
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCcoarse0, ?_⟩
  intro ε hε0 hεhalf hεn kt k hgrid A hA hmem
  push Not at hεn
  set M := presM G T b ε
  have hM : M.Valid := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hact_k := hact_occ hε0 hεhalf k hgrid
  have hocc_lb : ∀ n ∈ presAct L kt k, pmin ≤ presOcc M L n A k := fun n hn => by
    unfold presOcc; rw [SCGen.occf_eq_hcOcc]; exact hact_k.2 _ _ (hmem n hn)
  have hex_sum : ∑ n ∈ presAct L kt k, L.ex n ≤ E :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have hR_bd := presc_drift_exp_presRatio_bounds G T b hpmin0 hpmin1 hM kt hocc_lb
  have hsumR : |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N| ≤ Mr ^ E := by
    have hnn : 0 ≤ ∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N :=
      sum_nonneg fun N _ => mul_nonneg (ClockData.transProb_nonneg hM A k N) (hR_bd N).1
    rw [abs_of_nonneg hnn]
    calc ∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N
        ≤ ∑ N ∈ T.powerset, M.transProb A k N * Mr ^ E :=
          sum_le_sum fun N _ => mul_le_mul_of_nonneg_left (hR_bd N).2
            (ClockData.transProb_nonneg hM A k N)
      _ = (∑ N ∈ M.B.powerset, M.transProb A k N) * Mr ^ E := (sum_mul _ _ _).symm
      _ = Mr ^ E := by rw [ClockData.sum_transProb hM hA k, one_mul]
  have hU_bd : ∀ n ∈ presAct L kt k, ∀ z : V, |presU M L n A k z| ≤ Mr ^ 2 := by
    intro n hn z
    unfold presU
    split_ifs with hzK
    · have hcov := presc_drift_exp_abs_hcCov_le_one G (ClockData.actK_nonneg hM k)
        (presK M L n A) (L.x n) z
      rw [← SCGen.covf_eq_hcCov] at hcov
      have hpv_lb : pmin ≤ presPv M L n A k z := by
        unfold presPv; rw [SCGen.occf_eq_hcOcc]; exact hact_k.2 _ _ hzK
      have hden_lb : pmin ^ 2 ≤ presOcc M L n A k * presPv M L n A k z := by
        rw [sq]; exact mul_le_mul (hocc_lb n hn) hpv_lb hpmin0.le (le_trans hpmin0.le (hocc_lb n hn))
      have hden_pos : 0 < presOcc M L n A k * presPv M L n A k z :=
        lt_of_lt_of_le (sq_pos_of_pos hpmin0) hden_lb
      rw [abs_div, abs_of_pos hden_pos]
      change |SCGen.covf G (M.actK k) (presK M L n A) (L.x n) z| /
        (presOcc M L n A k * presPv M L n A k z) ≤ Mr ^ 2
      calc |SCGen.covf G (M.actK k) (presK M L n A) (L.x n) z| /
            (presOcc M L n A k * presPv M L n A k z)
          ≤ 1 / pmin ^ 2 := div_le_div₀ zero_le_one hcov (sq_pos_of_pos hpmin0) hden_lb
        _ = Mr ^ 2 := by rw [one_div, inv_pow]
    · rw [abs_zero]; exact sq_nonneg Mr
  have hdrift_bd : |presDrift M L kt none A k| ≤ Cdrift := by
    unfold presDrift
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z : V, |presTerm M L kt none A k z|
        ≤ ∑ _z : V, ((1 + Mr ^ 2) ^ E + 1 + 2 * (E : ℝ) * Mr ^ 2) := by
          refine sum_le_sum fun z _ => ?_
          have hp : 0 ≤ presP M A k z ∧ presP M A k z ≤ 1 := by
            unfold presP; rw [SCGen.occf_eq_hcOcc]
            exact presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM k) _ _
          have hJ : |presJ M L kt none A k z| ≤ (1 + Mr ^ 2) ^ E := by
            unfold presJ presUR
            split_ifs
            · rw [abs_zero]; exact pow_nonneg (add_nonneg zero_le_one (sq_nonneg Mr)) E
            · rw [abs_prod]
              calc ∏ n ∈ presAct L kt k, |(1 + presU M L n A k z) ^ L.ex n|
                  ≤ ∏ n ∈ presAct L kt k, (1 + Mr ^ 2) ^ L.ex n := by
                    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun n hn => ?_
                    rw [abs_pow]
                    have h1u : |1 + presU M L n A k z| ≤ 1 + Mr ^ 2 :=
                      (abs_add_le 1 _).trans (by rw [abs_one]; linarith [hU_bd n hn z])
                    exact pow_le_pow_left₀ (abs_nonneg _) h1u _
                _ = (1 + Mr ^ 2) ^ (∑ n ∈ presAct L kt k, L.ex n) :=
                    prod_pow_eq_pow_sum _ _ _
                _ ≤ (1 + Mr ^ 2) ^ E :=
                    pow_le_pow_right₀ (by linarith [sq_nonneg Mr]) hex_sum
          have hsumU : |∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presU M L n A k z| ≤
              (E : ℝ) * Mr ^ 2 := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ n ∈ presAct L kt k, |(L.ex n : ℝ) * presU M L n A k z|
                ≤ ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * Mr ^ 2 := by
                  refine sum_le_sum fun n hn => ?_
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hU_bd n hn z) (Nat.cast_nonneg _)
              _ = ((∑ n ∈ presAct L kt k, L.ex n : ℕ) : ℝ) * Mr ^ 2 := by
                  rw [← sum_mul, Nat.cast_sum]
              _ ≤ (E : ℝ) * Mr ^ 2 :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hex_sum) (sq_nonneg Mr)
          have hsumDiff : |∑ n ∈ presAct L kt k,
              (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) * presU M L n A k z| ≤
              (E : ℝ) * Mr ^ 2 := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ n ∈ presAct L kt k,
                  |(L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) * presU M L n A k z|
                ≤ ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * Mr ^ 2 := by
                  refine sum_le_sum fun n hn => ?_
                  have hpv : 0 ≤ presPv M L n A k z ∧ presPv M L n A k z ≤ 1 := by
                    unfold presPv; rw [SCGen.occf_eq_hcOcc]
                    exact presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM k) _ _
                  have hdiff : |presP M A k z - presPv M L n A k z| ≤ 1 :=
                    abs_le.mpr ⟨by linarith, by linarith⟩
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                  have h1 : |presP M A k z - presPv M L n A k z| * |presU M L n A k z| ≤
                      1 * Mr ^ 2 :=
                    mul_le_mul hdiff (hU_bd n hn z) (abs_nonneg _) zero_le_one
                  calc (L.ex n : ℝ) * |presP M A k z - presPv M L n A k z| * |presU M L n A k z|
                      = (L.ex n : ℝ) * (|presP M A k z - presPv M L n A k z| *
                          |presU M L n A k z|) := by ring
                    _ ≤ (L.ex n : ℝ) * (1 * Mr ^ 2) :=
                        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
                    _ = (L.ex n : ℝ) * Mr ^ 2 := by ring
              _ = ((∑ n ∈ presAct L kt k, L.ex n : ℕ) : ℝ) * Mr ^ 2 := by
                  rw [← sum_mul, Nat.cast_sum]
              _ ≤ (E : ℝ) * Mr ^ 2 :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hex_sum) (sq_nonneg Mr)
          unfold presTerm presUR
          refine (abs_add_le _ _).trans ?_
          have ht1 : |presP M A k z * (presJ M L kt none A k z - 1 -
              ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presU M L n A k z)| ≤
              (1 + Mr ^ 2) ^ E + 1 + (E : ℝ) * Mr ^ 2 := by
            rw [abs_mul, abs_of_nonneg hp.1]
            have hin : |presJ M L kt none A k z - 1 -
                ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presU M L n A k z| ≤
                (1 + Mr ^ 2) ^ E + 1 + (E : ℝ) * Mr ^ 2 := by
              have hsub1 := abs_sub (presJ M L kt none A k z - 1)
                (∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presU M L n A k z)
              have hsub2 := abs_sub (presJ M L kt none A k z) 1
              rw [abs_one] at hsub2
              linarith
            calc presP M A k z * |_| ≤ 1 * ((1 + Mr ^ 2) ^ E + 1 + (E : ℝ) * Mr ^ 2) :=
                  mul_le_mul hp.2 hin (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          linarith
      _ = Cdrift := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hcoarse : |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
      (1 + ε * presDrift M L kt none A k)| ≤ Ccoarse := by
    have h1 := abs_sub (∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N)
      (1 + ε * presDrift M L kt none A k)
    have h2 := abs_add_le 1 (ε * presDrift M L kt none A k)
    rw [abs_one, abs_mul, abs_of_pos hε0] at h2
    have h3 : ε * |presDrift M L kt none A k| ≤ 1 * Cdrift :=
      mul_le_mul (by linarith) hdrift_bd (abs_nonneg _) zero_le_one
    linarith
  have hsq : 1 ≤ 4 * (T.card : ℝ) ^ 2 * ε ^ 2 := by
    have : 1 < (2 * (T.card : ℝ) * ε) ^ 2 := by nlinarith
    linarith
  calc |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
          (1 + ε * presDrift M L kt none A k)|
      ≤ Ccoarse := hcoarse
    _ = 1 * Ccoarse := (one_mul _).symm
    _ ≤ (4 * (T.card : ℝ) ^ 2 * ε ^ 2) * Ccoarse := mul_le_mul_of_nonneg_right hsq hCcoarse0
    _ = 4 * (T.card : ℝ) ^ 2 * Ccoarse * ε ^ 2 := by ring

/-- Fine regime Piece 1 (`N = ∅`): no-announcement weight times discount ratio expansion. -/
private theorem presc_drift_exp_piece1 (hbT : ∀ x ∈ T, 0 < b x) (L : PresList V)
    {pmin : ℝ} (hpmin0 : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (hact_occ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, gridT ε k ≤ 1 →
      (∀ v, 0 < (presM G T b ε).actK k v) ∧
      ∀ (S : Finset V) (z : V), z ∈ S → pmin ≤ hcOcc G ((presM G T b ε).actK k) S z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → 2 * (T.card : ℝ) * ε ≤ 1 →
      ∀ (kt : ℕ → ℕ) (k : ℕ), gridT ε k ≤ 1 → ∀ {A : Finset V}, A ∈ indepSets G T →
        (∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A) →
        |(presM G T b ε).transProb A k ∅ * presRatio (presM G T b ε) L kt A k ∅ -
          (1 - ε * (presM G T b ε).unannOcc A k -
            ε * ∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
              (∑ z ∈ T, hcCov G ((presM G T b ε).actK k) (presK (presM G T b ε) L n A)
                (occ (L.x n)) (occ z) / presOcc (presM G T b ε) L n A k))| ≤ K * ε ^ 2 := by
  let Mr : ℝ := pmin⁻¹
  let nT : ℝ := (T.card : ℝ)
  let nL : ℝ := (L.N : ℝ)
  let E : ℕ := ∑ n ∈ range L.N, L.ex n
  let Er : ℝ := (E : ℝ)
  let Bd : ℝ := nT * Mr
  let C1 : ℝ := 4 * nT ^ 2 * Mr
  have hMr0 : 0 ≤ Mr := inv_nonneg.mpr hpmin0.le
  have hnT0 : 0 ≤ nT := Nat.cast_nonneg _
  have hnL0 : 0 ≤ nL := Nat.cast_nonneg _
  have hEr0 : 0 ≤ Er := Nat.cast_nonneg _
  have hBd0 : 0 ≤ Bd := mul_nonneg hnT0 hMr0
  have hC1_0 : 0 ≤ C1 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg nT)) hMr0
  obtain ⟨CR0, hCR0_0, hprod_exp⟩ := presc_drift_exp_prod_pow_exp Bd C1 L.N E hBd0 hC1_0
  let G1 : ℝ := Er * Bd
  have hG1_0 : 0 ≤ G1 := mul_nonneg hEr0 hBd0
  let K : ℝ := nT ^ 2 * Mr ^ E + CR0 + nT * (nL * G1)
  have hK0 : 0 ≤ K :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg nT) (pow_nonneg hMr0 E)) hCR0_0)
      (mul_nonneg hnT0 (mul_nonneg hnL0 hG1_0))
  refine ⟨K, hK0, ?_⟩
  intro ε hε0 hεhalf hεn kt k hgrid A hA hmem
  set M := presM G T b ε
  have hM : M.Valid := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hact_k := hact_occ hε0 hεhalf k hgrid
  have hocc_lb : ∀ n ∈ presAct L kt k, pmin ≤ presOcc M L n A k := fun n hn => by
    unfold presOcc; rw [SCGen.occf_eq_hcOcc]; exact hact_k.2 _ _ (hmem n hn)
  have hex_le : ∀ n ∈ presAct L kt k, L.ex n ≤ E := fun n hn =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mp hn).1
  have hAct_card : (presAct L kt k).card ≤ L.N := by
    calc (presAct L kt k).card ≤ (range L.N).card := card_le_card (filter_subset _ _)
      _ = L.N := card_range L.N
  have hR_bd := presc_drift_exp_presRatio_bounds G T b hpmin0 hpmin1 hM kt hocc_lb ∅
  set P := M.unannOcc A k
  have hP_nn : 0 ≤ P := by
    unfold P ClockData.unannOcc
    exact sum_nonneg fun z _ => (ClockData.postMean_mem_Icc hM hA k z).1
  have hP_le : P ≤ nT := ClockData.unannOcc_le_card hM hA k
  set dn : ℕ → ℝ := fun n =>
    -(∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) / presOcc M L n A k)
  have hdn_bd : ∀ n ∈ presAct L kt k, |dn n| ≤ Bd := by
    intro n hn
    have hpos : 0 < presOcc M L n A k := lt_of_lt_of_le hpmin0 (hocc_lb n hn)
    unfold dn
    rw [abs_neg, ← sum_div, abs_div, abs_of_pos hpos]
    have hnum : |∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)| ≤ nT := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z ∈ T, |hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)|
          ≤ ∑ _z ∈ T, (1 : ℝ) := sum_le_sum fun z _ =>
            presc_drift_exp_abs_hcCov_le_one G (ClockData.actK_nonneg hM k) _ _ _
        _ = nT := by simp [nT]
    calc |∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)| / presOcc M L n A k
        ≤ nT / pmin := div_le_div₀ hnT0 hnum hpmin0 (hocc_lb n hn)
      _ = Bd := by rw [div_eq_mul_inv]
  have hfac0_exp : ∀ n ∈ presAct L kt k,
      |presOcc M L n A (k + 1) / presOcc M L n A k - (1 + ε * dn n)| ≤ C1 * ε ^ 2 := by
    intro n hn
    have hpos : 0 < presOcc M L n A k := lt_of_lt_of_le hpmin0 (hocc_lb n hn)
    have hKnT : presK M L n A ⊆ T :=
      (presc_drift_exp_presK_subset_avail M L n A).trans (fun u hu => (ClockData.mem_avail.mp hu).1)
    have hKn_card : ((presK M L n A).card : ℝ) ≤ nT := Nat.cast_le.mpr (card_le_card hKnT)
    have hεK : 2 * ((presK M L n A).card : ℝ) * ε ≤ 1 := by nlinarith
    have hexp := hcE_disc_expansion (G := G) (ClockData.actK_nonneg hM k) (presK M L n A) T
      (occ (L.x n)) (fun J => by unfold occ; split_ifs <;> norm_num) hε0.le hεK
    have hsum_occ : ∑ z ∈ T, hcOcc G (M.actK k) (presK M L n A) z ≤ nT :=
      (sum_hcOcc_le_card (ClockData.actK_nonneg hM k) _ _).trans hKn_card
    have hdisc_eq : hcE G (disc (M.actK k) T ε) (presK M L n A) (occ (L.x n)) =
        presOcc M L n A (k + 1) := by
      unfold presOcc; rw [SCGen.occf_eq_hcOcc, ClockData.actK_succ]; rfl
    have hcurr_eq : hcE G (M.actK k) (presK M L n A) (occ (L.x n)) = presOcc M L n A k := by
      unfold presOcc; rw [SCGen.occf_eq_hcOcc]; rfl
    rw [hdisc_eq, hcurr_eq] at hexp
    have hnum_le : |presOcc M L n A (k + 1) - presOcc M L n A k +
        ε * ∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)| ≤
        4 * nT ^ 2 * ε ^ 2 := by
      refine hexp.trans ?_
      have hmul : ((presK M L n A).card : ℝ) *
          (∑ z ∈ T, hcOcc G (M.actK k) (presK M L n A) z) ≤ nT ^ 2 := by
        have hnn : 0 ≤ ∑ z ∈ T, hcOcc G (M.actK k) (presK M L n A) z :=
          sum_nonneg fun z _ => (presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM k) _ _).1
        rw [sq]; exact mul_le_mul hKn_card hsum_occ hnn hnT0
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg ε)
      linarith
    have hne := hpos.ne'
    have hdiv_eq : presOcc M L n A (k + 1) / presOcc M L n A k - (1 + ε * dn n) =
        (presOcc M L n A (k + 1) - presOcc M L n A k +
          ε * ∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)) /
        presOcc M L n A k := by
      unfold dn; rw [← sum_div]; field_simp; ring
    rw [hdiv_eq, abs_div, abs_of_pos hpos]
    calc |presOcc M L n A (k + 1) - presOcc M L n A k +
            ε * ∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z)| /
          presOcc M L n A k
        ≤ (4 * nT ^ 2 * ε ^ 2) / pmin :=
          div_le_div₀ (by positivity) hnum_le hpmin0 (hocc_lb n hn)
      _ = C1 * ε ^ 2 := by dsimp only [C1, Mr]; rw [div_eq_mul_inv]; ring
  have hR0_exp : |presRatio M L kt A k ∅ - (1 + ε * ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * dn n)| ≤
      CR0 * ε ^ 2 := by
    have hR0_eq : presRatio M L kt A k ∅ =
        ∏ n ∈ presAct L kt k, (presOcc M L n A (k + 1) / presOcc M L n A k) ^ L.ex n := by
      unfold presRatio; rw [union_empty]
    rw [hR0_eq]
    exact hprod_exp (presAct L kt k) (fun n => presOcc M L n A (k + 1) / presOcc M L n A k)
      dn L.ex hε0.le (by linarith) hAct_card hex_le hdn_bd hfac0_exp
  have hsum_dn_bd : |∑ n ∈ presAct L kt k, (L.ex n : ℝ) * dn n| ≤ nL * G1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ presAct L kt k, |(L.ex n : ℝ) * dn n|
        ≤ ∑ _n ∈ presAct L kt k, G1 := sum_le_sum fun n hn => by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (Nat.cast_le.mpr (hex_le n hn)) (hdn_bd n hn) (abs_nonneg _) hEr0
      _ = ((presAct L kt k).card : ℝ) * G1 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ nL * G1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAct_card) hG1_0
  set S0 := ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * dn n
  have hS0_eq : -(∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
      (∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) / presOcc M L n A k)) =
      S0 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n _ => by simp only [dn]; ring
  have hrew : 1 - ε * P - ε * ∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
      (∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) / presOcc M L n A k) =
      1 - ε * P + ε * S0 := by
    rw [← hS0_eq]; ring
  rw [hrew]
  have hid : M.transProb A k ∅ * presRatio M L kt A k ∅ - (1 - ε * P + ε * S0) =
      (M.transProb A k ∅ - (1 - ε * P)) * presRatio M L kt A k ∅ +
      (1 - ε * P) * (presRatio M L kt A k ∅ - (1 + ε * S0)) - ε ^ 2 * P * S0 := by ring
  rw [hid]
  have heb := ClockData.transProb_empty_bounds hM hA k
  change 0 ≤ M.transProb A k ∅ - (1 - ε * P) ∧
    M.transProb A k ∅ - (1 - ε * P) ≤ ε ^ 2 * nT * P at heb
  have hw0_diff : |M.transProb A k ∅ - (1 - ε * P)| ≤ nT ^ 2 * ε ^ 2 := by
    rw [abs_of_nonneg heb.1]
    have h1 : ε ^ 2 * nT * P ≤ nT ^ 2 * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left hP_le (mul_nonneg (sq_nonneg ε) hnT0)
      linarith
    exact heb.2.trans h1
  have h1εP : |1 - ε * P| ≤ 1 := by
    have hεP0 : 0 ≤ ε * P := mul_nonneg hε0.le hP_nn
    have hεP1 : ε * P ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht1 : |(M.transProb A k ∅ - (1 - ε * P)) * presRatio M L kt A k ∅| ≤
      nT ^ 2 * Mr ^ E * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg hR_bd.1]
    have := mul_le_mul hw0_diff hR_bd.2 hR_bd.1 (mul_nonneg (sq_nonneg nT) (sq_nonneg ε))
    linarith
  have ht2 : |(1 - ε * P) * (presRatio M L kt A k ∅ - (1 + ε * S0))| ≤ CR0 * ε ^ 2 := by
    rw [abs_mul]
    calc |1 - ε * P| * |presRatio M L kt A k ∅ - (1 + ε * S0)| ≤ 1 * (CR0 * ε ^ 2) :=
          mul_le_mul h1εP hR0_exp (abs_nonneg _) zero_le_one
      _ = CR0 * ε ^ 2 := one_mul _
  have ht3 : |ε ^ 2 * P * S0| ≤ nT * (nL * G1) * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg hP_nn]
    have hPS : P * |S0| ≤ nT * (nL * G1) := mul_le_mul hP_le hsum_dn_bd (abs_nonneg _) hnT0
    have := mul_le_mul_of_nonneg_left hPS (sq_nonneg ε)
    linarith
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add ht1 ht2) ht3).trans ?_
  dsimp only [K]; linarith

/-- Fine regime Piece 2 (`|N| = 1`): single-announcement sum vs `ε ∑ p(z) J_z`. -/
private theorem presc_drift_exp_piece2 (hbT : ∀ x ∈ T, 0 < b x) {L : PresList V}
    (hL : ∀ n < L.N, L.x n ∈ T ∧ 1 ≤ L.ex n ∧ ∀ y, L.u n = some y → G.Adj y (L.x n))
    {pmin : ℝ} (hpmin0 : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (hact_occ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, gridT ε k ≤ 1 →
      (∀ v, 0 < (presM G T b ε).actK k v) ∧
      ∀ (S : Finset V) (z : V), z ∈ S → pmin ≤ hcOcc G ((presM G T b ε).actK k) S z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → 2 * (T.card : ℝ) * ε ≤ 1 →
      ∀ (kt : ℕ → ℕ) (k : ℕ), gridT ε k ≤ 1 → ∀ {A : Finset V}, A ∈ indepSets G T →
        (∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A) →
        |∑ z ∈ T, (presM G T b ε).transProb A k {z} * presRatio (presM G T b ε) L kt A k {z} -
          ε * ∑ z ∈ (presM G T b ε).avail A,
            presP (presM G T b ε) A k z * presJ (presM G T b ε) L kt none A k z| ≤ K * ε ^ 2 := by
  let Mr : ℝ := pmin⁻¹
  let nT : ℝ := (T.card : ℝ)
  let nL : ℝ := (L.N : ℝ)
  let E : ℕ := ∑ n ∈ range L.N, L.ex n
  let Er : ℝ := (E : ℝ)
  let CJ : ℝ := nL * (Mr ^ E) ^ L.N * (Er * Mr ^ E * (2 * nT * Mr))
  let K : ℝ := nT * (nT * Mr ^ E + CJ)
  have hMr1 : 1 ≤ Mr := (one_le_inv₀ hpmin0).mpr hpmin1
  have hMr0 : 0 ≤ Mr := by linarith
  have hMrE0 : 0 ≤ Mr ^ E := pow_nonneg hMr0 E
  have hMrE1 : 1 ≤ Mr ^ E := one_le_pow₀ hMr1
  have hnT0 : 0 ≤ nT := Nat.cast_nonneg _
  have hnL0 : 0 ≤ nL := Nat.cast_nonneg _
  have hEr0 : 0 ≤ Er := Nat.cast_nonneg _
  have hCJ0 : 0 ≤ CJ :=
    mul_nonneg (mul_nonneg hnL0 (pow_nonneg hMrE0 L.N))
      (mul_nonneg (mul_nonneg hEr0 hMrE0) (mul_nonneg (mul_nonneg (by norm_num) hnT0) hMr0))
  have hK0 : 0 ≤ K := mul_nonneg hnT0 (add_nonneg (mul_nonneg hnT0 hMrE0) hCJ0)
  refine ⟨K, hK0, ?_⟩
  intro ε hε0 hεhalf hεn kt k hgrid A hA hmem
  set M := presM G T b ε
  have hM : M.Valid := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hact_k := hact_occ hε0 hεhalf k hgrid
  have hocc_lb : ∀ n ∈ presAct L kt k, pmin ≤ presOcc M L n A k := fun n hn => by
    unfold presOcc; rw [SCGen.occf_eq_hcOcc]; exact hact_k.2 _ _ (hmem n hn)
  have hex_le : ∀ n ∈ presAct L kt k, L.ex n ≤ E := fun n hn =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mp hn).1
  have hAct_card : (presAct L kt k).card ≤ L.N := by
    calc (presAct L kt k).card ≤ (range L.N).card := card_le_card (filter_subset _ _)
      _ = L.N := card_range L.N
  have hR_bd := presc_drift_exp_presRatio_bounds G T b hpmin0 hpmin1 hM kt hocc_lb
  have hsingle_avail : ∑ z ∈ T, M.transProb A k {z} * presRatio M L kt A k {z} =
      ∑ z ∈ M.avail A, M.transProb A k {z} * presRatio M L kt A k {z} := by
    have havT : M.avail A ⊆ T := fun u hu => (ClockData.mem_avail.mp hu).1
    symm
    refine sum_subset havT fun z _ hz => ?_
    have hw0 : M.transProb A k {z} = 0 := by
      rw [ClockData.transProb_eq hM hA k {z}, if_neg]
      rintro ⟨hsub, _⟩
      exact hz (mem_inter.mp (hsub (mem_singleton_self z))).2
    rw [hw0, zero_mul]
  rw [hsingle_avail, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm_z : ∀ z ∈ M.avail A,
      |M.transProb A k {z} * presRatio M L kt A k {z} -
        ε * (presP M A k z * presJ M L kt none A k z)| ≤ (nT * Mr ^ E + CJ) * ε ^ 2 := by
    intro z hz
    have hzT : z ∈ T := (ClockData.mem_avail.mp hz).1
    have hzA : z ∉ A := (ClockData.mem_avail.mp hz).2.1
    have hp_eq : M.postMean A k z = presP M A k z :=
      presc_drift_exp_postMean_eq_presP hM hA k hzA
    have hp_Icc : 0 ≤ presP M A k z ∧ presP M A k z ≤ 1 := by
      rw [← hp_eq]; exact ClockData.postMean_mem_Icc hM hA k z
    have hsb := ClockData.transProb_single_bounds hM A k hzT hzA
    rw [hp_eq] at hsb
    change 0 ≤ ε * presP M A k z - M.transProb A k {z} ∧
      ε * presP M A k z - M.transProb A k {z} ≤ ε * presP M A k z * (nT * ε) at hsb
    have hwz_diff : |M.transProb A k {z} - ε * presP M A k z| ≤ nT * ε ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg hsb.1]
      have : ε * presP M A k z * (nT * ε) ≤ nT * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_left hp_Icc.2 hε0.le
        have hnn : 0 ≤ nT * ε := mul_nonneg hnT0 hε0.le
        nlinarith
      exact hsb.2.trans this
    have hMG : M.G = G := rfl
    have hMS : M.S = T := rfl
    have hRz_J : |presRatio M L kt A k {z} - presJ M L kt none A k z| ≤ CJ * ε := by
      by_cases hkill : ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1
      · have hR0 := presc_drift_exp_single_kill G T b hL ε kt k (A := A) hkill
        have hJ0 : presJ M L kt none A k z = 0 := by
          unfold presJ; simp only [hMG, hMS, if_pos hkill]
        rw [hR0, hJ0, sub_zero, abs_zero]
        exact mul_nonneg hCJ0 hε0.le
      · have hJeq : presJ M L kt none A k z =
            ∏ n ∈ presAct L kt k, (1 + presU M L n A k z) ^ L.ex n := by
          unfold presJ presUR; simp only [hMG, hMS, if_neg hkill]
        rw [hJeq]
        have hper : ∀ n ∈ presAct L kt k,
            |(presOcc M L n (A ∪ {z}) (k + 1) / presOcc M L n A k) ^ L.ex n| ≤ Mr ^ E ∧
            |(1 + presU M L n A k z) ^ L.ex n| ≤ Mr ^ E ∧
            |(presOcc M L n (A ∪ {z}) (k + 1) / presOcc M L n A k) ^ L.ex n -
              (1 + presU M L n A k z) ^ L.ex n| ≤ Er * Mr ^ E * (2 * nT * Mr * ε) := by
          intro n hn
          have hnN : n < L.N := mem_range.mp (mem_filter.mp hn).1
          have hpos : 0 < presOcc M L n A k := lt_of_lt_of_le hpmin0 (hocc_lb n hn)
          have hnkill : ¬ (restr G T).edist (L.x n) z ≤ 1 := fun h => hkill ⟨n, hn, h⟩
          have hpin_eq := presc_drift_exp_single_pin_eq G T b hbT hL hε0 hεhalf (k := k) hnN hz
            (hmem n hn) hnkill
          set u := presOcc M L n (A ∪ {z}) (k + 1) / presOcc M L n A k
          set v := presOcc M L n (A ∪ {z}) k / presOcc M L n A k
          have hv_eq : 1 + presU M L n A k z = v := hpin_eq.symm
          have hu_Icc : 0 ≤ u ∧ u ≤ Mr := by
            have h1 : 0 ≤ presOcc M L n (A ∪ {z}) (k + 1) ∧
                presOcc M L n (A ∪ {z}) (k + 1) ≤ 1 := by
              unfold presOcc; rw [SCGen.occf_eq_hcOcc]
              exact presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM (k + 1)) _ _
            exact ⟨div_nonneg h1.1 hpos.le,
              (div_le_div₀ zero_le_one h1.2 hpmin0 (hocc_lb n hn)).trans (one_div pmin).le⟩
          have hv_Icc : 0 ≤ v ∧ v ≤ Mr := by
            have h1 : 0 ≤ presOcc M L n (A ∪ {z}) k ∧ presOcc M L n (A ∪ {z}) k ≤ 1 := by
              unfold presOcc; rw [SCGen.occf_eq_hcOcc]
              exact presc_drift_exp_hcOcc_mem_Icc G (ClockData.actK_nonneg hM k) _ _
            exact ⟨div_nonneg h1.1 hpos.le,
              (div_le_div₀ zero_le_one h1.2 hpmin0 (hocc_lb n hn)).trans (one_div pmin).le⟩
          have hu_abs : |u| ≤ Mr := by rw [abs_of_nonneg hu_Icc.1]; exact hu_Icc.2
          have hv_abs : |v| ≤ Mr := by rw [abs_of_nonneg hv_Icc.1]; exact hv_Icc.2
          have huv_diff : |u - v| ≤ 2 * nT * Mr * ε := by
            have hKT : presK M L n (A ∪ {z}) ⊆ T :=
              (presc_drift_exp_presK_subset_avail M L n (A ∪ {z})).trans
                (fun w hw => (ClockData.mem_avail.mp hw).1)
            have hKc : ((presK M L n (A ∪ {z})).card : ℝ) ≤ nT :=
              Nat.cast_le.mpr (card_le_card hKT)
            have hεK : 2 * ((presK M L n (A ∪ {z})).card : ℝ) * ε ≤ 1 := by nlinarith
            have hosc := hcE_disc_sub_le (G := G) (ClockData.actK_nonneg hM k)
              (presK M L n (A ∪ {z})) T (occ (L.x n))
              (fun J => by unfold occ; split_ifs <;> norm_num) hε0.le hεK
            have hsum_occ : ∑ w ∈ T, hcOcc G (M.actK k) (presK M L n (A ∪ {z})) w ≤ nT :=
              (sum_hcOcc_le_card (ClockData.actK_nonneg hM k) _ _).trans hKc
            have hnum_le : |presOcc M L n (A ∪ {z}) (k + 1) - presOcc M L n (A ∪ {z}) k| ≤
                2 * nT * ε := by
              have hd_eq : hcE G (disc (M.actK k) T ε) (presK M L n (A ∪ {z})) (occ (L.x n)) =
                  presOcc M L n (A ∪ {z}) (k + 1) := by
                unfold presOcc; rw [SCGen.occf_eq_hcOcc, ClockData.actK_succ]; rfl
              have hc_eq : hcE G (M.actK k) (presK M L n (A ∪ {z})) (occ (L.x n)) =
                  presOcc M L n (A ∪ {z}) k := by
                unfold presOcc; rw [SCGen.occf_eq_hcOcc]; rfl
              rw [hd_eq, hc_eq] at hosc
              exact hosc.trans (by nlinarith)
            rw [show u - v = (presOcc M L n (A ∪ {z}) (k + 1) - presOcc M L n (A ∪ {z}) k) /
                presOcc M L n A k by simp only [u, v, sub_div],
              abs_div, abs_of_pos hpos]
            calc |presOcc M L n (A ∪ {z}) (k + 1) - presOcc M L n (A ∪ {z}) k| /
                  presOcc M L n A k
                ≤ (2 * nT * ε) / pmin := div_le_div₀ (by positivity) hnum_le hpmin0 (hocc_lb n hn)
              _ = 2 * nT * Mr * ε := by rw [div_eq_mul_inv]; ring
          have hpow_u : |u ^ L.ex n| ≤ Mr ^ E := by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hu_abs _).trans
              (pow_le_pow_right₀ hMr1 (hex_le n hn))
          have hpow_v : |v ^ L.ex n| ≤ Mr ^ E := by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hv_abs _).trans
              (pow_le_pow_right₀ hMr1 (hex_le n hn))
          have hpow_d : |u ^ L.ex n - v ^ L.ex n| ≤ Er * Mr ^ E * (2 * nT * Mr * ε) := by
            have h1 := presc_drift_exp_abs_pow_sub_le hMr1 hu_abs hv_abs (L.ex n)
            have h2 : (L.ex n : ℝ) * Mr ^ L.ex n ≤ Er * Mr ^ E :=
              mul_le_mul (Nat.cast_le.mpr (hex_le n hn))
                (pow_le_pow_right₀ hMr1 (hex_le n hn)) (pow_nonneg hMr0 _) hEr0
            exact h1.trans (mul_le_mul h2 huv_diff (abs_nonneg _) (mul_nonneg hEr0 hMrE0))
          rw [hv_eq]
          exact ⟨hpow_u, hpow_v, hpow_d⟩
        unfold presRatio
        have hpd := presc_drift_exp_abs_prod_sub_le (presAct L kt k)
          (fun n => (presOcc M L n (A ∪ {z}) (k + 1) / presOcc M L n A k) ^ L.ex n)
          (fun n => (1 + presU M L n A k z) ^ L.ex n)
          hMrE1 (mul_nonneg (mul_nonneg hEr0 hMrE0)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnT0) hMr0) hε0.le))
          (fun n hn => (hper n hn).1) (fun n hn => (hper n hn).2.1)
          (fun n hn => (hper n hn).2.2)
        refine hpd.trans ?_
        have hcard_r : ((presAct L kt k).card : ℝ) ≤ nL := Nat.cast_le.mpr hAct_card
        have hpow_c : (Mr ^ E) ^ (presAct L kt k).card ≤ (Mr ^ E) ^ L.N :=
          pow_le_pow_right₀ hMrE1 hAct_card
        have hmul := mul_le_mul hcard_r hpow_c (pow_nonneg hMrE0 _) hnL0
        have := mul_le_mul_of_nonneg_right hmul
          (show 0 ≤ Er * Mr ^ E * (2 * nT * Mr * ε) by
            exact mul_nonneg (mul_nonneg hEr0 hMrE0)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnT0) hMr0) hε0.le))
        calc ((presAct L kt k).card : ℝ) * (Mr ^ E) ^ (presAct L kt k).card *
              (Er * Mr ^ E * (2 * nT * Mr * ε))
            ≤ nL * (Mr ^ E) ^ L.N * (Er * Mr ^ E * (2 * nT * Mr * ε)) := this
          _ = CJ * ε := by dsimp only [CJ]; ring
    have hid : M.transProb A k {z} * presRatio M L kt A k {z} -
        ε * (presP M A k z * presJ M L kt none A k z) =
        (M.transProb A k {z} - ε * presP M A k z) * presRatio M L kt A k {z} +
          ε * presP M A k z * (presRatio M L kt A k {z} - presJ M L kt none A k z) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    have ht1 : |(M.transProb A k {z} - ε * presP M A k z) * presRatio M L kt A k {z}| ≤
        nT * Mr ^ E * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (hR_bd {z}).1]
      have := mul_le_mul hwz_diff (hR_bd {z}).2 (hR_bd {z}).1 (mul_nonneg hnT0 (sq_nonneg ε))
      linarith
    have ht2 : |ε * presP M A k z * (presRatio M L kt A k {z} - presJ M L kt none A k z)| ≤
        CJ * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg hp_Icc.1]
      have h1 : ε * presP M A k z ≤ ε := mul_le_of_le_one_right hε0.le hp_Icc.2
      have h2 := mul_le_mul h1 hRz_J (abs_nonneg _) hε0.le
      linarith
    linarith
  calc ∑ z ∈ M.avail A, |M.transProb A k {z} * presRatio M L kt A k {z} -
          ε * (presP M A k z * presJ M L kt none A k z)|
      ≤ ∑ _z ∈ M.avail A, ((nT * Mr ^ E + CJ) * ε ^ 2) := sum_le_sum hterm_z
    _ = ((M.avail A).card : ℝ) * ((nT * Mr ^ E + CJ) * ε ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ nT * ((nT * Mr ^ E + CJ) * ε ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (add_nonneg (mul_nonneg hnT0 hMrE0) hCJ0) (sq_nonneg ε))
        exact Nat.cast_le.mpr (card_le_card fun u hu => (ClockData.mem_avail.mp hu).1)
    _ = K * ε ^ 2 := by dsimp only [K]; ring

/-- Fine regime Piece 3 (`|N| ≥ 2`): two or more announcements contribute `O(ε^2)`. -/
private theorem presc_drift_exp_piece3 (hbT : ∀ x ∈ T, 0 < b x) (L : PresList V)
    {pmin : ℝ} (hpmin0 : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (hact_occ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, gridT ε k ≤ 1 →
      (∀ v, 0 < (presM G T b ε).actK k v) ∧
      ∀ (S : Finset V) (z : V), z ∈ S → pmin ≤ hcOcc G ((presM G T b ε).actK k) S z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ (kt : ℕ → ℕ) (k : ℕ), gridT ε k ≤ 1 → ∀ {A : Finset V}, A ∈ indepSets G T →
        (∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A) →
        |∑ N ∈ T.powerset, if 2 ≤ N.card then
            (presM G T b ε).transProb A k N * presRatio (presM G T b ε) L kt A k N else 0| ≤
          K * ε ^ 2 := by
  let Mr : ℝ := pmin⁻¹
  let nT : ℝ := (T.card : ℝ)
  let E : ℕ := ∑ n ∈ range L.N, L.ex n
  have hMr0 : 0 ≤ Mr := inv_nonneg.mpr hpmin0.le
  have hMrE0 : 0 ≤ Mr ^ E := pow_nonneg hMr0 E
  have hnT0 : 0 ≤ nT := Nat.cast_nonneg _
  refine ⟨Mr ^ E * nT ^ 2, mul_nonneg hMrE0 (sq_nonneg nT), ?_⟩
  intro ε hε0 hεhalf kt k hgrid A hA hmem
  set M := presM G T b ε
  have hM : M.Valid := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hact_k := hact_occ hε0 hεhalf k hgrid
  have hocc_lb : ∀ n ∈ presAct L kt k, pmin ≤ presOcc M L n A k := fun n hn => by
    unfold presOcc; rw [SCGen.occf_eq_hcOcc]; exact hact_k.2 _ _ (hmem n hn)
  have hR_bd := presc_drift_exp_presRatio_bounds G T b hpmin0 hpmin1 hM kt hocc_lb
  have hnn : 0 ≤ ∑ N ∈ T.powerset,
      if 2 ≤ N.card then M.transProb A k N * presRatio M L kt A k N else 0 :=
    sum_nonneg fun N _ => by
      split_ifs
      · exact mul_nonneg (ClockData.transProb_nonneg hM A k N) (hR_bd N).1
      · exact le_rfl
  rw [abs_of_nonneg hnn]
  have h1 : ∑ N ∈ T.powerset,
        (if 2 ≤ N.card then M.transProb A k N * presRatio M L kt A k N else 0) ≤
      Mr ^ E * ∑ N ∈ T.powerset, if 2 ≤ N.card then M.transProb A k N else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun N _ => ?_
    split_ifs
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hR_bd N).2 (ClockData.transProb_nonneg hM A k N)
    · rw [mul_zero]
  have htwo := ClockData.announce_two_le hM hA k
  change ∑ N ∈ T.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) ≤
    ε ^ 2 * nT * M.unannOcc A k at htwo
  have hPle : M.unannOcc A k ≤ nT := ClockData.unannOcc_le_card hM hA k
  have htwo' : ∑ N ∈ T.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) ≤
      nT ^ 2 * ε ^ 2 := by
    refine htwo.trans ?_
    have := mul_le_mul_of_nonneg_left hPle (mul_nonneg (sq_nonneg ε) hnT0)
    linarith
  calc ∑ N ∈ T.powerset,
        (if 2 ≤ N.card then M.transProb A k N * presRatio M L kt A k N else 0)
      ≤ Mr ^ E * (nT ^ 2 * ε ^ 2) := h1.trans (mul_le_mul_of_nonneg_left htwo' hMrE0)
    _ = Mr ^ E * nT ^ 2 * ε ^ 2 := by ring

end Basic

/-! ## §5. Main theorem (`presc_drift_exp_proof`) -/

/-- **[PRESC-EXP]** Frozen statement `N.presc_drift_exp` (`SCClkSibMajNodes.lean:33`). -/
theorem presc_drift_exp_proof {d : ℕ} (hd : 2 ≤ d) : PrescDriftExpStmt d := by
  intro V _ _ G _ T b hbT L hL
  obtain ⟨pmin, hpmin0, hpmin1, hact_occ⟩ := presc_drift_exp_actK_bounds G T b hbT
  obtain ⟨Kc, hKc0, hcoarse⟩ := presc_drift_exp_coarse G T b hbT L hpmin0 hpmin1 hact_occ
  obtain ⟨K1, hK1_0, hpiece1⟩ := presc_drift_exp_piece1 G T b hbT L hpmin0 hpmin1 hact_occ
  obtain ⟨K2, hK2_0, hpiece2⟩ := presc_drift_exp_piece2 G T b hbT hL hpmin0 hpmin1 hact_occ
  obtain ⟨K3, hK3_0, hpiece3⟩ := presc_drift_exp_piece3 G T b hbT L hpmin0 hpmin1 hact_occ
  set K₀ : ℝ := max (K1 + K2 + K3) Kc
  have hK0 : 0 ≤ K₀ := le_trans hKc0 (le_max_right _ _)
  refine ⟨K₀, hK0, fun ε hε0 hεhalf kt k hgrid r hr hrprob => ?_⟩
  set M := presM G T b ε
  have hM : M.Valid := presc_drift_exp_presM_valid G T b hbT hε0.le (by linarith)
  have hYnn : 0 ≤ presY d M L kt r := presc_drift_exp_presY_nonneg d hM L kt r
  by_cases hY0 : presY d M L kt r = 0
  · have hsum0 : ∑ N ∈ T.powerset, M.transProb (annSet r) k N * presY d M L kt (N :: r) = 0 :=
      sum_eq_zero fun N _ => by
        rw [presc_drift_exp_presY_zero_case G T b hd hbT (fun n hn => (hL n hn).2.1)
          hε0 hεhalf kt hr hY0 N, mul_zero]
    rw [hsum0, hY0, zero_mul, sub_zero, abs_zero, mul_zero]
  have hYpos : 0 < presY d M L kt r := lt_of_le_of_ne hYnn (Ne.symm hY0)
  obtain ⟨hA, _⟩ := ClockData.annSet_valid hM hrprob
  set A := annSet r
  obtain ⟨hmem_pos, hYrat⟩ := presc_drift_exp_presY_ratio G T b hbT
    (fun n hn => (hL n hn).2.1) hε0 hεhalf kt hr hY0
  have hmem : ∀ n ∈ presAct L kt k, L.x n ∈ presK M L n A := fun n hn => (hmem_pos n hn).1
  have hfactor : ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) -
      presY d M L kt r * (1 + ε * presDrift M L kt none A k) =
      presY d M L kt r * (∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
        (1 + ε * presDrift M L kt none A k)) := by
    rw [mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun N _ => ?_
    rw [hYrat N]; ring
  rw [hfactor, abs_mul, abs_of_pos hYpos]
  suffices hgoal : |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
      (1 + ε * presDrift M L kt none A k)| ≤ ε ^ 2 * K₀ by
    calc presY d M L kt r * |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
            (1 + ε * presDrift M L kt none A k)|
        ≤ presY d M L kt r * (ε ^ 2 * K₀) := mul_le_mul_of_nonneg_left hgoal hYpos.le
      _ = ε ^ 2 * K₀ * presY d M L kt r := by ring
  by_cases hεn : 2 * (T.card : ℝ) * ε ≤ 1
  · have hsplit := presc_drift_exp_sum_powerset_split T
      (fun N => M.transProb A k N * presRatio M L kt A k N)
    have hdrift_eq := presc_drift_exp_presDrift_eq G T b hbT L hε0 hεhalf kt hA hmem
    have hp1 := hpiece1 hε0 hεhalf hεn kt k hgrid hA hmem
    have hp2 := hpiece2 hε0 hεhalf hεn kt k hgrid hA hmem
    have hp3 := hpiece3 hε0 hεhalf kt k hgrid hA hmem
    have hcombine : ∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
        (1 + ε * presDrift M L kt none A k) =
        (M.transProb A k ∅ * presRatio M L kt A k ∅ -
          (1 - ε * M.unannOcc A k - ε * ∑ n ∈ presAct L kt k, (L.ex n : ℝ) *
            (∑ z ∈ T, hcCov G (M.actK k) (presK M L n A) (occ (L.x n)) (occ z) /
              presOcc M L n A k))) +
        (∑ z ∈ T, M.transProb A k {z} * presRatio M L kt A k {z} -
          ε * ∑ z ∈ M.avail A, presP M A k z * presJ M L kt none A k z) +
        (∑ N ∈ T.powerset,
          if 2 ≤ N.card then M.transProb A k N * presRatio M L kt A k N else 0) := by
      rw [hsplit, hdrift_eq]; ring
    rw [hcombine]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    refine (add_le_add (add_le_add hp1 hp2) hp3).trans ?_
    calc K1 * ε ^ 2 + K2 * ε ^ 2 + K3 * ε ^ 2 = ε ^ 2 * (K1 + K2 + K3) := by ring
      _ ≤ ε ^ 2 * K₀ := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg ε)
  · have hc := hcoarse hε0 hεhalf hεn kt k hgrid hA hmem
    calc |∑ N ∈ T.powerset, M.transProb A k N * presRatio M L kt A k N -
            (1 + ε * presDrift M L kt none A k)|
        ≤ Kc * ε ^ 2 := hc
      _ = ε ^ 2 * Kc := by ring
      _ ≤ ε ^ 2 * K₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg ε)

end N
end SM
end SCClkSib
end CritFPTAS
