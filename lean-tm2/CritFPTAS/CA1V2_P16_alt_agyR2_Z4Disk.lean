import CritFPTAS.CA1V2_P16_alt_agyR2_Kernel
import CritFPTAS.SCProjFinal
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P16 (`altAgyR2`). Complex polydisc contraction and linear `(Z4)` bounds on `dom L₀`

Builds directly on `sandI_width_of_k5_chain` and `blkA_neutral_le_dpow` (`Z4Core.lean`) to prove
linear-in-`energy` / `unionLen` bounds for `z4f`, `blkA`, `z4Q`, `z4DO_f`, `z4DO_U`, and `z4DO_K`
on ALL of `dom L₀`, at the exact installed `D0` parameters `L = D0.len` and `b = bblkT` — with
zero new hypotheses on `D0.len`, `D0.bblk`, or `D0.tube`.

Structure:
1. **Complex polydisc `psiK` and `k2F` / `blkA` bounds** on `D_r = {z : ‖z - p*‖ ≤ r / d}`
   (`r ≤ 1 / 100`):
   - `psiK_lip_ball`: `‖psiK u - psiK v‖ ≤ (exp (6 * r) / d) * ∑ j, ‖u j - v j‖`
   - `k2F_factor_ball`: exact factored identity `k2F h t τ j s = k2F h p* τ j s * k2Phi ...`
     with `‖k2Phi‖ ≤ exp (12 * r)` and `‖k2Phi t - k2Phi t'‖ ≤ 32 * (d * ‖a - a'‖ + ∑ k, ‖c k - c' k‖)`
   - `blkA_ball_norm_le` and `blkA_ball_diff_le`: uniform `d^{-(1 - decay / 2) L}` decay and
     factor-telescoped difference bound at `L = D0.len`.
2. **Exact `sandI d b` invariance (`shell_sandB`)**: sharpens `P8.Layout.shell`'s `sandI (n+1) 1`
   output to `sandI (n+1) b` (which `P8.Layout.shell` already holds internally via `b ≤ spu.mn`
   and `b ≤ sa.mn`), and shows `sandI d b` is closed under `psiK` and convex combinations.
3. **Linear-in-`energy` `(Z4)` bounds on ALL of `dom L₀`**:
   - Real slice `z4fReal t` stays in `sandI d b ⊆ D_{4 * small}` at every internal level `h = 0..L`
     and satisfies `|z4fReal t v - f0 v| ≤ (8 * small / d) * energy l S v`.
   - Complex slice `z4f w` (`w ∈ dom L₀`) stays within `M_w * energy ≤ small / d` of `z4fReal t`
     at every internal level `h = 0..L`, hence in `D_{5 * small}`, giving
     `‖z4f w v - f0 v‖ ≤ (9 * small / d) * energy l S v` and
     `‖fullV h (z4f w) - fullV h f0‖ ≤ (9 * small / d) * energy l S (v ++ u)` with zero `d^L` loss.
   - `z4DO_f_linear_le`, `z4Q_diff_linear_le`, `z4DO_U_linear_le`, `z4DO_K_linear_le`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

/-! ## 1. Complex polydisc `psiK` Lipschitz and `k2F` / `blkA` perturbation on `D_r` -/

section Polydisc

variable {n : ℕ}

/-- Complex ball around neutrality `p* = 1 / (n + 1)` of radius `r / (n + 1)`. -/
def InBall (n : ℕ) (r : ℝ) (z : ℂ) : Prop :=
  ‖z - ((pN n : ℝ) : ℂ)‖ ≤ r / ((n + 1 : ℕ) : ℝ)

private lemma prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + g i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖g i‖) - 1 := by
  classical
  refine le_trans ?_ (sub_le_sub (Real.prod_one_add_le_exp_sum s (fun i => norm_nonneg (g i))) le_rfl)
  rw [Finset.prod_one_add, Finset.prod_one_add]
  have hem : (∅ : Finset ι) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  simpa only [Finset.sum_erase_eq_sub hem, Finset.prod_empty, norm_prod, norm_one] using
    norm_sum_le (s.powerset.erase ∅) (fun t => ∏ i ∈ t, g i)

private lemma prod_norm_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ M ^ s.card * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha]
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    have hpf : ‖∏ x ∈ s, f x‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ x ∈ s, ‖f x‖ ≤ ∏ _x ∈ s, M :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun x hx => hf x (mem_insert_of_mem hx))
        _ = M ^ s.card := by rw [Finset.prod_const]
    have hga : ‖g a‖ ≤ M := hg a (mem_insert_self _ _)
    have hih := ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hg x (mem_insert_of_mem hx))
    have hM0 : 0 ≤ M := by linarith
    have hMs0 : 0 ≤ M ^ s.card := pow_nonneg hM0 _
    calc ‖(f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)‖
        ≤ ‖f a - g a‖ * ‖∏ x ∈ s, f x‖ + ‖g a‖ * ‖∏ x ∈ s, f x - ∏ x ∈ s, g x‖ := by
          simpa [norm_mul] using norm_add_le ((f a - g a) * ∏ x ∈ s, f x)
            (g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x))
      _ ≤ ‖f a - g a‖ * M ^ s.card + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
            (mul_le_mul hga hih (norm_nonneg _) hM0)
      _ ≤ ‖f a - g a‖ * (M * M ^ s.card) + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) := by
          gcongr
          exact le_mul_of_one_le_left hMs0 hM
      _ = M ^ (s.card + 1) * (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) := by
          rw [pow_succ']; ring

private lemma one_sub_pN_eq (n : ℕ) :
    1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold pN
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma rel_err_inBall (hd : 2 ≤ n + 1) {r : ℝ} {z : ℂ} (hz : InBall n r z) :
    ‖(((pN n : ℝ) : ℂ) - z) / ((1 - pN n : ℝ) : ℂ)‖ ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq]; exact div_pos (by linarith) hd0
  rw [norm_div, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1p]
  calc ‖z - ((pN n : ℝ) : ℂ)‖ / (1 - pN n)
      ≤ (r / ((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← one_sub_pN_eq]
        exact div_le_div_of_nonneg_right hz h1p.le
    _ = r / (((n + 1 : ℕ) : ℝ) - 1) := by
        field_simp [hd0.ne', show ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 by linarith]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg hx0,
    Nat.succ_eq_add_one] at h
  norm_num at h
  rw [abs_le] at h
  have hsq : x ^ 2 ≤ x / 2 := by nlinarith only [hx0, hx1]
  linarith only [h.2, hsq, hx0]

private lemma inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  nlinarith only [hx0, hx1, h1]

private def psiDenC (n : ℕ) (q : Fin (n + 1) → ℂ) : ℂ :=
  1 + ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)

private lemma lamc_mul_one_sub_pN_pow' (hd : 2 ≤ n + 1) :
    lamc (n + 1) * (1 - pN n) ^ (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hd1 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hfix := SCAng.fwd_fixed hd
  unfold SCAng.fwd at hfix
  set P := lamc (n + 1) * (1 - pN n) ^ (n + 1)
  have hP0 : 0 ≤ P := mul_nonneg (lamc_pos hd).le (pow_nonneg (by
    rw [one_sub_pN_eq]; exact div_nonneg (by linarith) (by linarith)) _)
  have h1 : P = (1 / ((n + 1 : ℕ) : ℝ)) * (1 + P) := (div_eq_iff (by linarith)).mp hfix
  have h2 : P * (((n + 1 : ℕ) : ℝ) - 1) = 1 := by
    have := congrArg (· * ((n + 1 : ℕ) : ℝ)) h1
    field_simp [hd0] at this
    linarith
  exact (eq_div_iff hd1).mpr h2

private lemma psiDenC_lower (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (u : Fin (n + 1) → ℂ) (hu : ∀ i, InBall n r (u i)) :
    psiDenC n u ≠ 0 ∧
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ≤ ‖psiDenC n u‖ := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq]; exact div_pos hd1 hd0
  let ε : Fin (n + 1) → ℂ := fun i => (((pN n : ℝ) : ℂ) - u i) / ((1 - pN n : ℝ) : ℂ)
  have hε_le : ∀ i, ‖ε i‖ ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := fun i => rel_err_inBall hd (hu i)
  have hfac : ∀ i, (1 : ℂ) - u i = ((1 - pN n : ℝ) : ℂ) * (1 + ε i) := fun i => by
    unfold ε
    have hne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
    field_simp [hne]
    push_cast; ring
  have hprod_eq : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i) =
      ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ∏ i, (1 + ε i) := by
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc]
    congr 1
    have hlm := lamc_mul_one_sub_pN_pow' hd
    exact_mod_cast hlm
  have hsum_le : ∑ i : Fin (n + 1), ‖ε i‖ ≤ 2 * r := by
    calc ∑ i : Fin (n + 1), ‖ε i‖
        ≤ ∑ _i : Fin (n + 1), (r / (((n + 1 : ℕ) : ℝ) - 1)) := Finset.sum_le_sum fun i _ => hε_le i
      _ = ((n + 1 : ℕ) : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * r := by
          rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
  have hpe : ‖(∏ i : Fin (n + 1), (1 + ε i)) - 1‖ ≤ 4 * r := by
    calc ‖(∏ i : Fin (n + 1), (1 + ε i)) - 1‖
        ≤ Real.exp (∑ i : Fin (n + 1), ‖ε i‖) - 1 := prod_one_add_sub_one_le _ _
      _ ≤ Real.exp (2 * r) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1
      _ ≤ 2 * (2 * r) := exp_sub_one_le_two_mul (by linarith) (by linarith)
      _ = 4 * r := by ring
  set den0 : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
  have hden0_pos : 0 < den0 := div_pos hd0 hd1
  have hden_split : psiDenC n u = (den0 : ℂ) +
      ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1) := by
    unfold psiDenC
    rw [hprod_eq]
    have h1 : (den0 : ℂ) = 1 + ((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
      unfold den0
      have hreal : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) =
          1 + 1 / (((n + 1 : ℕ) : ℝ) - 1) := by field_simp [hd1.ne']; ring
      exact_mod_cast hreal
    rw [h1]; ring
  have hpert : ‖((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1)‖ ≤
      den0 * (2 * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd1)]
    calc (1 / (((n + 1 : ℕ) : ℝ) - 1)) * ‖(∏ i, (1 + ε i)) - 1‖
        ≤ (1 / (((n + 1 : ℕ) : ℝ) - 1)) * (4 * r) :=
          mul_le_mul_of_nonneg_left hpe (by positivity)
      _ ≤ den0 * (2 * r) := by
          unfold den0
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd1]
          nlinarith only [hd2, hr0]
  have hlow : den0 * (1 - 2 * r) ≤ ‖psiDenC n u‖ := by
    rw [hden_split]
    have htri := norm_sub_norm_le (den0 : ℂ)
      (-(((1 / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * ((∏ i, (1 + ε i)) - 1)))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden0_pos] at htri
    linarith only [htri, hpert]
  have hpos : 0 < ‖psiDenC n u‖ := lt_of_lt_of_le (mul_pos hden0_pos (by linarith)) hlow
  exact ⟨norm_pos_iff.mp hpos, hlow⟩

/-- **Polydisc Lipschitz contraction of `psiK`**: on `D_r = {z : ‖z - p*‖ ≤ r / d}` (`r ≤ 1 / 100`),
`‖psiK u - psiK v‖ ≤ (exp (6 * r) / d) * ∑ j, ‖u j - v j‖`. -/
theorem psiK_lip_ball (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (u v : Fin (n + 1) → ℂ) (hu : ∀ i, InBall n r (u i)) (hv : ∀ i, InBall n r (v i)) :
    ‖psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v‖ ≤
      (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), ‖u i - v i‖ := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have h1p : 0 < 1 - pN n := by rw [one_sub_pN_eq]; exact div_pos hd1 hd0
  -- Single-coordinate difference bound
  have hstep : ∀ (x y : Fin (n + 1) → ℂ) (j : Fin (n + 1)),
      (∀ i, InBall n r (x i)) → (∀ i, InBall n r (y i)) →
      (∀ i, i ≠ j → x i = y i) →
      ‖psiK (n := n) (𝕜 := ℂ) x - psiK (n := n) (𝕜 := ℂ) y‖ ≤
        (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) * ‖x j - y j‖ := by
    intro x y j hx hy hagree
    obtain ⟨hdx_ne, hdx_lo⟩ := psiDenC_lower hd hr0 hr x hx
    obtain ⟨hdy_ne, hdy_lo⟩ := psiDenC_lower hd hr0 hr y hy
    set A : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - x i)
    have hpx : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - x i) = A * (1 - x j) := by
      rw [← mul_prod_erase univ (fun i => 1 - x i) (mem_univ j)]; dsimp [A]; ring
    have hpy : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - y i) = A * (1 - y j) := by
      rw [← mul_prod_erase univ (fun i => 1 - y i) (mem_univ j),
        prod_congr rfl fun i hi => by rw [← hagree i (ne_of_mem_erase hi)]]
      dsimp [A]; ring
    have hdiff : psiK (n := n) (𝕜 := ℂ) x - psiK (n := n) (𝕜 := ℂ) y =
        (A / (psiDenC n x * psiDenC n y)) * (y j - x j) := by
      unfold psiK
      change (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - x i)) / psiDenC n x -
          (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - y i)) / psiDenC n y = _
      have hdx : psiDenC n x = 1 + A * (1 - x j) := by unfold psiDenC; rw [hpx]
      have hdy : psiDenC n y = 1 + A * (1 - y j) := by unfold psiDenC; rw [hpy]
      rw [hpx, hpy]
      field_simp [hdx_ne, hdy_ne]
      rw [hdx, hdy]; ring
    -- Bound `‖A‖ ≤ (d / (d - 1)^2) * exp r`
    have hA_le : ‖A‖ ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r := by
      let ε : Fin (n + 1) → ℂ := fun i => (((pN n : ℝ) : ℂ) - x i) / ((1 - pN n : ℝ) : ℂ)
      have hfac : ∀ i, (1 : ℂ) - x i = ((1 - pN n : ℝ) : ℂ) * (1 + ε i) := fun i => by
        unfold ε
        have hne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
        field_simp [hne]; push_cast; ring
      have hcard : (univ.erase j : Finset (Fin (n + 1))).card = n := by
        simp [card_erase_of_mem (mem_univ j)]
      have hA_eq : A = ((lamc (n + 1) * (1 - pN n) ^ n : ℝ) : ℂ) *
          ∏ i ∈ univ.erase j, (1 + ε i) := by
        unfold A
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]
        push_cast; ring
      have hnum : lamc (n + 1) * (1 - pN n) ^ n =
          ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        have hlm := lamc_mul_one_sub_pN_pow' hd
        rw [pow_succ, ← mul_assoc] at hlm
        have hstep := eq_div_of_mul_eq h1p.ne' hlm
        rw [hstep, one_sub_pN_eq]
        field_simp [hd0.ne', hd1.ne']
      rw [hA_eq, hnum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hd0 (sq_pos_of_pos hd1)), norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∏ i ∈ univ.erase j, ‖1 + ε i‖
          ≤ ∏ i ∈ univ.erase j, (1 + ‖ε i‖) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using norm_add_le (1 : ℂ) (ε i)
        _ ≤ Real.exp (∑ i ∈ univ.erase j, ‖ε i‖) :=
            Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _
        _ ≤ Real.exp r := Real.exp_le_exp.mpr <| by
            calc ∑ i ∈ univ.erase j, ‖ε i‖
                ≤ ∑ _i ∈ univ.erase j, (r / (((n + 1 : ℕ) : ℝ) - 1)) :=
                  Finset.sum_le_sum fun i _ => rel_err_inBall hd (hx i)
              _ = (n : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ = r := by
                  have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
                  rw [hn, mul_div_cancel₀ _ hd1.ne']
    -- Combine numerator and denominator bounds
    rw [hdiff, norm_mul, norm_sub_rev]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hnd : ‖A / (psiDenC n x * psiDenC n y)‖ = ‖A‖ / (‖psiDenC n x‖ * ‖psiDenC n y‖) := by
      rw [norm_div, norm_mul (psiDenC n x)]
    rw [hnd]
    set den0 : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
    have hden_prod : (den0 * (1 - 2 * r)) ^ 2 ≤ ‖psiDenC n x‖ * ‖psiDenC n y‖ := by
      rw [sq]
      exact mul_le_mul hdx_lo hdy_lo (mul_nonneg (div_pos hd0 hd1).le (by linarith)) (norm_nonneg _)
    have hden_pos : 0 < (den0 * (1 - 2 * r)) ^ 2 :=
      sq_pos_of_pos (mul_pos (div_pos hd0 hd1) (by linarith))
    have hsq_le : ((1 - 2 * r) ^ 2)⁻¹ ≤ Real.exp (5 * r) := by
      have h1 : (1 - 2 * r) ^ 2 ≥ 1 - 4 * r := by nlinarith only [sq_nonneg r]
      have h3 : 1 / (1 - 2 * r) ^ 2 ≤ (1 - 4 * r)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (show 0 < 1 - 4 * r by linarith) h1
      have h4 : (1 - 4 * r)⁻¹ ≤ Real.exp (5 * r) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have he := Real.add_one_le_exp (5 * r)
        nlinarith only [hr0, hr, he]
      simpa [one_div] using h3.trans h4
    calc ‖A‖ / (‖psiDenC n x‖ * ‖psiDenC n y‖)
        ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r) /
            ((den0 * (1 - 2 * r)) ^ 2) :=
          div_le_div₀ (by positivity) hA_le hden_pos hden_prod
      _ = (Real.exp r * ((1 - 2 * r) ^ 2)⁻¹) / ((n + 1 : ℕ) : ℝ) := by
          unfold den0
          field_simp [hd0.ne', hd1.ne', show 1 - 2 * r ≠ 0 by linarith]
      _ ≤ (Real.exp r * Real.exp (5 * r)) / ((n + 1 : ℕ) : ℝ) := by
          gcongr
      _ = Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Telescope across coordinates `0, 1, ..., n + 1`
  let mix : ℕ → Fin (n + 1) → ℂ := fun k i => if i.val < k then u i else v i
  have hmix_ball : ∀ k i, InBall n r (mix k i) := fun k i => by
    unfold mix; split_ifs; exact hu i; exact hv i
  have hmix0 : mix 0 = v := by funext i; simp [mix]
  have hmixN : mix (n + 1) = u := by funext i; simp [mix, i.isLt]
  have htele : ∀ k ≤ n + 1,
      ‖psiK (n := n) (𝕜 := ℂ) (mix k) - psiK (n := n) (𝕜 := ℂ) v‖ ≤
        (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) *
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) => i.val < k), ‖u i - v i‖ := by
    intro k
    induction k with
    | zero => intro _; rw [hmix0, sub_self, norm_zero]; simp
    | succ k ih =>
      intro hk
      let j : Fin (n + 1) := ⟨k, hk⟩
      have hstep_k := hstep (mix (k + 1)) (mix k) j (hmix_ball (k + 1)) (hmix_ball k) fun i hi => by
        unfold mix
        have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < k
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
      have hmj : mix (k + 1) j = u j := by simp [mix, j]
      have hmj' : mix k j = v j := by simp [mix, j]
      rw [hmj, hmj'] at hstep_k
      have hfilt : univ.filter (fun i : Fin (n + 1) => i.val < k + 1) =
          insert j (univ.filter (fun i : Fin (n + 1) => i.val < k)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]; omega
      have hj_not : j ∉ univ.filter (fun i : Fin (n + 1) => i.val < k) := by simp [j]
      rw [hfilt, Finset.sum_insert hj_not, mul_add]
      calc ‖psiK (mix (k + 1)) - psiK v‖
          ≤ ‖psiK (mix (k + 1)) - psiK (mix k)‖ + ‖psiK (mix k) - psiK v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add hstep_k (ih (by omega))
  have hfin := htele (n + 1) le_rfl
  rw [hmixN] at hfin
  have hfilt : univ.filter (fun i : Fin (n + 1) => i.val < n + 1) = univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rwa [hfilt] at hfin

/-- `fullV` Lipschitz bound when every internal level `0..h` of both inputs stays in `D_r`. -/
theorem fullV_lip_ball (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100) :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → ℂ),
      (∀ (k : ℕ) (p : Pos n), p.length + k = h →
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) ∧
        InBall n r (fullV (𝕜 := ℂ) k (fun δ => t₂ (p ++ δ)))) →
      ‖fullV (𝕜 := ℂ) h t₁ - fullV (𝕜 := ℂ) h t₂‖ ≤
        (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ h *
          ∑ s ∈ leaves (PTree.full h : PTree n), ‖t₁ s - t₂ s‖ := by
  intro h
  induction h with
  | zero =>
    intro t₁ t₂ _
    simp [fullV, PTree.full, leaves]
  | succ h ih =>
    intro t₁ t₂ hball
    have hch1 : ∀ i : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ))) := fun i =>
      (hball h [i] (by simp; omega)).1
    have hch2 : ∀ i : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₂ (i :: δ))) := fun i =>
      (hball h [i] (by simp; omega)).2
    have hlip := psiK_lip_ball hd hr0 hr _ _ hch1 hch2
    have hsub : ∀ i : Fin (n + 1),
        ‖fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ)) - fullV (𝕜 := ℂ) h (fun δ => t₂ (i :: δ))‖ ≤
          (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ h *
            ∑ s ∈ leaves (PTree.full h : PTree n), ‖t₁ (i :: s) - t₂ (i :: s)‖ := fun i =>
      ih (fun δ => t₁ (i :: δ)) (fun δ => t₂ (i :: δ)) fun k p hkp =>
        by simpa [List.cons_append] using hball k (i :: p) (by simp; omega)
    have hleaves : ∑ s ∈ leaves (PTree.full (h + 1) : PTree n), ‖t₁ s - t₂ s‖ =
        ∑ i : Fin (n + 1), ∑ s ∈ leaves (PTree.full h : PTree n), ‖t₁ (i :: s) - t₂ (i :: s)‖ := by
      simp only [PTree.full, leaves]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hcons⟩ := Finset.mem_image.mp hx2
        exact hij (List.cons.inj hcons).1.symm
    calc ‖fullV (𝕜 := ℂ) (h + 1) t₁ - fullV (𝕜 := ℂ) (h + 1) t₂‖
        ≤ (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) *
            ∑ i : Fin (n + 1),
              ‖fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ)) - fullV (𝕜 := ℂ) h (fun δ => t₂ (i :: δ))‖ := hlip
      _ ≤ (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) *
            ∑ i : Fin (n + 1),
              ((Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ h *
                ∑ s ∈ leaves (PTree.full h : PTree n), ‖t₁ (i :: s) - t₂ (i :: s)‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsub i) (by positivity)
      _ = (Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ)) ^ (h + 1) *
            ∑ s ∈ leaves (PTree.full (h + 1) : PTree n), ‖t₁ s - t₂ s‖ := by
          rw [← Finset.mul_sum, ← hleaves, pow_succ', mul_assoc]

/-! ### Exact factored perturbation of `k2F` and `blkA` relative to neutrality -/

private lemma fullV_bK_real (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ) (τ : Pos n → Bool),
      ∃ y : ℝ, fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (τ δ)) = (y : ℂ) ∧
        fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (τ δ)) = y ∧ 0 ≤ y ∧ y ≤ 1
  | 0, τ => by
      cases h : τ []
      · exact ⟨0, by simp [fullV, bK, h], by simp [fullV, bK, h], le_rfl, zero_le_one⟩
      · exact ⟨1, by simp [fullV, bK, h], by simp [fullV, bK, h], zero_le_one, le_rfl⟩
  | h + 1, τ => by
      choose y hC hR hy0 hy1 using fun i => fullV_bK_real hd h (fun δ => τ (i :: δ))
      have hlive := P8.live_psi hd y fun i => ⟨hy0 i, hy1 i⟩
      refine ⟨psiK (𝕜 := ℝ) y, ?_, ?_, hlive.1, hlive.lt.le⟩
      · simp only [fullV, hC, psiK]; push_cast; rfl
      · simp only [fullV, hR]

private lemma fullV_pN_eq (hd : 2 ≤ n + 1) :
    ∀ h : ℕ, fullV (𝕜 := ℝ) h (fun _ : Pos n => pN n) = pN n
  | 0 => rfl
  | h + 1 => by
      simp only [fullV, fullV_pN_eq hd h]
      have hfix := SCAng.fwd_fixed hd
      simpa [psiK, SCAng.fwd, pN, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hfix

/-- Relative perturbation factor `Φ` such that `k2F h t τ j s = k2F h p* τ j s * Φ` on `D_r`. -/
private def k2Phi (h : ℕ) (t : Pos n → ℂ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n) : ℂ :=
  let a := fullV (𝕜 := ℂ) (h + 1) t
  let c : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))
  let p : ℂ := ((pN n : ℝ) : ℂ)
  let q : ℂ := ((1 - pN n : ℝ) : ℂ)
  let P2 : ℂ := ∏ k : Fin (n + 1),
    ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q
  let D0 : ℂ := q + p * P2
  let D : ℂ := (1 - a) + a * P2 * ∏ k : Fin (n + 1), (q / (1 - c k))
  (a / p) * ((1 - a) / q) * (q / (1 - c j)) *
    (∏ k ∈ univ.filter (· < j), (q / (1 - c k))) * (D0 / D)

private lemma k2F_eq_neut_mul_k2Phi (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (h : ℕ) (t : Pos n → ℂ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (_ha : InBall n r (fullV (𝕜 := ℂ) (h + 1) t))
    (hc : ∀ k : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t (k :: δ)))) :
    k2F (𝕜 := ℂ) h t τ j s =
      ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j s : ℝ) : ℂ) * k2Phi h t τ j s := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < pN n := by unfold pN; positivity
  have hq_pos : (0 : ℝ) < 1 - pN n := by rw [one_sub_pN_eq]; exact div_pos hd1 hd0
  have hp_ne : ((pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hq_ne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set a := fullV (𝕜 := ℂ) (h + 1) t
  set c : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))
  have hc_ne : ∀ k, (1 : ℂ) - c k ≠ 0 := fun k => by
    have hrel := rel_err_inBall hd (hc k)
    have hfac : (1 : ℂ) - c k = ((1 - pN n : ℝ) : ℂ) *
        (1 + (((pN n : ℝ) : ℂ) - c k) / ((1 - pN n : ℝ) : ℂ)) := by
      field_simp [hq_ne]; push_cast; ring
    rw [hfac]
    refine mul_ne_zero hq_ne ?_
    intro h0
    have h1 : ‖(((pN n : ℝ) : ℂ) - c k) / ((1 - pN n : ℝ) : ℂ)‖ = 1 := by
      have : (((pN n : ℝ) : ℂ) - c k) / ((1 - pN n : ℝ) : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    have hle : r / (((n + 1 : ℕ) : ℝ) - 1) ≤ r := div_le_self hr0 (by linarith)
    linarith only [h1, hrel, hle, hr]
  choose b1 h1C h1R h10 h11 using fun k => fullV_bK_real hd h (fun δ => τ (k :: δ))
  choose b2 h2C h2R h20 h21 using fun k =>
    fullV_bK_real hd h (fun δ => Function.update τ s true (k :: δ))
  have hhK1 : ∀ k, hK (𝕜 := ℂ) h t τ k =
      ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ) * (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := fun k => by
    unfold hK
    change (1 - fullV (𝕜 := ℂ) h (fun δ => bK (τ (k :: δ)))) / (1 - c k) = _
    rw [h1C k]
    have hq' : (1 : ℂ) - (pN n : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    push_cast; field_simp [hq', hc_ne k]
  have hhK2 : ∀ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k =
      ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ) * (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := fun k => by
    unfold hK
    change (1 - fullV (𝕜 := ℂ) h (fun δ => bK (Function.update τ s true (k :: δ)))) / (1 - c k) = _
    rw [h2C k]
    have hq' : (1 : ℂ) - (pN n : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    push_cast; field_simp [hq', hc_ne k]
  have hD0_pos : (0 : ℝ) < (1 - pN n) +
      pN n * ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n) := by
    have hprod_nn : 0 ≤ ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n) :=
      Finset.prod_nonneg fun k _ => div_nonneg (by linarith [h21 k]) hq_pos.le
    linarith [mul_nonneg hp_pos.le hprod_nn]
  have hD0_ne : (((1 - pN n : ℝ) : ℂ) + ((pN n : ℝ) : ℂ) *
      ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hD0_pos.ne'
  -- Check denominator `D ≠ 0`
  have hD_eq : (1 - a) + a * ∏ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k =
      (1 - a) + a * (∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) *
        ∏ k : Fin (n + 1), (((1 - pN n : ℝ) : ℂ) / (1 - c k)) := by
    simp_rw [hhK2, Finset.prod_mul_distrib, mul_assoc]
  -- Simplify `k2F (𝕜 := ℝ) h (fun _ => pN n)`
  have hneut : ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j s : ℝ) : ℂ) =
      -(((pN n : ℝ) : ℂ) * ((1 - pN n : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) *
        (∏ k ∈ univ.filter (· < j), ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) /
        (((1 - pN n : ℝ) : ℂ) + ((pN n : ℝ) : ℂ) *
          ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)) := by
    unfold k2F hK
    simp only [fullV_pN_eq hd, h1R, h2R]
    push_cast
    rfl
  rw [hneut]
  unfold k2F k2Phi
  change -(a * (1 - a) / (1 - c j)) * (∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h t τ k) /
      ((1 - a) + a * ∏ k, hK (𝕜 := ℂ) h t (Function.update τ s true) k) = _
  rw [hD_eq]
  simp_rw [hhK1, Finset.prod_mul_distrib]
  simp only [h2R]
  have h1q : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((1 - pN n : ℝ) : ℂ) := by push_cast; rfl
  set P1 : ℂ := ∏ k ∈ univ.filter (· < j), ((1 - b1 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)
  set P2 : ℂ := ∏ k : Fin (n + 1), ((1 - b2 k : ℝ) : ℂ) / ((1 - pN n : ℝ) : ℂ)
  set R1 : ℂ := ∏ k ∈ univ.filter (· < j), (((1 - pN n : ℝ) : ℂ) / (1 - c k))
  set R2 : ℂ := ∏ k : Fin (n + 1), (((1 - pN n : ℝ) : ℂ) / (1 - c k))
  set q : ℂ := ((1 - pN n : ℝ) : ℂ)
  set p : ℂ := ((pN n : ℝ) : ℂ)
  set D : ℂ := (1 - a) + a * P2 * R2
  set D0 : ℂ := q + p * P2
  change -(a * (1 - a) / (1 - c j)) * (P1 * R1) / D =
    (-(p * q / q) * P1 / D0) * ((a / p) * ((1 - a) / q) * (q / (1 - c j)) * R1 * (D0 / D))
  by_cases hD : D = 0
  · rw [hD]; simp
  · field_simp [hp_ne, hq_ne, hc_ne j, hD0_ne, hD]

/-- Uniform norm bound and Lipschitz difference bound on `k2Phi` over `D_r` (`r ≤ 1 / 100`). -/
private lemma k2Phi_bounds (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (h : ℕ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (t₁ t₂ : Pos n → ℂ)
    (ha₁ : InBall n r (fullV (𝕜 := ℂ) (h + 1) t₁))
    (hc₁ : ∀ k : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))))
    (ha₂ : InBall n r (fullV (𝕜 := ℂ) (h + 1) t₂))
    (hc₂ : ∀ k : Fin (n + 1), InBall n r (fullV (𝕜 := ℂ) h (fun δ => t₂ (k :: δ)))) :
    ‖k2Phi h t₁ τ j s‖ ≤ Real.exp (12 * r) ∧
    ‖k2Phi h t₁ τ j s - k2Phi h t₂ τ j s‖ ≤
      32 * (((n + 1 : ℕ) : ℝ) * ‖fullV (𝕜 := ℂ) (h + 1) t₁ - fullV (𝕜 := ℂ) (h + 1) t₂‖ +
        ∑ k : Fin (n + 1),
          ‖fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ)) - fullV (𝕜 := ℂ) h (fun δ => t₂ (k :: δ))‖) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < pN n := by unfold pN; positivity
  have hq_pos : (0 : ℝ) < 1 - pN n := by rw [one_sub_pN_eq]; exact div_pos hd1 hd0
  have hq_ge : (1 / 2 : ℝ) ≤ 1 - pN n := by
    rw [one_sub_pN_eq, le_div_iff₀ hd0]; linarith
  have hq_ne : ((1 - pN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set p : ℂ := ((pN n : ℝ) : ℂ)
  set q : ℂ := ((1 - pN n : ℝ) : ℂ)
  set a₁ := fullV (𝕜 := ℂ) (h + 1) t₁
  set a₂ := fullV (𝕜 := ℂ) (h + 1) t₂
  set c₁ : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t₁ (k :: δ))
  set c₂ : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t₂ (k :: δ))
  -- Helper estimates for any `(a, c)` in `D_r`
  have hcomp : ∀ (a : ℂ) (c : Fin (n + 1) → ℂ), InBall n r a → (∀ k, InBall n r (c k)) →
      let R1 := ∏ k ∈ univ.filter (· < j), (q / (1 - c k))
      let R2 := ∏ k : Fin (n + 1), (q / (1 - c k))
      ‖a / p - 1‖ ≤ r ∧
      ‖(1 - a) / q - 1‖ ≤ r ∧
      (∀ k, ‖q / (1 - c k) - 1‖ ≤ 2 * r / (((n + 1 : ℕ) : ℝ) - 1) ∧
        ‖q / (1 - c k)‖ ≤ Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) ∧ (1 : ℂ) - c k ≠ 0) ∧
      ‖R1‖ ≤ Real.exp (2 * r) ∧
      ‖(a / p) * R2 - 1‖ ≤ 6 * r := by
    intro a c ha hc
    dsimp only
    have ha_rel : ‖a / p - 1‖ ≤ r := by
      have hp_ne : p ≠ 0 := by unfold p; exact_mod_cast hp_pos.ne'
      rw [show a / p - 1 = (a - p) / p by field_simp [hp_ne], norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hp_pos]
      unfold pN
      rw [div_div_eq_mul_div, div_one, mul_comm]
      exact (le_div_iff₀' hd0).mp ha
    have h1a_rel : ‖(1 - a) / q - 1‖ ≤ r := by
      have h1 : (1 - a) / q - 1 = (p - a) / q := by
        field_simp [hq_ne]; push_cast [p, q]; ring
      rw [h1]
      exact (rel_err_inBall hd ha).trans (div_le_self hr0 (by linarith))
    have hc_item : ∀ k, ‖q / (1 - c k) - 1‖ ≤ 2 * r / (((n + 1 : ℕ) : ℝ) - 1) ∧
        ‖q / (1 - c k)‖ ≤ Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) ∧ (1 : ℂ) - c k ≠ 0 := by
      intro k
      set ε := (p - c k) / q
      have hε : ‖ε‖ ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := rel_err_inBall hd (hc k)
      have hε_tiny : ‖ε‖ ≤ 1 / 100 := hε.trans ((div_le_self hr0 (by linarith)).trans hr)
      have hfac : 1 - c k = q * (1 + ε) := by
        unfold ε; field_simp [hq_ne]; push_cast [p, q]; ring
      have h1ε_lo : 1 - ‖ε‖ ≤ ‖1 + ε‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-ε)
        rw [sub_neg_eq_add, norm_neg, norm_one] at this; exact this
      have h1ε_pos : 0 < ‖1 + ε‖ := by linarith
      have hne : 1 - c k ≠ 0 := by rw [hfac]; exact mul_ne_zero hq_ne (norm_pos_iff.mp h1ε_pos)
      have hqdiv : q / (1 - c k) - 1 = (-ε) / (1 + ε) := by
        rw [hfac]; field_simp [hq_ne, norm_pos_iff.mp h1ε_pos]; ring
      have hsub_le : ‖q / (1 - c k) - 1‖ ≤ 2 * r / (((n + 1 : ℕ) : ℝ) - 1) := by
        rw [hqdiv, norm_div, norm_neg, div_le_iff₀ h1ε_pos]
        have h2 : (1 / 2 : ℝ) ≤ ‖1 + ε‖ := by linarith
        calc ‖ε‖ ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := hε
          _ = (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) * (1 / 2) := by ring
          _ ≤ (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) * ‖1 + ε‖ :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have hnorm_le : ‖q / (1 - c k)‖ ≤ Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) := by
        have htri : ‖q / (1 - c k)‖ ≤ 1 + ‖q / (1 - c k) - 1‖ := by
          have := norm_add_le (1 : ℂ) (q / (1 - c k) - 1)
          simpa using this
        have he := Real.add_one_le_exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1))
        linarith only [htri, hsub_le, he]
      exact ⟨hsub_le, hnorm_le, hne⟩
    have hR1 : ‖∏ k ∈ univ.filter (· < j), (q / (1 - c k))‖ ≤ Real.exp (2 * r) := by
      rw [norm_prod]
      have hcard : (univ.filter (· < j)).card ≤ n := by
        have hsub : univ.filter (· < j) ⊆ univ.erase j := fun k hk =>
          mem_erase.mpr ⟨(mem_filter.mp hk).2.ne, mem_univ _⟩
        exact (Finset.card_le_card hsub).trans (by simp [card_erase_of_mem (mem_univ j)])
      calc ∏ k ∈ univ.filter (· < j), ‖q / (1 - c k)‖
          ≤ ∏ _k ∈ univ.filter (· < j), Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => (hc_item k).2.1
        _ = Real.exp ((univ.filter (· < j)).card * (2 * r / (((n + 1 : ℕ) : ℝ) - 1))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * r) := Real.exp_le_exp.mpr <| by
            have hle : ((univ.filter (· < j)).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by
              have : ((univ.filter (· < j)).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
              have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
              linarith
            calc ((univ.filter (· < j)).card : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1))
                ≤ (((n + 1 : ℕ) : ℝ) - 1) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = 2 * r := mul_div_cancel₀ _ hd1.ne'
    have hR2_sub : ‖(∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ ≤ 8 * r := by
      have h1 : ∏ k : Fin (n + 1), (q / (1 - c k)) =
          ∏ k : Fin (n + 1), (1 + (q / (1 - c k) - 1)) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [h1]
      refine (prod_one_add_sub_one_le _ _).trans ?_
      have hsum : ∑ k : Fin (n + 1), ‖q / (1 - c k) - 1‖ ≤ 4 * r := by
        calc ∑ k : Fin (n + 1), ‖q / (1 - c k) - 1‖
            ≤ ∑ _k : Fin (n + 1), (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
              Finset.sum_le_sum fun k _ => (hc_item k).1
          _ = ((n + 1 : ℕ) : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 4 * r := by
              rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
      exact (sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1).trans
        ((exp_sub_one_le_two_mul (by linarith) (by linarith)).trans (by linarith))
    have haR2 : ‖(a / p) * (∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ ≤ 6 * r := by
      -- Tighter bound on `R2 - 1` (`4.2 * r` via `exp(4r) - 1 ≤ 4.2 * r` for `r ≤ 1/100`)
      have hsum : ∑ k : Fin (n + 1), ‖q / (1 - c k) - 1‖ ≤ 4 * r := by
        calc ∑ k : Fin (n + 1), ‖q / (1 - c k) - 1‖
            ≤ ∑ _k : Fin (n + 1), (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
              Finset.sum_le_sum fun k _ => (hc_item k).1
          _ = ((n + 1 : ℕ) : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 4 * r := by
              rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
      have hexp4 : Real.exp (4 * r) - 1 ≤ 4.5 * r := by
        have hb := Real.exp_bound (x := 4 * r) (n := 2) (by rw [abs_of_nonneg (by linarith)]; linarith) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, zero_add, Nat.cast_one, div_one,
          abs_of_nonneg (show 0 ≤ 4 * r by linarith), Nat.succ_eq_add_one] at hb
        norm_num at hb
        rw [abs_le] at hb
        nlinarith only [hr0, hr, hb.2]
      have hR2_tight : ‖(∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ ≤ 4.5 * r := by
        have h1 : ∏ k : Fin (n + 1), (q / (1 - c k)) =
            ∏ k : Fin (n + 1), (1 + (q / (1 - c k) - 1)) :=
          Finset.prod_congr rfl fun k _ => by ring
        rw [h1]
        exact (prod_one_add_sub_one_le _ _).trans
          ((sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1).trans hexp4)
      have hsplit : (a / p) * (∏ k : Fin (n + 1), (q / (1 - c k))) - 1 =
          (a / p - 1) + ((∏ k : Fin (n + 1), (q / (1 - c k))) - 1) +
            (a / p - 1) * ((∏ k : Fin (n + 1), (q / (1 - c k))) - 1) := by ring
      rw [hsplit]
      have htri : ‖(a / p - 1) + ((∏ k : Fin (n + 1), (q / (1 - c k))) - 1) +
          (a / p - 1) * ((∏ k : Fin (n + 1), (q / (1 - c k))) - 1)‖ ≤
          ‖a / p - 1‖ + ‖(∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ +
          ‖a / p - 1‖ * ‖(∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        rw [norm_mul]
      have hnn1 : 0 ≤ ‖a / p - 1‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖(∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ := norm_nonneg _
      nlinarith only [htri, ha_rel, hR2_tight, hnn1, hnn2, hr0, hr]
    exact ⟨ha_rel, h1a_rel, hc_item, hR1, haR2⟩
  -- Nonnegative real weights `A = 1 - pN`, `B = pN * P2_real` in `D0 = A + B`
  choose b2 h2C h2R h20 h21 using fun k =>
    fullV_bK_real hd h (fun δ => Function.update τ s true (k :: δ))
  set P2R : ℝ := ∏ k : Fin (n + 1), (1 - b2 k) / (1 - pN n)
  have hP2R_nn : 0 ≤ P2R := Finset.prod_nonneg fun k _ => div_nonneg (by linarith [h21 k]) hq_pos.le
  set A_w : ℝ := 1 - pN n
  set B_w : ℝ := pN n * P2R
  have hA_pos : 0 < A_w := hq_pos
  have hB_nn : 0 ≤ B_w := mul_nonneg hp_pos.le hP2R_nn
  set D0R : ℝ := A_w + B_w
  have hD0R_pos : 0 < D0R := by linarith
  have hP2_cast : (∏ k : Fin (n + 1),
      ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) =
      (P2R : ℂ) := by
    unfold P2R q; simp_rw [h2R]; push_cast; rfl
  have hD0_cast : q + p * (P2R : ℂ) = (D0R : ℂ) := by
    unfold D0R A_w B_w q p; push_cast; rfl
  -- Denominator ratio bound `‖D / D0 - 1‖ ≤ 6 * r` and `‖D0 / D‖ ≤ exp (7 * r)`
  have hD_ratio : ∀ (a : ℂ) (c : Fin (n + 1) → ℂ), InBall n r a → (∀ k, InBall n r (c k)) →
      let D := (1 - a) + a * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c k))
      ‖D / (D0R : ℂ) - 1‖ ≤ 6 * r ∧ ‖(D0R : ℂ) / D‖ ≤ Real.exp (7 * r) ∧ D ≠ 0 := by
    intro a c ha hc
    dsimp only
    obtain ⟨_, h1a, _, _, haR2⟩ := hcomp a c ha hc
    set D := (1 - a) + a * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c k))
    have hp_ne : p ≠ 0 := by unfold p; exact_mod_cast hp_pos.ne'
    have hD_sub : D - (D0R : ℂ) =
        (A_w : ℂ) * ((1 - a) / q - 1) +
        (B_w : ℂ) * ((a / p) * (∏ k : Fin (n + 1), (q / (1 - c k))) - 1) := by
      have hA_eq : (A_w : ℂ) = q := rfl
      have hB_eq : (B_w : ℂ) = p * (P2R : ℂ) := by unfold B_w p; push_cast; rfl
      rw [← hD0_cast, hA_eq, hB_eq]
      unfold D
      field_simp [hp_ne, hq_ne]; ring
    have hD_err : ‖D - (D0R : ℂ)‖ ≤ 6 * r * D0R := by
      rw [hD_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hA_pos, abs_of_nonneg hB_nn]
      have h1 : A_w * ‖(1 - a) / q - 1‖ ≤ A_w * (6 * r) :=
        mul_le_mul_of_nonneg_left (h1a.trans (by linarith)) hA_pos.le
      have h2 : B_w * ‖(a / p) * (∏ k : Fin (n + 1), (q / (1 - c k))) - 1‖ ≤ B_w * (6 * r) :=
        mul_le_mul_of_nonneg_left haR2 hB_nn
      unfold D0R; linarith only [h1, h2]
    have hrat : ‖D / (D0R : ℂ) - 1‖ ≤ 6 * r := by
      have hne : (D0R : ℂ) ≠ 0 := by exact_mod_cast hD0R_pos.ne'
      rw [show D / (D0R : ℂ) - 1 = (D - (D0R : ℂ)) / (D0R : ℂ) by field_simp [hne],
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos,
        div_le_iff₀ hD0R_pos]
      exact hD_err
    have hlow : (1 - 6 * r) * D0R ≤ ‖D‖ := by
      have htri := norm_sub_norm_le (D0R : ℂ) (D0R - D)
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos,
        norm_sub_rev] at htri
      linarith only [htri, hD_err]
    have hD_pos : 0 < ‖D‖ := lt_of_lt_of_le (mul_pos (by linarith) hD0R_pos) hlow
    have hinv : ‖(D0R : ℂ) / D‖ ≤ Real.exp (7 * r) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos,
        div_le_iff₀ hD_pos]
      have h7 : 1 ≤ (1 - 6 * r) * Real.exp (7 * r) := by
        have he := Real.add_one_le_exp (7 * r)
        nlinarith only [hr0, hr, he]
      calc D0R = 1 * D0R := (one_mul _).symm
        _ ≤ ((1 - 6 * r) * Real.exp (7 * r)) * D0R := mul_le_mul_of_nonneg_right h7 hD0R_pos.le
        _ = Real.exp (7 * r) * ((1 - 6 * r) * D0R) := by ring
        _ ≤ Real.exp (7 * r) * ‖D‖ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    exact ⟨hrat, hinv, norm_pos_iff.mp hD_pos⟩
  obtain ⟨ha1_rel, h1a1_rel, hc1_item, hR1_1, _⟩ := hcomp a₁ c₁ ha₁ hc₁
  obtain ⟨ha2_rel, h1a2_rel, hc2_item, hR1_2, _⟩ := hcomp a₂ c₂ ha₂ hc₂
  obtain ⟨_, hD1_inv, hD1_ne⟩ := hD_ratio a₁ c₁ ha₁ hc₁
  obtain ⟨_, hD2_inv, hD2_ne⟩ := hD_ratio a₂ c₂ ha₂ hc₂
  -- Helper: norm of each of the 5 factors of `k2Phi`
  have h5_norm : ∀ (a : ℂ) (c : Fin (n + 1) → ℂ), InBall n r a → (∀ k, InBall n r (c k)) →
      let D := (1 - a) + a * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c k))
      ‖a / p‖ ≤ Real.exp r ∧ ‖(1 - a) / q‖ ≤ Real.exp r ∧
      ‖q / (1 - c j)‖ ≤ Real.exp (2 * r) ∧
      ‖∏ k ∈ univ.filter (· < j), (q / (1 - c k))‖ ≤ Real.exp (2 * r) ∧
      ‖(D0R : ℂ) / D‖ ≤ Real.exp (7 * r) := by
    intro a c ha hc
    obtain ⟨h1, h2, h3, h4, _⟩ := hcomp a c ha hc
    obtain ⟨_, h5, _⟩ := hD_ratio a c ha hc
    refine ⟨?_, ?_, ?_, h4, h5⟩
    · have ht := norm_add_le (1 : ℂ) (a / p - 1)
      simp only [add_sub_cancel, norm_one] at ht
      linarith only [ht, h1, Real.add_one_le_exp r]
    · have ht := norm_add_le (1 : ℂ) ((1 - a) / q - 1)
      simp only [add_sub_cancel, norm_one] at ht
      linarith only [ht, h2, Real.add_one_le_exp r]
    · exact (h3 j).2.1.trans (Real.exp_le_exp.mpr (div_le_self (by linarith only [hr0]) (by linarith only [hd2])))
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5⟩ := h5_norm a₁ c₁ ha₁ hc₁
  obtain ⟨h2_1, h2_2, h2_3, h2_4, h2_5⟩ := h5_norm a₂ c₂ ha₂ hc₂
  -- Goal 1: `‖k2Phi h t₁ τ j s‖ ≤ exp (12 * r)`
  have hPhi1 : ‖k2Phi h t₁ τ j s‖ ≤ Real.exp (12 * r) := by
    unfold k2Phi
    change ‖(a₁ / p) * ((1 - a₁) / q) * (q / (1 - c₁ j)) *
      (∏ k ∈ univ.filter (· < j), (q / (1 - c₁ k))) *
      ((q + p * ∏ k, ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) /
        ((1 - a₁) + a₁ * (∏ k, ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) *
          ∏ k, (q / (1 - c₁ k))))‖ ≤ Real.exp (12 * r)
    rw [hP2_cast, hD0_cast]
    simp only [norm_mul]
    have hq1 := (hc1_item j).2.1.trans (Real.exp_le_exp.mpr (div_le_self (by linarith only [hr0]) (by linarith only [hd2])))
    have hj_tight : ‖q / (1 - c₁ j)‖ ≤ Real.exp (1.5 * r) := by
      set ε := (p - c₁ j) / q
      have hε : ‖ε‖ ≤ r := (rel_err_inBall hd (hc₁ j)).trans (div_le_self hr0 (by linarith only [hd2]))
      have hfac : 1 - c₁ j = q * (1 + ε) := by unfold ε; field_simp [hq_ne]; push_cast [p, q]; ring
      have hlow : 1 - r ≤ ‖1 + ε‖ := by
        have ht := norm_sub_norm_le (1 : ℂ) (-ε)
        rw [sub_neg_eq_add, norm_neg, norm_one] at ht; linarith only [ht, hε]
      rw [hfac, div_mul_eq_div_div, div_self hq_ne, one_div, norm_inv]
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hlow, hr])]
      have he := Real.add_one_le_exp (1.5 * r)
      nlinarith only [hr0, hr, hlow, he]
    have hD_tight : ‖(D0R : ℂ) / ((1 - a₁) + a₁ * (P2R : ℂ) * ∏ k, (q / (1 - c₁ k)))‖ ≤
        Real.exp (6.5 * r) := by
      obtain ⟨hrat, _, hDne⟩ := hD_ratio a₁ c₁ ha₁ hc₁
      set D := (1 - a₁) + a₁ * (P2R : ℂ) * ∏ k, (q / (1 - c₁ k))
      have hlow : (1 - 6 * r) * D0R ≤ ‖D‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (1 - D / (D0R : ℂ))
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
        have h1 : 1 - 6 * r ≤ ‖D / (D0R : ℂ)‖ := by linarith only [htri, hrat]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos,
          le_div_iff₀ hD0R_pos] at h1
        exact h1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos,
        div_le_iff₀ (norm_pos_iff.mpr hDne)]
      have he := Real.add_one_le_exp (6.5 * r)
      have h1 : 1 ≤ (1 - 6 * r) * Real.exp (6.5 * r) := by nlinarith only [hr0, hr, he]
      calc D0R = 1 * D0R := (one_mul _).symm
        _ ≤ ((1 - 6 * r) * Real.exp (6.5 * r)) * D0R := mul_le_mul_of_nonneg_right h1 hD0R_pos.le
        _ = Real.exp (6.5 * r) * ((1 - 6 * r) * D0R) := by ring
        _ ≤ Real.exp (6.5 * r) * ‖D‖ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    calc ‖a₁ / p‖ * ‖(1 - a₁) / q‖ * ‖q / (1 - c₁ j)‖ *
          ‖∏ k ∈ univ.filter (· < j), (q / (1 - c₁ k))‖ *
          ‖(D0R : ℂ) / ((1 - a₁) + a₁ * (P2R : ℂ) * ∏ k, (q / (1 - c₁ k)))‖
        ≤ Real.exp r * Real.exp r * Real.exp (1.5 * r) * Real.exp (2 * r) * Real.exp (6.5 * r) := by
          gcongr
      _ = Real.exp (12 * r) := by
          simp only [← Real.exp_add]; congr 1; ring
  -- Goal 2: Difference bound `‖k2Phi t₁ - k2Phi t₂‖ ≤ 32 * (d * ‖a₁ - a₂‖ + ∑ k, ‖c₁ k - c₂ k‖)`
  refine ⟨hPhi1, ?_⟩
  set δa : ℝ := ((n + 1 : ℕ) : ℝ) * ‖a₁ - a₂‖
  set δc : ℝ := ∑ k : Fin (n + 1), ‖c₁ k - c₂ k‖
  have hδa0 : 0 ≤ δa := by positivity
  have hδc0 : 0 ≤ δc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Per-factor differences
  have hd_f1 : ‖a₁ / p - a₂ / p‖ = δa := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
    unfold pN δa; rw [div_div_eq_mul_div, div_one, mul_comm]
  have hd_f2 : ‖(1 - a₁) / q - (1 - a₂) / q‖ ≤ δa := by
    rw [← sub_div, show (1 - a₁) - (1 - a₂) = a₂ - a₁ by ring, norm_div, norm_sub_rev,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    calc ‖a₁ - a₂‖ / (1 - pN n) ≤ ‖a₁ - a₂‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hq_ge
      _ = 2 * ‖a₁ - a₂‖ := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖a₁ - a₂‖ := mul_le_mul_of_nonneg_right hd2 (norm_nonneg _)
  have hd_qck : ∀ k, ‖q / (1 - c₁ k) - q / (1 - c₂ k)‖ ≤ 3 * ‖c₁ k - c₂ k‖ := fun k => by
    have hne1 := (hc1_item k).2.2
    have hne2 := (hc2_item k).2.2
    have hsub : q / (1 - c₁ k) - q / (1 - c₂ k) =
        (q / (1 - c₁ k)) * (q / (1 - c₂ k)) * ((c₁ k - c₂ k) / q) := by
      field_simp [hq_ne, hne1, hne2]; ring
    have hnd : ‖(c₁ k - c₂ k) / q‖ = ‖c₁ k - c₂ k‖ / (1 - pN n) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    rw [hsub, norm_mul, norm_mul, hnd]
    have hq1 : ‖q / (1 - c₁ k)‖ ≤ Real.exp (2 * r) :=
      (hc1_item k).2.1.trans (Real.exp_le_exp.mpr (div_le_self (by linarith only [hr0]) (by linarith only [hd2])))
    have hq2 : ‖q / (1 - c₂ k)‖ ≤ Real.exp (2 * r) :=
      (hc2_item k).2.1.trans (Real.exp_le_exp.mpr (div_le_self (by linarith only [hr0]) (by linarith only [hd2])))
    have he4 : Real.exp (2 * r) * Real.exp (2 * r) ≤ 3 / 2 := by
      rw [← Real.exp_add]
      have h1 := exp_sub_one_le_two_mul (show 0 ≤ 2 * r + 2 * r by linarith only [hr0]) (by linarith only [hr])
      linarith only [h1, hr]
    calc ‖q / (1 - c₁ k)‖ * ‖q / (1 - c₂ k)‖ * (‖c₁ k - c₂ k‖ / (1 - pN n))
        ≤ (3 / 2) * (‖c₁ k - c₂ k‖ / (1 / 2)) :=
          mul_le_mul ((mul_le_mul hq1 hq2 (norm_nonneg _) (Real.exp_pos _).le).trans he4)
            (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hq_ge)
            (by positivity) (by norm_num)
      _ = 3 * ‖c₁ k - c₂ k‖ := by ring
  have hd_f3 : ‖q / (1 - c₁ j) - q / (1 - c₂ j)‖ ≤ 3 * δc :=
    (hd_qck j).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k => ‖c₁ k - c₂ k‖) (fun _ _ => norm_nonneg _) (mem_univ j))
      (by norm_num))
  have hprod_diff : ∀ (S : Finset (Fin (n + 1))),
      ‖∏ k ∈ S, (q / (1 - c₁ k)) - ∏ k ∈ S, (q / (1 - c₂ k))‖ ≤ 4 * δc := by
    intro S
    set M := Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1))
    have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
    have h1 := prod_norm_sub_le S (fun k => q / (1 - c₁ k)) (fun k => q / (1 - c₂ k)) hM1
      (fun k _ => (hc1_item k).2.1) (fun k _ => (hc2_item k).2.1)
    have hMS : M ^ S.card ≤ Real.exp (4 * r) := by
      unfold M
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hSc : (S.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans (by simp)
      calc (S.card : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1))
          ≤ ((n + 1 : ℕ) : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hSc (by positivity)
        _ ≤ 4 * r := by rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
    have he4 : Real.exp (4 * r) ≤ 4 / 3 := by
      have h1 := exp_sub_one_le_two_mul (show 0 ≤ 4 * r by linarith only [hr0]) (by linarith only [hr])
      linarith only [h1, hr]
    have hsum_le : ∑ k ∈ S, ‖q / (1 - c₁ k) - q / (1 - c₂ k)‖ ≤ 3 * δc := by
      calc ∑ k ∈ S, ‖q / (1 - c₁ k) - q / (1 - c₂ k)‖
          ≤ ∑ k ∈ S, (3 * ‖c₁ k - c₂ k‖) := Finset.sum_le_sum fun k _ => hd_qck k
        _ = 3 * ∑ k ∈ S, ‖c₁ k - c₂ k‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * δc := mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _) (by norm_num)
    calc _ ≤ M ^ S.card * ∑ k ∈ S, ‖q / (1 - c₁ k) - q / (1 - c₂ k)‖ := h1
      _ ≤ (4 / 3) * (3 * δc) :=
          mul_le_mul (hMS.trans he4) hsum_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      _ = 4 * δc := by ring
  have hd_f4 : ‖∏ k ∈ univ.filter (· < j), (q / (1 - c₁ k)) -
      ∏ k ∈ univ.filter (· < j), (q / (1 - c₂ k))‖ ≤ 4 * δc := hprod_diff _
  -- Denominator difference `‖D0 / D1 - D0 / D2‖ ≤ 10 * (δa + δc)`
  set D1 : ℂ := (1 - a₁) + a₁ * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c₁ k))
  set D2 : ℂ := (1 - a₂) + a₂ * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c₂ k))
  have hd_f5 : ‖(D0R : ℂ) / D1 - (D0R : ℂ) / D2‖ ≤ 10 * (δa + δc) := by
    have hp_ne : p ≠ 0 := by unfold p; exact_mod_cast hp_pos.ne'
    have hD0_ne : (D0R : ℂ) ≠ 0 := by exact_mod_cast hD0R_pos.ne'
    have hD_diff : D2 - D1 =
        (A_w : ℂ) * ((1 - a₂) / q - (1 - a₁) / q) +
        (B_w : ℂ) * ((a₂ / p) * (∏ k, (q / (1 - c₂ k))) - (a₁ / p) * (∏ k, (q / (1 - c₁ k)))) := by
      have hA_eq : (A_w : ℂ) = q := rfl
      have hB_eq : (B_w : ℂ) = p * (P2R : ℂ) := by unfold B_w p; push_cast; rfl
      rw [hA_eq, hB_eq]
      unfold D1 D2
      field_simp [hp_ne, hq_ne]; ring
    have hR2_norm : ‖∏ k : Fin (n + 1), (q / (1 - c₁ k))‖ ≤ Real.exp (4 * r) := by
      rw [norm_prod]
      calc ∏ k : Fin (n + 1), ‖q / (1 - c₁ k)‖
          ≤ ∏ _k : Fin (n + 1), Real.exp (2 * r / (((n + 1 : ℕ) : ℝ) - 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => (hc1_item k).2.1
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (2 * r / (((n + 1 : ℕ) : ℝ) - 1))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        _ ≤ Real.exp (4 * r) := Real.exp_le_exp.mpr <| by
            rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
    have hB_diff : ‖(a₂ / p) * (∏ k, (q / (1 - c₂ k))) - (a₁ / p) * (∏ k, (q / (1 - c₁ k)))‖ ≤
        2 * δa + 5 * δc := by
      have hsp : (a₂ / p) * (∏ k, (q / (1 - c₂ k))) - (a₁ / p) * (∏ k, (q / (1 - c₁ k))) =
          (a₂ / p - a₁ / p) * (∏ k, (q / (1 - c₁ k))) +
          (a₂ / p) * ((∏ k, (q / (1 - c₂ k))) - (∏ k, (q / (1 - c₁ k)))) := by ring
      rw [hsp]
      have h1 : ‖a₂ / p - a₁ / p‖ = δa := by rw [norm_sub_rev]; exact hd_f1
      have h2 : ‖∏ k, (q / (1 - c₂ k)) - ∏ k, (q / (1 - c₁ k))‖ ≤ 4 * δc := by
        rw [norm_sub_rev]; exact hprod_diff univ
      have he4 : Real.exp (4 * r) ≤ 2 := by
        have h3 := exp_sub_one_le_two_mul (show 0 ≤ 4 * r by linarith only [hr0]) (by linarith only [hr])
        linarith only [h3, hr]
      have he1 : Real.exp r ≤ 5 / 4 := by
        have h3 := exp_sub_one_le_two_mul hr0 (by linarith only [hr])
        linarith only [h3, hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, h1]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hR2_norm.trans he4) hδa0 |>.trans (by linarith only [hδa0]))
        ((mul_le_mul (h2_1.trans he1) h2 (norm_nonneg _) (by norm_num)).trans (by linarith only [hδc0]))
    have hD_diff_le : ‖D2 - D1‖ ≤ D0R * (2 * δa + 5 * δc) := by
      rw [hD_diff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hA_pos, abs_of_nonneg hB_nn, norm_sub_rev]
      have h1 : A_w * ‖(1 - a₁) / q - (1 - a₂) / q‖ ≤ A_w * (2 * δa + 5 * δc) :=
        mul_le_mul_of_nonneg_left (hd_f2.trans (by linarith only [hδa0, hδc0])) hA_pos.le
      have h2 : B_w * ‖(a₂ / p) * (∏ k, (q / (1 - c₂ k))) - (a₁ / p) * (∏ k, (q / (1 - c₁ k)))‖ ≤
          B_w * (2 * δa + 5 * δc) := mul_le_mul_of_nonneg_left hB_diff hB_nn
      unfold D0R; linarith only [h1, h2]
    have hquot : (D0R : ℂ) / D1 - (D0R : ℂ) / D2 =
        ((D0R : ℂ) / D1) * ((D0R : ℂ) / D2) * ((D2 - D1) / (D0R : ℂ)) := by
      field_simp [hD1_ne, hD2_ne, hD0_ne]
    have hnd : ‖(D2 - D1) / (D0R : ℂ)‖ = ‖D2 - D1‖ / D0R := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0R_pos]
    rw [hquot, norm_mul, norm_mul, hnd]
    have he14 : Real.exp (7 * r) * Real.exp (7 * r) ≤ 3 / 2 := by
      rw [← Real.exp_add]
      have h3 := exp_sub_one_le_two_mul (show 0 ≤ 7 * r + 7 * r by linarith only [hr0]) (by linarith only [hr])
      linarith only [h3, hr]
    have hdiv_le : ‖D2 - D1‖ / D0R ≤ 2 * δa + 5 * δc :=
      (div_le_iff₀ hD0R_pos).mpr (by linarith only [hD_diff_le])
    calc ‖(D0R : ℂ) / D1‖ * ‖(D0R : ℂ) / D2‖ * (‖D2 - D1‖ / D0R)
        ≤ (3 / 2) * (2 * δa + 5 * δc) :=
          mul_le_mul ((mul_le_mul hD1_inv hD2_inv (norm_nonneg _) (Real.exp_pos _).le).trans he14)
            hdiv_le (by positivity) (by norm_num)
      _ ≤ 10 * (δa + δc) := by linarith only [hδa0, hδc0]
  -- Telescope the 5-factor product `k2Phi = f1 * f2 * f3 * f4 * f5`
  have h5_tele : ∀ (x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : ℂ) {M : ℝ}, 1 ≤ M →
      ‖x1‖ ≤ M → ‖x2‖ ≤ M → ‖x3‖ ≤ M → ‖x4‖ ≤ M → ‖x5‖ ≤ M →
      ‖y1‖ ≤ M → ‖y2‖ ≤ M → ‖y3‖ ≤ M → ‖y4‖ ≤ M → ‖y5‖ ≤ M →
      ‖x1 * x2 * x3 * x4 * x5 - y1 * y2 * y3 * y4 * y5‖ ≤
        M ^ 4 * (‖x1 - y1‖ + ‖x2 - y2‖ + ‖x3 - y3‖ + ‖x4 - y4‖ + ‖x5 - y5‖) := by
    intro x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 M hM hx1 hx2 hx3 hx4 hx5 hy1 hy2 hy3 hy4 hy5
    have hsp : x1 * x2 * x3 * x4 * x5 - y1 * y2 * y3 * y4 * y5 =
        (x1 - y1) * x2 * x3 * x4 * x5 + y1 * (x2 - y2) * x3 * x4 * x5 +
        y1 * y2 * (x3 - y3) * x4 * x5 + y1 * y2 * y3 * (x4 - y4) * x5 +
        y1 * y2 * y3 * y4 * (x5 - y5) := by ring
    rw [hsp]
    have hM0 : 0 ≤ M := by linarith
    have h1 : ‖(x1 - y1) * x2 * x3 * x4 * x5‖ ≤ M ^ 4 * ‖x1 - y1‖ := by
      simp only [norm_mul]
      calc _ ≤ ‖x1 - y1‖ * M * M * M * M := by gcongr
        _ = M ^ 4 * ‖x1 - y1‖ := by ring
    have h2 : ‖y1 * (x2 - y2) * x3 * x4 * x5‖ ≤ M ^ 4 * ‖x2 - y2‖ := by
      simp only [norm_mul]
      calc _ ≤ M * ‖x2 - y2‖ * M * M * M := by gcongr
        _ = M ^ 4 * ‖x2 - y2‖ := by ring
    have h3 : ‖y1 * y2 * (x3 - y3) * x4 * x5‖ ≤ M ^ 4 * ‖x3 - y3‖ := by
      simp only [norm_mul]
      calc _ ≤ M * M * ‖x3 - y3‖ * M * M := by gcongr
        _ = M ^ 4 * ‖x3 - y3‖ := by ring
    have h4 : ‖y1 * y2 * y3 * (x4 - y4) * x5‖ ≤ M ^ 4 * ‖x4 - y4‖ := by
      simp only [norm_mul]
      calc _ ≤ M * M * M * ‖x4 - y4‖ * M := by gcongr
        _ = M ^ 4 * ‖x4 - y4‖ := by ring
    have h5 : ‖y1 * y2 * y3 * y4 * (x5 - y5)‖ ≤ M ^ 4 * ‖x5 - y5‖ := by
      simp only [norm_mul]
      calc _ ≤ M * M * M * M * ‖x5 - y5‖ := by gcongr
        _ = M ^ 4 * ‖x5 - y5‖ := by ring
    have htri : ‖(x1 - y1) * x2 * x3 * x4 * x5 + y1 * (x2 - y2) * x3 * x4 * x5 +
        y1 * y2 * (x3 - y3) * x4 * x5 + y1 * y2 * y3 * (x4 - y4) * x5 +
        y1 * y2 * y3 * y4 * (x5 - y5)‖ ≤
        ‖(x1 - y1) * x2 * x3 * x4 * x5‖ + ‖y1 * (x2 - y2) * x3 * x4 * x5‖ +
        ‖y1 * y2 * (x3 - y3) * x4 * x5‖ + ‖y1 * y2 * y3 * (x4 - y4) * x5‖ +
        ‖y1 * y2 * y3 * y4 * (x5 - y5)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    linarith only [htri, h1, h2, h3, h4, h5]
  set M := Real.exp (7 * r)
  have hM1 : 1 ≤ M := Real.one_le_exp (by linarith only [hr0])
  have hM4 : M ^ 4 ≤ 16 / 10 := by
    unfold M
    rw [← Real.exp_nat_mul]
    have h3 := exp_sub_one_le_two_mul (show 0 ≤ (4 : ℕ) * (7 * r) by norm_num; linarith only [hr0])
      (by norm_num; linarith only [hr])
    norm_num at h3 ⊢; linarith only [h3, hr]
  have hPhi_eq : ∀ t : Pos n → ℂ,
      let a := fullV (𝕜 := ℂ) (h + 1) t
      let c : Fin (n + 1) → ℂ := fun k => fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))
      let D := (1 - a) + a * (P2R : ℂ) * ∏ k : Fin (n + 1), (q / (1 - c k))
      k2Phi h t τ j s = (a / p) * ((1 - a) / q) * (q / (1 - c j)) *
        (∏ k ∈ univ.filter (· < j), (q / (1 - c k))) * ((D0R : ℂ) / D) := fun t => by
    unfold k2Phi
    change (fullV (𝕜 := ℂ) (h + 1) t / p) * ((1 - fullV (𝕜 := ℂ) (h + 1) t) / q) *
        (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (j :: δ)))) *
        (∏ k ∈ univ.filter (· < j), (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (k :: δ))))) *
        ((q + p * ∏ k : Fin (n + 1),
          ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) /
          ((1 - fullV (𝕜 := ℂ) (h + 1) t) +
            fullV (𝕜 := ℂ) (h + 1) t * (∏ k : Fin (n + 1),
              ((1 - fullV (𝕜 := ℝ) h (fun δ => bK (Function.update τ s true (k :: δ))) : ℝ) : ℂ) / q) *
              ∏ k : Fin (n + 1), (q / (1 - fullV (𝕜 := ℂ) h (fun δ => t (k :: δ)))))) = _
    rw [hP2_cast, hD0_cast]
  rw [hPhi_eq t₁, hPhi_eq t₂]
  have hle_M : ∀ x : ℝ, x ≤ 7 * r → Real.exp x ≤ M := fun x hx => Real.exp_le_exp.mpr hx
  have htele := h5_tele (a₁ / p) ((1 - a₁) / q) (q / (1 - c₁ j))
    (∏ k ∈ univ.filter (· < j), (q / (1 - c₁ k))) ((D0R : ℂ) / D1)
    (a₂ / p) ((1 - a₂) / q) (q / (1 - c₂ j))
    (∏ k ∈ univ.filter (· < j), (q / (1 - c₂ k))) ((D0R : ℂ) / D2) hM1
    (h1_1.trans (hle_M _ (by linarith only [hr0]))) (h1_2.trans (hle_M _ (by linarith only [hr0])))
    (h1_3.trans (hle_M _ (by linarith only [hr0]))) (h1_4.trans (hle_M _ (by linarith only [hr0]))) h1_5
    (h2_1.trans (hle_M _ (by linarith only [hr0]))) (h2_2.trans (hle_M _ (by linarith only [hr0])))
    (h2_3.trans (hle_M _ (by linarith only [hr0]))) (h2_4.trans (hle_M _ (by linarith only [hr0]))) h2_5
  have hsum_diffs : ‖a₁ / p - a₂ / p‖ + ‖(1 - a₁) / q - (1 - a₂) / q‖ +
      ‖q / (1 - c₁ j) - q / (1 - c₂ j)‖ +
      ‖∏ k ∈ univ.filter (· < j), (q / (1 - c₁ k)) - ∏ k ∈ univ.filter (· < j), (q / (1 - c₂ k))‖ +
      ‖(D0R : ℂ) / D1 - (D0R : ℂ) / D2‖ ≤ 20 * (δa + δc) := by
    linarith only [hd_f1, hd_f2, hd_f3, hd_f4, hd_f5, hδa0, hδc0]
  calc _ ≤ M ^ 4 * (20 * (δa + δc)) :=
        htele.trans (mul_le_mul_of_nonneg_left hsum_diffs (by positivity))
    _ ≤ (16 / 10) * (20 * (δa + δc)) :=
        mul_le_mul_of_nonneg_right hM4 (by linarith only [hδa0, hδc0])
    _ = 32 * (δa + δc) := by ring

/-- **Polydisc `blkA` norm and difference bounds**: whenever all internal levels along `s`
(`s.length = L`) stay in `D_r` (`r ≤ 1 / 100`), `blkA L t τ s` scales by at most `exp(12 r L)`
relative to neutrality, and its difference `blkA L t₁ - blkA L t₂` telescopes cleanly over the
`L` levels along `s`. -/
theorem blkA_ball_bounds (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100) :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → ℂ) (τ : Pos n → Bool) (s : Pos n), s.length = h →
      (∀ k < h,
        InBall n r (fullV (𝕜 := ℂ) (h - k) (fun δ => t₁ (s.take k ++ δ))) ∧
        InBall n r (fullV (𝕜 := ℂ) (h - k) (fun δ => t₂ (s.take k ++ δ))) ∧
        ∀ i : Fin (n + 1),
          InBall n r (fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ))) ∧
          InBall n r (fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ)))) →
      ‖blkA (𝕜 := ℂ) h t₁ τ s‖ ≤
        Real.exp (12 * r * (h : ℝ)) * |blkA (𝕜 := ℝ) h (fun _ => pN n) τ s| ∧
      ‖blkA (𝕜 := ℂ) h t₁ τ s - blkA (𝕜 := ℂ) h t₂ τ s‖ ≤
        32 * Real.exp (12 * r * (h : ℝ)) * |blkA (𝕜 := ℝ) h (fun _ => pN n) τ s| *
          ∑ k ∈ range h,
            (((n + 1 : ℕ) : ℝ) *
              ‖fullV (𝕜 := ℂ) (h - k) (fun δ => t₁ (s.take k ++ δ)) -
                fullV (𝕜 := ℂ) (h - k) (fun δ => t₂ (s.take k ++ δ))‖ +
            ∑ i : Fin (n + 1),
              ‖fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ)) -
                fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ))‖) := by
  intro h
  induction h with
  | zero =>
    intro t₁ t₂ τ s hs _
    cases s with
    | nil => simp [blkA]
    | cons _ _ => simp at hs
  | succ h ih =>
    intro t₁ t₂ τ s hs hball
    cases s with
    | nil => simp at hs
    | cons j s' =>
      have hs' : s'.length = h := by simpa using hs
      have h0 := hball 0 (Nat.succ_pos h)
      simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.add_sub_cancel] at h0
      have hk2_1 := k2F_eq_neut_mul_k2Phi hd hr0 hr h t₁ τ j (j :: s') h0.1 (fun i => (h0.2.2 i).1)
      have hk2_2 := k2F_eq_neut_mul_k2Phi hd hr0 hr h t₂ τ j (j :: s') h0.2.1 (fun i => (h0.2.2 i).2)
      obtain ⟨hPhi1, hPhi_diff⟩ := k2Phi_bounds hd hr0 hr h τ j (j :: s') t₁ t₂
        h0.1 (fun i => (h0.2.2 i).1) h0.2.1 (fun i => (h0.2.2 i).2)
      obtain ⟨hPhi2, _⟩ := k2Phi_bounds hd hr0 hr h τ j (j :: s') t₂ t₁
        h0.2.1 (fun i => (h0.2.2 i).2) h0.1 (fun i => (h0.2.2 i).1)
      have hball' : ∀ k < h,
          InBall n r (fullV (𝕜 := ℂ) (h - k) (fun δ => t₁ (j :: (s'.take k ++ δ)))) ∧
          InBall n r (fullV (𝕜 := ℂ) (h - k) (fun δ => t₂ (j :: (s'.take k ++ δ)))) ∧
          ∀ i : Fin (n + 1),
            InBall n r (fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₁ (j :: (s'.take k ++ i :: δ)))) ∧
            InBall n r (fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₂ (j :: (s'.take k ++ i :: δ)))) := by
        intro k hk
        have := hball (k + 1) (by omega)
        simpa [List.take_succ_cons, List.cons_append, Nat.succ_sub_succ,
          show h - (k + 1) = h - 1 - k by omega] using this
      obtain ⟨hA1, hAdiff⟩ := ih (fun δ => t₁ (j :: δ)) (fun δ => t₂ (j :: δ))
        (fun δ => τ (j :: δ)) s' hs' hball'
      have hA2 : ‖blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s'‖ ≤
          Real.exp (12 * r * (h : ℝ)) * |blkA (𝕜 := ℝ) h (fun _ => pN n) (fun δ => τ (j :: δ)) s'| :=
        (ih (fun δ => t₂ (j :: δ)) (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s' hs'
          (fun k hk => ⟨(hball' k hk).2.1, (hball' k hk).1,
            fun i => ⟨((hball' k hk).2.2 i).2, ((hball' k hk).2.2 i).1⟩⟩)).1
      set c0 : ℝ := |k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s')|
      set a0 : ℝ := |blkA (𝕜 := ℝ) h (fun _ => pN n) (fun δ => τ (j :: δ)) s'|
      have hneut_mul : |blkA (𝕜 := ℝ) (h + 1) (fun _ => pN n) τ (j :: s')| = c0 * a0 := by
        simp only [blkA, abs_mul, c0, a0]
      have hexp_succ : Real.exp (12 * r * ((h + 1 : ℕ) : ℝ)) =
          Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      constructor
      · rw [hneut_mul, hexp_succ]
        simp only [blkA, hk2_1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc c0 * ‖k2Phi h t₁ τ j (j :: s')‖ *
              ‖blkA (𝕜 := ℂ) h (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s'‖
            ≤ c0 * Real.exp (12 * r) * (Real.exp (12 * r * (h : ℝ)) * a0) := by
              gcongr
          _ = Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ)) * (c0 * a0) := by ring
      · rw [hneut_mul, hexp_succ]
        simp only [blkA, hk2_1, hk2_2]
        have hsp :
            ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s') : ℝ) : ℂ) * k2Phi h t₁ τ j (j :: s') *
              blkA (𝕜 := ℂ) h (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s' -
            ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s') : ℝ) : ℂ) * k2Phi h t₂ τ j (j :: s') *
              blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s' =
            ((k2F (𝕜 := ℝ) h (fun _ => pN n) τ j (j :: s') : ℝ) : ℂ) *
              ((k2Phi h t₁ τ j (j :: s') - k2Phi h t₂ τ j (j :: s')) *
                blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s' +
               k2Phi h t₁ τ j (j :: s') *
                (blkA (𝕜 := ℂ) h (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s' -
                 blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s')) := by ring
        rw [hsp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsum_split :
            ∑ k ∈ range (h + 1),
              (((n + 1 : ℕ) : ℝ) *
                ‖fullV (𝕜 := ℂ) (h + 1 - k) (fun δ => t₁ ((j :: s').take k ++ δ)) -
                  fullV (𝕜 := ℂ) (h + 1 - k) (fun δ => t₂ ((j :: s').take k ++ δ))‖ +
              ∑ i : Fin (n + 1),
                ‖fullV (𝕜 := ℂ) (h + 1 - 1 - k) (fun δ => t₁ ((j :: s').take k ++ i :: δ)) -
                  fullV (𝕜 := ℂ) (h + 1 - 1 - k) (fun δ => t₂ ((j :: s').take k ++ i :: δ))‖) =
            (((n + 1 : ℕ) : ℝ) * ‖fullV (𝕜 := ℂ) (h + 1) t₁ - fullV (𝕜 := ℂ) (h + 1) t₂‖ +
              ∑ i : Fin (n + 1),
                ‖fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ)) - fullV (𝕜 := ℂ) h (fun δ => t₂ (i :: δ))‖) +
            ∑ k ∈ range h,
              (((n + 1 : ℕ) : ℝ) *
                ‖fullV (𝕜 := ℂ) (h - k) (fun δ => t₁ (j :: (s'.take k ++ δ))) -
                  fullV (𝕜 := ℂ) (h - k) (fun δ => t₂ (j :: (s'.take k ++ δ)))‖ +
              ∑ i : Fin (n + 1),
                ‖fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₁ (j :: (s'.take k ++ i :: δ))) -
                  fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₂ (j :: (s'.take k ++ i :: δ)))‖) := by
          rw [Finset.sum_range_succ', add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [List.take_succ_cons, List.cons_append, Nat.succ_sub_succ, Nat.sub_zero]
          rw [show h - (k + 1) = h - 1 - k by omega]
        rw [hsum_split]
        set S0 : ℝ := ((n + 1 : ℕ) : ℝ) * ‖fullV (𝕜 := ℂ) (h + 1) t₁ - fullV (𝕜 := ℂ) (h + 1) t₂‖ +
          ∑ i : Fin (n + 1),
            ‖fullV (𝕜 := ℂ) h (fun δ => t₁ (i :: δ)) - fullV (𝕜 := ℂ) h (fun δ => t₂ (i :: δ))‖
        set Stail : ℝ := ∑ k ∈ range h,
          (((n + 1 : ℕ) : ℝ) *
            ‖fullV (𝕜 := ℂ) (h - k) (fun δ => t₁ (j :: (s'.take k ++ δ))) -
              fullV (𝕜 := ℂ) (h - k) (fun δ => t₂ (j :: (s'.take k ++ δ)))‖ +
          ∑ i : Fin (n + 1),
            ‖fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₁ (j :: (s'.take k ++ i :: δ))) -
              fullV (𝕜 := ℂ) (h - 1 - k) (fun δ => t₂ (j :: (s'.take k ++ i :: δ)))‖)
        have hS0_nn : 0 ≤ S0 := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have h1_le : (1 : ℝ) ≤ Real.exp (12 * r) := Real.one_le_exp (by linarith)
        have ht1 : ‖(k2Phi h t₁ τ j (j :: s') - k2Phi h t₂ τ j (j :: s')) *
              blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s'‖ ≤
            32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * S0 := by
          rw [norm_mul]
          calc _ ≤ (32 * S0) * (Real.exp (12 * r * (h : ℝ)) * a0) :=
                mul_le_mul hPhi_diff hA2 (norm_nonneg _) (by positivity)
            _ ≤ (32 * S0) * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ)) * a0) := by
                have : Real.exp (12 * r * (h : ℝ)) * a0 ≤
                    Real.exp (12 * r) * (Real.exp (12 * r * (h : ℝ)) * a0) :=
                  le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h1_le
                calc _ ≤ (32 * S0) * (Real.exp (12 * r) * (Real.exp (12 * r * (h : ℝ)) * a0)) :=
                      mul_le_mul_of_nonneg_left this (by positivity)
                  _ = _ := by ring
            _ = 32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * S0 := by ring
        have ht2 : ‖k2Phi h t₁ τ j (j :: s') *
              (blkA (𝕜 := ℂ) h (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s' -
               blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s')‖ ≤
            32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * Stail := by
          rw [norm_mul]
          calc _ ≤ Real.exp (12 * r) * (32 * Real.exp (12 * r * (h : ℝ)) * a0 * Stail) :=
                mul_le_mul hPhi1 hAdiff (norm_nonneg _) (Real.exp_pos _).le
            _ = 32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * Stail := by ring
        calc c0 * ‖(k2Phi h t₁ τ j (j :: s') - k2Phi h t₂ τ j (j :: s')) *
                blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s' +
              k2Phi h t₁ τ j (j :: s') *
                (blkA (𝕜 := ℂ) h (fun δ => t₁ (j :: δ)) (fun δ => τ (j :: δ)) s' -
                 blkA (𝕜 := ℂ) h (fun δ => t₂ (j :: δ)) (fun δ => τ (j :: δ)) s')‖
            ≤ c0 * (32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * S0 +
              32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * a0 * Stail) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _)
          _ = 32 * (Real.exp (12 * r) * Real.exp (12 * r * (h : ℝ))) * (c0 * a0) * (S0 + Stail) := by
              ring

end Polydisc

end CritFPTAS.CA1V2J.P16.altAgyR2
end
