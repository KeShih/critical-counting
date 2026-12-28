import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportN_nbMat_walk

/-!
# SC-LARGE node [L9] `reg_l9` (large.md §5.1): spectral projection on ports

Proves `reg_l9_proof : RegL9Stmt d` verbatim (frozen in `SCLargeNodes.lean`).
-/

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CritFPTAS.SCLarge

open Finset Matrix Walks

/-! ## Section 1: Scalar root and recurrence bounds (large.md §5.1) -/

section scalar

private lemma l9_bstar_eq {d : ℕ} (hd : 2 ≤ d) :
    2 * Real.sqrt ((d : ℝ)⁻¹) / (1 + 1 / (d : ℝ)) = 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
  rw [Real.sqrt_inv]
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
  field_simp
  nlinarith [hsq]

private lemma l9_uu_succ_roots {b τ ζp ζm : ℝ} (hsum : ζp + ζm = τ) (hprod : ζp * ζm = b) :
    ∀ k : ℕ, Walks.uu b τ (k + 1) = ζp * Walks.uu b τ k + ζm ^ k
  | 0 => by simp [Walks.uu]
  | k + 1 => by
    have ih := l9_uu_succ_roots hsum hprod k
    have hrec : Walks.uu b τ (k + 2) = τ * Walks.uu b τ (k + 1) - b * Walks.uu b τ k := rfl
    rw [hrec, pow_succ]
    linear_combination ζm * ih + Walks.uu b τ (k + 1) * (-hsum) + Walks.uu b τ k * hprod

private lemma l9_uu_bound_roots {b τ ζp ζm ρ' : ℝ} (hsum : ζp + ζm = τ) (hprod : ζp * ζm = b)
    (hρ' : 0 < ρ') (hp : |ζp| ≤ ρ') (hm : |ζm| ≤ ρ') :
    ∀ k : ℕ, ρ' * |Walks.uu b τ k| ≤ (k : ℝ) * ρ' ^ k
  | 0 => by simp [Walks.uu]
  | k + 1 => by
    have ih := l9_uu_bound_roots hsum hprod hρ' hp hm k
    rw [l9_uu_succ_roots hsum hprod k]
    have htri : |ζp * Walks.uu b τ k + ζm ^ k| ≤ |ζp| * |Walks.uu b τ k| + |ζm| ^ k := by
      calc |ζp * Walks.uu b τ k + ζm ^ k|
          ≤ |ζp * Walks.uu b τ k| + |ζm ^ k| := abs_add_le _ _
        _ = |ζp| * |Walks.uu b τ k| + |ζm| ^ k := by rw [abs_mul, abs_pow]
    have h1 : ρ' * (|ζp| * |Walks.uu b τ k|) ≤ ρ' * ((k : ℝ) * ρ' ^ k) := by
      calc ρ' * (|ζp| * |Walks.uu b τ k|) = |ζp| * (ρ' * |Walks.uu b τ k|) := by ring
        _ ≤ ρ' * ((k : ℝ) * ρ' ^ k) :=
          mul_le_mul hp ih (by positivity) hρ'.le
    have h2 : ρ' * |ζm| ^ k ≤ ρ' * ρ' ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm k) hρ'.le
    calc ρ' * |ζp * Walks.uu b τ k + ζm ^ k|
        ≤ ρ' * (|ζp| * |Walks.uu b τ k| + |ζm| ^ k) := mul_le_mul_of_nonneg_left htri hρ'.le
      _ = ρ' * (|ζp| * |Walks.uu b τ k|) + ρ' * |ζm| ^ k := by ring
      _ ≤ ρ' * ((k : ℝ) * ρ' ^ k) + ρ' * ρ' ^ k := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * ρ' ^ (k + 1) := by push_cast; rw [pow_succ]; ring

private lemma l9_bernoulli {δ : ℝ} (hδ : 0 ≤ δ) : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := l9_bernoulli hδ k
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ]

private lemma l9_nat_mul_pow_le {ρ' ρ : ℝ} (hρ' : 0 < ρ') (hlt : ρ' < ρ) (k : ℕ) :
    (k : ℝ) * ρ' ^ k ≤ (ρ' / (ρ - ρ')) * ρ ^ k := by
  have hδ : 0 < (ρ - ρ') / ρ' := div_pos (sub_pos.2 hlt) hρ'
  have hbern := l9_bernoulli hδ.le k
  have h1 : 1 + (ρ - ρ') / ρ' = ρ / ρ' := by field_simp; ring
  rw [h1, div_pow] at hbern
  have h2 : (k : ℝ) * ((ρ - ρ') / ρ') ≤ ρ ^ k / ρ' ^ k := by linarith
  have hρ'k : 0 < ρ' ^ k := pow_pos hρ' k
  have h3 : (k : ℝ) * ((ρ - ρ') / ρ') * ρ' ^ k ≤ ρ ^ k := (le_div_iff₀ hρ'k).1 h2
  have h4 : (ρ - ρ') / ρ' * ((k : ℝ) * ρ' ^ k) ≤ ρ ^ k := by linarith
  rw [show ρ' / (ρ - ρ') = ((ρ - ρ') / ρ')⁻¹ by field_simp, inv_mul_eq_div, le_div_iff₀' hδ]
  exact h4

private lemma l9_roots_props {b lam ρ' : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ'b : Real.sqrt b < ρ')
    (hlam1 : |lam| ≤ 1) (hgt : 2 * Real.sqrt b / (1 + b) < |lam|) :
    let τ := (1 + b) * lam
    let D := τ ^ 2 - 4 * b
    let ζp := if 0 ≤ lam then (τ + Real.sqrt D) / 2 else (τ - Real.sqrt D) / 2
    let ζm := if 0 ≤ lam then (τ - Real.sqrt D) / 2 else (τ + Real.sqrt D) / 2
    0 < D ∧ ζp + ζm = τ ∧ ζp * ζm = b ∧
    Real.sqrt b < |ζp| ∧ |ζp| ≤ 1 ∧ |ζm| < Real.sqrt b ∧
    |ζp| + |ζm| = |τ| ∧
    (|lam| ≤ (ρ' + b / ρ') / (1 + b) ↔ |ζp| ≤ ρ') := by
  intro τ D ζp ζm
  have h1b : 0 < 1 + b := by linarith
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hτ_gt : 2 * Real.sqrt b < |τ| := by
    have : |τ| = (1 + b) * |lam| := by rw [abs_mul, abs_of_pos h1b]
    rw [this]
    have h' := (div_lt_iff₀ h1b).1 hgt
    linarith
  have hD0 : 0 < D := by
    have h1 : (2 * Real.sqrt b) ^ 2 < |τ| ^ 2 :=
      pow_lt_pow_left₀ hτ_gt (by positivity) (by norm_num)
    rw [sq_abs] at h1
    have h2 : (2 * Real.sqrt b) ^ 2 = 4 * b := by rw [mul_pow, hsqb]; norm_num
    dsimp only [D]; linarith
  have hsD0 : 0 < Real.sqrt D := Real.sqrt_pos.2 hD0
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  have hsum : ζp + ζm = τ := by dsimp only [ζp, ζm]; split_ifs <;> ring
  have hprod : ζp * ζm = b := by
    dsimp only [ζp, ζm]
    split_ifs <;> nlinarith [hsqD]
  have hsD_lt : Real.sqrt D < |τ| := by
    rw [← Real.sqrt_sq (abs_nonneg τ), sq_abs]
    exact Real.sqrt_lt_sqrt hD0.le (by dsimp only [D]; linarith)
  have habs_p : |ζp| = (|τ| + Real.sqrt D) / 2 := by
    dsimp only [ζp]
    split_ifs with h
    · have hτ0 : 0 ≤ τ := mul_nonneg h1b.le h
      rw [abs_of_nonneg hτ0, abs_of_nonneg (by positivity)]
    · have hτ0 : τ < 0 := mul_neg_of_pos_of_neg h1b (not_le.1 h)
      rw [abs_of_neg hτ0, abs_of_neg (by linarith)]; ring
  have habs_m : |ζm| = (|τ| - Real.sqrt D) / 2 := by
    dsimp only [ζm]
    split_ifs with h
    · have hτ0 : 0 ≤ τ := mul_nonneg h1b.le h
      rw [abs_of_nonneg hτ0] at hsD_lt ⊢
      rw [abs_of_pos (by linarith)]
    · have hτ0 : τ < 0 := mul_neg_of_pos_of_neg h1b (not_le.1 h)
      rw [abs_of_neg hτ0] at hsD_lt ⊢
      rw [abs_of_neg (by linarith)]; ring
  have hp_gt : Real.sqrt b < |ζp| := by rw [habs_p]; linarith
  have hp_le1 : |ζp| ≤ 1 := by
    have hτ1 : |τ| ≤ 1 + b := by
      rw [abs_mul, abs_of_pos h1b]; nlinarith
    have hD1 : D ≤ (1 - b) ^ 2 := by
      have hτ2 : τ ^ 2 ≤ (1 + b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ1 2
      dsimp only [D]; linarith
    have hsD1 : Real.sqrt D ≤ 1 - b :=
      (Real.sqrt_le_sqrt hD1).trans (Real.sqrt_sq (by linarith)).le
    rw [habs_p]; linarith
  have hm_lt : |ζm| < Real.sqrt b := by
    have hpm : |ζp| * |ζm| = b := by rw [← abs_mul, hprod, abs_of_pos hb0]
    have h1 : |ζm| = b / |ζp| := eq_div_of_mul_eq (by linarith) (by linarith)
    rw [h1, div_lt_iff₀ (by linarith)]
    nlinarith [hsqb]
  have habs_sum : |ζp| + |ζm| = |τ| := by rw [habs_p, habs_m]; ring
  have hiff : |lam| ≤ (ρ' + b / ρ') / (1 + b) ↔ |ζp| ≤ ρ' := by
    have hpm : |ζm| = b / |ζp| := by
      have : |ζp| * |ζm| = b := by rw [← abs_mul, hprod, abs_of_pos hb0]
      exact eq_div_of_mul_eq (by linarith) (by linarith)
    have hρ'0 : 0 < ρ' := lt_trans hsb0 hρ'b
    have hp0 : 0 < |ζp| := lt_trans hsb0 hp_gt
    have hfac : (1 + b) * |lam| - (ρ' + b / ρ') =
        (|ζp| - ρ') * (1 - b / (|ζp| * ρ')) := by
      have hτeq : (1 + b) * |lam| = |ζp| + b / |ζp| := by
        rw [← hpm, habs_sum, abs_mul, abs_of_pos h1b]
      rw [hτeq]
      field_simp
      ring
    have hpos : 0 < 1 - b / (|ζp| * ρ') := by
      rw [sub_pos, div_lt_one (mul_pos hp0 hρ'0)]
      nlinarith [hsqb]
    rw [le_div_iff₀ h1b, mul_comm |lam| (1 + b), ← sub_nonpos, hfac]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : 0 < (|ζp| - ρ') * (1 - b / (|ζp| * ρ')) := mul_pos (sub_pos.2 hlt) hpos
      linarith
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hpos.le
  exact ⟨hD0, hsum, hprod, hp_gt, hp_le1, hm_lt, habs_sum, hiff⟩

private lemma l9_b1_bounds {b ρ' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hρ'b : Real.sqrt b < ρ') (hρ'1 : ρ' < 1) :
    2 * Real.sqrt b / (1 + b) < (ρ' + b / ρ') / (1 + b) ∧
      (ρ' + b / ρ') / (1 + b) < 1 := by
  have h1b : 0 < 1 + b := by linarith
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hρ'0 : 0 < ρ' := lt_trans hsb0 hρ'b
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  constructor
  · rw [div_lt_div_iff_of_pos_right h1b]
    have h1 : 0 < (ρ' - Real.sqrt b) ^ 2 / ρ' := div_pos (sq_pos_of_pos (sub_pos.2 hρ'b)) hρ'0
    have h2 : (ρ' - Real.sqrt b) ^ 2 / ρ' = ρ' + b / ρ' - 2 * Real.sqrt b := by
      field_simp; nlinarith [hsqb]
    linarith
  · rw [div_lt_one h1b]
    have h1 : b / ρ' < 1 := by rw [div_lt_one hρ'0]; nlinarith [hsqb]
    have h2 : 0 < (1 - ρ') * (1 - b / ρ') := mul_pos (sub_pos.2 hρ'1) (sub_pos.2 h1)
    have h3 : (1 - ρ') * (1 - b / ρ') = 1 + b - (ρ' + b / ρ') := by
      field_simp; ring
    linarith

private lemma l9_uu_le_rho' {b ρ' lam : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ'b : Real.sqrt b < ρ')
    (hρ'1 : ρ' < 1) (hlam_le : |lam| ≤ (ρ' + b / ρ') / (1 + b)) (k : ℕ) :
    |Walks.uu b ((1 + b) * lam) k| ≤ ((k : ℝ) / Real.sqrt b) * ρ' ^ k := by
  have h1b : 0 < 1 + b := by linarith
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hρ'0 : 0 < ρ' := lt_trans hsb0 hρ'b
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  by_cases hcmp : |lam| ≤ 2 * Real.sqrt b / (1 + b)
  · have hτ : ((1 + b) * lam) ^ 2 ≤ 4 * b := by
      have h1 : |(1 + b) * lam| ≤ 2 * Real.sqrt b := by
        rw [abs_mul, abs_of_pos h1b]
        exact (le_div_iff₀' h1b).1 hcmp
      calc ((1 + b) * lam) ^ 2 = |(1 + b) * lam| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * Real.sqrt b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * b := by rw [mul_pow, hsqb]; norm_num
    have hu := Walks.uu_bound hb0.le hτ k
    have hpow : Real.sqrt b ^ k ≤ ρ' ^ k := pow_le_pow_left₀ hsb0.le hρ'b.le k
    rw [div_mul_eq_mul_div, le_div_iff₀ hsb0, mul_comm |Walks.uu b ((1 + b) * lam) k|]
    exact hu.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k))
  · push Not at hcmp
    have hb1_lt : (ρ' + b / ρ') / (1 + b) < 1 := (l9_b1_bounds hb0 hb1 hρ'b hρ'1).2
    have hlam1 : |lam| ≤ 1 := hlam_le.trans hb1_lt.le
    obtain ⟨-, hsum, hprod, -, -, hm_lt, -, hiff⟩ := l9_roots_props hb0 hb1 hρ'b hlam1 hcmp
    have hp_le : |if 0 ≤ lam then ((1 + b) * lam + Real.sqrt (((1 + b) * lam) ^ 2 - 4 * b)) / 2
        else ((1 + b) * lam - Real.sqrt (((1 + b) * lam) ^ 2 - 4 * b)) / 2| ≤ ρ' :=
      hiff.1 hlam_le
    have hm_le : |if 0 ≤ lam then ((1 + b) * lam - Real.sqrt (((1 + b) * lam) ^ 2 - 4 * b)) / 2
        else ((1 + b) * lam + Real.sqrt (((1 + b) * lam) ^ 2 - 4 * b)) / 2| ≤ ρ' :=
      (hm_lt.trans hρ'b).le
    have hu := l9_uu_bound_roots hsum hprod hρ'0 hp_le hm_le k
    have hu' : Real.sqrt b * |Walks.uu b ((1 + b) * lam) k| ≤ (k : ℝ) * ρ' ^ k :=
      (mul_le_mul_of_nonneg_right hρ'b.le (abs_nonneg _)).trans hu
    rw [div_mul_eq_mul_div, le_div_iff₀ hsb0, mul_comm |Walks.uu b ((1 + b) * lam) k|]
    exact hu'

end scalar

/-! ## Section 2: Return probability on a full tree ball (large.md §5.1) -/

section return_bound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma l9_schur_l2 (M : Matrix V V ℝ) (w : V → ℝ) (B : ℝ)
    (hM0 : ∀ u v, 0 ≤ M u v) (hMsym : ∀ u v, M u v = M v u)
    (hw : ∀ v, 0 < w v) (hB0 : 0 ≤ B)
    (hrow : ∀ u, ∑ v, M u v * (w v / w u) ≤ B) (g : V → ℝ) :
    ∑ u, (M *ᵥ g) u ^ 2 ≤ B ^ 2 * ∑ v, g v ^ 2 := by
  have hstep : ∀ u, (M *ᵥ g) u ^ 2 ≤ B * ∑ v, M u v * (w u / w v) * g v ^ 2 := by
    intro u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := univ)
      (f := fun v => Real.sqrt (M u v * (w v / w u)))
      (g := fun v => Real.sqrt (M u v * (w u / w v)) * g v)
    have hfg : ∀ v, Real.sqrt (M u v * (w v / w u)) *
        (Real.sqrt (M u v * (w u / w v)) * g v) = M u v * g v := by
      intro v
      have h1 : 0 ≤ M u v * (w v / w u) := mul_nonneg (hM0 u v) (div_pos (hw v) (hw u)).le
      have hmul : Real.sqrt (M u v * (w v / w u)) * Real.sqrt (M u v * (w u / w v)) = M u v := by
        rw [← Real.sqrt_mul h1]
        have hwu : w u ≠ 0 := (hw u).ne'
        have hwv : w v ≠ 0 := (hw v).ne'
        have heq : M u v * (w v / w u) * (M u v * (w u / w v)) = M u v ^ 2 := by
          field_simp
        rw [heq, Real.sqrt_sq (hM0 u v)]
      rw [← mul_assoc, hmul]
    have hf2 : ∀ v, Real.sqrt (M u v * (w v / w u)) ^ 2 = M u v * (w v / w u) := fun v =>
      Real.sq_sqrt (mul_nonneg (hM0 u v) (div_pos (hw v) (hw u)).le)
    have hg2 : ∀ v, (Real.sqrt (M u v * (w u / w v)) * g v) ^ 2 =
        M u v * (w u / w v) * g v ^ 2 := fun v => by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hM0 u v) (div_pos (hw u) (hw v)).le)]
    simp only [hfg, hf2, hg2] at hcs
    have hgn : 0 ≤ ∑ v, M u v * (w u / w v) * g v ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg
        (mul_nonneg (hM0 u v) (div_pos (hw u) (hw v)).le) (sq_nonneg _)
    show (∑ v, M u v * g v) ^ 2 ≤ _
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow u) hgn)
  calc ∑ u, (M *ᵥ g) u ^ 2
      ≤ ∑ u, B * ∑ v, M u v * (w u / w v) * g v ^ 2 :=
        Finset.sum_le_sum fun u _ => hstep u
    _ = B * ∑ u, ∑ v, M u v * (w u / w v) * g v ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = B * ∑ v, (∑ u, M v u * (w u / w v)) * g v ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by rw [hMsym u v]
    _ ≤ B * ∑ v, B * g v ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hB0
        exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hrow v) (sq_nonneg _)
    _ = B ^ 2 * ∑ v, g v ^ 2 := by rw [← Finset.mul_sum]; ring

private lemma l9_schur_pow (M : Matrix V V ℝ) (w : V → ℝ) (B : ℝ)
    (hM0 : ∀ u v, 0 ≤ M u v) (hMsym : ∀ u v, M u v = M v u)
    (hw : ∀ v, 0 < w v) (hB0 : 0 ≤ B)
    (hrow : ∀ u, ∑ v, M u v * (w v / w u) ≤ B) (t : ℕ) (g : V → ℝ) :
    ∑ u, ((M ^ t) *ᵥ g) u ^ 2 ≤ (B ^ t) ^ 2 * ∑ v, g v ^ 2 := by
  induction t generalizing g with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h1 := l9_schur_l2 M w B hM0 hMsym hw hB0 hrow ((M ^ t) *ᵥ g)
    have h2 := ih g
    calc ∑ u, (M *ᵥ ((M ^ t) *ᵥ g)) u ^ 2
        ≤ B ^ 2 * ∑ v, ((M ^ t) *ᵥ g) v ^ 2 := h1
      _ ≤ B ^ 2 * ((B ^ t) ^ 2 * ∑ v, g v ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
      _ = (B ^ (t + 1)) ^ 2 * ∑ v, g v ^ 2 := by rw [pow_succ']; ring

private lemma l9_pfrom_concat {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {γ : List V}
    {u : V} (hγ : γ ∈ Walks.pfrom G x) (hu : u ∉ γ) (hadj : G.Adj (γ.getLastD x) u) :
    γ ++ [u] ∈ Walks.pfrom G x := by
  obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hγ
  have hne : γ ≠ [] := Walks.ne_nil_of_head h1
  refine Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩
  · cases γ with
    | nil => exact absurd rfl hne
    | cons a l => simpa using h1
  · rw [List.nodup_append]
    exact ⟨h2, List.nodup_singleton u, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hu (h ▸ ha)⟩
  · have hrev : γ.reverse.IsChain G.Adj :=
      List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm)
    have hhead : γ.reverse.head? = some (γ.getLastD x) := by
      rw [List.head?_reverse, (Walks.getLastD_eq_iff hne).1 rfl]
    cases hr : γ.reverse with
    | nil => simp [hr] at hhead
    | cons a rest =>
      rw [hr] at hrev hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hcons : (u :: γ.getLastD x :: rest).IsChain G.Adj :=
        List.isChain_cons_cons.2 ⟨hadj.symm, hrev⟩
      have hback := List.isChain_reverse.2 (hcons.imp fun _ _ h => h.symm)
      have heq : (u :: γ.getLastD x :: rest).reverse = γ ++ [u] := by
        rw [← hr]; simp
      rwa [heq] at hback

private lemma l9_pfrom_dropLast {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {γ : List V}
    (hγ : γ ∈ Walks.pfrom G x) (hlen : 2 ≤ γ.length) :
    γ.dropLast ∈ Walks.pfrom G x ∧ G.Adj (γ.dropLast.getLastD x) (γ.getLastD x) := by
  obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hγ
  have hpre : γ.dropLast <+: γ := List.dropLast_prefix γ
  have hne : γ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hdne : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hhead : γ.dropLast.head? = some x := by
    cases hd : γ.dropLast with
    | nil => exact absurd hd hdne
    | cons a l =>
      obtain ⟨t, ht⟩ := hpre
      rw [hd] at ht
      rw [← ht] at h1
      simpa using h1
  have hmem : γ.dropLast ∈ Walks.pfrom G x :=
    Walks.mem_pfrom.2 ⟨hhead, h2.sublist hpre.sublist, h3.prefix hpre⟩
  have hadj : G.Adj (γ.dropLast.getLastD x) (γ.getLastD x) := by
    have hrev : γ.reverse.IsChain G.Adj :=
      List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm)
    have hrl : 2 ≤ γ.reverse.length := by simpa using hlen
    cases hr : γ.reverse with
    | nil => rw [hr] at hrl; simp at hrl
    | cons a l =>
      cases l with
      | nil => rw [hr] at hrl; simp at hrl
      | cons b rest =>
        rw [hr] at hrev
        have hab : G.Adj a b := (List.isChain_cons_cons.1 hrev).1
        have ha : a = γ.getLastD x := by
          have hlast : γ.getLast? = some (γ.getLastD x) := (Walks.getLastD_eq_iff hne).1 rfl
          rw [← List.head?_reverse, hr] at hlast
          simpa using hlast
        have hdlrev : γ.dropLast.reverse = b :: rest := by
          have hcat : γ.dropLast ++ [γ.getLast hne] = γ := List.dropLast_append_getLast hne
          have hrev' := congrArg List.reverse hcat
          rw [hr, List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev'
          exact (List.cons.inj hrev').2
        have hb : b = γ.dropLast.getLastD x := by
          have hlast : γ.dropLast.getLast? = some (γ.dropLast.getLastD x) :=
            (Walks.getLastD_eq_iff hdne).1 rfl
          rw [← List.head?_reverse, hdlrev] at hlast
          simpa using hlast
        rw [← ha, ← hb]
        exact hab.symm
  exact ⟨hmem, hadj⟩

private lemma l9_pfrom_mem_parent {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {x : V} {r : ℕ} (hball : SCCutsPre.FullBall G d x r)
    {γ : List V} (hγ : γ ∈ Walks.pfrom G x) (hlen : γ.length ≤ r)
    {u : V} (hadj : G.Adj (γ.getLastD x) u) (hu : u ∈ γ) :
    2 ≤ γ.length ∧ γ.dropLast.getLastD x = u := by
  obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hγ
  set v := γ.getLastD x with hvdef
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hu
  have hne_uv : u ≠ v := hadj.ne.symm
  have hBne : B ≠ [] := by
    intro hB
    rw [hB] at hAB
    have : γ.getLastD x = u := by rw [hAB, List.getLastD_concat]
    exact hne_uv this.symm
  set α := A ++ [u] with hαdef
  have hαpre : α <+: γ := ⟨B, by rw [hAB]; simp [α]⟩
  have hαhead : α.head? = some x := by
    cases A with
    | nil =>
      simp only [List.nil_append] at hAB α
      rw [hAB] at h1; simpa [α] using h1
    | cons a l =>
      rw [hAB] at h1; simpa [α] using h1
  have hαpfrom : α ∈ Walks.pfrom G x :=
    Walks.mem_pfrom.2 ⟨hαhead, h2.sublist hαpre.sublist, h3.prefix hαpre⟩
  have hαlast : α.getLastD x = u := List.getLastD_concat
  have hv_mem_B : v ∈ B := by
    have hBsplit : B = B.dropLast ++ [B.getLast hBne] := (List.dropLast_append_getLast hBne).symm
    have hv_eq : v = B.getLast hBne := by
      conv_lhs => rw [hvdef, hAB, hBsplit]
      have hre : A ++ u :: (B.dropLast ++ [B.getLast hBne]) =
          (A ++ u :: B.dropLast) ++ [B.getLast hBne] := by simp
      rw [hre, List.getLastD_concat]
    rw [hv_eq]
    exact List.getLast_mem hBne
  have hv_not_α : v ∉ α := by
    have hnd : (α ++ B).Nodup := by
      have : α ++ B = γ := by rw [hAB]; simp [α]
      rwa [this]
    intro hvα
    exact (List.nodup_append.1 hnd).2.2 v hvα v hv_mem_B rfl
  have hαv : α ++ [v] ∈ Walks.pfrom G x :=
    l9_pfrom_concat hαpfrom hv_not_α (by rw [hαlast]; exact hadj.symm)
  have hαlen : α.length ≤ γ.length := hαpre.length_le
  have hαvlen : (α ++ [v]).length ≤ r + 1 := by simp; omega
  have hαvlast : (α ++ [v]).getLastD x = v := List.getLastD_concat
  have heq : α ++ [v] = γ := hball.2 (α ++ [v]) hαv γ hγ hαvlen (by omega) (by rw [hαvlast])
  have hlen2 : 2 ≤ γ.length := by
    rw [← heq]; simp [α]
  have hdl : γ.dropLast = α := by
    rw [← heq, List.dropLast_concat]
  exact ⟨hlen2, by rw [hdl, hαlast]⟩

private lemma l9_holdP0_pow_return_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {r : ℕ}
    (hball : SCCutsPre.FullBall G d x r) :
    (SCGen.holdP0 G d ^ (2 * r)) x x ≤ (2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) ^ (2 * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsd0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd0
  set B : ℝ := 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1) with hBdef
  have hB0 : 0 ≤ B := by positivity
  let ball (k : ℕ) : Finset V :=
    ((Walks.pfrom G x).filter (fun γ => γ.length ≤ k + 1)).image (fun γ => γ.getLastD x)
  have hmem_ball : ∀ k v, v ∈ ball k ↔
      ∃ γ ∈ Walks.pfrom G x, γ.length ≤ k + 1 ∧ γ.getLastD x = v := by
    intro k v; simp [ball, and_assoc]
  have hx0 : x ∈ ball 0 := (hmem_ball 0 x).2 ⟨[x], Walks.mem_pfrom.2
    ⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩, by simp, rfl⟩
  have hball_mono : ∀ {k l}, k ≤ l → ball k ⊆ ball l := by
    intro k l hkl v hv
    obtain ⟨γ, hγ, hl, he⟩ := (hmem_ball k v).1 hv
    exact (hmem_ball l v).2 ⟨γ, hγ, by omega, he⟩
  have hdeg_int : ∀ v ∈ ball (r - 1), G.degree v = d + 1 := by
    intro v hv
    obtain ⟨γ, hγ, hl, he⟩ := (hmem_ball (r - 1) v).1 hv
    rw [← he]; exact hball.1 γ hγ (by omega)
  have hball_step : ∀ {k v u}, k < r → v ∈ ball k → G.Adj v u → u ∈ ball (k + 1) := by
    intro k v u hkr hv hadj
    obtain ⟨γ, hγ, hl, rfl⟩ := (hmem_ball k v).1 hv
    by_cases hu : u ∈ γ
    · obtain ⟨hlen2, hdl⟩ := l9_pfrom_mem_parent hball hγ (by omega) hadj hu
      exact (hmem_ball (k + 1) u).2
        ⟨γ.dropLast, (l9_pfrom_dropLast hγ hlen2).1, by simp; omega, hdl⟩
    · exact (hmem_ball (k + 1) u).2
        ⟨γ ++ [u], l9_pfrom_concat hγ hu hadj, by simp; omega, List.getLastD_concat⟩
  let pathOf (v : V) : List V :=
    if h : v ∈ ball r then ((hmem_ball r v).1 h).choose else []
  have hpath_spec : ∀ {v}, v ∈ ball r → pathOf v ∈ Walks.pfrom G x ∧
      (pathOf v).length ≤ r + 1 ∧ (pathOf v).getLastD x = v := by
    intro v hv
    dsimp only [pathOf]; rw [dif_pos hv]
    exact ((hmem_ball r v).1 hv).choose_spec
  have hpath_eq : ∀ {v γ}, γ ∈ Walks.pfrom G x → γ.length ≤ r + 1 → γ.getLastD x = v →
      γ = pathOf v := by
    intro v γ hγ hl he
    have hv : v ∈ ball r := (hmem_ball r v).2 ⟨γ, hγ, hl, he⟩
    obtain ⟨hp1, hp2, hp3⟩ := hpath_spec hv
    exact hball.2 γ hγ (pathOf v) hp1 hl hp2 (he.trans hp3.symm)
  let dep (v : V) : ℕ := (pathOf v).length - 1
  have hdep_eq : ∀ {v γ}, γ ∈ Walks.pfrom G x → γ.length ≤ r + 1 → γ.getLastD x = v →
      dep v = γ.length - 1 := by
    intro v γ hγ hl he; simp only [dep, ← hpath_eq hγ hl he]
  let M : Matrix V V ℝ := fun u v =>
    if G.Adj u v ∧ (u ∈ ball (r - 1) ∨ v ∈ ball (r - 1)) then 1 / ((d : ℝ) + 1) else 0
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => by
    dsimp only [M]; split_ifs <;> positivity
  have hMsym : ∀ u v, M u v = M v u := fun u v => by
    dsimp only [M]
    by_cases h : G.Adj u v ∧ (u ∈ ball (r - 1) ∨ v ∈ ball (r - 1))
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  let w : V → ℝ := fun v => (Real.sqrt (d : ℝ))⁻¹ ^ dep v
  have hw0 : ∀ v, 0 < w v := fun v => pow_pos (inv_pos.2 hsd0) _
  have hw_down : ∀ {v u}, dep u = dep v + 1 → w u / w v = (Real.sqrt (d : ℝ))⁻¹ := by
    intro v u h
    dsimp only [w]
    rw [h, pow_succ]
    have hne : (Real.sqrt (d : ℝ))⁻¹ ^ dep v ≠ 0 := (pow_pos (inv_pos.2 hsd0) _).ne'
    field_simp
  have hw_up : ∀ {v u}, dep v = dep u + 1 → w u / w v = Real.sqrt (d : ℝ) := by
    intro v u h
    dsimp only [w]
    rw [h, pow_succ]
    have hne : (Real.sqrt (d : ℝ))⁻¹ ^ dep u ≠ 0 := (pow_pos (inv_pos.2 hsd0) _).ne'
    have hsd' : Real.sqrt (d : ℝ) ≠ 0 := hsd0.ne'
    field_simp
  have hrow : ∀ v, ∑ u, M v u * (w u / w v) ≤ B := by
    intro v
    by_cases hv_int : v ∈ ball (r - 1)
    · have hv_r : v ∈ ball r := hball_mono (by omega) hv_int
      obtain ⟨γ, hγ, hγl, hγe⟩ := (hmem_ball (r - 1) v).1 hv_int
      have hdepv : dep v = γ.length - 1 := hdep_eq hγ (by omega) hγe
      have hMval : ∀ u, M v u = if u ∈ G.neighborFinset v then 1 / ((d : ℝ) + 1) else 0 := by
        intro u
        dsimp only [M]
        simp only [hv_int, true_or, and_true, SimpleGraph.mem_neighborFinset]
      simp_rw [hMval, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rw [← Finset.mul_sum]
      have hcard : (G.neighborFinset v).card = d + 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_int v hv_int]
      by_cases hvx : v = x
      · subst hvx
        have hγx : γ = [v] := by
          have h1x : [v] ∈ Walks.pfrom G v := Walks.mem_pfrom.2
            ⟨rfl, List.nodup_singleton v, List.isChain_singleton v⟩
          exact hball.2 γ hγ [v] h1x (by omega) (by simp) (by simpa using hγe)
        have hdep0 : dep v = 0 := by rw [hdepv, hγx]; simp
        have hnbr_dep : ∀ u ∈ G.neighborFinset v, w u / w v = (Real.sqrt (d : ℝ))⁻¹ := by
          intro u hu
          have hadj : G.Adj v u := (G.mem_neighborFinset v u).1 hu
          have hux : u ∉ [v] := by simp [hadj.ne.symm]
          have h1x : [v] ∈ Walks.pfrom G v := Walks.mem_pfrom.2
            ⟨rfl, List.nodup_singleton v, List.isChain_singleton v⟩
          have hcat := l9_pfrom_concat h1x hux (by simpa using hadj)
          have hdepu : dep u = 1 := by
            have := hdep_eq (v := u) hcat (by simp; omega) (by simp)
            simpa using this
          exact hw_down (by omega)
        rw [Finset.sum_congr rfl hnbr_dep, Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        have hle : (Real.sqrt (d : ℝ))⁻¹ ≤ B := by
          rw [hBdef, inv_eq_one_div, div_le_div_iff₀ hsd0 hd1]
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt hd0.le
          have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith
        calc (1 / ((d : ℝ) + 1)) * (((d : ℝ) + 1) * (Real.sqrt (d : ℝ))⁻¹)
            = (Real.sqrt (d : ℝ))⁻¹ := by field_simp
          _ ≤ B := hle
      · have hlen2 : 2 ≤ γ.length := by
          obtain ⟨h1, -, -⟩ := Walks.mem_pfrom.1 hγ
          cases γ with
          | nil => simp at h1
          | cons a l =>
            cases l with
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at h1
              subst h1; simp at hγe; exact absurd hγe.symm hvx
            | cons b t => simp
        obtain ⟨hdl_pfrom, hdl_adj⟩ := l9_pfrom_dropLast hγ hlen2
        set p := γ.dropLast.getLastD x with hpdef
        have hp_adj : G.Adj v p := by rw [← hγe]; exact hdl_adj.symm
        have hp_mem : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).2 hp_adj
        have hdepp : dep p = γ.length - 2 := by
          have := hdep_eq (v := p) hdl_pfrom (by simp; omega) rfl
          rw [List.length_dropLast] at this; omega
        have hw_p : w p / w v = Real.sqrt (d : ℝ) := hw_up (by omega)
        have hw_other : ∀ u ∈ (G.neighborFinset v).erase p,
            w u / w v = (Real.sqrt (d : ℝ))⁻¹ := by
          intro u hu
          have hup : u ≠ p := (Finset.mem_erase.1 hu).1
          have hadj : G.Adj v u := (G.mem_neighborFinset v u).1 (Finset.mem_erase.1 hu).2
          have hu_not : u ∉ γ := by
            intro hmem
            have := (l9_pfrom_mem_parent hball hγ (by omega) (by rwa [hγe]) hmem).2
            exact hup this.symm
          have hcat := l9_pfrom_concat hγ hu_not (by rwa [hγe])
          have hdepu : dep u = γ.length := by
            have := hdep_eq (v := u) hcat (by simp; omega) List.getLastD_concat
            simp at this; exact this
          exact hw_down (by omega)
        rw [← Finset.add_sum_erase _ _ hp_mem, hw_p, Finset.sum_congr rfl hw_other,
          Finset.sum_const, Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel,
          nsmul_eq_mul]
        rw [hBdef]
        have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt hd0.le
        have hsdne : Real.sqrt (d : ℝ) ≠ 0 := hsd0.ne'
        have hsum_eq : Real.sqrt (d : ℝ) + (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹ =
            2 * Real.sqrt (d : ℝ) := by
          field_simp; linarith
        rw [hsum_eq]; ring_nf; rfl
    · by_cases hv_r : v ∈ ball r
      · obtain ⟨hγ, hγl, hγe⟩ := hpath_spec hv_r
        set γ := pathOf v with hγdef
        have hγ_len : γ.length = r + 1 := by
          by_contra hne
          have hlt : γ.length ≤ r := by omega
          exact hv_int ((hmem_ball (r - 1) v).2 ⟨γ, hγ, by omega, hγe⟩)
        have hlen2 : 2 ≤ γ.length := by omega
        obtain ⟨hdl_pfrom, hdl_adj⟩ := l9_pfrom_dropLast hγ hlen2
        set p := γ.dropLast.getLastD x with hpdef
        have hdepp : dep p = r - 1 := by
          have := hdep_eq (v := p) hdl_pfrom (by simp; omega) rfl
          rw [List.length_dropLast] at this; omega
        have hdepv : dep v = r := by simp [dep, ← hγdef, hγ_len]
        have huniq : ∀ u, u ≠ p → M v u * (w u / w v) = 0 := by
          intro u hup
          suffices hM0' : M v u = 0 by rw [hM0', zero_mul]
          dsimp only [M]
          rw [if_neg]
          rintro ⟨hadj, hv' | hu_int⟩
          · exact hv_int hv'
          · obtain ⟨α, hα, hαl, hαe⟩ := (hmem_ball (r - 1) u).1 hu_int
            have hv_not_α : v ∉ α := by
              intro hvα
              obtain ⟨A, B, hAB⟩ := List.append_of_mem hvα
              set β := A ++ [v]
              have hβpre : β <+: α := ⟨B, by rw [hAB]; simp [β]⟩
              obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hα
              have hβhead : β.head? = some x := by
                cases A with
                | nil => rw [hAB] at h1; simpa [β] using h1
                | cons a l => rw [hAB] at h1; simpa [β] using h1
              have hβp : β ∈ Walks.pfrom G x :=
                Walks.mem_pfrom.2 ⟨hβhead, h2.sublist hβpre.sublist, h3.prefix hβpre⟩
              have hβlen : β.length ≤ r := le_trans hβpre.length_le (by omega)
              exact hv_int ((hmem_ball (r - 1) v).2 ⟨β, hβp, by omega, List.getLastD_concat⟩)
            have hcat := l9_pfrom_concat hα hv_not_α (by rw [hαe]; exact hadj.symm)
            have heq : α ++ [v] = γ :=
              hball.2 (α ++ [v]) hcat γ hγ (by simp; omega) hγl
                (by rw [List.getLastD_concat, hγe])
            have hdl : γ.dropLast = α := by rw [← heq, List.dropLast_concat]
            exact hup (by rw [hpdef, hdl, hαe])
        rw [Finset.sum_eq_single p (fun u _ hup => huniq u hup) (by simp)]
        have hMle : M v p ≤ 1 / ((d : ℝ) + 1) := by
          dsimp only [M]
          split_ifs
          · exact le_rfl
          · positivity
        have hwp : w p / w v = Real.sqrt (d : ℝ) := hw_up (by omega)
        rw [hwp]
        calc M v p * Real.sqrt (d : ℝ)
            ≤ (1 / ((d : ℝ) + 1)) * Real.sqrt (d : ℝ) :=
              mul_le_mul_of_nonneg_right hMle hsd0.le
          _ ≤ B := by
              rw [hBdef, show 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1) =
                2 * ((1 / ((d : ℝ) + 1)) * Real.sqrt (d : ℝ)) by ring]
              linarith [mul_pos (one_div_pos.2 hd1) hsd0]
      · have hzero : ∀ u, M v u * (w u / w v) = 0 := by
          intro u
          suffices hM0' : M v u = 0 by rw [hM0', zero_mul]
          dsimp only [M]
          rw [if_neg]
          rintro ⟨hadj, hv' | hu'⟩
          · exact hv_int hv'
          · have : v ∈ ball ((r - 1) + 1) := hball_step (by omega) hu' hadj.symm
            rw [Nat.sub_add_cancel hr] at this
            exact hv_r this
        simp_rw [hzero, Finset.sum_const_zero]
        exact hB0
  have hagree : ∀ t ≤ r, (∀ y, (SCGen.holdP0 G d ^ t) x y = (M ^ t) x y) ∧
      (∀ y, y ∉ ball t → (SCGen.holdP0 G d ^ t) x y = 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun y => by simp, fun y hy => ?_⟩
      rw [pow_zero, Matrix.one_apply, if_neg]
      rintro rfl; exact hy hx0
    | succ t ih =>
      intro htr
      obtain ⟨heq, hsupp⟩ := ih (by omega)
      have hstep_entry : ∀ z ∈ ball t, ∀ y, SCGen.holdP0 G d z y = M z y := by
        intro z hz y
        have hzr : z ∈ ball (r - 1) := hball_mono (by omega) hz
        have hdz : SCGen.degDefect G d z = 0 := by
          unfold SCGen.degDefect
          rw [hdeg_int z hzr]
          push_cast; field_simp; ring
        rw [SCTransport.holdP0_apply, hdz]
        dsimp only [M]
        simp only [ite_self, zero_add, hzr, true_or, and_true]
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ ball t
        · rw [heq z, hstep_entry z hz y]
        · rw [← heq z, hsupp z hz, zero_mul, zero_mul]
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z ∈ ball t
        · rw [hstep_entry z hz y]
          have hna : ¬ G.Adj z y := fun hadj => hy (hball_step (by omega) hz hadj)
          have hM0' : M z y = 0 := by dsimp only [M]; rw [if_neg (fun h => hna h.1)]
          rw [hM0', mul_zero]
        · rw [hsupp z hz, zero_mul]
  have hMpow_sym : (M ^ r)ᵀ = M ^ r := by
    rw [Matrix.transpose_pow]
    congr 1
    ext u v; exact hMsym v u
  have hP2r : (SCGen.holdP0 G d ^ (2 * r)) x x = ∑ y, ((M ^ r) y x) ^ 2 := by
    rw [show 2 * r = r + r by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [SCTransport.holdP0_pow_symm G r y x, (hagree r le_rfl).1 y]
    have hmyx : (M ^ r) x y = (M ^ r) y x := by
      have := congrFun (congrFun hMpow_sym y) x
      rwa [Matrix.transpose_apply] at this
    rw [hmyx, sq]
  let e_x : V → ℝ := fun z => if z = x then 1 else 0
  have hMex : ∀ y, ((M ^ r) *ᵥ e_x) y = (M ^ r) y x := by
    intro y
    simp only [Matrix.mulVec, dotProduct, e_x, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hex_norm : ∑ z, e_x z ^ 2 = 1 := by
    simp [e_x]
  have hsch := l9_schur_pow M w B hM0 hMsym hw0 hB0 hrow r e_x
  simp_rw [hMex] at hsch
  rw [hex_norm, mul_one, ← pow_mul, mul_comm r 2] at hsch
  rw [hP2r]
  exact hsch

end return_bound

/-! ## Section 3: Modular linear-algebra and block helpers -/

section port_helpers

private lemma l9_dot_mulVec_right {P Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P Q ℝ) (x : P → ℝ) (y : Q → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma l9_dot_mulVec_left {P Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P Q ℝ) (x : Q → ℝ) (y : P → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, l9_dot_mulVec_right, dotProduct_comm]

private lemma l9_eq_zero_of_dot_self_eq_zero {P : Type*} [Fintype P] {x : P → ℝ}
    (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext p
  have hsum : ∑ q : P, x q ^ 2 = 0 := by simpa [dotProduct, sq] using h
  have hp : x p ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (x q))).1 hsum p (Finset.mem_univ p)
  exact sq_eq_zero_iff.1 hp

private lemma l9_matrix_eq_of_mulVec {P : Type*} [Fintype P] [DecidableEq P]
    {A B : Matrix P P ℝ} (h : ∀ x : P → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  ext p q
  have hx := congrFun (h (fun r => if r = q then 1 else 0)) p
  simpa [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] using hx

private lemma l9_dot_sum_add_perp {V P : Type*} [Fintype V] [Fintype P]
    {y : V → P → ℝ} {yp : P → ℝ}
    (hortho : ∀ i j, i ≠ j → y i ⬝ᵥ y j = 0)
    (hperp : ∀ i, y i ⬝ᵥ yp = 0) :
    ((∑ i, y i) + yp) ⬝ᵥ ((∑ i, y i) + yp) = (∑ i, y i ⬝ᵥ y i) + yp ⬝ᵥ yp := by
  have hs_perp : (∑ i, y i) ⬝ᵥ yp = 0 := by
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => hperp i
  have hperp_s : yp ⬝ᵥ (∑ i, y i) = 0 := by rw [dotProduct_comm, hs_perp]
  have hss : (∑ i, y i) ⬝ᵥ (∑ j, y j) = ∑ i, y i ⬝ᵥ y i := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · intro j _ hji; exact hortho i j hji.symm
    · simp
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hss, hs_perp, hperp_s]
  ring

private lemma l9_q_pow_span {P : Type*} [Fintype P] [DecidableEq P]
    (Q : Matrix P P ℝ) (b τ : ℝ) (u v : P → ℝ)
    (hQu : Q *ᵥ u = τ • u - b • v) (hQv : Q *ᵥ v = u) :
    ∀ j : ℕ, (Q ^ j) *ᵥ u = Walks.uu b τ (j + 1) • u - (b * Walks.uu b τ j) • v
  | 0 => by simp [Walks.uu]
  | j + 1 => by
    have ih := l9_q_pow_span Q b τ u v hQu hQv j
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hQu, hQv]
    have hrec : Walks.uu b τ (j + 2) = τ * Walks.uu b τ (j + 1) - b * Walks.uu b τ j := rfl
    rw [show j + 1 + 1 = j + 2 from rfl, hrec]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma l9_q_pow_v {P : Type*} [Fintype P] [DecidableEq P]
    (Q : Matrix P P ℝ) (b τ : ℝ) (u v : P → ℝ)
    (hQu : Q *ᵥ u = τ • u - b • v) (hQv : Q *ᵥ v = u) (j : ℕ) :
    (Q ^ (j + 1)) *ᵥ v = Walks.uu b τ (j + 1) • u - (b * Walks.uu b τ j) • v := by
  rw [pow_succ, ← Matrix.mulVec_mulVec, hQv]
  exact l9_q_pow_span Q b τ u v hQu hQv j

private lemma l9_span_gram {P : Type*} [Fintype P] (u v : P → ℝ) (lam α β : ℝ)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = lam) :
    (α • u + β • v) ⬝ᵥ (α • u + β • v) = α ^ 2 + 2 * lam * α * β + β ^ 2 := by
  have hvu : v ⬝ᵥ u = lam := by rw [dotProduct_comm, huv]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, huu, hvv, huv, hvu]
  simp only [smul_eq_mul]; ring

/-- Power bound on a 2D block `span{u, v}` when `|lam| ≤ b1 < 1`. -/
private lemma l9_block_le_b1_bound {P : Type*} [Fintype P] [DecidableEq P]
    (Q : Matrix P P ℝ) (b ρ' ρ lam : ℝ) (u v : P → ℝ)
    (hb0 : 0 < b) (hb1 : b < 1) (hsb_lt_ρ' : Real.sqrt b < ρ') (hρ'_lt_ρ : ρ' < ρ)
    (hρ_lt1 : ρ < 1)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = lam)
    (hQu : Q *ᵥ u = ((1 + b) * lam) • u - b • v) (hQv : Q *ᵥ v = u)
    (hlam_le : |lam| ≤ (ρ' + b / ρ') / (1 + b))
    (j : ℕ) (α β : ℝ) :
    let b1 := (ρ' + b / ρ') / (1 + b)
    let K0 := ρ' / (Real.sqrt b * ρ * (ρ - ρ'))
    let C1 := 1 + 3 * K0 / Real.sqrt (1 - b1)
    ((Q ^ j) *ᵥ (α • u + β • v)) ⬝ᵥ ((Q ^ j) *ᵥ (α • u + β • v)) ≤
      (C1 * ρ ^ j) ^ 2 * ((α • u + β • v) ⬝ᵥ (α • u + β • v)) := by
  intro b1 K0 C1
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hρ'0 : 0 < ρ' := lt_trans hsb0 hsb_lt_ρ'
  have hρ0 : 0 < ρ := lt_trans hρ'0 hρ'_lt_ρ
  have hρ'_lt1 : ρ' < 1 := lt_trans hρ'_lt_ρ hρ_lt1
  obtain ⟨hbstar_lt_b1, hb1_lt1⟩ := l9_b1_bounds hb0 hb1 hsb_lt_ρ' hρ'_lt1
  have hb1_pos : 0 < b1 := lt_trans (by positivity) hbstar_lt_b1
  have h1mb1 : 0 < 1 - b1 := sub_pos.2 hb1_lt1
  have hK0_pos : 0 < K0 := div_pos hρ'0 (mul_pos (mul_pos hsb0 hρ0) (sub_pos.2 hρ'_lt_ρ))
  have hC1_ge1 : 1 ≤ C1 := by
    have : 0 ≤ 3 * K0 / Real.sqrt (1 - b1) := by positivity
    dsimp only [C1]; linarith
  have hlam1 : |lam| ≤ 1 := hlam_le.trans hb1_lt1.le
  rcases j with _ | j
  · rw [pow_zero, Matrix.one_mulVec, pow_zero, mul_one]
    have hnn : 0 ≤ (α • u + β • v) ⬝ᵥ (α • u + β • v) :=
      Finset.sum_nonneg fun p _ => mul_self_nonneg _
    nlinarith [sq_nonneg (C1 - 1)]
  · set τ := (1 + b) * lam
    have hQpow : (Q ^ (j + 1)) *ᵥ (α • u + β • v) =
        (α * Walks.uu b τ (j + 2) + β * Walks.uu b τ (j + 1)) • u +
        (-b * (α * Walks.uu b τ (j + 1) + β * Walks.uu b τ j)) • v := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        l9_q_pow_span Q b τ u v hQu hQv (j + 1), l9_q_pow_v Q b τ u v hQu hQv j]
      ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hQpow]
    set A := α * Walks.uu b τ (j + 2) + β * Walks.uu b τ (j + 1)
    set Bv := -b * (α * Walks.uu b τ (j + 1) + β * Walks.uu b τ j)
    have hupper : (A • u + Bv • v) ⬝ᵥ (A • u + Bv • v) ≤ 2 * (A ^ 2 + Bv ^ 2) := by
      rw [l9_span_gram u v lam A Bv huu hvv huv]
      have h2ab : 2 * |A| * |Bv| ≤ A ^ 2 + Bv ^ 2 := by
        nlinarith [sq_nonneg (|A| - |Bv|), sq_abs A, sq_abs Bv]
      have h1 : |2 * lam * A * Bv| ≤ A ^ 2 + Bv ^ 2 := by
        have : |2 * lam * A * Bv| = |lam| * (2 * |A| * |Bv|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
        rw [this]
        calc |lam| * (2 * |A| * |Bv|) ≤ 1 * (A ^ 2 + Bv ^ 2) :=
              mul_le_mul hlam1 h2ab (by positivity) zero_le_one
          _ = A ^ 2 + Bv ^ 2 := one_mul _
      linarith [(abs_le.1 h1).2]
    have hlower : (1 - b1) * (α ^ 2 + β ^ 2) ≤ (α • u + β • v) ⬝ᵥ (α • u + β • v) := by
      rw [l9_span_gram u v lam α β huu hvv huv]
      have h2ab : 2 * |α| * |β| ≤ α ^ 2 + β ^ 2 := by
        nlinarith [sq_nonneg (|α| - |β|), sq_abs α, sq_abs β]
      have h3 : |2 * lam * α * β| ≤ b1 * (α ^ 2 + β ^ 2) := by
        have : |2 * lam * α * β| = |lam| * (2 * |α| * |β|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
        rw [this]
        exact mul_le_mul hlam_le h2ab (by positivity) hb1_pos.le
      linarith [(abs_le.1 h3).1]
    have huu_bd : ∀ m : ℕ, j ≤ m → |Walks.uu b τ m| ≤ K0 * ρ ^ (j + 1) := by
      intro m hjm
      have h1 := l9_uu_le_rho' hb0 hb1 hsb_lt_ρ' hρ'_lt1 hlam_le m
      have h2 := l9_nat_mul_pow_le hρ'0 hρ'_lt_ρ m
      have h3 : |Walks.uu b τ m| ≤ (ρ' / (Real.sqrt b * (ρ - ρ'))) * ρ ^ m := by
        have hdiv : ((m : ℝ) / Real.sqrt b) * ρ' ^ m = ((m : ℝ) * ρ' ^ m) / Real.sqrt b := by ring
        rw [hdiv] at h1
        have hsubne : ρ - ρ' ≠ 0 := (sub_pos.2 hρ'_lt_ρ).ne'
        have hsbne : Real.sqrt b ≠ 0 := hsb0.ne'
        calc |Walks.uu b τ m| ≤ ((m : ℝ) * ρ' ^ m) / Real.sqrt b := h1
          _ ≤ ((ρ' / (ρ - ρ')) * ρ ^ m) / Real.sqrt b :=
              div_le_div_of_nonneg_right h2 hsb0.le
          _ = (ρ' / (Real.sqrt b * (ρ - ρ'))) * ρ ^ m := by field_simp
      have h4 : ρ ^ m ≤ ρ ^ j := pow_le_pow_of_le_one hρ0.le hρ_lt1.le hjm
      have h5 : (ρ' / (Real.sqrt b * (ρ - ρ'))) * ρ ^ j = K0 * ρ ^ (j + 1) := by
        dsimp only [K0]; rw [pow_succ]; have hρne : ρ ≠ 0 := hρ0.ne'; field_simp
      exact h3.trans ((mul_le_mul_of_nonneg_left h4
        (div_nonneg hρ'0.le (mul_nonneg hsb0.le (sub_pos.2 hρ'_lt_ρ).le))).trans h5.le)
    have hu2 := huu_bd (j + 2) (by omega)
    have hu1 := huu_bd (j + 1) (by omega)
    have hu0 := huu_bd j le_rfl
    have hs2 : Walks.uu b τ (j + 2) ^ 2 ≤ (K0 * ρ ^ (j + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu2 2
    have hs1 : Walks.uu b τ (j + 1) ^ 2 ≤ (K0 * ρ ^ (j + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have hs0 : Walks.uu b τ j ^ 2 ≤ (K0 * ρ ^ (j + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
    have hA2 : A ^ 2 ≤ 2 * (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by
      have hcs : A ^ 2 ≤ 2 * ((α * Walks.uu b τ (j + 2)) ^ 2 + (β * Walks.uu b τ (j + 1)) ^ 2) := by
        dsimp only [A]
        nlinarith only [sq_nonneg (α * Walks.uu b τ (j + 2) - β * Walks.uu b τ (j + 1))]
      have hinner : (α * Walks.uu b τ (j + 2)) ^ 2 + (β * Walks.uu b τ (j + 1)) ^ 2 ≤
          (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by
        rw [mul_pow, mul_pow]
        have hα := mul_le_mul_of_nonneg_left hs2 (sq_nonneg α)
        have hβ := mul_le_mul_of_nonneg_left hs1 (sq_nonneg β)
        linarith only [hα, hβ]
      linarith only [hcs, hinner]
    have hB2 : Bv ^ 2 ≤ 2 * (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by
      have hsq2 : (α * Walks.uu b τ (j + 1) + β * Walks.uu b τ j) ^ 2 ≤
          2 * ((α * Walks.uu b τ (j + 1)) ^ 2 + (β * Walks.uu b τ j) ^ 2) := by
        nlinarith only [sq_nonneg (α * Walks.uu b τ (j + 1) - β * Walks.uu b τ j)]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
      have hinner : (α * Walks.uu b τ (j + 1)) ^ 2 + (β * Walks.uu b τ j) ^ 2 ≤
          (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by
        rw [mul_pow, mul_pow]
        have hα := mul_le_mul_of_nonneg_left hs1 (sq_nonneg α)
        have hβ := mul_le_mul_of_nonneg_left hs0 (sq_nonneg β)
        linarith only [hα, hβ]
      calc Bv ^ 2 = b ^ 2 * (α * Walks.uu b τ (j + 1) + β * Walks.uu b τ j) ^ 2 := by
            dsimp only [Bv]; ring
        _ ≤ 1 * (2 * ((α * Walks.uu b τ (j + 1)) ^ 2 + (β * Walks.uu b τ j) ^ 2)) :=
            mul_le_mul hb2 hsq2 (sq_nonneg _) zero_le_one
        _ ≤ 2 * ((K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2)) := by linarith only [hinner]
        _ = 2 * (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by ring
    have hC1_sq : 8 * K0 ^ 2 / (1 - b1) ≤ C1 ^ 2 := by
      have hsq1 : Real.sqrt (1 - b1) ^ 2 = 1 - b1 := Real.sq_sqrt h1mb1.le
      have hterm : 3 * K0 / Real.sqrt (1 - b1) ≤ C1 := by dsimp only [C1]; linarith only []
      have hterm0 : 0 ≤ 3 * K0 / Real.sqrt (1 - b1) := by positivity
      have hsq2 : (3 * K0 / Real.sqrt (1 - b1)) ^ 2 ≤ C1 ^ 2 :=
        pow_le_pow_left₀ hterm0 hterm 2
      have h9 : (3 * K0 / Real.sqrt (1 - b1)) ^ 2 = 9 * K0 ^ 2 / (1 - b1) := by
        rw [div_pow, mul_pow, hsq1]; ring
      rw [h9] at hsq2
      exact (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg K0]) h1mb1.le).trans hsq2
    have hαβ : α ^ 2 + β ^ 2 ≤ ((α • u + β • v) ⬝ᵥ (α • u + β • v)) / (1 - b1) :=
      (le_div_iff₀' h1mb1).2 hlower
    have hnn : 0 ≤ (α • u + β • v) ⬝ᵥ (α • u + β • v) :=
      Finset.sum_nonneg fun p _ => mul_self_nonneg _
    calc (A • u + Bv • v) ⬝ᵥ (A • u + Bv • v)
        ≤ 2 * (A ^ 2 + Bv ^ 2) := hupper
      _ ≤ 8 * (K0 * ρ ^ (j + 1)) ^ 2 * (α ^ 2 + β ^ 2) := by linarith only [hA2, hB2]
      _ ≤ 8 * (K0 * ρ ^ (j + 1)) ^ 2 *
            (((α • u + β • v) ⬝ᵥ (α • u + β • v)) / (1 - b1)) :=
          mul_le_mul_of_nonneg_left hαβ (by positivity)
      _ = (8 * K0 ^ 2 / (1 - b1)) * (ρ ^ (j + 1)) ^ 2 *
            ((α • u + β • v) ⬝ᵥ (α • u + β • v)) := by ring
      _ ≤ C1 ^ 2 * (ρ ^ (j + 1)) ^ 2 * ((α • u + β • v) ⬝ᵥ (α • u + β • v)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_sq (sq_nonneg _)) hnn
      _ = (C1 * ρ ^ (j + 1)) ^ 2 * ((α • u + β • v) ⬝ᵥ (α • u + β • v)) := by ring

/-- High-eigenvalue block algebra: `w = ζp u - b v`, `z = ζp u - v`, `w ⊥ z`, norm and action. -/
private lemma l9_high_block_alg {P : Type*} [Fintype P] [DecidableEq P]
    (Q : Matrix P P ℝ) (b lam ζp ζm : ℝ) (u v : P → ℝ)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hsum : ζp + ζm = (1 + b) * lam) (hprod : ζp * ζm = b) (hζp0 : ζp ≠ 0)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = lam)
    (hQu : Q *ᵥ u = ((1 + b) * lam) • u - b • v) (hQv : Q *ᵥ v = u) :
    let w := ζp • u - b • v
    let z := ζp • u - v
    w ⬝ᵥ w = ((1 - b) / (1 + b)) * (ζp ^ 2 - b ^ 2) ∧
    w ⬝ᵥ z = 0 ∧
    Q *ᵥ w = ζp • w ∧
    Q *ᵥ z = ζm • z + ((ζp ^ 2 - 1) / ζp) • w := by
  intro w z
  have hvu : v ⬝ᵥ u = lam := by rw [dotProduct_comm, huv]
  have hlam_eq : (1 + b) * (ζp * lam) = ζp ^ 2 + b := by
    linear_combination -ζp * hsum + hprod
  have hww : w ⬝ᵥ w = ((1 - b) / (1 + b)) * (ζp ^ 2 - b ^ 2) := by
    have hdot : w ⬝ᵥ w = ζp ^ 2 - 2 * b * (ζp * lam) + b ^ 2 := by
      dsimp only [w]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, huu, hvv, huv, hvu]
      simp only [smul_eq_mul]; ring
    rw [hdot]
    have h1b : (1 + b) ≠ 0 := by linarith
    field_simp
    linear_combination -2 * b * hlam_eq
  have hwz : w ⬝ᵥ z = 0 := by
    dsimp only [w, z]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, huu, hvv, huv, hvu]
    simp only [smul_eq_mul]
    linear_combination -hlam_eq
  have hQw : Q *ᵥ w = ζp • w := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hQu, hQv]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u p * hlam_eq
  have hQz : Q *ᵥ z = ζm • z + ((ζp ^ 2 - 1) / ζp) • w := by
    dsimp only [z, w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hQu, hQv]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv1 : (ζp ^ 2 - 1) / ζp * ζp = ζp ^ 2 - 1 := div_mul_cancel₀ _ hζp0
    have hdiv2 : b * ((ζp ^ 2 - 1) / ζp) = b * ζp - ζm := by
      field_simp; linear_combination hprod
    linear_combination u p * (hlam_eq - hdiv1 - hprod) + v p * hdiv2
  exact ⟨hww, hwz, hQw, hQz⟩

/-- Orthogonal projection of a vector `x` onto `span{u, v}`. -/
private lemma l9_proj_span_exists {P : Type*} [Fintype P] (u v x : P → ℝ) (lam : ℝ)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = lam) (hlam : |lam| ≤ 1) :
    ∃ α β : ℝ, u ⬝ᵥ (α • u + β • v) = u ⬝ᵥ x ∧ v ⬝ᵥ (α • u + β • v) = v ⬝ᵥ x := by
  have hvu : v ⬝ᵥ u = lam := by rw [dotProduct_comm, huv]
  by_cases h : |lam| = 1
  · have hlam2 : lam ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
    have hv_eq : v = lam • u := by
      have h0 : (v - lam • u) ⬝ᵥ (v - lam • u) = 0 := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, hvv, huu, huv, hvu]
        simp only [smul_eq_mul]; linarith
      exact sub_eq_zero.1 (l9_eq_zero_of_dot_self_eq_zero h0)
    refine ⟨u ⬝ᵥ x, 0, ?_, ?_⟩
    · rw [zero_smul, add_zero, dotProduct_smul, huu, smul_eq_mul, mul_one]
    · rw [zero_smul, add_zero, hv_eq, smul_dotProduct, dotProduct_smul, huu,
        smul_eq_mul, smul_eq_mul, mul_one, smul_dotProduct, smul_eq_mul]
  · have hlt : |lam| < 1 := lt_of_le_of_ne hlam h
    have hpos : 0 < 1 - lam ^ 2 := by
      have : lam ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
      linarith
    have hsq : Real.sqrt (1 - lam ^ 2) ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt hpos.le
    have hsne : Real.sqrt (1 - lam ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    set s := (Real.sqrt (1 - lam ^ 2))⁻¹
    set e2 := s • (v - lam • u)
    have hue2 : u ⬝ᵥ e2 = 0 := by
      dsimp only [e2]; rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, huv, huu]; simp
    have he2e2 : e2 ⬝ᵥ e2 = 1 := by
      dsimp only [e2]
      rw [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hvv, huu, huv, hvu]
      simp only [smul_eq_mul, s]
      field_simp; linarith [hsq]
    have hv_decomp : v = lam • u + Real.sqrt (1 - lam ^ 2) • e2 := by
      dsimp only [e2, s]
      rw [smul_smul, mul_inv_cancel₀ hsne, one_smul]
      ext p; simp
    have hve2 : v ⬝ᵥ e2 = Real.sqrt (1 - lam ^ 2) := by
      rw [hv_decomp, add_dotProduct, smul_dotProduct, smul_dotProduct, hue2, he2e2]; simp
    refine ⟨u ⬝ᵥ x - (e2 ⬝ᵥ x) * s * lam, (e2 ⬝ᵥ x) * s, ?_, ?_⟩
    · have hcomb : (u ⬝ᵥ x - (e2 ⬝ᵥ x) * s * lam) • u + ((e2 ⬝ᵥ x) * s) • v =
          (u ⬝ᵥ x) • u + (e2 ⬝ᵥ x) • e2 := by
        dsimp only [e2]; ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, huu, hue2]; simp
    · have hcomb : (u ⬝ᵥ x - (e2 ⬝ᵥ x) * s * lam) • u + ((e2 ⬝ᵥ x) * s) • v =
          (u ⬝ᵥ x) • u + (e2 ⬝ᵥ x) • e2 := by
        dsimp only [e2]; ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, hvu, hve2]
      conv_rhs => rw [hv_decomp, add_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]; ring

/-- High-eigenvalue block power bound under `T = (1 - Pj) * Q * (1 - Pj)`. -/
private lemma l9_block_inS_bound {P : Type*} [Fintype P] [DecidableEq P]
    (T : Matrix P P ℝ) (b ρ C1 ζp ζm : ℝ) (u v w z : P → ℝ)
    (hb1 : b < 1) (hρ0 : 0 < ρ) (hC1 : 1 ≤ C1) (hζp0 : ζp ≠ 0) (hm_le : |ζm| ≤ ρ)
    (hw_def : w = ζp • u - b • v) (hz_def : z = ζp • u - v) (hwz : w ⬝ᵥ z = 0)
    (hTw : T *ᵥ w = 0) (hTz : T *ᵥ z = ζm • z) (j : ℕ) (α β : ℝ) :
    (∃ α' β' : ℝ, (T ^ j) *ᵥ (α • u + β • v) = α' • u + β' • v) ∧
    ((T ^ j) *ᵥ (α • u + β • v)) ⬝ᵥ ((T ^ j) *ᵥ (α • u + β • v)) ≤
      (C1 * ρ ^ j) ^ 2 * ((α • u + β • v) ⬝ᵥ (α • u + β • v)) := by
  have h1mb : 1 - b ≠ 0 := by linarith
  set cw' : ℝ := α / (ζp * (1 - b)) + β / (1 - b)
  set cz' : ℝ := -(b * α) / (ζp * (1 - b)) - β / (1 - b)
  have hdecomp : α • u + β • v = cw' • w + cz' • z := by
    rw [hw_def, hz_def]
    dsimp only [cw', cz']
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hTpow_z : ∀ m : ℕ, (T ^ m) *ᵥ z = (ζm ^ m) • z := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hTz, smul_smul, ← pow_succ]
  rcases j with _ | j
  · refine ⟨⟨α, β, by simp⟩, ?_⟩
    rw [pow_zero, Matrix.one_mulVec, pow_zero, mul_one]
    have hnn : 0 ≤ (α • u + β • v) ⬝ᵥ (α • u + β • v) :=
      Finset.sum_nonneg fun p _ => mul_self_nonneg _
    nlinarith [sq_nonneg (C1 - 1)]
  · have hTj : (T ^ (j + 1)) *ᵥ (α • u + β • v) = (cz' * ζm ^ (j + 1)) • z := by
      rw [hdecomp, pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hTw, hTz, smul_zero, zero_add,
        smul_smul, Matrix.mulVec_smul, hTpow_z j, smul_smul]
      congr 1; rw [pow_succ]; ring
    refine ⟨⟨cz' * ζm ^ (j + 1) * ζp, -(cz' * ζm ^ (j + 1)), ?_⟩, ?_⟩
    · rw [hTj, hz_def]
      ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [hTj, hdecomp]
      have hpyth : (cw' • w + cz' • z) ⬝ᵥ (cw' • w + cz' • z) =
          (cw' • w) ⬝ᵥ (cw' • w) + (cz' • z) ⬝ᵥ (cz' • z) := by
        have h1 : (cw' • w) ⬝ᵥ (cz' • z) = 0 := by
          rw [smul_dotProduct, dotProduct_smul, hwz]; simp
        rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, dotProduct_comm (cz' • z), h1]
        ring
      have hwnn : 0 ≤ (cw' • w) ⬝ᵥ (cw' • w) := Finset.sum_nonneg fun p _ => mul_self_nonneg _
      have hznn : 0 ≤ (cz' • z) ⬝ᵥ (cz' • z) := Finset.sum_nonneg fun p _ => mul_self_nonneg _
      have hle_z : (cz' • z) ⬝ᵥ (cz' • z) ≤ (cw' • w + cz' • z) ⬝ᵥ (cw' • w + cz' • z) := by
        linarith
      have hnorm_lhs : ((cz' * ζm ^ (j + 1)) • z) ⬝ᵥ ((cz' * ζm ^ (j + 1)) • z) =
          (ζm ^ (j + 1)) ^ 2 * ((cz' • z) ⬝ᵥ (cz' • z)) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have hm_pow : (ζm ^ (j + 1)) ^ 2 ≤ (C1 * ρ ^ (j + 1)) ^ 2 := by
        have h1 : |ζm ^ (j + 1)| ≤ ρ ^ (j + 1) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm_le (j + 1)
        have h2 : ρ ^ (j + 1) ≤ C1 * ρ ^ (j + 1) := by nlinarith [pow_nonneg hρ0.le (j + 1)]
        rw [← sq_abs (ζm ^ (j + 1))]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      rw [hnorm_lhs]
      exact mul_le_mul hm_pow hle_z hznn (sq_nonneg _)

/-- Spectral Markov bound for high eigenvalues of `H = holdP0 G d` on a full tree ball. -/
private lemma l9_spectral_markov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hH : (SCGen.holdP0 G d).IsHermitian)
    {b1 : ℝ} (hb1_gt : 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1) < b1)
    {v : V} {r : ℕ} (hbv : SCCutsPre.FullBall G d v r) :
    let bstar := 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)
    let γ := 2 * Real.log (b1 / bstar)
    ∑ i ∈ Finset.univ.filter (fun i => b1 < |hH.eigenvalues i|),
        (hH.eigenvectorBasis i).ofLp v ^ 2 ≤ Real.exp (-(γ * r)) := by
  intro bstar γ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbstar_pos : 0 < bstar := by positivity
  have hb1_pos : 0 < b1 := lt_trans hbstar_pos hb1_gt
  set H := SCGen.holdP0 G d
  let φ : V → V → ℝ := fun i => (hH.eigenvectorBasis i).ofLp
  let lam : V → ℝ := fun i => hH.eigenvalues i
  have hHpow_eig : ∀ (m : ℕ) (i : V), (H ^ m) *ᵥ φ i = (lam i ^ m) • φ i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul,
        hH.mulVec_eigenvectorBasis i, smul_smul]
      change (lam i ^ m * lam i) • φ i = (lam i ^ (m + 1)) • φ i
      rw [← pow_succ]
  let ev : V → ℝ := fun z => if z = v then 1 else 0
  have hdiag_H : (H ^ (2 * r)) v v = ∑ i, lam i ^ (2 * r) * φ i v ^ 2 := by
    have hexp := Walks.dot_eigen_expand hH (H ^ (2 * r)) (fun i => lam i ^ (2 * r))
      (fun i => hHpow_eig (2 * r) i) ev ev
    have hlhs : ev ⬝ᵥ ((H ^ (2 * r)) *ᵥ ev) = (H ^ (2 * r)) v v := by
      simp only [Matrix.mulVec, dotProduct, ev, ite_mul, mul_ite, one_mul, zero_mul,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hdot : ∀ i, (hH.eigenvectorBasis i).ofLp ⬝ᵥ ev = φ i v := by
      intro i
      simp only [dotProduct, ev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, φ]
    rw [hlhs] at hexp
    simp_rw [hdot] at hexp
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hret : (H ^ (2 * r)) v v ≤ bstar ^ (2 * r) := l9_holdP0_pow_return_le G hd hdeg hbv
  set S := Finset.univ.filter (fun i => b1 < |lam i|)
  have hmarkov : b1 ^ (2 * r) * ∑ i ∈ S, φ i v ^ 2 ≤ (H ^ (2 * r)) v v := by
    rw [hdiag_H, Finset.mul_sum]
    have hsub : ∑ i ∈ S, b1 ^ (2 * r) * φ i v ^ 2 ≤ ∑ i ∈ S, lam i ^ (2 * r) * φ i v ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hgt : b1 < |lam i| := (Finset.mem_filter.1 hi).2
      have hpow : b1 ^ (2 * r) ≤ lam i ^ (2 * r) := by
        have hev : lam i ^ (2 * r) = |lam i| ^ (2 * r) := by rw [pow_mul, pow_mul, sq_abs]
        rw [hev]; exact pow_le_pow_left₀ hb1_pos.le hgt.le (2 * r)
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    refine hsub.trans (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
    have hpow0 : 0 ≤ lam i ^ (2 * r) := by rw [pow_mul]; positivity
    exact mul_nonneg hpow0 (sq_nonneg _)
  have hdiv : ∑ i ∈ S, φ i v ^ 2 ≤ (bstar / b1) ^ (2 * r) := by
    rw [div_pow, le_div_iff₀ (pow_pos hb1_pos (2 * r)), mul_comm]
    exact hmarkov.trans hret
  have hexp_eq : (bstar / b1) ^ (2 * r) = Real.exp (-(γ * r)) := by
    have hpos : 0 < bstar / b1 := div_pos hbstar_pos hb1_pos
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    congr 1
    have hlog : Real.log (bstar / b1) = -Real.log (b1 / bstar) := by
      rw [Real.log_div hbstar_pos.ne' hb1_pos.ne', Real.log_div hb1_pos.ne' hbstar_pos.ne']
      ring
    rw [hlog]; dsimp only [γ]; push_cast; ring
  rwa [← hexp_eq]

private lemma l9_diag_term_le {d1 b cw norm ζ a c : ℝ} (hd1 : 0 < d1) (hb0 : 0 < b) (hb1 : b < 1)
    (hcw : 0 < cw) (hge : cw ≤ norm) (hζ : |ζ| ≤ 1) :
    ((1 / Real.sqrt d1) * (ζ * a - b * c)) ^ 2 / norm ≤
      (2 / (d1 * cw)) * (a ^ 2 + c ^ 2) := by
  have hsqd : Real.sqrt d1 ^ 2 = d1 := Real.sq_sqrt hd1.le
  have h1 : (ζ * a - b * c) ^ 2 ≤ 2 * ((ζ * a) ^ 2 + (b * c) ^ 2) := by
    nlinarith only [sq_nonneg (ζ * a + b * c)]
  have hζ2 : ζ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hζ, abs_nonneg ζ]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
  have h2 : (ζ * a) ^ 2 + (b * c) ^ 2 ≤ a ^ 2 + c ^ 2 := by
    rw [mul_pow, mul_pow]; nlinarith only [hζ2, hb2, sq_nonneg a, sq_nonneg c]
  have hnum : ((1 / Real.sqrt d1) * (ζ * a - b * c)) ^ 2 ≤ (2 / d1) * (a ^ 2 + c ^ 2) := by
    rw [mul_pow, one_div, inv_pow, hsqd, ← one_div]
    calc (1 / d1) * (ζ * a - b * c) ^ 2 ≤ (1 / d1) * (2 * (a ^ 2 + c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
      _ = (2 / d1) * (a ^ 2 + c ^ 2) := by ring
  calc ((1 / Real.sqrt d1) * (ζ * a - b * c)) ^ 2 / norm
      ≤ ((1 / Real.sqrt d1) * (ζ * a - b * c)) ^ 2 / cw :=
        div_le_div_of_nonneg_left (sq_nonneg _) hcw hge
    _ ≤ ((2 / d1) * (a ^ 2 + c ^ 2)) / cw := div_le_div_of_nonneg_right hnum hcw.le
    _ = (2 / (d1 * cw)) * (a ^ 2 + c ^ 2) := by ring

end port_helpers

/-! ## Section 4: Main theorem `reg_l9_proof` -/

/-- **[L9]** (large.md §5.1): spectral projection on ports of a graph of maximum degree `≤ d + 1`. -/
theorem reg_l9_proof {d : ℕ} (hd : 2 ≤ d) : RegL9Stmt d := by
  intro ρ hρ_lo hρ_hi
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set b : ℝ := 1 / (d : ℝ) with hbdef
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by
    rw [hbdef, div_lt_one hd0]; linarith
  have hsb_eq : Real.sqrt b = Real.sqrt ((d : ℝ)⁻¹) := by rw [hbdef, one_div]
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hb_lt_sb : b < Real.sqrt b := by
    have : b ^ 2 < Real.sqrt b ^ 2 := by rw [hsqb]; nlinarith
    nlinarith [sq_nonneg (Real.sqrt b - b)]
  have hsb_lt_ρ : Real.sqrt b < ρ := by rw [hsb_eq]; exact hρ_lo
  have hρ0 : 0 < ρ := lt_trans hsb0 hsb_lt_ρ
  set ρ' : ℝ := (Real.sqrt b + ρ) / 2 with hρ'def
  have hsb_lt_ρ' : Real.sqrt b < ρ' := by linarith
  have hρ'_lt_ρ : ρ' < ρ := by linarith
  have hρ'0 : 0 < ρ' := lt_trans hsb0 hsb_lt_ρ'
  have hρ'_lt1 : ρ' < 1 := lt_trans hρ'_lt_ρ hρ_hi
  set bstar : ℝ := 2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1) with hbstardef
  have hbstar_eq : 2 * Real.sqrt b / (1 + b) = bstar := by
    rw [hsb_eq, hbdef, hbstardef]; exact l9_bstar_eq hd
  set b1 : ℝ := (ρ' + b / ρ') / (1 + b) with hb1def
  have hbstar_pos : 0 < bstar := by positivity
  obtain ⟨hbstar_lt_b1', hb1_lt1⟩ := l9_b1_bounds hb0 hb1 hsb_lt_ρ' hρ'_lt1
  have hbstar_lt_b1 : bstar < b1 := by rwa [← hbstar_eq]
  have hb1_pos : 0 < b1 := lt_trans hbstar_pos hbstar_lt_b1
  set K0 : ℝ := ρ' / (Real.sqrt b * ρ * (ρ - ρ')) with hK0def
  have hK0_pos : 0 < K0 := div_pos hρ'0 (mul_pos (mul_pos hsb0 hρ0) (sub_pos.2 hρ'_lt_ρ))
  set C1 : ℝ := 1 + 3 * K0 / Real.sqrt (1 - b1) with hC1def
  have h1mb1 : 0 < 1 - b1 := sub_pos.2 hb1_lt1
  have hC1_ge1 : 1 ≤ C1 := by
    have : 0 ≤ 3 * K0 / Real.sqrt (1 - b1) := by positivity
    linarith
  set cw : ℝ := ((1 - b) / (1 + b)) * (b * (1 - b)) with hcwdef
  have hcw_pos : 0 < cw :=
    mul_pos (div_pos (sub_pos.2 hb1) (by linarith only [hb0])) (mul_pos hb0 (sub_pos.2 hb1))
  set C2 : ℝ := 4 / (((d : ℝ) + 1) * cw) with hC2def
  set C : ℝ := max C1 C2 with hCdef
  have hC0 : 0 ≤ C := le_trans (by linarith) (le_max_left C1 C2)
  set γ : ℝ := 2 * Real.log (b1 / bstar) with hγdef
  have hγ_pos : 0 < γ :=
    mul_pos (by norm_num) (Real.log_pos ((one_lt_div hbstar_pos).2 hbstar_lt_b1))
  refine ⟨C, γ, hC0, hγ_pos, ?_⟩
  intro V _ _ G _ hdeg σs
  classical
  -- Operators on P = V × Fin (d + 1)
  let U : Matrix (V × Fin (d + 1)) V ℝ := Walks.portU V d
  let J : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ := σs.Jm
  let Q : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ := portQ G d σs
  have hJJ : J * J = 1 := σs.Jm_mul_Jm
  have hJT : Jᵀ = J := σs.Jm_transpose
  have hUU : Uᵀ * U = 1 := Walks.portU_transpose_mul
  let H : Matrix V V ℝ := SCGen.holdP0 G d
  have hUJU : Uᵀ * J * U = H := SCTransport.nb_UJU_eq_holdP0 σs
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact SCTransport.holdP0_transpose G
  let φ : V → V → ℝ := fun i => (hH.eigenvectorBasis i).ofLp
  let lam : V → ℝ := fun i => hH.eigenvalues i
  have hφ_eig : ∀ i, H *ᵥ φ i = lam i • φ i := fun i => hH.mulVec_eigenvectorBasis i
  have hφ_ortho : ∀ i j, φ i ⬝ᵥ φ j = if i = j then 1 else 0 := by
    have hWtW : (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
        (hH.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    intro i j
    have h := congrFun (congrFun hWtW i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hH.eigenvectorUnitary_apply,
      Matrix.one_apply] at h
    exact h
  have hφ_complete : ∀ f : V → ℝ, (∀ i, φ i ⬝ᵥ f = 0) → f = 0 := by
    have hWWt : (hH.eigenvectorUnitary : Matrix V V ℝ) *
        (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
      have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    intro f hf
    set W : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
    have h1 : f = W *ᵥ (Wᵀ *ᵥ f) := by rw [Matrix.mulVec_mulVec, hWWt, Matrix.one_mulVec]
    rw [h1]
    have h2 : Wᵀ *ᵥ f = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, hH.eigenvectorUnitary_apply]
      exact hf i
    rw [h2, Matrix.mulVec_zero]
  -- Port lifts u_i = U φ_i, v_i = J U φ_i
  let u : V → (V × Fin (d + 1)) → ℝ := fun i => U *ᵥ φ i
  let v : V → (V × Fin (d + 1)) → ℝ := fun i => J *ᵥ (U *ᵥ φ i)
  have huu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    dsimp only [u]
    rw [l9_dot_mulVec_left, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, hφ_ortho]
  have hvv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    dsimp only [v]
    rw [l9_dot_mulVec_left, hJT, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
    exact huu i j
  have huv : ∀ i j, u i ⬝ᵥ v j = if i = j then lam j else 0 := by
    intro i j
    dsimp only [u, v]
    rw [l9_dot_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hUJU, hφ_eig j, dotProduct_smul, smul_eq_mul, hφ_ortho i j]
    split_ifs <;> ring
  have hvu : ∀ i j, v i ⬝ᵥ u j = if i = j then lam i else 0 := by
    intro i j
    rw [dotProduct_comm, huv j i]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hlam_abs : ∀ i, |lam i| ≤ 1 := by
    intro i
    have h1 : 0 ≤ (u i - v i) ⬝ᵥ (u i - v i) := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    have h2 : 0 ≤ (u i + v i) ⬝ᵥ (u i + v i) := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, huu i i, hvv i i, huv i i, hvu i i] at h1
    rw [add_dotProduct, dotProduct_add, dotProduct_add, huu i i, hvv i i, huv i i, hvu i i] at h2
    simp only [if_true] at h1 h2
    rw [abs_le]; constructor <;> linarith
  -- Action of Q on u_i, v_i, and W_⊥
  have hCU : Walks.Cop U b (1 + b) * U = U := by
    simp only [Walks.Cop, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
      hUU, Matrix.mul_one]
    rw [← sub_smul, add_sub_cancel_right, one_smul]
  have hQu : ∀ i, Q *ᵥ u i = ((1 + b) * lam i) • u i - b • v i := by
    intro i
    show (Walks.Cop U b (1 + b) * J) *ᵥ (U *ᵥ φ i) = _
    rw [← Matrix.mulVec_mulVec]
    dsimp only [Walks.Cop, u, v]
    have h1 : (U * Uᵀ) *ᵥ (J *ᵥ (U *ᵥ φ i)) = U *ᵥ (H *ᵥ φ i) := by
      rw [← hUJU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      h1, hφ_eig i, Matrix.mulVec_smul, smul_smul]
  have hQv : ∀ i, Q *ᵥ v i = u i := by
    intro i
    show (Walks.Cop U b (1 + b) * J) *ᵥ (J *ᵥ (U *ᵥ φ i)) = U *ᵥ φ i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJJ, Matrix.mul_one, Matrix.mulVec_mulVec, hCU]
  have hQperp : ∀ x : (V × Fin (d + 1)) → ℝ,
      (∀ i, u i ⬝ᵥ x = 0 ∧ v i ⬝ᵥ x = 0) →
      Q *ᵥ x = (-b) • (J *ᵥ x) ∧ (∀ i, u i ⬝ᵥ ((-b) • (J *ᵥ x)) = 0 ∧
        v i ⬝ᵥ ((-b) • (J *ᵥ x)) = 0) := by
    intro x hx
    have hUtJx : Uᵀ *ᵥ (J *ᵥ x) = 0 := by
      apply hφ_complete
      intro i
      have h1 : φ i ⬝ᵥ (Uᵀ *ᵥ (J *ᵥ x)) = v i ⬝ᵥ x := by
        rw [l9_dot_mulVec_right, Matrix.transpose_transpose, l9_dot_mulVec_right, hJT]
      rw [h1]; exact (hx i).2
    have hQx : Q *ᵥ x = (-b) • (J *ᵥ x) := by
      show (Walks.Cop U b (1 + b) * J) *ᵥ x = _
      rw [← Matrix.mulVec_mulVec]
      dsimp only [Walks.Cop]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hUtJx, Matrix.mulVec_zero, smul_zero, zero_sub, neg_smul]
    refine ⟨hQx, fun i => ?_⟩
    have h1 : u i ⬝ᵥ (J *ᵥ x) = v i ⬝ᵥ x := by rw [l9_dot_mulVec_right, hJT]
    have h2 : v i ⬝ᵥ (J *ᵥ x) = u i ⬝ᵥ x := by
      rw [l9_dot_mulVec_right, hJT]; dsimp only [v, u]
      rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, h2, (hx i).1, (hx i).2]
    simp
  -- High-eigenvalue index set S and roots
  let S : Finset V := Finset.univ.filter (fun i => b1 < |lam i|)
  let ζp : V → ℝ := fun i =>
    let τi := (1 + b) * lam i
    if 0 ≤ lam i then (τi + Real.sqrt (τi ^ 2 - 4 * b)) / 2
    else (τi - Real.sqrt (τi ^ 2 - 4 * b)) / 2
  let ζm : V → ℝ := fun i =>
    let τi := (1 + b) * lam i
    if 0 ≤ lam i then (τi - Real.sqrt (τi ^ 2 - 4 * b)) / 2
    else (τi + Real.sqrt (τi ^ 2 - 4 * b)) / 2
  have hS_roots : ∀ i ∈ S, ζp i + ζm i = (1 + b) * lam i ∧ ζp i * ζm i = b ∧
      ρ' < |ζp i| ∧ |ζp i| ≤ 1 ∧ |ζm i| < Real.sqrt b := by
    intro i hi
    have hgt1 : b1 < |lam i| := (Finset.mem_filter.1 hi).2
    have hgt : 2 * Real.sqrt b / (1 + b) < |lam i| := lt_trans hbstar_lt_b1' hgt1
    obtain ⟨-, hsum, hprod, -, hp1, hm_lt, -, hiff⟩ :=
      l9_roots_props hb0 hb1 hsb_lt_ρ' (hlam_abs i) hgt
    have hp_gt : ρ' < |ζp i| := by
      by_contra hle; push Not at hle
      have : |lam i| ≤ b1 := hiff.2 hle
      linarith
    exact ⟨hsum, hprod, hp_gt, hp1, hm_lt⟩
  let wv : V → (V × Fin (d + 1)) → ℝ := fun i => ζp i • u i - b • v i
  let zv : V → (V × Fin (d + 1)) → ℝ := fun i => ζp i • u i - v i
  have hS_alg : ∀ i ∈ S,
      wv i ⬝ᵥ wv i = ((1 - b) / (1 + b)) * (ζp i ^ 2 - b ^ 2) ∧
      wv i ⬝ᵥ zv i = 0 ∧ Q *ᵥ wv i = ζp i • wv i ∧
      Q *ᵥ zv i = ζm i • zv i + ((ζp i ^ 2 - 1) / ζp i) • wv i := by
    intro i hi
    obtain ⟨hsum, hprod, hp_gt, -, -⟩ := hS_roots i hi
    have hζp0 : ζp i ≠ 0 := by intro h0; rw [h0, abs_zero] at hp_gt; linarith
    exact l9_high_block_alg Q b (lam i) (ζp i) (ζm i) (u i) (v i) hb0 hb1 hsum hprod hζp0
      (by simp [huu]) (by simp [hvv]) (by simp [huv]) (hQu i) (hQv i)
  have hwv_norm_ge : ∀ i ∈ S, cw ≤ wv i ⬝ᵥ wv i := by
    intro i hi
    rw [(hS_alg i hi).1, hcwdef]
    obtain ⟨-, -, hp_gt, -, -⟩ := hS_roots i hi
    have h1 : b < ζp i ^ 2 := by
      have : Real.sqrt b ^ 2 < |ζp i| ^ 2 :=
        pow_lt_pow_left₀ (lt_trans hsb_lt_ρ' hp_gt) hsb0.le (by norm_num)
      rwa [hsqb, sq_abs] at this
    exact mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg (by linarith) (by linarith))
  have hwv_norm_pos : ∀ i ∈ S, 0 < wv i ⬝ᵥ wv i :=
    fun i hi => lt_of_lt_of_le hcw_pos (hwv_norm_ge i hi)
  have hwv_ortho : ∀ i j, i ≠ j → wv i ⬝ᵥ wv j = 0 := by
    intro i j hij
    dsimp only [wv]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, huu i j, hvv i j, huv i j, hvu i j]
    simp [hij]
  -- Projection Pj
  let what : V → (V × Fin (d + 1)) → ℝ := fun i => (Real.sqrt (wv i ⬝ᵥ wv i))⁻¹ • wv i
  have hwhat_ortho : ∀ i ∈ S, ∀ j ∈ S, what i ⬝ᵥ what j = if i = j then 1 else 0 := by
    intro i hi j hj
    dsimp only [what]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases h : i = j
    · subst h; rw [if_pos rfl]
      have hpos := hwv_norm_pos i hi
      have hsq : Real.sqrt (wv i ⬝ᵥ wv i) ^ 2 = wv i ⬝ᵥ wv i := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (wv i ⬝ᵥ wv i) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp; linarith [hsq]
    · rw [if_neg h, hwv_ortho i j h]; ring
  let Pj : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ :=
    fun p q => ∑ i ∈ S, what i p * what i q
  have hPj_mulVec : ∀ x : (V × Fin (d + 1)) → ℝ,
      Pj *ᵥ x = ∑ i ∈ S, (what i ⬝ᵥ x) • what i := by
    intro x; ext p
    simp only [Pj, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun q _ => by ring
  have hPj_what : ∀ i ∈ S, Pj *ᵥ what i = what i := by
    intro i hi
    rw [hPj_mulVec, Finset.sum_eq_single i]
    · rw [hwhat_ortho i hi i hi, if_pos rfl, one_smul]
    · intro j hj hji; rw [hwhat_ortho j hj i hi, if_neg hji, zero_smul]
    · intro h; exact absurd hi h
  have hPj_wv : ∀ i ∈ S, Pj *ᵥ wv i = wv i := by
    intro i hi
    have hne : Real.sqrt (wv i ⬝ᵥ wv i) ≠ 0 := (Real.sqrt_pos.2 (hwv_norm_pos i hi)).ne'
    have h1 : wv i = Real.sqrt (wv i ⬝ᵥ wv i) • what i := by
      dsimp only [what]; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [h1, Matrix.mulVec_smul, hPj_what i hi]
  -- (1) Pjᵀ = Pj
  have hPj_trans : Pjᵀ = Pj := by
    ext p q
    show ∑ i ∈ S, what i q * what i p = ∑ i ∈ S, what i p * what i q
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- (2) Pj * Pj = Pj
  have hPj_idem : Pj * Pj = Pj := by
    apply l9_matrix_eq_of_mulVec; intro x
    rw [← Matrix.mulVec_mulVec, hPj_mulVec x, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Matrix.mulVec_smul, hPj_what i hi]
  -- (3) Q * Pj = Pj * Q * Pj
  have hQPj : Q * Pj = Pj * Q * Pj := by
    apply l9_matrix_eq_of_mulVec; intro x
    have hQwhat : ∀ i ∈ S, Q *ᵥ what i = ζp i • what i := by
      intro i hi; dsimp only [what]; rw [Matrix.mulVec_smul, (hS_alg i hi).2.2.1, smul_comm]
    have h1 : (Q * Pj) *ᵥ x = ∑ i ∈ S, ((what i ⬝ᵥ x) * ζp i) • what i := by
      rw [← Matrix.mulVec_mulVec, hPj_mulVec x, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.mulVec_smul, hQwhat i hi, smul_smul]
    rw [h1]
    conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Matrix.mulVec_smul, hPj_what i hi]
  -- (4) Power bound for T = (1 - Pj) * Q * (1 - Pj)
  let T : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ := (1 - Pj) * Q * (1 - Pj)
  have hT_apply : ∀ y : (V × Fin (d + 1)) → ℝ, T *ᵥ y = (1 - Pj) *ᵥ (Q *ᵥ ((1 - Pj) *ᵥ y)) :=
    fun y => by dsimp only [T]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hone_sub : ∀ y : (V × Fin (d + 1)) → ℝ, (1 - Pj) *ᵥ y = y - Pj *ᵥ y := fun y => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hPj_zero_of_perp : ∀ x : (V × Fin (d + 1)) → ℝ,
      (∀ i, u i ⬝ᵥ x = 0 ∧ v i ⬝ᵥ x = 0) → Pj *ᵥ x = 0 := by
    intro x hx; rw [hPj_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : wv i ⬝ᵥ x = 0 := by
      dsimp only [wv]; rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, (hx i).1, (hx i).2]
      simp
    have h1 : what i ⬝ᵥ x = 0 := by dsimp only [what]; rw [smul_dotProduct, h0, smul_zero]
    rw [h1, zero_smul]
  have hPj_zero_of_notS : ∀ i, i ∉ S → ∀ α β : ℝ, Pj *ᵥ (α • u i + β • v i) = 0 := by
    intro i hi α β; rw [hPj_mulVec]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have h0 : wv k ⬝ᵥ (α • u i + β • v i) = 0 := by
      dsimp only [wv]
      rw [dotProduct_add, sub_dotProduct, sub_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        huu k i, hvv k i, huv k i, hvu k i]
      simp [hki]
    have h1 : what k ⬝ᵥ (α • u i + β • v i) = 0 := by
      dsimp only [what]; rw [smul_dotProduct, h0, smul_zero]
    rw [h1, zero_smul]
  have hT_perp : ∀ (j : ℕ) (xp : (V × Fin (d + 1)) → ℝ),
      (∀ i, u i ⬝ᵥ xp = 0 ∧ v i ⬝ᵥ xp = 0) →
      (∀ i, u i ⬝ᵥ ((T ^ j) *ᵥ xp) = 0 ∧ v i ⬝ᵥ ((T ^ j) *ᵥ xp) = 0) ∧
      ((T ^ j) *ᵥ xp) ⬝ᵥ ((T ^ j) *ᵥ xp) ≤ (C1 * ρ ^ j) ^ 2 * (xp ⬝ᵥ xp) := by
    intro j
    induction j with
    | zero =>
      intro xp hxp
      rw [pow_zero, Matrix.one_mulVec, pow_zero, mul_one]
      refine ⟨hxp, ?_⟩
      have hnn : 0 ≤ xp ⬝ᵥ xp := Finset.sum_nonneg fun p _ => mul_self_nonneg _
      nlinarith only [sq_nonneg (C1 - 1), hC1_ge1, hnn]
    | succ j ih =>
      intro xp hxp
      obtain ⟨hQxp, hQxp_perp⟩ := hQperp xp hxp
      have hTxp : T *ᵥ xp = (-b) • (J *ᵥ xp) := by
        rw [hT_apply, hone_sub xp, hPj_zero_of_perp xp hxp, sub_zero, hQxp, hone_sub,
          hPj_zero_of_perp _ hQxp_perp, sub_zero]
      rw [pow_succ, ← Matrix.mulVec_mulVec, hTxp]
      obtain ⟨hper, hbd⟩ := ih _ hQxp_perp
      refine ⟨hper, ?_⟩
      have hnorm : ((-b) • (J *ᵥ xp)) ⬝ᵥ ((-b) • (J *ᵥ xp)) = b ^ 2 * (xp ⬝ᵥ xp) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Walks.dot_J J hJJ hJT xp]; ring
      rw [hnorm] at hbd
      have hnn : 0 ≤ xp ⬝ᵥ xp := Finset.sum_nonneg fun p _ => mul_self_nonneg _
      have hb2_le : b ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hb0.le (hb_lt_sb.trans hsb_lt_ρ).le 2
      calc ((T ^ j) *ᵥ ((-b) • (J *ᵥ xp))) ⬝ᵥ ((T ^ j) *ᵥ ((-b) • (J *ᵥ xp)))
          ≤ (C1 * ρ ^ j) ^ 2 * (b ^ 2 * (xp ⬝ᵥ xp)) := hbd
        _ ≤ (C1 * ρ ^ j) ^ 2 * (ρ ^ 2 * (xp ⬝ᵥ xp)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2_le hnn) (sq_nonneg _)
        _ = (C1 * ρ ^ (j + 1)) ^ 2 * (xp ⬝ᵥ xp) := by rw [pow_succ]; ring
  have hT_block : ∀ (i : V) (j : ℕ) (α β : ℝ),
      (∃ α' β' : ℝ, (T ^ j) *ᵥ (α • u i + β • v i) = α' • u i + β' • v i) ∧
      ((T ^ j) *ᵥ (α • u i + β • v i)) ⬝ᵥ ((T ^ j) *ᵥ (α • u i + β • v i)) ≤
        (C1 * ρ ^ j) ^ 2 * ((α • u i + β • v i) ⬝ᵥ (α • u i + β • v i)) := by
    intro i j α β
    by_cases hi : i ∈ S
    · obtain ⟨-, -, hp_gt, -, hm_lt⟩ := hS_roots i hi
      obtain ⟨-, hwz, -, hQz⟩ := hS_alg i hi
      have hζp0 : ζp i ≠ 0 := by intro h0; rw [h0, abs_zero] at hp_gt; linarith
      have hPj_zv : Pj *ᵥ zv i = 0 := by
        rw [hPj_mulVec]
        refine Finset.sum_eq_zero fun k hk => ?_
        have h0 : wv k ⬝ᵥ zv i = 0 := by
          by_cases hki : k = i
          · subst hki; exact hwz
          · dsimp only [wv, zv]
            simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
              huu k i, hvv k i, huv k i, hvu k i, hki, ↓reduceIte, smul_zero, sub_self]
        have h1 : what k ⬝ᵥ zv i = 0 := by dsimp only [what]; rw [smul_dotProduct, h0, smul_zero]
        rw [h1, zero_smul]
      have hTw : T *ᵥ wv i = 0 := by
        rw [hT_apply, hone_sub (wv i), hPj_wv i hi, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hTz : T *ᵥ zv i = ζm i • zv i := by
        rw [hT_apply, hone_sub (zv i), hPj_zv, sub_zero, hQz, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hone_sub (zv i), hPj_zv, sub_zero, hone_sub (wv i), hPj_wv i hi,
          sub_self, smul_zero, add_zero]
      exact l9_block_inS_bound T b ρ C1 (ζp i) (ζm i) (u i) (v i) (wv i) (zv i)
        hb1 hρ0 hC1_ge1 hζp0 (hm_lt.trans hsb_lt_ρ).le rfl rfl hwz hTw hTz j α β
    · have hlam_le : |lam i| ≤ b1 := by
        by_contra hlt; push Not at hlt
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      have hTQ : ∀ (m : ℕ) (α₀ β₀ : ℝ),
          (T ^ m) *ᵥ (α₀ • u i + β₀ • v i) = (Q ^ m) *ᵥ (α₀ • u i + β₀ • v i) ∧
          ∃ α' β' : ℝ, (Q ^ m) *ᵥ (α₀ • u i + β₀ • v i) = α' • u i + β' • v i := by
        intro m
        induction m with
        | zero => intro α₀ β₀; exact ⟨by simp, α₀, β₀, by simp⟩
        | succ m ihm =>
          intro α₀ β₀
          have hstep : Q *ᵥ (α₀ • u i + β₀ • v i) =
              (α₀ * ((1 + b) * lam i) + β₀) • u i + (-b * α₀) • v i := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hQu i, hQv i]
            ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hTstep : T *ᵥ (α₀ • u i + β₀ • v i) = Q *ᵥ (α₀ • u i + β₀ • v i) := by
            rw [hT_apply, hone_sub (α₀ • u i + β₀ • v i), hPj_zero_of_notS i hi α₀ β₀, sub_zero,
              hstep, hone_sub, hPj_zero_of_notS i hi, sub_zero]
          rw [pow_succ T m, pow_succ Q m, ← Matrix.mulVec_mulVec _ (T ^ m) T,
            ← Matrix.mulVec_mulVec _ (Q ^ m) Q, hTstep, hstep]
          exact ihm _ _
      obtain ⟨heq, hspan⟩ := hTQ j α β
      refine ⟨by rwa [heq], ?_⟩
      rw [heq]
      exact l9_block_le_b1_bound Q b ρ' ρ (lam i) (u i) (v i) hb0 hb1 hsb_lt_ρ' hρ'_lt_ρ hρ_hi
        (by simp [huu]) (by simp [hvv]) (by simp [huv]) (hQu i) (hQv i) hlam_le j α β
  have hpow_bound : ∀ (j : ℕ) (x : (V × Fin (d + 1)) → ℝ),
      ∑ p, ((T ^ j) *ᵥ x) p ^ 2 ≤ (C * ρ ^ j) ^ 2 * ∑ p, x p ^ 2 := by
    intro j x
    have hcomp_ex : ∀ i, ∃ α β : ℝ, u i ⬝ᵥ (α • u i + β • v i) = u i ⬝ᵥ x ∧
        v i ⬝ᵥ (α • u i + β • v i) = v i ⬝ᵥ x := fun i =>
      l9_proj_span_exists (u i) (v i) x (lam i) (by simp [huu]) (by simp [hvv]) (by simp [huv])
        (hlam_abs i)
    choose αf βf hproj using hcomp_ex
    let xcomp : V → (V × Fin (d + 1)) → ℝ := fun i => αf i • u i + βf i • v i
    let xp : (V × Fin (d + 1)) → ℝ := x - ∑ i, xcomp i
    have hx_eq : x = (∑ i, xcomp i) + xp := by dsimp only [xp]; ext p; simp
    have hspan_ortho : ∀ (y : V → (V × Fin (d + 1)) → ℝ),
        (∀ i, ∃ α β : ℝ, y i = α • u i + β • v i) → ∀ i k, i ≠ k → y i ⬝ᵥ y k = 0 := by
      intro y hy i k hik
      obtain ⟨α₁, β₁, h1⟩ := hy i
      obtain ⟨α₂, β₂, h2⟩ := hy k
      rw [h1, h2, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, huu i k, hvv i k, huv i k, hvu i k]
      simp [hik]
    have hspan_perp : ∀ (y : V → (V × Fin (d + 1)) → ℝ) (yp : (V × Fin (d + 1)) → ℝ),
        (∀ i, ∃ α β : ℝ, y i = α • u i + β • v i) →
        (∀ i, u i ⬝ᵥ yp = 0 ∧ v i ⬝ᵥ yp = 0) → ∀ i, y i ⬝ᵥ yp = 0 := by
      intro y yp hy hyp i
      obtain ⟨α, β, h1⟩ := hy i
      rw [h1, add_dotProduct, smul_dotProduct, smul_dotProduct, (hyp i).1, (hyp i).2]; simp
    have hxp_perp : ∀ k, u k ⬝ᵥ xp = 0 ∧ v k ⬝ᵥ xp = 0 := by
      intro k
      have hu_other : ∀ i, i ≠ k → u k ⬝ᵥ xcomp i = 0 := by
        intro i hik; dsimp only [xcomp]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, huu k i, huv k i]
        simp [Ne.symm hik]
      have hv_other : ∀ i, i ≠ k → v k ⬝ᵥ xcomp i = 0 := by
        intro i hik; dsimp only [xcomp]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hvu k i, hvv k i]
        simp [Ne.symm hik]
      dsimp only [xp]
      constructor
      · rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single k
          (fun i _ hik => hu_other i hik) (by simp), (hproj k).1, sub_self]
      · rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single k
          (fun i _ hik => hv_other i hik) (by simp), (hproj k).2, sub_self]
    have hTi := fun i => hT_block i j (αf i) (βf i)
    obtain ⟨hTp_perp, hTp_bd⟩ := hT_perp j xp hxp_perp
    have hTx_eq : (T ^ j) *ᵥ x = (∑ i, (T ^ j) *ᵥ xcomp i) + (T ^ j) *ᵥ xp := by
      conv_lhs => rw [hx_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_sum]
    have hdot_sq : ∀ f : (V × Fin (d + 1)) → ℝ, ∑ p, f p ^ 2 = f ⬝ᵥ f := fun f => by
      simp [dotProduct, sq]
    rw [hdot_sq, hdot_sq, hTx_eq,
      l9_dot_sum_add_perp (hspan_ortho _ (fun i => (hTi i).1))
        (hspan_perp _ _ (fun i => (hTi i).1) hTp_perp)]
    have hx_norm : x ⬝ᵥ x = (∑ i, xcomp i ⬝ᵥ xcomp i) + xp ⬝ᵥ xp := by
      conv_lhs => rw [hx_eq]
      exact l9_dot_sum_add_perp (hspan_ortho _ (fun i => ⟨αf i, βf i, rfl⟩))
        (hspan_perp _ _ (fun i => ⟨αf i, βf i, rfl⟩) hxp_perp)
    have hC1_le_C : (C1 * ρ ^ j) ^ 2 ≤ (C * ρ ^ j) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (pow_nonneg hρ0.le j)) 2
    have hxnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    calc (∑ i, ((T ^ j) *ᵥ xcomp i) ⬝ᵥ ((T ^ j) *ᵥ xcomp i)) +
            ((T ^ j) *ᵥ xp) ⬝ᵥ ((T ^ j) *ᵥ xp)
        ≤ (∑ i, (C1 * ρ ^ j) ^ 2 * (xcomp i ⬝ᵥ xcomp i)) + (C1 * ρ ^ j) ^ 2 * (xp ⬝ᵥ xp) :=
          add_le_add (Finset.sum_le_sum fun i _ => (hTi i).2) hTp_bd
      _ = (C1 * ρ ^ j) ^ 2 * ((∑ i, xcomp i ⬝ᵥ xcomp i) + xp ⬝ᵥ xp) := by
          rw [← Finset.mul_sum]; ring
      _ = (C1 * ρ ^ j) ^ 2 * (x ⬝ᵥ x) := by rw [← hx_norm]
      _ ≤ (C * ρ ^ j) ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hC1_le_C hxnn
  -- (5) Diagonal entry bound on full tree balls
  have hdiag_bound : ∀ (r : ℕ) (p : V × Fin (d + 1)), SCCutsPre.FullBall G d p.1 r →
      (∀ u, G.Adj p.1 u → σs.slot p.1 u = p.2 → SCCutsPre.FullBall G d u r) →
      Pj p p ≤ C * Real.exp (-(γ * r)) := by
    intro r p hball1 hball2
    have hball_j : SCCutsPre.FullBall G d (σs.jmap p).1 r := by
      dsimp only [Walks.SlotLabel.jmap]
      split_ifs with h
      · exact hball2 h.choose h.choose_spec.1 h.choose_spec.2
      · exact hball1
    have hU_apply : ∀ (i : V) (q : V × Fin (d + 1)),
        u i q = (1 / Real.sqrt ((d : ℝ) + 1)) * φ i q.1 := by
      intro i q
      show ∑ w : V, (if q.1 = w then 1 / Real.sqrt ((d : ℝ) + 1) else 0) * φ i w = _
      rw [Finset.sum_eq_single q.1]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    have hv_apply : ∀ (i : V) (q : V × Fin (d + 1)),
        v i q = (1 / Real.sqrt ((d : ℝ) + 1)) * φ i (σs.jmap q).1 := by
      intro i q; dsimp only [v, J]; rw [σs.Jm_mulVec]; exact hU_apply i (σs.jmap q)
    have hterm : ∀ i ∈ S, what i p * what i p ≤
        (2 / (((d : ℝ) + 1) * cw)) * (φ i p.1 ^ 2 + φ i (σs.jmap p).1 ^ 2) := by
      intro i hi
      obtain ⟨-, -, -, hp1, -⟩ := hS_roots i hi
      have hpos := hwv_norm_pos i hi
      have hge := hwv_norm_ge i hi
      have hsqw : Real.sqrt (wv i ⬝ᵥ wv i) ^ 2 = wv i ⬝ᵥ wv i := Real.sq_sqrt hpos.le
      have hwhat_sq : what i p * what i p = wv i p ^ 2 / (wv i ⬝ᵥ wv i) := by
        dsimp only [what]; simp only [Pi.smul_apply, smul_eq_mul]
        calc (Real.sqrt (wv i ⬝ᵥ wv i))⁻¹ * wv i p * ((Real.sqrt (wv i ⬝ᵥ wv i))⁻¹ * wv i p)
            = wv i p ^ 2 / Real.sqrt (wv i ⬝ᵥ wv i) ^ 2 := by ring
          _ = wv i p ^ 2 / (wv i ⬝ᵥ wv i) := by rw [hsqw]
      have hwval : wv i p = (1 / Real.sqrt ((d : ℝ) + 1)) *
          (ζp i * φ i p.1 - b * φ i (σs.jmap p).1) := by
        dsimp only [wv]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hU_apply, hv_apply]; ring
      rw [hwhat_sq, hwval]
      exact l9_diag_term_le hd1 hb0 hb1 hcw_pos hge hp1
    have hsp1 := l9_spectral_markov G hd hdeg hH hbstar_lt_b1 hball1
    have hsp2 := l9_spectral_markov G hd hdeg hH hbstar_lt_b1 hball_j
    calc Pj p p
        = ∑ i ∈ S, what i p * what i p := rfl
      _ ≤ ∑ i ∈ S, (2 / (((d : ℝ) + 1) * cw)) * (φ i p.1 ^ 2 + φ i (σs.jmap p).1 ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (2 / (((d : ℝ) + 1) * cw)) *
            ((∑ i ∈ S, φ i p.1 ^ 2) + (∑ i ∈ S, φ i (σs.jmap p).1 ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 / (((d : ℝ) + 1) * cw)) * (Real.exp (-(γ * r)) + Real.exp (-(γ * r))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsp1 hsp2) (by positivity)
      _ = C2 * Real.exp (-(γ * r)) := by rw [hC2def]; ring
      _ ≤ C * Real.exp (-(γ * r)) :=
          mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.exp_pos _).le
  exact ⟨Pj, hPj_trans, hPj_idem, hQPj, hpow_bound, hdiag_bound⟩

end CritFPTAS.SCLarge
