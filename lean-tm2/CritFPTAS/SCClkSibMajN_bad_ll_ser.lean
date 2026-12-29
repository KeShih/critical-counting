import CritFPTAS.SCClkSibMajDefs

/-!
# BAD-L helper (private split of `bad_ll`): prefix series, arm sizes, two-case decay

* Prefix moments: `Π(σ) = ∏(l+2)` dominates `1 + k + L` (`rdn_lls_moment`), `armSz σ s ≤ (2s+2)Π(σ)`,
  `armFac C D₁ σ ≤ C^{k+1} Π(σ)^{D₁}`; the prefix series `Σ_σ (εC_A)^{|σ|} K₀^{|σ|+1} Π(σ)^D` is
  bounded uniformly in the grid (`rdn_lls_prefix_le`, clocks.md (C16)).
* The two-case decay of pathpairs.tex "A failed test": "if `a_1 < b^{α/2}/2` then `bs ≥ √b`"
  (`badll_decay_small`), and otherwise the small-row gain is `≤ 2^J b^{-αJ/2}` (`badll_gain`).
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SCClkRows SCClkRows.NP

/-! ## Prefix moments -/

/-- `Π(σ) = ∏_{(i,l) ∈ σ} (l+2)`. -/
def badllPi (σ : List (ℕ × ℕ)) : ℝ := (σ.map (fun q => (q.2 : ℝ) + 2)).prod

theorem badllPi_one_le (σ : List (ℕ × ℕ)) : 1 ≤ badllPi σ :=
  rdn_lls_one_le_prod _ (fun q => by have : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _; linarith) σ

theorem badllPi_nonneg (σ : List (ℕ × ℕ)) : 0 ≤ badllPi σ := by
  linarith [badllPi_one_le σ]

theorem badll_sum_one_add (σ : List (ℕ × ℕ)) :
    (σ.map (fun q => (1 : ℝ) + q.2)).sum = σ.length + (((σ.map Prod.snd).sum : ℕ) : ℝ) := by
  induction σ with
  | nil => simp
  | cons a σ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    rw [ih]; ring

/-- `1 + k + L ≤ Π(σ)`. -/
theorem badll_len_le (σ : List (ℕ × ℕ)) :
    (1 : ℝ) + σ.length + (((σ.map Prod.snd).sum : ℕ) : ℝ) ≤ badllPi σ := by
  have h := rdn_lls_moment σ
  rw [badll_sum_one_add] at h
  unfold badllPi
  linarith

/-- `S = armSz σ s ≤ (2s+2) Π(σ)`. -/
theorem badll_armSz_le (σ : List (ℕ × ℕ)) (s : ℕ) :
    ((armSz σ s : ℕ) : ℝ) ≤ (2 * (s : ℝ) + 2) * badllPi σ := by
  have h := badll_len_le σ
  have h1 := badllPi_one_le σ
  have e : ((armSz σ s : ℕ) : ℝ) =
      2 + σ.length + (((σ.map Prod.snd).sum : ℕ) : ℝ) + 2 * s := by
    simp only [armSz, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [e]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith

theorem badll_armSz_two_le (σ : List (ℕ × ℕ)) (s : ℕ) : 2 ≤ armSz σ s := by
  unfold armSz; omega

/-- `armFac C D₁ σ ≤ C^{k+1} Π(σ)^{D₁}`. -/
theorem badll_armFac_le {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    armFac C D₁ σ ≤ C ^ (σ.length + 1) * badllPi σ ^ D₁ := by
  unfold armFac badllPi
  rw [← rdn_lls_prod_pow]
  refine mul_le_mul_of_nonneg_left (rdn_lls_prod_mono _ _ (fun q => by positivity)
    (fun q => pow_le_pow_left₀ (by positivity) (by linarith) D₁) σ) (by positivity)

theorem badll_armFac_nonneg {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    0 ≤ armFac C D₁ σ := by
  unfold armFac
  exact mul_nonneg (by positivity) (rdn_lls_prod_nonneg _ (fun q => by positivity) σ)

theorem badll_prod_eq (ε K₀ C : ℝ) (D : ℕ) : ∀ σ : List (ℕ × ℕ),
    (σ.map (fun q => ε * ((C * K₀) * ((q.2 : ℝ) + 2) ^ D))).prod =
      (ε * C) ^ σ.length * K₀ ^ σ.length * badllPi σ ^ D
  | [] => by simp [badllPi]
  | q :: σ => by
    rw [List.map_cons, List.prod_cons, badll_prod_eq ε K₀ C D σ]
    unfold badllPi
    rw [List.map_cons, List.prod_cons, List.length_cons, mul_pow ((q.2 : ℝ) + 2)]
    ring

/-- **The prefix series** with `D` moments and `K₀` per piece (`rdn_lls_prefix_le`). -/
theorem badll_prefix_sum {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {D : ℕ}
    (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (d j k : ℕ) (hk : k ≤ j + 1) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
        (epsJ δ (j + 1) * rdCA d) ^ σ.length * (K₀ ^ (σ.length + 1) * badllPi σ ^ D) ≤
      K₀ * Real.exp (2 * 3 ^ (D + 1) * (rdCA d * K₀)) := by
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have h := rdn_lls_prefix_le hα hδ0 hδ1 hαD (mul_nonneg hCA hK₀) j k hk
  have e : ∀ σ : List (ℕ × ℕ), (epsJ δ (j + 1) * rdCA d) ^ σ.length *
      (K₀ ^ (σ.length + 1) * badllPi σ ^ D) =
      K₀ * (σ.map (fun q => epsJ δ (j + 1) * ((rdCA d * K₀) * ((q.2 : ℝ) + 2) ^ D))).prod := by
    intro σ
    rw [badll_prod_eq]
    ring
  simp_rw [e]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h hK₀

/-! ## The two-case decay -/

theorem badll_exp_neg_le (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ (n.factorial : ℝ) * (x ^ n)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp x hx.le n
  have hxn : 0 < x ^ n := pow_pos hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg]
  rw [div_le_iff₀ hf] at h
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  calc (1 : ℝ) = (n.factorial : ℝ) * (x ^ n)⁻¹ * (x ^ n / n.factorial) := by field_simp
    _ ≤ (n.factorial : ℝ) * (x ^ n)⁻¹ * Real.exp x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hf]; linarith

/-- **"If `a₁ < b^{α/2}/2` then `bs ≥ √b`"** (pathpairs.tex "A failed test"): both main lengths
exceed `u^{-α}` (`u = t_{k+1} ≤ 2t`), the smaller scale is `≤ M^{α/2}/2`; then
`e^{-c₀ t(a+b)} ≤ n! (2/c₀)^n M^{-n/2}`, `M = max(a,b)`. -/
theorem badll_decay_small {α c₀ u t a b : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) (hu : 0 < u)
    (ht : u ≤ 2 * t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hua : u ^ (-α) < 2 * a) (hub : u ^ (-α) < 2 * b)
    (hsm : 2 * min a b ≤ (max a b) ^ (α / 2)) (n : ℕ) :
    Real.exp (-(c₀ * t * (a + b))) ≤
      (n.factorial : ℝ) * (2 / c₀) ^ n * ((max a b) ^ ((n : ℝ) / 2))⁻¹ := by
  set M := max a b with hM
  set m := min a b with hm
  have hM1 : 1 ≤ M := le_trans ha (le_max_left a b)
  have hm1 : 1 ≤ m := le_min ha hb
  have hum : u ^ (-α) < 2 * m := by
    rcases min_choice a b with h | h <;> rw [hm, h]
    · exact hua
    · exact hub
  -- `u > (2m)^{-1/α} ≥ M^{-1/2}`
  have h2m : 0 < 2 * m := by linarith
  have hu1 : (2 * m) ^ (-(1 / α)) < u := by
    have h1 : ((u ^ (-α)) ^ (-(1 / α))) = u := by
      rw [← Real.rpow_mul hu.le]
      have : -α * -(1 / α) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hu _) hum
      (neg_neg_of_pos (by positivity))
  have hu2 : (M ^ (1 / 2 : ℝ))⁻¹ ≤ (2 * m) ^ (-(1 / α)) := by
    have h3 : (2 * m) ^ (-(1 / α)) ≥ ((M ^ (α / 2)) ^ (-(1 / α))) :=
      Real.rpow_le_rpow_of_nonpos h2m hsm (neg_nonpos.mpr (by positivity))
    have h4 : (M ^ (α / 2)) ^ (-(1 / α)) = (M ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
      congr 1; field_simp
    linarith
  have hMs : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have huM : M ^ (1 / 2 : ℝ) ≤ u * M := by
    have h5 : (M ^ (1 / 2 : ℝ))⁻¹ * M ≤ u * M :=
      mul_le_mul_of_nonneg_right (hu2.trans hu1.le) (by linarith)
    have h6 : (M ^ (1 / 2 : ℝ))⁻¹ * M = M ^ (1 / 2 : ℝ) := by
      have hsq : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      field_simp
      nlinarith [hsq]
    linarith
  have hx : 0 < c₀ / 2 * M ^ (1 / 2 : ℝ) := by positivity
  have hle : c₀ / 2 * M ^ (1 / 2 : ℝ) ≤ c₀ * t * (a + b) := by
    have hab : M ≤ a + b := by
      rcases max_choice a b with h | h <;> rw [hM, h] <;> linarith
    have ht0 : 0 ≤ t := by linarith
    calc c₀ / 2 * M ^ (1 / 2 : ℝ) ≤ c₀ / 2 * (u * M) := mul_le_mul_of_nonneg_left huM (by positivity)
      _ ≤ c₀ / 2 * (2 * t * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by linarith)) (by positivity)
      _ = c₀ * t * M := by ring
      _ ≤ c₀ * t * (a + b) := mul_le_mul_of_nonneg_left hab (by positivity)
  calc Real.exp (-(c₀ * t * (a + b))) ≤ Real.exp (-(c₀ / 2 * M ^ (1 / 2 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ (n.factorial : ℝ) * ((c₀ / 2 * M ^ (1 / 2 : ℝ)) ^ n)⁻¹ := badll_exp_neg_le _ hx n
    _ = (n.factorial : ℝ) * (2 / c₀) ^ n * ((M) ^ ((n : ℝ) / 2))⁻¹ := by
        have e : (M ^ (1 / 2 : ℝ)) ^ n = M ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
        rw [mul_pow, e, mul_inv, div_pow, inv_div]
        ring

/-- **The small-row gain in the other case**: if the smaller scale is `> M^{α/2}/2` and `w` is at
least the smaller scale, then `w^{-J} ≤ 2^J M^{-αJ/2}`. -/
theorem badll_gain {α J a b w : ℝ} (hα : 0 < α) (hJ : 0 ≤ J) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : min a b ≤ w) (hsm : (max a b) ^ (α / 2) < 2 * min a b) :
    w ^ (-J) ≤ 2 ^ J * ((max a b) ^ (α * J / 2))⁻¹ := by
  set M := max a b
  set m := min a b
  have hM1 : 1 ≤ M := le_trans ha (le_max_left a b)
  have hm1 : 1 ≤ m := le_min ha hb
  have hMa : 0 < M ^ (α / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : M ^ (α / 2) / 2 ≤ w := by linarith
  have h2 : w ^ (-J) ≤ (M ^ (α / 2) / 2) ^ (-J) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  refine h2.trans (le_of_eq ?_)
  rw [Real.div_rpow hMa.le (by norm_num), ← Real.rpow_mul (by linarith),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show α / 2 * -J = -(α * J / 2) by ring, Real.rpow_neg (by linarith : (0 : ℝ) ≤ M),
    div_inv_eq_mul]
  ring

/-! ## Geometric sums over dyadic scales -/

theorem badll_geom_sum (Q : ℕ) (N : ℕ) :
    ∑ q ∈ (range N).filter (fun q => Q < q), ((1 : ℝ) / 2) ^ q ≤ 2 * ((1 : ℝ) / 2) ^ Q := by
  have h : ∀ N, ∑ q ∈ (range N).filter (fun q => Q < q), ((1 : ℝ) / 2) ^ q ≤
      ((1 : ℝ) / 2) ^ Q - ((1 : ℝ) / 2) ^ (max N (Q + 1) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.range_add_one, filter_insert]
      split_ifs with hQ
      · rw [sum_insert (by simp)]
        have e1 : max (N + 1) (Q + 1) - 1 = N := by omega
        have e2 : max N (Q + 1) - 1 = N - 1 := by omega
        rw [e1]; rw [e2] at ih
        have hN : N = (N - 1) + 1 := by omega
        have : ((1 : ℝ) / 2) ^ N = ((1 : ℝ) / 2) ^ (N - 1) / 2 := by
          conv_lhs => rw [hN]
          rw [pow_succ]; ring
        rw [this]
        have : 0 ≤ ((1 : ℝ) / 2) ^ (N - 1) := by positivity
        linarith
      · have e1 : max (N + 1) (Q + 1) - 1 = Q := by omega
        have e2 : max N (Q + 1) - 1 = Q := by omega
        rw [e1]; rw [e2] at ih; exact ih
  refine (h N).trans ?_
  have : 0 ≤ ((1 : ℝ) / 2) ^ (max N (Q + 1) - 1) := by positivity
  have : 0 ≤ ((1 : ℝ) / 2) ^ Q := by positivity
  linarith

theorem badll_geom_full (N : ℕ) : ∑ q ∈ range N, ((1 : ℝ) / 2) ^ q ≤ 2 := by
  have h := geom_sum_eq (show (1 : ℝ) / 2 ≠ 1 by norm_num) N
  rw [h]
  have : 0 ≤ ((1 : ℝ) / 2) ^ N := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

end SM
end SCClkSib
end CritFPTAS
