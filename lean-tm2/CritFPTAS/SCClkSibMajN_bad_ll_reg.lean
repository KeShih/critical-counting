import CritFPTAS.SCClkSibMajN_bad_ll_ker

/-!
# BAD-L helper (private split of `bad_ll`): the regions of main scales

For a pair functional `badllRw f_b f_o ω` (`f_b` the arm with a failed test, `f_o` the other arm):
* `badll_reg_tail`: scales beyond `Q`, the other arm on small starting rows: `≤ C 2^{-Q} Ψ`;
* `badll_reg_R2`: first scale `≤ Q₁`, second `> Q₂ ≥ 2(Q₁+1)/α` (`bs ≥ √b`): `≤ C 2^{-Q₂} Ψ`;
* `badll_reg_R0`: both scales bounded, with prefix weights `g, h`: `≤ C(Q_b,Q_o) P_b P_o Ψ`.
(pathpairs.tex "A failed test": "We may therefore remove tails of the main scales at arbitrarily
small cost in both norms. On the finitely many remaining scales remove also the terms of large
`k+L`".) `Ψ` stands for the test-failure cost (`Φ`, or the crude constant). AI work, not
human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section reg

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem badll_eps_eq (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ)
    (δ : ℝ) (j : ℕ) : (rdM G T b δ j).ε = epsJ δ (j + 1) := rfl

/-- Grid time facts at a step `k ≥ 1`: `u = t_{k+1} ≤ 2 t_k`. -/
theorem badll_time_facts (hδ0 : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    0 < ((k : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) ∧
      ((k : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) ≤ 2 * SCClock.gridT (epsJ δ (j + 1)) k ∧
      0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := by
  rw [rdn_lls_gridT_eq]
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by positivity, ?_, by positivity⟩
  push_cast
  rw [div_le_iff₀ hj]
  field_simp
  nlinarith

theorem badll_exp_merge {c₁ c₂ t a b' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b') :
    Real.exp (-(c₁ * t * a)) * Real.exp (-(c₂ * t * b')) ≤
      Real.exp (-(min c₁ c₂ * t * (a + b'))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : min c₁ c₂ * t * a ≤ c₁ * t * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) ht) ha
  have h2 : min c₁ c₂ * t * b' ≤ c₂ * t * b' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) ht) hb
  nlinarith

theorem badll_max_pow (q₁ q₂ : ℕ) : max ((2 : ℝ) ^ q₁) ((2 : ℝ) ^ q₂) = (2 : ℝ) ^ (max q₁ q₂) := by
  rcases le_total q₁ q₂ with h | h
  · rw [max_eq_right (pow_le_pow_right₀ (by norm_num) h), max_eq_right h]
  · rw [max_eq_left (pow_le_pow_right₀ (by norm_num) h), max_eq_left h]

/-- **The tail of the main scales, the other arm on small rows** (gain on the other arm). -/
theorem badll_reg_tail (hb : ∀ v, 0 ≤ b v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (hz₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₁ k r σ m z = 0)
    (hz₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₂ k r σ m z = 0)
    (hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q)
    {Cb cb Cm c' Ψ CJ J : ℝ} {D₁ p n : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hc' : 0 < c') (hΨ : 0 ≤ Ψ) (hCJ : 0 ≤ CJ) (hJ : 0 ≤ J)
    (hαD : α * (((D₁ + p : ℕ) : ℝ) + 1) ≤ 1 / 2) (hxn : ((p + 3 : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    (hxJ : ((p + 3 : ℕ) : ℝ) ≤ α * J / 2)
    (HB : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ)
    (HM : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.sqrt CJ * Real.exp (-(c' * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * ((2 : ℝ) ^ q) ^ (-J)))
    (Q : ℕ) :
    badllRw G T b α δ d j f₁ f₂ (fun _ _ q₁ _ q₂ => if Q < max q₁ q₂ then 1 else 0) ≤
      rdCR d ^ 2 * ((Cb * Real.exp (2 * 3 ^ (D₁ + p + 1) * (rdCA d * Cb)) * Ψ) *
        (Cm * Real.exp (2 * 3 ^ (0 + 1) * (rdCA d * Cm))) *
        (4 * (Real.sqrt CJ * ((n.factorial : ℝ) * (2 / min cb c') ^ n + 2 ^ J) * 4 ^ p *
          ((1 : ℝ) / 2) ^ Q))) := by
  set N := Fintype.card V
  set tk : ℕ → ℝ := fun k => SCClock.gridT (epsJ δ (j + 1)) k
  set c₀ := min cb c'
  have hc₀ : 0 < c₀ := lt_min hcb hc'
  set KD := (n.factorial : ℝ) * (2 / c₀) ^ n + 2 ^ J
  have hKD : 0 ≤ KD := by positivity
  set χ := fun k q => badllChi α δ j N k q
  classical
  refine badllRw_le hb hδ0.le hδ1
    (fun _ σ => Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * Ψ) (fun _ σ => Cm ^ (σ.length + 1))
    (fun k q₁ q₂ => if Q < max q₁ q₂ ∧ χ k q₁ ∧ χ k q₂ then
      ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
        (Real.sqrt CJ * Real.exp (-(c' * tk k * (2 : ℝ) ^ q₂)) * ((2 : ℝ) ^ q₂) ^ (-J)) else 0)
    (fun k σ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _)) hΨ)
    (fun k σ => by positivity)
    (fun k q₁ q₂ => by
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _))
      · exact le_rfl) ?_ ?_ ?_ ?_
  · -- per-term bound
    intro k hk σ₁ hσ₁ σ₂ hσ₂ q₁ _ q₂ _
    by_cases hQ : Q < max q₁ q₂
    · simp only [if_pos hQ, one_mul]
      have hτ := badll_tau_le (G := G) (T := T) (b := b) (j := j) hb hδ0.le h₁ h₂ k σ₁ q₁ σ₂ q₂
        (fun r hr m hm z => hz₁ k r hr σ₁ m hm z) (fun r hr m hm z => hz₂ k r hr σ₂ m hm z)
        (HB k hk σ₁ hσ₁ q₁) (HM k hk σ₂ hσ₂ q₂)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)))
      refine hτ.trans (le_of_eq ?_)
      by_cases hχ : χ k q₁ ∧ χ k q₂
      · rw [if_pos hχ, if_pos ⟨hQ, hχ⟩]; ring
      · rw [if_neg hχ, if_neg (fun h => hχ h.2), mul_zero]
    · simp only [if_neg hQ, zero_mul]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (badllPi_nonneg σ₁) _)) hΨ) (by positivity)) ?_
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _))
      · exact le_rfl
  · -- prefix sums, bad side
    intro k hk
    have h := badll_prefix_sum hα hδ0 hδ1 hαD hCb d j k (by have := mem_range.mp hk; omega)
    calc ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
          (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * Ψ)
        = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, (epsJ δ (j + 1) * rdCA d) ^ σ.length *
            (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p))) * Ψ := by
          rw [sum_mul]; exact sum_congr rfl fun σ _ => by rw [badll_eps_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hΨ
  · -- prefix sums, other side
    intro k hk
    have hα0 : α * (((0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (0 : ℝ) ≤ ((D₁ + p : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hαD ⊢; nlinarith
    have h := badll_prefix_sum hα hδ0 hδ1 hα0 hCm d j k (by have := mem_range.mp hk; omega)
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun σ _ => ?_
    rw [badll_eps_eq, pow_zero, mul_one]
  · -- kernel sums
    intro k hk
    have hpt : ∀ q₁ q₂, (if Q < max q₁ q₂ ∧ χ k q₁ ∧ χ k q₂ then
        ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
          (Real.sqrt CJ * Real.exp (-(c' * tk k * (2 : ℝ) ^ q₂)) * ((2 : ℝ) ^ q₂) ^ (-J))
        else 0) ≤ Real.sqrt CJ * KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q *
          (((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂) := by
      intro q₁ q₂
      split_ifs with hc
      · obtain ⟨hQ, hχ₁, hχ₂⟩ := hc
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact absurd (h0 ▸ hχ₁) (hk0 q₁)
          · exact h0
        obtain ⟨hu, hut, ht0⟩ := badll_time_facts (j := j) hδ0 hk1
        set a := (2 : ℝ) ^ q₁
        set bb := (2 : ℝ) ^ q₂
        have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
        have hb1 : 1 ≤ bb := one_le_pow₀ (by norm_num)
        set M := max a bb with hM
        have hM1 : 1 ≤ M := le_trans ha (le_max_left _ _)
        have hMpos : 0 < M := by linarith
        have hdec := badll_decay2 (c₀ := c₀) (w := bb) (J := J) (x := p + 3) (n := n) hα hc₀ hu hut
          ha hb1 (badll_chi_time hχ₁) (badll_chi_time hχ₂) (min_le_right _ _) hJ hxn hxJ
        have hmerge := badll_exp_merge (t := tk k) (a := a) (b' := bb) hcb hc' ht0
          (by positivity) (by positivity)
        have hMQ : 1 ≤ ((1 : ℝ) / 2) ^ Q * M := by
          rw [hM, badll_max_pow]
          have : (2 : ℝ) ^ (Q + 1) ≤ (2 : ℝ) ^ (max q₁ q₂) := pow_le_pow_right₀ (by norm_num) hQ
          rw [div_pow, one_pow, pow_succ] at *
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) Q]
        have hpow : (2 * a + 2) ^ p ≤ (4 * M) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left a bb]) p
        have hmax2 := badll_max_sq_inv q₁ q₂
        have hsq : 0 ≤ Real.sqrt CJ := Real.sqrt_nonneg _
        have hbJ : 0 ≤ bb ^ (-J) := Real.rpow_nonneg (by positivity) _
        calc (2 * a + 2) ^ p * Real.exp (-(cb * tk k * a)) *
              (Real.sqrt CJ * Real.exp (-(c' * tk k * bb)) * bb ^ (-J))
            = Real.sqrt CJ * (2 * a + 2) ^ p *
                ((Real.exp (-(cb * tk k * a)) * Real.exp (-(c' * tk k * bb))) * bb ^ (-J)) := by ring
          _ ≤ Real.sqrt CJ * (4 * M) ^ p * (Real.exp (-(c₀ * tk k * (a + bb))) * bb ^ (-J)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hsq)
                (mul_le_mul_of_nonneg_right hmerge hbJ) (by positivity) (by positivity)
          _ ≤ Real.sqrt CJ * (4 * M) ^ p * (KD * (M ^ (p + 3))⁻¹) :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
          _ ≤ Real.sqrt CJ * (4 * M) ^ p * (KD * (M ^ (p + 3))⁻¹) * (((1 : ℝ) / 2) ^ Q * M) :=
              le_mul_of_one_le_right (by positivity) hMQ
          _ = Real.sqrt CJ * KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q * (M ^ 2)⁻¹ := by
              rw [mul_pow, pow_add]
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax2 (by positivity)
      · positivity
    calc ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), (if Q < max q₁ q₂ ∧ χ k q₁ ∧ χ k q₂ then
          ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
            (Real.sqrt CJ * Real.exp (-(c' * tk k * (2 : ℝ) ^ q₂)) * ((2 : ℝ) ^ q₂) ^ (-J))
          else 0)
        ≤ ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), Real.sqrt CJ * KD * 4 ^ p *
            ((1 : ℝ) / 2) ^ Q * (((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂) :=
          sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => hpt q₁ q₂
      _ = Real.sqrt CJ * KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q *
            ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), ((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂ := by
          rw [mul_sum]; exact sum_congr rfl fun q₁ _ => by rw [mul_sum]
      _ ≤ Real.sqrt CJ * KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q * 4 :=
          mul_le_mul_of_nonneg_left (badll_geom2 _) (by positivity)
      _ = _ := by ring

/-- **Second scale large, first bounded** (`bs ≥ √b`, no small-row gain needed). -/
theorem badll_reg_R2 (hb : ∀ v, 0 ≤ b v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (hz₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₁ k r σ m z = 0)
    (hz₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₂ k r σ m z = 0)
    (hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q)
    {Cb cb Cm cm Ψ : ℝ} {D₁ p n : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hcm : 0 < cm) (hΨ : 0 ≤ Ψ)
    (hαD : α * (((D₁ + p : ℕ) : ℝ) + 1) ≤ 1 / 2) (hxn : ((p + 4 : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    {Q₁ Q₂ : ℕ} (hQ : 2 * ((Q₁ : ℝ) + 1) ≤ α * ((Q₂ : ℝ) + 1))
    (HB : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ)
    (HM : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * (2 : ℝ) ^ q)) :
    badllRw G T b α δ d j f₁ f₂ (fun _ _ q₁ _ q₂ => if q₁ ≤ Q₁ ∧ Q₂ < q₂ then 1 else 0) ≤
      rdCR d ^ 2 * ((Cb * Real.exp (2 * 3 ^ (D₁ + p + 1) * (rdCA d * Cb)) * Ψ) *
        (Cm * Real.exp (2 * 3 ^ (0 + 1) * (rdCA d * Cm))) *
        (4 * ((n.factorial : ℝ) * (2 / min cb cm) ^ n * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂))) := by
  set N := Fintype.card V
  set tk : ℕ → ℝ := fun k => SCClock.gridT (epsJ δ (j + 1)) k
  set c₀ := min cb cm
  have hc₀ : 0 < c₀ := lt_min hcb hcm
  set KD := (n.factorial : ℝ) * (2 / c₀) ^ n
  have hKD : 0 ≤ KD := by positivity
  set χ := fun k q => badllChi α δ j N k q
  have hQ12 : Q₁ ≤ Q₂ := by
    have : ((Q₁ : ℝ) + 1) ≤ (Q₂ : ℝ) + 1 := by nlinarith
    exact_mod_cast (by linarith : (Q₁ : ℝ) ≤ Q₂)
  classical
  refine badllRw_le hb hδ0.le hδ1
    (fun _ σ => Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * Ψ) (fun _ σ => Cm ^ (σ.length + 1))
    (fun k q₁ q₂ => if (q₁ ≤ Q₁ ∧ Q₂ < q₂) ∧ χ k q₁ ∧ χ k q₂ then
      ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
        (Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂)) * (2 : ℝ) ^ q₂) else 0)
    (fun k σ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _)) hΨ)
    (fun k σ => by positivity)
    (fun k q₁ q₂ => by split_ifs <;> positivity) ?_ ?_ ?_ ?_
  · intro k hk σ₁ hσ₁ σ₂ hσ₂ q₁ _ q₂ _
    by_cases hQ' : q₁ ≤ Q₁ ∧ Q₂ < q₂
    · simp only [if_pos hQ', one_mul]
      have hτ := badll_tau_le (G := G) (T := T) (b := b) (j := j) hb hδ0.le h₁ h₂ k σ₁ q₁ σ₂ q₂
        (fun r hr m hm z => hz₁ k r hr σ₁ m hm z) (fun r hr m hm z => hz₂ k r hr σ₂ m hm z)
        (HB k hk σ₁ hσ₁ q₁) (HM k hk σ₂ hσ₂ q₂) (by positivity)
      refine hτ.trans (le_of_eq ?_)
      by_cases hχ : χ k q₁ ∧ χ k q₂
      · rw [if_pos hχ, if_pos ⟨hQ', hχ⟩]; ring
      · rw [if_neg hχ, if_neg (fun h => hχ h.2), mul_zero]
    · simp only [if_neg hQ', zero_mul]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (badllPi_nonneg σ₁) _)) hΨ) (by positivity)) ?_
      split_ifs <;> positivity
  · intro k hk
    have h := badll_prefix_sum hα hδ0 hδ1 hαD hCb d j k (by have := mem_range.mp hk; omega)
    calc ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
          (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * Ψ)
        = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, (epsJ δ (j + 1) * rdCA d) ^ σ.length *
            (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p))) * Ψ := by
          rw [sum_mul]; exact sum_congr rfl fun σ _ => by rw [badll_eps_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hΨ
  · intro k hk
    have hα0 : α * (((0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (0 : ℝ) ≤ ((D₁ + p : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hαD ⊢; nlinarith
    have h := badll_prefix_sum hα hδ0 hδ1 hα0 hCm d j k (by have := mem_range.mp hk; omega)
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun σ _ => ?_
    rw [badll_eps_eq, pow_zero, mul_one]
  · intro k hk
    have hpt : ∀ q₁ q₂, (if (q₁ ≤ Q₁ ∧ Q₂ < q₂) ∧ χ k q₁ ∧ χ k q₂ then
        ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
          (Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂)) * (2 : ℝ) ^ q₂) else 0) ≤
        KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂ * (((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂) := by
      intro q₁ q₂
      split_ifs with hc
      · obtain ⟨⟨hq₁, hq₂⟩, hχ₁, hχ₂⟩ := hc
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact absurd (h0 ▸ hχ₁) (hk0 q₁)
          · exact h0
        obtain ⟨hu, hut, ht0⟩ := badll_time_facts (j := j) hδ0 hk1
        set a := (2 : ℝ) ^ q₁
        set bb := (2 : ℝ) ^ q₂
        have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
        have hb1 : 1 ≤ bb := one_le_pow₀ (by norm_num)
        have hab : a ≤ bb := pow_le_pow_right₀ (by norm_num) (by omega)
        have hMeq : max a bb = bb := max_eq_right hab
        have hmeq : min a bb = a := min_eq_left hab
        have hsm : 2 * min a bb ≤ (max a bb) ^ (α / 2) := by
          rw [hMeq, hmeq]
          have e1 : 2 * a = (2 : ℝ) ^ (((q₁ + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast, pow_succ]; ring
          have e2 : bb ^ (α / 2) = (2 : ℝ) ^ ((q₂ : ℝ) * (α / 2)) := by
            simp only [bb]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [e1, e2]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 : ((q₁ : ℝ) + 1) ≤ (Q₁ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hq₁
          have h2 : (Q₂ : ℝ) + 1 ≤ q₂ := by exact_mod_cast hq₂
          push_cast
          nlinarith
        have hdec := badll_decay_small hα hc₀ hu hut ha hb1 (badll_chi_time hχ₁)
          (badll_chi_time hχ₂) hsm n
        rw [hMeq] at hdec
        have hmerge := badll_exp_merge (t := tk k) (a := a) (b' := bb) hcb hcm ht0
          (by positivity) (by positivity)
        have hbpos : 0 < bb := by positivity
        have hpw : (bb ^ ((n : ℝ) / 2))⁻¹ ≤ (bb ^ (p + 4))⁻¹ := by
          rw [← Real.rpow_natCast]
          exact inv_anti₀ (Real.rpow_pos_of_pos hbpos _)
            (Real.rpow_le_rpow_of_exponent_le hb1 hxn)
        have hQb : (bb)⁻¹ ≤ ((1 : ℝ) / 2) ^ Q₂ := by
          have : (2 : ℝ) ^ Q₂ ≤ bb := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_pow, one_pow, one_div]
          exact inv_anti₀ (by positivity) this
        have hpow : (2 * a + 2) ^ p ≤ (4 * bb) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith) p
        have hmax2 := badll_max_sq_inv q₁ q₂
        rw [hMeq] at hmax2
        calc (2 * a + 2) ^ p * Real.exp (-(cb * tk k * a)) *
              (Real.exp (-(cm * tk k * bb)) * bb)
            = (2 * a + 2) ^ p * bb * (Real.exp (-(cb * tk k * a)) *
                Real.exp (-(cm * tk k * bb))) := by ring
          _ ≤ (4 * bb) ^ p * bb * (KD * (bb ^ (p + 4))⁻¹) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hpow hbpos.le) ?_ (by positivity)
                (by positivity)
              exact hmerge.trans (hdec.trans (mul_le_mul_of_nonneg_left hpw hKD))
          _ = KD * 4 ^ p * (bb)⁻¹ * (bb ^ 2)⁻¹ := by
              rw [mul_pow, pow_add]; field_simp
          _ ≤ KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂ * (bb ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQb (by positivity))
                (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax2 (by positivity)
      · positivity
    calc ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), (if (q₁ ≤ Q₁ ∧ Q₂ < q₂) ∧ χ k q₁ ∧ χ k q₂ then
          ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) *
            (Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂)) * (2 : ℝ) ^ q₂) else 0)
        ≤ ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂ *
            (((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂) :=
          sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => hpt q₁ q₂
      _ = KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂ *
            ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), ((1 : ℝ) / 2) ^ q₁ * ((1 : ℝ) / 2) ^ q₂ := by
          rw [mul_sum]; exact sum_congr rfl fun q₁ _ => by rw [mul_sum]
      _ ≤ KD * 4 ^ p * ((1 : ℝ) / 2) ^ Q₂ * 4 :=
          mul_le_mul_of_nonneg_left (badll_geom2 _) (by positivity)
      _ = _ := by ring

theorem badll_count_le (N Q : ℕ) :
    ∑ q ∈ range (N + 1), (if q ≤ Q then (1 : ℝ) else 0) ≤ (Q : ℝ) + 1 := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have : ((range (N + 1)).filter (fun q => q ≤ Q)) ⊆ range (Q + 1) := by
    intro q hq; rw [mem_filter] at hq; rw [mem_range]; omega
  have h := card_le_card this
  rw [card_range] at h
  exact_mod_cast h

/-- **Both scales bounded**, with prefix weights `g, h` (the bounded remainder and the prefix
tails). -/
theorem badll_reg_R0 (hb : ∀ v, 0 ≤ b v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (hz₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₁ k r σ m z = 0)
    (hz₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₂ k r σ m z = 0)
    {Cb cb Cm cm Ψ : ℝ} {D₁ p : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hcm : 0 < cm) (hΨ : 0 ≤ Ψ) {Q₁ Q₂ : ℕ} (g h : List (ℕ × ℕ) → ℝ) (hg : ∀ σ, 0 ≤ g σ)
    (hh : ∀ σ, 0 ≤ h σ) {Pg Ph : ℝ}
    (hPg : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        g σ) ≤ Pg)
    (hPh : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * (Cm ^ (σ.length + 1) * h σ) ≤ Ph)
    (ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ)
    (hω : ∀ k σ₁ q₁ σ₂ q₂, 0 ≤ ω k σ₁ q₁ σ₂ q₂ ∧
      ω k σ₁ q₁ σ₂ q₂ ≤ if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then g σ₁ * h σ₂ else 0)
    (HB : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ)
    (HM : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * (2 : ℝ) ^ q)) :
    badllRw G T b α δ d j f₁ f₂ ω ≤
      rdCR d ^ 2 * ((Pg * Ψ) * Ph * (((Q₁ : ℝ) + 1) * ((Q₂ : ℝ) + 1) *
        ((2 * (2 : ℝ) ^ Q₁ + 2) ^ p * (2 : ℝ) ^ Q₂))) := by
  set N := Fintype.card V
  set tk : ℕ → ℝ := fun k => SCClock.gridT (epsJ δ (j + 1)) k
  classical
  refine badllRw_le hb hδ0.le hδ1
    (fun _ σ => Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * g σ * Ψ)
    (fun _ σ => Cm ^ (σ.length + 1) * h σ)
    (fun k q₁ q₂ => if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂ else 0)
    (fun k σ => mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (badllPi_nonneg σ) _)) (hg σ)) hΨ)
    (fun k σ => mul_nonneg (by positivity) (hh σ))
    (fun k q₁ q₂ => by split_ifs <;> positivity) ?_ ?_ ?_ ?_
  · intro k hk σ₁ hσ₁ σ₂ hσ₂ q₁ _ q₂ _
    have hτ := badll_tau_le (G := G) (T := T) (b := b) (j := j) hb hδ0.le h₁ h₂ k σ₁ q₁ σ₂ q₂
      (fun r hr m hm z => hz₁ k r hr σ₁ m hm z) (fun r hr m hm z => hz₂ k r hr σ₂ m hm z)
      (HB k hk σ₁ hσ₁ q₁) (HM k hk σ₂ hσ₂ q₂) (by positivity)
    have hτ0 := badllTau_nonneg (j := j) (G := G) (T := T) hb hδ0.le h₁ h₂ k σ₁ q₁ σ₂ q₂
    obtain ⟨hω0, hω1⟩ := hω k σ₁ q₁ σ₂ q₂
    have hk' : 1 ≤ 1 := le_rfl
    have hexp1 : Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (mul_nonneg hcb.le (rd_gridT_nonneg hδ0.le j k)) (by positivity)
    have hexp2 : Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (mul_nonneg hcm.le (rd_gridT_nonneg hδ0.le j k)) (by positivity)
    have hβμ : (if badllChi α δ j N k q₁ ∧ badllChi α δ j N k q₂ then
        (Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) *
          ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁))) * Ψ) *
        (Cm ^ (σ₂.length + 1) * (Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂)) * (2 : ℝ) ^ q₂)) else 0) ≤
        (Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) * Ψ) * Cm ^ (σ₂.length + 1) *
          ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂) := by
      split_ifs
      · have hA : 0 ≤ Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) * Ψ :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ₁) _)) hΨ
        have hB : 0 ≤ (2 * (2 : ℝ) ^ q₁ + 2) ^ p := by positivity
        have hC : 0 ≤ Cm ^ (σ₂.length + 1) := by positivity
        have hD : (0 : ℝ) ≤ 2 ^ q₂ := by positivity
        calc _ = (Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) * Ψ) * Cm ^ (σ₂.length + 1) *
              ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂) *
              (Real.exp (-(cb * tk k * (2 : ℝ) ^ q₁)) * Real.exp (-(cm * tk k * (2 : ℝ) ^ q₂))) := by
              ring
          _ ≤ (Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) * Ψ) * Cm ^ (σ₂.length + 1) *
              ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂) * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hexp1 hexp2 (Real.exp_pos _).le
                (by norm_num)) (by positivity)
          _ = _ := by ring
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (pow_nonneg (badllPi_nonneg σ₁) _)) hΨ) (by positivity)) (by positivity)
    split_ifs at hω1 with hq
    · calc ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂
          ≤ (g σ₁ * h σ₂) * ((Cb ^ (σ₁.length + 1) * badllPi σ₁ ^ (D₁ + p) * Ψ) *
              Cm ^ (σ₂.length + 1) * ((2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂)) :=
            mul_le_mul hω1 (hτ.trans hβμ) hτ0 (mul_nonneg (hg σ₁) (hh σ₂))
        _ = _ := by rw [if_pos hq]; ring
    · have : ω k σ₁ q₁ σ₂ q₂ = 0 := le_antisymm hω1 hω0
      rw [this, zero_mul, if_neg hq, mul_zero]
  · intro k hk
    calc ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
          (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * g σ * Ψ)
        = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
            (Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) * g σ)) * Ψ := by
          rw [sum_mul]; exact sum_congr rfl fun σ _ => by ring
      _ ≤ Pg * Ψ := mul_le_mul_of_nonneg_right (hPg k hk) hΨ
  · intro k hk; exact hPh k hk
  · intro k hk
    calc ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
          (if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (2 * (2 : ℝ) ^ q₁ + 2) ^ p * (2 : ℝ) ^ q₂ else 0)
        ≤ ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
          ((if q₁ ≤ Q₁ then (1 : ℝ) else 0) * (if q₂ ≤ Q₂ then (1 : ℝ) else 0)) *
            ((2 * (2 : ℝ) ^ Q₁ + 2) ^ p * (2 : ℝ) ^ Q₂) := by
          refine sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => ?_
          by_cases h1 : q₁ ≤ Q₁ <;> by_cases h2 : q₂ ≤ Q₂ <;> simp only [h1, h2, and_self,
            and_false, false_and, if_true, if_false, one_mul, zero_mul, mul_zero, le_refl]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity)
            (by linarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h1]) p)
            (pow_le_pow_right₀ (by norm_num) h2) (by positivity) (by positivity)
      _ = (∑ q₁ ∈ range (N + 1), (if q₁ ≤ Q₁ then (1 : ℝ) else 0)) *
            (∑ q₂ ∈ range (N + 1), (if q₂ ≤ Q₂ then (1 : ℝ) else 0)) *
            ((2 * (2 : ℝ) ^ Q₁ + 2) ^ p * (2 : ℝ) ^ Q₂) := by
          rw [sum_mul_sum, sum_mul]
          exact sum_congr rfl fun q₁ _ => by rw [sum_mul]
      _ ≤ ((Q₁ : ℝ) + 1) * ((Q₂ : ℝ) + 1) * ((2 * (2 : ℝ) ^ Q₁ + 2) ^ p * (2 : ℝ) ^ Q₂) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (badll_count_le N Q₁) (badll_count_le N Q₂)
            (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)) (by positivity)

end reg

end SM
end SCClkSib
end CritFPTAS
