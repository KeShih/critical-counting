import CritFPTAS.SCClkSibMajN_bad_ll_inst

/-!
# BAD-L helper (private split of `bad_ll`): the pair bound on one instance

For one exterior and one grid: `0 ≤ L⁺ − L^{+,gg} ≤ q + κ (Φ(i) + Φ(i')) + (C_R²/2θ) Y`, where `q` is
the bounded remainder (bounded, nonzero only along a bounded walk from `i` to `i'`), `κ` is small
for large cutoffs (`Q₁`, then `L`), and `Y` bounds the integrated squared large-row arm
(pathpairs.tex, proof of Lemma `pairmajor`, "A failed test" and the last paragraph).
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- The prefix constant `C e^{2·3^{D+1} C_A C}` of `badll_prefix_sum`. -/
def badllPre (d : ℕ) (C : ℝ) (D : ℕ) : ℝ := C * Real.exp (2 * 3 ^ (D + 1) * (rdCA d * C))

/-- The bounded-scale kernel sum of `badll_reg_R0`. -/
def badllK0 (Q₁ Q₂ p : ℕ) : ℝ :=
  ((Q₁ : ℝ) + 1) * ((Q₂ : ℝ) + 1) * ((2 * (2 : ℝ) ^ Q₁ + 2) ^ p * (2 : ℝ) ^ Q₂)

theorem badllPre_nonneg (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (D : ℕ) : 0 ≤ badllPre d C D := by
  unfold badllPre; positivity

theorem badllK0_nonneg (Q₁ Q₂ p : ℕ) : 0 ≤ badllK0 Q₁ Q₂ p := by unfold badllK0; positivity

section main

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem badllN_add (f g : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => f k r σ₁ m₁ σ₂ m₂ z + g k r σ₁ m₁ σ₂ m₂ z) =
      badllN G T b α δ d j f + badllN G T b α δ d j g := by
  unfold badllN
  simp only [mul_add, sum_add_distrib]

theorem badllRw_zero {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    {ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ}
    (h : ∀ k σ₁ q₁ σ₂ q₂, ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ = 0) :
    badllRw G T b α δ d j f₁ f₂ ω = 0 := by
  unfold badllRw
  refine sum_eq_zero fun k _ => ?_
  rw [sum_eq_zero fun σ₁ _ => sum_eq_zero fun σ₂ _ => by
    rw [sum_eq_zero fun q₁ _ => sum_eq_zero fun q₂ _ => h k σ₁ q₁ σ₂ q₂, mul_zero]]
  ring

/-- `1 = ω_s + ω_l + ω_t` (short bounded, long bounded, tail). -/
theorem badllRw_split3 (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ)
    (Q₁ Q₂ L : ℕ) :
    badllRw G T b α δ d j f₁ f₂ (fun _ _ _ _ _ => 1) =
      badllRw G T b α δ d j f₁ f₂ (fun _ σ₁ q₁ σ₂ q₂ =>
        if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then 1 else 0) +
      badllRw G T b α δ d j f₁ f₂ (fun _ σ₁ q₁ σ₂ q₂ =>
        if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (if badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then 0 else 1) else 0) +
      badllRw G T b α δ d j f₁ f₂ (fun _ _ q₁ _ q₂ => if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then 0 else 1) := by
  rw [← badllRw_add, ← badllRw_add]
  congr 1
  funext k σ₁ q₁ σ₂ q₂
  by_cases h1 : q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ <;> by_cases h2 : badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L
  · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2, if_pos h1]; ring
  · rw [if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩), if_pos h1, if_neg h2, if_pos h1]; ring
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_neg h1]; ring
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_neg h1]; ring

theorem badll_omega_long {L : ℕ} (hL : 1 ≤ L) (Q₁ Q₂ : ℕ) (σ₁ σ₂ : List (ℕ × ℕ)) (q₁ q₂ : ℕ) :
    0 ≤ (if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (if badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then (0 : ℝ) else 1)
        else 0) ∧
      (if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (if badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then (0 : ℝ) else 1)
        else 0) ≤
      if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then badllPi σ₁ * (2 / (L : ℝ) * badllPi σ₂) else 0 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := badllPi_one_le σ₁
  have h2 := badllPi_one_le σ₂
  split_ifs with ha hb
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨zero_le_one, ?_⟩
    rw [not_and_or, not_le, not_le] at hb
    rw [show badllPi σ₁ * (2 / (L : ℝ) * badllPi σ₂) = 2 * (badllPi σ₁ * badllPi σ₂) / L by ring,
      le_div_iff₀ (by linarith)]
    rcases hb with hb | hb <;> nlinarith
  · exact ⟨le_rfl, le_rfl⟩

theorem badll_omega_short {L : ℕ} (Q₁ Q₂ : ℕ) (σ₁ σ₂ : List (ℕ × ℕ)) (q₁ q₂ : ℕ) :
    0 ≤ (if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then (1 : ℝ) else 0) ∧
      (if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then (1 : ℝ) else 0) ≤
      if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then (fun _ => (1 : ℝ)) σ₁ * (fun _ => (1 : ℝ)) σ₂ else 0 := by
  by_cases ha : q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L
  · rw [if_pos ha, if_pos ⟨ha.1, ha.2.1⟩]; norm_num
  · rw [if_neg ha]
    split_ifs <;> norm_num

theorem badll_omega_tail (Q : ℕ) (q₁ q₂ : ℕ) :
    (if q₁ ≤ Q ∧ q₂ ≤ Q then (0 : ℝ) else 1) ≤ if Q < max q₁ q₂ then 1 else 0 := by
  split_ifs with h1 h2 <;> try norm_num
  exact h1 ⟨by omega, by omega⟩

/-- Prefix sums of the region lemmas from `badll_prefix_sum`. -/
theorem badll_pre_le {C : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {D E : ℕ}
    (hαD : α * (((D + E : ℕ) : ℝ) + 1) ≤ 1 / 2) (k : ℕ) (hk : k ∈ range (j + 1)) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
      (C ^ (σ.length + 1) * badllPi σ ^ D * badllPi σ ^ E) ≤ badllPre d C (D + E) := by
  have h := badll_prefix_sum hα hδ0 hδ1 hαD hC d j k (by have := mem_range.mp hk; omega)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun σ _ => ?_
  rw [badll_eps_eq, pow_add]; ring

theorem badllRw_congr_tau {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    {ω ω' : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ}
    (h : ∀ k σ₁ q₁ σ₂ q₂, ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ =
      ω' k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂) :
    badllRw G T b α δ d j f₁ f₂ ω = badllRw G T b α δ d j f₁ f₂ ω' := by
  unfold badllRw
  refine sum_congr rfl fun k _ => ?_
  congr 2
  exact sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => by
    congr 1; exact sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => h k σ₁ q₁ σ₂ q₂

theorem badllRw_nonneg (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    {ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ} (hω : ∀ k σ₁ q₁ σ₂ q₂, 0 ≤ ω k σ₁ q₁ σ₂ q₂) :
    0 ≤ badllRw G T b α δ d j f₁ f₂ ω := by
  have h0 : badllRw G T b α δ d j f₁ f₂ (fun _ _ _ _ _ => 0) = 0 :=
    badllRw_zero fun _ _ _ _ _ => zero_mul _
  rw [← h0]
  exact badllRw_mono hb hδ h₁ h₂ hω

/-- **One matched part, the other arm on small rows**: bounded remainder + (tail + long prefixes). -/
theorem badll_part_ts (hd : 1 ≤ d) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hα : 0 < α) (hα4 : α ≤ 1 / 4)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (hz₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₁ k r σ m z = 0)
    (hz₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₂ k r σ m z = 0)
    {x₁ x₂ : V}
    (hle₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₁ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₁ z)
    (hle₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₂ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₂ z)
    (hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q)
    {Cb cb Cm cm c' CJ J Φx Ψc : ℝ} {D₁ p n : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hcm : 0 < cm) (hc' : 0 < c') (hCJ : 0 ≤ CJ) (hJ : 0 ≤ J) (hΦ : 0 ≤ Φx) (hΨc : 0 ≤ Ψc)
    (hαD : α * (((D₁ + p + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2) (hxn : ((p + 3 : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    (hxJ : ((p + 3 : ℕ) : ℝ) ≤ α * J / 2)
    (HBΦ : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Φx)
    (HBc : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψc)
    (HMs : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.sqrt CJ * Real.exp (-(c' * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * ((2 : ℝ) ^ q) ^ (-J)))
    (HMg : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * (2 : ℝ) ^ q))
    (Q L : ℕ) (hL : 1 ≤ L) :
    ∃ q, 0 ≤ q ∧
      q ≤ rdCR d ^ 2 * ((badllPre d Cb (D₁ + p) * Ψc) * badllPre d Cm 0 * badllK0 Q Q p) ∧
      (q ≠ 0 → ∃ w : (restr G T).Walk x₁ x₂, w.length ≤ 2 * L + 2 ^ (Q + 1) + 2 ^ (Q + 1)) ∧
      badllRw G T b α δ d j f₁ f₂ (fun _ _ _ _ _ => 1) ≤ q +
        (rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
            (4 * (Real.sqrt CJ * ((n.factorial : ℝ) * (2 / min cb c') ^ n + 2 ^ J) * 4 ^ p))) *
            ((1 : ℝ) / 2) ^ Q +
          rdCR d ^ 2 * (badllPre d Cb (D₁ + p + 1) * (2 / (L : ℝ) * badllPre d Cm 1) *
            badllK0 Q Q p)) * Φx := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hαD0 : α * (((D₁ + p + 0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have : ((D₁ + p + 0 : ℕ) : ℝ) ≤ ((D₁ + p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hαD' : α * (((D₁ + p : ℕ) : ℝ) + 1) ≤ 1 / 2 := by simpa using hαD0
  have hα01 : α * (((0 + 0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by push_cast; linarith
  have hα011 : α * (((0 + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by push_cast; linarith
  rw [badllRw_split3 f₁ f₂ Q Q L]
  set qs := badllRw G T b α δ d j f₁ f₂ (fun _ σ₁ q₁ σ₂ q₂ =>
    if q₁ ≤ Q ∧ q₂ ≤ Q ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then 1 else 0)
  refine ⟨qs, badllRw_nonneg hb0 hδ0.le h₁ h₂ fun _ σ₁ q₁ σ₂ q₂ =>
    (badll_omega_short (L := L) Q Q σ₁ σ₂ q₁ q₂).1, ?_, ?_, ?_⟩
  · -- the bounded remainder is bounded
    have h := badll_reg_R0 (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j) (D₁ := D₁) (p := p) (Ψ := Ψc) (Q₁ := Q) (Q₂ := Q) hb0 hδ0 hδ1 h₁ h₂
      hz₁ hz₂ hCb hcb hCm hcm hΨc (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (Pg := badllPre d Cb (D₁ + p)) (Ph := badllPre d Cm 0)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T) (b := b) (j := j) (d := d) (E := 0) hCb hα hδ0
          hδ1 hαD0 k hk)
        simp)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T) (b := b) (j := j) (d := d) (D := 0) (E := 0)
          hCm hα hδ0 hδ1 hα01 k hk)
        simp)
      _ (fun k σ₁ q₁ σ₂ q₂ => badll_omega_short (L := L) Q Q σ₁ σ₂ q₁ q₂) HBc HMg
    unfold badllK0; exact h
  · exact badll_R0s_walk h₁ h₂ hle₁ hle₂ Q Q L
  · have hlong := badll_reg_R0 (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j) (D₁ := D₁) (p := p) (Ψ := Φx) (Q₁ := Q) (Q₂ := Q) hb0 hδ0 hδ1 h₁ h₂
      hz₁ hz₂ hCb hcb hCm hcm hΦ badllPi (fun σ => 2 / (L : ℝ) * badllPi σ) badllPi_nonneg
      (fun σ => mul_nonneg (by positivity) (badllPi_nonneg σ))
      (Pg := badllPre d Cb (D₁ + p + 1)) (Ph := 2 / (L : ℝ) * badllPre d Cm 1)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T) (b := b) (j := j) (d := d) (E := 1) hCb hα hδ0
          hδ1 hαD k hk)
        ring)
      (fun k hk => by
        have := badll_pre_le (G := G) (T := T) (b := b) (j := j) (d := d) (D := 0) (E := 1) hCm hα hδ0 hδ1
          hα011 k hk
        calc ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
              (Cm ^ (σ.length + 1) * (2 / (L : ℝ) * badllPi σ))
            = 2 / (L : ℝ) * ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
              (Cm ^ (σ.length + 1) * badllPi σ ^ 0 * badllPi σ ^ 1) := by
              rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
          _ ≤ 2 / (L : ℝ) * badllPre d Cm (0 + 1) :=
              mul_le_mul_of_nonneg_left this (by positivity))
      _ (fun k σ₁ q₁ σ₂ q₂ => badll_omega_long hL Q Q σ₁ σ₂ q₁ q₂) HBΦ HMg
    have htail := badll_reg_tail (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j) (D₁ := D₁) (p := p) (n := n) (Ψ := Φx) hb0 hδ0 hδ1 hα h₁ h₂
      hz₁ hz₂ hk0 hCb hcb hCm hc' hΦ hCJ hJ hαD' hxn hxJ HBΦ HMs Q
    have hmono := badllRw_mono (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
      hb0 hδ0.le h₁ h₂ (fun k σ₁ q₁ σ₂ q₂ => badll_omega_tail Q q₁ q₂)
    unfold badllPre badllK0 at *
    nlinarith [hlong, htail, hmono]

/-- **The long–long part with the other arm on large rows, first scale bounded**: bounded remainder
+ (second scale large: `bs ≥ √b`) + long prefixes. -/
theorem badll_part_bl (hd : 1 ≤ d) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hα : 0 < α) (hα4 : α ≤ 1 / 4)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (hz₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₁ k r σ m z = 0)
    (hz₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, f₂ k r σ m z = 0)
    {x₁ x₂ : V}
    (hle₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₁ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₁ z)
    (hle₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₂ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₂ z)
    (hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q)
    {Q₁ Q₂ : ℕ} (hQz : ∀ k r σ m z, Q₁ < Nat.log 2 m → f₁ k r σ m z = 0)
    (hQ : 2 * ((Q₁ : ℝ) + 1) ≤ α * ((Q₂ : ℝ) + 1))
    {Cb cb Cm cm Φx Ψc : ℝ} {D₁ p n : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hcm : 0 < cm) (hΦ : 0 ≤ Φx) (hΨc : 0 ≤ Ψc)
    (hαD : α * (((D₁ + p + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2) (hxn : ((p + 4 : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    (HBΦ : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Φx)
    (HBc : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f₁ k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + p) *
        ((2 * (2 : ℝ) ^ q + 2) ^ p * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψc)
    (HMg : ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, f₂ k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * (2 : ℝ) ^ q))
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ q, 0 ≤ q ∧
      q ≤ rdCR d ^ 2 * ((badllPre d Cb (D₁ + p) * Ψc) * badllPre d Cm 0 * badllK0 Q₁ Q₂ p) ∧
      (q ≠ 0 → ∃ w : (restr G T).Walk x₁ x₂, w.length ≤ 2 * L + 2 ^ (Q₁ + 1) + 2 ^ (Q₂ + 1)) ∧
      badllRw G T b α δ d j f₁ f₂ (fun _ _ _ _ _ => 1) ≤ q +
        (rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
            (4 * ((n.factorial : ℝ) * (2 / min cb cm) ^ n * 4 ^ p))) * ((1 : ℝ) / 2) ^ Q₂ +
          rdCR d ^ 2 * (badllPre d Cb (D₁ + p + 1) * (2 / (L : ℝ) * badllPre d Cm 1) *
            badllK0 Q₁ Q₂ p)) * Φx := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hαD0 : α * (((D₁ + p + 0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have : ((D₁ + p + 0 : ℕ) : ℝ) ≤ ((D₁ + p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hαD' : α * (((D₁ + p : ℕ) : ℝ) + 1) ≤ 1 / 2 := by simpa using hαD0
  have hα01 : α * (((0 + 0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by push_cast; linarith
  have hα011 : α * (((0 + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by push_cast; linarith
  rw [badllRw_split3 f₁ f₂ Q₁ Q₂ L]
  set qs := badllRw G T b α δ d j f₁ f₂ (fun _ σ₁ q₁ σ₂ q₂ =>
    if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then 1 else 0)
  refine ⟨qs, badllRw_nonneg hb0 hδ0.le h₁ h₂ fun _ σ₁ q₁ σ₂ q₂ =>
    (badll_omega_short (L := L) Q₁ Q₂ σ₁ σ₂ q₁ q₂).1, ?_, ?_, ?_⟩
  · have h := badll_reg_R0 (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
      (D₁ := D₁) (p := p) (Ψ := Ψc) (Q₁ := Q₁) (Q₂ := Q₂) hb0 hδ0 hδ1 h₁ h₂
      hz₁ hz₂ hCb hcb hCm hcm hΨc (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (Pg := badllPre d Cb (D₁ + p)) (Ph := badllPre d Cm 0)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T)
          (b := b) (j := j) (d := d) (E := 0) hCb hα hδ0 hδ1 hαD0 k hk)
        simp)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T)
          (b := b) (j := j) (d := d) (D := 0) (E := 0) hCm hα hδ0 hδ1 hα01 k hk)
        simp)
      _ (fun k σ₁ q₁ σ₂ q₂ => badll_omega_short (L := L) Q₁ Q₂ σ₁ σ₂ q₁ q₂) HBc HMg
    unfold badllK0; exact h
  · exact badll_R0s_walk h₁ h₂ hle₁ hle₂ Q₁ Q₂ L
  · have hlong := badll_reg_R0 (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
      (D₁ := D₁) (p := p) (Ψ := Φx) (Q₁ := Q₁) (Q₂ := Q₂) hb0 hδ0 hδ1 h₁ h₂
      hz₁ hz₂ hCb hcb hCm hcm hΦ badllPi (fun σ => 2 / (L : ℝ) * badllPi σ) badllPi_nonneg
      (fun σ => mul_nonneg (by positivity) (badllPi_nonneg σ))
      (Pg := badllPre d Cb (D₁ + p + 1)) (Ph := 2 / (L : ℝ) * badllPre d Cm 1)
      (fun k hk => by
        refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T)
          (b := b) (j := j) (d := d) (E := 1) hCb hα hδ0 hδ1 hαD k hk)
        ring)
      (fun k hk => by
        have := badll_pre_le (G := G) (T := T) (b := b) (j := j) (d := d) (D := 0) (E := 1) hCm hα
          hδ0 hδ1 hα011 k hk
        calc ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
              (Cm ^ (σ.length + 1) * (2 / (L : ℝ) * badllPi σ))
            = 2 / (L : ℝ) * ∑ σ ∈ rdnLSel (rdnLF δ j α) k, ((rdM G T b δ j).ε * rdCA d) ^ σ.length *
              (Cm ^ (σ.length + 1) * badllPi σ ^ 0 * badllPi σ ^ 1) := by
              rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
          _ ≤ 2 / (L : ℝ) * badllPre d Cm (0 + 1) :=
              mul_le_mul_of_nonneg_left this (by positivity))
      _ (fun k σ₁ q₁ σ₂ q₂ => badll_omega_long hL Q₁ Q₂ σ₁ σ₂ q₁ q₂) HBΦ HMg
    have hR2 := badll_reg_R2 (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
      (D₁ := D₁) (p := p) (n := n) (Ψ := Φx) hb0 hδ0 hδ1 hα (by linarith) h₁ h₂ hz₁ hz₂ hk0
      hCb hcb hCm hcm hΦ hαD' hxn hQ HBΦ HMg
    have hcongr : badllRw G T b α δ d j f₁ f₂ (fun _ _ q₁ _ q₂ =>
        if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ then 0 else 1) =
        badllRw G T b α δ d j f₁ f₂ (fun _ _ q₁ _ q₂ => if q₁ ≤ Q₁ ∧ Q₂ < q₂ then 1 else 0) := by
      refine badllRw_congr_tau fun k σ₁ q₁ σ₂ q₂ => ?_
      by_cases hq₁ : q₁ ≤ Q₁
      · by_cases hq₂ : q₂ ≤ Q₂
        · rw [if_pos ⟨hq₁, hq₂⟩, if_neg (by omega)]
        · rw [if_neg (fun h => hq₂ h.2), if_pos ⟨hq₁, by omega⟩]
      · have hτ : badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ = 0 := by
          unfold badllTau
          refine sum_eq_zero fun r _ => ?_
          rw [sum_eq_zero fun z _ => by
            rw [sum_eq_zero fun m hm => hQz k r σ₁ m z (by rw [(badll_mem_blk.mp hm).2]; omega),
              zero_mul], mul_zero]
        rw [hτ, mul_zero, mul_zero]
    rw [hcongr]
    unfold badllPre badllK0 at *
    nlinarith [hlong, hR2]

end main

end SM
end SCClkSib
end CritFPTAS
