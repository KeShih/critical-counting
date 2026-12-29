import CritFPTAS.SCGreenSplice

/-!
# SC-GREEN, GREEN-AUX part 2: intersection moments of two independent stopped walks

Design report: `formalization/reports/SCGREEN-design.md` (node ids in brackets).

Source, `proof/clocks.md` line 12: "In fact all fixed moments of the intersection size of two
independent stopped paths are bounded. For the `k`-th factorial moment sum over ordered `k`-tuples
of distinct visited vertices. For each of the two visit orders, the path weight is bounded by a
constant times a product of `k` successive Green entries from the given starting point. By (C1) its
square sum over the tuple is at most `C^k`, so Cauchy–Schwarz and at most `(k!)²` order pairs
suffice."
Consumer, clocks.md line 66: "its squared norm is at most a constant times the expectation on two
independent stopped walks of the product of their maximal weights times the number of common
vertices. Use Hölder with the intersection moments and an exponent strictly above two for the
maximal weights." The Hölder exponent is `q ≈ p/(p-2) ≳ 2d` (G1-clocks.md G-3), so every fixed
integer moment is exported (`inter_moment_bound`).

## Faithfulness

* The two walks are the stopped walks of walks.md line 3 from vertex starts `a`, `b`, independent:
  the joint law is `disp(l₁) disp(l₂)` (`interE`). `|I| = |l₁ ∩ l₂|` counts common vertices of the
  two full displays.
* `(|I|)_k = |I|(|I|-1)⋯(|I|-k+1)` is `Nat.descFactorial`; the source's constant `(k!)² C^k` is
  kept exactly with `C = B = max_x Σ_y G(x,y)²` (`inter_factorial_le`).
* The visit-order bound [IM-ORD] is the `k`-point extension of the formal two-point bound
  `Walks.prefix_pair_le` / `Walks.two_point` (`WalksLost.lean`), with `h_a ≤ G(a,·)`
  (`visit_le_green`).
* Start laws (statement review, v2): the node statements in `SCGreenNodes.lean` are stated for any
  display law with prefix-extension masses `≤ c·d^{-(|τ|-1)}` (`PrefixDom`, `interGen`), which
  covers vertex starts (`disp`, `c = 1`), dart starts and the stopped **bare** walk of a directed
  problem (`bareDisp`, `c = 1`), as asked by G1-clocks.md §10 item 1.

**Layout since v2.** This module is sorry-free: it keeps the proved analysis nodes (`interE_*`,
[IM-CHAIN-SQ], [IM-CS], [IM-POWDESC]). The open nodes [IM-ORD]…[IM-REP] and the assembled targets
`inter_factorial_le`, `inter_pow_le`, `inter_moment_bound` moved to `SCGreenNodes.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### Elementary facts on `interE` -/

lemma interE_mono (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a b : V) {f g : ℕ → ℝ}
    (hfg : ∀ m, f m ≤ g m) : interE G d a b f ≤ interE G d a b g := by
  unfold interE
  refine Finset.sum_le_sum fun l₁ h₁ => Finset.sum_le_sum fun l₂ h₂ => ?_
  exact mul_le_mul_of_nonneg_left (hfg _)
    (mul_nonneg (disp_nonneg a hd hdeg h₁) (disp_nonneg b hd hdeg h₂))

lemma interE_add_smul (a b : V) (c : ℝ) (f g : ℕ → ℝ) :
    interE G d a b (fun m => c * f m + g m) = c * interE G d a b f + interE G d a b g := by
  unfold interE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l₂ _ => by ring

lemma interE_const (a b : V) (c : ℝ) : interE G d a b (fun _ => c) = c := by
  unfold interE
  have e : ∀ l₁ : List V, ∑ l₂ ∈ liveSet G b, disp G d l₁ * disp G d l₂ * c =
      disp G d l₁ * c := fun l₁ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_disp b, mul_one]
  simp_rw [e]
  rw [← Finset.sum_mul, sum_disp a, one_mul]

/-! ### [IM-CHAIN-SQ], [IM-CS] -/

/-- **[IM-CHAIN-SQ] Iterated bubble.** `Σ_{y₀,…,y_{k-1}} (G(a,y₀) ⋯ G(y_{k-2},y_{k-1}))² ≤ B^k`
(clocks.md line 12: "By (C1) its square sum over the tuple is at most `C^k`"). -/
theorem chainW_sq_sum_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) :
    ∀ (a : V) (k : ℕ), ∑ ys : Fin k → V, chainW G d a k ys ^ 2 ≤ B ^ k
  | a, 0 => by simp [chainW]
  | a, k + 1 => by
    have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => sq_nonneg _) (hB a)
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => V)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, chainW, Fin.cons_zero, mul_pow]
    calc ∑ y, ∑ zs : Fin k → V, greenFn G d a y ^ 2 * chainW G d y k zs ^ 2
        = ∑ y, greenFn G d a y ^ 2 * ∑ zs : Fin k → V, chainW G d y k zs ^ 2 := by
          simp [Finset.mul_sum]
      _ ≤ ∑ y, greenFn G d a y ^ 2 * B ^ k :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (chainW_sq_sum_le hB y k)
            (sq_nonneg _)
      _ = (∑ y, greenFn G d a y ^ 2) * B ^ k := by rw [Finset.sum_mul]
      _ ≤ B * B ^ k := mul_le_mul_of_nonneg_right (hB a) (pow_nonneg hB0 k)
      _ = B ^ (k + 1) := by ring

/-- **[IM-CS] Cauchy–Schwarz over the `(k!)²` order pairs** (clocks.md line 12: "so
Cauchy–Schwarz and at most `(k!)²` order pairs suffice"). -/
theorem cs_perm_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a b : V) (k : ℕ) :
    ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) ≤
      ((k.factorial : ℝ)) ^ 2 * B ^ k := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => sq_nonneg _) (hB a)
  have hre : ∀ (c : V) (σ : Equiv.Perm (Fin k)),
      ∑ ys : Fin k → V, chainW G d c k (ys ∘ σ) ^ 2 = ∑ ys : Fin k → V, chainW G d c k ys ^ 2 :=
    fun c σ => Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _
      (fun ys => by
        rw [show (Equiv.arrowCongr σ.symm (Equiv.refl V)) ys = ys ∘ σ from
          funext fun i => by simp [Equiv.arrowCongr_apply]])
  have hsq : ∀ (c : V) (σ : Equiv.Perm (Fin k)),
      Real.sqrt (∑ ys : Fin k → V, chainW G d c k (ys ∘ σ) ^ 2) ≤ Real.sqrt (B ^ k) :=
    fun c σ => Real.sqrt_le_sqrt (by rw [hre]; exact chainW_sq_sum_le hB c k)
  calc ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ))
      = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∑ ys : Fin k → V, chainW G d a k (ys ∘ σ) * chainW G d b k (ys ∘ τ) := by
        simp_rw [Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          Real.sqrt (B ^ k) * Real.sqrt (B ^ k) := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
        refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ?_
        exact mul_le_mul (hsq a σ) (hsq b τ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ((k.factorial : ℝ)) ^ 2 * B ^ k := by
        rw [Real.mul_self_sqrt (pow_nonneg hB0 k)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-! ### Power moments -/

/-- **[IM-POWDESC]** `m^q ≤ 2^q (m)_q + (2q)^q`: if `m ≥ 2q` every factor `m - i` of `(m)_q`
is at least `m/2`; otherwise `m^q < (2q)^q`. -/
theorem pow_le_descFactorial (q m : ℕ) :
    (m : ℝ) ^ q ≤ 2 ^ q * (m.descFactorial q : ℝ) + (2 * (q : ℝ)) ^ q := by
  by_cases hm : m < 2 * q
  · have h1 : (m : ℝ) ^ q ≤ (2 * (q : ℝ)) ^ q :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm.le) q
    have h2 : (0 : ℝ) ≤ 2 ^ q * (m.descFactorial q : ℝ) := by positivity
    linarith
  · push Not at hm
    have key : (m : ℝ) ^ q ≤ 2 ^ q * (m.descFactorial q : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have e1 : (m : ℝ) ^ q = ∏ _i ∈ range q, (m : ℝ) := by rw [Finset.prod_const, card_range]
      have e2 : (2 : ℝ) ^ q = ∏ _i ∈ range q, (2 : ℝ) := by rw [Finset.prod_const, card_range]
      rw [e1, e2, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) * (q : ℝ) ≤ m := by exact_mod_cast hm
      have : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi'
      linarith
    have h3 : (0 : ℝ) ≤ (2 * (q : ℝ)) ^ q := by positivity
    linarith

end

end SCGreen
end CritFPTAS
