import CritFPTAS.AHPow
import CritFPTAS.AHHolder

/-!
# APPROXHYP milestone M2: finite sequential experiments and POWPROD (definitions; sorry-free)

Design: `formalization/reports/AHM2-design.md` §3 (nodes MART, MART-H, POWPROD, BLOCKS) and §10
(statement review v1, the parallel proving plan); `reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3
(MART/AZUMA-W, M-18); `reports/simplify/spincore/G8-readout-B25-B26-D6.md` S2.

Sources (verbatim):

* `proof/readout.md:102` (RD9): "Its conditional `p` and second moments sum to at most
  `C_p t₀² R_j⁰`. Thus the conditional expectation of `|1+w_j|^p` is at most `exp(C_p t₀² R_j⁰)`. …
  Stop the calculation after a bare failure, then multiply these bounds with their predictable
  exponential compensators."
* `proof/readout.md:64–68` (RD8): "Increments on disjoint retained intervals are then independent
  given that path and the other hidden data. Applying `|1+z|^p ≤ 1+p Re z+C_p(|z|²+|z|^p)`, `p ≥ 2`,
  and (R19)–(R21), the product `S = ∏_a(1+z_a)` has masked live `p₀`-norm at most `e^{O(L)}`".

## Modelling

A **finite sequential experiment** (`SeqKer`) is a sequence space `Fin n → α` (chronological
order, `α` a finite alphabet) with sub-probability kernels `κ j ω a` that depend on `ω` only through
the coordinates `< j` (predictable).  Its law is `∏_j κ j ω (ω j)`.  Sub-probability kernels encode
stopping "after a bare failure" (the failed continuation has no mass).  This is the finite filtered
space of G8 S2 in the form in which the bare readout experiment is generated.

## MART (coordinator decision 2026-12-23: SCPROB's MART is canonical)

This module contains **no** MART proof.  The M2 statements `mart` (MART) and `mart_holder` (MART-H)
on `SeqKer` are frozen in the skeleton `AHRDNodes.lean` (unchanged since v0) and are discharged by
the instance map of `SCPROB-design.md` §11.2 to the canonical `CritFPTAS.SCProb.mart_seq` /
`mart_seq_holder` (themselves corollaries of `SCProb.mart_nn` via `seq_ex_bridge`):
`AH.mart K Y A hY0 hYp hAp hstep = SCProb.mart_seq K.κ K.nonneg K.past Y A hY0 hYp hAp hstep`.
The independent v0 proof (`mart_aux`, kept only in `frozen/ahm2b-v0/AHRDMart.lean`) was removed.
BLOCKS (`expect_prod_blocks`) is likewise a frozen node of the skeleton.

## Contents (sorry-free)

* `SeqKer`, `SeqKer.law`, `SeqKer.law_nonneg`.
* `powprod_pi` — POWPROD, the RD8 core on a product of block spaces (proved).

## Reuse and negative searches (recorded in the design report)

* `CritFPTAS.AH.expect_one_add_rpow_le` (R10, `AHPow`) — the one-step bound of POWPROD and RD9.
* Mathlib `Fintype.prod_sum`, `Real.finsetProd_rpow`, `norm_prod`.
* Negative: `CritFPTAS.Azuma.azuma` (unit increments, uniform alphabet; REFUTED fit, simplification
  §3.4); Mathlib `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF` (deterministic parameters,
  measure-theoretic).
-/

namespace CritFPTAS.AH

open Finset

/-! ## MART -/

section Mart

variable {α : Type*} [Fintype α]

/-- A **finite sequential experiment** (G8 S2 "finite filtered probability space"): `n` steps with
alphabet `α`; step `j` is drawn from the sub-probability kernel `κ j ω` which depends on the
sequence `ω` only through its coordinates `< j`. -/
structure SeqKer (α : Type*) [Fintype α] (n : ℕ) where
  κ : Fin n → (Fin n → α) → α → ℝ
  nonneg : ∀ j ω a, 0 ≤ κ j ω a
  sum_le_one : ∀ j ω, ∑ a, κ j ω a ≤ 1
  past : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → κ j ω = κ j ω'

/-- The law of a sequential experiment: `∏_j κ_j(ω_{<j}, ω_j)`. -/
noncomputable def SeqKer.law {n : ℕ} (K : SeqKer α n) (ω : Fin n → α) : ℝ :=
  ∏ j, K.κ j ω (ω j)

theorem SeqKer.law_nonneg {n : ℕ} (K : SeqKer α n) (ω : Fin n → α) : 0 ≤ K.law ω :=
  Finset.prod_nonneg fun j _ => K.nonneg j ω (ω j)

end Mart

/-! ## POWPROD and BLOCKS -/

section PowProd

/-- **POWPROD** (RD8 core; `proof/readout.md:64–68`): for `p ≥ 2` there is `C_p ≥ 0` (that of
`expect_one_add_rpow_le`) such that on every product of finite block spaces `∏_a Ω_a` with block
laws `π_a` (probability vectors) and increments `Z_a` depending only on the block `a`,
`E|∏_a (1 + Z_a)|^p ≤ exp(∑_a (p |E Z_a| + C_p E(|Z_a|² + |Z_a|^p)))`. -/
theorem powprod_pi (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type*} [Fintype A] [DecidableEq A] {Ω : A → Type*}
      [∀ a, Fintype (Ω a)] (π : ∀ a, Ω a → ℝ), (∀ a x, 0 ≤ π a x) → (∀ a, ∑ x, π a x = 1) →
      ∀ Z : ∀ a, Ω a → ℂ,
      ∑ x : (∀ a, Ω a), (∏ a, π a (x a)) * ‖∏ a, (1 + Z a (x a))‖ ^ p ≤
        Real.exp (∑ a, (p * ‖∑ y, (π a y : ℂ) * Z a y‖ +
          C * ∑ y, π a y * (‖Z a y‖ ^ (2 : ℝ) + ‖Z a y‖ ^ p))) := by
  obtain ⟨C, hC0, hC⟩ := expect_one_add_rpow_le p hp
  refine ⟨C, hC0, fun {A} _ _ {Ω} _ π hπ0 hπ1 Z => ?_⟩
  have h1 : ∀ x : (∀ a, Ω a), ‖∏ a, (1 + Z a (x a))‖ ^ p = ∏ a, ‖1 + Z a (x a)‖ ^ p := by
    intro x
    rw [norm_prod]
    exact (Real.finsetProd_rpow _ _ (fun a _ => norm_nonneg _) p).symm
  simp_rw [h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a y => π a y * ‖1 + Z a y‖ ^ p), Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hπ0 a y) (Real.rpow_nonneg (norm_nonneg _) p))
    (fun a _ => hC (π a) (hπ0 a) (hπ1 a) (Z a))

end PowProd

end CritFPTAS.AH
