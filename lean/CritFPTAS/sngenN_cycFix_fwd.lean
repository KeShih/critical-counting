import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCGEN node `cycFix_fwd` (obligation `sngen`, ADL = merge M-16, v1)

Proof of the frozen statement `CritFPTAS.SCGen.cycFix_fwd` (template `SCGenADL.lean:162`, v1)
from the frozen statement `chain_fwd_le` (template `SCGenADL.lean:87`), which is taken as the
explicit hypothesis `H_chain_fwd_le` (the `may_assume` entry of the plan,
`reports/SCGEN-design.md` §12.3).  Design log: `reports/SCGEN-design.md`.

Source sentence (`proof/geometry.md` §3 (G5)/(G6) proof): "For a determinant cycle, go around the
cycle from R, prescribing the output at every next vertex, omitting just the final match."
Template docstring: **ADL-FIX-FWD** (v1; geometry (G6) "with `λ_R` given … For a determinant cycle,
go around the cycle from R, prescribing the output at every next vertex, omitting just the final
match"): with the label of `R = 0` held fixed at `ℓR`, backward bounds `b_k` on the arrows `k ≤ m`
and a bound `s` on the final match `m+1 → 0` at `ℓR`, `F(ℓR) ≤ (∏_{k≤m} b_k) · s`.

Proof.  Write a labelling of the cycle `0 → 1 → ⋯ → m+1 → 0` as `ℓ = cons x u` with `x = ℓ_0`
and `u = (ℓ_1, …, ℓ_{m+1})` (`Fin.consEquiv`).  The pinned measure at `0` is `Pi.single ℓR 1`
and the measure at `succ i` is `μ (succ i)` (`Function.update_self`,
`Function.update_of_ne (Fin.succ_ne_zero i)`).  The cyclic product splits
(`Finset.prod_mul_distrib`, `Fin.prod_univ_succ` for the measures, `Fin.prod_univ_castSucc` for
the arrows, `finRotate_apply` + `Fin.coeSucc_eq_succ` and `finRotate_last` for the targets)
as `δ_{ℓR}(x) · [chain x → u_0 → ⋯ → u_m] · A_{m+1}(u_m, x)`.  The `x`-sum collapses to
`x = ℓR` (`Fintype.sum_eq_single`, `Pi.single_eq_same`, `Pi.single_eq_of_ne`); the final match is bounded by `s` (`hs`
at `Fin.last`), and the chain by `H_chain_fwd_le` with `x := ℓR`, `n := m+1`,
`B i := A i.castSucc`, `ν i := μ i.succ`, `b′ i := b i.castSucc`; finally
`∏_{k ≤ m} b k = ∏_i b i.castSucc` (`Finset.prod_filter`, `Fin.prod_univ_castSucc`).

Reused (exact names): Mathlib `Fin.consEquiv`, `Fin.consEquiv_apply`, `Equiv.sum_comp`,
`Fintype.sum_prod_type`, `Fintype.sum_eq_single`, `Finset.prod_mul_distrib`, `Fin.prod_univ_succ`,
`Fin.prod_univ_castSucc`, `Fin.cons_zero`, `Fin.cons_succ`, `Fin.succ_last`, `finRotate_apply`,
`Fin.coeSucc_eq_succ`, `finRotate_last`, `Function.update_self`, `Function.update_of_ne`,
`Pi.single_eq_same`, `Finset.prod_filter`; the `consEquiv`/`sum_prod_type` split of the sibling
nodes `N.chain_fwd_le` and `N.cycMass_bwd`.  No new definitions; the proof is complete (no
`sorry`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- The arrow out of `castSucc i` goes to `succ i`. -/
private lemma cycFix_fwd_rot {m : ℕ} (i : Fin (m + 1)) :
    finRotate (m + 2) i.castSucc = i.succ := by
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

/-- The measure part of the pinned cyclic product at `ℓ = cons x u`. -/
private lemma cycFix_fwd_meas {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (ℓR x : Λ)
    (u : Fin (m + 1) → Λ) :
    ∏ k, Function.update μ 0 (Pi.single ℓR 1) k ((Fin.cons x u : Fin (m + 2) → Λ) k) =
      (Pi.single ℓR 1 : Λ → ℝ) x * ∏ i : Fin (m + 1), μ i.succ (u i) := by
  rw [Fin.prod_univ_succ]
  simp only [Function.update_self, Fin.cons_zero, Fin.cons_succ,
    Function.update_of_ne (Fin.succ_ne_zero _)]

/-- The arrow part of the cyclic product at `ℓ = cons x u`. -/
private lemma cycFix_fwd_arrows {m : ℕ} (A : Fin (m + 2) → Λ → Λ → ℝ) (x : Λ)
    (u : Fin (m + 1) → Λ) :
    ∏ k, A k ((Fin.cons x u : Fin (m + 2) → Λ) k)
        ((Fin.cons x u : Fin (m + 2) → Λ) (finRotate (m + 2) k)) =
      (∏ i : Fin (m + 1), A i.castSucc ((Fin.cons x u : Fin (m + 2) → Λ) i.castSucc) (u i)) *
        A (Fin.last (m + 1)) (u (Fin.last m)) x := by
  rw [Fin.prod_univ_castSucc]
  have hl : (Fin.cons x u : Fin (m + 2) → Λ) (Fin.last (m + 1)) = u (Fin.last m) :=
    Fin.cons_succ (α := fun _ : Fin (m + 2) => Λ) x u (Fin.last m)
  simp only [cycFix_fwd_rot, Fin.cons_succ, finRotate_last, Fin.cons_zero, hl]

/-- The pinned cyclic product at `ℓ = cons x u`:
`δ_{ℓR}(x) · [chain x → u_0 → ⋯ → u_m] · A_{m+1}(u_m, x)`. -/
private lemma cycFix_fwd_term {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (ℓR x : Λ) (u : Fin (m + 1) → Λ) :
    ∏ k, Function.update μ 0 (Pi.single ℓR 1) k ((Fin.cons x u : Fin (m + 2) → Λ) k) *
        A k ((Fin.cons x u : Fin (m + 2) → Λ) k)
          ((Fin.cons x u : Fin (m + 2) → Λ) (finRotate (m + 2) k)) =
      (Pi.single ℓR 1 : Λ → ℝ) x *
        ((∏ i : Fin (m + 1), A i.castSucc ((Fin.cons x u : Fin (m + 2) → Λ) i.castSucc) (u i) *
          μ i.succ (u i)) * A (Fin.last (m + 1)) (u (Fin.last m)) x) := by
  rw [prod_mul_distrib, cycFix_fwd_meas, cycFix_fwd_arrows, prod_mul_distrib]
  ring

/-- **ADL-FIX-FWD** (v1; geometry (G6) "with `λ_R` given … For a determinant cycle, go around the
cycle from R, prescribing the output at every next vertex, omitting just the final match"): with
the label of `R = 0` held fixed at `ℓR`, backward bounds `b_k` on the arrows `k ≤ m` and a bound
`s` on the final match `m+1 → 0` at `ℓR`, `F(ℓR) ≤ (∏_{k≤m} b_k) · s`.
The binders before `H_chain_fwd_le` and the conclusion are verbatim the frozen statement
`CritFPTAS.SCGen.cycFix_fwd`; the hypothesis `H_chain_fwd_le` is verbatim the frozen statement
`CritFPTAS.SCGen.chain_fwd_le`. -/
theorem cycFix_fwd_proof {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s : ℝ}
    (b : Fin (m + 2) → ℝ)
    (hb : ∀ k : Fin (m + 2), (k : ℕ) ≤ m →
      ∀ ℓ, ∑ ℓ', A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ b k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 → ∀ ℓ, A k ℓ ℓR ≤ s)
    (H_chain_fwd_le : ∀ {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ) (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b
      k), ∑ ℓ : Fin n → Λ, ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k
      (ℓ k) ≤ ∏ k, b k) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), b k) * s := by
  -- the final match bound is nonnegative
  have hs0 : 0 ≤ s := (hA _ ℓR ℓR).trans (hs (Fin.last (m + 1)) (by simp) ℓR)
  -- the chain bounds, reindexed
  have hb' : ∀ (i : Fin (m + 1)) ℓ, ∑ ℓ', A i.castSucc ℓ ℓ' * μ i.succ ℓ' ≤ b i.castSucc := by
    intro i ℓ
    have h := hb i.castSucc (by simp only [Fin.val_castSucc]; omega) ℓ
    rwa [cycFix_fwd_rot] at h
  -- the filtered product is the product over the chain arrows
  have hprod : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), b k =
      ∏ i : Fin (m + 1), b i.castSucc := by
    rw [prod_filter, Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin (m + 1), ((i.castSucc : Fin (m + 2)) : ℕ) ≤ m := fun i => by
      simp only [Fin.val_castSucc]; omega
    simp only [h1, if_true, Fin.val_last]
    simp
  -- the chain `ℓR → u_0 → ⋯ → u_m`
  have hchain : ∑ u : Fin (m + 1) → Λ, ∏ i : Fin (m + 1),
      A i.castSucc ((Fin.cons ℓR u : Fin (m + 2) → Λ) i.castSucc) (u i) * μ i.succ (u i) ≤
        ∏ i : Fin (m + 1), b i.castSucc :=
    H_chain_fwd_le ℓR (fun i => A i.castSucc) (fun i => μ i.succ) (fun _ _ _ => hA _ _ _)
      (fun _ _ => hμ _ _) (fun i => b i.castSucc) hb'
  have hlast := hs (Fin.last (m + 1)) (by simp)
  rw [hprod]
  unfold cycMass
  rw [← (Fin.consEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, cycFix_fwd_term]
  rw [Fintype.sum_eq_single ℓR]
  · simp only [Pi.single_eq_same, one_mul]
    calc ∑ u : Fin (m + 1) → Λ, (∏ i : Fin (m + 1),
            A i.castSucc ((Fin.cons ℓR u : Fin (m + 2) → Λ) i.castSucc) (u i) * μ i.succ (u i)) *
          A (Fin.last (m + 1)) (u (Fin.last m)) ℓR
        ≤ ∑ u : Fin (m + 1) → Λ, (∏ i : Fin (m + 1),
            A i.castSucc ((Fin.cons ℓR u : Fin (m + 2) → Λ) i.castSucc) (u i) * μ i.succ (u i)) *
          s :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hlast _)
            (prod_nonneg fun i _ => mul_nonneg (hA _ _ _) (hμ _ _))
      _ = (∑ u : Fin (m + 1) → Λ, ∏ i : Fin (m + 1),
            A i.castSucc ((Fin.cons ℓR u : Fin (m + 2) → Λ) i.castSucc) (u i) *
              μ i.succ (u i)) * s := by rw [sum_mul]
      _ ≤ (∏ i : Fin (m + 1), b i.castSucc) * s := mul_le_mul_of_nonneg_right hchain hs0
  · intro x hx
    simp [hx]

/-- **ADL-FIX-FWD** under the node name (assembly convention of `reports/SCGEN-design.md` §12.2:
`sngenFinal` calls `N.cycFix_fwd μ A hμ hA ℓR b hb hs (H_chain_fwd_le := chain_fwd_le)`).
Binders and conclusion verbatim the frozen `CritFPTAS.SCGen.cycFix_fwd`, plus `H_chain_fwd_le`
verbatim the frozen `CritFPTAS.SCGen.chain_fwd_le`. -/
theorem cycFix_fwd {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s : ℝ}
    (b : Fin (m + 2) → ℝ)
    (hb : ∀ k : Fin (m + 2), (k : ℕ) ≤ m →
      ∀ ℓ, ∑ ℓ', A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ b k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 → ∀ ℓ, A k ℓ ℓR ≤ s)
    (H_chain_fwd_le : ∀ {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ) (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b
      k), ∑ ℓ : Fin n → Λ, ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k
      (ℓ k) ≤ ∏ k, b k) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), b k) * s :=
  cycFix_fwd_proof μ A hμ hA ℓR b hb hs H_chain_fwd_le

end CritFPTAS.SCGen.N

end
