import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCGEN node `cycFix_bwd` (obligation `sngen`, ADL = merge M-16)

Proof of the frozen statement `CritFPTAS.SCGen.cycFix_bwd` (template `SCGenADL.lean:176`, v1)
from the frozen statement `chain_bwd_le` (template `SCGenADL.lean:98`), which is taken as the
explicit hypothesis `H_chain_bwd_le` (the `may_assume` entry of the plan,
`reports/SCGEN-design.md` §12.3).

Source sentence (`proof/geometry.md` §3 (G6) proof): "with `λ_R` given … For a determinant
cycle, go around the cycle from R, prescribing the output at every next vertex, omitting just the
final match. Repeat in reverse order prescribing inputs. Take the geometric mean"; for a scalar
cycle "drop the outgoing test at R and sum by (G4)".  Template docstring: **ADL-FIX-BWD** with the
label of `R = 0` held fixed at `ℓR`, a bound `s′` on the arrow `0 → 1` at `ℓR` and forward bounds
`a_k` on the arrows `1 ≤ k ≤ m+1`, `F(ℓR) ≤ s′ · ∏_{1≤k≤m+1} a_k`.

Proof. Write a labelling of the cycle `0 → 1 → ⋯ → m+1 → 0` as `ℓ = cons x ℓ′` with
`ℓ′ : Fin (m+1) → Λ` (`Fin.consEquiv`).  The pinned measure at `0` is `Pi.single ℓR 1`, so the
`x`-sum collapses to `x = ℓR` (`Finset.sum_eq_single`, `Pi.single_eq_of_ne`); off `0` the measure
is `μ` (`Function.update_of_ne`, `Fin.succ_ne_zero`).  The cyclic product at `cons ℓR ℓ′` splits
(`Fin.prod_univ_succ`) as `A_0(ℓR, ℓ′_0)` times the backward chain
`∏_i μ_{i+1}(ℓ′_i) A_{i+1}(ℓ′_i, (snoc ℓ′ ℓR)(i+1))`, since the target of the arrow out of `i+1`
is `(cons x ℓ′)(finRotate (i+1)) = (snoc ℓ′ x)(i+1)` (helper `cycFix_bwd_rot_succ`).  Bound
`A_0(ℓR, ·) ≤ s′` (`hs'`) and the chain by `H_chain_bwd_le` at `y := ℓR`, `n := m+1`,
`ν i := μ i.succ`, `B i := A i.succ`, bounds `a i.succ`; finally
`∏_{1 ≤ k} a_k = ∏_i a i.succ` (`Finset.prod_filter`, `Fin.prod_univ_succ`).

Reused (exact names): Mathlib `Fin.consEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`,
`Fin.prod_univ_succ`, `Fin.cons_zero`, `Fin.cons_succ`,
`Fin.snoc_castSucc`, `Fin.snoc_last`, `Fin.succ_last`, `Fin.succ_castSucc`, `Fin.lastCases`,
`finRotate_last`, `coe_finRotate_of_ne_last`, `Function.update_self`, `Function.update_of_ne`,
`Pi.single_eq_same`, `Pi.single_eq_of_ne`, `Finset.sum_eq_single`, `Finset.prod_filter`,
`Finset.mul_sum`; the `consEquiv`/`sum_prod_type` split and the rotation lemma pattern of
`sngenN_cycMass_bwd.lean` (`cycMass_bwd_sum_split`, `cycMass_bwd_rot`, private there, re-derived
here).  No new definitions; the proof is complete and uses only the standard axioms.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Splitting a labelling of `Fin (m+2)` as `cons x ℓ′`. -/
private lemma cycFix_bwd_sum_split {m : ℕ} (F : (Fin (m + 2) → Λ) → ℝ) :
    ∑ ℓ : Fin (m + 2) → Λ, F ℓ =
      ∑ x : Λ, ∑ ℓ' : Fin (m + 1) → Λ, F (Fin.cons x ℓ' : Fin (m + 2) → Λ) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The arrow out of `0` goes to `1 = succ 0`. -/
private lemma cycFix_bwd_rot_zero {m : ℕ} (x : Λ) (ℓ' : Fin (m + 1) → Λ) :
    (Fin.cons x ℓ' : Fin (m + 2) → Λ) (finRotate (m + 2) 0) = ℓ' 0 := by
  have h : finRotate (m + 2) 0 = (0 : Fin (m + 1)).succ := by
    have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    ext
    rw [coe_finRotate_of_ne_last hne]
    simp
  rw [h, Fin.cons_succ]

/-- The target of the arrow out of `i + 1`: `(cons x ℓ′)(finRotate (i+1)) = (snoc ℓ′ x)(i+1)`. -/
private lemma cycFix_bwd_rot_succ {m : ℕ} (x : Λ) (ℓ' : Fin (m + 1) → Λ) (i : Fin (m + 1)) :
    (Fin.cons x ℓ' : Fin (m + 2) → Λ) (finRotate (m + 2) i.succ) =
      (Fin.snoc ℓ' x : Fin (m + 2) → Λ) i.succ := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, finRotate_last, Fin.snoc_last, Fin.cons_zero]
  | cast j =>
    have h : finRotate (m + 2) j.castSucc.succ = j.succ.succ := by
      have hne : (j.castSucc.succ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      ext
      rw [coe_finRotate_of_ne_last hne]
      simp
    rw [h, Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The pinned cyclic total equals `Σ_{ℓ′} A_0(ℓR, ℓ′_0) · (backward chain ending at ℓR)`. -/
private lemma cycFix_bwd_eq {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (ℓR : Λ) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A =
      ∑ ℓ' : Fin (m + 1) → Λ, A 0 ℓR (ℓ' 0) *
        ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
          A i.succ (ℓ' i) ((Fin.snoc ℓ' ℓR : Fin (m + 2) → Λ) i.succ) := by
  unfold cycMass
  rw [cycFix_bwd_sum_split]
  -- the general term at `cons x ℓ′`
  have hterm : ∀ (x : Λ) (ℓ' : Fin (m + 1) → Λ),
      ∏ k, Function.update μ 0 (Pi.single ℓR 1) k ((Fin.cons x ℓ' : Fin (m + 2) → Λ) k) *
          A k ((Fin.cons x ℓ' : Fin (m + 2) → Λ) k)
            ((Fin.cons x ℓ' : Fin (m + 2) → Λ) (finRotate (m + 2) k)) =
        (Pi.single ℓR 1 : Λ → ℝ) x * A 0 x (ℓ' 0) *
          ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
            A i.succ (ℓ' i) ((Fin.snoc ℓ' x : Fin (m + 2) → Λ) i.succ) := by
    intro x ℓ'
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.update_self, cycFix_bwd_rot_zero,
      cycFix_bwd_rot_succ, Function.update_of_ne (Fin.succ_ne_zero _)]
  simp only [hterm]
  rw [sum_eq_single ℓR]
  · refine sum_congr rfl fun ℓ' _ => ?_
    rw [Pi.single_eq_same, one_mul]
  · intro x _ hx
    refine sum_eq_zero fun ℓ' _ => ?_
    rw [Pi.single_eq_of_ne hx, zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ ℓR) h

/-- **ADL-FIX-BWD** (v1; geometry (G6) "Repeat in reverse order prescribing inputs"; for a scalar
cycle "drop the outgoing test at R and sum by (G4)"): with the label of `R = 0` held fixed at
`ℓR`, a bound `s′` on the arrow `0 → 1` at `ℓR` and forward bounds `a_k` on the arrows
`1 ≤ k ≤ m+1`, `F(ℓR) ≤ s′ · ∏_{1≤k≤m+1} a_k`.
The conclusion and the binders before `H_chain_bwd_le` are verbatim the frozen statement
`CritFPTAS.SCGen.cycFix_bwd`; the hypothesis `H_chain_bwd_le` is verbatim the frozen statement
`CritFPTAS.SCGen.chain_bwd_le`. -/
theorem cycFix_bwd_proof {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s' : ℝ}
    (a : Fin (m + 2) → ℝ)
    (ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → ∀ ℓ', ∑ ℓ, μ k ℓ * A k ℓ ℓ' ≤ a k)
    (hs' : ∀ k : Fin (m + 2), (k : ℕ) = 0 → ∀ ℓ', A k ℓR ℓ' ≤ s')
    (H_chain_bwd_le : ∀ {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ) (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a
      k), ∑ ℓ : Fin n → Λ, ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ
      k)) ≤ ∏ k, a k) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      s' * ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)), a k := by
  -- nonnegativity of `s′`
  have hs'0 : 0 ≤ s' := (hA 0 ℓR ℓR).trans (hs' 0 rfl ℓR)
  -- the forward bounds on the arrows out of `1, …, m+1`
  have ha' : ∀ (i : Fin (m + 1)) ℓ', ∑ ℓ, μ i.succ ℓ * A i.succ ℓ ℓ' ≤ a i.succ :=
    fun i ℓ' => ha _ (by simp) ℓ'
  -- the filtered product is the product over `succ`
  have hprod : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)), a k =
      ∏ i : Fin (m + 1), a i.succ := by
    rw [prod_filter, Fin.prod_univ_succ]
    have h1 : ∀ i : Fin (m + 1), 1 ≤ ((i.succ : Fin (m + 2)) : ℕ) := fun i => by simp
    simp only [h1, if_true, Fin.val_zero]
    simp
  -- the backward chain over `1, …, m+1` ending at `ℓR`
  have hchain : ∑ ℓ' : Fin (m + 1) → Λ, ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
      A i.succ (ℓ' i) ((Fin.snoc ℓ' ℓR : Fin (m + 2) → Λ) i.succ) ≤
        ∏ i : Fin (m + 1), a i.succ :=
    H_chain_bwd_le ℓR (fun i => A i.succ) (fun i => μ i.succ)
      (fun _ _ _ => hA _ _ _) (fun _ _ => hμ _ _) (fun i => a i.succ) ha'
  rw [cycFix_bwd_eq, hprod]
  calc ∑ ℓ' : Fin (m + 1) → Λ, A 0 ℓR (ℓ' 0) *
        ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
          A i.succ (ℓ' i) ((Fin.snoc ℓ' ℓR : Fin (m + 2) → Λ) i.succ)
      ≤ ∑ ℓ' : Fin (m + 1) → Λ, s' *
        ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
          A i.succ (ℓ' i) ((Fin.snoc ℓ' ℓR : Fin (m + 2) → Λ) i.succ) := by
        refine sum_le_sum fun ℓ' _ => ?_
        exact mul_le_mul_of_nonneg_right (hs' 0 rfl _)
          (prod_nonneg fun i _ => mul_nonneg (hμ _ _) (hA _ _ _))
    _ = s' * ∑ ℓ' : Fin (m + 1) → Λ,
        ∏ i : Fin (m + 1), μ i.succ (ℓ' i) *
          A i.succ (ℓ' i) ((Fin.snoc ℓ' ℓR : Fin (m + 2) → Λ) i.succ) := by
        rw [mul_sum]
    _ ≤ s' * ∏ i : Fin (m + 1), a i.succ := mul_le_mul_of_nonneg_left hchain hs'0

/-- **ADL-FIX-BWD** under the node name (assembly convention of `reports/SCGEN-design.md` §12.2:
`sngenFinal` calls `N.cycFix_bwd μ A hμ hA ℓR a ha hs' (H_chain_bwd_le := chain_bwd_le)`).
Binders and conclusion verbatim the frozen `CritFPTAS.SCGen.cycFix_bwd`, plus `H_chain_bwd_le`
verbatim the frozen `CritFPTAS.SCGen.chain_bwd_le`. -/
theorem cycFix_bwd {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s' : ℝ}
    (a : Fin (m + 2) → ℝ)
    (ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → ∀ ℓ', ∑ ℓ, μ k ℓ * A k ℓ ℓ' ≤ a k)
    (hs' : ∀ k : Fin (m + 2), (k : ℕ) = 0 → ∀ ℓ', A k ℓR ℓ' ≤ s')
    (H_chain_bwd_le : ∀ {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ) (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a
      k), ∑ ℓ : Fin n → Λ, ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ
      k)) ≤ ∏ k, a k) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      s' * ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)), a k :=
  cycFix_bwd_proof μ A hμ hA ℓR a ha hs' H_chain_bwd_le

end CritFPTAS.SCGen.N

end
