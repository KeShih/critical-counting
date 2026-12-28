import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCGEN node `cycMass_bwd` (obligation `sngen`, ADL = merge M-16)

Proof of the frozen statement `CritFPTAS.SCGen.cycMass_bwd` (template `SCGenADL.lean:131`, v1)
from the frozen statement `chain_bwd_le` (template `SCGenADL.lean:98`), which is taken as the
explicit hypothesis `H_chain_bwd_le` (the `may_assume` entry of the plan,
`reports/SCGEN-design.md` §12.3).

Source sentence (`proof/geometry.md` §3 (G5)/(G6) proof): "For a determinant cycle, go around the
cycle from R, prescribing the output at every next vertex, omitting just the final match. Repeat
in reverse order prescribing inputs. … For the L¹ estimate retain one genuine pair for (G3) and sum
all other labels at bounded cost."  Template docstring: **ADL-CYC-BWD** "Repeat in reverse order
prescribing inputs": forward bounds `a_k` on the arrows `1 ≤ k ≤ m` and a sup bound `s′` on arrow
`0` give `cycMass ≤ P s′ ∏_{1≤k≤m} a_k`.

Proof. Write a labelling of the cycle `0 → 1 → ⋯ → m+1 → 0` as `ℓ = cons x (snoc mid y)` with
`x = ℓ_0`, `mid = (ℓ_1, …, ℓ_m)`, `y = ℓ_{m+1}` (`Fin.consEquiv`, `Fin.snocEquiv`). The cyclic
product splits (`Fin.prod_univ_succ`, `Fin.prod_univ_castSucc`, `finRotate_last`) as
`[μ_0(x) A_0(x, ℓ_1)] · [chain over 1..m ending at y] · [μ_{m+1}(y) A_{m+1}(y, x)]`.
Bound `A_0 ≤ s′` (`hs`), the chain by `H_chain_bwd_le` at `y` (`ν i = μ (i+1)`, `B i = A (i+1)`,
bounds `a (i+1)`), and the retained pair `Σ_{y,x} μ_{m+1}(y) A_{m+1}(y,x) μ_0(x) ≤ P` (`hP`).

Reused (exact names): Mathlib `Fin.consEquiv`, `Fin.snocEquiv`, `Equiv.sum_comp`,
`Fintype.sum_prod_type`, `Fin.prod_univ_succ`, `Fin.prod_univ_castSucc`, `Fin.cons_zero`,
`Fin.cons_succ`, `Fin.snoc_castSucc`, `Fin.snoc_last`, `Fin.succ_last`, `finRotate_last`,
`coe_finRotate_of_ne_last`, `Finset.prod_filter`; the `consEquiv`/`sum_prod_type` pattern of
`CritFPTAS.AHHit` (line 452) and `CritFPTAS.IntegT14` (line 104).  No new definitions; the proof
is complete (no `sorry`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Splitting a labelling of `Fin (m+2)` as `cons x (snoc mid y)`. -/
private lemma cycMass_bwd_sum_split {m : ℕ} (F : (Fin (m + 2) → Λ) → ℝ) :
    ∑ ℓ : Fin (m + 2) → Λ, F ℓ =
      ∑ x : Λ, ∑ y : Λ, ∑ mid : Fin m → Λ,
        F (Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ)) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The arrow out of vertex `i + 1` (`1 ≤ i + 1 ≤ m`) goes to `i + 2`. -/
private lemma cycMass_bwd_rot {m : ℕ} (i : Fin m) :
    finRotate (m + 2) i.castSucc.succ = i.succ.succ := by
  have h : (i.castSucc.succ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  ext
  rw [coe_finRotate_of_ne_last h]
  simp

/-- The cyclic product at `ℓ = cons x (snoc mid y)`. -/
private lemma cycMass_bwd_term {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (x y : Λ) (mid : Fin m → Λ) :
    ∏ k, μ k ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k) *
        A k ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k)
          ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ)
            (finRotate (m + 2) k)) =
      (μ 0 x * A 0 x ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ)
          (finRotate (m + 2) 0))) *
        (∏ i : Fin m, μ i.castSucc.succ (mid i) *
          A i.castSucc.succ (mid i) ((Fin.snoc mid y : Fin (m + 1) → Λ) i.succ)) *
        (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, cycMass_bwd_rot]
  simp only [Fin.succ_last, Nat.succ_eq_add_one, finRotate_last, Fin.cons_zero]
  ring

/-- **ADL-CYC-BWD** "Repeat in reverse order prescribing inputs": forward bounds `a_k` on the
arrows `1 ≤ k ≤ m` and a sup bound `s′` on arrow `0` give `cycMass ≤ P s′ ∏_{1≤k≤m} a_k`.
The conclusion and the binders before `H_chain_bwd_le` are verbatim the frozen statement
`CritFPTAS.SCGen.cycMass_bwd`; the hypothesis `H_chain_bwd_le` is verbatim the frozen statement
`CritFPTAS.SCGen.chain_bwd_le`. -/
theorem cycMass_bwd_proof {m : ℕ} [Nonempty Λ] (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') {P s' : ℝ} (a : Fin (m + 2) → ℝ)
    (hP : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 →
      ∑ ℓ, ∑ ℓ', μ k ℓ * A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ P)
    (ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m → ∀ ℓ', ∑ ℓ, μ k ℓ * A k ℓ ℓ' ≤ a k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = 0 → ∀ ℓ ℓ', A k ℓ ℓ' ≤ s')
    (H_chain_bwd_le : ∀ {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ) (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a
      k), ∑ ℓ : Fin n → Λ, ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ
      k)) ≤ ∏ k, a k) :
    cycMass μ A ≤
      P * s' * ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), a k := by
  obtain ⟨l0⟩ := ‹Nonempty Λ›
  -- nonnegativity of the bounds
  have hs'0 : 0 ≤ s' := (hA 0 l0 l0).trans (hs 0 rfl l0 l0)
  have ha' : ∀ (i : Fin m) ℓ', ∑ ℓ, μ i.castSucc.succ ℓ * A i.castSucc.succ ℓ ℓ' ≤
      a i.castSucc.succ := fun i ℓ' =>
    ha _ (by simp) (by simp) ℓ'
  have ha'0 : 0 ≤ ∏ i : Fin m, a i.castSucc.succ := prod_nonneg fun i _ =>
    (sum_nonneg fun ℓ _ => mul_nonneg (hμ _ _) (hA _ _ _)).trans (ha' i l0)
  -- the filtered product is the product over the middle vertices
  have hprod : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), a k =
      ∏ i : Fin m, a i.castSucc.succ := by
    rw [prod_filter, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h1 : ∀ i : Fin m, (1 ≤ ((i.castSucc.succ : Fin (m + 2)) : ℕ) ∧
        ((i.castSucc.succ : Fin (m + 2)) : ℕ) ≤ m) := fun i => by
      simp
    simp only [h1, and_self, if_true, Fin.succ_last, Fin.val_last, Fin.val_zero]
    simp
  -- the middle chain, ending at `y`
  have hchain : ∀ y : Λ, ∑ mid : Fin m → Λ, ∏ i : Fin m, μ i.castSucc.succ (mid i) *
      A i.castSucc.succ (mid i) ((Fin.snoc mid y : Fin (m + 1) → Λ) i.succ) ≤
        ∏ i : Fin m, a i.castSucc.succ := fun y =>
    H_chain_bwd_le y (fun i => A i.castSucc.succ) (fun i => μ i.castSucc.succ)
      (fun _ _ _ => hA _ _ _) (fun _ _ => hμ _ _) (fun i => a i.castSucc.succ) ha'
  have hchain0 : ∀ (y : Λ) (mid : Fin m → Λ), 0 ≤ ∏ i : Fin m, μ i.castSucc.succ (mid i) *
      A i.castSucc.succ (mid i) ((Fin.snoc mid y : Fin (m + 1) → Λ) i.succ) := fun y mid =>
    prod_nonneg fun i _ => mul_nonneg (hμ _ _) (hA _ _ _)
  -- the retained pair `m+1 → 0`
  have hPL := hP (Fin.last (m + 1)) (by simp)
  rw [finRotate_last] at hPL
  rw [hprod]
  unfold cycMass
  rw [cycMass_bwd_sum_split]
  calc ∑ x : Λ, ∑ y : Λ, ∑ mid : Fin m → Λ,
        ∏ k, μ k ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k) *
          A k ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k)
            ((Fin.cons x (Fin.snoc mid y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ)
              (finRotate (m + 2) k))
      ≤ ∑ x : Λ, ∑ y : Λ, ∑ mid : Fin m → Λ,
          (μ 0 x * s') * (∏ i : Fin m, μ i.castSucc.succ (mid i) *
            A i.castSucc.succ (mid i) ((Fin.snoc mid y : Fin (m + 1) → Λ) i.succ)) *
          (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun mid _ => ?_
        rw [cycMass_bwd_term]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs 0 rfl _ _) (hμ _ _)) (hchain0 y mid))
          (mul_nonneg (hμ _ _) (hA _ _ _))
    _ = ∑ x : Λ, ∑ y : Λ, (μ 0 x * s') * (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) *
          ∑ mid : Fin m → Λ, ∏ i : Fin m, μ i.castSucc.succ (mid i) *
            A i.castSucc.succ (mid i) ((Fin.snoc mid y : Fin (m + 1) → Λ) i.succ) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun mid _ => ?_
        ring
    _ ≤ ∑ x : Λ, ∑ y : Λ, (μ 0 x * s') * (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) *
          ∏ i : Fin m, a i.castSucc.succ := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hchain y)
          (mul_nonneg (mul_nonneg (hμ _ _) hs'0) (mul_nonneg (hμ _ _) (hA _ _ _)))
    _ = (∑ y : Λ, ∑ x : Λ, μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x * μ 0 x) *
          (s' * ∏ i : Fin m, a i.castSucc.succ) := by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        ring
    _ ≤ P * (s' * ∏ i : Fin m, a i.castSucc.succ) :=
        mul_le_mul_of_nonneg_right hPL (mul_nonneg hs'0 ha'0)
    _ = P * s' * ∏ i : Fin m, a i.castSucc.succ := by ring

/-- **ADL-CYC-BWD** under the node name (assembly convention of `reports/SCGEN-design.md` §12.2:
`sngenFinal` calls `N.cycMass_bwd μ A hμ hA a hP ha hs (H_chain_bwd_le := chain_bwd_le)`).
Binders and conclusion verbatim the frozen `CritFPTAS.SCGen.cycMass_bwd`, plus `H_chain_bwd_le`
verbatim the frozen `CritFPTAS.SCGen.chain_bwd_le`. -/
theorem cycMass_bwd {m : ℕ} [Nonempty Λ] (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') {P s' : ℝ} (a : Fin (m + 2) → ℝ)
    (hP : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 →
      ∑ ℓ, ∑ ℓ', μ k ℓ * A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ P)
    (ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m → ∀ ℓ', ∑ ℓ, μ k ℓ * A k ℓ ℓ' ≤ a k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = 0 → ∀ ℓ ℓ', A k ℓ ℓ' ≤ s')
    (H_chain_bwd_le : ∀ {n : ℕ} (y : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (a : Fin n → ℝ) (ha : ∀ k ℓ', ∑ ℓ, ν k ℓ * B k ℓ ℓ' ≤ a
      k), ∑ ℓ : Fin n → Λ, ∏ k, ν k (ℓ k) * B k (ℓ k) ((Fin.snoc ℓ y : Fin (n + 1) → Λ) (Fin.succ
      k)) ≤ ∏ k, a k) :
    cycMass μ A ≤
      P * s' * ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), a k :=
  cycMass_bwd_proof μ A hμ hA a hP ha hs H_chain_bwd_le

end CritFPTAS.SCGen.N

end
