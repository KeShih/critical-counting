import CritFPTAS.SCGenADLDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# SCGEN node `cycMass_fwd` (ADL-CYC-FWD, merge M-16)

Obligation `sngen`, generic shared node **ADL** (`reports/SCGEN-design.md` §10 item 5, §12.3).
Frozen statement: `SCGenADL.lean` (template, never imported), theorem `cycMass_fwd`.

## Source (quoted)

* `proof/geometry.md` §3 (G5)/(G6) proof: "For a determinant cycle, go around the cycle from R,
  prescribing the output at every next vertex, omitting just the final match. … For the L¹ estimate
  retain one genuine pair for (G3) and sum all other labels at bounded cost."
* Template docstring: "**ADL-CYC-FWD** … with the retained arrow `m+1 → 0` (pair bound `P`),
  backward bounds `b_k` on the arrows `k < m` and a sup bound `s` on arrow `m`,
  `cycMass ≤ P (∏_{k<m} b_k) s`."

## Proof

Split a labeling `ℓ : Fin (m+2) → Λ` as `Fin.snoc (Fin.cons x ℓ') y` (`x = ℓ₀`, the middle labels
`ℓ' : Fin m → Λ` of the vertices `1..m`, `y = ℓ_{m+1}`), by `Fin.snocEquiv` and `Fin.consEquiv`
(`Equiv.sum_comp`, `Fintype.sum_prod_type`).  The cyclic product is then
`μ₀(x) · chain(x, ℓ') · A_m(ℓ_m, y) · μ_{m+1}(y) A_{m+1}(y, x)` (`Fin.prod_univ_castSucc` twice,
`Fin.prod_univ_succ` for the shift of the vertex measures, `coe_finRotate_of_ne_last`,
`finRotate_last`).  Bound `A_m ≤ s` (`hs`), the chain sum over `ℓ'` by the assumed node
`chain_fwd_le` (`x := ℓ₀`, `B i := A i.castSucc.castSucc`, `ν i := μ i.succ.castSucc`,
`b' i := b i.castSucc.castSucc`), and the remaining `(y, x)` double sum by `hP`.  For `m = 0` the
chain is empty (product `1`).  Nonnegativity of `s` and `∏ b'` uses `[Nonempty Λ]`.

Reused (Mathlib): `Fin.snocEquiv`, `Fin.consEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`,
`Fin.prod_univ_castSucc`, `Fin.prod_univ_succ`, `Fin.snoc_castSucc`, `Fin.snoc_last`,
`Fin.cons_zero`, `Fin.cons_succ`, `coe_finRotate_of_ne_last`, `finRotate_last`,
`Finset.prod_mul_distrib`, `Finset.prod_filter`.  Assumed (may_assume): `chain_fwd_le` (frozen,
`SCGenADL.lean`), as the explicit hypothesis `H_chain_fwd_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGen.N

open Finset

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- `finRotate` on an inner vertex `i < m` of the chain is the successor. -/
private lemma cycMass_fwd_rot {m : ℕ} (i : Fin m) :
    finRotate (m + 2) i.castSucc.castSucc = i.succ.castSucc := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last _).ne]
  simp

/-- `finRotate` on the vertex `m` is the last vertex `m+1`. -/
private lemma cycMass_fwd_rot_last {m : ℕ} :
    finRotate (m + 2) (Fin.last m).castSucc = Fin.last (m + 1) := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last _).ne]
  simp

/-- Shift of the vertex measures along the chain `0, 1, …, m`:
`(∏_{i<m} μ_i(ℓ_i)) · μ_m(ℓ_m) = μ_0(x) · ∏_{i<m} μ_{i+1}(ℓ_{i+1})`. -/
private lemma cycMass_fwd_shift {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (x : Λ) (ℓ' : Fin m → Λ) :
    (∏ i : Fin m, μ i.castSucc.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc)) *
        μ (Fin.last m).castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) (Fin.last m)) =
      μ 0 x * ∏ i : Fin m, μ i.succ.castSucc (ℓ' i) := by
  have h1 := Fin.prod_univ_castSucc
    (fun j : Fin (m + 1) => μ j.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) j))
  have h2 := Fin.prod_univ_succ
    (fun j : Fin (m + 1) => μ j.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) j))
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero] at h1 h2
  rw [← h1, h2]

/-- The cyclic product at `ℓ = snoc (cons x ℓ') y` factors as
`μ₀(x) · chain(x, ℓ') · A_m(ℓ_m, y) · μ_{m+1}(y) A_{m+1}(y, x)`. -/
private lemma cycMass_fwd_term {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (x y : Λ) (ℓ' : Fin m → Λ) :
    ∏ k, μ k ((Fin.snoc (Fin.cons x ℓ' : Fin (m + 1) → Λ) y : Fin (m + 2) → Λ) k) *
        A k ((Fin.snoc (Fin.cons x ℓ' : Fin (m + 1) → Λ) y : Fin (m + 2) → Λ) k)
          ((Fin.snoc (Fin.cons x ℓ' : Fin (m + 1) → Λ) y : Fin (m + 2) → Λ)
            (finRotate (m + 2) k)) =
      (μ 0 x * ∏ i : Fin m, A i.castSucc.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc)
          (ℓ' i) * μ i.succ.castSucc (ℓ' i)) *
        A (Fin.last m).castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) (Fin.last m)) y *
        (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) := by
  have h0 : (Fin.snoc (Fin.cons x ℓ' : Fin (m + 1) → Λ) y : Fin (m + 2) → Λ) 0 = x := by
    have e : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [e, Fin.snoc_castSucc, Fin.cons_zero]
  have hsh := cycMass_fwd_shift μ x ℓ'
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [cycMass_fwd_rot, cycMass_fwd_rot_last, finRotate_last, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.cons_succ, h0]
  rw [prod_mul_distrib, prod_mul_distrib]
  linear_combination
    (∏ i : Fin m, A i.castSucc.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc) (ℓ' i)) *
      A (Fin.last m).castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) (Fin.last m)) y *
      (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) * hsh

/-- Reindexing a sum over `Fin (m+2) → Λ` by `(y, x, ℓ') ↦ snoc (cons x ℓ') y`. -/
private lemma cycMass_fwd_sum {m : ℕ} (F : (Fin (m + 2) → Λ) → ℝ) :
    ∑ ℓ, F ℓ = ∑ y : Λ, ∑ x : Λ, ∑ ℓ' : Fin m → Λ,
      F (Fin.snoc (Fin.cons x ℓ' : Fin (m + 1) → Λ) y : Fin (m + 2) → Λ) := by
  rw [← (Fin.snocEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **ADL-CYC-FWD** "go around the cycle from R, prescribing the output at every next vertex,
omitting just the final match … retain one genuine pair": with the retained arrow `m+1 → 0`
(pair bound `P`), backward bounds `b_k` on the arrows `k < m` and a sup bound `s` on arrow `m`,
`cycMass ≤ P (∏_{k<m} b_k) s`. -/
theorem cycMass_fwd {m : ℕ} [Nonempty Λ] (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') {P s : ℝ} (b : Fin (m + 2) → ℝ)
    (hP : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 →
      ∑ ℓ, ∑ ℓ', μ k ℓ * A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ P)
    (hb : ∀ k : Fin (m + 2), (k : ℕ) < m →
      ∀ ℓ, ∑ ℓ', A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ b k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = m → ∀ ℓ ℓ', A k ℓ ℓ' ≤ s)
    (H_chain_fwd_le : ∀ {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ) (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b
      k), ∑ ℓ : Fin n → Λ, ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k
      (ℓ k) ≤ ∏ k, b k) :
    cycMass μ A ≤ P * (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) < m), b k) * s := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty Λ›
  -- the sup bound on arrow `m`
  have hs' : ∀ ℓ ℓ', A (Fin.last m).castSucc ℓ ℓ' ≤ s := fun ℓ ℓ' => hs _ (by simp) ℓ ℓ'
  have hs0 : 0 ≤ s := le_trans (hA _ ℓ₀ ℓ₀) (hs' ℓ₀ ℓ₀)
  -- the retained pair `m+1 → 0`
  have hP' : ∑ y, ∑ x, μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x * μ 0 x ≤ P := by
    have h := hP (Fin.last (m + 1)) (by simp)
    simpa only [finRotate_last] using h
  -- the middle chain `0 → 1 → ⋯ → m`
  have hb' : ∀ (i : Fin m) (ℓ : Λ), ∑ ℓ', A i.castSucc.castSucc ℓ ℓ' * μ i.succ.castSucc ℓ' ≤
      b i.castSucc.castSucc := by
    intro i ℓ
    have h := hb i.castSucc.castSucc (by simp) ℓ
    rwa [cycMass_fwd_rot] at h
  have hchain : ∀ x : Λ, ∑ ℓ' : Fin m → Λ, ∏ i : Fin m,
      A i.castSucc.castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc) (ℓ' i) *
        μ i.succ.castSucc (ℓ' i) ≤ ∏ i : Fin m, b i.castSucc.castSucc := fun x =>
    H_chain_fwd_le x (fun i => A i.castSucc.castSucc) (fun i => μ i.succ.castSucc)
      (fun i => hA _) (fun i => hμ _) (fun i => b i.castSucc.castSucc) hb'
  have hC0 : 0 ≤ ∏ i : Fin m, b i.castSucc.castSucc :=
    le_trans (sum_nonneg fun ℓ' _ => prod_nonneg fun i _ => mul_nonneg (hA _ _ _) (hμ _ _))
      (hchain ℓ₀)
  -- the filtered product is the chain product
  have hfilt : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) < m), b k =
      ∏ i : Fin m, b i.castSucc.castSucc := by
    rw [prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp
  set Cb := ∏ i : Fin m, b i.castSucc.castSucc with hCb
  calc cycMass μ A
      = ∑ y : Λ, ∑ x : Λ, ∑ ℓ' : Fin m → Λ,
          (μ 0 x * ∏ i : Fin m, A i.castSucc.castSucc
              ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc) (ℓ' i) * μ i.succ.castSucc (ℓ' i)) *
            A (Fin.last m).castSucc ((Fin.cons x ℓ' : Fin (m + 1) → Λ) (Fin.last m)) y *
            (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) := by
        unfold cycMass
        rw [cycMass_fwd_sum]
        simp only [cycMass_fwd_term]
    _ ≤ ∑ y : Λ, ∑ x : Λ, ∑ ℓ' : Fin m → Λ,
          (μ 0 x * ∏ i : Fin m, A i.castSucc.castSucc
              ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc) (ℓ' i) * μ i.succ.castSucc (ℓ' i)) *
            s * (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x) := by
        refine sum_le_sum fun y _ => sum_le_sum fun x _ => sum_le_sum fun ℓ' _ => ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs' _ _) ?_)
          (mul_nonneg (hμ _ _) (hA _ _ _))
        exact mul_nonneg (hμ _ _) (prod_nonneg fun i _ => mul_nonneg (hA _ _ _) (hμ _ _))
    _ = ∑ y : Λ, ∑ x : Λ,
          (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x * μ 0 x * s) *
            ∑ ℓ' : Fin m → Λ, ∏ i : Fin m, A i.castSucc.castSucc
              ((Fin.cons x ℓ' : Fin (m + 1) → Λ) i.castSucc) (ℓ' i) * μ i.succ.castSucc (ℓ' i) := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun ℓ' _ => by ring
    _ ≤ ∑ y : Λ, ∑ x : Λ, (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x * μ 0 x * s) * Cb := by
        refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (hchain x)
          (mul_nonneg (mul_nonneg (mul_nonneg (hμ _ _) (hA _ _ _)) (hμ _ _)) hs0)
    _ = (s * Cb) * ∑ y : Λ, ∑ x : Λ, μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x * μ 0 x := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ (s * Cb) * P := mul_le_mul_of_nonneg_left hP' (mul_nonneg hs0 hC0)
    _ = P * (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) < m), b k) * s := by
        rw [hfilt]; ring

/-- Alias requested by the round-1 task text (`cycMass_fwd_proof`): the same statement as
`cycMass_fwd` (frozen binders and conclusion verbatim, plus `H_chain_fwd_le`). -/
theorem cycMass_fwd_proof {m : ℕ} [Nonempty Λ] (μ : Fin (m + 2) → Λ → ℝ)
    (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') {P s : ℝ} (b : Fin (m + 2) → ℝ)
    (hP : ∀ k : Fin (m + 2), (k : ℕ) = m + 1 →
      ∑ ℓ, ∑ ℓ', μ k ℓ * A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ P)
    (hb : ∀ k : Fin (m + 2), (k : ℕ) < m →
      ∀ ℓ, ∑ ℓ', A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ b k)
    (hs : ∀ k : Fin (m + 2), (k : ℕ) = m → ∀ ℓ ℓ', A k ℓ ℓ' ≤ s)
    (H_chain_fwd_le : ∀ {n : ℕ} (x : Λ) (B : Fin n → Λ → Λ → ℝ) (ν : Fin n → Λ → ℝ) (hB : ∀ k ℓ ℓ',
      0 ≤ B k ℓ ℓ') (hν : ∀ k ℓ, 0 ≤ ν k ℓ) (b : Fin n → ℝ) (hb : ∀ k ℓ, ∑ ℓ', B k ℓ ℓ' * ν k ℓ' ≤ b
      k), ∑ ℓ : Fin n → Λ, ∏ k, B k ((Fin.cons x ℓ : Fin (n + 1) → Λ) (Fin.castSucc k)) (ℓ k) * ν k
      (ℓ k) ≤ ∏ k, b k) :
    cycMass μ A ≤ P * (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) < m), b k) * s :=
  cycMass_fwd μ A hμ hA b hP hb hs H_chain_fwd_le

end CritFPTAS.SCGen.N
