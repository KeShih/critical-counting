import CritFPTAS.SCHeatDefs
import CritFPTAS.SCHeatN_psh_angTree

/-!
# SC-HEAT node `c5_alpha` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11 plan, row `c5_alpha`).
This file proves the frozen statement `CritFPTAS.SCHeat.c5_alpha` of `SCHeatNodes.lean` (restated
verbatim below as `CritFPTAS.SCHeat.N.c5_alpha`, and under the workflow name
`CritFPTAS.SCHeat.c5_alpha_proof`). Its `may_assume` list is empty, so there are no hypotheses
beyond the frozen ones. It does **not** import `SCHeatNodes`. Sorry-free.

## Proof

The (C5) row inequality over an arbitrary finite alphabet `α` is `SCAng.c5_global_b` (on `Fin d`)
at thermal time `t = 0`, after moving the live slots into `Fin d`:

* **Padding** (`c5_alpha_pad`). The support `T = {i | p i ≠ 0}` has at most `d` elements; the map
  `T → Fin d`, `x ↦ Fin.castLE (T.equivFin x)`, is injective, and `p' = Function.extend _ p 0` is the
  zero-padded vector on `Fin d`. Every product `∏ G(p i)` with `G 0 = 1` and every sum `∑ G(p i)`
  with `G 0 = 0` is unchanged (`Finset.prod_subset`, `Finset.prod_coe_sort`,
  `Fintype.prod_of_injective`, and the additive versions); the entries of `p'` are `0` or entries
  of `p`, so they lie in `[0, p̄]`.
* **Parent occupancy.** `parOcc λ p = parOcc λ p'` (product with `G x = 1 − x`), and
  `parOcc λ p' = parentOcc λ p'` since `p' < 1` (`N.parentOcc_eq_parOcc`).
* **Row sum.** With `P = parOcc λ p`, `G x = (d √(P x))^b` has `G 0 = 0^b = 0` because `b ≠ 0`
  (`Real.zero_rpow`), so the α-row sum equals the `Fin d` row sum, which is
  `d · rowMean b (infW d λ 0 p')` (`infW d λ 0 = angW d λ` by `Real.exp_zero`, `neg_zero`).

Reused: `SCAng.c5_global_b`, `SCAng.rowMean`, `SCAng.infW`, `SCAng.angW`, `SCRP.parOcc`,
`CritFPTAS.parentOcc`, `N.parentOcc_eq_parOcc` (`SCHeatN_psh_angTree`); Mathlib
`Finset.equivFin`, `Fin.castLE_injective`, `Function.Injective.extend_apply`,
`Function.extend_apply'`, `Fintype.prod_of_injective`, `Fintype.sum_of_injective`,
`Finset.prod_subset`, `Finset.sum_subset`, `Finset.prod_coe_sort`, `Finset.sum_coe_sort`,
`Real.zero_rpow`, `Real.exp_zero`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP

/-- **Zero padding into `Fin d`.** A vector on a finite alphabet with at most `d` nonzero entries
has a zero-padded copy on `Fin d` with the same entries (up to zeros), the same products of
`G ∘ p` for `G 0 = 1` and the same sums of `G ∘ p` for `G 0 = 0`. -/
lemma c5_alpha_pad {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} (p : α → ℝ)
    (hcard : (univ.filter (fun i => p i ≠ 0)).card ≤ d) :
    ∃ p' : Fin d → ℝ, (∀ j, p' j = 0 ∨ ∃ i, p' j = p i) ∧
      (∀ G : ℝ → ℝ, G 0 = 1 → ∏ i, G (p i) = ∏ j, G (p' j)) ∧
      (∀ G : ℝ → ℝ, G 0 = 0 → ∑ i, G (p i) = ∑ j, G (p' j)) := by
  set T := univ.filter (fun i => p i ≠ 0) with hT
  let f : T → Fin d := fun x => Fin.castLE hcard (T.equivFin x)
  have hf : Function.Injective f := fun x y h =>
    T.equivFin.injective (Fin.castLE_injective hcard h)
  let g : T → ℝ := fun x => p x
  have hoff : ∀ i ∈ (univ : Finset α), i ∉ T → p i = 0 := fun i _ hi => by
    simpa [hT] using hi
  let z : Fin d → ℝ := 0
  have hext : ∀ x : T, Function.extend f g z (f x) = p x := fun x => hf.extend_apply g z x
  have hrng : ∀ j ∉ Set.range f, Function.extend f g z j = 0 := fun j hj =>
    Function.extend_apply' g z j hj
  refine ⟨Function.extend f g z, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hj
      exact Or.inr ⟨x, hext x⟩
    · exact Or.inl (hrng j hj)
  · intro G hG
    rw [← Finset.prod_subset (subset_univ T) (fun i hi hiT => by rw [hoff i hi hiT, hG]),
      ← Finset.prod_coe_sort T]
    exact Fintype.prod_of_injective f hf _ _ (fun j hj => by rw [hrng j hj, hG])
      (fun x => by rw [hext x])
  · intro G hG
    rw [← Finset.sum_subset (subset_univ T) (fun i hi hiT => by rw [hoff i hi hiT, hG]),
      ← Finset.sum_coe_sort T]
    exact Fintype.sum_of_injective f hf _ _ (fun j hj => by rw [hrng j hj, hG])
      (fun x => by rw [hext x])

/-- **(C5) on rows over a general alphabet** (node `c5_alpha`; verbatim restatement of the frozen
statement). -/
theorem c5_alpha {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
        ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          (univ.filter (fun i => p i ≠ 0)).card ≤ d →
            (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1 := by
  obtain ⟨s, hs, h⟩ := c5_global_b hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs α _ _ lam hl0 hl p h0 hpb hcard => ?_⟩
  obtain ⟨p', hp', hprod, hsum⟩ := c5_alpha_pad p hcard
  have h0' : ∀ j, 0 ≤ p' j := fun j => by
    rcases hp' j with hj | ⟨i, hj⟩
    · rw [hj]
    · rw [hj]; exact h0 i
  have hpb' : ∀ j, p' j ≤ pbar := fun j => by
    rcases hp' j with hj | ⟨i, hj⟩
    · rw [hj]; exact hp0
    · rw [hj]; exact hpb i
  have h1' : ∀ j, p' j < 1 := fun j => lt_of_le_of_lt (hpb' j) hp1
  have hP : parOcc lam p = parentOcc lam p' := by
    rw [parentOcc_eq_parOcc lam p' h1']
    unfold parOcc
    rw [hprod (fun x => 1 - x) (by norm_num)]
  have hrow := h b hb hbs lam 0 hl0 hl le_rfl p' h0' hpb'
  have hinf : ∀ j, infW d lam 0 p' j = (d : ℝ) * Real.sqrt (parOcc lam p * p' j) := fun j => by
    unfold infW angW
    rw [hP, mul_zero, Real.exp_zero, one_mul, neg_zero, Real.exp_zero, mul_one]
  have hb0 : b ≠ 0 := hb.ne'
  rw [hsum (fun x => ((d : ℝ) * Real.sqrt (parOcc lam p * x)) ^ b)
    (by simp only [mul_zero, Real.sqrt_zero]; exact Real.zero_rpow hb0)]
  unfold rowMean at hrow
  simpa only [hinf] using hrow

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(C5) on rows over a general alphabet** (node `c5_alpha`; workflow name). Verbatim the frozen
statement of `CritFPTAS.SCHeat.c5_alpha` (`SCHeatNodes.lean`); proof `N.c5_alpha`. -/
theorem c5_alpha_proof {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
        ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          (univ.filter (fun i => p i ≠ 0)).card ≤ d →
            (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1 :=
  N.c5_alpha hd hp0 hp1

end CritFPTAS.SCHeat
