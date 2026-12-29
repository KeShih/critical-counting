import CritFPTAS.SCAngTree
import CritFPTAS.SCAngC5T

/-!
# SC-ANG, part 4: hard-core row frames and descent trees (definitions and row lemmas)

**Version v2** (statement review of 2026-12-23, problem P1; v1 is kept in `frozen/snang-v0/`).
Every declaration of this module is fully proved; it holds only definitions, the row lemma for
descents and non-vacuity witnesses. The tree targets ANG-POWER / PSH for hard-core rows
(`angPower_hc_stopped`, `angPower_hc_max`, `psh_hc`, their descent corollaries `*_desc`, and the
common-exponent record `c5t_common`) are frozen in `SCAngNodes` (statements) and proved in the node
files `snangN_*.lean`, assembled in `snangFinal.lean`.

## Two frames

* **Row frame** `IsHCRows d p̄ lam t occ` (the v2 frame of the targets): at every node `γ` the
  parent activity is `lam γ · e^{-t γ}` with `0 ≤ lam γ ≤ λ_c`, `t γ ≥ 0`, and the child inputs
  `occ (γ ++ [i])` lie in `[0, p̄]` for a fixed `p̄ < 1`. There is **no recursion**: the edge weight
  `rowW d lam t occ γ i = e^{h t(γ)} d √(P_γ · occ (γ ++ [i]))` recomputes the parent occupancy
  `P_γ = parentOcc (lam γ e^{-t γ}) (occ ∘ child γ)` from the child inputs of its own row. This is
  the generality of the consumers: observations.md:76 ("Cap the parent activity at `λ_c e^{-t1_D}`
  in each factor, always using the same child inputs even in computing the capped parent"),
  exterior.tex Lemma `raised` ("arbitrary child inputs in the compact range `0 ≤ Y_i ≤ A₀+1`"),
  static.md:211 ("arbitrary child inputs on the common tree"), positive.md (tilted children),
  G3 check M1 ("any assignment").
* **Descent frame** `IsHCDescent d p̄ lam t occ` (v1, unchanged): the row frame plus the hard-core
  recursion `occ γ = parentOcc (lam γ e^{-t γ}) (occ ∘ child γ)` at every node. In a descent every
  occupancy is at most `λ_c/(1+λ_c)` (review probe `probe_hc_occ_le`), so the bound `p̄` is binding
  there only below `λ_c/(1+λ_c)`; the descent frame is a special case of the row frame
  (`IsHCDescent.toRows`, `hcW_eq_rowW`).

The root row of a descent (degree `d+1`) is not part of either frame: the consumer applies the
results to each of the `≤ d+1` subtrees below the root and pays the bounded root factor
("The first step and the change of its nominal normalization cost bounded factors", exterior.tex
Lemma `descend`), or uses the generic layer `SCAngTree` with a node-dependent `μ` and root factor
`K`. Random order rules go through the generic layer with the alphabet `Equiv.Perm (Fin d) × Fin d`
and node-dependent `μ`. Missing or unavailable slots are children of occupancy `0` (weight `0`).

Sources: as in `SCAngTree` and `SCAngC5T` (exterior.tex Lemma `descend`; clocks.md §2 (C5) and
"maximal moments by the first crossing bound"; G3 check M1 (PSH); observations.md:76).
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng

open CritFPTAS

/-- A **hard-core descent tree** over `Fin d` (noninitial rows): parent activity `lam γ · e^{-t γ}`
with `0 ≤ lam γ ≤ λ_c`, `t γ ≥ 0`; child occupancies in `[0, p̄]`; and every node's occupancy is
given by the hard-core recursion from its children. -/
structure IsHCDescent (d : ℕ) (pbar : ℝ) (lam t occ : List (Fin d) → ℝ) : Prop where
  lam_nonneg : ∀ γ, 0 ≤ lam γ
  lam_le : ∀ γ, lam γ ≤ lamc d
  t_nonneg : ∀ γ, 0 ≤ t γ
  child_nonneg : ∀ (γ : List (Fin d)) (i : Fin d), 0 ≤ occ (γ ++ [i])
  child_le : ∀ (γ : List (Fin d)) (i : Fin d), occ (γ ++ [i]) ≤ pbar
  recur : ∀ γ, occ γ = parentOcc (lam γ * Real.exp (-t γ)) (fun i => occ (γ ++ [i]))

/-- A **hard-core row frame** over `Fin d` (v2, statement review P1): at every node `γ`, parent
activity `lam γ · e^{-t γ}` with `0 ≤ lam γ ≤ λ_c`, `t γ ≥ 0`, and child inputs `occ (γ ++ [i])` in
`[0, p̄]`. No recursion is assumed (the parent occupancy of each row is recomputed from its own child
inputs in `rowW`); the value `occ []` is unused. -/
structure IsHCRows (d : ℕ) (pbar : ℝ) (lam t occ : List (Fin d) → ℝ) : Prop where
  lam_nonneg : ∀ γ, 0 ≤ lam γ
  lam_le : ∀ γ, lam γ ≤ lamc d
  t_nonneg : ∀ γ, 0 ≤ t γ
  child_nonneg : ∀ (γ : List (Fin d)) (i : Fin d), 0 ≤ occ (γ ++ [i])
  child_le : ∀ (γ : List (Fin d)) (i : Fin d), occ (γ ++ [i]) ≤ pbar

/-- The inflated angular edge weight `e^{h t(γ)} · d √(p_γ p_{γ i})` of a descent. -/
def hcW (d : ℕ) (t occ : List (Fin d) → ℝ) (γ : List (Fin d)) (i : Fin d) : ℝ :=
  Real.exp (scH d * t γ) * ((d : ℝ) * Real.sqrt (occ γ * occ (γ ++ [i])))

/-- The **row-frame edge weight** (v2): `e^{h t(γ)} · d √(P_γ · occ (γ ++ [i]))` with the parent
occupancy `P_γ = parentOcc (lam γ e^{-t γ}) (occ ∘ child γ)` recomputed from the child inputs of
row `γ` (observations.md:76: "always using the same child inputs even in computing the capped
parent"). -/
def rowW (d : ℕ) (lam t occ : List (Fin d) → ℝ) (γ : List (Fin d)) (i : Fin d) : ℝ :=
  infW d (lam γ) (t γ) (fun j => occ (γ ++ [j])) i

lemma hcW_nonneg (d : ℕ) (t occ : List (Fin d) → ℝ) (γ : List (Fin d)) (i : Fin d) :
    0 ≤ hcW d t occ γ i := by unfold hcW; positivity

lemma rowW_nonneg (d : ℕ) (lam t occ : List (Fin d) → ℝ) (γ : List (Fin d)) (i : Fin d) :
    0 ≤ rowW d lam t occ γ i := infW_nonneg _ _ _ _ _

lemma hcW_eq {d : ℕ} {pbar : ℝ} {lam t occ : List (Fin d) → ℝ}
    (h : IsHCDescent d pbar lam t occ) (γ : List (Fin d)) (i : Fin d) :
    hcW d t occ γ i = infW d (lam γ) (t γ) (fun j => occ (γ ++ [j])) i := by
  unfold hcW infW angW
  rw [← h.recur γ]

/-- A descent tree is a row frame. -/
lemma IsHCDescent.toRows {d : ℕ} {pbar : ℝ} {lam t occ : List (Fin d) → ℝ}
    (h : IsHCDescent d pbar lam t occ) : IsHCRows d pbar lam t occ :=
  ⟨h.lam_nonneg, h.lam_le, h.t_nonneg, h.child_nonneg, h.child_le⟩

/-- On a descent tree the descent weight is the row-frame weight. -/
lemma hcW_eq_rowW {d : ℕ} {pbar : ℝ} {lam t occ : List (Fin d) → ℝ}
    (h : IsHCDescent d pbar lam t occ) : hcW d t occ = rowW d lam t occ := by
  funext γ i
  exact hcW_eq h γ i

/-- **The (C5) row condition on a descent tree**, one global exponent: there is `s > 0` such that
for every `b ∈ (0, 2+2s]`, every descent and every node, `∑ᵢ d⁻¹ (w_γ i)^b ≤ 1`. -/
theorem hc_row {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ γ : List (Fin d),
        ∑ i, (d : ℝ)⁻¹ * hcW d t occ γ i ^ b ≤ 1 := by
  obtain ⟨s, hs, h⟩ := c5_global_b hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs lam t occ hD γ => ?_⟩
  have := h b hb hbs (lam γ) (t γ) (hD.lam_nonneg γ) (hD.lam_le γ) (hD.t_nonneg γ)
    (fun j => occ (γ ++ [j])) (fun j => hD.child_nonneg γ j) (fun j => hD.child_le γ j)
  unfold rowMean at this
  rw [← mul_sum]
  simpa only [hcW_eq hD γ] using this

lemma sum_inv_d {d : ℕ} (hd : 2 ≤ d) : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
  have : (d : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                           linarith
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **Non-vacuity witness.** For `p̄ ≥ 1/d`, the critical regular tree (all activities `λ_c`, no
discount, all occupancies `1/d`) is a descent tree. -/
theorem isHCDescent_crit {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp : 1 / d ≤ pbar) :
    IsHCDescent d pbar (fun _ => lamc d) (fun _ => 0) (fun _ => 1 / d) where
  lam_nonneg _ := (lamc_pos hd).le
  lam_le _ := le_rfl
  t_nonneg _ := le_rfl
  child_nonneg _ _ := by positivity
  child_le _ _ := hp
  recur _ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hkey := lamc_mul_qd_pow hd
    have hqv : (1 : ℝ) - 1 / d = qd d := by unfold qd; field_simp
    simp only [neg_zero, Real.exp_zero, mul_one]
    unfold parentOcc
    rw [prod_const, card_univ, Fintype.card_fin, inv_pow, hqv]
    have hq := qd_pos hd
    have hqd : 0 < qd d ^ d := pow_pos hq d
    have hl := lamc_pos hd
    rw [show lamc d / ((qd d ^ d)⁻¹ + lamc d) = lamc d * qd d ^ d / (1 + lamc d * qd d ^ d) by
      field_simp, hkey]
    field_simp
    ring_nf
    exact (mul_inv_cancel₀ hd0).symm

/-- **Non-vacuity witness (row frame, v2).** Constant child inputs `c ∈ [0, p̄]` at critical
activity and no discount form a row frame. With `p̄ > λ_c/(1+λ_c)` and `c = p̄` this row frame is
not a descent (its child inputs exceed every descent occupancy), so the v2 frame is strictly
wider than `IsHCDescent`. -/
theorem isHCRows_const {d : ℕ} (hd : 2 ≤ d) {pbar c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ pbar) :
    IsHCRows d pbar (fun _ => lamc d) (fun _ => 0) (fun _ => c) where
  lam_nonneg _ := (lamc_pos hd).le
  lam_le _ := le_rfl
  t_nonneg _ := le_rfl
  child_nonneg _ _ := hc0
  child_le _ _ := hc

end CritFPTAS.SCAng
