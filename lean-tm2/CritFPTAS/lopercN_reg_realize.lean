import CritFPTAS.LOPercLemmas
import CritFPTAS.Gram

/-!
# loperc node A3 `reg_realize` (one-layer realization)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.reg_realize`, v1, line 78); design report
`formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 4, "*Realization step* … Choose vectors `y_{(i,q)}` with Gram `H` …
Define `T_i` on `span{x_q}` by `Σ a_q x_q ↦ Σ a_q y_{(i,q)}`. It is well defined and contractive,
since `a^T H[i,i] a ≤ a^T A a`. Extend `T_i` by zero"; linoracle.md Lemma 3(b).

## Proof

* `regRealize_fromBlocks_psd`: the block-diagonal matrix `fromBlocks A 0 0 H` is PSD
  (`IsHermitian.fromBlocks`, `fromBlocks_mulVec`, `dotProduct_block`).
* `LOPerc.exists_gram` (re-export of the private `GramSDP.gramSDP_exists_gram`) on it gives one
  family `w` in `EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m*r)))`; `z := w ∘ inl`, `y := w ∘ inr`
  (cross Gram `0`, unused).
* For each `i`, `CritFPTAS.exists_contraction_iff_posSemidef` (`Gram.lean`) with `x = z` and
  `y_i q = y (finProdFinEquiv (i, q))`: its Gram difference is `A - H[i,i]`, which is PSD by
  `hdom i` (`QPSD`, the quadratic form) and Hermitian (`hA.1.sub (hH.1.submatrix _)`).
-/

namespace CritFPTAS.LOPerc.N

open Matrix
open scoped RealInnerProductSpace

/-- **Block-diagonal PSD.**  `fromBlocks A 0 0 H` is positive semidefinite when `A` and `H` are. -/
theorem regRealize_fromBlocks_psd {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {H : Matrix κ κ ℝ} (hA : A.PosSemidef) (hH : H.PosSemidef) :
    (Matrix.fromBlocks A 0 0 H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks hA.1 (by simp) hH.1
  · intro x
    rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h1 := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hH.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial] at h1 h2 ⊢
    exact add_nonneg h1 h2

/-- **[PROVED] A3.** (Statement verbatim from `LOPercNodes.lean`, `CritFPTAS.LOPerc.reg_realize`.) -/
theorem reg_realize_proof {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin (m * r)) (Fin (m * r)) ℝ) (hA : A.PosSemidef) (hH : H.PosSemidef)
    (hdom : ∀ i : Fin m,
      QPSD (A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')))) :
    ∃ (z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
      (y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
      (T : Fin m → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
        EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r)))),
      (∀ q q', ⟪z q, z q'⟫ = A q q') ∧ (∀ a b, ⟪y a, y b⟫ = H a b) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        ∀ i q, T i (z q) = y (finProdFinEquiv (i, q)) := by
  obtain ⟨w, hw⟩ :=
    CritFPTAS.LOPerc.exists_gram (Matrix.fromBlocks A 0 0 H) (regRealize_fromBlocks_psd hA hH)
  let z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) := fun q => w (Sum.inl q)
  let y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) := fun a => w (Sum.inr a)
  have hz : ∀ q q', ⟪z q, z q'⟫ = A q q' := fun q q' => by
    simpa using hw (Sum.inl q) (Sum.inl q')
  have hy : ∀ a b, ⟪y a, y b⟫ = H a b := fun a b => by
    simpa using hw (Sum.inr a) (Sum.inr b)
  have hT : ∀ i : Fin m, ∃ T : EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
      EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))),
      ‖T‖ ≤ 1 ∧ ∀ q, T (z q) = y (finProdFinEquiv (i, q)) := by
    intro i
    refine (CritFPTAS.exists_contraction_iff_posSemidef z
      (fun q => y (finProdFinEquiv (i, q)))).2 ?_
    have hmat : (Matrix.of fun q q' => ⟪z q, z q'⟫ -
          ⟪y (finProdFinEquiv (i, q)), y (finProdFinEquiv (i, q'))⟫) =
        A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')) := by
      ext q q'
      simp only [Matrix.of_apply, Matrix.sub_apply, hz, hy]
    rw [hmat]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · exact hA.1.sub (hH.1.submatrix fun q => finProdFinEquiv (i, q))
    · intro x
      have hx : 0 ≤ x ⬝ᵥ ((A - Matrix.of fun q q' =>
          H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))) *ᵥ x) := hdom i x
      simpa only [star_trivial] using hx
  choose T hT1 hT2 using hT
  exact ⟨z, y, T, hz, hy, hT1, hT2⟩

/-- **[PROVED] A3** under the frozen node name (report §13: the assembly file calls
`CritFPTAS.LOPerc.N.reg_realize`).  Statement verbatim from `LOPercNodes.lean`. -/
theorem reg_realize {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin (m * r)) (Fin (m * r)) ℝ) (hA : A.PosSemidef) (hH : H.PosSemidef)
    (hdom : ∀ i : Fin m,
      QPSD (A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')))) :
    ∃ (z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
      (y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
      (T : Fin m → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
        EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r)))),
      (∀ q q', ⟪z q, z q'⟫ = A q q') ∧ (∀ a b, ⟪y a, y b⟫ = H a b) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        ∀ i q, T i (z q) = y (finProdFinEquiv (i, q)) :=
  reg_realize_proof A H hA hH hdom

end CritFPTAS.LOPerc.N
