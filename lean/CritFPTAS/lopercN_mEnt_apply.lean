import CritFPTAS.LOPercLemmas

/-!
# loperc node A17c `mEnt_apply` (the extracted operators act as prescribed)

Frozen statement: `LOPercNodes.lean:309` (`CritFPTAS.LOPerc.mEnt_apply`, v1 sub-node of A17;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §12, §13.  `may_assume`: `zvec_yvec_gram` (A17a);
**not used** — the two facts needed from it are proved directly here (block disjointness and the
noise coordinates), so the theorem below carries no hypothesis beyond the frozen statement.

Source: learner.md Lemma 9, claim "`M_{κ_i} Ẑ_j = Y_{j,i}`"; by the block structure `M_{κ_i}`
kills the extended aggregates of every other layer.

## Proof

* **Block disjointness** (`mEntA_zvec_mul_zvec_of_ne`): `Ẑ_j(q)` lives in block `j`, so for
  `j ≠ j'` the coordinatewise product `Ẑ_j(q)_α Ẑ_{j'}(q')_α` vanishes.
* **Noise coordinates** (`mEntA_zvec_noise`): at the coordinate `(J, inr (castSucc q''))` of block
  `J`, `Ẑ_J(q) = [q'' = q] σ`.
* **`Ĝ_J` is positive definite for `σ ≠ 0`** (`mEntA_ghat_posDef`): `Ĝ_J = Z Zᵀ` with
  `Z[q, α] = Ẑ_J(q)_α`, so `xᵀ Ĝ_J x = v ⬝ᵥ v` with `v = Zᵀx`; the noise coordinate of a `q₀` with
  `x_{q₀} ≠ 0` gives `v = σ x_{q₀} ≠ 0`.
* **`Ĝ_J⁻¹ Ĝ_J = 1`**: `invQ_mul` (klakitDefsLA, proved) gives `Ĝ_J · invQ Ĝ_J = 1`, and
  `mul_eq_one_comm` (Mathlib, Dedekind-finite matrices) swaps the factors.
* **Main**: unfold `mEnt` and `pmat`, exchange the finite sums (`mEntA_rearrange`), so the left
  side is `Σ_{q₀} Y_{(i,q₀)}(α) Σ_{q'} Gi[q₀,q'] ⟨Ẑ_J(q'), Ẑ_j(q)⟩` with
  `J = castSucc ⟨time i, h⟩`.  If `time i = j` then `J = j`, the inner product is `Ĝ_J[q', q]` by
  definition of `ghat`, and `Σ_{q'} Gi[q₀,q'] Ĝ_J[q',q] = [q₀ = q]`.  Otherwise `J ≠ j` and every
  inner product is `0`.  If `time i ≥ t`, `mEnt = 0`.

Reused: `CritFPTAS.KLA.invQ_mul` (klakitDefsLA, proved); Mathlib `mul_eq_one_comm`,
`Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`,
`Matrix.dotProduct_self_eq_zero`, `Matrix.mul_apply`, `Matrix.one_apply`, `Finset.sum_comm`,
`Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_eq_single`, `Finset.sum_ite_eq`,
`Equiv.symm_apply_apply`.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-- Exchange of finite sums used by the main step (pure algebra). -/
theorem mEntA_rearrange {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ℚ) (B : κ → κ → ℚ)
    (u : κ → ι → ℚ) (w : ι → ℚ) :
    ∑ β, (∑ q0, A q0 * ∑ q', B q0 q' * u q' β) * w β =
      ∑ q0, A q0 * ∑ q', B q0 q' * ∑ β, u q' β * w β := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q0 _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun β _ => by ring

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Block disjointness**: extended aggregates of different layers have disjoint supports. -/
theorem mEntA_zvec_mul_zvec_of_ne (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) {j j' : Fin (t + 1)} (hjj : j ≠ j')
    (q q' : Fin o.r) (α : Fin (wdt o t)) :
    zvec o t s F j q α * zvec o t s F j' q' α = 0 := by
  by_cases h1 : (finProdFinEquiv.symm α).1 = j
  · have h2 : ¬ (finProdFinEquiv.symm α).1 = j' := fun h2 => hjj (h1.symm.trans h2)
    have : zvec o t s F j' q' α = 0 := by
      unfold zvec
      rw [if_neg h2]
    rw [this, mul_zero]
  · have : zvec o t s F j q α = 0 := by
      unfold zvec
      rw [if_neg h1]
    rw [this, zero_mul]

/-- **The noise coordinates**: at offset `N + q''` of block `J`, `Ẑ_J(q) = [q'' = q] s`. -/
theorem mEntA_zvec_noise (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (J : Fin (t + 1)) (q q'' : Fin o.r) :
    zvec o t s F J q
        (finProdFinEquiv (J, finSumFinEquiv (Sum.inr (Fin.castSucc q'') : Fin (nH o) ⊕ Fin (o.r + 1))) :
          Fin (wdt o t)) =
      if q'' = q then s else 0 := by
  unfold zvec
  simp only [Equiv.symm_apply_apply, if_true, Fin.val_castSucc]
  by_cases h : q'' = q
  · subst h; simp
  · have h1 : (q'' : ℕ) ≠ q := fun h' => h (Fin.ext h')
    have h2 : (q'' : ℕ) ≠ o.r := q''.isLt.ne
    simp [h, h1, h2]

/-- **`Ĝ_J` is positive definite for `σ ≠ 0`** (the quadratic-form notion of `invQ_mul`). -/
theorem mEntA_ghat_posDef (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (J : Fin (t + 1)) :
    ∀ x : Fin o.r → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (ghat o t σ F J *ᵥ x) := by
  intro x hx
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin o.r) (Fin (wdt o t)) ℚ,
      Z = Matrix.of fun q α => zvec o t σ F J q α := ⟨_, rfl⟩
  have hG : ghat o t σ F J = Z * Zᵀ := by
    ext q q'
    simp only [ghat, Matrix.mul_apply, Matrix.transpose_apply, hZ, Matrix.of_apply]
  have hq : x ⬝ᵥ (ghat o t σ F J *ᵥ x) = (Zᵀ *ᵥ x) ⬝ᵥ (Zᵀ *ᵥ x) := by
    rw [hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hq]
  obtain ⟨q0, hq0⟩ := Function.ne_iff.mp hx
  have hq0' : x q0 ≠ 0 := hq0
  have hv : (Zᵀ *ᵥ x) ≠ 0 := by
    intro hv0
    have := congrFun hv0
      (finProdFinEquiv (J, finSumFinEquiv (Sum.inr (Fin.castSucc q0) :
        Fin (nH o) ⊕ Fin (o.r + 1))) : Fin (wdt o t))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hZ, Matrix.of_apply,
      mEntA_zvec_noise, Pi.zero_apply] at this
    rw [Finset.sum_eq_single q0 (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ q0) h), if_pos rfl] at this
    exact mul_ne_zero hσ hq0' this
  have hnn : 0 ≤ (Zᵀ *ᵥ x) ⬝ᵥ (Zᵀ *ᵥ x) :=
    Finset.sum_nonneg fun α _ => mul_self_nonneg _
  exact lt_of_le_of_ne hnn (fun h => hv (dotProduct_self_eq_zero.1 h.symm))

/-- **`Ĝ_J⁻¹ Ĝ_J = 1`** for `σ ≠ 0` (`invQ_mul`, then `mul_eq_one_comm`). -/
theorem mEntA_invQ_ghat (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (J : Fin (t + 1)) :
    invQ o.r (ghat o t σ F J) * ghat o t σ F J = 1 :=
  mul_eq_one_comm.1 (invQ_mul _ (mEntA_ghat_posDef o t hσ F J))

/-- **[PROVED] A17c `mEnt_apply`** (frozen statement `LOPercNodes.lean:309`, verbatim). -/
theorem mEnt_apply_proof (o : ObjRepT V d) (t : ℕ) {σ : ℚ} (hσ : σ ≠ 0)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) (j : Fin (t + 1))
    (q : Fin o.r) (α : Fin (wdt o t)) :
    ∑ β, mEnt o t σ F i α β * zvec o t σ F j q β =
      if h : (o.ent.get i).1.1 < t then
        (if (o.ent.get i).1.1 = (j : ℕ) then
          yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α else 0)
      else 0 := by
  by_cases h : (o.ent.get i).1.1 < t
  · rw [dif_pos h]
    set J : Fin (t + 1) := Fin.castSucc ⟨(o.ent.get i).1.1, h⟩ with hJ
    have hm : mEnt o t σ F i = fun α β =>
        ∑ q0, yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q0)) α *
          ∑ q', invQ o.r (ghat o t σ F J) q0 q' * zvec o t σ F J q' β :=
      dif_pos h
    rw [hm]
    refine (mEntA_rearrange
      (fun q0 => yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q0)) α)
      (fun q0 q' => invQ o.r (ghat o t σ F J) q0 q') (fun q' β => zvec o t σ F J q' β)
      (fun β => zvec o t σ F j q β)).trans ?_
    by_cases hj : (o.ent.get i).1.1 = (j : ℕ)
    · rw [if_pos hj]
      have hJj : J = j := Fin.ext (by rw [hJ, Fin.val_castSucc]; exact hj)
      subst hJj
      have hinv := mEntA_invQ_ghat o t hσ F J
      have hrow : ∀ q0 : Fin o.r,
          ∑ q', invQ o.r (ghat o t σ F J) q0 q' * ∑ β, zvec o t σ F J q' β * zvec o t σ F J q β =
            if q0 = q then 1 else 0 := by
        intro q0
        have := congrFun (congrFun hinv q0) q
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        exact this
      simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hj]
      have hJj : J ≠ j := fun he => hj (by rw [← he, hJ, Fin.val_castSucc])
      have h0 : ∀ q' : Fin o.r, ∑ β, zvec o t σ F J q' β * zvec o t σ F j q β = 0 := fun q' =>
        Finset.sum_eq_zero fun β _ => mEntA_zvec_mul_zvec_of_ne o t σ F hJj q' q β
      simp only [h0, mul_zero, Finset.sum_const_zero]
  · rw [dif_neg h]
    have hm : mEnt o t σ F i = 0 := dif_neg h
    simp [hm]

end Obj

end CritFPTAS.LOPerc.N
