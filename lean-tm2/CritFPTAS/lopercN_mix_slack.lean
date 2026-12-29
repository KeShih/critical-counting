import CritFPTAS.LOPercLemmas

/-!
# loperc node A14 `mix_slack` (mixing gives slack)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.mix_slack`, v1, line 207, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §13.
`may_assume`: A13a `valR_nonneg` — **not used**: the only nonnegativity needed (of the quadratic
forms of `G_k(H^s)`, hence `Val(H^s) ≥ 0`) is proved here directly (`mxs_qf_gR_nonneg`), so the
theorem has no hypothesis beyond the frozen binders.

Source: learner.md §5.3 step 2, "Mix with the strict point: `H° := (1−λ')H_f + λ'H^s` … Since
`Val(H^s) ≥ 0`, this costs `≤ √(λ'·9c⁴) = η₀/8` in `√Val`. It gives slack `ε' := λ'ε/2` in every
constraint".

## Proof

Write `Q(M, x) = xᵀMx`, `λ = P.lam`, `ε = P.ε`, `H^s = ptR (hsPt o t ε)`, so that
`ptR H° = (1−λ) ptR H_f + λ H^s` entrywise (`mxs_ptR_hoPt`; `0 ≤ λ ≤ 1` by `prm_lam`,
`0 ≤ ε = σ²`).

* `G_k` is affine in the point for weights summing to `1` (`mxs_gR_comb`; at `k = 0` it is the
  constant `f fᵀ`, recombined by `(1−λ) + λ = 1`), hence so are `S_{j,i}` (`mxs_sR` splits off the
  constant `εI`) and `Val` (`valR = Q(G_t, e)`, definitional).
* `Q(H^s_j, x) = (ε/2)‖x‖²` and `Q(H^s_j[i,i], x) = (ε/2)‖x‖²` (`mxs_qf_hs`, `mxs_qf_blk_hs`).
* `Q(G_k(H), x) ≥ 0` whenever every `H_j` is QPSD (`mxs_qf_gR_nonneg`: `Q(G_0, x) = (fᵀx)²`,
  `Q(G_{k+1}(H), x) = Q(H_k, V_kᵀx)`, `G_{k+1} = 0` for `k ≥ t`).
* `H°_j ⪰ λ(ε/2) I`: `Q(H°_j, x) = (1−λ)Q(H_{f,j}, x) + λ(ε/2)‖x‖²`.
* `S_{j,i}(H°) ⪰ λ(ε/2) I`: `Q(S_{j,i}(H°), x) = (1−λ)Q(S_{j,i}(H_f), x) + λQ(G_j(H^s), x) +
  λ(ε/2)‖x‖²`.
* `Val(H°) = (1−λ)Val(H_f) + λVal(H^s) ≥ (1−λ)Val(H_f)` (both cases `t = 0` and `t ≥ 1` are
  covered by the affine identity at `k = t`).

The general part is `mxs_core` (any parameter record with `0 ≤ λ ≤ 1`, `0 ≤ ε`); the node is its
instance at `prmOf o t η₀`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-! ## 1. Quadratic forms -/

/-- The quadratic form as a double sum. -/
theorem mxs_qf_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ b, M a b * (x a * x b) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The quadratic form of `αA + βB` is `αQ(A) + βQ(B)`. -/
theorem mxs_qf_comb {ι : Type*} [Fintype ι] (α β : ℝ) (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((α • A + β • B) *ᵥ x) = α * (x ⬝ᵥ (A *ᵥ x)) + β * (x ⬝ᵥ (B *ᵥ x)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- `‖x‖² ≥ 0` in the `dotProduct` form. -/
theorem mxs_dot_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 2. The strict point -/

/-- `Q(H^s_j, x) = (ε/2)‖x‖²`. -/
theorem mxs_qf_hs (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (j : Fin t) (x : Fin (nH o) → ℝ) :
    x ⬝ᵥ (ptR (hsPt o t εq) j *ᵥ x) = (εq : ℝ) / 2 * (x ⬝ᵥ x) := by
  rw [mxs_qf_eq_sum]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [ptR, hsPt, Fin.val_inj, Ne.symm hb])
    (by simp)]
  simp only [ptR, hsPt, if_true]
  push_cast
  ring

/-- `Q(H^s_j[i,i], x) = (ε/2)‖x‖²`. -/
theorem mxs_qf_blk_hs (o : ObjRepT V d) (t : ℕ) (εq : ℚ) (j : Fin t) (i : Fin o.ent.length)
    (x : Fin o.r → ℝ) :
    x ⬝ᵥ (blkR o (ptR (hsPt o t εq) j) i *ᵥ x) = (εq : ℝ) / 2 * (x ⬝ᵥ x) := by
  rw [mxs_qf_eq_sum]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [blkR, ptR, hsPt, Fin.val_inj, Ne.symm hq])
    (by simp)]
  simp only [blkR, ptR, hsPt, if_true]
  push_cast
  ring

/-- **The mixed point**: `ptR H° = (1−λ) ptR H_f + λ H^s`. -/
theorem mxs_ptR_hoPt (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) :
    ptR (hoPt o t P Hf) = (1 - (P.lam : ℝ)) • ptR Hf + (P.lam : ℝ) • ptR (hsPt o t P.ε) := by
  funext j
  ext a b
  show (((1 - P.lam) * Hf j a b + P.lam * hsPt o t P.ε j a b : ℚ) : ℝ) =
    (1 - (P.lam : ℝ)) * (Hf j a b : ℝ) + (P.lam : ℝ) * (hsPt o t P.ε j a b : ℝ)
  push_cast
  ring

/-- A diagonal block of a combination is the combination of the blocks. -/
theorem mxs_blkR_comb (o : ObjRepT V d) (α β : ℝ) (A B : Matrix (Fin (nH o)) (Fin (nH o)) ℝ)
    (i : Fin o.ent.length) : blkR o (α • A + β • B) i = α • blkR o A i + β • blkR o B i := by
  ext q q'
  rfl

/-! ## 3. Affinity of `G`, `S` and `Val` -/

/-- `G_{k+1}(H) = V_k H_k V_kᵀ` for `k < t` (unfolding). -/
theorem mxs_gR_succ_of_lt (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (k : ℕ) (hk : k < t) :
    gR o t H (k + 1) = fun p p' => ∑ a, vmatR o k p a * ∑ b, H ⟨k, hk⟩ a b * vmatR o k p' b := by
  unfold gR; exact dif_pos hk

/-- `G_{k+1}(H) = 0` for `k ≥ t` (unfolding). -/
theorem mxs_gR_succ_of_not_lt (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (k : ℕ) (hk : ¬k < t) :
    gR o t H (k + 1) = 0 := by
  unfold gR; exact dif_neg hk

/-- `G_{k+1}(H) = V_k H_k V_kᵀ` as a matrix product, for `k < t`. -/
theorem mxs_gR_succ_eq_mul (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (k : ℕ) (hk : k < t) :
    gR o t H (k + 1) = vmatR o k * H ⟨k, hk⟩ * (vmatR o k)ᵀ := by
  rw [mxs_gR_succ_of_lt o t H k hk]
  ext p p'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **`G_k` is affine in the point** for weights with `α + β = 1` (at `k = 0` it is the constant
`f fᵀ`). -/
theorem mxs_gR_comb (o : ObjRepT V d) (t : ℕ) {α β : ℝ} (hαβ : α + β = 1) (H1 H2 : PtR o t)
    (k : ℕ) : gR o t (α • H1 + β • H2) k = α • gR o t H1 k + β • gR o t H2 k := by
  cases k with
  | zero =>
    have e1 : gR o t (α • H1 + β • H2) 0 = gR o t H1 0 := rfl
    have e2 : gR o t H2 0 = gR o t H1 0 := rfl
    rw [e1, e2, ← add_smul, hαβ, one_smul]
  | succ k =>
    by_cases hk : k < t
    · rw [mxs_gR_succ_eq_mul o t _ k hk, mxs_gR_succ_eq_mul o t H1 k hk,
        mxs_gR_succ_eq_mul o t H2 k hk]
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    · rw [mxs_gR_succ_of_not_lt o t _ k hk, mxs_gR_succ_of_not_lt o t H1 k hk,
        mxs_gR_succ_of_not_lt o t H2 k hk, smul_zero, smul_zero, add_zero]

/-- `Q(S_{j,i}(H), x) = Q(G_j, x) + ε‖x‖² − Q(H_j[i,i], x)`. -/
theorem mxs_qf_sR (o : ObjRepT V d) (t : ℕ) (ε : ℝ) (H : PtR o t) (j : Fin t)
    (i : Fin o.ent.length) (x : Fin o.r → ℝ) :
    x ⬝ᵥ (sR o t ε H j i *ᵥ x) =
      x ⬝ᵥ (gR o t H j *ᵥ x) + ε * (x ⬝ᵥ x) - x ⬝ᵥ (blkR o (H j) i *ᵥ x) := by
  have e : sR o t ε H j i =
      gR o t H j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ) - blkR o (H j) i := by
    ext q q'
    by_cases hq : q = q'
    · subst hq; simp [sR]
    · simp [sR, hq, Matrix.one_apply_ne hq]
  rw [e, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-! ## 4. Nonnegativity of `Q(G_k(H), ·)` on the QPSD cone -/

/-- `Q(G_0, x) = (fᵀx)² ≥ 0`. -/
theorem mxs_qf_gR_zero_nonneg (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (x : Fin o.r → ℝ) :
    0 ≤ x ⬝ᵥ (gR o t H 0 *ᵥ x) := by
  have e : x ⬝ᵥ (gR o t H 0 *ᵥ x) = (∑ p, ((o.f p : ℚ) : ℝ) * x p) ^ 2 := by
    rw [mxs_qf_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    simp only [gR]
    ring
  rw [e]
  exact sq_nonneg _

/-- `Q(G_{k+1}(H), x) = Q(H_k, V_kᵀ x)`. -/
theorem mxs_qf_gR_succ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (k : ℕ) (hk : k < t)
    (x : Fin o.r → ℝ) :
    x ⬝ᵥ (gR o t H (k + 1) *ᵥ x) =
      ((vmatR o k)ᵀ *ᵥ x) ⬝ᵥ (H ⟨k, hk⟩ *ᵥ ((vmatR o k)ᵀ *ᵥ x)) := by
  rw [mxs_gR_succ_eq_mul o t H k hk, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (vmatR o k), ← mulVec_transpose]

/-- **`G_k(H)` is QPSD whenever every layer of `H` is.** -/
theorem mxs_qf_gR_nonneg (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j))
    (k : ℕ) (x : Fin o.r → ℝ) : 0 ≤ x ⬝ᵥ (gR o t H k *ᵥ x) := by
  cases k with
  | zero => exact mxs_qf_gR_zero_nonneg o t H x
  | succ k =>
    by_cases hk : k < t
    · rw [mxs_qf_gR_succ o t H k hk x]
      exact hH _ _
    · rw [mxs_gR_succ_of_not_lt o t H k hk, Matrix.zero_mulVec, dotProduct_zero]

/-- The strict point is QPSD in every layer (`ε ≥ 0`). -/
theorem mxs_hs_qpsd (o : ObjRepT V d) (t : ℕ) {εq : ℚ} (hε : 0 ≤ (εq : ℝ)) (j : Fin t) :
    QPSD (ptR (hsPt o t εq) j) := by
  intro x
  rw [mxs_qf_hs]
  have := mxs_dot_self_nonneg x
  positivity

/-! ## 5. The core estimate (any parameter record with `0 ≤ λ ≤ 1`, `0 ≤ ε`) -/

/-- **Mixing gives slack**, for any parameter record `P` with `0 ≤ λ ≤ 1` and `0 ≤ ε`. -/
theorem mxs_core (o : ObjRepT V d) (t : ℕ) (P : LPrm) (hl0 : 0 ≤ (P.lam : ℝ))
    (hl1 : (P.lam : ℝ) ≤ 1) (hε : 0 ≤ (P.ε : ℝ)) (Hf : Pt o t)
    (hF : RegFeas o t P.ε 0 (ptR Hf)) :
    (∀ j x, ((P.lam * P.ε / 2 : ℚ) : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ptR (hoPt o t P Hf) j *ᵥ x)) ∧
      (∀ j i x, ((P.lam * P.ε / 2 : ℚ) : ℝ) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (sR o t P.ε (ptR (hoPt o t P Hf)) j i *ᵥ x)) ∧
      (1 - (P.lam : ℝ)) * valR o t (ptR Hf) ≤ valR o t (ptR (hoPt o t P Hf)) := by
  set l : ℝ := (P.lam : ℝ) with hl
  set Hs : PtR o t := ptR (hsPt o t P.ε) with hHs
  have hαβ : (1 - l) + l = 1 := by ring
  have h1l : 0 ≤ 1 - l := by linarith
  have hcoef : ((P.lam * P.ε / 2 : ℚ) : ℝ) = l * (P.ε : ℝ) / 2 := by
    rw [hl]; push_cast; ring
  have hHo : ptR (hoPt o t P Hf) = (1 - l) • ptR Hf + l • Hs := mxs_ptR_hoPt o t P Hf
  have hHsq : ∀ j, QPSD (Hs j) := fun j => mxs_hs_qpsd o t hε j
  refine ⟨fun j x => ?_, fun j i x => ?_, ?_⟩
  · -- `H°_j ⪰ λ(ε/2) I`: `Q(H°_j, x) = (1−λ)Q(H_{f,j}, x) + λ(ε/2)‖x‖²`
    have hxx := mxs_dot_self_nonneg x
    rw [hcoef, hHo, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mxs_qf_comb, hHs, mxs_qf_hs]
    have h1 : 0 ≤ (1 - l) * (x ⬝ᵥ (ptR Hf j *ᵥ x)) := mul_nonneg h1l (hF.1 j x)
    nlinarith
  · -- `S_{j,i}(H°) ⪰ λ(ε/2) I`:
    -- `Q(S_{j,i}(H°), x) = (1−λ)Q(S_{j,i}(H_f), x) + λQ(G_j(H^s), x) + λ(ε/2)‖x‖²`
    have hxx := mxs_dot_self_nonneg x
    rw [hcoef, mxs_qf_sR, hHo, mxs_gR_comb o t hαβ (ptR Hf) Hs, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, mxs_blkR_comb, mxs_qf_comb, mxs_qf_comb, hHs, mxs_qf_blk_hs]
    have hSf := hF.2.1 j i x
    rw [mxs_qf_sR] at hSf
    have h1 : 0 ≤ (1 - l) * (x ⬝ᵥ (gR o t (ptR Hf) j *ᵥ x) + (P.ε : ℝ) * (x ⬝ᵥ x) -
        x ⬝ᵥ (blkR o (ptR Hf j) i *ᵥ x)) := mul_nonneg h1l hSf
    have h2 : 0 ≤ l * (x ⬝ᵥ (gR o t (ptR (hsPt o t P.ε)) j *ᵥ x)) :=
      mul_nonneg hl0 (mxs_qf_gR_nonneg o t _ hHsq j x)
    nlinarith
  · -- the value: `Val(H°) = (1−λ)Val(H_f) + λVal(H^s)` and `Val(H^s) ≥ 0`
    have hv : ∀ H : PtR o t, valR o t H =
        (fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ (gR o t H t *ᵥ fun p => ((o.e p : ℚ) : ℝ)) :=
      fun H => rfl
    rw [hv, hv, hHo, mxs_gR_comb o t hαβ (ptR Hf) Hs, mxs_qf_comb]
    have h2 : 0 ≤ l * ((fun p => ((o.e p : ℚ) : ℝ)) ⬝ᵥ
        (gR o t Hs t *ᵥ fun p => ((o.e p : ℚ) : ℝ))) :=
      mul_nonneg hl0 (mxs_qf_gR_nonneg o t _ hHsq t _)
    linarith

end Obj

/-! ## 6. The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] A14 `mix_slack`** (learner.md §5.3 step 2: "Mix with the strict point: `H° :=
(1−λ')H_f + λ'H^s` … Since `Val(H^s) ≥ 0`, this costs `≤ √(λ'·9c⁴) = η₀/8` in `√Val`. It gives
slack `ε' := λ'ε/2` in every constraint").  Statement verbatim from `LOPercNodes.lean:207`; the
`may_assume` node A13a is not needed. -/
theorem mix_slack_proof (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) :
    (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
      (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
      (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
        valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)) := by
  obtain ⟨hl0, hl1, -, -⟩ := prm_lam o t hη
  have hεq : (0 : ℚ) ≤ (prmOf o t η₀).ε := mul_self_nonneg (prmOf o t η₀).σ
  exact mxs_core o t (prmOf o t η₀) (by exact_mod_cast hl0) (by exact_mod_cast hl1)
    (by exact_mod_cast hεq) Hf hF

/-- The node under its frozen name (§13 convention: same name in namespace
`CritFPTAS.LOPerc.N`); no `may_assume` hypothesis is needed. -/
theorem mix_slack (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) :
    (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
      (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
      (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
        valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)) :=
  mix_slack_proof o t hη Hf hF

end Node

end CritFPTAS.LOPerc.N
