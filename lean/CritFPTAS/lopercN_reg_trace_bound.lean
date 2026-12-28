import CritFPTAS.LOPercLemmas

/-!
# loperc node A4 `reg_trace_bound` (the trace bound, learner.md Lemma 5)

Frozen statement: `LOPercNodes.lean:94` (`CritFPTAS.LOPerc.reg_trace_bound`, v1); design report
`formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: **`reg_realize`** (A3,
`LOPercNodes.lean:78`), taken here as the explicit hypothesis `H_reg_realize` whose type is the
frozen statement of A3 verbatim (its binders universally quantified; it mentions only `QPSD` of the
sorry-free `LOPercDefs` and Mathlib).  It is discharged in the assembly by the proved A3:
`reg_trace_bound := N.reg_trace_bound reg_realize`.  `N.reg_trace_bound_proof` is the same theorem
under the name of the round-1 workflow task.

Source (learner.md Lemma 5): "Every feasible `H` satisfies `tr G_j ≤ θ^{2j}(c² + jεr)` … because by
the realization `tr G_{j+1} = ‖Λ_j(M)Ẑ_j‖² ≤ θ²(tr G_j + εr)`".

## Proof

Induction on `j ≤ t`.  Base: `tr G_0 = Σ_p f_p²`.  Step `j → j+1` (`j < t`), `trace_step`:

1. **Symmetrize** (the program only sees the symmetric part): `A := sym(G_j + εI)`,
   `H' := sym(H_j)`.  `G_j` is QPSD (`gR_qpsd`: `G_0 = ffᵀ`, `G_{j+1} = V_j H_j V_jᵀ`), so `A` is
   PSD; `H'` is PSD by `H_j` QPSD; `A − H'[i,i] = sym(S_{j,i})` is QPSD by feasibility.
2. **Realize** (A3): vectors `z_q` with Gram `A`, `y_a` with Gram `H'`, contractions `T_i` with
   `T_i z_q = y_(i,q)`.  The key datum `M κ := T_i` for the unique entry `i` of key `κ`
   (`ObjRepT.entry_inj`, distinct keys), `0` for other keys.
3. **Trace = image norm**: `tr G_{j+1} = Σ_p V_p·H_j·V_p = Σ_p V_p·H'·V_p = Σ_p ‖Σ_a V_j[p,a] y_a‖²
   = Σ_p ‖Λ_j(M) z‖_p²` (`quad_symR`, `norm_sum_smul_sq`, `layerApply_eq`).
4. **CCP**: `Σ_p ‖Λ_j(M) z‖_p² ≤ θ² Σ_q ‖z_q‖² = θ² Σ_q A_qq = θ²(tr G_j + εr)`.
5. Arithmetic with `θ ≥ 1` (`ObjRepT.one_le_ccpBound`), `εr ≥ 0` (`step_arith`).

Reused: `CritFPTAS.ObjRepT.{entry_inj, one_le_ccpBound, layerApply, cores, LayerCCP}`,
`CritFPTAS.KLA.coreQ`, `CritFPTAS.LOPerc.{gR, sR, blkR, vmatR, vmat, QPSD, RegFeas}`; the proof of
`norm_sum_smul_sq` is copied from the private `CritFPTAS.gram_norm_sq` (`Gram.lean`, not edited),
generalized to a `Fintype` index; the `divNat`/`modNat` computation follows the parallel prover's
`ccpStack_divNat` pattern (`finProdFinEquiv_symm_apply`); Mathlib
`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`, `Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`,
`Matrix.mulVec_transpose`, `Matrix.add_mulVec`, `Matrix.smul_mulVec`, `Matrix.one_mulVec`,
`real_inner_self_eq_norm_sq`, `sum_inner`, `inner_sum`, `real_inner_smul_left`,
`real_inner_smul_right`, `Fintype.sum_equiv`, `Fintype.sum_prod_type`, `one_le_pow₀`.  (`gR` at
`j+1` is unfolded by `simp only [gR, h, ↓reduceDIte]`; `rw [dif_pos h]` fails there because the
`dite` is applied to matrix indices.)

All helpers live in the sub-namespace `CritFPTAS.LOPerc.N.RTB` (no clash with the other node files
of the assembly).  Match check: `scratch/loperc/RTBCheck.lean` (`Expr.eqv` of `N.reg_trace_bound`
with `∀ {V} [_] {d}, (type of reg_realize) → (frozen body)`: `true`; `#print axioms` =
`[propext, Classical.choice, Quot.sound]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

namespace RTB

/-! ## General helpers (namespace `RTB`, to avoid clashes with the other node files) -/

/-- Symmetrization `(S + Sᵀ)/2` of a real square matrix. -/
noncomputable def symR {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (S a b + S b a) / 2

/-- The quadratic form as a double sum. -/
theorem quad_eq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ x) = ∑ a, ∑ b, x a * S a b * x b := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The quadratic form sees only the symmetric part. -/
theorem quad_symR {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (symR S *ᵥ x) = x ⬝ᵥ (S *ᵥ x) := by
  rw [quad_eq, quad_eq]
  simp only [symR, Matrix.of_apply]
  have h : ∑ a, ∑ b, x a * S b a * x b = ∑ a, ∑ b, x a * S a b * x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  calc ∑ a, ∑ b, x a * ((S a b + S b a) / 2) * x b
      = (∑ a, ∑ b, x a * S a b * x b + ∑ a, ∑ b, x a * S b a * x b) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a, ∑ b, x a * S a b * x b := by rw [h]; ring

theorem symR_isHermitian {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : (symR S).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, symR, Matrix.of_apply, star_trivial]
  ring

/-- A QPSD matrix has a PSD symmetrization. -/
theorem symR_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S) :
    (symR S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symR_isHermitian S) fun x => ?_
  rw [star_trivial, quad_symR]
  exact hS x

theorem qpsd_symR {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S) : QPSD (symR S) :=
  fun x => by rw [quad_symR]; exact hS x

/-- `S + εI` is QPSD for QPSD `S` and `ε ≥ 0`. -/
theorem qpsd_add_eps {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : QPSD S) {ε : ℝ} (hε : 0 ≤ ε) :
    QPSD (S + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro x
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h1 := hS x
  have h2 : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact add_nonneg h1 (mul_nonneg hε h2)

/-- `V S Vᵀ` is QPSD for QPSD `S`. -/
theorem qpsd_conj {n k : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : QPSD S) : QPSD (W * S * Wᵀ) := by
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact hS _

/-- Expansion of the squared norm of a linear combination through the Gram matrix (the proof of
the private `CritFPTAS.gram_norm_sq` of `Gram.lean`, for a `Fintype` index). -/
theorem norm_sum_smul_sq {ι : Type*} [Fintype ι] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (x : ι → G) (c : ι → ℝ) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, c i * ∑ j, ⟪x i, x j⟫ * c j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, mul_comm]

theorem divNat_fpf (m r : ℕ) (i : Fin m) (q : Fin r) : (finProdFinEquiv (i, q)).divNat = i := by
  have h := finProdFinEquiv.symm_apply_apply (i, q)
  rw [finProdFinEquiv_symm_apply] at h
  exact (Prod.mk.inj h).1

theorem modNat_fpf (m r : ℕ) (i : Fin m) (q : Fin r) : (finProdFinEquiv (i, q)).modNat = q := by
  have h := finProdFinEquiv.symm_apply_apply (i, q)
  rw [finProdFinEquiv_symm_apply] at h
  exact (Prod.mk.inj h).2

/-- The arithmetic of the induction step. -/
theorem step_arith {θ T0 T1 S e r : ℝ} (j : ℕ) (hθ : 1 ≤ θ) (her : 0 ≤ e * r)
    (h1 : T0 ≤ θ ^ (2 * j) * (S + j * e * r)) (h2 : T1 ≤ θ ^ 2 * (T0 + e * r)) :
    T1 ≤ θ ^ (2 * (j + 1)) * (S + ((j + 1 : ℕ) : ℝ) * e * r) := by
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hp : 1 ≤ θ ^ (2 * j) := one_le_pow₀ hθ
  have h3 : T0 + e * r ≤ θ ^ (2 * j) * (S + j * e * r) + θ ^ (2 * j) * (e * r) := by
    have : e * r ≤ θ ^ (2 * j) * (e * r) := le_mul_of_one_le_left her hp
    linarith
  calc T1 ≤ θ ^ 2 * (T0 + e * r) := h2
    _ ≤ θ ^ 2 * (θ ^ (2 * j) * (S + j * e * r) + θ ^ (2 * j) * (e * r)) :=
        mul_le_mul_of_nonneg_left h3 hθ2
    _ = θ ^ (2 * (j + 1)) * (S + ((j + 1 : ℕ) : ℝ) * e * r) := by push_cast; ring

/-! ## The program quantities -/

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The entries of `G_{j+1}` for `j < t`. -/
theorem gR_succ_apply (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (j : ℕ) (h : j < t)
    (p p' : Fin o.r) :
    gR o t H (j + 1) p p' = ∑ a, vmatR o j p a * ∑ b, H ⟨j, h⟩ a b * vmatR o j p' b := by
  simp only [gR, h, ↓reduceDIte]

/-- `G_{j+1} = 0` for `j ≥ t`. -/
theorem gR_succ_of_not_lt (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (j : ℕ) (h : ¬ j < t) :
    gR o t H (j + 1) = 0 := by
  simp only [gR, h, ↓reduceDIte]

/-- `G_{j+1} = V_j H_j V_jᵀ`. -/
theorem gR_succ_eq (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (j : ℕ) (h : j < t) :
    gR o t H (j + 1) = vmatR o j * H ⟨j, h⟩ * (vmatR o j)ᵀ := by
  ext p p'
  rw [gR_succ_apply o t H j h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Every `G_j` of a point with QPSD layers is QPSD. -/
theorem gR_qpsd (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)) (j : ℕ) :
    QPSD (gR o t H j) := by
  cases j with
  | zero =>
    intro x
    have e : x ⬝ᵥ (gR o t H 0 *ᵥ x) = (∑ p, x p * (o.f p : ℝ)) * (∑ p, x p * (o.f p : ℝ)) := by
      rw [quad_eq, Finset.sum_mul_sum]
      simp only [gR]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e]; exact mul_self_nonneg _
  | succ j =>
    by_cases h : j < t
    · rw [gR_succ_eq o t H j h]; exact qpsd_conj _ (hH _)
    · intro x
      rw [gR_succ_of_not_lt o t H j h, Matrix.zero_mulVec, dotProduct_zero]

/-- The stacked cores at `(i, q)` are the real cores. -/
theorem vmatR_fpf (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (i : Fin o.ent.length) (q : Fin o.r) :
    vmatR o j p (finProdFinEquiv (i, q)) = o.cores j i p q := by
  simp only [vmatR, vmat, divNat_fpf, modNat_fpf, KLA.coreQ, ObjRepT.cores]
  split_ifs <;> simp [Matrix.map_apply]

/-- **The layer map on realized data**: if `M (key i) (z q) = y (i, q)` then
`(Λ_j(M) z)_p = Σ_a V_j[p,a] y_a`. -/
theorem layerApply_eq (o : ObjRepT V d) (j : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin o.r → E) (y : Fin (nH o) → E)
    (hMz : ∀ i q, M (o.ent.get i).1 (z q) = y (finProdFinEquiv (i, q))) (p : Fin o.r) :
    o.layerApply j M z p = ∑ a, vmatR o j p a • y a := by
  rw [show (∑ a, vmatR o j p a • y a) = ∑ x : Fin o.ent.length × Fin o.r,
      vmatR o j p (finProdFinEquiv x) • y (finProdFinEquiv x) from
    (Fintype.sum_equiv finProdFinEquiv _ _ (fun x => rfl)).symm, Fintype.sum_prod_type]
  simp only [ObjRepT.layerApply, hMz, vmatR_fpf]

/-! ## One layer -/

/-- **One layer of the trace bound** (learner.md Lemma 5: "`tr G_{j+1} = ‖Λ_j(M)Ẑ_j‖² ≤ θ²(tr G_j
+ εr)`"). -/
theorem trace_step
    (hR : ∀ {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
      (H : Matrix (Fin (m * r)) (Fin (m * r)) ℝ) (hA : A.PosSemidef) (hH : H.PosSemidef)
      (hdom : ∀ i : Fin m,
        QPSD (A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')))),
      ∃ (z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (T : Fin m → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
          EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r)))),
        (∀ q q', ⟪z q, z q'⟫ = A q q') ∧ (∀ a b, ⟪y a, y b⟫ = H a b) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
          ∀ i q, T i (z q) = y (finProdFinEquiv (i, q)))
    (o : ObjRepT V d)
    (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ) (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε)
    (H : PtR o t) (hF : RegFeas o t ε θ' H) (j : ℕ) (hj : j < t) :
    (gR o t H (j + 1)).trace ≤
      (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ((gR o t H j).trace + ε * o.r) := by
  classical
  have hGq : QPSD (gR o t H j) := gR_qpsd o t H hF.1 j
  have hA : (symR (gR o t H j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ))).PosSemidef :=
    symR_posSemidef (qpsd_add_eps hGq hε)
  have hHs : (symR (H ⟨j, hj⟩)).PosSemidef := symR_posSemidef (hF.1 _)
  have hdom : ∀ i : Fin o.ent.length,
      QPSD (symR (gR o t H j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ)) -
        Matrix.of fun q q' => symR (H ⟨j, hj⟩) (finProdFinEquiv (i, q))
          (finProdFinEquiv (i, q'))) := by
    intro i
    have e : symR (gR o t H j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ)) -
        (Matrix.of fun q q' => symR (H ⟨j, hj⟩) (finProdFinEquiv (i, q))
          (finProdFinEquiv (i, q'))) = symR (sR o t ε H ⟨j, hj⟩ i) := by
      ext q q'
      simp only [symR, sR, blkR, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hq : q = q'
      · subst hq; simp only [if_true, mul_one]; ring
      · have hq' : q' ≠ q := fun h => hq h.symm
        simp only [hq, hq', if_false, mul_zero]; ring
    rw [e]; exact qpsd_symR (hF.2.1 _ i)
  obtain ⟨z, y, T, hz, hy, hT, hTz⟩ := hR _ _ hA hHs hdom
  obtain ⟨M, hM, hMi⟩ : ∃ M : TKey V d → EuclideanSpace ℝ (Option (Fin o.r ⊕ Fin (nH o))) →L[ℝ]
      EuclideanSpace ℝ (Option (Fin o.r ⊕ Fin (nH o))),
      (∀ κ, ‖M κ‖ ≤ 1) ∧ ∀ i, M (o.ent.get i).1 = T i := by
    refine ⟨fun κ => if h : ∃ i : Fin o.ent.length, (o.ent.get i).1 = κ then
      T (Classical.choose h) else 0, fun κ => ?_, fun i => ?_⟩
    · dsimp only
      split
      · exact hT _
      · rw [norm_zero]; exact zero_le_one
    · have hex : ∃ i' : Fin o.ent.length, (o.ent.get i').1 = (o.ent.get i).1 := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex]
      rw [o.entry_inj hnd (Classical.choose_spec hex)]
  have hMz : ∀ i q, M (o.ent.get i).1 (z q) = y (finProdFinEquiv (i, q)) := by
    intro i q; rw [hMi]; exact hTz i q
  -- the trace is the squared norm of the image
  have htr : (gR o t H (j + 1)).trace = ∑ p, ‖o.layerApply j M z p‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [layerApply_eq o j M z y hMz p, norm_sum_smul_sq]
    have e1 : gR o t H (j + 1) p p =
        (fun a => vmatR o j p a) ⬝ᵥ (H ⟨j, hj⟩ *ᵥ fun a => vmatR o j p a) := by
      rw [gR_succ_apply o t H j hj]; rfl
    rw [e1, ← quad_symR]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hy a b]
  -- the norm of the input
  have hzn : ∑ q, ‖z q‖ ^ 2 = (gR o t H j).trace + ε * o.r := by
    have hq : ∀ q, ‖z q‖ ^ 2 = gR o t H j q q + ε := by
      intro q
      rw [← real_inner_self_eq_norm_sq, hz q q]
      simp only [symR, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul]
      ring
    simp only [hq, Finset.sum_add_distrib, Matrix.trace, Matrix.diag, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hc := hccp j hj _ M hM z
  rw [hzn] at hc
  rw [htr]
  exact hc

end RTB

/-! ## The node -/

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **A4 [PROVED from A3]. Trace bound** (learner.md Lemma 5: "Every feasible `H` satisfies `tr G_j
≤ θ^{2j}(c² + jεr)` … because by the realization `tr G_{j+1} = ‖Λ_j(M)Ẑ_j‖² ≤ θ²(tr G_j + εr)`").
The frozen statement verbatim, with the frozen statement of A3 `reg_realize` as the explicit
hypothesis `H_reg_realize`. -/
theorem reg_trace_bound
    (H_reg_realize : ∀ {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
      (H : Matrix (Fin (m * r)) (Fin (m * r)) ℝ) (hA : A.PosSemidef) (hH : H.PosSemidef)
      (hdom : ∀ i : Fin m,
        QPSD (A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')))),
      ∃ (z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (T : Fin m → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
          EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r)))),
        (∀ q q', ⟪z q, z q'⟫ = A q q') ∧ (∀ a b, ⟪y a, y b⟫ = H a b) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
          ∀ i q, T i (z q) = y (finProdFinEquiv (i, q)))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
    (j : ℕ) (hj : j ≤ t) :
    (gR o t H j).trace ≤
      (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r) := by
  have hθ1 : (1 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := ObjRepT.one_le_ccpBound t
  have her : 0 ≤ ε * (o.r : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
  revert hj
  induction j with
  | zero =>
    intro _
    have e : (gR o t H 0).trace = ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, gR, sq]
    rw [e]
    simp
  | succ j ih =>
    intro hj
    exact RTB.step_arith j hθ1 her (ih (by omega))
      (RTB.trace_step H_reg_realize o hnd t hccp hε H hF j (by omega))

/-- The same theorem under the name requested by the round-1 workflow task. -/
theorem reg_trace_bound_proof
    (H_reg_realize : ∀ {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
      (H : Matrix (Fin (m * r)) (Fin (m * r)) ℝ) (hA : A.PosSemidef) (hH : H.PosSemidef)
      (hdom : ∀ i : Fin m,
        QPSD (A - Matrix.of fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')))),
      ∃ (z : Fin r → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (y : Fin (m * r) → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))))
        (T : Fin m → EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r))) →L[ℝ]
          EuclideanSpace ℝ (Option (Fin r ⊕ Fin (m * r)))),
        (∀ q q', ⟪z q, z q'⟫ = A q q') ∧ (∀ a b, ⟪y a, y b⟫ = H a b) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
          ∀ i q, T i (z q) = y (finProdFinEquiv (i, q)))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
    (j : ℕ) (hj : j ≤ t) :
    (gR o t H j).trace ≤
      (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r) :=
  reg_trace_bound H_reg_realize o hnd t hccp hε H hF j hj

end CritFPTAS.LOPerc.N
