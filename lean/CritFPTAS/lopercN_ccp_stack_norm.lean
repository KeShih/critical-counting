import CritFPTAS.LOPercLemmas

/-!
# loperc node A2 `ccp_stack_norm` (CCP bounds the stacked cores)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.ccp_stack_norm`, v1, unchanged from v0);
design report `formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 3, "Let `o` be merged, `j < t`, and `V_j = [C_i]_{time κ_i = j}`. Then
`‖V_j‖ ≤ θ`.  *Proof.* Take `E = ℝ^{m_j} ⊕ ℝ` and `M_{κ_i} = e_0 e_i^T`".

## Proof

`E = EuclideanSpace ℝ (Option (Fin m))` (`m` = number of entries; `none` is the extra coordinate
`e_0`).  The key datum is the rank-one map `M κ = e_none ⟨u_κ, ·⟩` with `u_κ = e_(some i)` for an
entry `i` with key `κ` (unique by `hnd`, `ObjRepT.entry_inj`), `u_κ = 0` if there is none; so
`‖M κ‖ = ‖u_κ‖ ≤ 1` (`ContinuousLinearMap.norm_smulRight_apply`, `innerSL_apply_norm`).  The vector
is `z q = Σ_i w(i,q) e_(some i)` (as `toLp` of `Option.elim`).  Then
`(Λ_j(M) z)_p = (Σ_a V_j[p,a] w_a) e_none` (`ccpStack_layerApply`) and `Σ_q ‖z q‖² = Σ_a w_a²`
(`ccpStack_z_normSq`), and `LayerCCP` at layer `j` is the claim.
-/

namespace CritFPTAS.LOPerc.N

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The test space of A2: `ℝ^{m} ⊕ ℝ` as `EuclideanSpace ℝ (Option (Fin m))`. -/
abbrev CcpStackE (o : ObjRepT V d) : Type := EuclideanSpace ℝ (Option (Fin o.ent.length))

/-- The selector vector of a key: `e_(some i)` for an entry `i` with key `κ`, `0` if none. -/
noncomputable def ccpStackSel (o : ObjRepT V d) (κ : TKey V d) : CcpStackE o := by
  classical
  exact if h : ∃ i : Fin o.ent.length, (o.ent.get i).1 = κ then
    EuclideanSpace.single (some (Classical.choose h)) 1 else 0

/-- The key datum of A2: `M κ = e_none ⟨u_κ, ·⟩` (learner.md Lemma 3, `M_{κ_i} = e_0 e_i^T`). -/
noncomputable def ccpStackM (o : ObjRepT V d) (κ : TKey V d) : CcpStackE o →L[ℝ] CcpStackE o :=
  (innerSL ℝ (ccpStackSel o κ)).smulRight (EuclideanSpace.single none (1 : ℝ))

theorem ccpStackSel_norm_le (o : ObjRepT V d) (κ : TKey V d) : ‖ccpStackSel o κ‖ ≤ 1 := by
  unfold ccpStackSel
  split
  · rw [PiLp.norm_single, norm_one]
  · rw [norm_zero]; exact zero_le_one

/-- `‖M κ‖ ≤ 1`. -/
theorem ccpStackM_norm_le (o : ObjRepT V d) (κ : TKey V d) : ‖ccpStackM o κ‖ ≤ 1 := by
  unfold ccpStackM
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, PiLp.norm_single, norm_one,
    mul_one]
  exact ccpStackSel_norm_le o κ

/-- With distinct keys, the selector of entry `i`'s key is `e_(some i)`. -/
theorem ccpStackSel_key (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup)
    (i : Fin o.ent.length) :
    ccpStackSel o (o.ent.get i).1 = EuclideanSpace.single (some i) (1 : ℝ) := by
  have hex : ∃ i' : Fin o.ent.length, (o.ent.get i').1 = (o.ent.get i).1 := ⟨i, rfl⟩
  unfold ccpStackSel
  rw [dif_pos hex, o.entry_inj hnd (Classical.choose_spec hex)]

/-- With distinct keys, `M (key i) x = x(some i) e_none`. -/
theorem ccpStackM_key (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup)
    (i : Fin o.ent.length) (x : CcpStackE o) :
    ccpStackM o (o.ent.get i).1 x = x (some i) • EuclideanSpace.single none (1 : ℝ) := by
  simp only [ccpStackM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ccpStackSel_key o hnd i, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The test vector family: `z q = Σ_i w(i,q) e_(some i)`. -/
noncomputable def ccpStackZ (o : ObjRepT V d) (w : Fin (nH o) → ℝ) (q : Fin o.r) : CcpStackE o :=
  WithLp.toLp 2 (fun x => Option.elim x 0 (fun i => w (finProdFinEquiv (i, q))))

theorem ccpStack_divNat (m r : ℕ) (i : Fin m) (q : Fin r) :
    (finProdFinEquiv (i, q)).divNat = i := by
  have h := finProdFinEquiv.symm_apply_apply (i, q)
  rw [finProdFinEquiv_symm_apply] at h
  exact (Prod.mk.inj h).1

theorem ccpStack_modNat (m r : ℕ) (i : Fin m) (q : Fin r) :
    (finProdFinEquiv (i, q)).modNat = q := by
  have h := finProdFinEquiv.symm_apply_apply (i, q)
  rw [finProdFinEquiv_symm_apply] at h
  exact (Prod.mk.inj h).2

/-- The stacked cores at `(i,q)` are the real cores. -/
theorem ccpStack_vmatR (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (i : Fin o.ent.length)
    (q : Fin o.r) : vmatR o j p (finProdFinEquiv (i, q)) = o.cores j i p q := by
  simp only [vmatR, vmat, ccpStack_divNat, ccpStack_modNat, KLA.coreQ, ObjRepT.cores]
  split_ifs <;> simp [Matrix.map_apply]

/-- `Σ_a V_j[p,a] w_a = Σ_i Σ_q C_{j,i}[p,q] w(i,q)`. -/
theorem ccpStack_row (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (w : Fin (nH o) → ℝ) :
    ∑ a, vmatR o j p a * w a =
      ∑ i, ∑ q, o.cores j i p q * w (finProdFinEquiv (i, q)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [ccpStack_vmatR]

/-- **The layer map on the test data**: `(Λ_j(M) z)_p = (Σ_a V_j[p,a] w_a) e_none`. -/
theorem ccpStack_layerApply (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (j : ℕ)
    (w : Fin (nH o) → ℝ) (p : Fin o.r) :
    o.layerApply j (ccpStackM o) (ccpStackZ o w) p =
      (∑ a, vmatR o j p a * w a) • EuclideanSpace.single none (1 : ℝ) := by
  rw [ccpStack_row, Finset.sum_smul]
  simp only [ObjRepT.layerApply, ccpStackM_key o hnd, Finset.sum_smul, smul_smul]
  rfl

/-- `‖c e_none‖² = c²`. -/
theorem ccpStack_normSq_single (o : ObjRepT V d) (c : ℝ) :
    ‖(c • EuclideanSpace.single none (1 : ℝ) : CcpStackE o)‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

/-- `Σ_q ‖z q‖² = Σ_a w_a²`. -/
theorem ccpStack_z_normSq (o : ObjRepT V d) (w : Fin (nH o) → ℝ) :
    ∑ q, ‖ccpStackZ o w q‖ ^ 2 = ∑ a, w a ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option, ccpStackZ,
    Option.elim]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- **[PROVED] A2. CCP bounds the stacked cores** (learner.md Lemma 3: "Let `o` be merged, `j < t`,
and `V_j = [C_i]_{time κ_i = j}`. Then `‖V_j‖ ≤ θ`.  *Proof.* Take `E = ℝ^{m_j} ⊕ ℝ` and
`M_{κ_i} = e_0 e_i^T`").  (Statement verbatim from `LOPercNodes.lean`, `ccp_stack_norm`.) -/
theorem ccp_stack_norm_proof (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) (j : ℕ) (hj : j < t) (w : Fin (nH o) → ℝ) :
    ∑ p, (∑ a, vmatR o j p a * w a) ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ a, w a ^ 2 := by
  have h := hccp j hj (CcpStackE o) (ccpStackM o) (ccpStackM_norm_le o) (ccpStackZ o w)
  simp only [ccpStack_layerApply o hnd, ccpStack_normSq_single, ccpStack_z_normSq] at h
  exact h

/-- **[PROVED] A2**, under the node's name (for the assembly file's `exact
CritFPTAS.LOPerc.N.ccp_stack_norm`); statement verbatim from `LOPercNodes.lean`. -/
theorem ccp_stack_norm (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) (j : ℕ) (hj : j < t) (w : Fin (nH o) → ℝ) :
    ∑ p, (∑ a, vmatR o j p a * w a) ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ a, w a ^ 2 :=
  ccp_stack_norm_proof o hnd t hccp j hj w

end CritFPTAS.LOPerc.N
