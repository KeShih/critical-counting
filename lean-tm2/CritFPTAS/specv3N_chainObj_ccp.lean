import CritFPTAS.SpecV3NonVac

/-!
# SPEC-V3 round 1, node C1: `chainObj_ccp`

Frozen statement: `SpecV3.chainObj_ccp` (`SpecV3Nodes.lean:62`; design report
`formalization/reports/SPECV3-design.md` §11.3–§11.4).  `may_assume`: none.

The chain objective `chainObj κ t` (width `1`, one entry of core `1` at every layer `j < t`, keys
`(j, κ.2)`, `f = e = 1`) has, at every layer `j < t`, the layer map `z ↦ M_{(j, κ.2)} z`
(`chainObj_ccp_layerApply`), so it is `LayerCCP` at level `t` (an ℓ²-contraction is within
`θ_t ≥ 1`); on the identity datum on `ℝ` with `u = v = 1` every aggregate is `1`
(`chainObj_ccp_agg_id`), so its value is `1` and its optimum is `≥ 1`.

Imports only the sorry-free `SpecV3NonVac` (never the skeleton `SpecV3Nodes`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace SpecV3N

open SpecV3

variable {d : ℕ}

/-- The width of the chain objective is `1` (definitional). -/
theorem chainObj_ccp_r {V : Type} (κ : TKey V d) (t : ℕ) : (chainObj κ t).r = 1 := rfl

/-- The entries of the chain objective: entry `i` has key `(i, κ.2)` and core `1`. -/
theorem chainObj_ccp_get {V : Type} (κ : TKey V d) (t : ℕ) (i : Fin (chainObj κ t).ent.length) :
    (chainObj κ t).ent.get i = (((i : ℕ), κ.2), fun _ _ => 1) := by
  rw [List.get_eq_getElem]
  simp only [chainObj, List.getElem_map, List.getElem_range]
  rfl

/-- The number of entries of the chain objective is `t`. -/
theorem chainObj_ccp_length {V : Type} (κ : TKey V d) (t : ℕ) : (chainObj κ t).ent.length = t := by
  show ((List.range t).map fun j => (((j, κ.2) : TKey V d),
    (fun _ _ => 1 : Matrix (Fin 1) (Fin 1) ℚ))).length = t
  rw [List.length_map, List.length_range]

/-- **Key lemma.** At a layer `j < t` the layer map of the chain objective is the single key
operator `M_{(j, κ.2)}` (summed over the one index `q`). -/
theorem chainObj_ccp_layerApply {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) {j : ℕ}
    (hj : j < t) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (z : Fin (chainObj κ t).r → E) (p : Fin (chainObj κ t).r) :
    (chainObj κ t).layerApply j M z p = ∑ q, M (j, κ.2) (z q) := by
  have hjl : j < (chainObj κ t).ent.length := by rw [chainObj_ccp_length]; exact hj
  unfold ObjRepT.layerApply
  rw [Finset.sum_eq_single ⟨j, hjl⟩]
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold ObjRepT.cores
    rw [chainObj_ccp_get, if_pos rfl, Matrix.map_apply, Rat.cast_one, one_smul]
  · intro i _ hi
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
    unfold ObjRepT.cores
    rw [chainObj_ccp_get, if_neg hne, Matrix.zero_apply, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The chain objective is `LayerCCP` at level `t`.** -/
theorem chainObj_ccp_layerCCP {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    (chainObj κ t).LayerCCP t := by
  intro j hj E _ _ M hM z
  simp only [chainObj_ccp_layerApply κ t hj M z]
  show ∑ _p : Fin 1, ‖∑ q : Fin 1, M (j, κ.2) (z q)‖ ^ 2 ≤
    (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p : Fin 1, ‖z p‖ ^ 2
  simp only [Fin.sum_univ_one]
  have hθ : (1 : ℝ) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 := one_le_pow₀ (ObjRepT.one_le_ccpBound t)
  have key : ∀ w : E, ‖M (j, κ.2) w‖ ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2 := by
    intro w
    have h1 : ‖M (j, κ.2) w‖ ≤ ‖w‖ :=
      ((M _).le_of_opNorm_le (hM _) _).trans (by rw [one_mul])
    have h2 : ‖M (j, κ.2) w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (le_mul_of_one_le_left (by positivity) hθ)
  exact key _

/-- On the identity datum on `ℝ` with `u = 1`, every aggregate of the chain objective up to layer
`t` is the all-ones vector. -/
theorem chainObj_ccp_agg_id {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    ∀ j ≤ t, agg (chainObj κ t).cores (chainObj κ t).fR
      ((chainObj κ t).keyOps fun _ => ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) j = fun _ => 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    funext p
    show ((1 : ℚ) : ℝ) • (1 : ℝ) = 1
    rw [Rat.cast_one, one_smul]
  | succ j ih =>
    intro hj
    rw [ObjRepT.agg_succ_eq_layerApply, ih (Nat.le_of_succ_le hj)]
    funext p
    rw [chainObj_ccp_layerApply κ t (Nat.lt_of_succ_le hj)]
    show ∑ _q : Fin 1, ContinuousLinearMap.id ℝ ℝ (1 : ℝ) = 1
    rw [Fin.sum_univ_one, ContinuousLinearMap.id_apply]

/-- The value of the chain objective at level `t` on the identity datum with `u = v = 1` is `1`. -/
theorem chainObj_ccp_valT_id {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    (chainObj κ t).valT t (fun _ => ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) 1 = 1 := by
  unfold ObjRepT.valT mpObjective
  rw [chainObj_ccp_agg_id κ t t le_rfl]
  show ⟪(1 : ℝ), ∑ _p : Fin 1, ((1 : ℚ) : ℝ) • (1 : ℝ)⟫ = 1
  rw [Fin.sum_univ_one, Rat.cast_one, one_smul, real_inner_self_eq_norm_sq, norm_one, one_pow]

/-- **The chain objective has optimum `≥ 1` at level `t`** (pattern of
`AlgTVac.one_le_optT_rootObj`). -/
theorem chainObj_ccp_one_le_optT {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    1 ≤ (chainObj κ t).optT t := by
  have hU : UnitData (1 : ℝ) 1 (fun _ : TKey V d => ContinuousLinearMap.id ℝ ℝ) :=
    ⟨by simp, by simp, fun _ => ContinuousLinearMap.norm_id_le⟩
  have h := (chainObj κ t).le_optT t ((chainObj κ t).valT_mem_unitVals t hU)
  rwa [chainObj_ccp_valT_id] at h

/-- **C1. The chain objective is `LayerCCP` at level `t` with optimum `≥ 1`** (statement review v1,
P4: "No NonVac node shows that the CCP-conditional accuracy clause has content at `t ≥ 1` … add a
width-1 objective with core 1 … which is `LayerCCP` … with `optT ≥ 1`"; here at every level `t`).
Type verbatim the frozen `SpecV3.chainObj_ccp` (`SpecV3Nodes.lean:62`). -/
theorem chainObj_ccp_proof {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    (chainObj κ t).LayerCCP t ∧ 1 ≤ (chainObj κ t).optT t :=
  ⟨chainObj_ccp_layerCCP κ t, chainObj_ccp_one_le_optT κ t⟩

/-- The node theorem under the name used by the assembly plan (design report §11.5:
`SpecV3.chainObj_ccp κ t := SpecV3N.chainObj_ccp κ t`). -/
theorem chainObj_ccp {V : Type} [DecidableEq V] (κ : TKey V d) (t : ℕ) :
    (chainObj κ t).LayerCCP t ∧ 1 ≤ (chainObj κ t).optT t :=
  chainObj_ccp_proof κ t

end SpecV3N

end CritFPTAS
