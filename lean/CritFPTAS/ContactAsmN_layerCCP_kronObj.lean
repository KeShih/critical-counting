import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM, node CA-C1 (`layerCCP_kronObj`)

Design log `formalization/reports/CONTACTASM-design.md` §4. Statement location
`ContactAsmNodes.lean:115`; proposition `P_layerCCP_kronObj` (`ContactAsmDefsNodes.lean:147`).

**CA-C1** (COMPUTABLE-SIMPLIFIED.md:606 `ccp_kronObj`; learner.md:367 Lemma 2(b)): contracting
known contractions preserves the contractive-chain property.

Report §11 hint: `projU` keeps the time, so `(kronObj τ o).layerApply j M z` at a
`finProdFinEquiv (p, c)` index equals the layer map of `o` at `M' κ = tensorOp (M (τ.projU κ)) (τ.A
κ)` on `TSp E τ.r`, component `c`, applied to `z' q := toLp 2 (fun c' => z (finProdFinEquiv (q,
c')))` (`layerApply_kronObj`); `‖M' κ‖ ≤ 1` since `IsContrQ (τ.A κ)` (`I4.norm_tensorOp_le`,
`IntegT4Tensor.lean:84`). May assume: none.

`I4.kEq τ o` below is `finProdFinEquiv`, reascribed (once, in its own `def`, where full elaboration
can see `(kronObj τ o).r` and `o.r * τ.r` are definitionally the same) at the codomain
`Fin (kronObj τ o).r` — the type `LayerCCP` forces on `z` at the call site. Phrasing the whole
argument through the one named equiv `kEq τ o` (never bare `finProdFinEquiv`) keeps every later
`rw`/`Equiv.sum_comp` step a syntactic match, since `rw`'s matcher does not itself unfold `kronObj`
to see `(kronObj τ o).r = o.r * τ.r`.

## Reuse

* `I4.kronObj`, `I4.kronObj_ent`, `I4.kronQ`, `I4.tensorOp`, `I4.tensorOp_apply`,
  `I4.tsp_list_sum_apply`, `I4.tsp_sum_apply` — `IntegT4Contract.lean`, `IntegT4Tensor.lean`.
* `I4.norm_tensorOp_le` — `IntegT4Tensor.lean:84`, exactly the hinted contraction fact.
* `ObjRepT.coreAt`, `ObjRepT.coreAt_apply` — `IntegT4Sum.lean`.
* `ObjRepT.LayerCCP`, `ObjRepT.layerApply`, `PiLp.norm_sq_eq_of_L2` — `SpecV3Defs.lean`.
* Negative search: no existing `layerApply_kronObj`/`layerCCP_kronObj` lemma anywhere in
  `CritFPTAS` or `CriticalCounting` (`grep -rn "layerApply_kronObj\|layerCCP_kronObj"`); the
  `agg_kronObj` identity of `IntegT4Contract.lean` is specific to the aggregate built from `τ.ops
  M` (needed there for `valT_kronObj`), not to an arbitrary layer datum `M`, so it is adapted
  rather than reused directly: `layerApply_kronObj` below redoes the same `finProdFinEquiv`
  reindexing for a free `M`, which is what `LayerCCP` (universally quantified over `M`) requires.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace ObjRepT

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One layer map as a sum over the entry list**, for an arbitrary vector `z` (not necessarily
an aggregate): the same unfolding as `agg_succ_eq` (`IntegT4Sum.lean:40`), which goes through
`Fin.sum_univ_fun_getElem` and never uses that its vector argument came from `agg`. -/
theorem layerApply_eq_sum (o : ObjRepT V d) (j : ℕ) (M : TKey V d → E →L[ℝ] E)
    (z : Fin o.r → E) (p : Fin o.r) :
    o.layerApply j M z p =
      (o.ent.map fun e => ∑ q, coreAt j e p q • M e.1 (z q)).sum := by
  show (∑ i, ∑ q, o.cores j i p q • M (o.ent.get i).1 (z q)) = _
  rw [← Fin.sum_univ_fun_getElem]
  rfl

end ObjRepT

namespace I4

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`finProdFinEquiv`, reascribed at `Fin (kronObj τ o).r`** (definitionally `Fin (o.r *
τ.r)`): fixes the index type once and for all, so every later proof can apply `z :
Fin (kronObj τ o).r → E` directly, with no further defeq-crossing visible to `rw`. -/
def kEq (τ : JTerm V d) (o : ObjRepT V d) : Fin o.r × Fin τ.r ≃ Fin (kronObj τ o).r :=
  finProdFinEquiv

/-- **The layer map of `kronObj` reindexed through `kEq`**: the same reindexing as `agg_kronObj`
(`IntegT4Contract.lean:218`), one layer, for an arbitrary layer datum `M` (not just `τ.ops M`). -/
theorem layerApply_kronObj (τ : JTerm V d) (o : ObjRepT V d) (j : ℕ)
    (M : TKey V d → E →L[ℝ] E) (z : Fin (kronObj τ o).r → E) (p : Fin o.r) (c : Fin τ.r) :
    (kronObj τ o).layerApply j M z (kEq τ o (p, c)) =
      (o.layerApply j (fun κ => tensorOp (M (τ.projU κ)) (τ.A κ))
          (fun q => (WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp E τ.r)) p) c := by
  show (kronObj τ o).layerApply j M z (finProdFinEquiv (p, c)) =
      (o.layerApply j (fun κ => tensorOp (M (τ.projU κ)) (τ.A κ))
          (fun q => (WithLp.toLp 2 (fun c' => z (finProdFinEquiv (q, c'))) : TSp E τ.r)) p) c
  have hL := ObjRepT.layerApply_eq_sum (kronObj τ o) j M z (finProdFinEquiv (p, c))
  have hR := ObjRepT.layerApply_eq_sum o j (fun κ => tensorOp (M (τ.projU κ)) (τ.A κ))
    (fun q => (WithLp.toLp 2 (fun c' => z (finProdFinEquiv (q, c'))) : TSp E τ.r)) p
  rw [hL, hR, kronObj_ent]
  erw [List.map_map]
  rw [tsp_list_sum_apply]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  show (∑ Q, ObjRepT.coreAt j (τ.projU e.1, kronQ e.2 (τ.A e.1))
        (finProdFinEquiv (p, c)) Q • M (τ.projU e.1) (z Q)) =
      (∑ q, ObjRepT.coreAt j e p q • tensorOp (M (τ.projU e.1)) (τ.A e.1)
          (WithLp.toLp 2 fun c' => z (finProdFinEquiv (q, c')))).ofLp c
  rw [tsp_sum_apply]
  rw [show (∑ Q, ObjRepT.coreAt j (τ.projU e.1, kronQ e.2 (τ.A e.1))
        (finProdFinEquiv (p, c)) Q • M (τ.projU e.1) (z Q))
      = ∑ q, ∑ c', ObjRepT.coreAt j (τ.projU e.1, kronQ e.2 (τ.A e.1))
          (finProdFinEquiv (p, c)) (finProdFinEquiv (q, c')) •
          M (τ.projU e.1) (z (finProdFinEquiv (q, c')))
      from by rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [PiLp.smul_apply, tensorOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [PiLp.toLp_apply, smul_smul]
  congr 1
  rw [ObjRepT.coreAt_apply, ObjRepT.coreAt_apply]
  have ht : (τ.projU e.1).1 = e.1.1 := rfl
  show (if (τ.projU e.1).1 = j then
        (((kronQ e.2 (τ.A e.1)) (finProdFinEquiv (p, c)) (finProdFinEquiv (q, c')) : ℚ) : ℝ)
      else 0) =
    (if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0) * ((τ.A e.1 c c' : ℚ) : ℝ)
  rw [ht]
  by_cases h : e.1.1 = j
  · simp [h, kronQ, Equiv.symm_apply_apply]
  · simp [h]

end I4

/-! ## The node -/

namespace ContactAsm

open CritFPTAS.I4

variable {d : ℕ}

/-- **CA-C1** (COMPUTABLE-SIMPLIFIED.md:606 `ccp_kronObj`; learner.md:367 Lemma 2(b)): contracting
known contractions preserves the contractive-chain property. -/
theorem layerCCP_kronObj_proof {V : Type} [DecidableEq V] (τ : JTerm V d) :
    (∀ κ, IsContrQ (τ.A κ)) → ∀ (o : ObjRepT V d) (t : ℕ), o.LayerCCP t →
      (kronObj τ o).LayerCCP t := by
  intro hA o t ho j hj F _ _ M hM z
  have hM' : ∀ κ, ‖I4.tensorOp (M (τ.projU κ)) (τ.A κ)‖ ≤ 1 := fun κ =>
    I4.norm_tensorOp_le (hM _) (hA κ)
  have key := ho j hj (TSp F τ.r) (fun κ => I4.tensorOp (M (τ.projU κ)) (τ.A κ)) hM'
    (fun q => (WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp F τ.r))
  have hL : ∀ p : Fin o.r,
      ‖o.layerApply j (fun κ => I4.tensorOp (M (τ.projU κ)) (τ.A κ))
          (fun q => (WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp F τ.r)) p‖ ^ 2 =
      ∑ c, ‖(kronObj τ o).layerApply j M z (kEq τ o (p, c))‖ ^ 2 := by
    intro p
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun c _ => by rw [layerApply_kronObj]
  have hz : ∀ q : Fin o.r,
      ‖(WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp F τ.r)‖ ^ 2 =
      ∑ c', ‖z (kEq τ o (q, c'))‖ ^ 2 := by
    intro q; rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ p, ‖(kronObj τ o).layerApply j M z p‖ ^ 2
      = ∑ p : Fin o.r, ∑ c : Fin τ.r,
          ‖(kronObj τ o).layerApply j M z (kEq τ o (p, c))‖ ^ 2 := by
        rw [← (kEq τ o).sum_comp, Fintype.sum_prod_type]
    _ = ∑ p : Fin o.r,
          ‖o.layerApply j (fun κ => I4.tensorOp (M (τ.projU κ)) (τ.A κ))
              (fun q => (WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp F τ.r))
              p‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ => (hL p).symm
    _ ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 *
          ∑ q, ‖(WithLp.toLp 2 (fun c' => z (kEq τ o (q, c'))) : TSp F τ.r)‖ ^ 2 := key
    _ = (1 + 1 / ((t : ℝ) + 1)) ^ 2 *
          ∑ q : Fin o.r, ∑ c' : Fin τ.r, ‖z (kEq τ o (q, c'))‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun q _ => hz q]
    _ = (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
        rw [← (kEq τ o).sum_comp, Fintype.sum_prod_type]

end ContactAsm

/-! ## Splice check: the node statement is its proposition -/

example {d : ℕ} : CritFPTAS.ContactAsm.P_layerCCP_kronObj (d := d) :=
  @CritFPTAS.ContactAsm.layerCCP_kronObj_proof d

end CritFPTAS
