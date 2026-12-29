import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-C2 `layerCCP_bsum`

Frozen statement: `ContactAsmNodes.lean:122` (`CritFPTAS.ContactAsm.layerCCP_bsum`);
design report `formalization/reports/CONTACTASM-design.md` §4. `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED.md:606 `ccp_bsum`; learner.md:374 Lemma 2(d), "block sums preserve
the contractive-chain property".

## Proof

Block-diagonal argument, mirroring `ObjRepT.agg_bsum` (`IntegT4Sum.lean:60`): the layer map
`layerApply` of `bsum a b` splits along `Fin.castAdd`/`Fin.natAdd` into `a`'s layer map on the
first block and `b`'s on the second, because the block embeddings `blk₁`/`blk₂` are supported
only on their own diagonal block (`Fin.addCases_left`, `Fin.addCases_right`). Given that split,
`Fin.sum_univ_add` turns the sum defining CCP for `bsum a b` into the sum of the two CCP sums for
`a` and `b`, each bounded via the hypotheses `a.LayerCCP t`, `b.LayerCCP t`.

**Reuse.** `ObjRepT.bsum`, `ObjRepT.blk₁`, `ObjRepT.blk₂`, `ObjRepT.bsum_ent`, `ObjRepT.coreAt`,
`ObjRepT.coreAt_apply` (`IntegT4Sum.lean`, transitively imported via `ContactAsmDefsNodes`);
`ObjRepT.layerApply`, `ObjRepT.LayerCCP` (`SpecV3Defs.lean`, same import chain). Negative search:
no existing `layerApply_bsum` lemma anywhere under `lean/CritFPTAS` (`grep -rn
"layerApply_bsum\|layerApply.*bsum" .` empty before this file). The merge analogue
`CritFPTAS.LOPerc.N.layerApply_eq_list_sum` (`lopercN_layerCCP_merge.lean:28`) rewrites
`layerApply` as a list sum via `o.ent.get`; here we instead unfold `layerApply`/`cores` directly
and compute with `Fin.sum_univ_add`, so that extra import is not needed (kept to "import only
`ContactAsmDefsNodes`" per `ContactAsmNodes.lean`'s stated convention).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

open Finset
open scoped RealInnerProductSpace

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The layer map of any objective as a list sum over its entries**, mirroring
`ObjRepT.agg_succ_eq` (`SpecV3Defs.lean` uses the same identity for the recursive `agg`; here for
the arbitrary vector `z` fed to one layer step). Proved exactly as `agg_succ_eq`:
`Fin.sum_univ_fun_getElem` turns the list-sum `(o.ent.map f).sum` into the `Fin`-indexed sum
`∑ i, f (o.ent[i])`, which is definitionally `layerApply`'s defining sum since
`o.cores j i = ObjRepT.coreAt j (o.ent.get i)` holds by `rfl`. -/
theorem layerApply_eq_list_sum (o : ObjRepT V d) (j : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin o.r → E) (p : Fin o.r) :
    o.layerApply j M z p = (o.ent.map fun e => ∑ q, ObjRepT.coreAt j e p q • M e.1 (z q)).sum := by
  show ∑ i, ∑ q, o.cores j i p q • M (o.ent.get i).1 (z q) = _
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  congr 2

/-- **The layer map of a block sum splits blockwise**: on the first block it is `a`'s layer map
(fed with the restriction of `z` to the first block), on the second block `b`'s. Mirrors
`ObjRepT.agg_bsum` (`IntegT4Sum.lean:60`), replacing the recursive `agg` by the one-step
`layerApply` and `layerApply_eq_list_sum` above in place of `agg_succ_eq`. -/
theorem layerApply_bsum (a b : ObjRepT V d) (j : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin (a.r + b.r) → E) :
    (∀ p : Fin a.r, (ObjRepT.bsum a b).layerApply j M z (Fin.castAdd b.r p) =
        a.layerApply j M (fun q => z (Fin.castAdd b.r q)) p) ∧
      ∀ q : Fin b.r, (ObjRepT.bsum a b).layerApply j M z (Fin.natAdd a.r q) =
        b.layerApply j M (fun q' => z (Fin.natAdd a.r q')) q := by
  constructor
  · intro p
    refine (layerApply_eq_list_sum (ObjRepT.bsum a b) j M z (Fin.castAdd b.r p)).trans ?_
    erw [ObjRepT.bsum_ent, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : ∀ e : TKey V d × Matrix (Fin a.r) (Fin a.r) ℚ,
        (fun e => ∑ q, ObjRepT.coreAt j e (Fin.castAdd b.r p) q • M e.1 (z q))
            ((fun e => (e.1, ObjRepT.blk₁ (rb := b.r) e.2)) e) =
          ∑ q, ObjRepT.coreAt j e p q • M e.1 (z (Fin.castAdd b.r q)) := by
      intro e
      show ∑ q : Fin (a.r + b.r), ObjRepT.coreAt j (e.1, ObjRepT.blk₁ (rb := b.r) e.2)
          (Fin.castAdd b.r p) q • M e.1 (z q) = _
      erw [Fin.sum_univ_add]
      simp only [ObjRepT.coreAt_apply, ObjRepT.blk₁, Fin.addCases_left, Fin.addCases_right]
      simp
    have h2 : ∀ e : TKey V d × Matrix (Fin b.r) (Fin b.r) ℚ,
        (fun e => ∑ q, ObjRepT.coreAt j e (Fin.castAdd b.r p) q • M e.1 (z q))
            ((fun e => (e.1, ObjRepT.blk₂ (ra := a.r) e.2)) e) = (0 : E) := by
      intro e
      show ∑ q : Fin (a.r + b.r), ObjRepT.coreAt j (e.1, ObjRepT.blk₂ (ra := a.r) e.2)
          (Fin.castAdd b.r p) q • M e.1 (z q) = 0
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [ObjRepT.coreAt_apply, ObjRepT.blk₂]
    calc _ = (List.map (fun e => ∑ q, ObjRepT.coreAt j e p q • M e.1 (z (Fin.castAdd b.r q)))
            a.ent).sum + (List.map (fun _ => (0 : E)) b.ent).sum := by
          congr 2
          · exact List.map_congr_left fun e _ => h1 e
          · exact List.map_congr_left fun e _ => h2 e
      _ = a.layerApply j M (fun q => z (Fin.castAdd b.r q)) p := by
          rw [← layerApply_eq_list_sum]; simp
  · intro q
    refine (layerApply_eq_list_sum (ObjRepT.bsum a b) j M z (Fin.natAdd a.r q)).trans ?_
    erw [ObjRepT.bsum_ent, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : ∀ e : TKey V d × Matrix (Fin a.r) (Fin a.r) ℚ,
        (fun e => ∑ q', ObjRepT.coreAt j e (Fin.natAdd a.r q) q' • M e.1 (z q'))
            ((fun e => (e.1, ObjRepT.blk₁ (rb := b.r) e.2)) e) = (0 : E) := by
      intro e
      show ∑ q' : Fin (a.r + b.r), ObjRepT.coreAt j (e.1, ObjRepT.blk₁ (rb := b.r) e.2)
          (Fin.natAdd a.r q) q' • M e.1 (z q') = 0
      refine Finset.sum_eq_zero fun q' _ => ?_
      simp [ObjRepT.coreAt_apply, ObjRepT.blk₁]
    have h2 : ∀ e : TKey V d × Matrix (Fin b.r) (Fin b.r) ℚ,
        (fun e => ∑ q', ObjRepT.coreAt j e (Fin.natAdd a.r q) q' • M e.1 (z q'))
            ((fun e => (e.1, ObjRepT.blk₂ (ra := a.r) e.2)) e) =
          ∑ q', ObjRepT.coreAt j e q q' • M e.1 (z (Fin.natAdd a.r q')) := by
      intro e
      show ∑ q' : Fin (a.r + b.r), ObjRepT.coreAt j (e.1, ObjRepT.blk₂ (ra := a.r) e.2)
          (Fin.natAdd a.r q) q' • M e.1 (z q') = _
      erw [Fin.sum_univ_add]
      simp only [ObjRepT.coreAt_apply, ObjRepT.blk₂, Fin.addCases_left, Fin.addCases_right]
      simp
    calc _ = (List.map (fun _ => (0 : E)) a.ent).sum + (List.map (fun e => ∑ q',
            ObjRepT.coreAt j e q q' • M e.1 (z (Fin.natAdd a.r q'))) b.ent).sum := by
          congr 2
          · exact List.map_congr_left fun e _ => h1 e
          · exact List.map_congr_left fun e _ => h2 e
      _ = b.layerApply j M (fun q' => z (Fin.natAdd a.r q')) q := by
          rw [← layerApply_eq_list_sum]; simp

/-- **CA-C2 `layerCCP_bsum`** (`ContactAsmNodes.lean:122`; COMPUTABLE-SIMPLIFIED.md:606
`ccp_bsum`; learner.md:374 Lemma 2(d)): block sums preserve the contractive-chain property.

The body is proved as `key` with the width spelled explicitly as `a.r + b.r` (matching
`layerApply_bsum`'s own signature) rather than as `(ObjRepT.bsum a b).r`: although the two are
defeq (`ObjRepT.bsum`'s first field is `rfl`-equal to `a.r + b.r`), `rw`/`simp`'s syntactic
matching (unlike `exact`'s `isDefEq` check) does not unfold the structure projection, so writing
the final calc step directly against a binder of type `Fin (ObjRepT.bsum a b).r → E` makes
`rw [Fin.sum_univ_add]` fail to find its pattern. Isolating the explicit-width statement as `key`
and closing the node with a single `exact key` (an `isDefEq` check, not a rewrite) avoids this. -/
theorem layerCCP_bsum_proof {V : Type} [DecidableEq V] (a b : ObjRepT V d) (t : ℕ) :
    a.LayerCCP t → b.LayerCCP t → (ObjRepT.bsum a b).LayerCCP t := by
  intro ha hb
  have key : ∀ j < t, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (M : TKey V d → E →L[ℝ] E), (∀ κ, ‖M κ‖ ≤ 1) → ∀ z : Fin (a.r + b.r) → E,
      ∑ p : Fin (a.r + b.r), ‖(ObjRepT.bsum a b).layerApply j M z p‖ ^ 2 ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, ‖z p‖ ^ 2 := by
    intro j hj E _ _ M hM z
    obtain ⟨h1, h2⟩ := layerApply_bsum a b j M z
    have e1 : ∑ p : Fin a.r, ‖(ObjRepT.bsum a b).layerApply j M z (Fin.castAdd b.r p)‖ ^ 2 ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, ‖z (Fin.castAdd b.r p)‖ ^ 2 := by
      have hcp := ha j hj E M hM (fun q => z (Fin.castAdd b.r q))
      simpa only [h1] using hcp
    have e2 : ∑ q : Fin b.r, ‖(ObjRepT.bsum a b).layerApply j M z (Fin.natAdd a.r q)‖ ^ 2 ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ q, ‖z (Fin.natAdd a.r q)‖ ^ 2 := by
      have hcp := hb j hj E M hM (fun q => z (Fin.natAdd a.r q))
      simpa only [h2] using hcp
    calc ∑ p : Fin (a.r + b.r), ‖(ObjRepT.bsum a b).layerApply j M z p‖ ^ 2
        = ∑ p : Fin a.r, ‖(ObjRepT.bsum a b).layerApply j M z (Fin.castAdd b.r p)‖ ^ 2 +
            ∑ q : Fin b.r, ‖(ObjRepT.bsum a b).layerApply j M z (Fin.natAdd a.r q)‖ ^ 2 :=
          Fin.sum_univ_add _
      _ ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, ‖z (Fin.castAdd b.r p)‖ ^ 2 +
            (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ q, ‖z (Fin.natAdd a.r q)‖ ^ 2 := add_le_add e1 e2
      _ = (1 + 1 / ((t : ℝ) + 1)) ^ 2 *
            (∑ p, ‖z (Fin.castAdd b.r p)‖ ^ 2 + ∑ q, ‖z (Fin.natAdd a.r q)‖ ^ 2) := by ring
      _ = (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p : Fin (a.r + b.r), ‖z p‖ ^ 2 := by
          rw [show (∑ p : Fin a.r, ‖z (Fin.castAdd b.r p)‖ ^ 2) +
                ∑ q : Fin b.r, ‖z (Fin.natAdd a.r q)‖ ^ 2 = ∑ p : Fin (a.r + b.r), ‖z p‖ ^ 2 from
              (Fin.sum_univ_add (fun p : Fin (a.r + b.r) => ‖z p‖ ^ 2)).symm]
  exact key

/-- The node under its frozen name. -/
theorem layerCCP_bsum {V : Type} [DecidableEq V] (a b : ObjRepT V d) (t : ℕ) :
    a.LayerCCP t → b.LayerCCP t → (ObjRepT.bsum a b).LayerCCP t :=
  layerCCP_bsum_proof a b t

end CritFPTAS.ContactAsm
