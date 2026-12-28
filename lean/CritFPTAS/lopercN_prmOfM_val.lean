import CritFPTAS.LOPercLemmas

/-!
# loperc node M1b `prmOfM_val` (value of the parameter mirrors)

Frozen statement: `LOPercNodes.lean:497` (`CritFPTAS.LOPerc.prmOfM_val`, v1 sub-node of M1 and M2b;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to both
frozen copies); design report `formalization/reports/LOPERC-design.md` §4, §9 R2, §12.2, §13.
`may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §3 Step 4, "`lmoPercM_val`"; the mirrors `cOM`, `mkPrmM`, `prmOfM`
(`LOPercMirror.lean` §5) follow `cO`, `mkPrm`, `prmOf` (`LOPercDefs.lean` §5) operation by operation.
The v1 `mkPrmM` computes `1/⌈1/η₀⌉₊`, the v1 `mkPrm` computes `1/⌈η₀⁻¹⌉₊`; they agree by `one_div`.

## Proof

* `pmv_mkPrmM_val`: `simp only` with `val_bind`, `val_charge`, `val_pure` and the priced primitives
  (`divQ mulQ addQ castQ ceilQ clog2 addN`) evaluates the mirror to an explicit `LPrm.mk …`; a second
  `simp only [mkPrm, one_div]` unfolds the pure record (zeta) and normalizes `1 / x` to `x⁻¹` on
  both sides, which closes the goal.  This is not a kernel `rfl` on the whole record (report §9 R2);
  the whole file compiles in about 4 s through `leanq`.
* `pmv_cOM_val`: `sumF_val`, `readV_val`, `mulQ`, `val_charge`, `sqrtHiM_val` (K-LA mirror, proved),
  `maxQM_val` (proved, `LOPercLemmas`), `ceilQ`; the residual goal is closed by `rfl` (the two
  sums over `Fin o.r` agree definitionally: `fun p => o.f p * o.f p`).
* `pmv_prmOfM_val`: an explicit (propositional) instance of `val_bind`, then `rw` with the two
  lemmas, then `prmOf` by `rfl`.  A first draft used `simp only [prmOfM, val_bind, …]; rfl` and hit
  a kernel deterministic timeout: `simp` uses `val_bind` as a definitional step, so the kernel must
  check `(prmOfM o t η₀).val ≡ (mkPrmM (cOM o).val …).val`, and its lazy delta first compares the
  two `TimeM` arguments (whose times differ) before unfolding the projection.
* `prmOfM_val_proof`: the three lemmas.

Reused (exact names): `CriticalCounting.Ising.Cost.TimeM.{val_bind, val_pure, val_charge}`,
`CriticalCounting.Ising.Cost.{divQ, mulQ, addQ, castQ, ceilQ, clog2, addN}` (definitions, unfolded),
`CriticalCounting.Walks.Cost.sumF_val`, `CriticalCounting.Walks.Solve.readV_val` (old project),
`CritFPTAS.KLA.sqrtHiM_val` (`KLAMirror.lean:247`), `CritFPTAS.LOPerc.maxQM_val`
(`LOPercLemmas.lean:254`); Mathlib `one_div`.

No hypothesis beyond the frozen statement; no source input; no mirror code (the guards do not apply).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.LOPerc
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (sumF sumF_val)
open CriticalCounting.Walks.Solve (readV readV_val)

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The parameter-record mirror computes `mkPrm`**, for every `cn m r N t η₀` (no positivity
needed: `1/0 = 0⁻¹ = 0` in `ℚ`). -/
theorem pmv_mkPrmM_val (cn m r N t : ℕ) (η₀ : ℚ) :
    (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀ := by
  simp only [mkPrmM, val_bind, divQ, mulQ, addQ, castQ, ceilQ, clog2, addN, val_charge, val_pure]
  simp only [mkPrm, one_div]

/-- **The endpoint-scale mirror computes `cO`.** -/
theorem pmv_cOM_val (o : ObjRepT V d) : (cOM o).val = cO o := by
  simp only [cOM, val_bind, sumF_val, readV_val, mulQ, val_charge, sqrtHiM_val, maxQM_val, ceilQ]
  rfl

/-- **The parameter mirror computes `prmOf`.**  The bind is peeled by an explicit instance of
`val_bind` (a propositional rewrite): letting `simp` treat `val_bind` as a definitional step makes
the kernel compare `prmOfM o t η₀` with `mkPrmM (cOM o).val …` as `TimeM` values, including their
times, which ends in a deterministic timeout (report §9 R2; first draft of this file). -/
theorem pmv_prmOfM_val (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOfM o t η₀).val = prmOf o t η₀ := by
  have h : (prmOfM o t η₀).val = (mkPrmM (cOM o).val o.ent.length o.r (nH o) t η₀).val :=
    val_bind (cOM o) (fun c => mkPrmM c o.ent.length o.r (nH o) t η₀)
  rw [h, pmv_cOM_val, pmv_mkPrmM_val]
  rfl

/-- **[PROVED] (v1, sub-node of M1, M2b) M1b. Value of the parameter mirrors** (frozen statement
`CritFPTAS.LOPerc.prmOfM_val`, `LOPercNodes.lean:497`, verbatim; COMPUTABLE-SIMPLIFIED §3 Step 4:
"`lmoPercM_val`"; the v1 `mkPrmM` computes `1/⌈1/η₀⌉₊`, equal to `1/⌈η₀⁻¹⌉₊` by `one_div`; report
§9 R2: `mkPrmM` is proved by `simp only` normalization, not by `rfl` on the whole record). -/
theorem prmOfM_val_proof (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (cOM o).val = cO o ∧ (∀ cn m r N : ℕ, (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀) ∧
      (prmOfM o t η₀).val = prmOf o t η₀ :=
  ⟨pmv_cOM_val o, fun cn m r N => pmv_mkPrmM_val cn m r N t η₀, pmv_prmOfM_val o t η₀⟩

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem prmOfM_val (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (cOM o).val = cO o ∧ (∀ cn m r N : ℕ, (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀) ∧
      (prmOfM o t η₀).val = prmOf o t η₀ :=
  prmOfM_val_proof o t η₀

end Node

end CritFPTAS.LOPerc.N
