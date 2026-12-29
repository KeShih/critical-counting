import CritFPTAS.SpecV3Defs
import CritFPTAS.SpecV3Endpoint
import CritFPTAS.AlgTVac
import CritFPTAS.PropositionAll

/-!
# SPEC-V3, part 3: non-vacuity of the V3 specifications (GAPS P16)

Design and frozen hashes: `formalization/reports/SPECV3-design.md`.
Source: `reports/simplify/COMPUTABLE-SIMPLIFIED.md` §3 Step 1, "Non-vacuity checks (P16):
`LOT.linOracleMin` satisfies `LinOracleSpecCCP`; the zero oracle does not, since `rootObj` is
`LayerCCP`; the CCP clause is satisfiable (by CONTACT-ASM, or `contactIntMin` plus learner.md
Lemma 1)".

## Satisfiable by witnesses

* `linOracleSpecCCP_linOracleMin` — the frozen minimal-size oracle.
* `exists_compressSpecTAt` — the I5 witness (`I5.exists_compressSpecT`), at every constants.
* `contactIntSpecTAt_normCI`, `exists_contactIntSpecTAt` — **the CCP clause is satisfiable**: any
  `ContactIntSpecT` procedure (e.g. the I4 witness) followed by the **layer normalization**
  `ObjRepT.normCCP` (divide every core by `2^K`, multiply the final vector by `2^{K t}`,
  `K = 4 · size`) meets `ContactIntSpecTAt` at every constants: the value at level `t` is unchanged
  (`valT_normCCP`), every layer map has ℓ² norm `≤ 1` (`layerCCP_normCCP`), and the size grows
  polynomially (`size_normCCP_le`).  This replaces "learner.md Lemma 1" (MPS objectives are
  contractive) by an elementary rescaling; see judgment call J3 of the design report for what this
  says about the content of the CCP clause (scale, not accuracy).
* `exists_precFamSpecV3` — constant families.
* `v3_specs_satisfiable` — the four V3 specs at once, at every table constants.

## Trivial witnesses excluded

* `layerCCP_rootObj`, `not_linOracleSpecCCP_zero` — the zero oracle fails on the root objective,
  which is `LayerCCP` at every `t`.
* `not_layerCCP_twoObj` — `LayerCCP` is a genuine restriction (the core `2` at layer `0` fails).
* `not_compressSpecTAt_id`, `not_compressSpecTAt_zero`, `not_contactIntSpecTAt_zero` — the
  refutations of `AlgTVac`, at every table constants with `CJ ≥ 0` (the empty table has them).
* `not_precFamSpecV3_zeroCI` — the zero contact family is excluded.

## Added by the statement review v1 (2026-12-23; design report §10)

* `ObjRepT.unitVals_normCCP`, `ObjRepT.optT_normCCP`, `ObjRepT.valRep_normCCP` and
  **`linOracleSpecT_of_CCP_normCCP`** (P2): `LinOracleSpecCCP lo` gives the frozen v2
  `LinOracleSpecT` for `lo ∘ normCCP`.  Hence, up to computable size-polynomial wrappers
  (`normCCP`, `normCI`), the V3 and v2 specs are inter-reducible at the level of accuracy and size;
  the CCP clause has content only together with an endpoint bound (`SpecV3Endpoint.lean`).
* `chainObj` (P4): a `LayerCCP` objective at every level `t` with optimum `≥ 1`; its two facts are
  the frozen node `chainObj_ccp` (`SpecV3Nodes.lean`), so that the CCP-conditional accuracy clause
  is shown to have content at every `t` (V3 above refutes the zero oracle only at `t = 0`).
* `not_contactEndpointAt_normRoot` (P1, "`normCI` provably fails it"): the endpoint clause
  `ContactEndpointAt` (`SpecV3Endpoint.lean`) excludes the normalized root procedure, whose final
  vector is `2^{4·size·t}` (helper `exists_pow_lt_two_pow`).
* Reuse (P5): `LOT.abs_le_two_pow_sizeQ` (root), `List.sum_le_sum`, `List.smul_sum` (Mathlib)
  replace three local duplicates.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos)

namespace SpecV3

variable {d : ℕ}

/-! ## The linear oracle -/

/-- **`LOT.linOracleMin` satisfies `LinOracleSpecCCP`.** -/
theorem linOracleSpecCCP_linOracleMin : LinOracleSpecCCP (LOT.linOracleMin (d := d)) :=
  linOracleSpecCCP_of_linOracleSpecT LOT.linOracleSpecT_linOracleMin

/-- **The root objective is `LayerCCP` at every `t`** (it has no entries: every layer map is `0`). -/
theorem layerCCP_rootObj (V : Type) [DecidableEq V] (t : ℕ) :
    (ObjRepT.rootObj : ObjRepT V d).LayerCCP t := by
  intro j _ E _ _ M _ z
  have h0 : ∀ p, (ObjRepT.rootObj : ObjRepT V d).layerApply j M z p = 0 := fun p =>
    Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [ObjRepT.rootObj])
  rw [Finset.sum_eq_zero fun p _ => by rw [h0 p, norm_zero]; ring]
  positivity

/-- **The zero procedure does not satisfy `LinOracleSpecCCP`.** -/
theorem not_linOracleSpecCCP_zero :
    ¬ LinOracleSpecCCP (d := d) (fun _ _ _ _ _ _ => MixRepT.zero) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, hopt, -⟩ := hC Unit ObjRepT.rootObj 0 (1 / 2) (by norm_num)
  have h1 := AlgTVac.one_le_optT_rootObj (d := d) Unit
  have h0 : (ObjRepT.rootObj : ObjRepT Unit d).valRep 0 MixRepT.zero = 0 :=
    Fin.sum_univ_zero _
  have hopt' := hopt (layerCCP_rootObj Unit 0)
  rw [h0] at hopt'
  have : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [this] at hopt'
  linarith

/-- An objective with one entry of time `0` and core `2` (width `1`). -/
def twoObj {V : Type} (κ : TKey V d) : ObjRepT V d :=
  ⟨1, [(κ, fun _ _ => 2)], fun _ => 1, fun _ => 1⟩

/-- **`LayerCCP` is a genuine restriction**: `twoObj κ` (time `0`) is not `LayerCCP` at `t = 1`. -/
theorem not_layerCCP_twoObj {V : Type} [DecidableEq V] (κ : TKey V d) (hκ : κ.1 = 0) :
    ¬ (twoObj κ).LayerCCP 1 := by
  intro h
  have h1 := h 0 one_pos ℝ (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.norm_id_le) (fun _ => 1)
  have hl : ∀ p, (twoObj κ).layerApply 0 (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => (1 : ℝ)) p
      = 2 := by
    intro p
    show ∑ i : Fin 1, ∑ q : Fin 1, (twoObj κ).cores 0 i p q •
      (ContinuousLinearMap.id ℝ ℝ) ((fun _ => (1 : ℝ)) q) = 2
    simp [ObjRepT.cores, twoObj, hκ]
    exact (by norm_num : ((2 : ℚ) : ℝ) = 2)
  simp only [hl] at h1
  have hr : (twoObj κ).r = 1 := rfl
  norm_num at h1
  rw [hr] at h1
  norm_num at h1

/-! ## Compression -/

theorem compressSpecTAt_of_compressSpecT (hd : 2 ≤ d) {cp : CompressProcT d}
    (h : CompressSpecT hd cp) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    CompressSpecTAt hd a CJ k₀ cp :=
  (compressSpecT_iff_at hd cp).1 h a CJ k₀ ha hCJ

/-- **`CompressSpecTAt` is satisfiable at every constants** (the I5 witness). -/
theorem exists_compressSpecTAt (hd : 2 ≤ d) :
    ∃ cp : CompressProcT d, ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → CompressSpecTAt hd a CJ k₀ cp := by
  obtain ⟨cp, h⟩ := I5.exists_compressSpecT hd
  exact ⟨cp, fun a CJ k₀ ha hCJ => compressSpecTAt_of_compressSpecT hd h a CJ k₀ ha hCJ⟩

/-- **The identity is not a compression, at any constants with `CJ ≥ 0`.** -/
theorem not_compressSpecTAt_id (hd : 2 ≤ d) (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ CompressSpecTAt hd a CJ k₀ (fun _ _ _ _ _ _ m _ => m) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, hsize, -⟩ := hC Unit (trivProblem d) (PublicTable.empty Unit d) 0
    (MixRepT.padded (5 ^ C + 1)) 1 one_pos (tabConst_empty Unit a hCJ k₀)
    (MixRepT.padded_admissible _)
    (by rw [MixRepT.padded_gauge]; norm_num)
  have h := hsize 0 0 0 0 (AlgTVac.tabBound_empty Unit)
  have h1 : (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).len ≤
      (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).size := MixRepT.len_le_size _
  have h3 : (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).len = 5 ^ C + 1 := rfl
  rw [AlgTVac.tabW_zero] at h
  simp only [inv_one, Nat.ceil_one, Fintype.card_unit] at h
  have h5 : (1 + 1 + 0 + 1 + 2 : ℕ) ^ C = 5 ^ C := rfl
  omega

/-- **The zero procedure is not a compression, at any constants with `CJ ≥ 0`.** -/
theorem not_compressSpecTAt_zero (hd : 2 ≤ d) (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ CompressSpecTAt hd a CJ k₀ (fun _ _ _ _ _ _ _ _ => MixRepT.zero) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, -, herr⟩ := hC Unit (trivProblem d) (PublicTable.empty Unit d) 0
    (MixRepT.single 1 CPRepT.rootRep) (1 / 2) (by norm_num) (tabConst_empty Unit a hCJ k₀)
    (MixRepT.single_admissible 1 CPRepT.rootRep_admissible)
    (by rw [MixRepT.gauge_single]; norm_num)
  rw [levelNormSq_zero_eq hd, MixRepT.eval_zero, sub_zero, MixRepT.eval_single,
    CPRepT.eval_rootRep] at herr
  simp only [Rat.cast_one, one_smul, rootInd, ↓reduceIte] at herr
  norm_num at herr

/-! ## Contact integration -/

/-- **The zero procedure is not a contact integrator, at any constants with `CJ ≥ 0`.** -/
theorem not_contactIntSpecTAt_zero (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a : ℝ) {CJ : ℝ}
    (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ ContactIntSpecTAt hd tab a CJ k₀ (fun _ _ _ _ _ _ _ _ _ => (ObjRepT.zero, ObjRepT.zero)) := by
  rintro ⟨C, hC⟩
  set P := trivProblem d
  set tabs : ℕ → PublicTable Unit d := fun _ => PublicTable.empty Unit d
  set c : CPRepT Unit d := CPRepT.rootRep
  have hU := c.unitData CPRepT.rootRep_admissible
  have hread : readFn P (tabs 0) (ratVec c.u) (ratVec c.v) c.ops = rootInd d :=
    CPRepT.eval_rootRep P (tabs 0)
  set x0 : LPair Unit d 1 := (LRep.zero, LRep.zero)
  set x1 : LPair Unit d 1 := (LRep.zero, fun _ => MixRepT.single 1 c)
  have hx1 : x1.2.Adm := fun _ => MixRepT.single_admissible 1 CPRepT.rootRep_admissible
  have hx0 : x0.2.Adm := LRep.good_zero.adm
  have htc : ∀ t', TabConst a CJ k₀ (tabs t') := fun _ => tabConst_empty Unit a hCJ k₀
  have hg0 : ∀ t' : Fin 1, (x0.1 t').gauge ≤ ((1 : ℕ) : ℚ) ∧ (x0.2 t').gauge ≤ ((1 : ℕ) : ℚ) :=
    fun _ => ⟨by simp [x0, LRep.zero], by simp [x0, LRep.zero]⟩
  have hg1 : ∀ t' : Fin 1, (x1.1 t').gauge ≤ ((1 : ℕ) : ℚ) ∧ (x1.2 t').gauge ≤ ((1 : ℕ) : ℚ) :=
    fun _ => ⟨by simp [x1, LRep.zero], by simp [x1, MixRepT.gauge_single]⟩
  obtain ⟨⟨h0, -⟩, -⟩ := hC Unit P tabs 1 x0 0 (1 / 2) 1 (by norm_num) htc LRep.good_zero.adm hx0
    hg0
  obtain ⟨⟨h1, -⟩, -⟩ := hC Unit P tabs 1 x1 0 (1 / 2) 1 (by norm_num) htc LRep.good_zero.adm hx1
    hg1
  have e0 := (h0 _ _ _ _ hU).2
  have e1 := (h1 _ _ _ _ hU).2
  rw [hread, AlgTVac.slice_zero_rootInd, ObjRepT.valT_zero, zero_sub, abs_neg] at e0 e1
  have hev0 : evalPairL P tabs x0 = 0 := by simp [evalPairL, x0]
  have hev1 : evalPairL P tabs x1 = (0, (1 : ℝ) • rootInd d) := by
    simp only [evalPairL, x1, LRep.eval_zero, one_smul]
    rw [AlgTVac.eval_rootL]
  rw [hev0] at e0
  rw [hev1] at e1
  have hshift := a5Snd_shift hd P (P.tableFactor tab) 1
  have hloss := loss_zero_rootInd_ge hd P (P.tableFactor tab)
  have hhalf : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at e0 e1
  have h2 := abs_le.1 e0
  have h3 := abs_le.1 e1
  linarith

end SpecV3

namespace ObjRepT

variable {d : ℕ} {V : Type} [DecidableEq V]

/-- Multiply every core by `s`. -/
def scaleCores (s : ℚ) (o : ObjRepT V d) : ObjRepT V d :=
  ⟨o.r, o.ent.map (fun e => (e.1, s • e.2)), o.f, o.e⟩

/-- The normalization exponent `K = 4 · size`. -/
def normK (o : ObjRepT V d) : ℕ := 4 * o.size

/-- **Layer normalization at level `t`**: every core divided by `2^K`, the final vector multiplied
by `2^{K t}`. -/
def normCCP (o : ObjRepT V d) (t : ℕ) : ObjRepT V d :=
  (o.scaleCores ((2 : ℚ) ^ o.normK)⁻¹).smulQ ((2 : ℚ) ^ (o.normK * t))

theorem scaleCores_ent (s : ℚ) (o : ObjRepT V d) :
    (o.scaleCores s).ent = o.ent.map (fun e => (e.1, s • e.2)) := rfl

theorem coreAt_scale (s : ℚ) {r : ℕ} (j : ℕ) (e : TKey V d × Matrix (Fin r) (Fin r) ℚ)
    (p q : Fin r) : coreAt j (e.1, s • e.2) p q = (s : ℝ) * coreAt j e p q := by
  rw [coreAt_apply, coreAt_apply]
  split_ifs <;> simp [Matrix.smul_apply]

theorem list_sum_map_map_smul {α β E : Type*} [AddCommMonoid E] [Module ℝ E] (l : List α)
    (g : α → β) (F : β → E) (H : α → E) (c : ℝ) (h : ∀ e ∈ l, F (g e) = c • H e) :
    ((l.map g).map F).sum = c • (l.map H).sum := by
  rw [List.map_map, List.smul_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun e he => h e he

/-- The aggregate of the core-scaled objective is `s^j` times the aggregate. -/
theorem agg_scaleCores (s : ℚ) (o : ObjRepT V d) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u : E) :
    ∀ j p, agg (o.scaleCores s).cores (o.scaleCores s).fR ((o.scaleCores s).keyOps M) u j p =
      ((s : ℝ) ^ j) • agg o.cores o.fR (o.keyOps M) u j p
  | 0, p => by simp [agg, scaleCores, fR]
  | j + 1, p => by
    rw [agg_succ_eq (o.scaleCores s) M u j p, agg_succ_eq o M u j p]
    show ((o.ent.map fun e => (e.1, s • e.2)).map fun e => ∑ q, coreAt j e p q • M e.1
        (agg (o.scaleCores s).cores (o.scaleCores s).fR ((o.scaleCores s).keyOps M) u j q)).sum =
      ((s : ℝ) ^ (j + 1)) •
        (o.ent.map fun e => ∑ q, coreAt j e p q • M e.1 (agg o.cores o.fR (o.keyOps M) u j q)).sum
    have hterm : ∀ (p : Fin o.r) (e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ),
        ∑ q, coreAt j (e.1, s • e.2) p q • M e.1
            (agg (o.scaleCores s).cores (o.scaleCores s).fR ((o.scaleCores s).keyOps M) u j q) =
          ((s : ℝ) ^ (j + 1)) • ∑ q, coreAt j e p q • M e.1 (agg o.cores o.fR (o.keyOps M) u j q) := by
      intro p e
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [agg_scaleCores s o M u j q, map_smul, coreAt_scale, smul_smul, smul_smul, pow_succ]
      congr 1
      ring
    exact list_sum_map_map_smul o.ent (fun e => (e.1, s • e.2)) _ _ _ fun e _ => hterm p e

theorem valT_scaleCores (s : ℚ) (o : ObjRepT V d) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (o.scaleCores s).valT t M u v = (s : ℝ) ^ t * o.valT t M u v := by
  unfold valT mpObjective
  have h : ∀ p, (o.scaleCores s).eR p • agg (o.scaleCores s).cores (o.scaleCores s).fR
      ((o.scaleCores s).keyOps M) u t p =
      ((s : ℝ) ^ t) • (o.eR p • agg o.cores o.fR (o.keyOps M) u t p) := fun p => by
    rw [agg_scaleCores, smul_comm]
    rfl
  simp only [h, ← Finset.smul_sum, inner_smul_right]
  rfl

/-- **The value at level `t` is unchanged.** -/
theorem valT_normCCP (o : ObjRepT V d) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (o.normCCP t).valT t M u v = o.valT t M u v := by
  unfold normCCP
  rw [valT_smulQ, valT_scaleCores, ← mul_assoc]
  have h2 : ((2 : ℝ) ^ o.normK) ≠ 0 := by positivity
  push_cast
  rw [inv_pow, ← pow_mul, mul_inv_cancel₀ (by positivity), one_mul]

/-- The unit values at level `t` are unchanged by the normalization (statement review v1, P2). -/
theorem unitVals_normCCP (o : ObjRepT V d) (t : ℕ) : (o.normCCP t).unitVals t = o.unitVals t := by
  ext x
  constructor
  · rintro ⟨E, hE, hI, u, v, M, hU, rfl⟩
    exact ⟨E, hE, hI, u, v, M, hU, valT_normCCP o t M u v⟩
  · rintro ⟨E, hE, hI, u, v, M, hU, rfl⟩
    exact ⟨E, hE, hI, u, v, M, hU, (valT_normCCP o t M u v).symm⟩

/-- The optimum at level `t` is unchanged by the normalization (statement review v1, P2). -/
theorem optT_normCCP (o : ObjRepT V d) (t : ℕ) : (o.normCCP t).optT t = o.optT t := by
  unfold optT; rw [unitVals_normCCP]

/-- The value of every mixture at level `t` is unchanged by the normalization (statement review
v1, P2). -/
theorem valRep_normCCP (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) :
    (o.normCCP t).valRep t y = o.valRep t y := by
  unfold valRep
  simp only [valT_normCCP]

/-- **ℓ² bound of a layer map by a uniform entry bound.** -/
theorem layer_sq_le (o : ObjRepT V d) (j : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (hM : ∀ κ, ‖M κ‖ ≤ 1) (z : Fin o.r → E)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i p q, |o.cores j i p q| ≤ B) :
    ∑ p, ‖o.layerApply j M z p‖ ^ 2 ≤
      (o.r : ℝ) * (((o.ent.length : ℝ) * o.r) * B) ^ 2 * ∑ p, ‖z p‖ ^ 2 := by
  set X := Real.sqrt (∑ p, ‖z p‖ ^ 2) with hXdef
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = ∑ p, ‖z p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hzq : ∀ q, ‖z q‖ ≤ X := fun q => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun q => ‖z q‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ q))
  have hrow : ∀ p, ‖o.layerApply j M z p‖ ≤ ((o.ent.length : ℝ) * o.r) * B * X := by
    intro p
    unfold layerApply
    calc ‖∑ i, ∑ q, o.cores j i p q • M (o.ent.get i).1 (z q)‖
        ≤ ∑ i, ∑ q, ‖o.cores j i p q • M (o.ent.get i).1 (z q)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Fin o.ent.length, ∑ _q : Fin o.r, B * X :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => by
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : ‖M (o.ent.get i).1 (z q)‖ ≤ ‖z q‖ :=
              ((M _).le_of_opNorm_le (hM _) _).trans (by rw [one_mul])
            exact mul_le_mul (hB i p q) (h1.trans (hzq q)) (norm_nonneg _) hB0
      _ = ((o.ent.length : ℝ) * o.r) * B * X := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ∑ p, ‖o.layerApply j M z p‖ ^ 2
      ≤ ∑ _p : Fin o.r, (((o.ent.length : ℝ) * o.r) * B * X) ^ 2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hrow p) 2
    _ = (o.r : ℝ) * (((o.ent.length : ℝ) * o.r) * B) ^ 2 * ∑ p, ‖z p‖ ^ 2 := by
        rw [← hX2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Every layer map of the normalized objective is an ℓ²-contraction.** -/
theorem layerCCP_normCCP (o : ObjRepT V d) (t : ℕ) : (o.normCCP t).LayerCCP t := by
  intro j _ E _ _ M hM z
  set Y : ℝ := (2 : ℝ) ^ o.size with hYdef
  have hY1 : (1 : ℝ) ≤ Y := one_le_pow₀ (by norm_num)
  have hY0 : (0 : ℝ) < Y := by positivity
  -- the scale factor
  have hsR : ((((2 : ℚ) ^ o.normK)⁻¹ : ℚ) : ℝ) = (Y ^ 4)⁻¹ := by
    have : Y ^ 4 = (2 : ℝ) ^ (4 * o.size) := by rw [hYdef, ← pow_mul, mul_comm]
    rw [this]
    unfold normK
    push_cast
    rfl
  -- the entry bound
  have hval : ∀ e ∈ (o.normCCP t).ent, ∀ p q : Fin o.r, |((e.2 p q : ℚ) : ℝ)| ≤ Y * (Y ^ 4)⁻¹ := by
    intro e he p q
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    show |(((((2 : ℚ) ^ o.normK)⁻¹ • e₀.2) p q : ℚ) : ℝ)| ≤ _
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, hsR, abs_of_pos (by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right ((LOT.abs_le_two_pow_sizeQ _).trans
      (pow_le_pow_right₀ (by norm_num) (sizeQ_entry_le o he₀ p q))) (by positivity)
  have hB : ∀ i p q, |(o.normCCP t).cores j i p q| ≤ Y * (Y ^ 4)⁻¹ := by
    intro i p q
    unfold cores
    split_ifs
    · rw [Matrix.map_apply]
      exact hval _ (List.get_mem _ _) p q
    · simp only [Matrix.zero_apply, abs_zero]
      positivity
  have h := layer_sq_le (o.normCCP t) j M hM z (by positivity) hB
  have hS : (o.size : ℝ) ≤ Y := by
    have := (Nat.lt_two_pow_self (n := o.size)).le
    rw [hYdef]; exact_mod_cast this
  have hr : ((o.normCCP t).r : ℝ) ≤ Y := by
    have : (o.r : ℝ) ≤ o.size := by exact_mod_cast o.r_le_size
    exact this.trans hS
  have hl : ((o.normCCP t).ent.length : ℝ) ≤ Y := by
    have h0 : (o.normCCP t).ent.length = o.ent.length := List.length_map _
    have : (o.ent.length : ℝ) ≤ o.size := by exact_mod_cast LOT.length_le_size o
    rw [h0]; exact this.trans hS
  have hcoef : ((o.normCCP t).r : ℝ) * ((((o.normCCP t).ent.length : ℝ) * (o.normCCP t).r) *
      (Y * (Y ^ 4)⁻¹)) ^ 2 ≤ 1 := by
    have hr0 : (0 : ℝ) ≤ (o.normCCP t).r := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ (o.normCCP t).ent.length := Nat.cast_nonneg _
    have hb : 0 ≤ Y * (Y ^ 4)⁻¹ := by positivity
    calc ((o.normCCP t).r : ℝ) * ((((o.normCCP t).ent.length : ℝ) * (o.normCCP t).r) *
          (Y * (Y ^ 4)⁻¹)) ^ 2
        ≤ Y * ((Y * Y) * (Y * (Y ^ 4)⁻¹)) ^ 2 := by gcongr
      _ = Y⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ hY1
  have hθ : (1 : ℝ) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 := one_le_pow₀ (one_le_ccpBound t)
  have hz : 0 ≤ ∑ p, ‖z p‖ ^ 2 := by positivity
  calc ∑ p, ‖(o.normCCP t).layerApply j M z p‖ ^ 2 ≤ _ := h
    _ ≤ 1 * ∑ p, ‖z p‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef hz
    _ ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, ‖z p‖ ^ 2 := mul_le_mul_of_nonneg_right hθ hz

/-- **The normalized size is polynomial.** -/
theorem msz_smul_le (s : ℚ) {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) :
    msz (s • C) ≤ msz C + r * r * sizeQ s := by
  unfold msz
  calc ∑ i, ∑ j, sizeQ ((s • C) i j) ≤ ∑ i : Fin r, ∑ j : Fin r, (sizeQ (C i j) + sizeQ s) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [Matrix.smul_apply, smul_eq_mul]
          have := CriticalCounting.Ising.Cost.sizeQ_mul_le s (C i j)
          omega
    _ = ∑ i, ∑ j, sizeQ (C i j) + r * r * sizeQ s := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring

theorem size_scaleCores_le (s : ℚ) (o : ObjRepT V d) :
    (o.scaleCores s).size ≤ o.size + o.ent.length * (o.r * o.r * sizeQ s) := by
  rw [size_eq, size_eq]
  show o.r + (o.ent.map fun e => (e.1, s • e.2)).length +
      ((o.ent.map fun e => (e.1, s • e.2)).map fun e => e.1.size + msz e.2).sum +
      ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) ≤ _
  rw [List.length_map, List.map_map]
  have hle : (o.ent.map ((fun e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ => e.1.size + msz e.2) ∘
      fun e => (e.1, s • e.2))).sum ≤
      (o.ent.map fun e => (e.1.size + msz e.2) + o.r * o.r * sizeQ s).sum :=
    List.sum_le_sum fun e _ => by
      simp only [Function.comp_apply]
      have := msz_smul_le s e.2
      omega
  rw [list_sum_map_add_const] at hle
  omega

theorem sizeQ_two_pow_le (k : ℕ) : sizeQ ((2 : ℚ) ^ k) ≤ 3 * k + 2 := by
  have h := CriticalCounting.Ising.Cost.sizeQ_pow_le (2 : ℚ) k
  have h2 : sizeQ (2 : ℚ) = 3 := by decide
  rw [h2] at h
  omega

theorem size_normCCP_le (o : ObjRepT V d) (t : ℕ) : (o.normCCP t).size ≤ (o.size + t + 2) ^ 9 := by
  have h1 := size_smulQ_le ((2 : ℚ) ^ (o.normK * t)) (o.scaleCores ((2 : ℚ) ^ o.normK)⁻¹)
  have h2 := size_scaleCores_le ((2 : ℚ) ^ o.normK)⁻¹ o
  have h3 : sizeQ (((2 : ℚ) ^ o.normK)⁻¹) ≤ 12 * o.size + 2 := by
    have := (CriticalCounting.Ising.Cost.sizeQ_inv_le _).trans (sizeQ_two_pow_le o.normK)
    have e : o.normK = 4 * o.size := rfl
    omega
  have h4 : sizeQ ((2 : ℚ) ^ (o.normK * t)) ≤ 12 * (o.size * t) + 2 := by
    have := sizeQ_two_pow_le (o.normK * t)
    have e : o.normK * t = 4 * (o.size * t) := by unfold normK; ring
    omega
  have hr : o.r ≤ o.size := o.r_le_size
  have hl : o.ent.length ≤ o.size := LOT.length_le_size o
  have hr' : (o.scaleCores ((2 : ℚ) ^ o.normK)⁻¹).r = o.r := rfl
  rw [hr'] at h1
  obtain ⟨X, hX⟩ : ∃ X, X = o.size + t + 2 := ⟨_, rfl⟩
  rw [← hX]
  have hSX : o.size ≤ X := by omega
  have htX : t ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have e1 : o.ent.length * (o.r * o.r * sizeQ (((2 : ℚ) ^ o.normK)⁻¹)) ≤
      X * (X * X * (12 * X + 2)) := by
    have hq : sizeQ (((2 : ℚ) ^ o.normK)⁻¹) ≤ 12 * X + 2 := by omega
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hq)
  have e2 : o.r * sizeQ ((2 : ℚ) ^ (o.normK * t)) ≤ X * (12 * (X * X) + 2) := by
    have hst : o.size * t ≤ X * X := Nat.mul_le_mul hSX htX
    have hq : sizeQ ((2 : ℚ) ^ (o.normK * t)) ≤ 12 * (X * X) + 2 := by omega
    exact Nat.mul_le_mul (by omega) hq
  have hX4 : X * (X * X * (12 * X + 2)) = 12 * X ^ 4 + 2 * X ^ 3 := by ring
  have hX3 : X * (12 * (X * X) + 2) = 12 * X ^ 3 + 2 * X := by ring
  have p1 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p3 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p5 : 32 ≤ X ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ X ^ 5 := Nat.pow_le_pow_left hX2 5
  have p9 : X ^ 9 = X ^ 5 * X ^ 4 := by ring
  have p94 : 32 * X ^ 4 ≤ X ^ 9 := by rw [p9]; exact Nat.mul_le_mul_right _ p5
  have hmain : (o.normCCP t).size ≤ o.size + (12 * X ^ 4 + 2 * X ^ 3) + (12 * X ^ 3 + 2 * X) := by
    show ((o.scaleCores ((2 : ℚ) ^ o.normK)⁻¹).smulQ ((2 : ℚ) ^ (o.normK * t))).size ≤ _
    omega
  omega

end ObjRepT

namespace SpecV3

variable {d : ℕ}

/-- A contact integrator followed by layer normalization of both outputs at the level. -/
def normCI (ci : ContactIntProcT d) : ContactIntProcT d :=
  fun V _ _ P tabs Lv x t η =>
    (ObjRepT.normCCP (ci V P tabs Lv x t η).1 t, ObjRepT.normCCP (ci V P tabs Lv x t η).2 t)

/-- **The CCP clause is satisfiable**: a `ContactIntSpecT` procedure, normalized, meets
`ContactIntSpecTAt` at every table constants. -/
theorem contactIntSpecTAt_normCI (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {ci : ContactIntProcT d} (h : ContactIntSpecT hd tab ci) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a)
    (hCJ : 0 ≤ CJ) : ContactIntSpecTAt hd tab a CJ k₀ (normCI ci) := by
  obtain ⟨C, hC⟩ := h a CJ k₀ ha hCJ
  refine ⟨9 * (C + 2) + 1, fun V _ _ P tabs Lv x t η ρ hη htc h1 h2 hg => ?_⟩
  obtain ⟨hacc, hsz⟩ := hC V P tabs Lv x t η ρ hη htc h1 h2 hg
  refine ⟨⟨fun E _ _ u v M hU => ?_, fun K Ns mm B hTB => ?_⟩, ObjRepT.layerCCP_normCCP _ t,
    ObjRepT.layerCCP_normCCP _ t⟩
  · show |(ObjRepT.normCCP (ci V P tabs Lv x t η).1 t).valT t M u v - _| ≤ η ∧
      |(ObjRepT.normCCP (ci V P tabs Lv x t η).2 t).valT t M u v - _| ≤ η
    rw [ObjRepT.valT_normCCP, ObjRepT.valT_normCCP]
    exact hacc E u v M hU
  · have hs := hsz K Ns mm B hTB
    set X := Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2
      with hX
    have hX2 : 2 ≤ X := by omega
    have htX : t + 2 ≤ X := by omega
    have n1 := ObjRepT.size_normCCP_le (ci V P tabs Lv x t η).1 t
    have n2 := ObjRepT.size_normCCP_le (ci V P tabs Lv x t η).2 t
    have b : ∀ y, y ≤ X ^ C → (y + t + 2) ^ 9 ≤ X ^ (9 * (C + 2)) := fun y hy => by
      have q1 : X ^ C ≤ X ^ (C + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have q2 : X ≤ X ^ (C + 1) := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ (C + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have q3 : 2 * X ^ (C + 1) ≤ X ^ (C + 2) := by
        rw [pow_succ X (C + 1), mul_comm]; exact Nat.mul_le_mul_left _ hX2
      have : y + t + 2 ≤ X ^ (C + 2) := by omega
      calc (y + t + 2) ^ 9 ≤ (X ^ (C + 2)) ^ 9 := Nat.pow_le_pow_left this 9
        _ = X ^ (9 * (C + 2)) := by rw [← pow_mul, mul_comm]
    have c1 := b _ (le_trans (Nat.le_add_right _ _) hs)
    have c2 := b _ (le_trans (Nat.le_add_left _ _) hs)
    have q4 : X ^ (9 * (C + 2)) * 2 ≤ X ^ (9 * (C + 2) + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ hX2
    show (ObjRepT.normCCP (ci V P tabs Lv x t η).1 t).size +
      (ObjRepT.normCCP (ci V P tabs Lv x t η).2 t).size ≤ X ^ (9 * (C + 2) + 1)
    omega

/-- **`ContactIntSpecTAt` is satisfiable at every constants** (the normalized I4 witness). -/
theorem exists_contactIntSpecTAt (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ∃ ci : ContactIntProcT d, ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ContactIntSpecTAt hd tab a CJ k₀ ci := by
  obtain ⟨ci, h⟩ := I4.exists_contactIntSpecT hd tab
  exact ⟨normCI ci, contactIntSpecTAt_normCI hd tab h⟩

/-! ## Families and the four specs together -/

/-- **`PrecFamSpecV3` is satisfiable** (constant families). -/
theorem exists_precFamSpecV3 (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ∃ (compressF : Prec → CompressProcT d) (contactF : Prec → ContactIntProcT d),
      PrecFamSpecV3 hd tab compressF contactF := by
  obtain ⟨cp, hcp⟩ := exists_compressSpecTAt hd
  obtain ⟨ci, hci⟩ := exists_contactIntSpecTAt hd tab
  exact ⟨fun _ => cp, fun _ => ci, 0, fun a CJ k₀ ha hCJ => ⟨0, fun _ _ _ => hci a CJ k₀ ha hCJ⟩,
    fun a CJ k₀ ha hCJ => ⟨0, 0, fun _ _ _ _ => hcp a CJ k₀ ha hCJ⟩⟩

/-- **The zero contact family is excluded from `PrecFamSpecV3`.** -/
theorem not_precFamSpecV3_zeroCI (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    (compressF : Prec → CompressProcT d) :
    ¬ PrecFamSpecV3 hd tab compressF
      (fun _ _ _ _ _ _ _ _ _ _ => (ObjRepT.zero, ObjRepT.zero)) := by
  intro h
  obtain ⟨p, -, hci⟩ := h.exists_prec 1 0 0 one_pos le_rfl
  exact not_contactIntSpecTAt_zero hd tab 1 le_rfl 0 hci

/-- **The four V3 specifications are jointly satisfiable at every table constants** (so
`proposition_accuracy_v3` is not vacuous). -/
theorem v3_specs_satisfiable (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ)
    (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (cp : CompressProcT d) (lo : LinOracleProcT d) (ci : ContactIntProcT d) (dampP : DampProcT d),
      CompressSpecTAt hd a CJ k₀ cp ∧ LinOracleSpecCCP lo ∧ ContactIntSpecTAt hd tab a CJ k₀ ci ∧
        DampSpecT dampP := by
  obtain ⟨cp, hcp⟩ := exists_compressSpecTAt hd
  obtain ⟨ci, hci⟩ := exists_contactIntSpecTAt hd tab
  exact ⟨cp, LOT.linOracleMin, ci, dampRound, hcp a CJ k₀ ha hCJ, linOracleSpecCCP_linOracleMin,
    hci a CJ k₀ ha hCJ, dampSpecT_dampRound hd⟩

/-! ## What the CCP weakening of the oracle spec amounts to (statement review v1, P2/P4) -/

/-- **V15 (statement review v1, P2). The CCP-conditional oracle spec, precomposed with the layer
normalization, gives the frozen v2 `LinOracleSpecT`** (accuracy on **every** objective, exponent
`10 C`).  So, modulo the computable size-polynomial wrapper `o ↦ o.normCCP t`, `LinOracleSpecCCP`
and `LinOracleSpecT` are inter-reducible at the level of accuracy and size; the CCP weakening has
content only together with an endpoint bound (`SpecV3Endpoint.lean`), since `normCCP` multiplies
the final vector by `2^{4·size·t}`.  Proof by the statement reviewer (`scratch/specv3rev`, R-A). -/
theorem linOracleSpecT_of_CCP_normCCP {lo : LinOracleProcT d} (h : LinOracleSpecCCP lo) :
    LinOracleSpecT (fun V _ _ o t η => lo V (o.normCCP t) t η) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨10 * C, fun V _ _ o t η hη => ?_⟩
  obtain ⟨ha, hg, hacc, hs⟩ := hC V (o.normCCP t) t η hη
  refine ⟨ha, hg, ?_, ?_⟩
  · have := hacc (ObjRepT.layerCCP_normCCP o t)
    rwa [ObjRepT.optT_normCCP, ObjRepT.valRep_normCCP] at this
  · have hn := ObjRepT.size_normCCP_le o t
    set X := o.size + t + ⌈η⁻¹⌉₊ + 2 with hX
    have hX2 : 2 ≤ X := by omega
    have h1 : (o.size + t + 2) ^ 9 ≤ X ^ 9 := Nat.pow_le_pow_left (by omega) 9
    have h2 : X ≤ X ^ 9 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
      rw [pow_succ X 9, mul_comm]; exact Nat.mul_le_mul_left _ hX2
    have h4 : (o.normCCP t).size + t + ⌈η⁻¹⌉₊ + 2 ≤ X ^ 10 := by omega
    calc _ ≤ ((o.normCCP t).size + t + ⌈η⁻¹⌉₊ + 2) ^ C := hs
      _ ≤ (X ^ 10) ^ C := Nat.pow_le_pow_left h4 C
      _ = X ^ (10 * C) := by rw [← pow_mul]

/-- **The chain objective** (statement review v1, P4; non-vacuity device): width `1`, one entry of
core `1` at every layer `j < t` (keys `(j, κ.2)`), `f = e = 1`.  On the identity datum its value
at level `t` is `⟨v, u⟩`, and every layer map is a single key operator, so it is `LayerCCP` at
level `t` with optimum `≥ 1` (frozen node `chainObj_ccp`, `SpecV3Nodes.lean`). -/
def chainObj {V : Type} (κ : TKey V d) (t : ℕ) : ObjRepT V d :=
  ⟨1, (List.range t).map fun j => ((j, κ.2), fun _ _ => 1), fun _ => 1, fun _ => 1⟩

/-! ## The endpoint clause excludes the layer normalization (statement review v1, P1) -/

/-- Exponential beats polynomial, in the form used below (from Mathlib's
`tendsto_pow_const_div_const_pow_of_one_lt`). -/
theorem exists_pow_lt_two_pow (C : ℕ) : ∃ T : ℕ, (T + 5) ^ C < 2 ^ (4 * T) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 16)
  have hev := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16 ^ 5))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨n₀, ?_⟩
  have h1 := hn₀ (n₀ + 5) (by omega)
  have h16 : (0 : ℝ) < 16 ^ (n₀ + 5) := by positivity
  rw [div_lt_iff₀ h16] at h1
  have h2 : ((n₀ + 5 : ℕ) : ℝ) ^ C < (16 : ℝ) ^ n₀ := by
    calc ((n₀ + 5 : ℕ) : ℝ) ^ C < 1 / 16 ^ 5 * 16 ^ (n₀ + 5) := h1
      _ = 16 ^ n₀ := by rw [pow_add]; field_simp
  have h3 : ((((n₀ + 5) ^ C : ℕ)) : ℝ) < ((2 ^ (4 * n₀) : ℕ) : ℝ) := by
    push_cast
    rw [pow_mul]
    norm_num
    exact_mod_cast h2
  exact_mod_cast h3

/-- **V16 (statement review v1, P1: "`normCI` provably fails it"; R-C: "the endpoint of the
normalized `rootObj` is `2^(normK·t)`"). The endpoint clause excludes the layer normalization**:
the procedure that answers with the normalized root objective `rootObj.normCCP t` (value-preserving
and `LayerCCP` at every level) has final vector `2^{4·size·t}` and violates `ContactEndpointAt` at
every table constants with `CJ ≥ 0` (instance: the trivial problem, empty tables, `Lv = 0`, `η = 1`,
`ρ = 0`, so the bound is `(T + 5)^C`, beaten by `2^{4T}`).  Proved by the planner of round 1
(`scratch/specv3/PlanCheck.lean`). -/
theorem not_contactEndpointAt_normRoot (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ ContactEndpointAt (d := d) a CJ k₀ (fun V _ _ _ _ _ _ t _ =>
      ((ObjRepT.rootObj : ObjRepT V d).normCCP t, (ObjRepT.rootObj : ObjRepT V d).normCCP t)) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT⟩ := exists_pow_lt_two_pow C
  have h := (hC Unit (trivProblem d) (fun _ => PublicTable.empty Unit d) 0
    ((LRep.zero, LRep.zero) : LPair Unit d 0) T 1 0 one_pos
    (fun _ => tabConst_empty Unit a hCJ k₀) LRep.good_zero.adm LRep.good_zero.adm
    (fun t' => t'.elim0) 0 0 0 0 (fun _ => AlgTVac.tabBound_empty Unit)).1.2
  have hX : Fintype.card Unit + tabW d 0 0 0 0 + (LRep.zero : LRep Unit d 0).size +
      (LRep.zero : LRep Unit d 0).size + 0 + 0 + T + ⌈(1 : ℚ)⁻¹⌉₊ + 2 = T + 5 := by
    rw [AlgTVac.tabW_zero, LRep.size_zero]; simp; omega
  rw [hX] at h
  have he : ∀ p, (((ObjRepT.rootObj : ObjRepT Unit d).normCCP T).e p : ℝ) =
      (2 : ℝ) ^ ((ObjRepT.rootObj : ObjRepT Unit d).normK * T) := fun p => by
    show (((2 : ℚ) ^ ((ObjRepT.rootObj : ObjRepT Unit d).normK * T) * 1 : ℚ) : ℝ) = _
    push_cast; ring
  simp only [he, Finset.sum_const, Finset.card_univ] at h
  have hr : ((ObjRepT.rootObj : ObjRepT Unit d).normCCP T).r = 1 := rfl
  rw [hr] at h
  simp only [Fintype.card_fin, one_smul] at h
  have hK : 4 ≤ (ObjRepT.rootObj : ObjRepT Unit d).normK := by
    show 4 ≤ 4 * (ObjRepT.rootObj : ObjRepT Unit d).size
    have : 1 ≤ (ObjRepT.rootObj : ObjRepT Unit d).size := by
      show 1 ≤ 1 + _
      omega
    omega
  have h2 : (2 : ℝ) ^ ((ObjRepT.rootObj : ObjRepT Unit d).normK * T) ≤ (((T + 5) ^ C : ℕ) : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  have h3 : (2 : ℝ) ^ (4 * T) ≤ (2 : ℝ) ^ ((ObjRepT.rootObj : ObjRepT Unit d).normK * T) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right T hK)
  have h4 : (((T + 5) ^ C : ℕ) : ℝ) < (2 : ℝ) ^ (4 * T) := by exact_mod_cast hT
  linarith

end SpecV3

end CritFPTAS
