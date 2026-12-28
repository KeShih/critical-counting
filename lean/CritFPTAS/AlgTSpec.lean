import CritFPTAS.AlgTRep
import CritFPTAS.AlgRun
import CritFPTAS.CycleSumBound

/-!
# Algorithm layer v2, part 2: layered objectives and the procedure specifications

Design: `formalization/reports/ALGT-design.md`; audit `GAPS.md` P17, P19.

## Layered (key-space) objectives

The source's linear oracle (algorithm.md §4) maximizes an "ordinary rational matrix product
objective" over contraction products: cores `C_{j,i}` per **layer** `j` and letter `i`, exterior
dimensions one, a sum over letters.  For a public table the letters of layer `j` are the layered
keys `(j, pred, cur, ℓ, report)`.  So an objective here is a functional of key-space contraction
data, not of the evaluated function:

* `ObjRepT V d` — width `r`, a finite list of entries `(key, C)` with rational `r × r` cores,
  rational endpoints `f, e`.
* `ObjRepT.valT o t M u v` — the value on key-space data `(u, v, M)` after `t` layers, **defined as
  `GramSDP.mpObjective`** with letters = entries (`cores j i = C_i` if entry `i` has time `j`, else
  `0`; operator of entry `i` = `M (key i)`).  Expanding, it is
  `Σ_{entry sequences} (eᵀ C⋯C f) ⟨v, M⋯M u⟩` over sequences whose `j`-th entry has time `j`.
* `ObjRepT.optT o t` — **the defined optimum** (rule R4): `sSup` of `valT` over all real unit
  key-space data `UnitData u v M` in every real inner-product space `E`.  Every such datum is a
  reading of every public table (`isTableReading_readFn`) and every table reading is one
  (`IsTableReading.exists_readFn`), so this is the supremum over the real per-level public-table
  unit ball, represented as data.  It is bounded (`bddAbove_unitVals`, explicit bound
  `ObjRepT.bound`), nonnegative and symmetric (`abs_le_optT`).  `ObjRepT.optT_eq_sqrt_gram`
  (file `AlgTSDP`): it is
  exactly the square root of the source's Gram program (layered SDP), attained at width `m·r + 1`.
* `ObjRepT.valRep o t y` — the value of a rational mixture `y` (its rational data, cast to `ℝ`).

## Level slices

`slice t g` keeps the level-`t` values of `g`.  A state vanishing at levels `≥ Lv` is the sum of its
`Lv` slices (`eq_sum_slice`), so the (A5) objective separates over levels.

## The specifications (procedures are universally quantified functions; constants first)

Fixed table constants (`TabConst a CJ k₀ 𝔗`): at most `k₀` trials and (A2) with exponent `a` and a
majorant of row and column sums `≤ CJ`.  integration.md assumes them and lets its polynomial bounds
depend on them, so `CompressSpecT` and `ContactIntSpecT` read `∀ a CJ k₀, ∃ C, ∀ inputs` and only
speak about tables with these constants.  The hypothesis' tables have them (`TabConst.of_tableRes`,
with `k₀ = ⌊C⌋`).

* `CompressSpecT hd compress` — **per level**: for all table constants there is `C` such that for
  every table `𝔗` with these constants, level `t`, admissible gauge-`≤ 1` input `m` and `η > 0`,
  the output is admissible of gauge `≤ 1`, within `η` of `m` in the level-`t` live norm on `𝔗`, of
  size `≤ (n + tabW + t + ⌈1/η⌉ + 2)^C` for every table bound `TabBound 𝔗 K Ns mm B`
  (`tabW = Ns^K q^{K mm} + B`, the effective-outcome count of `card_effOutcomes_le` plus the law
  bits) — **independent of the input size**.
* `LinOracleSpecT linOracle` — for every layered objective `o`, level `t`, `η₀ > 0`: admissible
  gauge-`≤ 1` output with `optT o t − η₀ ≤ valRep o t output`, size `≤ (size o + t + ⌈1/η₀⌉ + 2)^C`.
* `ContactIntSpecT hd tab contactInt` — for all table constants there is `C` such that for every
  table family with these constants, admissible rational state `x` **of known radius `ρ`** (every
  level mixture has gauge `≤ ρ`), level `t` and `η > 0`: the two output objectives are within `η`
  of the two negated (A5) components at `evalPairL x`, applied to the level-`t` slice of the
  reading, **uniformly over all real unit key-space data**, with size
  `≤ (n + tabW + size x + ρ + Lv + t + ⌈1/η⌉ + 2)^C` (the radius costs polynomially, as in
  algorithm.md §4: "dividing out their radii first").
* `DampSpecT dampP` — the rational damping vector `D⁺` lies in the damping sandwich
  (`scale.md` §6, "Choose rational `D⁺`"; algorithm.md §3 computes it by scalar integration), with
  bit length `≤ (n + 2)^C`.  It is needed because the per-level tables of `ua_to_da_T` depend on
  `D⁺`.  **Satisfied by the explicit rounding** `dampRound = ⌈D·4(n+1)⌉/(4(n+1))`
  (`dampSpecT_dampRound`, from the P14 bound `cycleSum ≤ 3/4`).

Refutations of the trivial procedures: `CritFPTAS.AlgTVac`.  No cost clause appears (a clause on a
given TimeM mirror is vacuous, `givenMirror_vacuous`); running time is out of scope here
(ALGT-design.md §9).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Level slices -/

section Slice

variable {d : ℕ}

/-- The level-`t` slice of a function. -/
def slice (t : ℕ) : Fn d →ₗ[ℝ] Fn d where
  toFun g := fun t' w => if t' = t then g t' w else 0
  map_add' f g := by
    funext t' w
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c g := by
    funext t' w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem slice_apply (t : ℕ) (g : Fn d) (t' : ℕ) (w : Word d t') :
    slice t g t' w = if t' = t then g t' w else 0 := rfl

/-- The slice depends only on the level-`t` values. -/
theorem slice_congr {t : ℕ} {f g : Fn d} (h : ∀ w : Word d t, f t w = g t w) :
    slice t f = slice t g := by
  funext t' w
  simp only [slice_apply]
  split_ifs with ht
  · subst ht; exact h w
  · rfl

/-- **A function vanishing at levels `≥ Lv` is the sum of its `Lv` slices.** -/
theorem eq_sum_slice {Lv : ℕ} {f : Fn d} (hf : VanishFrom Lv f) :
    f = ∑ t ∈ Finset.range Lv, slice t f := by
  funext t' w
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [slice_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hf t' (by simpa using h) w

/-- A linear functional on a function vanishing at levels `≥ Lv` is the sum over its slices. -/
theorem map_eq_sum_slice (Φ : Fn d →ₗ[ℝ] ℝ) {Lv : ℕ} {f : Fn d} (hf : VanishFrom Lv f) :
    Φ f = ∑ t ∈ Finset.range Lv, Φ (slice t f) := by
  conv_lhs => rw [eq_sum_slice hf]
  rw [map_sum]

end Slice

/-! ## Bounds for matrix-product objectives -/

section AggBound

variable {m r : ℕ}

/-- The absolute bound vector of a matrix-product objective. -/
noncomputable def absAgg (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ) :
    ℕ → Fin r → ℝ
  | 0, p => |f p|
  | j + 1, p => ∑ i, ∑ q, |C j i p q| * absAgg C f j q

theorem absAgg_nonneg (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ) :
    ∀ j p, 0 ≤ absAgg C f j p
  | 0, p => abs_nonneg _
  | j + 1, p => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (abs_nonneg _) (absAgg_nonneg C f j q)

theorem norm_agg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ) (A : ℕ → Fin m → E →L[ℝ] E)
    {u : E} (hu : ‖u‖ ≤ 1) (hA : ∀ j i, ‖A j i‖ ≤ 1) :
    ∀ j p, ‖agg C f A u j p‖ ≤ absAgg C f j p
  | 0, p => by
    simp only [agg, absAgg, norm_smul, Real.norm_eq_abs]
    calc |f p| * ‖u‖ ≤ |f p| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |f p| := mul_one _
  | j + 1, p => by
    simp only [agg, absAgg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖A j i (agg C f A u j q)‖ ≤ 1 * ‖agg C f A u j q‖ := (A j i).le_of_opNorm_le (hA j i) _
      _ = ‖agg C f A u j q‖ := one_mul _
      _ ≤ absAgg C f j q := norm_agg_le C f A hu hA j q

theorem abs_mpObjective_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f e : Fin r → ℝ) (k : ℕ)
    (A : ℕ → Fin m → E →L[ℝ] E) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hA : ∀ j i, ‖A j i‖ ≤ 1) :
    |mpObjective C f e k A u v| ≤ ∑ p, |e p| * absAgg C f k p := by
  unfold mpObjective
  calc |⟪v, ∑ p, e p • agg C f A u k p⟫| ≤ ‖v‖ * ‖∑ p, e p • agg C f A u k p‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖∑ p, e p • agg C f A u k p‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = ‖∑ p, e p • agg C f A u k p‖ := one_mul _
    _ ≤ ∑ p, ‖e p • agg C f A u k p‖ := norm_sum_le _ _
    _ ≤ ∑ p, |e p| * absAgg C f k p := Finset.sum_le_sum fun p _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_agg_le C f A hu hA k p) (abs_nonneg _)

end AggBound

/-! ## Layered rational objectives -/

/-- **A layered rational objective**: width `r`, a finite list of `(key, core)` entries, rational
endpoints `f` (initial) and `e` (final). -/
structure ObjRepT (V : Type*) (d : ℕ) where
  /-- width -/
  r : ℕ
  /-- entries: a key and its rational core -/
  ent : List (TKey V d × Matrix (Fin r) (Fin r) ℚ)
  /-- initial vector -/
  f : Fin r → ℚ
  /-- final vector -/
  e : Fin r → ℚ

namespace ObjRepT

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The real cores, layer by layer: entry `i` contributes its core at the layer of its key's time. -/
noncomputable def cores (o : ObjRepT V d) : ℕ → Fin o.ent.length → Matrix (Fin o.r) (Fin o.r) ℝ :=
  fun j i => if (o.ent.get i).1.1 = j then (o.ent.get i).2.map (fun q : ℚ => (q : ℝ)) else 0

/-- The key operators, as letters of the matrix-product functional. -/
def keyOps (o : ObjRepT V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) : ℕ → Fin o.ent.length → E →L[ℝ] E :=
  fun _ i => M (o.ent.get i).1

/-- Real initial vector. -/
noncomputable def fR (o : ObjRepT V d) : Fin o.r → ℝ := fun p => (o.f p : ℝ)

/-- Real final vector. -/
noncomputable def eR (o : ObjRepT V d) : Fin o.r → ℝ := fun p => (o.e p : ℝ)

/-- **The value of the layered objective on key-space data after `t` layers** (`GramSDP`'s
matrix-product functional). -/
noncomputable def valT (o : ObjRepT V d) (t : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) : ℝ :=
  mpObjective o.cores o.fR o.eR t (o.keyOps M) u v

/-- The values on real unit key-space data (any real inner-product space). -/
def unitVals (o : ObjRepT V d) (t : ℕ) : Set ℝ :=
  {x | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (u v : E)
    (M : TKey V d → E →L[ℝ] E), UnitData u v M ∧ x = o.valT t M u v}

/-- **The defined optimum** (rule R4): the supremum of the objective over the real unit ball of
key-space contraction data (= the real per-level public-table unit ball, as data). -/
noncomputable def optT (o : ObjRepT V d) (t : ℕ) : ℝ := sSup (o.unitVals t)

/-- An explicit bound on the objective over unit data. -/
noncomputable def bound (o : ObjRepT V d) (t : ℕ) : ℝ := ∑ p, |o.eR p| * absAgg o.cores o.fR t p

theorem abs_valT_le (o : ObjRepT V d) (t : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} {M : TKey V d → E →L[ℝ] E} (h : UnitData u v M) :
    |o.valT t M u v| ≤ o.bound t :=
  abs_mpObjective_le _ _ _ _ _ h.1 h.2.1 fun _ i => h.2.2 _

theorem bddAbove_unitVals (o : ObjRepT V d) (t : ℕ) : BddAbove (o.unitVals t) := by
  refine ⟨o.bound t, ?_⟩
  rintro _ ⟨E, _, _, u, v, M, h, rfl⟩
  exact (le_abs_self _).trans (o.abs_valT_le t h)

theorem zero_mem_unitVals (o : ObjRepT V d) (t : ℕ) : (0 : ℝ) ∈ o.unitVals t := by
  refine ⟨ℝ, inferInstance, inferInstance, 0, 0, fun _ => 0, ⟨by simp, by simp, fun _ => by simp⟩,
    ?_⟩
  simp [valT, mpObjective]

theorem valT_neg (o : ObjRepT V d) (t : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    o.valT t M u (-v) = -o.valT t M u v := by
  simp [valT, mpObjective, inner_neg_left]

theorem neg_mem_unitVals (o : ObjRepT V d) (t : ℕ) {x : ℝ} (hx : x ∈ o.unitVals t) :
    -x ∈ o.unitVals t := by
  obtain ⟨E, hE, hI, u, v, M, h, rfl⟩ := hx
  exact ⟨E, hE, hI, u, -v, M, ⟨h.1, by rw [norm_neg]; exact h.2.1, h.2.2⟩,
    (o.valT_neg t M u v).symm⟩

theorem le_optT (o : ObjRepT V d) (t : ℕ) {x : ℝ} (hx : x ∈ o.unitVals t) : x ≤ o.optT t :=
  le_csSup (o.bddAbove_unitVals t) hx

theorem optT_nonneg (o : ObjRepT V d) (t : ℕ) : 0 ≤ o.optT t :=
  o.le_optT t (o.zero_mem_unitVals t)

/-- **Every unit value is at most the optimum in absolute value** (either sign is allowed). -/
theorem abs_le_optT (o : ObjRepT V d) (t : ℕ) {x : ℝ} (hx : x ∈ o.unitVals t) :
    |x| ≤ o.optT t :=
  abs_le.2 ⟨by have := o.le_optT t (o.neg_mem_unitVals t hx); linarith, o.le_optT t hx⟩

theorem valT_mem_unitVals (o : ObjRepT V d) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} {M : TKey V d → E →L[ℝ] E} (h : UnitData u v M) :
    o.valT t M u v ∈ o.unitVals t :=
  ⟨E, inferInstance, inferInstance, u, v, M, h, rfl⟩

/-- **The value of a rational mixture** (its rational data, cast to `ℝ`). -/
noncomputable def valRep (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) : ℝ :=
  ∑ j, (y.coef j : ℝ) * o.valT t (y.comp j).ops (ratVec (y.comp j).u) (ratVec (y.comp j).v)

/-- Size: width, number of entries, key sizes, bit lengths of all cores and endpoints. -/
def size (o : ObjRepT V d) : ℕ :=
  o.r + o.ent.length + (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum +
    ∑ i, (sizeQ (o.f i) + sizeQ (o.e i))

/-- The empty objective (value `0`). -/
def zero : ObjRepT V d := ⟨0, [], Fin.elim0, Fin.elim0⟩

theorem valT_zero (t : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (u v : E) : (zero : ObjRepT V d).valT t M u v = 0 := by
  unfold valT mpObjective
  have h : ∀ g : Fin (zero : ObjRepT V d).r → E, ∑ p, g p = 0 := fun g => Fin.sum_univ_zero g
  rw [h, inner_zero_right]

/-- The root objective: width `1`, no entries, `f = e = 1`; at level `0` its value is `⟨v, u⟩`. -/
def rootObj : ObjRepT V d := ⟨1, [], fun _ => 1, fun _ => 1⟩

theorem valT_rootObj_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (u v : E) : (rootObj : ObjRepT V d).valT 0 M u v = ⟪v, u⟫ := by
  simp only [valT, mpObjective, agg, rootObj, eR, fR, Rat.cast_one, one_smul]
  show ⟪v, ∑ _p : Fin 1, u⟫ = _
  simp

end ObjRepT

/-! ## Procedure types -/

/-- A compression procedure (per level): problem, level table, level, input, accuracy. -/
abbrev CompressProcT (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → PublicTable V d → ℕ →
    MixRepT V d → ℚ → MixRepT V d

/-- A linear-oracle procedure: layered objective, level, accuracy ↦ mixture. -/
abbrev LinOracleProcT (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → ObjRepT V d → ℕ → ℚ → MixRepT V d

/-- A contact-integration procedure: problem, level tables, number of levels, rational state,
level, accuracy ↦ the two objective components at that level. -/
abbrev ContactIntProcT (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → (ℕ → PublicTable V d) →
    (Lv : ℕ) → LPair V d Lv → ℕ → ℚ → ObjRepT V d × ObjRepT V d

/-- A damping procedure: problem, size bound `n` ↦ rational `D⁺`. -/
abbrev DampProcT (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → ℕ → V → ℚ

/-! ## Table size parameters -/

/-- `q = 1 + (d+2)|Letter d|`: the number of past types per address (`card_pastTypesAt_le`). -/
def qEff (d : ℕ) : ℕ := 1 + (d + 2) * Fintype.card (Letter d)

/-- Explicit size bounds of a table: at most `K` trials, supports of at most `Ns` tuples of length
at most `mm`, law entries of at most `B` bits. -/
def TabBound {V : Type*} {d : ℕ} (𝔗 : PublicTable V d) (K Ns mm B : ℕ) : Prop :=
  𝔗.k ≤ K ∧ 𝔗.SuppCardLE Ns ∧ 𝔗.TupleLenLE mm ∧ 𝔗.LawBitsLE B

/-- The table size parameter: the effective-outcome bound `Ns^K q^{K mm}` (`card_effOutcomes_le`)
plus the law bits. -/
def tabW (d K Ns mm B : ℕ) : ℕ := Ns ^ K * qEff d ^ (K * mm) + B

/-! ## Fixed table constants -/

section TabConst

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The fixed table constants** of integration.md: "We restrict to a bounded number of
independent trials with a bounded row and column sum majorant (A2)", and "a polynomial bound is
allowed to depend on `d`, fixed table constants, and the inverse accuracy".  A table has constants
`(a, CJ, k₀)` if it has at most `k₀` trials and satisfies (A2) with exponent `a` and a majorant
whose row and column sums are at most `CJ`.  These are exactly the `n`-independent clauses of the
hypothesis' `TableRes` (`TabConst.of_tableRes`); the `n`-dependent clauses (supports, tuple
lengths, law bits) enter the size bounds through `TabBound`/`tabW`. -/
def TabConst (a CJ : ℝ) (k₀ : ℕ) (𝔗 : PublicTable V d) : Prop :=
  𝔗.k ≤ k₀ ∧ ∃ J : V → V → ℝ, RowColBounded J CJ ∧ 𝔗.A2 a J

/-- The resource clauses of the hypothesis give the fixed table constants `(a, CJ, ⌊C⌋)`. -/
theorem TabConst.of_tableRes {C a CJ : ℝ} {n : ℕ} {s : ℝ} {𝔗 : PublicTable V d}
    (h : TableRes C a CJ n s 𝔗) : TabConst a CJ ⌊C⌋₊ 𝔗 :=
  ⟨Nat.le_floor h.1, h.2.2.2.2⟩

/-- The empty table has every set of table constants with `CJ ≥ 0`. -/
theorem tabConst_empty (V : Type*) [Fintype V] [DecidableEq V] (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ)
    (k₀ : ℕ) : TabConst a CJ k₀ (PublicTable.empty V d) := by
  refine ⟨Nat.zero_le _, fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ => by simpa using hCJ,
    fun _ => by simpa using hCJ⟩, fun t p u ℓ v => ?_⟩
  show ∑ i : Fin 0, _ ≤ _
  simp

end TabConst

/-! ## The specifications -/

section Specs

variable {d : ℕ}

/-- **INTEG-COMPRESS on public tables (per level; integration.md §5).**  For all fixed table
constants `(a, CJ, k₀)` (`TabConst`) there is one constant `C` such that for every problem, table
`𝔗` **with these constants**, level `t`, admissible gauge-`≤ 1` input `m` and rational `η > 0`: the
output is admissible of gauge `≤ 1`, has size `≤ (n + tabW + t + ⌈1/η⌉ + 2)^C` for every table bound
(**independent of `m`**), and is within `η` of `m` in the level-`t` live norm on `𝔗`.  The exponent
may depend on `d` and the table constants, as integration.md allows ("a polynomial bound is
allowed to depend on `d`, fixed table constants, and the inverse accuracy"). -/
def CompressSpecT (hd : 2 ≤ d) (compress : CompressProcT d) : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (t : ℕ) (m : MixRepT V d) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
    m.Admissible → m.gauge ≤ 1 →
      (compress V P 𝔗 t m η).Admissible ∧ (compress V P 𝔗 t m η).gauge ≤ 1 ∧
      (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
        (compress V P 𝔗 t m η).size ≤ (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
      (P.toTree hd).levelNormSq (m.eval P 𝔗 - (compress V P 𝔗 t m η).eval P 𝔗) t ≤ (η : ℝ) ^ 2

/-- **LIN-ORACLE on layered objectives (§4, §4.1).**  One constant `C` such that for every layered
objective `o`, level `t` and `η₀ > 0`: the output is an admissible gauge-`≤ 1` rational mixture
whose value is within `η₀` of the **defined** optimum `optT o t` (sup over the real unit ball of
key-space data), of size `≤ (size o + t + ⌈1/η₀⌉ + 2)^C`. -/
def LinOracleSpecT (linOracle : LinOracleProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
    (linOracle V o t η₀).Admissible ∧ (linOracle V o t η₀).gauge ≤ 1 ∧
    o.optT t - η₀ ≤ o.valRep t (linOracle V o t η₀) ∧
    (linOracle V o t η₀).size ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C

/-- **INTEG-CONTACT on public tables (algorithm.md §4; integration.md §4).**  For all fixed table
constants `(a, CJ, k₀)` there is one constant `C` such that for every problem, level tables `tabs`
**all with these constants**, admissible rational state `x` (with `Lv` levels) **of known radius
`ρ`** (every level mixture of both components has gauge `≤ ρ`), level `t` and `η > 0`: the two
output objectives approximate the two negated (A5) components at `evalPairL P tabs x`, applied to
the level-`t` slice of the reading on `tabs t`, to `η`, **uniformly over all real unit key-space
data**; and for every bound of the tables the total size is
`≤ (n + tabW + size x + ρ + Lv + t + ⌈1/η⌉ + 2)^C`.  The radius enters polynomially, as in the
source ("dividing out their radii first … the known radii cost only polynomial losses in
accuracy"): the source's cost is polynomial in `ρ/η`, not in `log ρ`.  The step factor is that of
the HYP-M table. -/
def ContactIntSpecT (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (contactInt : ContactIntProcT d) :
    Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |(contactInt V P tabs Lv x t η).1.valT t M u v -
            a5Fst hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η ∧
        |(contactInt V P tabs Lv x t η).2.valT t M u v -
            a5Snd hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η) ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        (contactInt V P tabs Lv x t η).1.size + (contactInt V P tabs Lv x t η).2.size ≤
          (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C

/-- **DAMP (scale.md §6, algorithm.md §3).**  One constant `C` such that on every problem with at
most `n` vertices in `S` the rational `D⁺` lies in the damping sandwich and each entry has bit
length `sizeQ ≤ (n + 2)^C`. -/
def DampSpecT (dampP : DampProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
    P.S.card ≤ n →
    P.DampSandwich (fun v => (dampP V P n v : ℝ)) n ∧ ∀ v, sizeQ (dampP V P n v) ≤ (n + 2) ^ C

/-- The cycle sum is nonnegative. -/
theorem cycleSum_nonneg' {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) : 0 ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) ?_)
  unfold Walks.greenTail
  exact Finset.sum_nonneg fun p _ => by positivity

/-- **The explicit rounding of the cycle sum**: `D⁺(v) = ⌈D(v)·4(n+1)⌉ / (4(n+1))`.  (The
algorithm computes `D` to accuracy `1/(4(n+1)^2)` per length by scalar integration, algorithm.md
§3; here the exact real cycle sum is rounded, so the procedure is `noncomputable` as a Lean
function, but no choice is involved.) -/
noncomputable def dampRound : DampProcT d := fun V _ _ P n v =>
  (⌈cycleSum P.GS d v * (4 * ((n : ℝ) + 1))⌉₊ : ℚ) / ((4 * (n + 1) : ℕ) : ℚ)

/-- **`DampSpecT` is satisfiable, by the explicit rounding `dampRound`** (exponent `4`): the cycle
sum lies in `[0, 3/4]` (P14), so `⌈D·M⌉/M ∈ [D, D + 1/M] ⊆ [D, min(1, D + 1/(n+1))]` for
`M = 4(n+1)`, and numerator and denominator are at most `M`. -/
theorem dampSpecT_dampRound (hd : 2 ≤ d) : DampSpecT (dampRound (d := d)) := by
  refine ⟨4, fun V _ _ P n _ => ⟨fun v => ?_, fun v => ?_⟩⟩ <;>
  · set D := cycleSum P.GS d v with hDdef
    have h34 : D ≤ 3 / 4 := cycleSum_le_three_quarters d hd P.GS (fun w => P.GS_degree_le w) v
    have hD0 : 0 ≤ D := cycleSum_nonneg' P.GS d v
    set M : ℕ := 4 * (n + 1) with hMdef
    have hMr : ((M : ℕ) : ℝ) = 4 * ((n : ℝ) + 1) := by rw [hMdef]; push_cast; ring
    have hM0 : (0 : ℝ) < (M : ℝ) := by rw [hMr]; positivity
    set k : ℕ := ⌈D * (4 * ((n : ℝ) + 1))⌉₊ with hkdef
    have hk1 : D * (M : ℝ) ≤ k := by rw [hMr]; exact Nat.le_ceil _
    have hk2 : (k : ℝ) < D * (M : ℝ) + 1 := by
      rw [hMr]; exact Nat.ceil_lt_add_one (mul_nonneg hD0 (by positivity))
    have hq : ((dampRound V P n v : ℚ) : ℝ) = (k : ℝ) / (M : ℝ) := by
      simp only [dampRound]
      push_cast
      rw [hMr]
    first
    | -- the sandwich
      show D ≤ ((dampRound V P n v : ℚ) : ℝ) ∧
        ((dampRound V P n v : ℚ) : ℝ) ≤ min 1 (D + 1 / ((n : ℝ) + 1))
      rw [hq]
      refine ⟨(le_div_iff₀ hM0).2 hk1, ?_⟩
      have hup : (k : ℝ) / (M : ℝ) ≤ D + 1 / (M : ℝ) := by
        rw [div_le_iff₀ hM0, add_mul, one_div, inv_mul_cancel₀ hM0.ne']
        linarith
      have hM4 : (4 : ℝ) ≤ M := by rw [hMr]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hMn : (n : ℝ) + 1 ≤ M := by rw [hMr]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have h1M : 1 / (M : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM4
      have h1Mn : 1 / (M : ℝ) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hMn
      exact le_min (by linarith) (by linarith)
    | -- the bit length
      have hkM : k ≤ M := by
        have : (k : ℝ) < (M : ℝ) + 1 := by nlinarith
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      have hs := CriticalCounting.Ising.Cost.sizeQ_div_le (k : ℚ) (M : ℚ)
      have hsk : sizeQ (k : ℚ) ≤ k + 1 := by
        rw [CriticalCounting.Ising.Cost.sizeQ_natCast]
        have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k))
        omega
      have hsM : sizeQ (M : ℚ) ≤ M + 1 := by
        rw [CriticalCounting.Ising.Cost.sizeQ_natCast]
        have := Nat.size_le.2 (Nat.lt_two_pow_self (n := M))
        omega
      have h3 : 8 ≤ (n + 2) ^ 3 :=
        (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_left (by omega) 3
      have h4 : (n + 2) ^ 4 = (n + 2) ^ 3 * (n + 2) := pow_succ _ _
      show sizeQ ((k : ℚ) / (M : ℚ)) ≤ (n + 2) ^ 4
      have : 2 * M + 2 ≤ (n + 2) ^ 4 := by rw [h4, hMdef]; nlinarith
      omega

/-- **`DampSpecT` is satisfiable.** -/
theorem exists_dampSpecT (hd : 2 ≤ d) : ∃ dampP : DampProcT d, DampSpecT dampP :=
  ⟨dampRound, dampSpecT_dampRound hd⟩

end Specs

end CritFPTAS
