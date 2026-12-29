import CritFPTAS.PublicTableDraw
import CritFPTAS.PublicTableAppend
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# APPROXHYP FT-4 (nodes R1, R2, R3): contact-ball algebra on the same trials

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F3/F4, §1.5, §2.3 R1–R3, §3 FT-4.

Sources (verbatim):

* `proof/algorithm.md:25`: "One matrix at each departure reads all trials jointly, also seeing the
  current raw data. … Average the scalar product over the draws for each raw path. These functions
  form the contact ball. … Complex functions can be projected to real parts by realifying the
  spaces."
* `proof/readout.md:109–111` (R24): at the retained degrees (B25) is the coefficient in
  `M_T c_* U E[Q D S]` — the three factors `Q`, `D`, `S` are formed **pathwise, on the same draws**,
  and the expectation is taken of their product ("tensor before expectation", V3 C4).
* `proof/readout.md:127–131`: "For any scalar product `Y = ∏_j y_j` of local factors … use the local
  contractions `(y_j/|y_j|) exp(iω log|y_j|)` … The factors are read **after seeing the outcome** of
  the public tuple at that time. … No independence between the three factors is needed here."
* `proof/readout.md:133`: "The total number of trial blocks is bounded and their envelopes add in
  (A2)."

## What is new here, and what is reused

`PublicTable.lean` defines the contact ball through the per-step averages `tableStep`; a product of
two readings is **not** a reading (`E[X]E[Y] ≠ E[XY]`).  The source multiplies factors *before*
averaging over the draws.  This file therefore works with **pathwise** values: a function of the
history `w` **and** of the draw sequence `D` along it (a joint tuple of the `k` trials of the table
at every departure), with the literal draw semantics of `PublicTableDraw.lean` (`jointSupp`,
`jointWeight`, `jointProd`; `drawAvg_eq` identifies the average with `tableAgg`).

* `PathFn`, `TableMatsK`, `stepMatK`, `jointProdK` — pathwise functions and contraction products
  over `𝕜 = ℝ` or `ℂ` (`RCLike 𝕜`); for `𝕜 = ℝ`, `TableMatsK ℝ = TableMats` and `jointProdK` is
  `jointProd` verbatim.
* `IsPathReading 𝕜`, `InPathGauge 𝕜` — pathwise contraction products with unit endpoints, and
  finite mixtures with `∑ ‖c_i‖ ≤ N`; `pathAvg` — the draw average `∑_D jointWeight(D) • X(D)`.
* `LocalScalar`, `stepScalar`, `pathScalar` — products of scalar local factors read after the
  outcome (`1` at dead departures, like `stepMat = id`).
* `PathFn.liftLeft`, `PathFn.liftRight` — path functions of one block of an appended table.
* `𝕜 : Type` (not `Type*`, statement review §6.5): `IsPathReading` quantifies over `E : Type`, and
  the witnesses `E = 𝕜` (R2) and `E = EuclideanSpace 𝕜 (Fin K)` (R6) must live in `Type`.  `ℝ` and
  `ℂ` are in `Type`, so no use is lost.

Frozen main statements (all `sorry` at freeze time; **all proved** in proof round 1, 2026-12-23,
axioms `propext, Classical.choice, Quot.sound`; log in design §6.5.2):

* **R1** `IsPathReading.mul`, `InPathGauge.mul` — pathwise products on the **same** trials, gauges
  multiply.  *New:* UADAT's `InGaugeT.mul_mono` (`UADATTensor.lean`) multiplies only a monomial
  (`OrthoCols`) second factor on an **independent** appended table; here both factors are arbitrary
  contraction products on arbitrary (possibly infinite-dimensional) spaces reading the same draws.
  Intended proof: matrices `TensorProduct.mapL M₁ M₂`, endpoints `u₁ ⊗ₜ u₂`, `v₁ ⊗ₜ v₂`
  (Mathlib `Analysis/InnerProductSpace/TensorProduct`: `norm_mapL_le`, `inner_tmul`, `norm_tmul`,
  `mapL_mul`, `mapL_id_id`).
* `isTableReading_drawAvg_mul` — the FT-4 draft form of R1 (real, one table).
* `inGaugeT_mul_append` — R1 across independent blocks: gauge `N₁` on `𝔗₁` times gauge `N₂` on `𝔗₂`
  has gauge `N₁ N₂` on `𝔗₁.append 𝔗₂`.  *Generalizes* UADAT `InGaugeT.mul_mono` (whose second
  factor must be a monomial reading).
* **R2** `isPathReading_pathScalar` — a product of scalar local factors of modulus `≤ 1` is a path
  reading; `isTableReading_drawAvg_scalar` — the FT-4 draft form (real).
* **R3** `InPathGauge.re` — realification: the real part of a `𝕜`-path function of gauge `N` has
  real gauge `N`; `IsPathReading.inGaugeT_re_smul` — the FT-4 draft form: `Re(c · avg X)` has table
  gauge `‖c‖`.
* Bridges `InPathGauge.inGaugeT_pathAvg` (the draw average of a real path function of gauge `N` has
  table gauge `N`, via `drawAvg_eq`) and `exists_inPathGauge_of_inGaugeT` (conversely every table
  gauge function is such an average).

Proved helpers (not frozen): closure (`InPathGauge.mono/add/smul/congr/nonneg`,
`inPathGauge_zero`, `IsPathReading.inPathGauge_one`); `jointProdK_zero/succ`, `jointProdK_mapL`
(R1), `jointProdK_scalar_apply` (R2), `IsPathReading.re_smul` (R3, one reading);
`pathAvg_congr/sum`, `re_mul_pathAvg`, `IsPathReading.isTableReading_pathAvg`,
`IsTableReading.exists_isPathReading` (bridges); and, for appended tables (statement review item 3),
`mem_stepSupp_append`, `stepWeight_append`, `sum_jointSupp_append` (the joint law of an appended
table is the product law), `IsPathReading.lift_left/right`, `InPathGauge.lift_left/right`,
`pathAvg_lift_left/right`, `pathAvg_mul_append`.
-/

namespace CritFPTAS.AH

open Finset
open scoped InnerProductSpace RealInnerProductSpace TensorProduct

/-! ## Pathwise functions and pathwise contraction products -/

/-- A **pathwise function** on a table with `k` trials: a value in `𝕜` for every history `w` of
length `t` and every draw sequence `D : Fin t → Fin k → List V` along it (`D j` is the joint tuple
drawn at the departure `j`, `j = 0` the most recent, as in `PublicTableDraw.jointSupp`). -/
abbrev PathFn (V : Type*) (d k : ℕ) (𝕜 : Type*) : Type _ :=
  (t : ℕ) → Word d t → (Fin t → Fin k → List V) → 𝕜

/-- `𝕜`-linear table matrices, indexed like `TableMats` (time, incoming dart, raw letter, joint
report).  For `𝕜 = ℝ` this is `TableMats`. -/
abbrev TableMatsK (𝕜 : Type*) [RCLike 𝕜] (V : Type*) (d k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :=
  ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → E →L[𝕜] E

/-- Scalar local factors: a value for every time, incoming dart, raw letter and joint report. -/
abbrev LocalScalar (V : Type*) (d k : ℕ) (𝕜 : Type*) :=
  ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → 𝕜

section Defs

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The `𝕜`-matrix read at the departure after `h` with letter `ℓ` and joint draw `T` (the identity
on a dead history); the `𝕜`-version of `stepMat`. -/
noncomputable def stepMatK (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (M : TableMatsK 𝕜 V d 𝔗.k E) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) : E →L[𝕜] E :=
  match P.run h with
  | some st => M t st.pred st.cur ℓ (P.report h T)
  | none => ContinuousLinearMap.id 𝕜 E

/-- The pathwise product `M(o_0) ⋯ M(o_{t-1})` of a draw sequence (`o_j` the joint report at the
departure `j`); the `𝕜`-version of `jointProd`. -/
noncomputable def jointProdK (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (M : TableMatsK 𝕜 V d 𝔗.k E) (t : ℕ)
    (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) : E →L[𝕜] E :=
  (List.ofFn fun j => stepMatK P 𝔗 M (stepHist t w j).2 (w j) (D j)).prod

variable (𝕜) in
/-- `X` is a **path reading** of the table `𝔗`: for every history and every draw sequence, `X` is
the scalar product `⟪v, M(o_0) ⋯ M(o_{t-1}) u⟫` of one contraction product with unit endpoints,
whose matrices are indexed by time, incoming dart, raw letter and the joint trial report.  (Before
the draw average; compare `IsTableReading` and `isTableReading_iff_drawAvg`.) -/
def IsPathReading (P : DirectedProblem V d) (𝔗 : PublicTable V d) (X : PathFn V d 𝔗.k 𝕜) :
    Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace 𝕜 E) (u v : E)
    (M : TableMatsK 𝕜 V d 𝔗.k E),
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) ∧
      ∀ t (w : Word d t) (D : Fin t → Fin 𝔗.k → List V),
        X t w D = ⟪v, jointProdK P 𝔗 M t w D u⟫_𝕜

variable (𝕜) in
/-- `X` has **path gauge at most `N`**: a finite mixture of path readings with `∑ ‖c_i‖ ≤ N`. -/
def InPathGauge (P : DirectedProblem V d) (𝔗 : PublicTable V d) (N : ℝ) (X : PathFn V d 𝔗.k 𝕜) :
    Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → 𝕜) (g : ι → PathFn V d 𝔗.k 𝕜),
    (∑ i, ‖c i‖ ≤ N) ∧ (∀ i, IsPathReading 𝕜 P 𝔗 (g i)) ∧
      ∀ t (w : Word d t) (D : Fin t → Fin 𝔗.k → List V), X t w D = ∑ i, c i * g i t w D

/-- The **draw average** of a pathwise function: `∑_D jointWeight(D) • X(D)` over the joint
support (independent trials, independent departures; `sum_jointWeight`). -/
noncomputable def pathAvg (P : DirectedProblem V d) (𝔗 : PublicTable V d) (X : PathFn V d 𝔗.k 𝕜) :
    (t : ℕ) → Word d t → 𝕜 :=
  fun t w => ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D • X t w D

/-- The scalar local factor at the departure after `h` with letter `ℓ` and joint draw `T`, read
after the outcome; `1` on a dead history (no departure). -/
noncomputable def stepScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k 𝕜) {t : ℕ} (h : Word d t) (ℓ : Letter d) (T : Fin 𝔗.k → List V) :
    𝕜 :=
  match P.run h with
  | some st => y t st.pred st.cur ℓ (P.report h T)
  | none => 1

/-- The **pathwise product of scalar local factors** `∏_j y(o_j)` along a draw sequence. -/
noncomputable def pathScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k 𝕜) : PathFn V d 𝔗.k 𝕜 :=
  fun t w D => ∏ j, stepScalar P 𝔗 y (stepHist t w j).2 (w j) (D j)

/-- A path function of `𝔗₁` read on `𝔗₁.append 𝔗₂`: it sees only the draws of the trials of `𝔗₁`
(`Fin.castAdd`). -/
def PathFn.liftLeft {𝔗₁ : PublicTable V d} (𝔗₂ : PublicTable V d) (X : PathFn V d 𝔗₁.k 𝕜) :
    PathFn V d (𝔗₁.append 𝔗₂).k 𝕜 :=
  fun t w D => X t w (fun j i => D j (Fin.castAdd 𝔗₂.k i))

/-- A path function of `𝔗₂` read on `𝔗₁.append 𝔗₂`: it sees only the draws of the trials of `𝔗₂`
(`Fin.natAdd`). -/
def PathFn.liftRight (𝔗₁ : PublicTable V d) {𝔗₂ : PublicTable V d} (X : PathFn V d 𝔗₂.k 𝕜) :
    PathFn V d (𝔗₁.append 𝔗₂).k 𝕜 :=
  fun t w D => X t w (fun j i => D j (Fin.natAdd 𝔗₁.k i))

end Defs

/-! ## Closure of the path gauge (proved helpers, mirroring `PublicTableLemmas`) -/

section Closure

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : DirectedProblem V d} {𝔗 : PublicTable V d}

theorem InPathGauge.mono {N N' : ℝ} {X : PathFn V d 𝔗.k 𝕜} (h : InPathGauge 𝕜 P 𝔗 N X)
    (hNN : N ≤ N') : InPathGauge 𝕜 P 𝔗 N' X := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  exact ⟨ι, hι, c, g, hc.trans hNN, hg, hX⟩

theorem IsPathReading.inPathGauge_one {X : PathFn V d 𝔗.k 𝕜} (h : IsPathReading 𝕜 P 𝔗 X) :
    InPathGauge 𝕜 P 𝔗 1 X :=
  ⟨PUnit, inferInstance, fun _ => 1, fun _ => X, by simp, fun _ => h, fun t w D => by simp⟩

theorem InPathGauge.add {N₁ N₂ : ℝ} {X Y : PathFn V d 𝔗.k 𝕜} (h₁ : InPathGauge 𝕜 P 𝔗 N₁ X)
    (h₂ : InPathGauge 𝕜 P 𝔗 N₂ Y) :
    InPathGauge 𝕜 P 𝔗 (N₁ + N₂) (fun t w D => X t w D + Y t w D) := by
  obtain ⟨ι₁, hι₁, c₁, g₁, hc₁, hg₁, hX⟩ := h₁
  obtain ⟨ι₂, hι₂, c₂, g₂, hc₂, hg₂, hY⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim c₁ c₂, Sum.elim g₁ g₂, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simpa using add_le_add hc₁ hc₂
  · rintro (i | i)
    · exact hg₁ i
    · exact hg₂ i
  · intro t w D
    dsimp only
    rw [Fintype.sum_sum_type, hX, hY]
    simp

theorem InPathGauge.smul {N : ℝ} {X : PathFn V d 𝔗.k 𝕜} (h : InPathGauge 𝕜 P 𝔗 N X) (a : 𝕜) :
    InPathGauge 𝕜 P 𝔗 (‖a‖ * N) (fun t w D => a * X t w D) := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  refine ⟨ι, hι, fun i => a * c i, g, ?_, hg, fun t w D => ?_⟩
  · simp_rw [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg a)
  · dsimp only
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A path function equal pointwise to one of path gauge `N` has path gauge `N`. -/
theorem InPathGauge.congr {N : ℝ} {X X' : PathFn V d 𝔗.k 𝕜} (h : InPathGauge 𝕜 P 𝔗 N X)
    (hXX : ∀ t (w : Word d t) D, X' t w D = X t w D) : InPathGauge 𝕜 P 𝔗 N X' := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  exact ⟨ι, hι, c, g, hc, hg, fun t w D => (hXX t w D).trans (hX t w D)⟩

/-- The path gauge bound is nonnegative. -/
theorem InPathGauge.nonneg {N : ℝ} {X : PathFn V d 𝔗.k 𝕜} (h : InPathGauge 𝕜 P 𝔗 N X) :
    0 ≤ N := by
  obtain ⟨ι, _, c, g, hc, -, -⟩ := h
  exact (Finset.sum_nonneg fun i _ => norm_nonneg (c i)).trans hc

/-- The zero path function has path gauge `0`. -/
theorem inPathGauge_zero (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    InPathGauge 𝕜 P 𝔗 0 (fun _ _ _ => 0) :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, by simp, fun i => i.elim, fun t w D => by simp⟩

/-! ### The product structure of `jointProdK` -/

@[simp] theorem jointProdK_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (M : TableMatsK 𝕜 V d 𝔗.k E) (w : Word d 0) (D : Fin 0 → Fin 𝔗.k → List V) :
    jointProdK P 𝔗 M 0 w D = 1 := by
  simp [jointProdK]

/-- `jointProdK` along `w` of length `t + 1`: the most recent departure acts last. -/
theorem jointProdK_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (M : TableMatsK 𝕜 V d 𝔗.k E) {t : ℕ} (w : Word d (t + 1))
    (D : Fin (t + 1) → Fin 𝔗.k → List V) :
    jointProdK P 𝔗 M (t + 1) w D =
      stepMatK P 𝔗 M (Fin.tail w) (w 0) (D 0) * jointProdK P 𝔗 M t (Fin.tail w) (Fin.tail D) := by
  simp only [jointProdK, List.ofFn_succ, List.prod_cons, stepHist_zero, stepHist_succ]
  rfl

end Closure

/-! ## R1: pathwise products on the same trials -/

section Product

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : DirectedProblem V d} {𝔗 : PublicTable V d}

theorem stepMatK_mapL {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] (M₁ : TableMatsK 𝕜 V d 𝔗.k E₁)
    (M₂ : TableMatsK 𝕜 V d 𝔗.k E₂) {t : ℕ} (h : Word d t) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) :
    stepMatK P 𝔗 (fun t p c ℓ o => TensorProduct.mapL (M₁ t p c ℓ o) (M₂ t p c ℓ o)) h ℓ T =
      TensorProduct.mapL (stepMatK P 𝔗 M₁ h ℓ T) (stepMatK P 𝔗 M₂ h ℓ T) := by
  unfold stepMatK
  split
  · rfl
  · rw [TensorProduct.mapL_id_id]

theorem list_prod_mapL {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] :
    ∀ L : List ((E₁ →L[𝕜] E₁) × (E₂ →L[𝕜] E₂)),
      (L.map fun x => TensorProduct.mapL x.1 x.2).prod =
        TensorProduct.mapL (L.map Prod.fst).prod (L.map Prod.snd).prod
  | [] => by
    simp only [List.map_nil, List.prod_nil]
    exact TensorProduct.mapL_id_id.symm
  | x :: L => by
    simp only [List.map_cons, List.prod_cons]
    rw [list_prod_mapL L, TensorProduct.mapL_mul]

/-- The pathwise product of tensor matrices is the tensor of the pathwise products. -/
theorem jointProdK_mapL {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] (M₁ : TableMatsK 𝕜 V d 𝔗.k E₁)
    (M₂ : TableMatsK 𝕜 V d 𝔗.k E₂) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    jointProdK P 𝔗 (fun t p c ℓ o => TensorProduct.mapL (M₁ t p c ℓ o) (M₂ t p c ℓ o)) t w D =
      TensorProduct.mapL (jointProdK P 𝔗 M₁ t w D) (jointProdK P 𝔗 M₂ t w D) := by
  unfold jointProdK
  have := list_prod_mapL (𝕜 := 𝕜) (List.ofFn fun j =>
    (stepMatK P 𝔗 M₁ (stepHist t w j).2 (w j) (D j), stepMatK P 𝔗 M₂ (stepHist t w j).2 (w j) (D j)))
  simp only [List.map_ofFn] at this
  rw [show (List.ofFn fun j => stepMatK P 𝔗
      (fun t p c ℓ o => TensorProduct.mapL (M₁ t p c ℓ o) (M₂ t p c ℓ o))
      (stepHist t w j).2 (w j) (D j)) = List.ofFn ((fun x => TensorProduct.mapL x.1 x.2) ∘ fun j =>
        (stepMatK P 𝔗 M₁ (stepHist t w j).snd (w j) (D j),
          stepMatK P 𝔗 M₂ (stepHist t w j).snd (w j) (D j))) from by
      congr 1; funext j; simp only [Function.comp_apply, stepMatK_mapL]]
  rw [this]
  rfl

/-- **R1 (TENSOR, same trials)** (`readout.md:109–111`, (R24); `readout.md:131`, "No independence
between the three factors is needed"): the pathwise product of two path readings of the same table
— both reading the **same** draws — is a path reading (matrices `TensorProduct.mapL M₁ M₂`, endpoints
`u₁ ⊗ₜ u₂`, `v₁ ⊗ₜ v₂`). -/
theorem IsPathReading.mul {X Y : PathFn V d 𝔗.k 𝕜} (hX : IsPathReading 𝕜 P 𝔗 X)
    (hY : IsPathReading 𝕜 P 𝔗 Y) :
    IsPathReading 𝕜 P 𝔗 (fun t w D => X t w D * Y t w D) := by
  obtain ⟨E₁, i1, i2, u₁, v₁, M₁, hu₁, hv₁, hM₁, hX⟩ := hX
  obtain ⟨E₂, j1, j2, u₂, v₂, M₂, hu₂, hv₂, hM₂, hY⟩ := hY
  refine ⟨E₁ ⊗[𝕜] E₂, inferInstance, inferInstance, u₁ ⊗ₜ u₂, v₁ ⊗ₜ v₂,
    fun t p c ℓ o => TensorProduct.mapL (M₁ t p c ℓ o) (M₂ t p c ℓ o), ?_, ?_, ?_, ?_⟩
  · rw [TensorProduct.norm_tmul]; nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  · rw [TensorProduct.norm_tmul]; nlinarith [norm_nonneg v₁, norm_nonneg v₂]
  · intro t p c ℓ o
    refine (TensorProduct.norm_mapL_le _ _).trans ?_
    nlinarith [hM₁ t p c ℓ o, hM₂ t p c ℓ o, norm_nonneg (M₁ t p c ℓ o),
      norm_nonneg (M₂ t p c ℓ o)]
  · intro t w D
    dsimp only
    rw [jointProdK_mapL, TensorProduct.mapL_tmul, TensorProduct.inner_tmul, hX, hY]

/-- **R1, gauge form**: pathwise products of path-gauge functions on the same trials; the gauges
multiply. -/
theorem InPathGauge.mul {N₁ N₂ : ℝ} {X Y : PathFn V d 𝔗.k 𝕜} (hX : InPathGauge 𝕜 P 𝔗 N₁ X)
    (hY : InPathGauge 𝕜 P 𝔗 N₂ Y) :
    InPathGauge 𝕜 P 𝔗 (N₁ * N₂) (fun t w D => X t w D * Y t w D) := by
  obtain ⟨ι₁, hι₁, c₁, g₁, hc₁, hg₁, hX⟩ := hX
  obtain ⟨ι₂, hι₂, c₂, g₂, hc₂, hg₂, hY⟩ := hY
  refine ⟨ι₁ × ι₂, inferInstance, fun q => c₁ q.1 * c₂ q.2,
    fun q t w D => g₁ q.1 t w D * g₂ q.2 t w D, ?_, fun q => (hg₁ q.1).mul (hg₂ q.2), ?_⟩
  · have h1 : 0 ≤ ∑ i, ‖c₁ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i, ‖c₂ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    calc ∑ q : ι₁ × ι₂, ‖c₁ q.1 * c₂ q.2‖ = (∑ i, ‖c₁ i‖) * ∑ j, ‖c₂ j‖ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          simp only [norm_mul]
      _ ≤ N₁ * N₂ := mul_le_mul hc₁ hc₂ h2 (h1.trans hc₁)
  · intro t w D
    dsimp only
    rw [hX, hY, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end Product

/-! ## R2: scalar local factors -/

section Scalar

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem list_prod_ofFn_smul_id_apply : ∀ {n : ℕ} (a : Fin n → 𝕜) (x : 𝕜),
    (List.ofFn fun j => a j • ContinuousLinearMap.id 𝕜 𝕜).prod x = (∏ j, a j) * x
  | 0, a, x => by simp
  | n + 1, a, x => by
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
      list_prod_ofFn_smul_id_apply (fun j => a j.succ) x, Fin.prod_univ_succ]
    simp [mul_assoc]

/-- The matrices `y • id` multiply to `pathScalar • id` along a draw sequence. -/
theorem jointProdK_scalar_apply (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k 𝕜) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) (x : 𝕜) :
    jointProdK P 𝔗 (fun t p c ℓ o => y t p c ℓ o • ContinuousLinearMap.id 𝕜 𝕜) t w D x =
      pathScalar P 𝔗 y t w D * x := by
  have hstep : ∀ {t' : ℕ} (h : Word d t') (ℓ : Letter d) (T : Fin 𝔗.k → List V),
      stepMatK P 𝔗 (fun t p c ℓ o => y t p c ℓ o • ContinuousLinearMap.id 𝕜 𝕜) h ℓ T =
        stepScalar P 𝔗 y h ℓ T • ContinuousLinearMap.id 𝕜 𝕜 := by
    intro t' h ℓ T
    rcases hr : P.run h with _ | st
    · simp only [stepMatK, stepScalar, hr, one_smul]
    · simp only [stepMatK, stepScalar, hr]
  unfold jointProdK pathScalar
  simp only [hstep]
  exact list_prod_ofFn_smul_id_apply _ x

/-- **R2 (SCALAR)** (`readout.md:127–131`, "the local contractions `(y_j/|y_j|) exp(iω log|y_j|)` …
read after seeing the outcome of the public tuple at that time"): a pathwise product of scalar local
factors of modulus at most one is a path reading (`E = 𝕜`, matrices `y • id`). -/
theorem isPathReading_pathScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k 𝕜) (hy : ∀ t p c ℓ o, ‖y t p c ℓ o‖ ≤ 1) :
    IsPathReading 𝕜 P 𝔗 (pathScalar P 𝔗 y) := by
  refine ⟨𝕜, inferInstance, inferInstance, 1, 1,
    fun t p c ℓ o => y t p c ℓ o • ContinuousLinearMap.id 𝕜 𝕜, by simp, by simp, ?_, ?_⟩
  · intro t p c ℓ o
    refine (norm_smul_le (y t p c ℓ o) (ContinuousLinearMap.id 𝕜 𝕜)).trans ?_
    calc ‖y t p c ℓ o‖ * ‖ContinuousLinearMap.id 𝕜 𝕜‖ ≤ 1 * 1 :=
          mul_le_mul (hy _ _ _ _ _) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro t w D
    rw [jointProdK_scalar_apply]
    simp

end Scalar

/-! ## R3: realification, and the bridges to `InGaugeT` -/

section Real

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : DirectedProblem V d} {𝔗 : PublicTable V d}

/-- **Realification of one path reading**: for `‖c‖ ≤ 1`, `Re(c · X)` is a real path reading
(`E` with `InnerProductSpace.rclikeToReal`, matrices restricted to `ℝ`, endpoint `c̄ • v`). -/
theorem IsPathReading.re_smul {X : PathFn V d 𝔗.k 𝕜} (h : IsPathReading 𝕜 P 𝔗 X) (c : 𝕜)
    (hc : ‖c‖ ≤ 1) : IsPathReading ℝ P 𝔗 (fun t w D => RCLike.re (c * X t w D)) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hX⟩ := h
  let iR : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  let M' : TableMatsK ℝ V d 𝔗.k E := fun t p c' ℓ o => (M t p c' ℓ o).restrictScalars ℝ
  have hstep : ∀ {t' : ℕ} (h : Word d t') (ℓ : Letter d) (T : Fin 𝔗.k → List V) (x : E),
      stepMatK P 𝔗 M' h ℓ T x = stepMatK P 𝔗 M h ℓ T x := by
    intro t' h ℓ T x
    rcases hr : P.run h with _ | st
    · simp only [stepMatK, hr, ContinuousLinearMap.id_apply]
    · simp only [stepMatK, hr]
      rfl
  have key : ∀ (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) (x : E),
      jointProdK P 𝔗 M' t w D x = jointProdK P 𝔗 M t w D x := by
    intro t
    induction t with
    | zero => intro w D x; simp
    | succ t ih =>
      intro w D x
      rw [jointProdK_succ, jointProdK_succ, mul_apply_eq_comp,
        mul_apply_eq_comp, ih, hstep]
  refine ⟨E, i1, iR, u, (starRingEnd 𝕜) c • v, M', hu, ?_, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_conj]
    calc ‖c‖ * ‖v‖ ≤ 1 * 1 := mul_le_mul hc hv (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro t p c' ℓ o
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact hM _ _ _ _ _
  · intro t w D
    dsimp only
    rw [hX, real_inner_eq_re_inner 𝕜, inner_smul_left, key]
    simp

/-- **R3 (REAL)** (`algorithm.md:25`, "Complex functions can be projected to real parts by
realifying the spaces"): the real part of a `𝕜`-path function of gauge `N` has real path gauge `N`
(realify `E` by `InnerProductSpace.rclikeToReal`, restrict the matrices to `ℝ`; `Re(c ⟪v, x⟫) =
⟪c̄ v, x⟫_ℝ` with `‖c̄ v‖ ≤ ‖c‖`). -/
theorem InPathGauge.re {N : ℝ} {X : PathFn V d 𝔗.k 𝕜} (h : InPathGauge 𝕜 P 𝔗 N X) :
    InPathGauge ℝ P 𝔗 N (fun t w D => RCLike.re (X t w D)) := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  let c' : ι → 𝕜 := fun i => if c i = 0 then 0 else ((‖c i‖ : ℝ) : 𝕜)⁻¹ * c i
  have hc' : ∀ i, ‖c' i‖ ≤ 1 := by
    intro i
    by_cases h0 : c i = 0
    · simp [c', h0]
    · have hn : ‖c i‖ ≠ 0 := norm_ne_zero_iff.2 h0
      simp only [c', h0, if_false, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm]
      rw [inv_mul_cancel₀ hn]
  have hcc : ∀ i, ((‖c i‖ : ℝ) : 𝕜) * c' i = c i := by
    intro i
    by_cases h0 : c i = 0
    · simp [c', h0]
    · have hn : ((‖c i‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      simp only [c', h0, if_false]
      rw [mul_inv_cancel_left₀ hn]
  refine ⟨ι, hι, fun i => ‖c i‖, fun i t w D => RCLike.re (c' i * g i t w D), ?_,
    fun i => (hg i).re_smul (c' i) (hc' i), ?_⟩
  · simpa [Real.norm_eq_abs, abs_norm] using hc
  · intro t w D
    dsimp only
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← RCLike.re_ofReal_mul, ← mul_assoc, hcc i]

/-- The draw average depends only on the values of the path function. -/
theorem pathAvg_congr {X Y : PathFn V d 𝔗.k 𝕜} (h : ∀ t (w : Word d t) D, X t w D = Y t w D)
    {t : ℕ} {w : Word d t} : pathAvg P 𝔗 X t w = pathAvg P 𝔗 Y t w := by
  unfold pathAvg
  exact Finset.sum_congr rfl fun D _ => by rw [h]

/-- The draw average is linear. -/
theorem pathAvg_sum {ι : Type*} [Fintype ι] (c : ι → 𝕜) (g : ι → PathFn V d 𝔗.k 𝕜) (t : ℕ)
    (w : Word d t) :
    pathAvg P 𝔗 (fun t w D => ∑ i, c i * g i t w D) t w = ∑ i, c i * pathAvg P 𝔗 (g i) t w := by
  simp only [pathAvg, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun D _ => (mul_smul_comm _ _ _).symm

/-- `Re (c · avg X) = avg (Re (c · X))`. -/
theorem re_mul_pathAvg (X : PathFn V d 𝔗.k 𝕜) (c : 𝕜) (t : ℕ) (w : Word d t) :
    RCLike.re (c * pathAvg P 𝔗 X t w) =
      pathAvg P 𝔗 (fun t w D => RCLike.re (c * X t w D)) t w := by
  unfold pathAvg
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [mul_smul_comm, RCLike.smul_re, smul_eq_mul]

/-- **The draw average of a real path reading is a table reading** (`drawAvg_eq`). -/
theorem IsPathReading.isTableReading_pathAvg {X : PathFn V d 𝔗.k ℝ} (h : IsPathReading ℝ P 𝔗 X) :
    IsTableReading P 𝔗 (pathAvg P 𝔗 X) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hX⟩ := h
  refine (isTableReading_iff_drawAvg P 𝔗 _).2 ⟨E, i1, i2, u, v, M, hu, hv, hM, fun t w => ?_⟩
  unfold pathAvg drawAvg
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [hX, smul_eq_mul]
  rfl

/-- **Every table reading is the draw average of a real path reading** (`drawAvg_eq`). -/
theorem IsTableReading.exists_isPathReading {g : Fn d} (h : IsTableReading P 𝔗 g) :
    ∃ X : PathFn V d 𝔗.k ℝ, IsPathReading ℝ P 𝔗 X ∧ ∀ t (w : Word d t), g t w = pathAvg P 𝔗 X t w := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩ := (isTableReading_iff_drawAvg P 𝔗 g).1 h
  refine ⟨fun t w D => ⟪v, jointProd P 𝔗 M t w D u⟫_ℝ,
    ⟨E, i1, i2, u, v, M, hu, hv, hM, fun t w D => rfl⟩, fun t w => ?_⟩
  rw [hg]
  unfold drawAvg pathAvg
  simp only [smul_eq_mul]

/-- **Bridge (draw average)** (`algorithm.md:25`, "Average the scalar product over the draws for
each raw path"): the draw average of a real path function of gauge `N` has table gauge `N`
(`drawAvg_eq`). -/
theorem InPathGauge.inGaugeT_pathAvg {N : ℝ} {X : PathFn V d 𝔗.k ℝ}
    (h : InPathGauge ℝ P 𝔗 N X) : InGaugeT P 𝔗 N (pathAvg P 𝔗 X) := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  refine ⟨ι, hι, c, fun i => pathAvg P 𝔗 (g i), by simpa [Real.norm_eq_abs] using hc,
    fun i => (hg i).isTableReading_pathAvg, fun t w => ?_⟩
  rw [pathAvg_congr hX, pathAvg_sum]

/-- **Bridge (converse)**: every function of table gauge `N` is the draw average of a real path
function of path gauge `N` (`drawAvg_eq`).

*Caution (statement review, §6.5):* the representative `X` is existential, so `pathAvg (X * Y)`
for two representatives on the **same** table is **not** determined by `f` and `g` (one trial
drawing `[]` or `[x]` with probability `1/2`, `f ≡ 0`: both `X ≡ 0` and `X = ±1` reading the report
represent `f`, with different `pathAvg (X * X)`).  Multiply such representatives only across
**independent** blocks (`inGaugeT_mul_append`, via `PathFn.liftLeft` / `liftRight`); for
same-trial products use the concrete path value `⟪v, jointProd M D u⟫` given by
`isTableReading_iff_drawAvg`. -/
theorem exists_inPathGauge_of_inGaugeT {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗 N f) :
    ∃ X : PathFn V d 𝔗.k ℝ, InPathGauge ℝ P 𝔗 N X ∧ ∀ t (w : Word d t), f t w = pathAvg P 𝔗 X t w := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  choose X hX hXg using fun i => IsTableReading.exists_isPathReading (hg i)
  refine ⟨fun t w D => ∑ i, c i * X i t w D,
    ⟨ι, hι, c, X, by simpa [Real.norm_eq_abs] using hc, hX, fun _ _ _ => rfl⟩, fun t w => ?_⟩
  rw [hf, pathAvg_sum]
  simp only [hXg]

/-- **R3, FT-4 draft form**: for a `𝕜`-path reading `X` and `c ∈ 𝕜`, the function
`w ↦ Re(c · avg_D X(w, D))` has table gauge `‖c‖`. -/
theorem IsPathReading.inGaugeT_re_smul {X : PathFn V d 𝔗.k 𝕜} (h : IsPathReading 𝕜 P 𝔗 X)
    (c : 𝕜) : InGaugeT P 𝔗 ‖c‖ (fun t w => RCLike.re (c * pathAvg P 𝔗 X t w)) := by
  have h1 := (h.inPathGauge_one.smul c).re.inGaugeT_pathAvg
  rw [mul_one] at h1
  exact h1.congr fun t w => re_mul_pathAvg X c t w

end Real

/-! ## Path functions on appended tables (proved helpers; statement review §6.5, item 3) -/

section Append

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : DirectedProblem V d} {𝔗₁ 𝔗₂ : PublicTable V d}

/-- A joint draw of an appended table is in the step support iff both blocks are. -/
theorem mem_stepSupp_append {t : ℕ} (h : Word d t) (ℓ : Letter d)
    (T : Fin (𝔗₁.append 𝔗₂).k → List V) :
    T ∈ stepSupp P (𝔗₁.append 𝔗₂) h ℓ ↔
      (fun i => T (Fin.castAdd 𝔗₂.k i)) ∈ stepSupp P 𝔗₁ h ℓ ∧
        (fun j => T (Fin.natAdd 𝔗₁.k j)) ∈ stepSupp P 𝔗₂ h ℓ := by
  rcases hr : P.run h with _ | st
  · simp only [stepSupp, hr, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← Fin.append_castAdd_natAdd (f := T)]
      rw [h1, h2]
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  · simp only [stepSupp, hr, Fintype.mem_piFinset]
    constructor
    · intro hT
      exact ⟨fun i => by simpa using hT (Fin.castAdd 𝔗₂.k i),
        fun j => by simpa using hT (Fin.natAdd 𝔗₁.k j)⟩
    · rintro ⟨h1, h2⟩
      show ∀ i : Fin (𝔗₁.k + 𝔗₂.k), T i ∈ (𝔗₁.append 𝔗₂).supp i t st.pred st.cur ℓ
      intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using h1 i
      · simpa using h2 j

/-- The step weight of an appended table factors over the two blocks. -/
theorem stepWeight_append {t : ℕ} (h : Word d t) (ℓ : Letter d)
    (T : Fin (𝔗₁.append 𝔗₂).k → List V) :
    stepWeight P (𝔗₁.append 𝔗₂) h ℓ T =
      stepWeight P 𝔗₁ h ℓ (fun i => T (Fin.castAdd 𝔗₂.k i)) *
        stepWeight P 𝔗₂ h ℓ (fun j => T (Fin.natAdd 𝔗₁.k j)) := by
  rcases hr : P.run h with _ | st
  · simp [stepWeight, hr]
  · simp only [stepWeight, hr]
    show ∏ i : Fin (𝔗₁.k + 𝔗₂.k), _ = _
    rw [Fin.prod_univ_add]
    simp

/-- **Draw sequences of an appended table** split into independent draw sequences of the two
blocks: the joint law is the product law. -/
theorem sum_jointSupp_append {X : Type*} [AddCommMonoid X] [Module ℝ X] (t : ℕ) (w : Word d t)
    (F : (Fin t → Fin (𝔗₁.append 𝔗₂).k → List V) → X) :
    ∑ D ∈ jointSupp P (𝔗₁.append 𝔗₂) t w, jointWeight P (𝔗₁.append 𝔗₂) t w D • F D =
      ∑ D₁ ∈ jointSupp P 𝔗₁ t w, ∑ D₂ ∈ jointSupp P 𝔗₂ t w,
        (jointWeight P 𝔗₁ t w D₁ * jointWeight P 𝔗₂ t w D₂) •
          F (fun j => Fin.append (D₁ j) (D₂ j)) := by
  rw [← Finset.sum_product' (f := fun D₁ D₂ => (jointWeight P 𝔗₁ t w D₁ * jointWeight P 𝔗₂ t w D₂) •
    F (fun j => Fin.append (D₁ j) (D₂ j)))]
  refine Finset.sum_nbij'
    (fun D => ((fun j i => D j (Fin.castAdd 𝔗₂.k i)), (fun j i => D j (Fin.natAdd 𝔗₁.k i))))
    (fun DD => fun j => Fin.append (DD.1 j) (DD.2 j)) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [jointSupp, Fintype.mem_piFinset] at hD
    simp only [Finset.mem_product, jointSupp, Fintype.mem_piFinset]
    exact ⟨fun j => ((mem_stepSupp_append _ _ _).1 (hD j)).1,
      fun j => ((mem_stepSupp_append _ _ _).1 (hD j)).2⟩
  · rintro ⟨D₁, D₂⟩ h
    simp only [Finset.mem_product, jointSupp, Fintype.mem_piFinset] at h
    simp only [jointSupp]
    refine Fintype.mem_piFinset.2 fun j => (mem_stepSupp_append _ _ _).2 ?_
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨h.1 j, h.2 j⟩
  · intro D _
    funext j
    exact Fin.append_castAdd_natAdd
  · rintro ⟨D₁, D₂⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · intro D _
    have hD : (fun j => Fin.append (fun i => D j (Fin.castAdd 𝔗₂.k i))
        (fun i => D j (Fin.natAdd 𝔗₁.k i))) = D := funext fun j => Fin.append_castAdd_natAdd
    simp only [hD]
    congr 1
    simp only [jointWeight, ← Finset.prod_mul_distrib, stepWeight_append]

/-- Path readings lift to an appended table (left block). -/
theorem IsPathReading.lift_left {X : PathFn V d 𝔗₁.k 𝕜} (h : IsPathReading 𝕜 P 𝔗₁ X) :
    IsPathReading 𝕜 P (𝔗₁.append 𝔗₂) (PathFn.liftLeft 𝔗₂ X) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hX⟩ := h
  refine ⟨E, i1, i2, u, v, fun t p c ℓ o => M t p c ℓ (fun i => o (Fin.castAdd 𝔗₂.k i)), hu, hv,
    fun t p c ℓ o => hM _ _ _ _ _, fun t w D => ?_⟩
  rw [PathFn.liftLeft, hX]
  rfl

/-- Path readings lift to an appended table (right block). -/
theorem IsPathReading.lift_right {X : PathFn V d 𝔗₂.k 𝕜} (h : IsPathReading 𝕜 P 𝔗₂ X) :
    IsPathReading 𝕜 P (𝔗₁.append 𝔗₂) (PathFn.liftRight 𝔗₁ X) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hX⟩ := h
  refine ⟨E, i1, i2, u, v, fun t p c ℓ o => M t p c ℓ (fun i => o (Fin.natAdd 𝔗₁.k i)), hu, hv,
    fun t p c ℓ o => hM _ _ _ _ _, fun t w D => ?_⟩
  rw [PathFn.liftRight, hX]
  rfl

/-- Path gauges lift to an appended table (left block). -/
theorem InPathGauge.lift_left {N : ℝ} {X : PathFn V d 𝔗₁.k 𝕜} (h : InPathGauge 𝕜 P 𝔗₁ N X) :
    InPathGauge 𝕜 P (𝔗₁.append 𝔗₂) N (PathFn.liftLeft 𝔗₂ X) := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  exact ⟨ι, hι, c, fun i => PathFn.liftLeft 𝔗₂ (g i), hc, fun i => (hg i).lift_left,
    fun t w D => hX t w _⟩

/-- Path gauges lift to an appended table (right block). -/
theorem InPathGauge.lift_right {N : ℝ} {X : PathFn V d 𝔗₂.k 𝕜} (h : InPathGauge 𝕜 P 𝔗₂ N X) :
    InPathGauge 𝕜 P (𝔗₁.append 𝔗₂) N (PathFn.liftRight 𝔗₁ X) := by
  obtain ⟨ι, hι, c, g, hc, hg, hX⟩ := h
  exact ⟨ι, hι, c, fun i => PathFn.liftRight 𝔗₁ (g i), hc, fun i => (hg i).lift_right,
    fun t w D => hX t w _⟩

/-- The draw average of a left-lifted path function (the other block averages out). -/
theorem pathAvg_lift_left (X : PathFn V d 𝔗₁.k 𝕜) (t : ℕ) (w : Word d t) :
    pathAvg P (𝔗₁.append 𝔗₂) (PathFn.liftLeft 𝔗₂ X) t w = pathAvg P 𝔗₁ X t w := by
  unfold pathAvg
  rw [sum_jointSupp_append]
  unfold PathFn.liftLeft
  simp only [Fin.append_left]
  refine Finset.sum_congr rfl fun D₁ _ => ?_
  simp only [mul_comm (jointWeight P 𝔗₁ t w D₁), mul_smul]
  rw [← Finset.sum_smul, sum_jointWeight, one_smul]

/-- The draw average of a right-lifted path function (the other block averages out). -/
theorem pathAvg_lift_right (X : PathFn V d 𝔗₂.k 𝕜) (t : ℕ) (w : Word d t) :
    pathAvg P (𝔗₁.append 𝔗₂) (PathFn.liftRight 𝔗₁ X) t w = pathAvg P 𝔗₂ X t w := by
  unfold pathAvg
  rw [sum_jointSupp_append]
  unfold PathFn.liftRight
  simp only [Fin.append_right, mul_smul, ← Finset.smul_sum]
  rw [← Finset.sum_smul, sum_jointWeight, one_smul]

/-- **Independent blocks**: the draw average of the product of a left-lifted and a right-lifted
path function is the product of the draw averages. -/
theorem pathAvg_mul_append (X : PathFn V d 𝔗₁.k 𝕜) (Y : PathFn V d 𝔗₂.k 𝕜) (t : ℕ)
    (w : Word d t) :
    pathAvg P (𝔗₁.append 𝔗₂)
        (fun t w D => PathFn.liftLeft 𝔗₂ X t w D * PathFn.liftRight 𝔗₁ Y t w D) t w =
      pathAvg P 𝔗₁ X t w * pathAvg P 𝔗₂ Y t w := by
  unfold pathAvg
  rw [sum_jointSupp_append, Finset.sum_mul_sum]
  unfold PathFn.liftLeft PathFn.liftRight
  simp only [Fin.append_left, Fin.append_right]
  refine Finset.sum_congr rfl fun D₁ _ => Finset.sum_congr rfl fun D₂ _ => ?_
  exact (smul_mul_smul_comm _ _ _ _).symm

end Append

/-! ## The FT-4 draft forms of R1 and R2, and R1 across independent blocks -/

section Draft

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- A function equal pointwise to a table reading is a table reading. -/
theorem IsTableReading.of_eq {P : DirectedProblem V d} {𝔗 : PublicTable V d} {g g' : Fn d}
    (h : IsTableReading P 𝔗 g) (e : ∀ t (w : Word d t), g' t w = g t w) :
    IsTableReading P 𝔗 g' := by
  have : g' = g := funext fun t => funext fun w => e t w
  rw [this]
  exact h

/-- **R1, FT-4 draft form** (`readout.md:109–111`): for two contraction products with unit
endpoints on the same table, the draw average of the **product** of their pathwise values is a
table reading. -/
theorem isTableReading_drawAvg_mul (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (u₁ v₁ : E₁) (M₁ : TableMats V d 𝔗.k E₁) (u₂ v₂ : E₂)
    (M₂ : TableMats V d 𝔗.k E₂) (h₁ : ‖u₁‖ ≤ 1 ∧ ‖v₁‖ ≤ 1 ∧ ∀ t p c ℓ o, ‖M₁ t p c ℓ o‖ ≤ 1)
    (h₂ : ‖u₂‖ ≤ 1 ∧ ‖v₂‖ ≤ 1 ∧ ∀ t p c ℓ o, ‖M₂ t p c ℓ o‖ ≤ 1) :
    IsTableReading P 𝔗 (fun t w => ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D *
      (⟪v₁, jointProd P 𝔗 M₁ t w D u₁⟫_ℝ * ⟪v₂, jointProd P 𝔗 M₂ t w D u₂⟫_ℝ)) := by
  have hX : IsPathReading ℝ P 𝔗 (fun t w D => ⟪v₁, jointProd P 𝔗 M₁ t w D u₁⟫_ℝ) :=
    ⟨E₁, inferInstance, inferInstance, u₁, v₁, M₁, h₁.1, h₁.2.1, h₁.2.2, fun t w D => rfl⟩
  have hY : IsPathReading ℝ P 𝔗 (fun t w D => ⟪v₂, jointProd P 𝔗 M₂ t w D u₂⟫_ℝ) :=
    ⟨E₂, inferInstance, inferInstance, u₂, v₂, M₂, h₂.1, h₂.2.1, h₂.2.2, fun t w D => rfl⟩
  refine IsTableReading.of_eq (hX.mul hY).isTableReading_pathAvg fun t w => ?_
  unfold pathAvg
  simp only [smul_eq_mul]

/-- **R2, FT-4 draft form** (`readout.md:127–131`): the draw average of a contraction product times
a pathwise product of real scalar local factors `|y| ≤ 1` is a table reading. -/
theorem isTableReading_drawAvg_scalar (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (M : TableMats V d 𝔗.k E)
    (hM : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (y : LocalScalar V d 𝔗.k ℝ)
    (hy : ∀ t p c ℓ o, |y t p c ℓ o| ≤ 1) :
    IsTableReading P 𝔗 (fun t w => ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D *
      (⟪v, jointProd P 𝔗 M t w D u⟫_ℝ * pathScalar P 𝔗 y t w D)) := by
  have hX : IsPathReading ℝ P 𝔗 (fun t w D => ⟪v, jointProd P 𝔗 M t w D u⟫_ℝ) :=
    ⟨E, inferInstance, inferInstance, u, v, M, hM.1, hM.2.1, hM.2.2, fun t w D => rfl⟩
  have hS := isPathReading_pathScalar P 𝔗 y fun t p c ℓ o => by
    rw [Real.norm_eq_abs]
    exact hy t p c ℓ o
  refine IsTableReading.of_eq (hX.mul hS).isTableReading_pathAvg fun t w => ?_
  unfold pathAvg
  simp only [smul_eq_mul]

/-- **R1 across independent blocks** (`algorithm.md:32`, "A bounded number of products can use
independent sets of trials, adding the majorants"): a function of table gauge `N₁` on `𝔗₁` times a
function of table gauge `N₂` on `𝔗₂` has table gauge `N₁ N₂` on `𝔗₁.append 𝔗₂`.  Generalizes UADAT
`InGaugeT.mul_mono` (`UADATTensor.lean`), whose second factor must be a monomial reading. -/
theorem inGaugeT_mul_append {P : DirectedProblem V d} {𝔗₁ 𝔗₂ : PublicTable V d} {N₁ N₂ : ℝ}
    {f g : Fn d} (hf : InGaugeT P 𝔗₁ N₁ f) (hg : InGaugeT P 𝔗₂ N₂ g) :
    InGaugeT P (𝔗₁.append 𝔗₂) (N₁ * N₂) (fun t w => f t w * g t w) := by
  obtain ⟨X, hX, hfX⟩ := exists_inPathGauge_of_inGaugeT hf
  obtain ⟨Y, hY, hgY⟩ := exists_inPathGauge_of_inGaugeT hg
  have h := (hX.lift_left (𝔗₂ := 𝔗₂)).mul (hY.lift_right (𝔗₁ := 𝔗₁))
  refine h.inGaugeT_pathAvg.congr fun t w => ?_
  rw [pathAvg_mul_append, hfX, hgY]

end Draft

end CritFPTAS.AH
