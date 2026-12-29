import CritFPTAS.UADAT
import CritFPTAS.AlgLearner

/-!
# Algorithm layer v2, part 1: layered rational representations on public tables

Design: `formalization/reports/ALGT-design.md`; audit `GAPS.md` P17, P19.

The v1 layer (`AlgRep` … `AlgCost`) represents functions by layer-free, view-indexed contact
products and runs the learner on the fixed-radius ball `InGaugeAt`.  P19 found that its end-to-end
hypotheses are not supported by the source: `UADAAt` is stronger than the per-level public-table
hypothesis, and the source's SDP (algorithm.md §4) is exact for **layered** products only.  This
file builds the v2 representation layer on the per-level public-table ball `InGaugeL` of
`UADAT.lean` (the frozen restatement of UA→DA), whose matrices `TableMats` are time-indexed.

## The feasible set

* `feasT P tabs Lv R` — both components of per-level gauge `≤ R` on the level tables `tabs`
  (`InGaugeL`) **and vanishing at every level `≥ Lv`** (`VanishFrom`).  The truncation makes every
  state a finite sum of level slices (`AlgTSpec`), so that the linear minimization separates over
  levels without any locality property of the (A5) functional; the UA→DA reference stays feasible
  after truncation (`InGaugeL.truncL`) and its level approximation at levels `< |S| ≤ Lv` is
  unchanged.  Convexity (`feasT_mix`), gauge scaling (`mem_feasT_iff_inv_smul`), the pointwise
  bound and the §4.2 bounds (`feasT_fwBound`) are proved here.

## Keys and key-space data

* `TKey V d = ℕ × Option V × V × Letter d × List (TrialReport V d)` — a **layered key**: time `j`,
  incoming dart `(pred, cur)`, raw letter, joint report (the list `List.ofFn o` of the `k` trial
  reports).  `toTM M k` turns key-indexed operators into the `TableMats` of a `k`-trial table;
  `liftTM` is a right inverse (`toTM_liftTM`), so every table reading is a key-space reading
  (`IsTableReading.exists_readFn`) and conversely (`isTableReading_readFn`).
* `readFn P 𝔗 u v M` — the function `t w ↦ ⟪v, tableAgg P 𝔗 u (toTM M) t w⟫`.

## Rational representations (data)

* `ContrCert A L D` — a **rational contraction certificate** `AᵀA + Lᵀ diag(D) L = 1`, `D ≥ 0`
  (decidable).  `ContrCert.isContrQ`: it implies `‖A‖ ≤ 1` on `EuclideanSpace ℝ (Fin r)`.  Every
  rational contraction has one (rational `LDLᵀ` of the PSD matrix `1 − AᵀA`); only soundness is used.
* `CPRepT V d` — width `r`, a **finite list of entries** `(key, A, L, D)` (the matrix of a key is
  the first listed one, `0` if none), rational endpoints `u, v`.  `Admissible`: `Σ u_i² ≤ 1`,
  `Σ v_i² ≤ 1`, every entry certified — a decidable rational criterion.
  `eval P 𝔗 c = readFn P 𝔗 (ratVec u) (ratVec v) (ratOp ∘ mat)` (draw-averaged via `tableAgg`).
  `isTableReading_eval`: an admissible representation evaluates to a reading of `𝔗`.
* `MixRepT V d` — rational coefficients and products; `gauge = Σ |coef|`; `inGaugeT_eval`.
* `LRep V d Lv = Fin Lv → MixRepT V d` — one mixture per level `t < Lv`, evaluated on the level
  table `tabs t`; `0` at levels `≥ Lv`.  `LRep.Good.inGaugeL`, `GoodPairL.mem_feasT`: good states
  evaluate into `feasT P tabs Lv 1`.
* Sizes: widths, entry counts, key sizes (time plus report lengths) and the bit lengths (`sizeQ`) of
  every stored rational, including the certificates.  `r_le_size`, `len_ent_le_size`,
  `width_le_size`, `len_le_size`, `sizeQ_coef_le_size` bound widths, entry/term counts and bits.

No new hypotheses: every statement here is proved.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

/-! ## 1. The per-level public-table ball, truncated at `Lv` levels -/

section Ball

variable {V : Type*} [DecidableEq V] {d : ℕ} {P : DirectedProblem V d}
  {tabs : ℕ → PublicTable V d}

theorem InGaugeL.mono {N N' : ℝ} {f : Fn d} (h : InGaugeL P tabs N f) (hNN : N ≤ N') :
    InGaugeL P tabs N' f := fun t => by
  obtain ⟨g, hg, hgf⟩ := h t
  exact ⟨g, hg.mono hNN, hgf⟩

/-- Per-level gauge-`N` functions are bounded by `N` at every history. -/
theorem InGaugeL.abs_le {N : ℝ} {f : Fn d} (h : InGaugeL P tabs N f) (t : ℕ) (w : Word d t) :
    |f t w| ≤ N := by
  obtain ⟨g, hg, hgf⟩ := h t
  rw [← hgf w]
  exact hg.abs_le t w

theorem inGaugeL_zero (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) :
    InGaugeL P tabs 0 (fun _ _ => 0) := fun t =>
  ⟨_, inGaugeT_zero P (tabs t), fun _ => rfl⟩

theorem InGaugeL.lin_comb {R R' : ℝ} {f g : Fn d} (hf : InGaugeL P tabs R f)
    (hg : InGaugeL P tabs R' g) (α β : ℝ) :
    InGaugeL P tabs (|α| * R + |β| * R') (α • f + β • g) := fun t => by
  obtain ⟨f', hf', hff⟩ := hf t
  obtain ⟨g', hg', hgg⟩ := hg t
  refine ⟨α • f' + β • g', (hf'.smul' α).add' (hg'.smul' β), fun w => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hff w, hgg w]

theorem InGaugeL.smul {N : ℝ} {f : Fn d} (h : InGaugeL P tabs N f) (a : ℝ) :
    InGaugeL P tabs (|a| * N) (a • f) := fun t => by
  obtain ⟨g, hg, hgf⟩ := h t
  exact ⟨a • g, hg.smul' a, fun w => by simp only [Pi.smul_apply, smul_eq_mul, hgf w]⟩

theorem InGaugeL.convex_comb {R : ℝ} {f g : Fn d} (hf : InGaugeL P tabs R f)
    (hg : InGaugeL P tabs R g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    InGaugeL P tabs R ((1 - θ) • f + θ • g) := by
  have h := hf.lin_comb hg (1 - θ) θ
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ), abs_of_nonneg h0,
    show (1 - θ) * R + θ * R = R by ring] at h

/-- Gauge scaling for the per-level ball. -/
theorem inGaugeL_iff_inv_smul {R : ℝ} (hR : 0 < R) {f : Fn d} :
    InGaugeL P tabs R f ↔ InGaugeL P tabs 1 (R⁻¹ • f) := by
  constructor
  · intro h
    have := h.smul R⁻¹
    rwa [abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne'] at this
  · intro h
    have := h.smul R
    rwa [abs_of_pos hR, mul_one, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at this

/-- Truncation at `Lv` levels. -/
def truncL (Lv : ℕ) (f : Fn d) : Fn d := fun t w => if t < Lv then f t w else 0

/-- `f` vanishes at every level `≥ Lv`. -/
def VanishFrom (Lv : ℕ) (f : Fn d) : Prop := ∀ t, Lv ≤ t → ∀ w : Word d t, f t w = 0

theorem vanishFrom_truncL (Lv : ℕ) (f : Fn d) : VanishFrom Lv (truncL Lv f) := fun t ht w => by
  simp [truncL, not_lt.2 ht]

theorem VanishFrom.lin_comb {Lv : ℕ} {f g : Fn d} (hf : VanishFrom Lv f) (hg : VanishFrom Lv g)
    (α β : ℝ) : VanishFrom Lv (α • f + β • g) := fun t ht w => by
  simp [hf t ht w, hg t ht w]

theorem VanishFrom.smul {Lv : ℕ} {f : Fn d} (hf : VanishFrom Lv f) (a : ℝ) :
    VanishFrom Lv (a • f) := fun t ht w => by simp [hf t ht w]

theorem vanishFrom_zero (Lv : ℕ) : VanishFrom Lv (0 : Fn d) := fun _ _ _ => rfl

/-- Truncation keeps the per-level gauge. -/
theorem InGaugeL.truncL {N : ℝ} {f : Fn d} (h : InGaugeL P tabs N f) (hN : 0 ≤ N) (Lv : ℕ) :
    InGaugeL P tabs N (CritFPTAS.truncL Lv f) := fun t => by
  by_cases ht : t < Lv
  · obtain ⟨g, hg, hgf⟩ := h t
    exact ⟨g, hg, fun w => by simp [CritFPTAS.truncL, ht, hgf w]⟩
  · exact ⟨_, (inGaugeT_zero P (tabs t)).mono hN, fun w => by simp [CritFPTAS.truncL, ht]⟩

/-- `levelNormSq` at level `t` depends only on the level-`t` values.  (Named in the `AlgT`
namespace: `UADATCut` declares `DeletionTree.levelNormSq_congr` with a live-histories
hypothesis, and the two modules must be importable together.) -/
theorem AlgT.levelNormSq_congr {N : ℕ} (T : DeletionTree d N) {f g : Fn d} {t : ℕ}
    (h : ∀ w : Word d t, f t w = g t w) : T.levelNormSq f t = T.levelNormSq g t := by
  classical
  unfold DeletionTree.levelNormSq
  exact Finset.sum_congr rfl fun w _ => by rw [h w]

/-- Truncation at `Lv ≥ N` does not change a level approximation. -/
theorem LevelApprox.truncL {N : ℕ} {T : DeletionTree d N} {b : Factor d} {a v : Fn d} {s : ℝ}
    (h : LevelApprox T b a v s) {Lv : ℕ} (hLv : N ≤ Lv) :
    LevelApprox T b (CritFPTAS.truncL Lv a) (CritFPTAS.truncL Lv v) s := by
  intro t ht
  have htL : t < Lv := lt_of_lt_of_le ht hLv
  refine ⟨?_, ?_⟩
  · rw [AlgT.levelNormSq_congr T (g := a - T.exactA b) fun w => by
      simp [CritFPTAS.truncL, htL]]
    exact (h t ht).1
  · rw [AlgT.levelNormSq_congr T (g := v - T.exactV b) fun w => by
      simp [CritFPTAS.truncL, htL]]
    exact (h t ht).2

/-- **The v2 feasible set**: both components of per-level gauge `≤ R` on the level tables and
vanishing at every level `≥ Lv`. -/
def feasT (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (Lv : ℕ) (R : ℝ) :
    Set (LState d) :=
  {x | InGaugeL P tabs R x.1 ∧ InGaugeL P tabs R x.2 ∧ VanishFrom Lv x.1 ∧ VanishFrom Lv x.2}

theorem feasT_mix {Lv : ℕ} {R : ℝ} {x y : LState d} (hx : x ∈ feasT P tabs Lv R)
    (hy : y ∈ feasT P tabs Lv R) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • x + θ • y ∈ feasT P tabs Lv R := by
  obtain ⟨hxa, hxv, hxa', hxv'⟩ := hx
  obtain ⟨hya, hyv, hya', hyv'⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Prod.fst_add, Prod.smul_fst] using hxa.convex_comb hya h0 h1
  · simpa only [Prod.snd_add, Prod.smul_snd] using hxv.convex_comb hyv h0 h1
  · simpa only [Prod.fst_add, Prod.smul_fst] using hxa'.lin_comb hya' (1 - θ) θ
  · simpa only [Prod.snd_add, Prod.smul_snd] using hxv'.lin_comb hyv' (1 - θ) θ

theorem mem_feasT_iff_inv_smul {Lv : ℕ} {R : ℝ} (hR : 0 < R) {x : LState d} :
    x ∈ feasT P tabs Lv R ↔ R⁻¹ • x ∈ feasT P tabs Lv 1 := by
  simp only [feasT, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, inGaugeL_iff_inv_smul hR]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3.smul _, h4.smul _⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun t ht w => ?_, fun t ht w => ?_⟩
    · have := h3 t ht w
      simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at this
      rcases this with h | h
      · exact absurd h hR.ne'
      · exact h
    · have := h4 t ht w
      simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at this
      rcases this with h | h
      · exact absurd h hR.ne'
      · exact h

theorem smul_mem_feasT {Lv : ℕ} {R : ℝ} (hR : 0 < R) {y : LState d}
    (hy : y ∈ feasT P tabs Lv 1) : R • y ∈ feasT P tabs Lv R := by
  rw [mem_feasT_iff_inv_smul hR, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  exact hy

theorem zero_mem_feasT (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (Lv : ℕ) {R : ℝ}
    (hR : 0 ≤ R) : (0 : LState d) ∈ feasT P tabs Lv R :=
  ⟨(inGaugeL_zero P tabs).mono hR, (inGaugeL_zero P tabs).mono hR, vanishFrom_zero Lv,
    vanishFrom_zero Lv⟩

theorem feasT_abs_le {Lv : ℕ} {R : ℝ} {x : LState d} (hx : x ∈ feasT P tabs Lv R) (t : ℕ)
    (w : Word d t) : |x.1 t w| ≤ R ∧ |x.2 t w| ≤ R :=
  ⟨hx.1.abs_le t w, hx.2.1.abs_le t w⟩

theorem feasT_pinRoot_abs_le {Lv : ℕ} {R : ℝ} (hR : 1 ≤ R) {x : LState d}
    (hx : x ∈ feasT P tabs Lv R) (t : ℕ) (w : Word d t) :
    |(pinRoot x).1 t w| ≤ R ∧ |(pinRoot x).2 t w| ≤ R := by
  refine ⟨?_, (feasT_abs_le hx t w).2⟩
  cases t with
  | zero => rw [word_zero_eq w, pinRoot_root]; simpa using hR
  | succ t => rw [pinRoot_fst_succ]; exact (feasT_abs_le hx _ w).1

/-- **The §4.2 bounds on `feasT`**, with `B = fwBound n R K` (for `n ≥ |S|`). -/
theorem feasT_fwBound (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (Lv : ℕ) (b : Factor d) {n : ℕ} {R K : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) (hn : P.S.card ≤ n)
    (hop : ∀ x : LState d, (P.toTree hd).loss b x.1 x.2 ≤ K ^ 2 * (P.toTree hd).liveNormSq x) :
    (∀ x ∈ feasT P tabs Lv R, ∀ y ∈ feasT P tabs Lv R,
        (P.toTree hd).liveNormSq (y - x) ≤ fwBound n R K ^ 2) ∧
      ∀ x ∈ feasT P tabs Lv R, (P.toTree hd).fitLoss b x ≤ fwBound n R K ^ 2 := by
  have hN : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ P.S.card := Nat.cast_nonneg _
  have hn1 : (P.S.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hB2 : fwBound n R K ^ 2 = 9 * ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 := by
    unfold fwBound; ring
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · have hdiam : (P.toTree hd).liveNormSq (y - x) ≤ 2 * P.S.card * (2 * R) ^ 2 := by
      refine (P.toTree hd).liveNormSq_le_of_abs_le (by omega) fun t w => ⟨?_, ?_⟩
      · simp only [Prod.fst_sub, Pi.sub_apply]
        calc |y.1 t w - x.1 t w| ≤ |y.1 t w| + |x.1 t w| := abs_sub _ _
          _ ≤ R + R := add_le_add (feasT_abs_le hy t w).1 (feasT_abs_le hx t w).1
          _ = 2 * R := by ring
      · simp only [Prod.snd_sub, Pi.sub_apply]
        calc |y.2 t w - x.2 t w| ≤ |y.2 t w| + |x.2 t w| := abs_sub _ _
          _ ≤ R + R := add_le_add (feasT_abs_le hy t w).2 (feasT_abs_le hx t w).2
          _ = 2 * R := by ring
    refine hdiam.trans ?_
    rw [hB2]
    have h1 : (P.S.card : ℝ) * R ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right hn1 hR2
    have h2 : ((n : ℝ) + 1) ^ 2 * R ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 :=
      le_mul_of_one_le_right (by positivity) hK2
    nlinarith
  · calc (P.toTree hd).fitLoss b x ≤ K ^ 2 * (P.toTree hd).liveNormSq (pinRoot x) := hop _
      _ ≤ K ^ 2 * (2 * P.S.card * R ^ 2) :=
          mul_le_mul_of_nonneg_left ((P.toTree hd).liveNormSq_le_of_abs_le (by omega)
            fun t w => feasT_pinRoot_abs_le hR hx t w) (by positivity)
      _ ≤ fwBound n R K ^ 2 := by
          rw [hB2]
          have h1 : (P.S.card : ℝ) * R ^ 2 * K ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 * K ^ 2 := by
            gcongr
          nlinarith

end Ball

/-! ## 2. Layered keys and key-space readings -/

/-- **A layered key**: time `j`, incoming-dart tail, current vertex, raw letter, and the joint
report of the trials as a list. -/
abbrev TKey (V : Type*) (d : ℕ) := ℕ × Option V × V × Letter d × List (TrialReport V d)

/-- Decidable equality of keys (built stepwise; the default search exceeds its size bound). -/
instance TKey.decEq {V : Type*} [DecidableEq V] {d : ℕ} : DecidableEq (TKey V d) :=
  haveI : DecidableEq (Letter d) := inferInstance
  haveI : DecidableEq (MoveType V d) := inferInstance
  haveI : DecidableEq (Option (MoveType V d)) := inferInstance
  haveI : DecidableEq (V × Option (MoveType V d)) := inferInstance
  haveI : DecidableEq (TrialReport V d) :=
    inferInstanceAs (DecidableEq (List (V × Option (MoveType V d))))
  haveI : DecidableEq (List (TrialReport V d)) := inferInstance
  inferInstance

/-- The size of a key: its time plus the total length of its reports, plus one. -/
def TKey.size {V : Type*} {d : ℕ} (κ : TKey V d) : ℕ :=
  κ.1 + (κ.2.2.2.2.map List.length).sum + 1

section Keys

variable {V : Type*} [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Key-indexed operators as the matrices of a `k`-trial table reading. -/
def toTM (M : TKey V d → E →L[ℝ] E) (k : ℕ) : TableMats V d k E :=
  fun j p c ℓ o => M (j, p, c, ℓ, List.ofFn o)

/-- The key-indexed lift of the matrices of a `k`-trial table reading (`0` on keys whose report
list has the wrong length). -/
noncomputable def liftTM {k : ℕ} (M : TableMats V d k E) : TKey V d → E →L[ℝ] E :=
  fun κ => if h : κ.2.2.2.2.length = k then
    M κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 (fun i => κ.2.2.2.2.get (Fin.cast h.symm i)) else 0

theorem toTM_liftTM {k : ℕ} (M : TableMats V d k E) : toTM (liftTM M) k = M := by
  funext j p c ℓ o
  simp only [toTM, liftTM, List.length_ofFn, dite_true, List.get_ofFn]
  rfl

theorem liftTM_norm_le {k : ℕ} {M : TableMats V d k E} (hM : ∀ j p c ℓ o, ‖M j p c ℓ o‖ ≤ 1)
    (κ : TKey V d) : ‖liftTM M κ‖ ≤ 1 := by
  unfold liftTM
  split
  · exact hM _ _ _ _ _
  · rw [norm_zero]; exact zero_le_one

/-- Unit key-space data: endpoints of norm `≤ 1`, every key operator a contraction. -/
def UnitData (u v : E) (M : TKey V d → E →L[ℝ] E) : Prop :=
  ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ∀ κ, ‖M κ‖ ≤ 1

/-- **The reading function of key-space data on the table `𝔗`.** -/
noncomputable def readFn (P : DirectedProblem V d) (𝔗 : PublicTable V d) (u v : E)
    (M : TKey V d → E →L[ℝ] E) : Fn d :=
  fun t w => ⟪v, tableAgg P 𝔗 u (toTM M 𝔗.k) t w⟫

end Keys

section KeysType

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem isTableReading_readFn (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E} {M : TKey V d → E →L[ℝ] E}
    (h : UnitData u v M) : IsTableReading P 𝔗 (readFn P 𝔗 u v M) :=
  ⟨E, inferInstance, inferInstance, u, v, toTM M 𝔗.k, h.1, h.2.1,
    fun _ _ _ _ _ => h.2.2 _, fun _ _ => rfl⟩

/-- **Every table reading is a key-space reading.** -/
theorem IsTableReading.exists_readFn {P : DirectedProblem V d} {𝔗 : PublicTable V d} {g : Fn d}
    (h : IsTableReading P 𝔗 g) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M ∧ g = readFn P 𝔗 u v M := by
  obtain ⟨E, hE, hI, u, v, M, hu, hv, hM, hg⟩ := h
  refine ⟨E, hE, hI, u, v, liftTM M, ⟨hu, hv, liftTM_norm_le hM⟩, ?_⟩
  funext t w
  rw [hg t w]
  simp only [readFn, toTM_liftTM]

end KeysType

/-! ## 3. Rational contraction certificates -/

section Cert

variable {r : ℕ}

/-- **A rational contraction certificate**: `AᵀA + Lᵀ diag(D) L = 1` with `D ≥ 0`.  It is a
decidable statement about rational data. -/
def ContrCert (A L : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) : Prop :=
  Aᵀ * A + Lᵀ * Matrix.diagonal D * L = 1 ∧ ∀ i, 0 ≤ D i

instance (A L : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) : Decidable (ContrCert A L D) := by
  unfold ContrCert; infer_instance

/-- **Soundness of the certificate**: a certified rational matrix is a Euclidean contraction. -/
theorem ContrCert.isContrQ {A L : Matrix (Fin r) (Fin r) ℚ} {D : Fin r → ℚ}
    (h : ContrCert A L D) : IsContrQ A := by
  intro x
  set f := Rat.castHom ℝ
  set Ar := A.map f
  set Lr := L.map f
  set Dr : Fin r → ℝ := fun i => f (D i)
  have hid : Arᵀ * Ar + Lrᵀ * diagonal Dr * Lr = 1 := by
    have := congrArg f.mapMatrix h.1
    rw [map_add, map_mul, map_mul, map_mul, map_one] at this
    rw [← this]
    simp only [RingHom.mapMatrix_apply, Ar, Lr, Dr, Matrix.transpose_map]
    congr 2
    ext i j
    simp
  have hD : ∀ i, 0 ≤ Dr i := fun i => by simp [Dr, f]; exact_mod_cast h.2 i
  set y := x.ofLp
  have hx : (ratOp A x).ofLp = Ar *ᵥ y := rfl
  have key : ‖ratOp A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hx]
    have e1 : ∑ i, (Ar *ᵥ y) i ^ 2 = (Ar *ᵥ y) ⬝ᵥ (Ar *ᵥ y) := by
      simp [dotProduct, sq]
    have e2 : ∑ i, x.ofLp i ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq, y]
    rw [e1, e2]
    have e3 : (Ar *ᵥ y) ⬝ᵥ (Ar *ᵥ y) =
        y ⬝ᵥ y - (Lr *ᵥ y) ⬝ᵥ (diagonal Dr *ᵥ (Lr *ᵥ y)) := by
      have : (Arᵀ * Ar) = 1 - Lrᵀ * diagonal Dr * Lr := by rw [← hid]; abel
      calc (Ar *ᵥ y) ⬝ᵥ (Ar *ᵥ y) = y ⬝ᵥ ((Arᵀ * Ar) *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
              Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ y - y ⬝ᵥ ((Lrᵀ * diagonal Dr * Lr) *ᵥ y) := by
            rw [this, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ = _ := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
    rw [e3]
    have : 0 ≤ (Lr *ᵥ y) ⬝ᵥ (diagonal Dr *ᵥ (Lr *ᵥ y)) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun i _ => by nlinarith [hD i, sq_nonneg ((Lr *ᵥ y) i)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

/-- The zero matrix is certified (`L = 1`, `D = 1`). -/
theorem contrCert_zero : ContrCert (0 : Matrix (Fin r) (Fin r) ℚ) 1 (fun _ => 1) := by
  refine ⟨?_, fun _ => zero_le_one⟩
  simp

/-- The identity is certified (`L = 0`, `D = 0`). -/
theorem contrCert_one : ContrCert (1 : Matrix (Fin r) (Fin r) ℚ) 0 (fun _ => 0) := by
  refine ⟨?_, fun _ => le_rfl⟩
  simp

/-- A rational vector with `Σ x_i² ≤ 1` has Euclidean norm `≤ 1`. -/
theorem norm_ratVec_le_one {x : Fin r → ℚ} (h : ∑ i, x i ^ 2 ≤ 1) : ‖ratVec x‖ ≤ 1 := by
  have h2 : ‖ratVec x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    have : ((∑ i, x i ^ 2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa [ratVec] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

end Cert

/-! ## 4. Rational layered contact products -/

/-- One entry of a rational layered contact product: a key, its rational matrix, and a rational
contraction certificate `(L, D)` for it. -/
structure CEntry (V : Type*) (d r : ℕ) where
  /-- the key -/
  key : TKey V d
  /-- the matrix -/
  A : Matrix (Fin r) (Fin r) ℚ
  /-- certificate factor -/
  L : Matrix (Fin r) (Fin r) ℚ
  /-- certificate weights -/
  D : Fin r → ℚ

/-- Size of an entry: key size and the bit lengths of the matrix and its certificate. -/
def CEntry.size {V : Type*} {d r : ℕ} (e : CEntry V d r) : ℕ :=
  e.key.size + ∑ i, ∑ j, (sizeQ (e.A i j) + sizeQ (e.L i j)) + ∑ i, sizeQ (e.D i)

/-- **A rational layered contact product on public tables**: width `r`, a finite list of entries
(the matrix of a key is that of its first entry, `0` if there is none), rational endpoints. -/
structure CPRepT (V : Type*) (d : ℕ) where
  /-- width -/
  r : ℕ
  /-- entries -/
  ent : List (CEntry V d r)
  /-- start vector -/
  u : Fin r → ℚ
  /-- readout vector -/
  v : Fin r → ℚ

namespace CPRepT

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The rational matrix of a key: the first listed entry with that key, else `0`. -/
def mat (c : CPRepT V d) (κ : TKey V d) : Matrix (Fin c.r) (Fin c.r) ℚ :=
  match c.ent.find? (fun e => decide (e.key = κ)) with
  | some e => e.A
  | none => 0

/-- **Admissibility, a decidable rational criterion**: `Σ u_i² ≤ 1`, `Σ v_i² ≤ 1`, every entry
carries a valid contraction certificate. -/
def Admissible (c : CPRepT V d) : Prop :=
  ∑ i, c.u i ^ 2 ≤ 1 ∧ ∑ i, c.v i ^ 2 ≤ 1 ∧ ∀ e ∈ c.ent, ContrCert e.A e.L e.D

instance (c : CPRepT V d) : Decidable c.Admissible := by
  unfold Admissible; infer_instance

/-- The key operators on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def ops (c : CPRepT V d) :
    TKey V d → EuclideanSpace ℝ (Fin c.r) →L[ℝ] EuclideanSpace ℝ (Fin c.r) :=
  fun κ => ratOp (c.mat κ)

/-- **The function represented by `c` on the table `𝔗`** (draw-averaged, layered). -/
noncomputable def eval (P : DirectedProblem V d) (𝔗 : PublicTable V d) (c : CPRepT V d) : Fn d :=
  readFn P 𝔗 (ratVec c.u) (ratVec c.v) c.ops

theorem isContrQ_mat {c : CPRepT V d} (hc : c.Admissible) (κ : TKey V d) :
    IsContrQ (c.mat κ) := by
  unfold mat
  split
  · rename_i e he
    exact (hc.2.2 e (List.mem_of_find?_eq_some he)).isContrQ
  · exact isContrQ_zero

theorem unitData {c : CPRepT V d} (hc : c.Admissible) :
    UnitData (ratVec c.u) (ratVec c.v) c.ops :=
  ⟨norm_ratVec_le_one hc.1, norm_ratVec_le_one hc.2.1, fun κ => (isContrQ_mat hc κ).norm_le⟩

/-- **(a), one product.**  An admissible representation evaluates to a reading of `𝔗`. -/
theorem isTableReading_eval (P : DirectedProblem V d) (𝔗 : PublicTable V d) {c : CPRepT V d}
    (hc : c.Admissible) : IsTableReading P 𝔗 (c.eval P 𝔗) :=
  isTableReading_readFn P 𝔗 (unitData hc)

/-- The root value is the rational number `v · u`. -/
theorem eval_root (P : DirectedProblem V d) (𝔗 : PublicTable V d) (c : CPRepT V d) :
    c.eval P 𝔗 0 (hroot d) = ((∑ i, c.v i * c.u i : ℚ) : ℝ) := by
  show ⟪ratVec c.v, ratVec c.u⟫ = _
  exact inner_ratVec _ _

/-- **Size**: width, number of entries, entry sizes (keys, matrices, certificates) and endpoint
bit lengths. -/
def size (c : CPRepT V d) : ℕ :=
  c.r + c.ent.length + (c.ent.map CEntry.size).sum + ∑ i, (sizeQ (c.u i) + sizeQ (c.v i))

theorem r_le_size (c : CPRepT V d) : c.r ≤ c.size := by unfold size; omega

theorem len_ent_le_size (c : CPRepT V d) : c.ent.length ≤ c.size := by unfold size; omega

/-- A size bound bounds the size of every entry (keys and bit lengths). -/
theorem entry_size_le_size (c : CPRepT V d) {e : CEntry V d c.r} (he : e ∈ c.ent) :
    e.size ≤ c.size := by
  have : e.size ≤ (c.ent.map CEntry.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  unfold size; omega

/-- The trivial product of width `0` (it evaluates to `0`). -/
def triv : CPRepT V d := ⟨0, [], Fin.elim0, Fin.elim0⟩

theorem triv_admissible : (triv : CPRepT V d).Admissible :=
  ⟨(Fin.sum_univ_zero _).le.trans zero_le_one, (Fin.sum_univ_zero _).le.trans zero_le_one,
    fun _ he => absurd he List.not_mem_nil⟩

/-- The root product of width `1`: no entries, `u = v = 1`; it evaluates to `δ_∅`. -/
def rootRep : CPRepT V d := ⟨1, [], fun _ => 1, fun _ => 1⟩

theorem rootRep_admissible : (rootRep : CPRepT V d).Admissible :=
  ⟨by show ∑ _i : Fin 1, (1 : ℚ) ^ 2 ≤ 1; simp, by show ∑ _i : Fin 1, (1 : ℚ) ^ 2 ≤ 1; simp,
    fun _ he => absurd he List.not_mem_nil⟩

/-- A table step whose matrices all vanish is zero at a live history. -/
theorem tableStep_eq_zero (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : TableMats V d 𝔗.k E}
    (hM : ∀ j p c ℓ o, M j p c ℓ o = 0) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (hw : (P.run w).isSome) : tableStep P 𝔗 M w ℓ = 0 := by
  unfold tableStep
  split
  · simp [hM]
  · rename_i h; rw [h] at hw; simp at hw

theorem eval_rootRep (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    (rootRep : CPRepT V d).eval P 𝔗 = rootInd d := by
  have hM : ∀ j p c ℓ o, toTM (rootRep : CPRepT V d).ops 𝔗.k j p c ℓ o = 0 := by
    intro j p c ℓ o
    show ratOp ((rootRep : CPRepT V d).mat _) = 0
    have : (rootRep : CPRepT V d).mat (j, p, c, ℓ, List.ofFn o) = 0 := rfl
    rw [this, ratOp_zero]
  have key : ∀ (t : ℕ) (w : Word d (t + 1)),
      tableAgg P 𝔗 (ratVec (rootRep : CPRepT V d).u) (toTM (rootRep : CPRepT V d).ops 𝔗.k)
        (t + 1) w = 0 := by
    intro t
    induction t with
    | zero =>
      intro w
      rw [tableAgg, tableStep_eq_zero P 𝔗 hM]
      · rfl
      · rw [word_zero_eq (Fin.tail w), DirectedProblem.run_root]; rfl
    | succ t ih =>
      intro w
      rw [tableAgg, ih]
      simp
  funext t w
  cases t with
  | zero =>
    rw [word_zero_eq w, eval_root]
    show ((∑ _i : Fin 1, (1 : ℚ) * 1 : ℚ) : ℝ) = rootInd d 0 (hroot d)
    simp [rootInd]
  | succ t =>
    show ⟪_, _⟫ = _
    rw [key]
    simp [rootInd]

end CPRepT

/-! ## 5. Mixtures on one table -/

/-- **A mixture representation**: rational coefficients and rational layered products. -/
structure MixRepT (V : Type*) (d : ℕ) where
  /-- number of terms -/
  len : ℕ
  /-- coefficients -/
  coef : Fin len → ℚ
  /-- products -/
  comp : Fin len → CPRepT V d

namespace MixRepT

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Every product admissible (decidable). -/
def Admissible (m : MixRepT V d) : Prop := ∀ i, (m.comp i).Admissible

instance (m : MixRepT V d) : Decidable m.Admissible := by unfold Admissible; infer_instance

/-- The gauge `Σ |coef|`. -/
def gauge (m : MixRepT V d) : ℚ := ∑ i, |m.coef i|

/-- The represented function on the table `𝔗`. -/
noncomputable def eval (P : DirectedProblem V d) (𝔗 : PublicTable V d) (m : MixRepT V d) : Fn d :=
  fun t w => ∑ i, (m.coef i : ℝ) * (m.comp i).eval P 𝔗 t w

/-- The rational root value. -/
def rootVal (m : MixRepT V d) : ℚ := ∑ i, m.coef i * ∑ j, (m.comp i).v j * (m.comp i).u j

/-- **Size**: number of terms plus, per term, the coefficient's bit length and the product size. -/
def size (m : MixRepT V d) : ℕ := m.len + ∑ i, (sizeQ (m.coef i) + (m.comp i).size)

/-- The empty mixture. -/
def zero : MixRepT V d := ⟨0, Fin.elim0, Fin.elim0⟩

/-- A single term. -/
def single (q : ℚ) (c : CPRepT V d) : MixRepT V d := ⟨1, fun _ => q, fun _ => c⟩

/-- Rational multiple. -/
def scale (q : ℚ) (m : MixRepT V d) : MixRepT V d := ⟨m.len, fun i => q * m.coef i, m.comp⟩

/-- Sum (concatenation). -/
def append (m m' : MixRepT V d) : MixRepT V d :=
  ⟨m.len + m'.len, Fin.append m.coef m'.coef, Fin.append m.comp m'.comp⟩

/-- `L` zero-coefficient trivial terms (admissible, gauge `0`, size `≥ L`). -/
def padded (L : ℕ) : MixRepT V d := ⟨L, fun _ => 0, fun _ => CPRepT.triv⟩

theorem zero_admissible : (zero : MixRepT V d).Admissible := fun i => i.elim0

@[simp] theorem gauge_zero : (zero : MixRepT V d).gauge = 0 := Fin.sum_univ_zero _

@[simp] theorem size_zero : (zero : MixRepT V d).size = 0 := by simp [size, zero]

@[simp] theorem eval_zero (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    (zero : MixRepT V d).eval P 𝔗 = 0 := by
  funext t w; exact Fin.sum_univ_zero _

@[simp] theorem rootVal_zero : (zero : MixRepT V d).rootVal = 0 := Fin.sum_univ_zero _

theorem gauge_single (q : ℚ) (c : CPRepT V d) : (single q c).gauge = |q| := by
  show ∑ _i : Fin 1, |q| = |q|
  simp

theorem eval_single (P : DirectedProblem V d) (𝔗 : PublicTable V d) (q : ℚ) (c : CPRepT V d) :
    (single q c).eval P 𝔗 = (q : ℝ) • c.eval P 𝔗 := by
  funext t w
  show ∑ _i : Fin 1, ((q : ℚ) : ℝ) * c.eval P 𝔗 t w = _
  simp

theorem single_admissible (q : ℚ) {c : CPRepT V d} (hc : c.Admissible) :
    (single q c).Admissible := fun _ => hc

theorem padded_admissible (L : ℕ) : (padded L : MixRepT V d).Admissible :=
  fun _ => CPRepT.triv_admissible

theorem padded_gauge (L : ℕ) : (padded L : MixRepT V d).gauge = 0 := by
  simp [gauge, padded]

theorem len_le_size (m : MixRepT V d) : m.len ≤ m.size := Nat.le_add_right _ _

theorem term_le_size (m : MixRepT V d) (i : Fin m.len) :
    sizeQ (m.coef i) + (m.comp i).size ≤ m.size :=
  (Finset.single_le_sum (f := fun i => sizeQ (m.coef i) + (m.comp i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

/-- A size bound bounds every width. -/
theorem width_le_size (m : MixRepT V d) (i : Fin m.len) : (m.comp i).r ≤ m.size :=
  ((m.comp i).r_le_size.trans (Nat.le_add_left _ _)).trans (m.term_le_size i)

/-- A size bound bounds every entry count. -/
theorem entries_le_size (m : MixRepT V d) (i : Fin m.len) : (m.comp i).ent.length ≤ m.size :=
  ((m.comp i).len_ent_le_size.trans (Nat.le_add_left _ _)).trans (m.term_le_size i)

/-- A size bound bounds every coefficient's bit length. -/
theorem sizeQ_coef_le_size (m : MixRepT V d) (i : Fin m.len) : sizeQ (m.coef i) ≤ m.size :=
  (Nat.le_add_right _ _).trans (m.term_le_size i)

/-- **(a)**  An admissible mixture of gauge `≤ N` evaluates into the table gauge ball
`InGaugeT P 𝔗 N`. -/
theorem inGaugeT_eval (P : DirectedProblem V d) (𝔗 : PublicTable V d) {m : MixRepT V d}
    (hm : m.Admissible) {N : ℝ} (hN : (m.gauge : ℝ) ≤ N) : InGaugeT P 𝔗 N (m.eval P 𝔗) := by
  refine ⟨Fin m.len, inferInstance, fun i => (m.coef i : ℝ), fun i => (m.comp i).eval P 𝔗, ?_,
    fun i => (m.comp i).isTableReading_eval P 𝔗 (hm i), fun t w => rfl⟩
  simpa [gauge] using hN

theorem eval_root (P : DirectedProblem V d) (𝔗 : PublicTable V d) (m : MixRepT V d) :
    m.eval P 𝔗 0 (hroot d) = (m.rootVal : ℝ) := by
  simp only [eval, CPRepT.eval_root, rootVal]
  push_cast
  rfl

theorem eval_scale (P : DirectedProblem V d) (𝔗 : PublicTable V d) (q : ℚ) (m : MixRepT V d) :
    (scale q m).eval P 𝔗 = (q : ℝ) • m.eval P 𝔗 := by
  funext t w
  simp only [eval, scale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Rat.cast_mul, mul_assoc]
  rfl

theorem gauge_scale (q : ℚ) (m : MixRepT V d) : (scale q m).gauge = |q| * m.gauge := by
  simp only [gauge, scale, abs_mul, Finset.mul_sum]
  rfl

theorem admissible_scale (q : ℚ) {m : MixRepT V d} (hm : m.Admissible) :
    (scale q m).Admissible := hm

theorem rootVal_scale (q : ℚ) (m : MixRepT V d) : (scale q m).rootVal = q * m.rootVal := by
  simp only [rootVal, scale, Finset.mul_sum, mul_assoc]
  rfl

theorem eval_append (P : DirectedProblem V d) (𝔗 : PublicTable V d) (m m' : MixRepT V d) :
    (append m m').eval P 𝔗 = m.eval P 𝔗 + m'.eval P 𝔗 := by
  funext t w
  show ∑ i : Fin (m.len + m'.len), ((Fin.append m.coef m'.coef i : ℚ) : ℝ) *
    (Fin.append m.comp m'.comp i).eval P 𝔗 t w = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
  rfl

theorem gauge_append (m m' : MixRepT V d) : (append m m').gauge = m.gauge + m'.gauge := by
  show ∑ i : Fin (m.len + m'.len), |Fin.append m.coef m'.coef i| = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem admissible_append {m m' : MixRepT V d} (hm : m.Admissible) (hm' : m'.Admissible) :
    (append m m').Admissible := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [append, Fin.append_left]; exact hm i
  · simp only [append, Fin.append_right]; exact hm' j

theorem size_append (m m' : MixRepT V d) : (append m m').size = m.size + m'.size := by
  show m.len + m'.len + ∑ i : Fin (m.len + m'.len),
    (sizeQ (Fin.append m.coef m'.coef i) + (Fin.append m.comp m'.comp i).size) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, size]
  ring

theorem size_scale_le (q : ℚ) (m : MixRepT V d) :
    (scale q m).size ≤ m.size + m.len * sizeQ q := by
  show m.len + ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size) ≤ _
  have h : ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size) ≤
      ∑ i, (sizeQ (m.coef i) + (m.comp i).size) + m.len * sizeQ q := by
    calc ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size)
        ≤ ∑ i, (sizeQ q + (sizeQ (m.coef i) + (m.comp i).size)) :=
          Finset.sum_le_sum fun i _ => by have := sizeQ_mul_le q (m.coef i); omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [add_comm]
  unfold size; omega

theorem size_scale_le' (q : ℚ) (m : MixRepT V d) :
    (scale q m).size ≤ m.size * (1 + sizeQ q) := by
  have h1 := size_scale_le q m
  have h2 : m.len * sizeQ q ≤ m.size * sizeQ q := Nat.mul_le_mul_right _ m.len_le_size
  nlinarith

end MixRepT

/-! ## 6. Per-level representations (learner states) -/

/-- **A per-level representation**: one mixture for each level `t < Lv` (on the level table
`tabs t`); the represented function vanishes at levels `≥ Lv`. -/
abbrev LRep (V : Type*) (d Lv : ℕ) := Fin Lv → MixRepT V d

/-- A pair of per-level representations (a learner state). -/
abbrev LPair (V : Type*) (d Lv : ℕ) := LRep V d Lv × LRep V d Lv

namespace LRep

variable {V : Type*} [DecidableEq V] {d Lv : ℕ}

/-- **The function represented by a per-level representation.** -/
noncomputable def eval (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (x : LRep V d Lv) :
    Fn d :=
  fun t w => if h : t < Lv then (x ⟨t, h⟩).eval P (tabs t) t w else 0

/-- Every level admissible. -/
def Adm (x : LRep V d Lv) : Prop := ∀ t, (x t).Admissible

/-- Every level admissible of gauge `≤ 1`. -/
def Good (x : LRep V d Lv) : Prop := ∀ t, (x t).Admissible ∧ (x t).gauge ≤ 1

/-- Rational multiple. -/
def scale (q : ℚ) (x : LRep V d Lv) : LRep V d Lv := fun t => (x t).scale q

/-- The convex mixture `(1-γ) x + γ y`, levelwise. -/
def mix (γ : ℚ) (x y : LRep V d Lv) : LRep V d Lv :=
  fun t => MixRepT.append (MixRepT.scale (1 - γ) (x t)) (MixRepT.scale γ (y t))

/-- The empty representation. -/
def zero : LRep V d Lv := fun _ => MixRepT.zero

/-- Size: the sum of the level sizes. -/
def size (x : LRep V d Lv) : ℕ := ∑ t, (x t).size

/-- The rational root value (level `0`). -/
def rootVal (x : LRep V d Lv) : ℚ := if h : 0 < Lv then (x ⟨0, h⟩).rootVal else 0

theorem eval_root (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (x : LRep V d Lv) :
    x.eval P tabs 0 (hroot d) = (x.rootVal : ℝ) := by
  unfold eval rootVal
  split_ifs with h
  · exact MixRepT.eval_root P (tabs 0) _
  · simp

theorem vanishFrom_eval (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (x : LRep V d Lv) : VanishFrom Lv (x.eval P tabs) := fun t ht w => by
  simp [eval, not_lt.2 ht]

theorem eval_scale (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (q : ℚ)
    (x : LRep V d Lv) : (x.scale q).eval P tabs = (q : ℝ) • x.eval P tabs := by
  funext t w
  simp only [eval, scale, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [MixRepT.eval_scale]; rfl
  · simp

theorem eval_mix (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (γ : ℚ)
    (x y : LRep V d Lv) :
    (mix γ x y).eval P tabs = ((1 - γ : ℚ) : ℝ) • x.eval P tabs + (γ : ℝ) • y.eval P tabs := by
  funext t w
  simp only [eval, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [MixRepT.eval_append, MixRepT.eval_scale, MixRepT.eval_scale]; rfl
  · simp

@[simp] theorem eval_zero (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) :
    (zero : LRep V d Lv).eval P tabs = 0 := by
  funext t w
  simp only [eval, zero, MixRepT.eval_zero]
  split_ifs <;> rfl

theorem good_zero : (zero : LRep V d Lv).Good := fun _ =>
  ⟨MixRepT.zero_admissible, by simp [zero]⟩

@[simp] theorem size_zero : (zero : LRep V d Lv).size = 0 := by simp [size, zero]

theorem Good.adm {x : LRep V d Lv} (h : x.Good) : x.Adm := fun t => (h t).1

theorem adm_scale (q : ℚ) {x : LRep V d Lv} (h : x.Adm) : (x.scale q).Adm := fun t => h t

theorem good_mix {γ : ℚ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x y : LRep V d Lv} (hx : x.Good)
    (hy : y.Good) : (mix γ x y).Good := by
  intro t
  obtain ⟨ha, hg⟩ := hx t
  obtain ⟨ha', hg'⟩ := hy t
  refine ⟨MixRepT.admissible_append (MixRepT.admissible_scale _ ha)
    (MixRepT.admissible_scale _ ha'), ?_⟩
  simp only [mix, MixRepT.gauge_append, MixRepT.gauge_scale]
  rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - γ), abs_of_nonneg h0]
  nlinarith

/-- **A good per-level representation evaluates into the unit per-level ball.** -/
theorem Good.inGaugeL (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {x : LRep V d Lv}
    (hx : x.Good) : InGaugeL P tabs 1 (x.eval P tabs) := by
  intro t
  by_cases ht : t < Lv
  · refine ⟨(x ⟨t, ht⟩).eval P (tabs t),
      MixRepT.inGaugeT_eval P (tabs t) (hx ⟨t, ht⟩).1 (by exact_mod_cast (hx ⟨t, ht⟩).2),
      fun w => ?_⟩
    simp [eval, ht]
  · exact ⟨_, (inGaugeT_zero P (tabs t)).mono zero_le_one, fun w => by simp [eval, ht]⟩

/-- **(a), per level, any gauge**: if every level is admissible of gauge `≤ N` (`N ≥ 0`), the
represented function lies in the per-level ball `InGaugeL P tabs N` and vanishes at levels `≥ Lv`. -/
theorem inGaugeL_eval (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {x : LRep V d Lv}
    {N : ℝ} (hN : 0 ≤ N) (hx : ∀ t, (x t).Admissible ∧ ((x t).gauge : ℝ) ≤ N) :
    InGaugeL P tabs N (x.eval P tabs) := by
  intro t
  by_cases ht : t < Lv
  · refine ⟨(x ⟨t, ht⟩).eval P (tabs t),
      MixRepT.inGaugeT_eval P (tabs t) (hx ⟨t, ht⟩).1 (hx ⟨t, ht⟩).2, fun w => ?_⟩
    simp [eval, ht]
  · exact ⟨_, (inGaugeT_zero P (tabs t)).mono hN, fun w => by simp [eval, ht]⟩

theorem size_scale_le (q : ℚ) (x : LRep V d Lv) : (x.scale q).size ≤ x.size * (1 + sizeQ q) := by
  unfold size scale
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => MixRepT.size_scale_le' q (x t)

end LRep

section Pairs

variable {V : Type*} [DecidableEq V] {d Lv : ℕ}

/-- The learner state represented by a pair. -/
noncomputable def evalPairL (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (p : LPair V d Lv) : LState d :=
  (p.1.eval P tabs, p.2.eval P tabs)

/-- Both components good. -/
def GoodPairL (p : LPair V d Lv) : Prop := p.1.Good ∧ p.2.Good

/-- Rational multiple of a pair. -/
def scalePairL (q : ℚ) (p : LPair V d Lv) : LPair V d Lv := (p.1.scale q, p.2.scale q)

/-- The convex mixture of two pairs. -/
def mixPairL (γ : ℚ) (p y : LPair V d Lv) : LPair V d Lv :=
  (LRep.mix γ p.1 y.1, LRep.mix γ p.2 y.2)

theorem goodPairL_zero : GoodPairL ((LRep.zero, LRep.zero) : LPair V d Lv) :=
  ⟨LRep.good_zero, LRep.good_zero⟩

theorem goodPairL_mix {γ : ℚ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {p y : LPair V d Lv}
    (hp : GoodPairL p) (hy : GoodPairL y) : GoodPairL (mixPairL γ p y) :=
  ⟨LRep.good_mix h0 h1 hp.1 hy.1, LRep.good_mix h0 h1 hp.2 hy.2⟩

theorem evalPairL_mix (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (γ : ℚ)
    (p y : LPair V d Lv) :
    evalPairL P tabs (mixPairL γ p y) =
      ((1 - γ : ℚ) : ℝ) • evalPairL P tabs p + (γ : ℝ) • evalPairL P tabs y := by
  simp only [evalPairL, mixPairL, LRep.eval_mix, Prod.smul_mk, Prod.mk_add_mk]

theorem evalPairL_scale (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (q : ℚ)
    (p : LPair V d Lv) : evalPairL P tabs (scalePairL q p) = (q : ℝ) • evalPairL P tabs p := by
  simp only [evalPairL, scalePairL, LRep.eval_scale, Prod.smul_mk]

/-- **A good pair evaluates into the unit feasible set `feasT P tabs Lv 1`.** -/
theorem GoodPairL.mem_feasT (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    {p : LPair V d Lv} (hp : GoodPairL p) : evalPairL P tabs p ∈ feasT P tabs Lv 1 :=
  ⟨hp.1.inGaugeL P tabs, hp.2.inGaugeL P tabs, LRep.vanishFrom_eval P tabs _,
    LRep.vanishFrom_eval P tabs _⟩

end Pairs

end CritFPTAS
