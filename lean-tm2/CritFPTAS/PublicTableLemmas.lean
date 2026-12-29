import CritFPTAS.PublicTable

/-!
# Public tables: norms and closure of the gauge (algorithm.md §2)

Source: `proof/algorithm.md` §2 ("Which functions can be learned"):

> Each matrix and each of the two endpoint vectors has operator or Euclidean norm at most one.
> Average the scalar product over the draws for each raw path. These functions form the contact
> ball. A function has gauge at most `N` if it lies in `N` times this ball. … Mixtures with sum of
> absolute weights at most `N` also have gauge at most `N` …

This file mirrors, for the faithful class `IsTableReading` / `InGaugeT` of `PublicTable.lean`, the
generic lemmas proved for the old class in `IntegDefs.lean` (`localStep_norm_le`,
`localAgg_norm_le`, `IsContactReading.abs_le`, `inGauge_zero`, `InGauge.mono`,
`IsContactReading.inGauge_one`, `InGauge.abs_le`), and adds the closure of the gauge under
scaling, sums, negation and finite sums ("mixtures with sum of absolute weights at most `N`").

## Status (round 1 of the P17 / task F restatement; `PublicTable.lean` itself is frozen)

All items below are proved, without `sorry`; `#print axioms` of every declaration is contained in
`[propext, Classical.choice, Quot.sound]`.  Compiled one module at a time with
`lean CritFPTAS/<M>.lean` against the oleans of `IntegDefs`, `ScaleMain`, `PublicTable` (never
`lake build`).  Import order: `PublicTableLemmas` ← `PublicTableAppend` ← `PublicTableBall`;
`PublicTableLemmas` ← `PublicTableDraw`; `PublicTableLemmas` ← `PublicTableNonVac`.

* (1) Norms — this file: `PublicTable.sum_prod_law`, `tableStep_norm_le`, `tableAgg_norm_le`,
  `IsTableReading.abs_le`, `InGaugeT.abs_le`.
* (2) Closure — this file: `inGaugeT_zero`, `InGaugeT.mono`, `.congr`, `.smul`, `.neg`, `.add`,
  `.sub`, `.sum`, `.mix`, `isTableReading_one`, `IsTableReading.inGaugeT_one`, `.inGaugeT_smul`,
  `.neg`, `inGaugeT_const`.
* (3) `PublicTableAppend.lean` — `PublicTable.append` (`Fin.append` of the trials) with
  `append_k`, `k_append_le`, `TupleLenLE_append`, `SuppCardLE_append`, `LawBitsLE_append` (max),
  `A2_append` (majorants add), `RowColBounded_add`; `IsTableReading.lift_left/right`,
  `InGaugeT.lift_left/right`, `InGaugeT.add_append`.
* (4) `PublicTableBall.lean` — `DirectedProblem.gsBall` (iterated `G[S]`-neighbourhood;
  `mem_gsBall_iff` walks of length `≤ r`, `mem_gsBall_comm`, `gsBall_card_le` `(d+2)^r`) and
  `PublicTable.ballRead` with `ballRead_k`, `ballRead_SuppCardLE` (1), `ballRead_LawBitsLE` (0),
  `ballRead_TupleLenLE` (`(d+2)^r`), `ballRead_A2` (`a ≥ 0`), `ballReadJ_rowColBounded`.
* (5) `PublicTableBall.lean` — `pastType_pred` (arrival of a past type is `none` or a
  `G[S]`-neighbour), `pastTypesAt`/`card_pastTypesAt_le` (`q = 1 + (d+2)|Letter d|`),
  `effOutcomes`, `report_mem_effOutcomes` (every history, every supported joint tuple),
  `card_effOutcomes_le` (`N^k q^{k m}`).
* (6) `PublicTableDraw.lean` — `stepHist` (+ `stepHist_fst/snd`), `jointSupp`, `jointWeight`,
  `jointProd`, `drawAvg`; `sum_jointWeight` (a probability law), `drawAvg_eq` (draw average =
  `⟪v, tableAgg⟫` at every history), `isTableReading_iff_drawAvg`.
* (7) `PublicTableNonVac.lean` — `NonVac.not_inGaugeT_nvH` (no gauge `N < √2`),
  `NonVac.nvH_abs_le`, `NonVac.exists_bounded_not_inGaugeT_one`.
* (8, stretch) `PublicTableBall.lean` — `mem_R_iff`, `ballView_congr`, `decodeView_eq`,
  `IsContactReading.exists_isTableReading`, `InGauge.exists_inGaugeT_ballRead`,
  `InGauge.exists_inGaugeT_append_ballRead`.

Not done / out of scope: non-vacuity for tables *with* trials under an (A2) budget (only the empty
table is treated; tables reading all past types make the gauge ball essentially the sup-norm ball
at live histories, so a budgeted statement is the meaningful next target); the constructibility
clause of `ApproxHypT` (GAPS.md P17) is untouched.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

section Norms

variable {V : Type*} [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
/-- The product law of the `k` independent trials of a table at a departure is a probability law
on joint tuples: `∑_{T ∈ ∏ supp} ∏_i law_i(T_i) = 1` (algorithm.md §2, "a fixed bounded number of
independent trials" with "a rational law"). -/
theorem PublicTable.sum_prod_law (𝔗 : PublicTable V d) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t p c ℓ), ∏ i, (𝔗.law i t p c ℓ (T i) : ℝ) = 1 := by
  rw [← Finset.prod_univ_sum (fun i => 𝔗.supp i t p c ℓ) (fun i T => (𝔗.law i t p c ℓ T : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  have h := 𝔗.law_sum i t p c ℓ
  exact_mod_cast h

omit [DecidableEq V] in
/-- Each joint weight `∏_i law_i(T_i)` is nonnegative. -/
theorem PublicTable.prod_law_nonneg (𝔗 : PublicTable V d) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (T : Fin 𝔗.k → List V) : 0 ≤ ∏ i, (𝔗.law i t p c ℓ (T i) : ℝ) :=
  Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔗.law_nonneg i t p c ℓ (T i)

/-- **One step of a table reading is a contraction** (algorithm.md §2: each matrix has operator
norm at most one, and the draw average of contractions is a contraction; the identity on dead
histories).  Mirror of `localStep_norm_le`. -/
theorem tableStep_norm_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : TableMats V d 𝔗.k E}
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    ‖tableStep P 𝔗 M w ℓ‖ ≤ 1 := by
  unfold tableStep
  split
  · rename_i st _
    set S := Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ)
    calc ‖∑ T ∈ S, (∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)) •
            M t st.pred st.cur ℓ (P.report w T)‖
        ≤ ∑ T ∈ S, ‖(∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)) •
            M t st.pred st.cur ℓ (P.report w T)‖ := norm_sum_le _ _
      _ = ∑ T ∈ S, (∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)) *
            ‖M t st.pred st.cur ℓ (P.report w T)‖ := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (𝔗.prod_law_nonneg _ _ _ _ T)]
      _ ≤ ∑ T ∈ S, (∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)) * 1 :=
          Finset.sum_le_sum fun T _ =>
            mul_le_mul_of_nonneg_left (hM _ _ _ _ _) (𝔗.prod_law_nonneg _ _ _ _ T)
      _ = 1 := by simp only [mul_one]; exact 𝔗.sum_prod_law _ _ _ _
  · exact ContinuousLinearMap.norm_id_le

/-- **The aggregate vector of a table reading has norm `≤ ‖u‖`** (a product of contractions
applied to `u`).  Mirror of `localAgg_norm_le`. -/
theorem tableAgg_norm_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E} {M : TableMats V d 𝔗.k E}
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) :
    ∀ (t : ℕ) (w : Word d t), ‖tableAgg P 𝔗 u M t w‖ ≤ ‖u‖
  | 0, _ => by simp [tableAgg]
  | t + 1, w => by
    rw [tableAgg]
    calc ‖tableStep P 𝔗 M (Fin.tail w) (w 0) (tableAgg P 𝔗 u M t (Fin.tail w))‖
        ≤ ‖tableStep P 𝔗 M (Fin.tail w) (w 0)‖ * ‖tableAgg P 𝔗 u M t (Fin.tail w)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u‖ :=
          mul_le_mul (tableStep_norm_le P 𝔗 hM _ _) (tableAgg_norm_le P 𝔗 hM t _)
            (norm_nonneg _) (by norm_num)
      _ = ‖u‖ := one_mul _

/-- **A table reading has values in `[-1, 1]`** (Cauchy–Schwarz with unit endpoints).  Mirror of
`IsContactReading.abs_le`. -/
theorem IsTableReading.abs_le {P : DirectedProblem V d} {𝔗 : PublicTable V d} {g : Fn d}
    (h : IsTableReading P 𝔗 g) (t : ℕ) (w : Word d t) : |g t w| ≤ 1 := by
  obtain ⟨E, _, _, u, v, M, hu, hv, hM, hg⟩ := h
  rw [hg]
  calc |⟪v, tableAgg P 𝔗 u M t w⟫| ≤ ‖v‖ * ‖tableAgg P 𝔗 u M t w‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 :=
        mul_le_mul hv ((tableAgg_norm_le P 𝔗 hM t w).trans hu) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- **Gauge-`N` functions are bounded by `N`** at every history: the table gauge ball lies inside
the sup-norm ball of the same radius.  Mirror of `InGauge.abs_le`.  (The reverse inclusion fails:
see `PublicTableNonVac.lean`.) -/
theorem InGaugeT.abs_le {P : DirectedProblem V d} {𝔗 : PublicTable V d} {N : ℝ} {f : Fn d}
    (h : InGaugeT P 𝔗 N f) (t : ℕ) (w : Word d t) : |f t w| ≤ N := by
  obtain ⟨ι, _, c, g, hc, hg, hf⟩ := h
  rw [hf]
  calc |∑ i, c i * g i t w| ≤ ∑ i, |c i * g i t w| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |g i t w| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |c i| * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hg i).abs_le t w) (abs_nonneg _)
    _ = ∑ i, |c i| := by simp
    _ ≤ N := hc

/-- A gauge bound is nonnegative as soon as some function has that gauge (the sum of absolute
weights is nonnegative). -/
theorem InGaugeT.nonneg {P : DirectedProblem V d} {𝔗 : PublicTable V d} {N : ℝ} {f : Fn d}
    (h : InGaugeT P 𝔗 N f) : 0 ≤ N := by
  obtain ⟨ι, _, c, g, hc, -, -⟩ := h
  exact (Finset.sum_nonneg fun i _ => abs_nonneg (c i)).trans hc

end Norms

section Closure

variable {V : Type*} [DecidableEq V] {d : ℕ} {P : DirectedProblem V d} {𝔗 : PublicTable V d}

/-- The zero function has table gauge `0` (empty mixture).  Mirror of `inGauge_zero`. -/
theorem inGaugeT_zero (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    InGaugeT P 𝔗 0 (fun _ _ => 0) := by
  refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, ?_, ?_, ?_⟩
  · simp
  · exact fun i => i.elim
  · intro t w; simp

/-- The table gauge is monotone in the bound.  Mirror of `InGauge.mono`. -/
theorem InGaugeT.mono {N N' : ℝ} {f : Fn d} (h : InGaugeT P 𝔗 N f) (hNN : N ≤ N') :
    InGaugeT P 𝔗 N' f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc.trans hNN, hg, hf⟩

/-- A function equal pointwise to a gauge-`N` function has gauge `N`. -/
theorem InGaugeT.congr {N : ℝ} {f f' : Fn d} (h : InGaugeT P 𝔗 N f)
    (hff : ∀ t (w : Word d t), f' t w = f t w) : InGaugeT P 𝔗 N f' := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc, hg, fun t w => (hff t w).trans (hf t w)⟩

/-- **Scaling** (algorithm.md §2, "`N` times this ball"): if `f` has gauge `N` then `c • f` has
gauge `|c| N`. -/
theorem InGaugeT.smul {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗 N f) (a : ℝ) :
    InGaugeT P 𝔗 (|a| * N) (fun t w => a * f t w) := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  refine ⟨ι, hι, fun i => a * c i, g, ?_, hg, ?_⟩
  · simp_rw [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg a)
  · intro t w
    dsimp only
    rw [hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Scaling, stated with the pointwise scalar action on `Fn d`. -/
theorem InGaugeT.smul' {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗 N f) (a : ℝ) :
    InGaugeT P 𝔗 (|a| * N) (a • f) :=
  (h.smul a).congr fun _ _ => rfl

/-- **Negation** preserves the gauge. -/
theorem InGaugeT.neg {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗 N f) :
    InGaugeT P 𝔗 N (fun t w => -f t w) := by
  have := h.smul (-1)
  simp only [abs_neg, abs_one, one_mul, neg_one_mul] at this
  exact this

/-- **Sums** (algorithm.md §2, "mixtures with sum of absolute weights at most `N` also have gauge
at most `N`"): gauges add. -/
theorem InGaugeT.add {N₁ N₂ : ℝ} {f₁ f₂ : Fn d} (h₁ : InGaugeT P 𝔗 N₁ f₁)
    (h₂ : InGaugeT P 𝔗 N₂ f₂) : InGaugeT P 𝔗 (N₁ + N₂) (fun t w => f₁ t w + f₂ t w) := by
  obtain ⟨ι₁, hι₁, c₁, g₁, hc₁, hg₁, hf₁⟩ := h₁
  obtain ⟨ι₂, hι₂, c₂, g₂, hc₂, hg₂, hf₂⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim c₁ c₂, Sum.elim g₁ g₂, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hc₁ hc₂
  · rintro (i | i)
    · exact hg₁ i
    · exact hg₂ i
  · intro t w
    dsimp only
    rw [Fintype.sum_sum_type, hf₁, hf₂]
    simp only [Sum.elim_inl, Sum.elim_inr]

/-- Sums, stated with the pointwise addition on `Fn d`. -/
theorem InGaugeT.add' {N₁ N₂ : ℝ} {f₁ f₂ : Fn d} (h₁ : InGaugeT P 𝔗 N₁ f₁)
    (h₂ : InGaugeT P 𝔗 N₂ f₂) : InGaugeT P 𝔗 (N₁ + N₂) (f₁ + f₂) :=
  (h₁.add h₂).congr fun _ _ => rfl

/-- **Differences**: gauges add. -/
theorem InGaugeT.sub {N₁ N₂ : ℝ} {f₁ f₂ : Fn d} (h₁ : InGaugeT P 𝔗 N₁ f₁)
    (h₂ : InGaugeT P 𝔗 N₂ f₂) : InGaugeT P 𝔗 (N₁ + N₂) (fun t w => f₁ t w - f₂ t w) :=
  (h₁.add h₂.neg).congr fun t w => by ring

/-- **Finite sums**: a finite sum of functions of gauges `N j` has gauge `∑ N j`. -/
theorem InGaugeT.sum {β : Type*} [DecidableEq β] (s : Finset β) {N : β → ℝ} {f : β → Fn d}
    (h : ∀ j ∈ s, InGaugeT P 𝔗 (N j) (f j)) :
    InGaugeT P 𝔗 (∑ j ∈ s, N j) (fun t w => ∑ j ∈ s, f j t w) := by
  induction s using Finset.induction_on with
  | empty => simpa using inGaugeT_zero P 𝔗
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha]
    exact (h1.add h2).congr fun t w => by rw [Finset.sum_insert ha]

/-- **Finite mixtures of gauge-bounded functions**: `∑_j a_j f_j` with `f_j` of gauge `N_j` has
gauge `∑_j |a_j| N_j`. -/
theorem InGaugeT.mix {β : Type*} [DecidableEq β] (s : Finset β) (a : β → ℝ) {N : β → ℝ}
    {f : β → Fn d} (h : ∀ j ∈ s, InGaugeT P 𝔗 (N j) (f j)) :
    InGaugeT P 𝔗 (∑ j ∈ s, |a j| * N j) (fun t w => ∑ j ∈ s, a j * f j t w) :=
  InGaugeT.sum s fun j hj => (h j hj).smul (a j)

/-- **A single table reading has gauge `1`.**  Mirror of `IsContactReading.inGauge_one`. -/
theorem IsTableReading.inGaugeT_one {g : Fn d} (h : IsTableReading P 𝔗 g) :
    InGaugeT P 𝔗 1 g := by
  refine ⟨PUnit, inferInstance, fun _ => 1, fun _ => g, ?_, fun _ => h, ?_⟩
  · simp
  · intro t w; simp

/-- **A scaled table reading**: `a • g` has gauge `|a|`. -/
theorem IsTableReading.inGaugeT_smul {g : Fn d} (h : IsTableReading P 𝔗 g) (a : ℝ) :
    InGaugeT P 𝔗 |a| (fun t w => a * g t w) := by
  simpa using h.inGaugeT_one.smul a

/-- The negative of a table reading is a table reading (negate the endpoint `v`). -/
theorem IsTableReading.neg {g : Fn d} (h : IsTableReading P 𝔗 g) :
    IsTableReading P 𝔗 (fun t w => -g t w) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩ := h
  refine ⟨E, i1, i2, u, -v, M, hu, by rwa [norm_neg], hM, fun t w => ?_⟩
  dsimp only
  rw [hg, inner_neg_left]

/-- **The table step with identity matrices is the identity** (the joint law has total mass `1`).
-/
theorem tableStep_const_id (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    tableStep P 𝔗 (fun _ _ _ _ _ => ContinuousLinearMap.id ℝ E) w ℓ =
      ContinuousLinearMap.id ℝ E := by
  unfold tableStep
  split
  · rename_i st _
    rw [← Finset.sum_smul, 𝔗.sum_prod_law, one_smul]
  · rfl

/-- **The constant `1` is a table reading** on every table: `E = ℝ`, `u = v = 1`, all matrices
the identity. -/
theorem isTableReading_one (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    IsTableReading P 𝔗 (fun _ _ => 1) := by
  have hagg : ∀ (t : ℕ) (w : Word d t),
      tableAgg P 𝔗 (1 : ℝ) (fun _ _ _ _ _ => ContinuousLinearMap.id ℝ ℝ) t w = 1 := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih =>
      intro w
      rw [tableAgg, tableStep_const_id, ih]
      rfl
  refine ⟨ℝ, inferInstance, inferInstance, 1, 1, fun _ _ _ _ _ => ContinuousLinearMap.id ℝ ℝ,
    by simp, by simp, fun _ _ _ _ _ => ContinuousLinearMap.norm_id_le, fun t w => ?_⟩
  rw [hagg]
  simp

/-- **Constants**: the constant function `a` has table gauge `|a|`. -/
theorem inGaugeT_const (P : DirectedProblem V d) (𝔗 : PublicTable V d) (a : ℝ) :
    InGaugeT P 𝔗 |a| (fun _ _ => a) :=
  ((isTableReading_one P 𝔗).inGaugeT_smul a).congr fun t w => by ring

end Closure

end CritFPTAS
