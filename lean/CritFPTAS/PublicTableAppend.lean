import CritFPTAS.PublicTableLemmas

/-!
# Public tables: concatenation of trials (algorithm.md §2)

Source: `proof/algorithm.md` §2:

> A public table at a departure is a fixed bounded number of independent trials. … The matrix can
> be selected separately for each table. Deterministic reads in a fixed radius are allowed. A
> bounded number of products can use independent sets of trials, adding the majorants.

`PublicTable.append 𝔗₁ 𝔗₂` runs the trials of `𝔗₁` and then those of `𝔗₂`, independently, at
every departure (`k = k₁ + k₂`, trial `i` of the result is trial `i` of `𝔗₁` for `i < k₁` and
trial `i - k₁` of `𝔗₂` otherwise; `Fin.append`).  We prove

* the resource lemmas: trials add, tuple-length / support-size / law-bit bounds take the maximum,
  (A2) majorants add (`A2_append`) and row/column bounds add (`RowColBounded_add`);
* readings lift: a reading of `𝔗₁` (resp. `𝔗₂`) is a reading of `𝔗₁.append 𝔗₂` whose matrices
  ignore the reports of the other trials (`IsTableReading.lift_left` / `lift_right`), because the
  law of the ignored trials sums to `1`; hence gauges lift (`InGaugeT.lift_left` / `lift_right`),
  and a sum of two functions, each of small gauge on its own table, has small gauge on the
  concatenation (`InGaugeT.add_append`).
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-! ## Splitting sums over joint tuples of a concatenation -/

/-- A sum over `∏_{i < m+n} s i` with `s = Fin.append s₁ s₂` splits as a double sum over
`∏_{i<m} s₁ i` and `∏_{j<n} s₂ j` (the bijection `T ↦ (T ∘ castAdd, T ∘ natAdd)`). -/
theorem sum_piFinset_append {β X : Type*} [AddCommMonoid X] {m n : ℕ} (s₁ : Fin m → Finset β)
    (s₂ : Fin n → Finset β) (F : (Fin (m + n) → β) → X) :
    ∑ T ∈ Fintype.piFinset (Fin.append s₁ s₂), F T =
      ∑ A ∈ Fintype.piFinset s₁, ∑ B ∈ Fintype.piFinset s₂, F (Fin.append A B) := by
  rw [← Finset.sum_product' (f := fun A B => F (Fin.append A B))]
  refine Finset.sum_nbij' (fun T => (fun i => T (Fin.castAdd n i), fun j => T (Fin.natAdd m j)))
    (fun AB => Fin.append AB.1 AB.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Fintype.mem_piFinset] at hT
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa using hT (Fin.castAdd n i)
    · simpa using hT (Fin.natAdd m j)
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hAB
    simp only [Fintype.mem_piFinset]
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using hAB.1 i
    · simpa using hAB.2 j
  · intro T _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨A, B⟩ _
    ext i
    · simp
    · simp
  · intro T _
    simp only [Fin.append_castAdd_natAdd]

/-! ## The concatenated table -/

namespace PublicTable

variable {V : Type*} {d : ℕ}

/-- **Concatenation of two public tables** (algorithm.md §2, "a bounded number of products can use
independent sets of trials"): at every departure, the `k₁` trials of `𝔗₁` followed by the `k₂`
trials of `𝔗₂`, all independent, each with its own law and support. -/
def append (𝔗₁ 𝔗₂ : PublicTable V d) : PublicTable V d where
  k := 𝔗₁.k + 𝔗₂.k
  supp := Fin.append 𝔗₁.supp 𝔗₂.supp
  law := Fin.append 𝔗₁.law 𝔗₂.law
  law_nonneg := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using 𝔗₁.law_nonneg i
    · simpa using 𝔗₂.law_nonneg j
  law_supp := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using 𝔗₁.law_supp i
    · simpa using 𝔗₂.law_supp j
  law_sum := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using 𝔗₁.law_sum i
    · simpa using 𝔗₂.law_sum j

variable (𝔗₁ 𝔗₂ : PublicTable V d)

/-- The number of trials of a concatenation is the sum. -/
@[simp] theorem append_k : (𝔗₁.append 𝔗₂).k = 𝔗₁.k + 𝔗₂.k := rfl

/-- Bounded numbers of trials stay bounded under concatenation. -/
theorem k_append_le {K₁ K₂ : ℝ} (h₁ : (𝔗₁.k : ℝ) ≤ K₁) (h₂ : (𝔗₂.k : ℝ) ≤ K₂) :
    ((𝔗₁.append 𝔗₂).k : ℝ) ≤ K₁ + K₂ := by
  simp only [append_k, Nat.cast_add]
  exact add_le_add h₁ h₂

@[simp] theorem append_supp_castAdd (i : Fin 𝔗₁.k) :
    (𝔗₁.append 𝔗₂).supp (Fin.castAdd 𝔗₂.k i) = 𝔗₁.supp i := Fin.append_left _ _ _

@[simp] theorem append_supp_natAdd (j : Fin 𝔗₂.k) :
    (𝔗₁.append 𝔗₂).supp (Fin.natAdd 𝔗₁.k j) = 𝔗₂.supp j := Fin.append_right _ _ _

@[simp] theorem append_law_castAdd (i : Fin 𝔗₁.k) :
    (𝔗₁.append 𝔗₂).law (Fin.castAdd 𝔗₂.k i) = 𝔗₁.law i := Fin.append_left _ _ _

@[simp] theorem append_law_natAdd (j : Fin 𝔗₂.k) :
    (𝔗₁.append 𝔗₂).law (Fin.natAdd 𝔗₁.k j) = 𝔗₂.law j := Fin.append_right _ _ _

/-- The trial supports of a concatenation at a departure, as a `Fin.append`. -/
theorem append_supp_eval (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (fun i => (𝔗₁.append 𝔗₂).supp i t p c ℓ) =
      Fin.append (fun i => 𝔗₁.supp i t p c ℓ) (fun j => 𝔗₂.supp j t p c ℓ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- Tuple lengths: the maximum of the two bounds. -/
theorem TupleLenLE_append {m₁ m₂ : ℕ} (h₁ : 𝔗₁.TupleLenLE m₁) (h₂ : 𝔗₂.TupleLenLE m₂) :
    (𝔗₁.append 𝔗₂).TupleLenLE (max m₁ m₂) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · intro t p c ℓ T hT
    simp only [append_supp_castAdd] at hT
    exact (h₁ i t p c ℓ T hT).trans (le_max_left _ _)
  · intro t p c ℓ T hT
    simp only [append_supp_natAdd] at hT
    exact (h₂ j t p c ℓ T hT).trans (le_max_right _ _)

/-- Support sizes: the maximum of the two bounds. -/
theorem SuppCardLE_append {N₁ N₂ : ℕ} (h₁ : 𝔗₁.SuppCardLE N₁) (h₂ : 𝔗₂.SuppCardLE N₂) :
    (𝔗₁.append 𝔗₂).SuppCardLE (max N₁ N₂) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · intro t p c ℓ
    simp only [append_supp_castAdd]
    exact (h₁ i t p c ℓ).trans (le_max_left _ _)
  · intro t p c ℓ
    simp only [append_supp_natAdd]
    exact (h₂ j t p c ℓ).trans (le_max_right _ _)

/-- Law bit sizes: the maximum of the two bounds. -/
theorem LawBitsLE_append {B₁ B₂ : ℕ} (h₁ : 𝔗₁.LawBitsLE B₁) (h₂ : 𝔗₂.LawBitsLE B₂) :
    (𝔗₁.append 𝔗₂).LawBitsLE (max B₁ B₂) := by
  have hmono : ∀ {B B' : ℕ}, B ≤ B' → (2 : ℕ) ^ B ≤ 2 ^ B' := fun h =>
    Nat.pow_le_pow_right (by norm_num) h
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · intro t p c ℓ T
    simp only [append_law_castAdd]
    obtain ⟨a, b⟩ := h₁ i t p c ℓ T
    exact ⟨a.trans (hmono (le_max_left _ _)), b.trans (hmono (le_max_left _ _))⟩
  · intro t p c ℓ T
    simp only [append_law_natAdd]
    obtain ⟨a, b⟩ := h₂ j t p c ℓ T
    exact ⟨a.trans (hmono (le_max_right _ _)), b.trans (hmono (le_max_right _ _))⟩

/-- **(A2) majorants add** under concatenation (algorithm.md §2, "adding the majorants"). -/
theorem A2_append [DecidableEq V] {a : ℝ} {J₁ J₂ : V → V → ℝ} (h₁ : 𝔗₁.A2 a J₁) (h₂ : 𝔗₂.A2 a J₂) :
    (𝔗₁.append 𝔗₂).A2 a (fun u v => J₁ u v + J₂ u v) := by
  intro t p u ℓ v
  have hsplit := Fin.sum_univ_add (a := 𝔗₁.k) (b := 𝔗₂.k)
    (fun i => ∑ T ∈ (𝔗₁.append 𝔗₂).supp i t p u ℓ,
      ((𝔗₁.append 𝔗₂).law i t p u ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0))
  simp only [append_supp_castAdd, append_supp_natAdd, append_law_castAdd,
    append_law_natAdd] at hsplit
  show ∑ i : Fin (𝔗₁.k + 𝔗₂.k), _ ≤ _
  rw [hsplit]
  exact add_le_add (h₁ t p u ℓ v) (h₂ t p u ℓ v)

end PublicTable

/-- Row/column-bounded majorants add. -/
theorem RowColBounded_add {V : Type*} [Fintype V] {J₁ J₂ : V → V → ℝ} {C₁ C₂ : ℝ}
    (h₁ : RowColBounded J₁ C₁) (h₂ : RowColBounded J₂ C₂) :
    RowColBounded (fun u v => J₁ u v + J₂ u v) (C₁ + C₂) := by
  refine ⟨fun u v => add_nonneg (h₁.1 u v) (h₂.1 u v), fun u => ?_, fun v => ?_⟩
  · rw [Finset.sum_add_distrib]; exact add_le_add (h₁.2.1 u) (h₂.2.1 u)
  · rw [Finset.sum_add_distrib]; exact add_le_add (h₁.2.2 v) (h₂.2.2 v)

/-! ## Lifting readings to a concatenation -/

section Lift

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Matrices for `𝔗₁.append 𝔗₂` that read only the reports of the trials of `𝔗₁`. -/
def TableMats.liftLeft {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝔗₁ 𝔗₂ : PublicTable V d) (M : TableMats V d 𝔗₁.k E) :
    TableMats V d (𝔗₁.append 𝔗₂).k E :=
  fun t p c ℓ o => M t p c ℓ (fun i => o (Fin.castAdd 𝔗₂.k i))

/-- Matrices for `𝔗₁.append 𝔗₂` that read only the reports of the trials of `𝔗₂`. -/
def TableMats.liftRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝔗₁ 𝔗₂ : PublicTable V d) (M : TableMats V d 𝔗₂.k E) :
    TableMats V d (𝔗₁.append 𝔗₂).k E :=
  fun t p c ℓ o => M t p c ℓ (fun j => o (Fin.natAdd 𝔗₁.k j))

omit [DecidableEq V] in
/-- The joint weight of a concatenation factors. -/
theorem PublicTable.prod_law_append (𝔗₁ 𝔗₂ : PublicTable V d) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) (A : Fin 𝔗₁.k → List V) (B : Fin 𝔗₂.k → List V) :
    ∏ i : Fin (𝔗₁.append 𝔗₂).k, ((𝔗₁.append 𝔗₂).law i t p c ℓ (Fin.append A B i) : ℝ) =
      (∏ i, (𝔗₁.law i t p c ℓ (A i) : ℝ)) * ∏ j, (𝔗₂.law j t p c ℓ (B j) : ℝ) := by
  show ∏ i : Fin (𝔗₁.k + 𝔗₂.k), _ = _
  rw [Fin.prod_univ_add]
  simp

/-- **A step of a left-lifted reading equals the step of the original reading**: the trials of
`𝔗₂` are averaged out (their joint law has mass `1`). -/
theorem tableStep_liftLeft (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗₁.k E) {t : ℕ}
    (w : Word d t) (ℓ : Letter d) :
    tableStep P (𝔗₁.append 𝔗₂) (TableMats.liftLeft 𝔗₁ 𝔗₂ M) w ℓ = tableStep P 𝔗₁ M w ℓ := by
  rcases h : P.run w with _ | st
  · simp only [tableStep, h]
  · simp only [tableStep, h]
    rw [PublicTable.append_supp_eval]
    refine (sum_piFinset_append (m := 𝔗₁.k) (n := 𝔗₂.k) _ _ (fun T => (∏ i : Fin (𝔗₁.append 𝔗₂).k,
      ((𝔗₁.append 𝔗₂).law i t st.pred st.cur ℓ (T i) : ℝ)) •
        TableMats.liftLeft 𝔗₁ 𝔗₂ M t st.pred st.cur ℓ (P.report w T))).trans ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [PublicTable.prod_law_append]
    have hrep : ∀ B : Fin 𝔗₂.k → List V,
        TableMats.liftLeft 𝔗₁ 𝔗₂ M t st.pred st.cur ℓ (P.report w (Fin.append A B)) =
          M t st.pred st.cur ℓ (P.report w A) := by
      intro B
      simp only [TableMats.liftLeft, DirectedProblem.report, Fin.append_left]
      rfl
    simp only [hrep, mul_comm (∏ i, (𝔗₁.law i t st.pred st.cur ℓ (A i) : ℝ)), mul_smul]
    rw [← Finset.sum_smul, 𝔗₂.sum_prod_law, one_smul]

/-- **A step of a right-lifted reading equals the step of the original reading.** -/
theorem tableStep_liftRight (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗₂.k E) {t : ℕ}
    (w : Word d t) (ℓ : Letter d) :
    tableStep P (𝔗₁.append 𝔗₂) (TableMats.liftRight 𝔗₁ 𝔗₂ M) w ℓ = tableStep P 𝔗₂ M w ℓ := by
  rcases h : P.run w with _ | st
  · simp only [tableStep, h]
  · simp only [tableStep, h]
    rw [PublicTable.append_supp_eval]
    refine (sum_piFinset_append (m := 𝔗₁.k) (n := 𝔗₂.k) _ _ (fun T => (∏ i : Fin (𝔗₁.append 𝔗₂).k,
      ((𝔗₁.append 𝔗₂).law i t st.pred st.cur ℓ (T i) : ℝ)) •
        TableMats.liftRight 𝔗₁ 𝔗₂ M t st.pred st.cur ℓ (P.report w T))).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [PublicTable.prod_law_append]
    have hrep : ∀ A : Fin 𝔗₁.k → List V,
        TableMats.liftRight 𝔗₁ 𝔗₂ M t st.pred st.cur ℓ (P.report w (Fin.append A B)) =
          M t st.pred st.cur ℓ (P.report w B) := by
      intro A
      simp only [TableMats.liftRight, DirectedProblem.report, Fin.append_right]
      rfl
    simp only [hrep, mul_smul]
    rw [← Finset.sum_smul, 𝔗₁.sum_prod_law, one_smul]

/-- The aggregate of a left-lifted reading equals the original aggregate. -/
theorem tableAgg_liftLeft (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (M : TableMats V d 𝔗₁.k E) :
    ∀ (t : ℕ) (w : Word d t),
      tableAgg P (𝔗₁.append 𝔗₂) u (TableMats.liftLeft 𝔗₁ 𝔗₂ M) t w = tableAgg P 𝔗₁ u M t w
  | 0, _ => rfl
  | t + 1, w => by
    rw [tableAgg, tableAgg, tableStep_liftLeft, tableAgg_liftLeft P 𝔗₁ 𝔗₂ u M t]

/-- The aggregate of a right-lifted reading equals the original aggregate. -/
theorem tableAgg_liftRight (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (M : TableMats V d 𝔗₂.k E) :
    ∀ (t : ℕ) (w : Word d t),
      tableAgg P (𝔗₁.append 𝔗₂) u (TableMats.liftRight 𝔗₁ 𝔗₂ M) t w = tableAgg P 𝔗₂ u M t w
  | 0, _ => rfl
  | t + 1, w => by
    rw [tableAgg, tableAgg, tableStep_liftRight, tableAgg_liftRight P 𝔗₁ 𝔗₂ u M t]

variable {P : DirectedProblem V d} {𝔗₁ 𝔗₂ : PublicTable V d}

/-- **A reading of `𝔗₁` is a reading of `𝔗₁.append 𝔗₂`** (the matrices ignore the extra reports;
the law of the extra trials sums to `1`). -/
theorem IsTableReading.lift_left {g : Fn d} (h : IsTableReading P 𝔗₁ g) :
    IsTableReading P (𝔗₁.append 𝔗₂) g := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩ := h
  refine ⟨E, i1, i2, u, v, TableMats.liftLeft 𝔗₁ 𝔗₂ M, hu, hv, fun t p c ℓ o => hM _ _ _ _ _,
    fun t w => ?_⟩
  rw [hg, tableAgg_liftLeft]

/-- **A reading of `𝔗₂` is a reading of `𝔗₁.append 𝔗₂`.** -/
theorem IsTableReading.lift_right {g : Fn d} (h : IsTableReading P 𝔗₂ g) :
    IsTableReading P (𝔗₁.append 𝔗₂) g := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hg⟩ := h
  refine ⟨E, i1, i2, u, v, TableMats.liftRight 𝔗₁ 𝔗₂ M, hu, hv, fun t p c ℓ o => hM _ _ _ _ _,
    fun t w => ?_⟩
  rw [hg, tableAgg_liftRight]

/-- Gauges lift to a concatenation (left factor). -/
theorem InGaugeT.lift_left {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗₁ N f) :
    InGaugeT P (𝔗₁.append 𝔗₂) N f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc, fun i => (hg i).lift_left, hf⟩

/-- Gauges lift to a concatenation (right factor). -/
theorem InGaugeT.lift_right {N : ℝ} {f : Fn d} (h : InGaugeT P 𝔗₂ N f) :
    InGaugeT P (𝔗₁.append 𝔗₂) N f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc, fun i => (hg i).lift_right, hf⟩

/-- **Sums over independent sets of trials** (algorithm.md §2, "a bounded number of products can
use independent sets of trials, adding the majorants"): `f₁ + f₂` with `f₁` of gauge `N₁` on `𝔗₁`
and `f₂` of gauge `N₂` on `𝔗₂` has gauge `N₁ + N₂` on `𝔗₁.append 𝔗₂`. -/
theorem InGaugeT.add_append {N₁ N₂ : ℝ} {f₁ f₂ : Fn d} (h₁ : InGaugeT P 𝔗₁ N₁ f₁)
    (h₂ : InGaugeT P 𝔗₂ N₂ f₂) :
    InGaugeT P (𝔗₁.append 𝔗₂) (N₁ + N₂) (fun t w => f₁ t w + f₂ t w) :=
  h₁.lift_left.add h₂.lift_right

end Lift

end CritFPTAS
