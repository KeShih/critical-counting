import CritFPTAS.PublicTableBall
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# APPROXHYP FT-3 (nodes T3, R7): labelled tables and the universal request table

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F6, §2.3 R7, §2.4 T3, §3 FT-3, §4.1 item 5.

Sources:
* `proof/packets.md:15` — "At each departure use one trial drawing a nonempty set of distinct
  requests of total length `q ≤ C H` with probability `B^{-q}` for each such set. Use an empty trial
  for the rest. … The law is rational with `B` an integer. … If the tuples have identical address
  lists, take the conditional mixture for the string given the list. The matrices can use this
  mixture, or separate the trial outcomes by public labels. Uniformly in the issuing letter the
  expectation in (A2) is majorized by `∑_{q ≥ 1} (C₁ e^{Ca}/B)^q 1{dist(u,v) ≤ Cq}`. Both row and
  column sums are bounded for `B` large."
* `proof/packets.md:7` — "A request of integer length `q ≥ 1` is specified at a departure by a
  string of `O(q)` letters from a fixed alphabet. It asks for at most `Cq` labels at distance at most
  `Cq` from this site."
* `proof/packets.md:31` — "The request tables can always use all strings, assigning no addresses
  or a permanently false test to malformed strings. Only their translation to address tuples needs
  an efficient deterministic algorithm."

## Labelled tables (R7)

A `LabeledTable` draws, in each of `k` trials, a **label** from a finite set `Lab` with a rational
law, and each label has an address list.  `LabeledTable.toPublic` is the pushforward to a
`PublicTable` (the law of an address list is the total mass of its labels).  A reading whose
matrices see the labels (`labeledAgg`) is a reading of the pushforward: the matrices of the pushforward
are the conditional averages over the labels given the address lists (contractions), as in
`packets.md:15` ("take the conditional mixture for the string given the list").

## The universal request table (T3)

* Port strings over `Fin (d+2)`: a letter `j ≤ d` moves to the `j`-th `G[S]`-neighbour of the
  current vertex (in the fixed order `Finset.toList` of the neighbourhood, as in `ballRead`) and
  records it, or stays if there is no such neighbour; the letter `d+1` is a separator that returns to
  the issuing site `u`.  `decode P u σ` is `u` followed by the recorded vertices.  Every `G[S]`-walk
  from `u` is decoded from a string of its length (`decode_walk`), so every connected request around
  `u` is expressible (universality).
* `reqTable P B Q` — one trial; labels are the strings of length `≤ Q`; a string of length
  `q ≥ 1` has mass `B^{-q}` and addresses `decode P u σ`; the empty string carries the remaining mass
  and no addresses.  **Guard:** if the total mass `reqMass d B Q = ∑_{1≤q≤Q} (d+2)^q/B^q` exceeds
  one the law is the point mass on the empty string; for `B ≥ 2(d+2)` the guard holds
  (`reqMass_le_one`).  Design §4.1 item 5 fixes the source's undefined "fixed finite number of
  such tables" as four copies of this one table (one per kind); that assembly is node T6 and not
  stated here.

Main statements (frozen): `LabeledTable.A2_iff`, `isTableReading_of_labeled`,
`isTableReading_of_labeled_append`, `decode_length_le`, `decode_mem_gsBall`, `decode_walk`,
`reqMass_le_one`, `reqLabLaw_eq`, `reqTable_res`, `reqTable_A2`.
-/

namespace CritFPTAS.AH

open Finset
open scoped RealInnerProductSpace

/-! ## Labelled tables -/

/-- A **labelled table**: `k` trials; trial `i` at the departure `(t, pred, cur, ℓ)` draws a label
`x : Lab` with the rational probability law `law i t p c ℓ`, and the label `x` queries the
address list `addr i t p c ℓ x`. -/
structure LabeledTable (V : Type*) (d : ℕ) where
  k : ℕ
  Lab : Type
  [fLab : Fintype Lab]
  [dLab : DecidableEq Lab]
  law : Fin k → ℕ → Option V → V → Letter d → Lab → ℚ
  addr : Fin k → ℕ → Option V → V → Letter d → Lab → List V
  law_nonneg : ∀ i t p c ℓ x, 0 ≤ law i t p c ℓ x
  law_sum : ∀ i t p c ℓ, ∑ x, law i t p c ℓ x = 1

attribute [instance] LabeledTable.fLab LabeledTable.dLab

section Labeled

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The **pushforward** of a labelled table to a public table: the support is the set of address
lists, and the law of a list is the total mass of the labels querying it. -/
def LabeledTable.toPublic (𝔏 : LabeledTable V d) : PublicTable V d where
  k := 𝔏.k
  supp := fun i t p c ℓ => Finset.univ.image (𝔏.addr i t p c ℓ)
  law := fun i t p c ℓ T => ∑ x ∈ Finset.univ.filter (fun x => 𝔏.addr i t p c ℓ x = T),
    𝔏.law i t p c ℓ x
  law_nonneg := fun i t p c ℓ _ => Finset.sum_nonneg fun x _ => 𝔏.law_nonneg i t p c ℓ x
  law_supp := by
    intro i t p c ℓ T hT
    refine Finset.sum_eq_zero fun x hx => ?_
    exact absurd (Finset.mem_image.2 ⟨x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩) hT
  law_sum := by
    intro i t p c ℓ
    rw [Finset.sum_fiberwise_of_maps_to
      (fun x _ => Finset.mem_image_of_mem (𝔏.addr i t p c ℓ) (Finset.mem_univ x))]
    exact 𝔏.law_sum i t p c ℓ

/-- Matrices of a labelled reading: indexed by the time, the incoming dart, the raw letter, the
drawn labels and the joint report of the address lists. -/
abbrev LabeledMats (𝔏 : LabeledTable V d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  ℕ → Option V → V → Letter d → (Fin 𝔏.k → 𝔏.Lab) → (Fin 𝔏.k → TrialReport V d) → E →L[ℝ] E

/-- One step of a labelled reading: the draw average over the independent labels of the matrix at
the labels and the report of their address lists (the identity on dead histories). -/
noncomputable def labeledStep (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : LabeledMats 𝔏 E) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) : E →L[ℝ] E :=
  match P.run w with
  | some st =>
    ∑ x : Fin 𝔏.k → 𝔏.Lab, (∏ i, (𝔏.law i t st.pred st.cur ℓ (x i) : ℝ)) •
      M t st.pred st.cur ℓ x (P.report w (fun i => 𝔏.addr i t st.pred st.cur ℓ (x i)))
  | none => ContinuousLinearMap.id ℝ E

/-- The aggregate vector of a labelled reading along a history. -/
noncomputable def labeledAgg (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (M : LabeledMats 𝔏 E) :
    (t : ℕ) → Word d t → E
  | 0, _ => u
  | t + 1, w => labeledStep P 𝔏 M (Fin.tail w) (w 0) (labeledAgg P 𝔏 u M t (Fin.tail w))

/-- **(A2) of a pushforward** (design §2.3 R7, "(A2) is identical"): the pushforward satisfies (A2)
with `(a, J)` iff the labelled sum `∑_i ∑_x law(x) e^{a |addr x|} 1{v ∈ addr x} ≤ J u v` holds at
every departure. -/
theorem LabeledTable.A2_iff (𝔏 : LabeledTable V d) (a : ℝ) (J : V → V → ℝ) :
    𝔏.toPublic.A2 a J ↔ ∀ t p u ℓ v,
      ∑ i, ∑ x, (𝔏.law i t p u ℓ x : ℝ) * Real.exp (a * (𝔏.addr i t p u ℓ x).length) *
        (if v ∈ 𝔏.addr i t p u ℓ x then 1 else 0) ≤ J u v := by
  have key : ∀ t p u ℓ v i, ∑ T ∈ 𝔏.toPublic.supp i t p u ℓ,
      (𝔏.toPublic.law i t p u ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0) =
      ∑ x, (𝔏.law i t p u ℓ x : ℝ) * Real.exp (a * (𝔏.addr i t p u ℓ x).length) *
        (if v ∈ 𝔏.addr i t p u ℓ x then 1 else 0) := by
    intro t p u ℓ v i
    simp only [LabeledTable.toPublic, Rat.cast_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (𝔏.addr i t p u ℓ)) (g := 𝔏.addr i t p u ℓ)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  unfold PublicTable.A2
  simp_rw [key]
  rfl


/-! ### Helpers: conditional mixtures over labels -/

/-- The joint label weight at a departure. -/
noncomputable def labW (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (x : Fin 𝔏.k → 𝔏.Lab) : ℝ :=
  ∏ i, (𝔏.law i t p c ℓ (x i) : ℝ)

/-- The joint pushforward weight of address lists at a departure. -/
noncomputable def pushW (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) : ℝ :=
  ∏ i, (𝔏.toPublic.law i t p c ℓ (T i) : ℝ)

/-- The conditional weight of a label tuple given the address lists. -/
noncomputable def condW (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) (x : Fin 𝔏.k → 𝔏.Lab) : ℝ :=
  if (∀ i, 𝔏.addr i t p c ℓ (x i) = T i) then labW 𝔏 t p c ℓ x / pushW 𝔏 t p c ℓ T else 0

theorem labW_nonneg (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (x : Fin 𝔏.k → 𝔏.Lab) : 0 ≤ labW 𝔏 t p c ℓ x :=
  Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔏.law_nonneg i t p c ℓ (x i)

theorem pushW_nonneg (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) : 0 ≤ pushW 𝔏 t p c ℓ T :=
  Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔏.toPublic.law_nonneg i t p c ℓ (T i)

/-- `∑_x 1{addr ∘ x = T} w(x) = w_push(T)`. -/
theorem sum_labW_fiber (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) :
    ∑ x : Fin 𝔏.k → 𝔏.Lab, (if (∀ i, 𝔏.addr i t p c ℓ (x i) = T i) then labW 𝔏 t p c ℓ x else 0) =
      pushW 𝔏 t p c ℓ T := by
  classical
  have e : ∀ x : Fin 𝔏.k → 𝔏.Lab,
      (if (∀ i, 𝔏.addr i t p c ℓ (x i) = T i) then labW 𝔏 t p c ℓ x else 0) =
        ∏ i, (if 𝔏.addr i t p c ℓ (x i) = T i then (𝔏.law i t p c ℓ (x i) : ℝ) else 0) := by
    intro x
    by_cases hc : ∀ i, 𝔏.addr i t p c ℓ (x i) = T i
    · rw [if_pos hc, labW]
      exact (Finset.prod_congr rfl fun i _ => if_pos (hc i)).symm
    · rw [if_neg hc]
      obtain ⟨i, hi⟩ := not_forall.1 hc
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (fun i (y : 𝔏.Lab) =>
    (if 𝔏.addr i t p c ℓ y = T i then (𝔏.law i t p c ℓ y : ℝ) else 0))]
  unfold pushW
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [LabeledTable.toPublic, Rat.cast_sum]
  rw [Finset.sum_filter]

theorem condW_nonneg (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) (x : Fin 𝔏.k → 𝔏.Lab) : 0 ≤ condW 𝔏 t p c ℓ T x := by
  unfold condW
  split_ifs
  · exact div_nonneg (labW_nonneg _ _ _ _ _ _) (pushW_nonneg _ _ _ _ _ _)
  · exact le_rfl

theorem sum_condW_le (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : Fin 𝔏.k → List V) : ∑ x, condW 𝔏 t p c ℓ T x ≤ 1 := by
  have e : ∑ x, condW 𝔏 t p c ℓ T x = (∑ x : Fin 𝔏.k → 𝔏.Lab,
      (if (∀ i, 𝔏.addr i t p c ℓ (x i) = T i) then labW 𝔏 t p c ℓ x else 0)) /
        pushW 𝔏 t p c ℓ T := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold condW
    split_ifs <;> simp
  rw [sum_labW_fiber] at e
  rw [e]
  exact div_self_le_one _

/-- The label weight in a fiber is at most the fiber mass. -/
theorem labW_le_pushW (𝔏 : LabeledTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (x : Fin 𝔏.k → 𝔏.Lab) :
    labW 𝔏 t p c ℓ x ≤ pushW 𝔏 t p c ℓ (fun i => 𝔏.addr i t p c ℓ (x i)) := by
  rw [← sum_labW_fiber]
  have := Finset.single_le_sum (f := fun y : Fin 𝔏.k → 𝔏.Lab =>
    if (∀ i, 𝔏.addr i t p c ℓ (y i) = 𝔏.addr i t p c ℓ (x i)) then labW 𝔏 t p c ℓ y else 0)
    (fun y _ => by split_ifs; exact labW_nonneg _ _ _ _ _ _; exact le_rfl) (Finset.mem_univ x)
  simpa using this

/-- **The conditional-mixture identity**: averaging the conditional label mixture over the
pushforward law gives the label average. -/
theorem sum_push_condW {X : Type*} [AddCommGroup X] [Module ℝ X] (𝔏 : LabeledTable V d) (t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) (G : (Fin 𝔏.k → 𝔏.Lab) → (Fin 𝔏.k → List V) → X) :
    ∑ T ∈ Fintype.piFinset (fun i : Fin 𝔏.k => 𝔏.toPublic.supp i t p c ℓ),
        pushW 𝔏 t p c ℓ T • ∑ x, condW 𝔏 t p c ℓ T x • G x T =
      ∑ x, labW 𝔏 t p c ℓ x • G x (fun i => 𝔏.addr i t p c ℓ (x i)) := by
  classical
  have e : ∀ T x, pushW 𝔏 t p c ℓ T • condW 𝔏 t p c ℓ T x • G x T =
      if (fun i => 𝔏.addr i t p c ℓ (x i)) = T then labW 𝔏 t p c ℓ x • G x T else 0 := by
    intro T x
    unfold condW
    by_cases h : (fun i => 𝔏.addr i t p c ℓ (x i)) = T
    · have h' : ∀ i, 𝔏.addr i t p c ℓ (x i) = T i := fun i => congrFun h i
      rw [if_pos h', if_pos h, smul_smul]
      congr 1
      by_cases hP : pushW 𝔏 t p c ℓ T = 0
      · have := labW_le_pushW 𝔏 t p c ℓ x
        rw [h, hP] at this
        have h0 := le_antisymm this (labW_nonneg _ _ _ _ _ _)
        rw [hP, h0]; simp
      · field_simp
    · have h' : ¬ ∀ i, 𝔏.addr i t p c ℓ (x i) = T i := fun h' => h (funext h')
      rw [if_neg h', if_neg h, zero_smul, smul_zero]
  simp_rw [Finset.smul_sum, e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  rw [if_pos]
  rw [Fintype.mem_piFinset]
  intro i
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem report_map_fst (P : DirectedProblem V d) {k t : ℕ} (w : Word d t) (T : Fin k → List V)
    (i : Fin k) : (P.report w T i).map Prod.fst = T i := by
  unfold DirectedProblem.report
  induction T i with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

/-- The pushforward matrices: conditional averages of the labelled matrices. -/
noncomputable def condMats (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : LabeledMats 𝔏 E) : TableMats V d 𝔏.toPublic.k E :=
  fun t p c ℓ o => ∑ x, condW 𝔏 t p c ℓ (fun i => (o i).map Prod.fst) x • M t p c ℓ x o

theorem norm_sum_condW_le (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : Fin 𝔏.k → List V)
    (N : (Fin 𝔏.k → 𝔏.Lab) → E →L[ℝ] E) (hN : ∀ x, ‖N x‖ ≤ 1) :
    ‖∑ x, condW 𝔏 t p c ℓ T x • N x‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_condW_le 𝔏 t p c ℓ T)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (condW_nonneg _ _ _ _ _ _ _)]
  exact mul_le_of_le_one_right (condW_nonneg _ _ _ _ _ _ _) (hN x)

theorem tableStep_condMats (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : LabeledMats 𝔏 E) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) : tableStep P 𝔏.toPublic (condMats 𝔏 M) w ℓ = labeledStep P 𝔏 M w ℓ := by
  rcases h : P.run w with _ | st
  · simp only [tableStep, labeledStep, h]
  · simp only [tableStep, labeledStep, h]
    have e : ∀ T : Fin 𝔏.k → List V, condMats 𝔏 M t st.pred st.cur ℓ (P.report w T) =
        ∑ x, condW 𝔏 t st.pred st.cur ℓ T x • M t st.pred st.cur ℓ x (P.report w T) := by
      intro T
      have hT : (fun i => (P.report w T i).map Prod.fst) = T :=
        funext fun i => report_map_fst P w T i
      exact congrArg (fun F => ∑ x, condW 𝔏 t st.pred st.cur ℓ F x •
        M t st.pred st.cur ℓ x (P.report w T)) hT
    refine (Finset.sum_congr rfl fun T _ => ?_).trans
      (sum_push_condW 𝔏 t st.pred st.cur ℓ (fun x T => M t st.pred st.cur ℓ x (P.report w T)))
    exact congrArg₂ (· • ·) rfl (e T)

theorem tableAgg_condMats (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (M : LabeledMats 𝔏 E) :
    ∀ (t : ℕ) (w : Word d t), tableAgg P 𝔏.toPublic u (condMats 𝔏 M) t w = labeledAgg P 𝔏 u M t w
  | 0, _ => rfl
  | t + 1, w => by
    rw [tableAgg, labeledAgg, tableStep_condMats, tableAgg_condMats P 𝔏 u M t]

/-- **Labelled readings are readings of the pushforward** (`proof/packets.md:15`, "take the
conditional mixture for the string given the list. The matrices can use this mixture, or separate
the trial outcomes by public labels"; design §2.3 R7): a contraction product with unit endpoints
whose matrices also see the drawn labels, averaged over the independent label draws, is an
`IsTableReading` of `𝔏.toPublic`. -/
theorem isTableReading_of_labeled (P : DirectedProblem V d) (𝔏 : LabeledTable V d) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (M : LabeledMats 𝔏 E)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hM : ∀ t p c ℓ x o, ‖M t p c ℓ x o‖ ≤ 1) :
    IsTableReading P 𝔏.toPublic (fun t w => ⟪v, labeledAgg P 𝔏 u M t w⟫) := by
  refine ⟨E, inferInstance, inferInstance, u, v, condMats 𝔏 M, hu, hv, fun t p c ℓ o => ?_,
    fun t w => ?_⟩
  · exact norm_sum_condW_le 𝔏 t p c ℓ _ _ fun x => hM t p c ℓ x o
  · rw [tableAgg_condMats]

/-- Matrices of a labelled reading **on a base table followed by a labelled table**: indexed by the
time, the incoming dart, the raw letter, the drawn labels of `𝔏` and the joint report of all
`𝔗₀.k + 𝔏.k` trials (the base trials first). -/
abbrev LabeledAppendMats (𝔗₀ : PublicTable V d) (𝔏 : LabeledTable V d) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ℕ → Option V → V → Letter d → (Fin 𝔏.k → 𝔏.Lab) → (Fin (𝔗₀.k + 𝔏.k) → TrialReport V d) →
    E →L[ℝ] E

/-- One step of a labelled reading on `𝔗₀` followed by `𝔏`: the draw average over the independent
tuples of `𝔗₀` and labels of `𝔏` of the matrix at the labels and the joint report (the identity on
dead histories). -/
noncomputable def labeledAppendStep (P : DirectedProblem V d) (𝔗₀ : PublicTable V d)
    (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : LabeledAppendMats 𝔗₀ 𝔏 E) {t : ℕ} (w : Word d t) (ℓ : Letter d) : E →L[ℝ] E :=
  match P.run w with
  | some st =>
    ∑ T ∈ Fintype.piFinset (fun i => 𝔗₀.supp i t st.pred st.cur ℓ), ∑ x : Fin 𝔏.k → 𝔏.Lab,
      ((∏ i, (𝔗₀.law i t st.pred st.cur ℓ (T i) : ℝ)) *
          ∏ i, (𝔏.law i t st.pred st.cur ℓ (x i) : ℝ)) •
        M t st.pred st.cur ℓ x
          (P.report w (Fin.append T (fun i => 𝔏.addr i t st.pred st.cur ℓ (x i))))
  | none => ContinuousLinearMap.id ℝ E

/-- The aggregate vector of a labelled reading on `𝔗₀` followed by `𝔏`. -/
noncomputable def labeledAppendAgg (P : DirectedProblem V d) (𝔗₀ : PublicTable V d)
    (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
    (M : LabeledAppendMats 𝔗₀ 𝔏 E) : (t : ℕ) → Word d t → E
  | 0, _ => u
  | t + 1, w => labeledAppendStep P 𝔗₀ 𝔏 M (Fin.tail w) (w 0)
      (labeledAppendAgg P 𝔗₀ 𝔏 u M t (Fin.tail w))


/-- The pushforward matrices on a base table followed by a labelled table. -/
noncomputable def condMatsApp (𝔗₀ : PublicTable V d) (𝔏 : LabeledTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : LabeledAppendMats 𝔗₀ 𝔏 E) :
    TableMats V d (𝔗₀.append 𝔏.toPublic).k E :=
  fun t p c ℓ o => ∑ x, condW 𝔏 t p c ℓ (fun j => (o (Fin.natAdd 𝔗₀.k j)).map Prod.fst) x •
    M t p c ℓ x o

theorem tableStep_condMatsApp (P : DirectedProblem V d) (𝔗₀ : PublicTable V d)
    (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : LabeledAppendMats 𝔗₀ 𝔏 E) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    tableStep P (𝔗₀.append 𝔏.toPublic) (condMatsApp 𝔗₀ 𝔏 M) w ℓ =
      labeledAppendStep P 𝔗₀ 𝔏 M w ℓ := by
  rcases h : P.run w with _ | st
  · simp only [tableStep, labeledAppendStep, h]
  · simp only [tableStep, labeledAppendStep, h]
    rw [PublicTable.append_supp_eval]
    refine (sum_piFinset_append (m := 𝔗₀.k) (n := 𝔏.toPublic.k) _ _ (fun T =>
      (∏ i : Fin (𝔗₀.append 𝔏.toPublic).k,
        ((𝔗₀.append 𝔏.toPublic).law i t st.pred st.cur ℓ (T i) : ℝ)) •
        condMatsApp 𝔗₀ 𝔏 M t st.pred st.cur ℓ (P.report w T))).trans ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [PublicTable.prod_law_append]
    have e : ∀ B : Fin 𝔏.k → List V,
        condMatsApp 𝔗₀ 𝔏 M t st.pred st.cur ℓ (P.report w (Fin.append A B)) =
          ∑ x, condW 𝔏 t st.pred st.cur ℓ B x •
            M t st.pred st.cur ℓ x (P.report w (Fin.append A B)) := by
      intro B
      have hB : (fun j => (P.report w (Fin.append A B) (Fin.natAdd 𝔗₀.k j)).map Prod.fst) = B :=
        funext fun j => by rw [report_map_fst, Fin.append_right]
      exact congrArg (fun F => ∑ x, condW 𝔏 t st.pred st.cur ℓ F x •
        M t st.pred st.cur ℓ x (P.report w (Fin.append A B))) hB
    calc _ = (∏ i, (𝔗₀.law i t st.pred st.cur ℓ (A i) : ℝ)) •
          ∑ B ∈ Fintype.piFinset (fun j : Fin 𝔏.k => 𝔏.toPublic.supp j t st.pred st.cur ℓ),
            pushW 𝔏 t st.pred st.cur ℓ B • ∑ x, condW 𝔏 t st.pred st.cur ℓ B x •
              M t st.pred st.cur ℓ x (P.report w (Fin.append A B)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [mul_smul]
          exact congrArg (HSMul.hSMul (∏ i, (𝔗₀.law i t st.pred st.cur ℓ (A i) : ℝ)))
            (congrArg₂ (· • ·) rfl (e B))
      _ = (∏ i, (𝔗₀.law i t st.pred st.cur ℓ (A i) : ℝ)) •
          ∑ x, labW 𝔏 t st.pred st.cur ℓ x • M t st.pred st.cur ℓ x
            (P.report w (Fin.append A (fun i => 𝔏.addr i t st.pred st.cur ℓ (x i)))) := by
          rw [sum_push_condW 𝔏 t st.pred st.cur ℓ
            (fun x B => M t st.pred st.cur ℓ x (P.report w (Fin.append A B)))]
      _ = _ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_smul]
          rfl

theorem tableAgg_condMatsApp (P : DirectedProblem V d) (𝔗₀ : PublicTable V d)
    (𝔏 : LabeledTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
    (M : LabeledAppendMats 𝔗₀ 𝔏 E) :
    ∀ (t : ℕ) (w : Word d t), tableAgg P (𝔗₀.append 𝔏.toPublic) u (condMatsApp 𝔗₀ 𝔏 M) t w =
      labeledAppendAgg P 𝔗₀ 𝔏 u M t w
  | 0, _ => rfl
  | t + 1, w => by
    rw [tableAgg, labeledAppendAgg, tableStep_condMatsApp, tableAgg_condMatsApp P 𝔗₀ 𝔏 u M t]

/-- **Labelled readings on an appended table** (`proof/packets.md:15`, "Read their tuples
jointly"; the joint product of (R24); design §2.3 R7, statement review 2026-12-22): a contraction
product with unit endpoints whose matrices see the drawn labels of `𝔏` and the joint report of the
trials of a base table `𝔗₀` and of `𝔏`, averaged over all independent draws, is an
`IsTableReading` of `𝔗₀.append 𝔏.toPublic`.  (`isTableReading_of_labeled` is the case without a
base table.) -/
theorem isTableReading_of_labeled_append (P : DirectedProblem V d) (𝔗₀ : PublicTable V d)
    (𝔏 : LabeledTable V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (M : LabeledAppendMats 𝔗₀ 𝔏 E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hM : ∀ t p c ℓ x o, ‖M t p c ℓ x o‖ ≤ 1) :
    IsTableReading P (𝔗₀.append 𝔏.toPublic) (fun t w => ⟪v, labeledAppendAgg P 𝔗₀ 𝔏 u M t w⟫) := by
  refine ⟨E, inferInstance, inferInstance, u, v, condMatsApp 𝔗₀ 𝔏 M, hu, hv,
    fun t p c ℓ o => ?_, fun t w => ?_⟩
  · exact norm_sum_condW_le 𝔏 t p c ℓ _ _ fun x => hM t p c ℓ x o
  · rw [tableAgg_condMatsApp]

end Labeled

/-! ## Port strings and their decoding -/

section Decode

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The `j`-th `G[S]`-neighbour of `x` in the fixed order `Finset.toList` of its neighbourhood. -/
noncomputable def portNbr (P : DirectedProblem V d) (x : V) (j : ℕ) : Option V :=
  (P.GS.neighborFinset x).toList[j]?

/-- Walk a port string from the current vertex `x`, with issuing site `u`: a letter `j ≤ d` moves
to `portNbr x j` and records it (staying put, recording nothing, if there is no such port); the
letter `d + 1` is a separator returning to `u`. -/
noncomputable def decodeFrom (P : DirectedProblem V d) (u : V) : V → List (Fin (d + 2)) → List V
  | _, [] => []
  | x, j :: σ =>
    if (j : ℕ) = d + 1 then decodeFrom P u u σ
    else
      match portNbr P x j with
      | some y => y :: decodeFrom P u y σ
      | none => decodeFrom P u x σ

/-- **Decoding a port string** issued at `u` (`proof/packets.md:7, 31`): `u` followed by every
vertex visited by the walk of the string in `G[S]`. -/
noncomputable def decode (P : DirectedProblem V d) (u : V) (σ : List (Fin (d + 2))) : List V :=
  u :: decodeFrom P u u σ

/-- A decoded string of length `q` has at most `q + 1` addresses (`packets.md:7`, "at most `Cq`
labels"). -/
theorem decode_length_le (P : DirectedProblem V d) (u : V) (σ : List (Fin (d + 2))) :
    (decode P u σ).length ≤ σ.length + 1 := by
  have h : ∀ (σ : List (Fin (d + 2))) (x : V), (decodeFrom P u x σ).length ≤ σ.length := by
    intro σ
    induction σ with
    | nil => intro x; simp [decodeFrom]
    | cons j σ ih =>
      intro x
      simp only [decodeFrom, List.length_cons]
      split_ifs
      · exact (ih u).trans (Nat.le_succ _)
      · cases portNbr P x j with
        | none => exact (ih x).trans (Nat.le_succ _)
        | some y => simpa using ih y
  simpa [decode] using h σ u

/-- Every decoded address lies within `G[S]`-distance `|σ|` of the issuing site (`packets.md:7`,
"at distance at most `Cq` from this site"). -/
theorem decode_mem_gsBall (P : DirectedProblem V d) (u : V) (σ : List (Fin (d + 2))) {v : V}
    (hv : v ∈ decode P u σ) : v ∈ P.gsBall σ.length u := by
  have hmono : ∀ r (x : V), x ∈ P.gsBall r u → x ∈ P.gsBall (r + 1) u := by
    intro r x hx
    obtain ⟨p, hp⟩ := (P.mem_gsBall_iff r u x).1 hx
    exact (P.mem_gsBall_iff (r + 1) u x).2 ⟨p, by omega⟩
  have hnbr : ∀ r (x y : V) (j : ℕ), x ∈ P.gsBall r u → portNbr P x j = some y →
      y ∈ P.gsBall (r + 1) u := by
    intro r x y j hx hy
    obtain ⟨p, hp⟩ := (P.mem_gsBall_iff r u x).1 hx
    have hadj : P.GS.Adj x y := by
      have := List.mem_of_getElem? hy
      rw [Finset.mem_toList, SimpleGraph.mem_neighborFinset] at this
      exact this
    exact (P.mem_gsBall_iff (r + 1) u y).2 ⟨p.concat hadj, by simp; omega⟩
  have h : ∀ (σ : List (Fin (d + 2))) (x : V) (r : ℕ), x ∈ P.gsBall r u →
      ∀ v ∈ decodeFrom P u x σ, v ∈ P.gsBall (r + σ.length) u := by
    intro σ
    induction σ with
    | nil => intro x r _ v hv; simp [decodeFrom] at hv
    | cons j σ ih =>
      intro x r hx v hv
      simp only [decodeFrom] at hv
      split_ifs at hv
      · have := ih u (r + 1) (hmono r u ((P.mem_gsBall_iff r u u).2 ⟨SimpleGraph.Walk.nil,
          by simp⟩)) v hv
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · cases hj : portNbr P x j with
        | none =>
          rw [hj] at hv
          have := ih x (r + 1) (hmono r x hx) v hv
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
        | some y =>
          rw [hj] at hv
          rcases List.mem_cons.1 hv with rfl | hv
          · have := hnbr r x v j hx hj
            have h2 : r + 1 ≤ r + (j :: σ).length := by simp
            obtain ⟨p, hp⟩ := (P.mem_gsBall_iff (r + 1) u v).1 this
            exact (P.mem_gsBall_iff _ u v).2 ⟨p, hp.trans h2⟩
          · have := ih y (r + 1) (hnbr r x y j hx hj) v hv
            simpa [Nat.add_assoc, Nat.add_comm 1] using this
  simp only [decode, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact P.mem_gsBall_self _ _
  · simpa using h σ u 0 (P.mem_gsBall_self 0 u) v hv

/-- **Universality of the port strings** (`packets.md:31`, "The request tables can always use all
strings"): the vertex list of every `G[S]`-walk from `u` is the decoding of a string of the walk's
length. -/
theorem decode_walk (P : DirectedProblem V d) {u v : V} (p : P.GS.Walk u v) :
    ∃ σ : List (Fin (d + 2)), σ.length = p.length ∧ decode P u σ = p.support := by
  have h : ∀ (x : V) (q : P.GS.Walk x v), ∃ σ : List (Fin (d + 2)), σ.length = q.length ∧
      decodeFrom P u x σ = q.support.tail := by
    clear p
    intro x q
    induction q with
    | nil => exact ⟨[], rfl, by simp [decodeFrom]⟩
    | @cons x y w hxy q ih =>
      obtain ⟨σ, hσl, hσ⟩ := ih
      have hy : y ∈ (P.GS.neighborFinset x).toList := by
        rw [Finset.mem_toList, SimpleGraph.mem_neighborFinset]; exact hxy
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
      have hnlt : n < (P.GS.neighborFinset x).toList.length :=
        (List.getElem?_eq_some_iff.1 hn).1
      have hdeg : (P.GS.neighborFinset x).toList.length ≤ d + 1 := by
        rw [Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
        exact P.GS_degree_le x
      refine ⟨⟨n, by omega⟩ :: σ, by simp [hσl], ?_⟩
      have hp : portNbr P x ((⟨n, by omega⟩ : Fin (d + 2)) : ℕ) = some y := hn
      simp only [decodeFrom]
      split_ifs with hsep
      · exact absurd hsep (by intro h; change n = d + 1 at h; omega)
      · rw [hp]
        show y :: decodeFrom P u y σ = _
        rw [hσ]
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact (SimpleGraph.Walk.cons_tail_support q)
  obtain ⟨σ, hσl, hσ⟩ := h u p
  exact ⟨σ, hσl, by rw [decode, hσ, SimpleGraph.Walk.cons_tail_support]⟩

end Decode

/-! ## The universal request table -/

/-- Labels of the request table: strings over `Fin (d + 2)` of length `q ≤ Q`. -/
abbrev ReqLab (Q d : ℕ) := Σ q : Fin (Q + 1), (Fin q → Fin (d + 2))

/-- Total mass of the nonempty strings, `∑_{1 ≤ q ≤ Q} (d+2)^q / B^q`. -/
def reqMass (d B Q : ℕ) : ℚ :=
  ∑ q ∈ Finset.range Q, ((d : ℚ) + 2) ^ (q + 1) / (B : ℚ) ^ (q + 1)

/-- The label law: `B^{-q}` on each string of length `1 ≤ q ≤ Q`, the rest on the empty string;
the point mass on the empty string if the total mass exceeds one (guard). -/
def reqLabLaw (d B Q : ℕ) (x : ReqLab Q d) : ℚ :=
  if reqMass d B Q ≤ 1 then
    (if (x.1 : ℕ) = 0 then 1 - reqMass d B Q else 1 / (B : ℚ) ^ (x.1 : ℕ))
  else (if (x.1 : ℕ) = 0 then 1 else 0)

theorem reqLabLaw_nonneg (d B Q : ℕ) (x : ReqLab Q d) : 0 ≤ reqLabLaw d B Q x := by
  unfold reqLabLaw
  split_ifs with hg h0 h1
  · linarith
  · positivity
  · exact zero_le_one
  · exact le_rfl

theorem reqLabLaw_sum (d B Q : ℕ) : ∑ x : ReqLab Q d, reqLabLaw d B Q x = 1 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  have hz : ((0 : Fin (Q + 1)) : ℕ) = 0 := rfl
  by_cases hg : reqMass d B Q ≤ 1
  · simp only [reqLabLaw, hg, if_true, hz, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Fin.val_succ, pow_zero, Nat.cast_one,
      one_mul, Nat.add_one_ne_zero, if_false]
    have hsum : ∑ x : Fin Q, (((d + 2) ^ ((x : ℕ) + 1) : ℕ) : ℚ) * (1 / (B : ℚ) ^ ((x : ℕ) + 1)) =
        reqMass d B Q := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (((d + 2) ^ (i + 1) : ℕ) : ℚ) *
        (1 / (B : ℚ) ^ (i + 1))) Q]
      unfold reqMass
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hsum]
    ring
  · simp only [reqLabLaw, hg, if_false, hz, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Fin.val_succ, Nat.add_one_ne_zero,
      mul_zero, add_zero]
    simp

section ReqTable

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The universal request table as a labelled table (`proof/packets.md:15, 31`): one trial; the
string `σ` of length `1 ≤ q ≤ Q` has mass `B^{-q}` and queries `decode P u σ` at a departure from
`u` (any time, incoming dart and raw letter); the empty string queries nothing. -/
noncomputable def reqLabeled (P : DirectedProblem V d) (B Q : ℕ) : LabeledTable V d where
  k := 1
  Lab := ReqLab Q d
  law := fun _ _ _ _ _ x => reqLabLaw d B Q x
  addr := fun _ _ _ u _ x => if (x.1 : ℕ) = 0 then [] else decode P u (List.ofFn x.2)
  law_nonneg := fun _ _ _ _ _ x => reqLabLaw_nonneg d B Q x
  law_sum := fun _ _ _ _ _ => reqLabLaw_sum d B Q

/-- **The universal request table** (`proof/packets.md:15`; design §2.4 T3): the pushforward of
`reqLabeled` to a public table. -/
noncomputable def reqTable (P : DirectedProblem V d) (B Q : ℕ) : PublicTable V d :=
  (reqLabeled P B Q).toPublic

/-- The (A2) majorant of the request table (`proof/packets.md:15–19`):
`J_{uv} = ∑_{1 ≤ q ≤ Q} e^{a(q+1)} ((d+2)/B)^q 1{v ∈ B_q(u)}`. -/
noncomputable def reqJ (P : DirectedProblem V d) (B Q : ℕ) (a : ℝ) (u v : V) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q *
    (if v ∈ P.gsBall q u then 1 else 0)

/-- The row/column bound of `reqJ`: `e^a x / (1 − x)` with `x = (d+2)² e^a / B`. -/
noncomputable def Creq (d B : ℕ) (a : ℝ) : ℝ :=
  Real.exp a * ((((d : ℝ) + 2) ^ 2 * Real.exp a / B) / (1 - ((d : ℝ) + 2) ^ 2 * Real.exp a / B))

/-- **The request mass condition** (`proof/packets.md:15`, "The law is rational with `B` an
integer"): for `B ≥ 2(d+2)` the nonempty strings have total mass at most one, so the guard of
`reqLabLaw` holds and every string of length `1 ≤ q ≤ Q` has mass exactly `B^{-q}`. -/
theorem reqMass_le_one {B : ℕ} (hB : 2 * (d + 2) ≤ B) (Q : ℕ) : reqMass d B Q ≤ 1 := by
  have hBpos : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have hr : ((d : ℚ) + 2) / B ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hBpos (by norm_num)]
    have : (2 * ((d : ℚ) + 2)) ≤ B := by exact_mod_cast hB
    linarith
  have hr0 : 0 ≤ ((d : ℚ) + 2) / B := by positivity
  have hgeo : ∀ Q : ℕ, ∑ q ∈ Finset.range Q, ((1 : ℚ) / 2) ^ (q + 1) = 1 - (1 / 2) ^ Q := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih => rw [Finset.sum_range_succ, ih]; ring
  calc reqMass d B Q = ∑ q ∈ Finset.range Q, (((d : ℚ) + 2) / B) ^ (q + 1) := by
        unfold reqMass; simp_rw [div_pow]
    _ ≤ ∑ q ∈ Finset.range Q, ((1 : ℚ) / 2) ^ (q + 1) :=
        Finset.sum_le_sum fun q _ => pow_le_pow_left₀ hr0 hr _
    _ = 1 - (1 / 2) ^ Q := hgeo Q
    _ ≤ 1 := by have : (0 : ℚ) ≤ (1 / 2) ^ Q := by positivity
                linarith

/-- **Exact request masses** (`proof/packets.md:15`, "with probability `B^{-q}` for each such
set"; the readout cancels `B^{-q}` exactly per drawn string): for `B ≥ 2(d+2)` every string of
length `1 ≤ q ≤ Q` has label mass exactly `B^{-q}`. -/
theorem reqLabLaw_eq {B : ℕ} (hB : 2 * (d + 2) ≤ B) (Q : ℕ) (x : ReqLab Q d) (hx : 1 ≤ (x.1 : ℕ)) :
    reqLabLaw d B Q x = 1 / (B : ℚ) ^ (x.1 : ℕ) := by
  unfold reqLabLaw
  rw [if_pos (reqMass_le_one hB Q), if_neg (by omega)]


/-! ### Helpers for the request-table resources -/

/-- `q · D` is an integer. -/
def IsIntMul (q : ℚ) (D : ℕ) : Prop := ∃ n : ℤ, q * D = n

theorem IsIntMul.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, IsIntMul (f i) D) : IsIntMul (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨n + m, by rw [Finset.sum_insert ha, add_mul, hn, hm]; push_cast; ring⟩

theorem bits_of_isIntMul {q : ℚ} {D : ℕ} (hD : 0 < D) (h : IsIntMul q D) (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : q.num.natAbs ≤ D ∧ q.den ≤ D := by
  obtain ⟨n, hn⟩ := h
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : q = Rat.divInt n D := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hD.ne')]
    exact_mod_cast hn
  have hden : q.den ≤ D := by
    have := Rat.den_dvd n D
    rw [← hq] at this
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
  refine ⟨?_, hden⟩
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.2 h0
  have hle : (q.num : ℚ) ≤ q.den := by
    rw [← Rat.mul_den_eq_num]
    calc q * q.den ≤ 1 * q.den := by gcongr
      _ = q.den := one_mul _
  have : q.num ≤ q.den := by exact_mod_cast hle
  omega

/-- The bit denominator of the request law: `B^Q` (or `1` if `B = 0`). -/
def reqDen (B Q : ℕ) : ℕ := if B = 0 then 1 else B ^ Q

theorem reqDen_pos (B Q : ℕ) : 0 < reqDen B Q := by
  unfold reqDen; split_ifs with h
  · exact one_pos
  · exact pow_pos (Nat.pos_of_ne_zero h) Q

theorem reqDen_le (B Q : ℕ) : reqDen B Q ≤ 2 ^ ((Q + 1) * (Nat.log2 B + 1)) := by
  unfold reqDen; split_ifs with h
  · exact Nat.one_le_two_pow
  · calc B ^ Q ≤ (2 ^ (Nat.log2 B + 1)) ^ Q := Nat.pow_le_pow_left Nat.lt_log2_self.le Q
      _ = 2 ^ ((Nat.log2 B + 1) * Q) := by rw [← pow_mul]
      _ ≤ 2 ^ ((Q + 1) * (Nat.log2 B + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem reqLabLaw_isIntMul (d B Q : ℕ) (x : ReqLab Q d) : IsIntMul (reqLabLaw d B Q x) (reqDen B Q) := by
  by_cases hB : B = 0
  · subst hB
    have hm : reqMass d 0 Q = 0 := by
      unfold reqMass
      exact Finset.sum_eq_zero fun q _ => by simp
    unfold reqLabLaw
    rw [hm, if_pos zero_le_one]
    by_cases hx : (x.1 : ℕ) = 0
    · exact ⟨1, by simp [hx, reqDen]⟩
    · exact ⟨0, by simp [hx, reqDen, zero_pow hx]⟩
  · have hD : reqDen B Q = B ^ Q := by simp [reqDen, hB]
    rw [hD]
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    unfold reqLabLaw
    split_ifs with hg hx
    · -- empty string: `(1 - reqMass) B^Q`
      refine ⟨(B : ℤ) ^ Q - ∑ q ∈ Finset.range Q, ((d : ℤ) + 2) ^ (q + 1) * (B : ℤ) ^ (Q - (q + 1)), ?_⟩
      push_cast
      unfold reqMass
      rw [sub_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqQ : q + 1 ≤ Q := Finset.mem_range.1 hq
      have hp : (B : ℚ) ^ Q = (B : ℚ) ^ (q + 1) * (B : ℚ) ^ (Q - (q + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]
      field_simp
    · refine ⟨(B : ℤ) ^ (Q - (x.1 : ℕ)), ?_⟩
      have hxQ : (x.1 : ℕ) ≤ Q := Nat.lt_succ_iff.1 x.1.isLt
      push_cast
      have hp : (B : ℚ) ^ Q = (B : ℚ) ^ (x.1 : ℕ) * (B : ℚ) ^ (Q - (x.1 : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]
      field_simp
    · exact ⟨B ^ Q, by push_cast; ring⟩
    · exact ⟨0, by simp⟩

/-- **Resources of the request table** (`proof/packets.md:15`, "There are at most `C₁^q`
possibilities … The law is rational with `B` an integer"; design §2.4 T3): one trial, tuples of
length at most `Q + 1`, at most `(d+2)^{Q+1}` tuples per support, law entries of at most
`(Q+1)(⌊log₂ B⌋ + 1)` bits. -/
theorem reqTable_res (P : DirectedProblem V d) (B Q : ℕ) :
    (reqTable P B Q).k = 1 ∧ (reqTable P B Q).TupleLenLE (Q + 1) ∧
      (reqTable P B Q).SuppCardLE ((d + 2) ^ (Q + 1)) ∧
      (reqTable P B Q).LawBitsLE ((Q + 1) * (Nat.log2 B + 1)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i t p c ℓ T hT
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hT
    change (if (x.1 : ℕ) = 0 then [] else decode P c (List.ofFn x.2)).length ≤ Q + 1
    split_ifs
    · simp
    · have := decode_length_le P c (List.ofFn x.2)
      rw [List.length_ofFn] at this
      have := x.1.isLt
      omega
  · intro i t p c ℓ
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ]
    change Fintype.card (ReqLab Q d) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun q => (d + 2) ^ q) (Q + 1)]
    have : ∀ m : ℕ, ∑ q ∈ Finset.range m, (d + 2) ^ q ≤ (d + 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have := Nat.mul_le_mul_left ((d + 2) ^ m) (show 2 ≤ d + 2 by omega)
        omega
    exact this (Q + 1)
  · intro i t p c ℓ T
    have hlaw : (reqTable P B Q).law i t p c ℓ T =
        ∑ x ∈ Finset.univ.filter (fun x : ReqLab Q d =>
          (if (x.1 : ℕ) = 0 then [] else decode P c (List.ofFn x.2)) = T), reqLabLaw d B Q x := rfl
    have hint : IsIntMul ((reqTable P B Q).law i t p c ℓ T) (reqDen B Q) := by
      rw [hlaw]
      exact IsIntMul.sum _ _ _ fun x _ => reqLabLaw_isIntMul d B Q x
    have h0 : 0 ≤ (reqTable P B Q).law i t p c ℓ T := (reqTable P B Q).law_nonneg i t p c ℓ T
    have h1 : (reqTable P B Q).law i t p c ℓ T ≤ 1 := by
      rw [hlaw, ← reqLabLaw_sum d B Q]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => reqLabLaw_nonneg d B Q x
    obtain ⟨hn, hd⟩ := bits_of_isIntMul (reqDen_pos B Q) hint h0 h1
    exact ⟨hn.trans (reqDen_le B Q), hd.trans (reqDen_le B Q)⟩


/-- The per-length bound of a request label in the (A2) sum. -/
noncomputable def reqBound (P : DirectedProblem V d) (B : ℕ) (a : ℝ) (u v : V) (q : ℕ) : ℝ :=
  if q = 0 then 0 else (1 / (B : ℝ) ^ q) * Real.exp (a * ((q : ℝ) + 1)) *
    (if v ∈ P.gsBall q u then 1 else 0)

theorem sum_reqLab {Q : ℕ} (G : ℕ → ℝ) :
    ∑ y : ReqLab Q d, G (y.1 : ℕ) = ∑ q ∈ Finset.range (Q + 1), ((d : ℝ) + 2) ^ q * G q := by
  rw [Fintype.sum_sigma]
  have : ∀ q : Fin (Q + 1), ∑ _f : Fin q → Fin (d + 2), G (q : ℕ) = ((d : ℝ) + 2) ^ (q : ℕ) * G q := by
    intro q
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  simp_rw [this]
  exact Fin.sum_univ_eq_sum_range (fun q => ((d : ℝ) + 2) ^ q * G q) (Q + 1)

/-- **(A2) for the request table** (`proof/packets.md:15–19`, "Uniformly in the issuing letter the
expectation in (A2) is majorized by `∑_{q≥1} (C₁ e^{Ca}/B)^q 1{dist(u,v) ≤ Cq}`. Both row and
column sums are bounded for `B` large"; design §2.4 T3): for `a ≥ 0` and `(d+2)² e^a < B`, (A2)
holds with the majorant `reqJ`, of row and column sums at most `Creq d B a`. -/
theorem reqTable_A2 (P : DirectedProblem V d) (B Q : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hB : ((d : ℝ) + 2) ^ 2 * Real.exp a < B) :
    (reqTable P B Q).A2 a (reqJ P B Q a) ∧ RowColBounded (reqJ P B Q a) (Creq d B a) := by
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hBnat : 2 * (d + 2) ≤ B := by
    have h1 : ((d : ℝ) + 2) ^ 2 ≤ ((d : ℝ) + 2) ^ 2 * Real.exp a :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp ha)
    have h2 : 2 * ((d : ℝ) + 2) ≤ ((d : ℝ) + 2) ^ 2 := by nlinarith
    have : ((2 * (d + 2) : ℕ) : ℝ) < B := by push_cast; linarith
    exact_mod_cast this.le
  have hBpos : (0 : ℝ) < B := by
    have : (0 : ℝ) < ((d : ℝ) + 2) ^ 2 * Real.exp a := by positivity
    linarith
  set x : ℝ := ((d : ℝ) + 2) ^ 2 * Real.exp a / B with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hBpos]; exact hB
  -- the ball sum
  have hgeo : ∀ c : ℕ → ℕ, (∀ q, c q ≤ (d + 2) ^ q) → ∑ q ∈ Finset.Icc 1 Q,
      Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q * (c q : ℝ) ≤ Creq d B a := by
    intro c hc
    calc ∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q * (c q : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 Q, Real.exp a * x ^ q := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hcq : (c q : ℝ) ≤ ((d : ℝ) + 2) ^ q := by exact_mod_cast hc q
          calc Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q * (c q : ℝ)
              ≤ Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q * ((d : ℝ) + 2) ^ q := by
                gcongr
            _ = Real.exp a * x ^ q := by
                rw [hx, mul_add, mul_one, Real.exp_add, mul_comm a, Real.exp_nat_mul, div_pow,
                  div_pow, mul_pow, ← pow_mul]
                field_simp
                ring
      _ = Real.exp a * ∑ q ∈ Finset.Ico 1 (Q + 1), x ^ q := by
          rw [Finset.mul_sum, show Finset.Icc 1 Q = Finset.Ico 1 (Q + 1) by ext; simp]
      _ ≤ Real.exp a * (x ^ 1 / (1 - x)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one hx0 hx1
      _ = Creq d B a := by unfold Creq; rw [pow_one, hx]
  refine ⟨?_, ?_⟩
  · unfold reqTable
    rw [LabeledTable.A2_iff]
    intro t p u ℓ v
    change ∑ i : Fin 1, ∑ y : ReqLab Q d, (reqLabLaw d B Q y : ℝ) *
      Real.exp (a * ((if (y.1 : ℕ) = 0 then [] else decode P u (List.ofFn y.2)) : List V).length) *
      (if v ∈ (if (y.1 : ℕ) = 0 then [] else decode P u (List.ofFn y.2)) then 1 else 0) ≤ _
    rw [Fin.sum_univ_one]
    -- bound each label
    have hterm : ∀ y : ReqLab Q d, (reqLabLaw d B Q y : ℝ) *
        Real.exp (a * ((if (y.1 : ℕ) = 0 then [] else decode P u (List.ofFn y.2)) : List V).length) *
        (if v ∈ (if (y.1 : ℕ) = 0 then [] else decode P u (List.ofFn y.2)) then 1 else 0) ≤
        reqBound P B a u v (y.1 : ℕ) := by
      intro y
      unfold reqBound
      by_cases h0 : (y.1 : ℕ) = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0, reqLabLaw_eq hBnat Q y (by omega)]
        have hlen : ((decode P u (List.ofFn y.2)).length : ℝ) ≤ ((y.1 : ℕ) : ℝ) + 1 := by
          have := decode_length_le P u (List.ofFn y.2)
          rw [List.length_ofFn] at this
          exact_mod_cast this
        have hexp : Real.exp (a * (decode P u (List.ofFn y.2)).length) ≤
            Real.exp (a * (((y.1 : ℕ) : ℝ) + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlen ha)
        by_cases hv : v ∈ decode P u (List.ofFn y.2)
        · have hb : v ∈ P.gsBall (y.1 : ℕ) u := by
            have := decode_mem_gsBall P u (List.ofFn y.2) hv
            rwa [List.length_ofFn] at this
          rw [if_pos hv, if_pos hb]
          push_cast
          rw [mul_one, mul_one]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        · rw [if_neg hv, mul_zero]
          split_ifs <;> positivity
    refine (Finset.sum_le_sum fun y _ => hterm y).trans (le_of_eq ?_)
    rw [sum_reqLab (d := d) (reqBound P B a u v)]
    rw [show Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) by
        ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [reqBound, if_true, mul_zero, zero_add]
    unfold reqJ
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [if_neg (by have := (Finset.mem_Icc.1 hq).1; omega)]
    rw [div_pow]
    field_simp
  · refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
    · unfold reqJ
      exact Finset.sum_nonneg fun q _ => by positivity
    · unfold reqJ
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q *
          ∑ i : V, (if i ∈ P.gsBall q u then (1 : ℝ) else 0)) =
          ∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q *
            ((fun q => (P.gsBall q u).card) q : ℝ) by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_boole]
        simp]
      exact hgeo _ fun q => P.gsBall_card_le q u
    · unfold reqJ
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q *
          ∑ i : V, (if v ∈ P.gsBall q i then (1 : ℝ) else 0)) =
          ∑ q ∈ Finset.Icc 1 Q, Real.exp (a * ((q : ℝ) + 1)) * (((d : ℝ) + 2) / B) ^ q *
            ((fun q => (P.gsBall q v).card) q : ℝ) by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [P.mem_gsBall_comm q _ v]
        rw [Finset.sum_boole]
        simp]
      exact hgeo _ fun q => P.gsBall_card_le q v

end ReqTable

end CritFPTAS.AH
