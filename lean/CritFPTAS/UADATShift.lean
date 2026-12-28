import CritFPTAS.UADATLocal

/-!
# UA-DA-T, part 5: moving the final trial block to the preceding step (algorithm.md §3)

Source (verbatim), `proof/algorithm.md` §3: "The final trial block can be moved to the preceding
step, conditioning on the terminal dart and last raw letter, routing (A2) through a single adjacency
matrix and supplying the known last departure type there. … There are only boundedly many possible
child slots and orders for each arrival. Use a separate trial block for each such local alternative,
letting individual matrices ignore trials as needed."

To approximate `DAz` at level `t` one evaluates a level-`(t+1)` reading at the child
`ext w ℓ*(w)`.  Its last step (at time `t`, departure from `w` with letter `ℓ*(w)`) is moved into
the step at time `t - 1`: at the departure `(τ, p, c, ℓ)` the **shifted table** draws, for every
letter `λ` (a separate block per local alternative), the trials of `𝔗` at the departure
`(τ + 1, some c, u, λ)` from the slot target `u` of `(c, p, ℓ)` — the terminal dart is known at
time `τ` from the raw letter `ℓ`.  The composite matrix applies the original matrix at time `τ`,
then the original matrix at time `τ + 1` on the block `λ = ℓ*(child)` (decoded from the ball read,
`BallLocalW.next`), with the reports corrected at the vertex `c`, whose past type at the child is
the known departure type `(p, ℓ)`.  Departures from outside `S` or to a slot target outside `S`
draw the empty tuple; hence (A2) is routed through the adjacency matrix of `G[S]`
(`shiftTable_A2`, row/column sums `≤ |Letter d| (d + 1) CJ`).

* `nL`, `letterOf`, `shiftTarget`, `PublicTable.shiftTable` (with its law axioms).
* Resources: `shiftTable_k`, `shiftTable_TupleLenLE`, `shiftTable_SuppCardLE`,
  `shiftTable_LawBitsLE`, `shiftTable_A2`.
* The composite step (all PROVED): `sum_piFinset_marginal` (averaging out the trials a matrix
  ignores), `tableStep_congr_mats`, `report_append`, `tableStep_append_comp` (independent blocks),
  `tableStep_append_ballRead` (the ball read is a point mass), `fixEntry` / `report_fixEntry` (the
  known last departure type), `shiftJoint`, `shiftMats`, `IsTableReading.shift` (one reading).
* `InGaugeT.shift` **(SHIFT)** — PROVED (mixtures termwise; `t₀ = 0` is the constant case).
-/

namespace CritFPTAS

open Finset

/-- The number of raw letters `d!·d`. -/
abbrev nL (d : ℕ) : ℕ := Fintype.card (Letter d)

/-- A fixed enumeration of the raw letters. -/
noncomputable def letterOf (d : ℕ) : Fin (nL d) ≃ Letter d := (Fintype.equivFin (Letter d)).symm

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The slot target of the move `(c, p, ℓ)` when it and `c` lie in `S` (the arrival of the next
departure), `none` otherwise. -/
def shiftTarget (p : Option V) (c : V) (ℓ : Letter d) : Option V :=
  match P.slots c p (ℓ.1 ℓ.2) with
  | some u => if c ∈ P.S ∧ u ∈ P.S then some u else none
  | none => none

/-- A shifted departure goes to a `G[S]`-neighbour. -/
theorem shiftTarget_adj {p : Option V} {c u : V} {ℓ : Letter d} (h : P.shiftTarget p c ℓ = some u) :
    P.GS.Adj c u := by
  unfold shiftTarget at h
  rcases hs : P.slots c p (ℓ.1 ℓ.2) with _ | u'
  · rw [hs] at h; cases h
  · rw [hs] at h
    simp only at h
    split_ifs at h with hS
    · cases h
      exact ⟨(P.slot_adj _ _ _ _ hs).1, hS.1, hS.2⟩

end DirectedProblem

namespace PublicTable

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **The shifted table**: at the departure `(τ, p, c, ℓ)`, block `λ` (one per raw letter) draws the
trials of `𝔗` at the departure `(τ + 1, some c, u, λ)` of the slot target `u`; the empty tuple if
there is no target in `S`. -/
noncomputable def shiftTable (P : DirectedProblem V d) (𝔗 : PublicTable V d) : PublicTable V d where
  k := nL d * 𝔗.k
  supp i τ p c ℓ :=
    match P.shiftTarget p c ℓ with
    | some u => 𝔗.supp (finProdFinEquiv.symm i).2 (τ + 1) (some c) u
        (letterOf d (finProdFinEquiv.symm i).1)
    | none => {[]}
  law i τ p c ℓ T :=
    match P.shiftTarget p c ℓ with
    | some u => 𝔗.law (finProdFinEquiv.symm i).2 (τ + 1) (some c) u
        (letterOf d (finProdFinEquiv.symm i).1) T
    | none => if T = [] then 1 else 0
  law_nonneg := by
    intro i τ p c ℓ T
    split
    · exact 𝔗.law_nonneg _ _ _ _ _ _
    · split_ifs <;> norm_num
  law_supp := by
    intro i τ p c ℓ T hT
    split
    · rename_i u hu
      rw [hu] at hT
      exact 𝔗.law_supp _ _ _ _ _ _ hT
    · rename_i hu
      rw [hu] at hT
      simp only [Finset.mem_singleton] at hT
      simp [hT]
  law_sum := by
    intro i τ p c ℓ
    split
    · exact 𝔗.law_sum _ _ _ _ _
    · simp

variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)

@[simp] theorem shiftTable_k : (shiftTable P 𝔗).k = nL d * 𝔗.k := rfl

/-- Tuple lengths of the shifted table: those of `𝔗` (or the empty tuple). -/
theorem shiftTable_TupleLenLE {m : ℕ} (h : 𝔗.TupleLenLE m) : (shiftTable P 𝔗).TupleLenLE m := by
  intro i τ p c ℓ T hT
  simp only [shiftTable] at hT
  split at hT
  · exact h _ _ _ _ _ _ hT
  · simp only [Finset.mem_singleton] at hT
    simp [hT]

/-- Support sizes of the shifted table: those of `𝔗` (or `1`). -/
theorem shiftTable_SuppCardLE {N : ℕ} (h : 𝔗.SuppCardLE N) (hN : 1 ≤ N) :
    (shiftTable P 𝔗).SuppCardLE N := by
  intro i τ p c ℓ
  simp only [shiftTable]
  split
  · exact h _ _ _ _ _
  · simpa using hN

/-- Law bit sizes of the shifted table: those of `𝔗` (the point mass has entries `0, 1`). -/
theorem shiftTable_LawBitsLE {B : ℕ} (h : 𝔗.LawBitsLE B) : (shiftTable P 𝔗).LawBitsLE B := by
  intro i τ p c ℓ T
  simp only [shiftTable]
  split
  · exact h _ _ _ _ _ _
  · have h1 : (1 : ℕ) ≤ 2 ^ B := Nat.one_le_two_pow
    split_ifs <;> simp [h1]

/-- **(A2) for the shifted table, routed through the adjacency matrix of `G[S]`** (algorithm.md
§3): at a departure from `c` the blocks draw trials of `𝔗` at a departure from a `G[S]`-neighbour
`u` of `c`, one block per letter, so `J'(c, v) = |Letter d| Σ_{u ∼_{G[S]} c} J(u, v)` is a majorant,
with row and column sums at most `|Letter d| (d + 1) CJ` (`GS_degree_le`). -/
theorem shiftTable_A2 [Fintype V] {a CJ : ℝ} {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (h : 𝔗.A2 a J) :
    ∃ J' : V → V → ℝ, RowColBounded J' (nL d * (d + 1) * CJ) ∧ (shiftTable P 𝔗).A2 a J' := by
  classical
  obtain ⟨hJ0, hrow, hcol⟩ := hJ
  have hL0 : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
  have hdeg : ∀ c : V, ((P.GS.neighborFinset c).card : ℝ) ≤ d + 1 := fun c => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast P.GS_degree_le c
  refine ⟨fun c v => (nL d : ℝ) * ∑ u ∈ P.GS.neighborFinset c, J u v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c v
    exact mul_nonneg hL0 (Finset.sum_nonneg fun u _ => hJ0 u v)
  · intro c
    have hCJ : 0 ≤ CJ := le_trans (Finset.sum_nonneg fun v _ => hJ0 c v) (hrow c)
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc (nL d : ℝ) * ∑ u ∈ P.GS.neighborFinset c, ∑ v, J u v
        ≤ (nL d : ℝ) * ∑ _u ∈ P.GS.neighborFinset c, CJ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hrow u) hL0
      _ = (nL d : ℝ) * ((P.GS.neighborFinset c).card * CJ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (nL d : ℝ) * ((d + 1) * CJ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdeg c) hCJ) hL0
      _ = _ := by ring
  · intro v
    rw [← Finset.mul_sum]
    have hswap : ∑ c, ∑ u ∈ P.GS.neighborFinset c, J u v =
        ∑ u, ((P.GS.neighborFinset u).card : ℝ) * J u v := by
      have e1 : ∀ c, ∑ u ∈ P.GS.neighborFinset c, J u v =
          ∑ u, if P.GS.Adj c u then J u v else 0 := by
        intro c
        rw [← Finset.sum_filter]
        congr 1
        ext u
        simp
      rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfil : Finset.univ.filter (fun c => P.GS.Adj c u) = P.GS.neighborFinset u := by
        ext c
        simp [SimpleGraph.adj_comm]
      rw [hfil]
    rw [hswap]
    have hCJ' : ∀ u, ((P.GS.neighborFinset u).card : ℝ) * J u v ≤ (d + 1) * J u v :=
      fun u => mul_le_mul_of_nonneg_right (hdeg u) (hJ0 u v)
    calc (nL d : ℝ) * ∑ u, ((P.GS.neighborFinset u).card : ℝ) * J u v
        ≤ (nL d : ℝ) * ∑ u, ((d : ℝ) + 1) * J u v :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hCJ' u) hL0
      _ = (nL d : ℝ) * ((d + 1) * ∑ u, J u v) := by rw [← Finset.mul_sum]
      _ ≤ (nL d : ℝ) * ((d + 1) * CJ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcol v) (by positivity)) hL0
      _ = _ := by ring
  · intro τ p c ℓ v
    simp only [shiftTable]
    rcases hst : P.shiftTarget p c ℓ with _ | u
    · simp only
      have : ∀ i : Fin (nL d * 𝔗.k), ∑ T ∈ ({[]} : Finset (List V)),
          ((if T = [] then 1 else 0 : ℚ) : ℝ) * Real.exp (a * T.length) *
            (if v ∈ T then 1 else 0) = 0 := fun i => by simp
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const_zero]
      exact mul_nonneg hL0 (Finset.sum_nonneg fun u _ => hJ0 u v)
    · simp only
      have hadj := P.shiftTarget_adj hst
      set F : Fin (nL d) × Fin 𝔗.k → ℝ := fun x => ∑ T ∈ 𝔗.supp x.2 (τ + 1) (some c) u
        (letterOf d x.1), (𝔗.law x.2 (τ + 1) (some c) u (letterOf d x.1) T : ℝ) *
          Real.exp (a * T.length) * (if v ∈ T then 1 else 0) with hF
      have hre : ∑ i : Fin (nL d * 𝔗.k), F (finProdFinEquiv.symm i) = ∑ x, F x :=
        Equiv.sum_comp finProdFinEquiv.symm F
      calc ∑ i : Fin (nL d * 𝔗.k), F (finProdFinEquiv.symm i)
          = ∑ l : Fin (nL d), ∑ j : Fin 𝔗.k, F (l, j) := by
            rw [hre, Fintype.sum_prod_type]
        _ ≤ ∑ _l : Fin (nL d), J u v := Finset.sum_le_sum fun l _ => by
            simpa [hF] using h (τ + 1) (some c) u (letterOf d l) v
        _ = (nL d : ℝ) * J u v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ (nL d : ℝ) * ∑ u' ∈ P.GS.neighborFinset c, J u' v := by
            refine mul_le_mul_of_nonneg_left ?_ hL0
            exact Finset.single_le_sum (fun u' _ => hJ0 u' v)
              ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)

end PublicTable

/-! ## Marginalisation over unused trials -/

/-- **Marginalisation** (algorithm.md §3, "Use a separate trial block for each such local
alternative, letting individual matrices ignore trials as needed"): averaging, over independent
draws `B_i ~ q_i` (`i < m`, each `q_i` a probability law on `s_i`), a function of the block
`B ∘ e` only (`e` injective) gives the average over that block alone; the ignored trials have mass
`1`. -/
theorem sum_piFinset_marginal {β X : Type*} [DecidableEq β] [AddCommMonoid X] [Module ℝ X]
    {m n : ℕ} (e : Fin n → Fin m) (he : Function.Injective e) (s : Fin m → Finset β)
    (q : Fin m → β → ℝ) (hq : ∀ i, ∑ b ∈ s i, q i b = 1) (F : (Fin n → β) → X) :
    ∑ B ∈ Fintype.piFinset s, (∏ i, q i (B i)) • F (fun j => B (e j)) =
      ∑ A ∈ Fintype.piFinset (fun j => s (e j)), (∏ j, q (e j) (A j)) • F A := by
  classical
  have hmaps : ∀ B ∈ Fintype.piFinset s,
      (fun j => B (e j)) ∈ Fintype.piFinset (fun j => s (e j)) := by
    intro B hB
    simp only [Fintype.mem_piFinset] at hB ⊢
    exact fun j => hB (e j)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h1 : ∑ B ∈ (Fintype.piFinset s).filter (fun B => (fun j => B (e j)) = A),
      (∏ i, q i (B i)) • F (fun j => B (e j)) =
        (∑ B ∈ (Fintype.piFinset s).filter (fun B => (fun j => B (e j)) = A), ∏ i, q i (B i)) •
          F A := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [(Finset.mem_filter.1 hB).2]
  rw [h1]
  congr 1
  rw [Finset.sum_filter]
  set ind : Fin m → β → ℝ := fun i b => if ∀ j, e j = i → A j = b then 1 else 0 with hind_def
  have hind : ∀ B : Fin m → β, (if (fun j => B (e j)) = A then ∏ i, q i (B i) else 0) =
      ∏ i, (q i (B i) * ind i (B i)) := by
    intro B
    rw [Finset.prod_mul_distrib]
    simp only [hind_def]
    rw [Finset.prod_boole]
    by_cases hB : (fun j => B (e j)) = A
    · rw [if_pos hB, if_pos, mul_one]
      intro i _ j hj
      subst hj
      rw [← hB]
    · rw [if_neg hB, if_neg, mul_zero]
      intro h
      apply hB
      funext j
      exact (h (e j) (Finset.mem_univ _) j rfl).symm
  rw [Finset.sum_congr rfl fun B _ => hind B]
  rw [← Finset.prod_univ_sum s (fun i b => q i b * ind i b)]
  symm
  refine Fintype.prod_of_injective e he _ _ ?_ ?_
  · intro i hi
    have : ∀ b, ind i b = 1 := fun b => if_pos (fun j hj => absurd ⟨j, hj⟩ hi)
    simp only [this, mul_one, hq i]
  · intro j
    have : ∀ b, ind (e j) b = if A j = b then 1 else 0 := fun b => by
      simp only [hind_def]
      by_cases h : A j = b
      · rw [if_pos h, if_pos]
        intro j' hj'
        rw [he hj']
        exact h
      · rw [if_neg h, if_neg]
        intro h'
        exact h (h' j rfl)
    simp only [this, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Fintype.mem_piFinset.1 hA j)]

/-! ## Steps on concatenations -/

section ShiftSteps

open scoped RealInnerProductSpace

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- A table step at a history of length `t` depends on the matrices only through those at time
`t`. -/
theorem tableStep_congr_mats (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M M' : TableMats V d 𝔗.k E} {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (h : M t = M' t) : tableStep P 𝔗 M w ℓ = tableStep P 𝔗 M' w ℓ := by
  unfold tableStep
  rw [h]

/-- The report of a concatenated draw is the concatenation of the reports. -/
theorem report_append {t : ℕ} (w : Word d t) {m n : ℕ} (A : Fin m → List V) (B : Fin n → List V) :
    P.report w (Fin.append A B) = Fin.append (P.report w A) (P.report w B) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [DirectedProblem.report]

/-- **A step whose matrices are products over a concatenation** (algorithm.md §2, "independent sets
of trials"): if the matrix at the report `o` of `𝔗₁.append 𝔗₂` is `X(o₂) ∘ Y(o₁)` (`o₁, o₂` the
reports of the two blocks of trials), the draw average is the `𝔗₂`-average of `X` composed with the
`𝔗₁`-step of `Y` (independence of the two blocks). -/
theorem tableStep_append_comp (𝔗₁ 𝔗₂ : PublicTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TableMats V d (𝔗₁.append 𝔗₂).k E) {t : ℕ} (w : Word d t)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d)
    (X : (Fin 𝔗₂.k → TrialReport V d) → E →L[ℝ] E) (Y : TableMats V d 𝔗₁.k E)
    (hM : ∀ o : Fin (𝔗₁.append 𝔗₂).k → TrialReport V d, M t st.pred st.cur ℓ o =
      (X (fun j => o (Fin.natAdd 𝔗₁.k j))).comp
        (Y t st.pred st.cur ℓ (fun i => o (Fin.castAdd 𝔗₂.k i)))) (x : E) :
    tableStep P (𝔗₁.append 𝔗₂) M w ℓ x =
      ∑ B ∈ Fintype.piFinset (fun j => 𝔗₂.supp j t st.pred st.cur ℓ),
        (∏ j, (𝔗₂.law j t st.pred st.cur ℓ (B j) : ℝ)) • X (P.report w B)
          (tableStep P 𝔗₁ Y w ℓ x) := by
  simp only [tableStep, hst]
  rw [PublicTable.append_supp_eval]
  erw [sum_piFinset_append (m := 𝔗₁.k)]
  simp only [PublicTable.prod_law_append]
  simp only [_root_.sum_apply, _root_.smul_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  rw [hM, mul_comm]
  congr 1
  simp only [DirectedProblem.report, Fin.append_left, Fin.append_right]
  rfl

variable [Fintype V]

/-- **The ball read is a point mass** (algorithm.md §2, "Deterministic reads in a fixed radius are
allowed"): a step on `𝔗₁.append (ballRead P r)` is the step on `𝔗₁` with the ball report
`ballRep r w cur` inserted in the last slot. -/
theorem tableStep_append_ballRead (𝔗₁ : PublicTable V d) (r : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d (𝔗₁.append (PublicTable.ballRead P r)).k E) {t : ℕ} (w : Word d t)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P (𝔗₁.append (PublicTable.ballRead P r)) M w ℓ =
      tableStep P 𝔗₁ (fun τ p c ℓ' o => M τ p c ℓ' (Fin.append o (fun _ => P.ballRep r w c)))
        w ℓ := by
  simp only [tableStep, hst]
  rw [PublicTable.append_supp_eval]
  erw [sum_piFinset_append (m := 𝔗₁.k)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hsupp : (Fintype.piFinset fun j => (PublicTable.ballRead P r).supp j t st.pred st.cur ℓ) =
      {fun _ => (P.gsBall r st.cur).toList} :=
    Fintype.piFinset_singleton (fun _ => (P.gsBall r st.cur).toList)
  rw [hsupp, Finset.sum_singleton, PublicTable.prod_law_append]
  have h : P.report w (Fin.append A (fun _ => (P.gsBall r st.cur).toList) :
      Fin (𝔗₁.append (PublicTable.ballRead P r)).k → List V) =
      Fin.append (P.report w A) (fun _ => P.ballRep r w st.cur) := report_append P w A _
  have hlaw : ∏ j : Fin (PublicTable.ballRead P r).k, (((PublicTable.ballRead P r).law j t st.pred
      st.cur ℓ (P.gsBall r st.cur).toList : ℚ) : ℝ) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp [PublicTable.ballRead]
  rw [hlaw, mul_one]
  congr 1
  exact congrArg _ h

end ShiftSteps

/-! ## The shifted reading -/

/-- Correcting a report entry at the departing vertex `c`: at the child, the past type of `c` is the
known departure type `(p, ℓ)` ("supplying the known last departure type there"). -/
def fixEntry {V : Type*} [DecidableEq V] {d : ℕ} (c : V) (p : Option V) (ℓ : Letter d)
    (e : V × Option (MoveType V d)) : V × Option (MoveType V d) :=
  (e.1, if c = e.1 then some (p, ℓ) else e.2)

section ShiftReading

open scoped RealInnerProductSpace

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

omit [Fintype V] in
/-- **The known last departure type** (algorithm.md §3, "supplying the known last departure type
there"): correcting a report of the parent `Fin.tail w` at the departing vertex gives the report of
the child `w` (`pastType_succ_of_run`). -/
theorem report_fixEntry {t : ℕ} (w : Word d (t + 1)) {st : WalkState V}
    (hst : P.run (Fin.tail w) = some st) {k : ℕ} (T : Fin k → List V) (j : Fin k) :
    (P.report (Fin.tail w) T j).map (fixEntry st.cur st.pred (w 0)) = P.report w T j := by
  simp only [DirectedProblem.report, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, fixEntry, P.pastType_succ_of_run w hst a]

/-- The joint table of SHIFT: `𝔗`, its shifted copy, and the ball read of radius `R + 1`. -/
noncomputable abbrev shiftJoint (𝔗 : PublicTable V d) (R : ℕ) : PublicTable V d :=
  (𝔗.append (PublicTable.shiftTable P 𝔗)).append (PublicTable.ballRead P (R + 1))

/-- **The matrices of the shifted reading** (algorithm.md §3, "The final trial block can be moved
to the preceding step, conditioning on the terminal dart and last raw letter"): at time `k` (the
step before the target level `k + 1`), from the departure `(k, p, c, ℓ)`, apply the original matrix
at time `k` on the trials of `𝔗`, then the original matrix at time `k + 1` at the departure
`(k + 1, some c, u, λ)` of the slot target `u`, reading block `λ` of the shifted trials with the
reports corrected at `c`; the letter `λ = fℓ … (ball report)` is decoded from the ball read of
radius `R + 1` (`BallLocalW.next`).  At other times: the original matrices on the trials of `𝔗`. -/
noncomputable def shiftMats (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E) (R : ℕ)
    (fℓ : ℕ → Option V → V → Letter d → TrialReport V d → Letter d) (k : ℕ) :
    TableMats V d (shiftJoint P 𝔗 R).k E := fun τ p c ℓ o =>
  if τ = k then
    (M (k + 1) (some c) ((P.slots c p (ℓ.1 ℓ.2)).getD c)
      (fℓ k p c ℓ (o (Fin.natAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
        (⟨0, Nat.one_pos⟩ : Fin (PublicTable.ballRead P (R + 1)).k))))
      (fun j => (o (@Fin.castAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
        (PublicTable.ballRead P (R + 1)).k (Fin.natAdd 𝔗.k (m := (PublicTable.shiftTable P 𝔗).k)
          (finProdFinEquiv ((letterOf d).symm (fℓ k p c ℓ (o (Fin.natAdd
            (𝔗.append (PublicTable.shiftTable P 𝔗)).k
              (⟨0, Nat.one_pos⟩ : Fin (PublicTable.ballRead P (R + 1)).k)))), j))))).map
        (fixEntry c p ℓ))).comp
    (M k p c ℓ (fun i => o (@Fin.castAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
      (PublicTable.ballRead P (R + 1)).k (Fin.castAdd (PublicTable.shiftTable P 𝔗).k i))))
  else M τ p c ℓ (fun i => o (@Fin.castAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
      (PublicTable.ballRead P (R + 1)).k (Fin.castAdd (PublicTable.shiftTable P 𝔗).k i)))

variable {P}

/-- **SHIFT for one reading.**  For a reading `g` of `𝔗`, a ball-local letter `ℓs` and a level
`k + 1`, there is a reading `g'` of `(𝔗 ⊕ shift 𝔗) ⊕ ballRead (R + 1)` with
`g'(w) = g(ext w (ℓs w))` at live `w` of length `k + 1`: the new step at time `k` is
`tableStep(w, ℓs w) ∘ tableStep(Fin.tail w, w 0)` (`tableStep_append_ballRead`,
`tableStep_append_comp`, `sum_piFinset_marginal`, `report_fixEntry`), and the earlier steps are
those of `g` (`tableStep_liftLeft`). -/
theorem IsTableReading.shift {𝔗 : PublicTable V d} {g : Fn d} (hg : IsTableReading P 𝔗 g)
    {R : ℕ} {ℓs : ∀ t : ℕ, Word d t → Letter d} (hℓ : P.BallLocalW R ℓs) (k : ℕ) :
    ∃ g' : Fn d, IsTableReading P (shiftJoint P 𝔗 R) g' ∧
      ∀ w : Word d (k + 1), P.live w → g' (k + 1) w = g (k + 1 + 1) (ext w (ℓs (k + 1) w)) := by
  obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hgv⟩ := hg
  obtain ⟨fℓ, hfℓ⟩ := hℓ.next
  set M' := shiftMats P 𝔗 M R fℓ k with hM'
  have hM'n : ∀ τ p c ℓ o, ‖M' τ p c ℓ o‖ ≤ 1 := by
    intro τ p c ℓ o
    simp only [hM', shiftMats]
    split_ifs
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_one₀ (hM _ _ _ _ _) (norm_nonneg _) (hM _ _ _ _ _))
    · exact hM _ _ _ _ _
  -- the steps at times `≠ k` are those of `𝔗`
  have hstep : ∀ τ (w : Word d τ) ℓ, τ ≠ k →
      tableStep P (shiftJoint P 𝔗 R) M' w ℓ = tableStep P 𝔗 M w ℓ := by
    intro τ w ℓ hτ
    rw [tableStep_congr_mats P _ w ℓ (M' := TableMats.liftLeft _ _ (TableMats.liftLeft _ _ M))]
    · rw [tableStep_liftLeft, tableStep_liftLeft]
    · funext p c ℓ o
      simp only [hM', shiftMats, if_neg hτ, TableMats.liftLeft]
  have hagg : ∀ t ≤ k, ∀ w : Word d t,
      tableAgg P (shiftJoint P 𝔗 R) u M' t w = tableAgg P 𝔗 u M t w := by
    intro t
    induction t with
    | zero => intro _ w; rfl
    | succ t ih =>
      intro ht w
      rw [tableAgg, tableAgg, ih (by omega), hstep t _ _ (by omega)]
  refine ⟨fun t w => ⟪v, tableAgg P (shiftJoint P 𝔗 R) u M' t w⟫,
    ⟨E, i1, i2, u, v, M', hu, hv, hM'n, fun t w => rfl⟩, fun w hw => ?_⟩
  have hwext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
  have hw' : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by rw [hwext]; exact hw)
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw'
  have hrunw : P.run w = P.step st (w 0) := by
    show (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) = _
    rw [hst]
    rfl
  obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
  rw [hrunw] at hst'
  obtain ⟨u₁, hu₁, hu₁R, rfl⟩ := P.step_eq_some hst'
  have hrunw' : P.run w = some ⟨(st.R.erase st.cur) \ P.earlier st (w 0).1 (w 0).2, u₁,
      some st.cur⟩ := hrunw.trans hst'
  have I := P.run_inv (Fin.tail w) st hst
  have hsT : P.shiftTarget st.pred st.cur (w 0) = some u₁ := by
    unfold DirectedProblem.shiftTarget
    rw [hu₁]
    simp [I.sub I.cur_mem, I.sub hu₁R]
  have hlam : fℓ k st.pred st.cur (w 0) (P.ballRep (R + 1) (Fin.tail w) st.cur) = ℓs (k + 1) w := by
    rw [← hfℓ k (Fin.tail w) st (w 0) hst (by rw [hwext]; exact hw), hwext]
  set lam := ℓs (k + 1) w with hlam_def
  set e : Fin 𝔗.k → Fin (PublicTable.shiftTable P 𝔗).k :=
    fun j => finProdFinEquiv ((letterOf d).symm lam, j) with he_def
  have he : Function.Injective e := by
    intro a b hab
    have := finProdFinEquiv.injective hab
    simpa using this
  set X : (Fin (PublicTable.shiftTable P 𝔗).k → TrialReport V d) → E →L[ℝ] E := fun o₂ =>
    M (k + 1) (some st.cur) ((P.slots st.cur st.pred ((w 0).1 (w 0).2)).getD st.cur) lam
      (fun j => (o₂ (e j)).map (fixEntry st.cur st.pred (w 0))) with hX
  have key : ∀ x, tableStep P (shiftJoint P 𝔗 R) M' (Fin.tail w) (w 0) x =
      tableStep P 𝔗 M w lam (tableStep P 𝔗 M (Fin.tail w) (w 0) x) := by
    intro x
    rw [tableStep_append_ballRead P _ (R + 1) M' (Fin.tail w) hst (w 0)]
    rw [tableStep_append_comp P 𝔗 (PublicTable.shiftTable P 𝔗) _ (Fin.tail w) hst (w 0) X M ?hM x]
    case hM =>
      intro o
      have hT : ∀ i : Fin 𝔗.k, Fin.append o (fun _ : Fin (PublicTable.ballRead P (R + 1)).k =>
          P.ballRep (R + 1) (Fin.tail w) st.cur) (@Fin.castAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
            (PublicTable.ballRead P (R + 1)).k (Fin.castAdd (PublicTable.shiftTable P 𝔗).k i)) =
          o (Fin.castAdd (PublicTable.shiftTable P 𝔗).k i) := fun i => Fin.append_left _ _ _
      have hS : ∀ j : Fin 𝔗.k, Fin.append o
          (fun _ : Fin (PublicTable.ballRead P (R + 1)).k => P.ballRep (R + 1) (Fin.tail w) st.cur)
            (@Fin.castAdd (𝔗.append (PublicTable.shiftTable P 𝔗)).k
              (PublicTable.ballRead P (R + 1)).k (Fin.natAdd 𝔗.k (m := (PublicTable.shiftTable P 𝔗).k)
                (finProdFinEquiv ((letterOf d).symm lam, j)))) =
          o (Fin.natAdd 𝔗.k (e j)) := fun j => Fin.append_left _ _ _
      simp only [hM', shiftMats, if_true, Fin.append_right, hlam, hX, hT, hS]
    set y := tableStep P 𝔗 M (Fin.tail w) (w 0) x with hy
    have hXB : ∀ B : Fin (PublicTable.shiftTable P 𝔗).k → List V,
        X (P.report (Fin.tail w) B) y =
          M (k + 1) (some st.cur) u₁ lam (P.report w (fun j => B (e j))) y := by
      intro B
      have hrep : (fun j => (P.report (Fin.tail w) B (e j)).map (fixEntry st.cur st.pred (w 0))) =
          P.report w (fun j => B (e j)) := funext fun j => report_fixEntry P w hst B (e j)
      simp only [hX, hu₁, Option.getD_some, hrep]
    rw [Finset.sum_congr rfl fun B _ => by rw [hXB B]]
    refine (sum_piFinset_marginal e he _
      (fun i b => ((PublicTable.shiftTable P 𝔗).law i k st.pred st.cur (w 0) b : ℝ))
      (fun i => by exact_mod_cast (PublicTable.shiftTable P 𝔗).law_sum i k st.pred st.cur (w 0))
      (fun A => M (k + 1) (some st.cur) u₁ lam (P.report w A) y)).trans ?_
    have hsupp : ∀ j, (PublicTable.shiftTable P 𝔗).supp (e j) k st.pred st.cur (w 0) =
        𝔗.supp j (k + 1) (some st.cur) u₁ lam := by
      intro j
      simp only [PublicTable.shiftTable, hsT, he_def, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    have hlaw : ∀ j b, (PublicTable.shiftTable P 𝔗).law (e j) k st.pred st.cur (w 0) b =
        𝔗.law j (k + 1) (some st.cur) u₁ lam b := by
      intro j b
      simp only [PublicTable.shiftTable, hsT, he_def, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    simp only [tableStep, hrunw', _root_.sum_apply, _root_.smul_apply, hsupp, hlaw]
  have h1 : tableAgg P (shiftJoint P 𝔗 R) u M' (k + 1) w =
      tableStep P (shiftJoint P 𝔗 R) M' (Fin.tail w) (w 0) (tableAgg P 𝔗 u M k (Fin.tail w)) := by
    rw [tableAgg, hagg k le_rfl]
  have h2 : tableAgg P 𝔗 u M (k + 1 + 1) (ext w lam) =
      tableStep P 𝔗 M w lam (tableAgg P 𝔗 u M (k + 1) w) := by
    rw [tableAgg]
    simp only [ext, Fin.tail_cons, Fin.cons_zero]
  have h3 : tableAgg P 𝔗 u M (k + 1) w =
      tableStep P 𝔗 M (Fin.tail w) (w 0) (tableAgg P 𝔗 u M k (Fin.tail w)) := by
    rw [tableAgg]
  show ⟪v, tableAgg P (shiftJoint P 𝔗 R) u M' (k + 1) w⟫ = g (k + 1 + 1) (ext w lam)
  rw [hgv, h1, h2, h3, key]

end ShiftReading

section Shift

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {P : DirectedProblem V d}

/-- **SHIFT** (algorithm.md §3, "The final trial block can be moved to the preceding step"): if `g`
has gauge `N` on `𝔗` and the letter `ℓs` is ball-local of radius `R`, then at every level `t₀` the
function `w ↦ g (t₀ + 1) (ext w (ℓs t₀ w))` agrees on live histories with a function of gauge `N`
on `(𝔗 ⊕ shift 𝔗) ⊕ ballRead (R + 1)`.  (At `t₀ = 0` the level has one history and the statement
is the constant case, `inGaugeT_const` with `InGaugeT.abs_le`.) -/
theorem InGaugeT.shift {𝔗 : PublicTable V d} {N : ℝ} {g : Fn d} (hg : InGaugeT P 𝔗 N g) {R : ℕ}
    {ℓs : ∀ t : ℕ, Word d t → Letter d} (hℓ : P.BallLocalW R ℓs) (t₀ : ℕ) :
    ∃ f : Fn d, InGaugeT P ((𝔗.append (PublicTable.shiftTable P 𝔗)).append
        (PublicTable.ballRead P (R + 1))) N f ∧
      ∀ w : Word d t₀, P.live w → f t₀ w = g (t₀ + 1) (ext w (ℓs t₀ w)) := by
  cases t₀ with
  | zero =>
    refine ⟨fun _ _ => g 1 (ext (hroot d) (ℓs 0 (hroot d))),
      (inGaugeT_const P _ _).mono (hg.abs_le _ _), fun w _ => ?_⟩
    rw [show w = hroot d from Subsingleton.elim _ _]
  | succ k =>
    obtain ⟨ι, hι, c, gi, hc, hgi, hf⟩ := hg
    choose g' hg' hval using fun i => (hgi i).shift hℓ k
    refine ⟨fun t w => ∑ i, c i * g' i t w, ⟨ι, hι, c, g', hc, hg', fun t w => rfl⟩,
      fun w hw => ?_⟩
    simp only [hf, hval _ w hw]

end Shift

end CritFPTAS
