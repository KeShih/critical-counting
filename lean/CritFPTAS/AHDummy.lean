import CritFPTAS.AHRevTable

/-!
# APPROXHYP node T7 (DUMMY): the terminal dummy departure as a trial block

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F7, §2.4 T7, §6.2 item 7 (forward risk).

Sources:

* `proof/packets.md:3`: "Treat the terminal as having a dummy departure. For `t > 0`, it can be
  processed immediately after the last real departure at the same step, using a fresh block of
  trials, obtaining its site and incoming edge from that letter. In strict-past queries at this point
  supply the last real departure directly. This changes (A2) by a bounded neighbor sum. At `t = 0` a
  single scalar depending on the starting state suffices."
* `proof/algorithm.md:53`: "The final trial block can be moved to the preceding step, conditioning
  on the terminal dart and last raw letter, routing (A2) through a single adjacency matrix and
  supplying the known last departure type there."
* Design §6.2 item 7: "T7 … needs its own table, verification predicate and hit lemma: the terminal
  may lie outside `S`, where `simplePathsFrom` is empty, and `cur` has no past type at the last
  live history."

## Definitions

* `dummyTarget P p c ℓ` — the terminal of the move `(p, c, ℓ)`: the content `x` of the selected slot
  `ℓ.1 ℓ.2`, kept only when `c, x ∈ S` (otherwise the child is dead and nothing is drawn).
* `dummyTable P 𝔗` — **the dummy block of a table `𝔗`**: at **every** departure `(t, p, c, ℓ)` (so
  the table does not depend on the level), trial `i` draws from `𝔗`'s trial `i` at the terminal
  departure context `(t+1, some c, x, ℓ)`, `x = dummyTarget P p c ℓ`, and draws `[]` if there is no
  terminal in `S`.  The terminal has no raw letter of its own; the block uses the last letter `ℓ`
  (all tables of the readout, `revTable`, `reqTable`, `ballRead`, ignore time and letter).  At
  departures other than the last one the readout's matrices ignore this block (they see the time).
* `patchReport p c ℓ o` — "supply the last real departure directly": the report `o` with the past
  type of `c` replaced by `(p, ℓ)` (the matrix sees `p, c, ℓ`).
* `dummyJ P J u v = ∑_{x ∼_{G[S]} u} J x v` — the (A2) majorant routed through the adjacency matrix
  of `G[S]` ("a bounded neighbor sum").

## Statements (frozen)

* `dummyTable_live` — at a live history `h` whose child `ext h ℓ` is live, the dummy block at the
  last real departure has exactly the support and law of the base table at the child's departure,
  and the patched reports are the child's reports.
* `dummyTable_res` — resources are preserved (`max N 1` for the support size).
* `dummyTable_A2`, `dummyJ_rowColBounded` — (A2) with `dummyJ`, row/column sums `≤ (d+1) C_J`
  (`GS_degree_le`).
* `dummyRev_unique_hit` — the verification predicate and hit lemma of the dummy reverse block:
  the record test of (R17) on the patched report passes iff the tuple is a reversed suffix of the
  **child** history of length `1 ≤ b ≤ min(t+1, H)` (reuses `revTable_unique_hit` at `ext h ℓ`).

Reused: `AH.revTable`, `AH.revVerified`, `AH.revSuffix`, `AH.revTable_unique_hit` (`AHRevTable`),
`DirectedProblem.pastType`, `report`, `GS`, `GS_degree_le`.
-/

namespace CritFPTAS.AH

open Finset

section Defs

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The terminal of the move `(p, c, ℓ)`: the content `x` of the selected slot, kept only when `c`
and `x` lie in `S` (`none` otherwise: the child is dead). -/
def dummyTarget (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) : Option V :=
  match P.slots c p (ℓ.1 ℓ.2) with
  | some x => if c ∈ P.S ∧ x ∈ P.S then some x else none
  | none => none

/-- **The dummy block of a table** (`proof/packets.md:3`; design §2.4 T7): at the departure
`(t, p, c, ℓ)`, trial `i` draws from trial `i` of `𝔗` at the terminal departure context
`(t+1, some c, x, ℓ)` with `x = dummyTarget P p c ℓ`, and draws `[]` with probability one if there
is no terminal in `S`. -/
def dummyTable (P : DirectedProblem V d) (𝔗 : PublicTable V d) : PublicTable V d where
  k := 𝔗.k
  supp := fun i t p c ℓ =>
    match dummyTarget P p c ℓ with
    | some x => 𝔗.supp i (t + 1) (some c) x ℓ
    | none => {[]}
  law := fun i t p c ℓ T =>
    match dummyTarget P p c ℓ with
    | some x => 𝔗.law i (t + 1) (some c) x ℓ T
    | none => if T = [] then 1 else 0
  law_nonneg := by
    intro i t p c ℓ T
    rcases dummyTarget P p c ℓ with _ | x
    · show (0 : ℚ) ≤ if T = [] then 1 else 0
      split_ifs <;> norm_num
    · exact 𝔗.law_nonneg i (t + 1) (some c) x ℓ T
  law_supp := by
    intro i t p c ℓ T hT
    rcases hx : dummyTarget P p c ℓ with _ | x
    · simp only [hx, Finset.mem_singleton] at hT
      simp [hT]
    · simp only [hx] at hT ⊢
      exact 𝔗.law_supp i (t + 1) (some c) x ℓ T hT
  law_sum := by
    intro i t p c ℓ
    rcases hx : dummyTarget P p c ℓ with _ | x
    · simp
    · simp only
      exact 𝔗.law_sum i (t + 1) (some c) x ℓ

/-- **"Supply the last real departure directly"** (`proof/packets.md:3`): the report `o` read at the
last real departure from `c` (arrival `p`, letter `ℓ`) with the past type of `c` set to `(p, ℓ)`. -/
def patchReport (p : Option V) (c : V) (ℓ : Letter d) (o : TrialReport V d) : TrialReport V d :=
  o.map fun e => if e.1 = c then (e.1, some (p, ℓ)) else e

/-- **The (A2) majorant of a dummy block** (`proof/packets.md:3`, "a bounded neighbor sum";
`algorithm.md:53`, "routing (A2) through a single adjacency matrix"):
`dummyJ P J u v = ∑_{x ∼_{G[S]} u} J x v`. -/
noncomputable def dummyJ [Fintype V] (P : DirectedProblem V d) (J : V → V → ℝ) (u v : V) : ℝ :=
  ∑ x ∈ P.GS.neighborFinset u, J x v

end Defs

section Theorems

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **T7: the dummy block is the terminal departure** (`proof/packets.md:3`): at a live history
`h` (state `st`) whose child `ext h ℓ` is live (state `st'`), the dummy block at the departure
`(t, st.pred, st.cur, ℓ)` has the support and law of `𝔗` at the child's departure context
`(t+1, st'.pred, st'.cur, ℓ)` (`st'.pred = some st.cur`), and the reports read at the last real
departure, patched with the last move type, are the reports at the child. -/
theorem dummyTable_live (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ} (h : Word d t)
    {st st' : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (hst' : P.run (ext h ℓ) = some st') :
    (∀ i, (dummyTable P 𝔗).supp i t st.pred st.cur ℓ = 𝔗.supp i (t + 1) st'.pred st'.cur ℓ) ∧
      (∀ i T, (dummyTable P 𝔗).law i t st.pred st.cur ℓ T = 𝔗.law i (t + 1) st'.pred st'.cur ℓ T) ∧
      ∀ T : Fin 𝔗.k → List V,
        (fun i => patchReport st.pred st.cur ℓ (P.report h T i)) = P.report (ext h ℓ) T := by
  have hrun : P.run (ext h ℓ) = P.step st ℓ := by rw [P.run_ext, hst]; rfl
  rw [hrun] at hst'
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hst'
  have I := P.run_inv h st hst
  have htgt : dummyTarget P st.pred st.cur ℓ = some u := by
    simp [dummyTarget, hu, I.sub I.cur_mem, I.sub huR]
  refine ⟨fun i => ?_, fun i T => ?_, fun T => ?_⟩
  · show (match dummyTarget P st.pred st.cur ℓ with
      | some x => 𝔗.supp i (t + 1) (some st.cur) x ℓ | none => {[]}) = _
    rw [htgt]
  · show (match dummyTarget P st.pred st.cur ℓ with
      | some x => 𝔗.law i (t + 1) (some st.cur) x ℓ T | none => if T = [] then 1 else 0) = _
    rw [htgt]
  · funext i
    simp only [patchReport, DirectedProblem.report, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    have hpt := P.pastType_succ_of_run (ext h ℓ) (st0 := st) (by simpa [ext] using hst) a
    simp only [Function.comp_apply, hpt]
    by_cases hca : a = st.cur
    · subst hca; simp [ext]
    · simp [hca, Ne.symm hca, ext]

/-- **T7 resources** (design §2.4 T7): the dummy block has the same number of trials, the same tuple
length and law-bit bounds, and support size at most `max N 1`. -/
theorem dummyTable_res (P : DirectedProblem V d) (𝔗 : PublicTable V d) {m N B : ℕ}
    (h₁ : 𝔗.TupleLenLE m) (h₂ : 𝔗.SuppCardLE N) (h₃ : 𝔗.LawBitsLE B) :
    (dummyTable P 𝔗).k = 𝔗.k ∧ (dummyTable P 𝔗).TupleLenLE m ∧
      (dummyTable P 𝔗).SuppCardLE (max N 1) ∧ (dummyTable P 𝔗).LawBitsLE B := by
  refine ⟨rfl, fun i t p c ℓ T hT => ?_, fun i t p c ℓ => ?_, fun i t p c ℓ T => ?_⟩
  · rcases hx : dummyTarget P p c ℓ with _ | x
    · have hT' : T ∈ ({[]} : Finset (List V)) := by simpa [dummyTable, hx] using hT
      rw [Finset.mem_singleton] at hT'
      subst hT'
      exact Nat.zero_le _
    · have hT' : T ∈ 𝔗.supp i (t + 1) (some c) x ℓ := by simpa [dummyTable, hx] using hT
      exact h₁ i (t + 1) (some c) x ℓ T hT'
  · rcases hx : dummyTarget P p c ℓ with _ | x
    · have e : (dummyTable P 𝔗).supp i t p c ℓ = {[]} := by simp [dummyTable, hx]
      rw [e, Finset.card_singleton]
      exact le_max_right _ _
    · have e : (dummyTable P 𝔗).supp i t p c ℓ = 𝔗.supp i (t + 1) (some c) x ℓ := by
        simp [dummyTable, hx]
      rw [e]
      exact (h₂ i (t + 1) (some c) x ℓ).trans (le_max_left _ _)
  · rcases hx : dummyTarget P p c ℓ with _ | x
    · have e : (dummyTable P 𝔗).law i t p c ℓ T = if T = [] then 1 else 0 := by
        simp [dummyTable, hx]
      rw [e]
      have h1 : (1 : ℕ) ≤ 2 ^ B := Nat.one_le_two_pow
      split_ifs <;> simp [h1]
    · have e : (dummyTable P 𝔗).law i t p c ℓ T = 𝔗.law i (t + 1) (some c) x ℓ T := by
        simp [dummyTable, hx]
      rw [e]
      exact h₃ i (t + 1) (some c) x ℓ T

/-- **T7 (A2)** (`proof/packets.md:3`, "This changes (A2) by a bounded neighbor sum"): if `𝔗`
satisfies (A2) with a nonnegative majorant `J`, its dummy block satisfies (A2) with
`dummyJ P J` (the terminal is a `G[S]`-neighbour of the current vertex). -/
theorem dummyTable_A2 [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) {a : ℝ}
    {J : V → V → ℝ} (h : 𝔗.A2 a J) (hJ : ∀ u v, 0 ≤ J u v) :
    (dummyTable P 𝔗).A2 a (dummyJ P J) := by
  intro t p u ℓ v
  have hJn : 0 ≤ dummyJ P J u v := Finset.sum_nonneg fun x _ => hJ x v
  rcases hx : dummyTarget P p u ℓ with _ | x
  · have e1 : ∀ i, (dummyTable P 𝔗).supp i t p u ℓ = {[]} := fun i => by simp [dummyTable, hx]
    simp only [e1, Finset.sum_singleton, List.not_mem_nil, if_false, mul_zero,
      Finset.sum_const_zero]
    exact hJn
  · have hadj : x ∈ P.GS.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]
      unfold dummyTarget at hx
      rcases hs : P.slots u p (ℓ.1 ℓ.2) with _ | y
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hx
        simp only at hx
        split_ifs at hx with hS
        · cases hx
          exact ⟨(P.slot_adj _ _ _ _ hs).1, hS.1, hS.2⟩
    have e1 : ∀ i, (dummyTable P 𝔗).supp i t p u ℓ = 𝔗.supp i (t + 1) (some u) x ℓ :=
      fun i => by simp [dummyTable, hx]
    have e2 : ∀ i T, (dummyTable P 𝔗).law i t p u ℓ T = 𝔗.law i (t + 1) (some u) x ℓ T :=
      fun i T => by simp [dummyTable, hx]
    simp only [e1, e2]
    exact (h (t + 1) (some u) x ℓ v).trans
      (Finset.single_le_sum (f := fun y => J y v) (fun y _ => hJ y v) hadj)

/-- **T7 (A2) bounds** (design §2.4 T7, "(A2) changes by a neighbour sum, `J ↦ J(I + Adj)`, and stays
row/column bounded"): row and column sums of `dummyJ P J` are at most `(d+1) C_J`
(`GS_degree_le`; columns by symmetry of `G[S]`). -/
theorem dummyJ_rowColBounded [Fintype V] (P : DirectedProblem V d) {J : V → V → ℝ} {CJ : ℝ}
    (h : RowColBounded J CJ) : RowColBounded (dummyJ P J) (((d : ℝ) + 1) * CJ) := by
  classical
  obtain ⟨h0, hrow, hcol⟩ := h
  have hdeg : ∀ u, ((P.GS.neighborFinset u).card : ℝ) ≤ (d : ℝ) + 1 := fun u => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast P.GS_degree_le u
  refine ⟨fun u v => Finset.sum_nonneg fun x _ => h0 x v, fun u => ?_, fun v => ?_⟩
  · have hCJ : 0 ≤ CJ := (Finset.sum_nonneg fun v _ => h0 u v).trans (hrow u)
    unfold dummyJ
    rw [Finset.sum_comm]
    calc ∑ y ∈ P.GS.neighborFinset u, ∑ x, J y x
        ≤ ∑ y ∈ P.GS.neighborFinset u, CJ := Finset.sum_le_sum fun y _ => hrow y
      _ = (P.GS.neighborFinset u).card * CJ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * CJ := mul_le_mul_of_nonneg_right (hdeg u) hCJ
  · unfold dummyJ
    have e : ∑ u, ∑ x ∈ P.GS.neighborFinset u, J x v =
        ∑ x, ((P.GS.neighborFinset x).card : ℝ) * J x v := by
      have : ∀ u, ∑ x ∈ P.GS.neighborFinset u, J x v =
          ∑ x, if P.GS.Adj u x then J x v else 0 := fun u => by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun u => P.GS.Adj u x) = P.GS.neighborFinset x := by
        ext u
        simp [P.GS.adj_comm]
      rw [hfilt]
    rw [e]
    calc ∑ x, ((P.GS.neighborFinset x).card : ℝ) * J x v ≤ ∑ x, ((d : ℝ) + 1) * J x v :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg x) (h0 x v)
      _ = ((d : ℝ) + 1) * ∑ x, J x v := by rw [Finset.mul_sum]
      _ ≤ ((d : ℝ) + 1) * CJ := mul_le_mul_of_nonneg_left (hcol v) (by positivity)

/-- **T7 hit lemma for the dummy reverse block** (design §6.2 item 7; `proof/readout.md:21`,
`proof/packets.md:3`): at a live history `h` of length `t` (state `st`) with live child `ext h ℓ`
(state `st'`), a tuple `T` supported by the dummy block of (R17) at the last real departure passes
the record test of (R17) — with incoming dart `some st.cur` (the terminal's arrival) and the report
patched with the last move type — iff `T` is the reversed suffix of the child history of some
length `1 ≤ b ≤ min(t+1, H)`. -/
theorem dummyRev_unique_hit [Fintype V] (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) {t : ℕ}
    (h : Word d t) {st st' : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (hst' : P.run (ext h ℓ) = some st') (i : Fin (dummyTable P (revTable P H κ c)).k) (T : List V)
    (hT : T ∈ (dummyTable P (revTable P H κ c)).supp i t st.pred st.cur ℓ) :
    revVerified P (some st.cur)
        (patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => T) 0)) ↔
      ∃ b, 1 ≤ b ∧ b ≤ min (t + 1) H ∧ T = revSuffix P (ext h ℓ) b := by
  obtain ⟨hs, -, hr⟩ := dummyTable_live P (revTable P H κ c) h hst ℓ hst'
  have hrun : P.run (ext h ℓ) = P.step st ℓ := by rw [P.run_ext, hst]; rfl
  have hpred : st'.pred = some st.cur := by
    rw [hrun] at hst'
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hst'
    rfl
  have hT' : T ∈ (revTable P H κ c).supp i (t + 1) st'.pred st'.cur ℓ := by rw [← hs i]; exact hT
  have key := revTable_unique_hit P H κ c (ext h ℓ) hst' i ℓ T hT'
  have hrep : patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => T) 0) =
      P.report (ext h ℓ) (fun _ : Fin 1 => T) 0 := congrFun (hr (fun _ => T)) (0 : Fin 1)
  rw [hrep, ← hpred]
  exact key

/-! ### Transport through appended tables (statement review of §6.6, item 4; proved helpers) -/

/-- The dummy block of an appended table, at a trial of the left block, is the dummy block of the
left block (supports). -/
theorem dummyTable_append_supp_castAdd (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d)
    (i : Fin 𝔗₁.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (dummyTable P (𝔗₁.append 𝔗₂)).supp (Fin.castAdd 𝔗₂.k i) t p c ℓ =
      (dummyTable P 𝔗₁).supp i t p c ℓ := by
  rcases hx : dummyTarget P p c ℓ with _ | x <;> simp [dummyTable, hx]

/-- The dummy block of an appended table, at a trial of the left block (laws). -/
theorem dummyTable_append_law_castAdd (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d)
    (i : Fin 𝔗₁.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (dummyTable P (𝔗₁.append 𝔗₂)).law (Fin.castAdd 𝔗₂.k i) t p c ℓ T =
      (dummyTable P 𝔗₁).law i t p c ℓ T := by
  rcases hx : dummyTarget P p c ℓ with _ | x <;> simp [dummyTable, hx]

/-- The dummy block of an appended table, at a trial of the right block (supports). -/
theorem dummyTable_append_supp_natAdd (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d)
    (j : Fin 𝔗₂.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (dummyTable P (𝔗₁.append 𝔗₂)).supp (Fin.natAdd 𝔗₁.k j) t p c ℓ =
      (dummyTable P 𝔗₂).supp j t p c ℓ := by
  rcases hx : dummyTarget P p c ℓ with _ | x <;> simp [dummyTable, hx]

/-- The dummy block of an appended table, at a trial of the right block (laws). -/
theorem dummyTable_append_law_natAdd (P : DirectedProblem V d) (𝔗₁ 𝔗₂ : PublicTable V d)
    (j : Fin 𝔗₂.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (dummyTable P (𝔗₁.append 𝔗₂)).law (Fin.natAdd 𝔗₁.k j) t p c ℓ T =
      (dummyTable P 𝔗₂).law j t p c ℓ T := by
  rcases hx : dummyTarget P p c ℓ with _ | x <;> simp [dummyTable, hx]

end Theorems

end CritFPTAS.AH
