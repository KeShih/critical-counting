import CritFPTAS.PublicTableAppend
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Public tables: deterministic ball reads and effective outcomes (algorithm.md §2)

Source: `proof/algorithm.md` §2:

> A trial draws a tuple of vertices using a rational law depending on the graph, time, incoming
> dart and raw letter … It reports the addresses and, for each of them, the move type at that
> vertex in the strict past, or the empty value. Move types include the incoming dart and raw
> letter but no timestamp. There is at most one such departure and there are at most `C_d` types
> per vertex. … Deterministic reads in a fixed radius are allowed.

## Ball reads

`DirectedProblem.gsBall P r u` is the ball of radius `r` around `u` in `G[S]` (`P.GS` from
`ScaleLocal`), defined as an explicit iterated neighbourhood
`B₀(u) = {u}`, `B_{r+1}(u) = {u} ∪ ⋃_{x ∼ u} B_r(x)`; `mem_gsBall_iff` identifies it with the set
of vertices reachable from `u` by a `G[S]`-walk of length `≤ r` (so it is symmetric,
`mem_gsBall_comm`), and `gsBall_card_le` bounds it by `(d+2)^r` (from `GS_degree_le`).

`PublicTable.ballRead P r` is the **deterministic read in radius `r`**: one trial, a point mass at
a fixed ordering (`Finset.toList`) of `B_r(cur)`.  It has one trial, support size `1`, law bits
`0`, tuples of length `≤ (d+2)^r`, and satisfies (A2) for every `a ≥ 0` with the symmetric
majorant `J u v = e^{a(d+2)^r} 1[v ∈ B_r(u)]` of row and column sums `≤ e^{a(d+2)^r} (d+2)^r`.

## Effective outcomes

At a departure context `(t, p, c, ℓ)` the joint report of the `k` trials ranges over an explicit
finite set `effOutcomes P 𝔗 t p c ℓ`, of size `≤ N^k q^{k m}` when the supports have at most `N`
tuples of length at most `m`, where `q = 1 + (d+2)·|Letter d|`: a past type at an address `a` is
`none` or `(p', ℓ')` with `p' = none` or `p'` a `G[S]`-neighbour of `a` (`pastType_mem`, from
`RunInv.adj`), so there are at most `q` of them ("at most `C_d` types per vertex").

## Embedding of the old class (stretch item)

`InGauge.exists_inGaugeT_ballRead`: every function of old gauge `N` (`IntegDefs.InGauge`, matrices
indexed by the radius-`r` view `BallView d r`) has table gauge `N` on the ball read of some radius
(`InGauge.exists_inGaugeT_append_ballRead`: also after any table `𝔗`).  The key facts are
`mem_R_iff` (the residual set is a function of the past types), `ballView_congr` (the view is
local) and `decodeView_eq` (the ball read of radius `r + 1` determines the radius-`r` view).
-/

namespace CritFPTAS

open Finset

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## Past types are move types of real departures -/

/-- In a run state with an arrival vertex `x`, the arrival vertex lies in `S` (it was the current
vertex of the previous state). -/
theorem run_pred_mem_S {t : ℕ} (w : Word d t) (st : WalkState V) (h : P.run w = some st) (x : V)
    (hx : st.pred = some x) : x ∈ P.S := by
  cases t with
  | zero =>
    simp only [run, Option.some.injEq] at h
    subst h
    cases hx
  | succ t =>
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, run_ext] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    have I := P.run_inv (Fin.tail w) st0 h0
    cases hx
    exact I.sub I.cur_mem

/-- In a run state with an arrival vertex `x`, the current vertex and `x` are adjacent in `G[S]`
(from `RunInv.adj`, `RunInv.cur_mem`, `RunInv.sub` and `run_pred_mem_S`). -/
theorem run_pred_GS_adj {t : ℕ} (w : Word d t) (st : WalkState V) (h : P.run w = some st) (x : V)
    (hx : st.pred = some x) : P.GS.Adj st.cur x := by
  have I := P.run_inv w st h
  exact ⟨I.adj x hx, I.sub I.cur_mem, P.run_pred_mem_S w st h x hx⟩

/-- A past type is the move type of a real departure: if `pastType w a = some (p', ℓ')` then some
prefix of `w` runs to a state with current vertex `a` and arrival `p'`. -/
theorem pastType_eq_some : ∀ {t : ℕ} (w : Word d t) (a : V) (m : MoveType V d),
    P.pastType w a = some m →
      ∃ (t' : ℕ) (h : Word d t') (st : WalkState V), P.run h = some st ∧ st.cur = a ∧
        st.pred = m.1
  | 0, _, _, _, h => by simp [pastType] at h
  | t + 1, w, a, m, h => by
    simp only [pastType] at h
    split at h
    · rename_i st hst
      split_ifs at h with hc
      · cases h
        exact ⟨t, Fin.tail w, st, hst, hc, rfl⟩
      · exact pastType_eq_some (Fin.tail w) a m h
    · exact pastType_eq_some (Fin.tail w) a m h

/-- **The arrival of a past type is `none` or a `G[S]`-neighbour of the address.** -/
theorem pastType_pred {t : ℕ} (w : Word d t) (a : V) (m : MoveType V d)
    (h : P.pastType w a = some m) : m.1 = none ∨ ∃ x, m.1 = some x ∧ P.GS.Adj a x := by
  obtain ⟨t', h', st, hst, hc, hp⟩ := P.pastType_eq_some w a m h
  rcases hm : m.1 with _ | x
  · exact Or.inl rfl
  · refine Or.inr ⟨x, rfl, ?_⟩
    rw [← hc]
    exact P.run_pred_GS_adj h' st hst x (hp.trans hm)

/-! ## The `G[S]`-ball -/

variable [Fintype V]

/-- The ball of radius `r` around `u` in `G[S]`, as an explicit iterated neighbourhood:
`B₀(u) = {u}`, `B_{r+1}(u) = {u} ∪ ⋃_{x ∼_{G[S]} u} B_r(x)`. -/
def gsBall : ℕ → V → Finset V
  | 0, u => {u}
  | r + 1, u => insert u ((P.GS.neighborFinset u).biUnion fun x => gsBall r x)

/-- Membership in the ball: reachable by a `G[S]`-walk of length at most `r`. -/
theorem mem_gsBall_iff : ∀ (r : ℕ) (u v : V),
    v ∈ P.gsBall r u ↔ ∃ p : P.GS.Walk u v, p.length ≤ r
  | 0, u, v => by
    simp only [gsBall, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩; exact (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
  | r + 1, u, v => by
    simp only [gsBall, Finset.mem_insert, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (rfl | ⟨x, hx, hv⟩)
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · obtain ⟨q, hq⟩ := (mem_gsBall_iff r x v).1 hv
        exact ⟨SimpleGraph.Walk.cons hx q, by simp; omega⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons hx q =>
        refine Or.inr ⟨_, hx, (mem_gsBall_iff r _ v).2 ⟨q, ?_⟩⟩
        simp at hp; omega

/-- The centre lies in its ball. -/
theorem mem_gsBall_self (r : ℕ) (u : V) : u ∈ P.gsBall r u :=
  (P.mem_gsBall_iff r u u).2 ⟨SimpleGraph.Walk.nil, by simp⟩

/-- **The ball relation is symmetric** (reverse the walk). -/
theorem mem_gsBall_comm (r : ℕ) (u v : V) : v ∈ P.gsBall r u ↔ u ∈ P.gsBall r v := by
  rw [P.mem_gsBall_iff, P.mem_gsBall_iff]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p.reverse, by simpa using hp⟩
  · rintro ⟨p, hp⟩; exact ⟨p.reverse, by simpa using hp⟩

/-- **Ball size**: `|B_r(u)| ≤ (d+2)^r`, from `GS_degree_le` (maximum degree `≤ d+1` in `G[S]`). -/
theorem gsBall_card_le : ∀ (r : ℕ) (u : V), (P.gsBall r u).card ≤ (d + 2) ^ r
  | 0, u => by simp [gsBall]
  | r + 1, u => by
    simp only [gsBall]
    calc (insert u ((P.GS.neighborFinset u).biUnion fun x => P.gsBall r x)).card
        ≤ ((P.GS.neighborFinset u).biUnion fun x => P.gsBall r x).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ x ∈ P.GS.neighborFinset u, (P.gsBall r x).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _x ∈ P.GS.neighborFinset u, (d + 2) ^ r) + 1 := by
          gcongr with x; exact gsBall_card_le r x
      _ = (P.GS.neighborFinset u).card * (d + 2) ^ r + 1 := by simp
      _ ≤ (d + 1) * (d + 2) ^ r + (d + 2) ^ r := by
          have hdeg : (P.GS.neighborFinset u).card ≤ d + 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le u
          have h1 : 1 ≤ (d + 2) ^ r := Nat.one_le_pow _ _ (by omega)
          have := Nat.mul_le_mul_right ((d + 2) ^ r) hdeg
          omega
      _ = (d + 2) ^ (r + 1) := by ring

end DirectedProblem

/-! ## The deterministic ball read -/

namespace PublicTable

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ}

/-- **The deterministic read in radius `r`** (algorithm.md §2, "deterministic reads in a fixed
radius are allowed"): one trial which, at a departure from the current vertex `c` (any time,
incoming dart and raw letter), draws with probability `1` the tuple listing the `G[S]`-ball
`B_r(c)` in a fixed order (`Finset.toList`).  Its report is the past type of every vertex of the
ball. -/
noncomputable def ballRead (P : DirectedProblem V d) (r : ℕ) : PublicTable V d where
  k := 1
  supp := fun _ _ _ c _ => {(P.gsBall r c).toList}
  law := fun _ _ _ c _ T => if T = (P.gsBall r c).toList then 1 else 0
  law_nonneg := by intro i t p c ℓ T; split_ifs <;> norm_num
  law_supp := by
    intro i t p c ℓ T hT
    simp only [Finset.mem_singleton] at hT
    simp [hT]
  law_sum := by intro i t p c ℓ; simp

variable (P : DirectedProblem V d) (r : ℕ)

/-- The ball read has one trial. -/
@[simp] theorem ballRead_k : (ballRead P r).k = 1 := rfl

/-- The ball read has support size `1`. -/
theorem ballRead_SuppCardLE : (ballRead P r).SuppCardLE 1 := by
  intro i t p c ℓ
  simp [ballRead]

/-- The ball read has law entries `0` or `1` (`0` bits). -/
theorem ballRead_LawBitsLE : (ballRead P r).LawBitsLE 0 := by
  intro i t p c ℓ T
  simp only [ballRead]
  split_ifs <;> simp

/-- The ball read draws tuples of length at most `(d+2)^r`. -/
theorem ballRead_TupleLenLE : (ballRead P r).TupleLenLE ((d + 2) ^ r) := by
  intro i t p c ℓ T hT
  simp only [ballRead, Finset.mem_singleton] at hT
  subst hT
  rw [Finset.length_toList]
  exact P.gsBall_card_le r c

/-- The (A2) majorant of the ball read: `J u v = e^{a (d+2)^r} 1[v ∈ B_r(u)]`. -/
noncomputable def ballReadJ (a : ℝ) : V → V → ℝ :=
  fun u v => Real.exp (a * ((d + 2) ^ r : ℕ)) * (if v ∈ P.gsBall r u then 1 else 0)

/-- **(A2) for the ball read** with any exponent `a ≥ 0`. -/
theorem ballRead_A2 {a : ℝ} (ha : 0 ≤ a) : (ballRead P r).A2 a (ballReadJ P r a) := by
  intro t p u ℓ v
  show ∑ _i : Fin 1, ∑ T ∈ ({(P.gsBall r u).toList} : Finset (List V)),
      (((if T = (P.gsBall r u).toList then 1 else 0 : ℚ)) : ℝ) * Real.exp (a * T.length) *
        (if v ∈ T then 1 else 0) ≤ _
  simp only [Fin.sum_univ_one, ballReadJ, Finset.sum_singleton, Finset.mem_toList,
    Finset.length_toList, if_true, Rat.cast_one, one_mul]
  gcongr
  exact P.gsBall_card_le r u

/-- **Row and column sums of the ball-read majorant** are at most `e^{a (d+2)^r} (d+2)^r` (columns
by symmetry of the ball relation, `mem_gsBall_comm`). -/
theorem ballReadJ_rowColBounded (a : ℝ) :
    RowColBounded (ballReadJ P r a) (Real.exp (a * ((d + 2) ^ r : ℕ)) * ((d + 2) ^ r : ℕ)) := by
  have hrow : ∀ u, ∑ v, ballReadJ P r a u v =
      Real.exp (a * ((d + 2) ^ r : ℕ)) * (P.gsBall r u).card := by
    intro u
    simp only [ballReadJ, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcard : ∀ u, (((P.gsBall r u).card : ℕ) : ℝ) ≤ (((d + 2) ^ r : ℕ) : ℝ) := fun u => by
    exact_mod_cast P.gsBall_card_le r u
  refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
  · simp only [ballReadJ]
    split_ifs <;> positivity
  · rw [hrow]
    gcongr
    exact P.gsBall_card_le r u
  · have hcol : ∑ u, ballReadJ P r a u v = ∑ u, ballReadJ P r a v u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [ballReadJ, P.mem_gsBall_comm r u v]
    rw [hcol, hrow]
    gcongr
    exact P.gsBall_card_le r v

end PublicTable

/-! ## Effective outcomes at a departure -/

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

/-- Decidable equality of trial reports (made explicit: the default instance search exceeds its
size bound on `List (V × Option (Option V × Equiv.Perm (Fin d) × Fin d))`). -/
instance _root_.CritFPTAS.TrialReport.decEq : DecidableEq (TrialReport V d) :=
  haveI : DecidableEq (V × Option (MoveType V d)) := inferInstance
  inferInstance

/-- The possible past types at an address `a`: `none` (no departure from `a` in the strict past),
or a move type `(p', ℓ')` with `p' = none` or `p'` a `G[S]`-neighbour of `a`, and any raw letter. -/
def pastTypesAt (a : V) : Finset (Option (MoveType V d)) :=
  insert none
    (((insert none ((P.GS.neighborFinset a).image some)) ×ˢ (Finset.univ : Finset (Letter d))).image
      some)

/-- Every past type lies in `pastTypesAt`. -/
theorem pastType_mem {t : ℕ} (w : Word d t) (a : V) : P.pastType w a ∈ P.pastTypesAt a := by
  rcases h : P.pastType w a with _ | ⟨p', ℓ'⟩
  · simp [pastTypesAt]
  · have hp := P.pastType_pred w a (p', ℓ') h
    simp only [pastTypesAt, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Option.some.injEq, false_or]
    refine ⟨(p', ℓ'), ?_, rfl⟩
    rcases hp with hp | ⟨x, hx, hadj⟩
    · exact Or.inl hp
    · refine Or.inr ⟨x, ?_, hx.symm⟩
      simpa using hadj

/-- **At most `q = 1 + (d+2)·|Letter d|` past types per address** ("at most `C_d` types per
vertex"). -/
theorem card_pastTypesAt_le (a : V) :
    (P.pastTypesAt a).card ≤ 1 + (d + 2) * Fintype.card (Letter d) := by
  unfold pastTypesAt
  refine (Finset.card_insert_le _ _).trans ?_
  rw [add_comm 1]
  gcongr
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ]
  gcongr
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := P.GS.neighborFinset a) (f := some)
  have h2 : (P.GS.neighborFinset a).card ≤ d + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le a
  omega

/-- The possible reports of one drawn tuple `T`: each address of `T`, in order, paired with one of
its possible past types. -/
def reportsOf : List V → Finset (TrialReport V d)
  | [] => {[]}
  | a :: T => ((P.pastTypesAt a) ×ˢ reportsOf T).image fun x => (a, x.1) :: x.2

/-- The actual report of a tuple at any history lies in `reportsOf`. -/
theorem map_pastType_mem_reportsOf {t : ℕ} (w : Word d t) :
    ∀ T : List V, T.map (fun a => (a, P.pastType w a)) ∈ P.reportsOf T
  | [] => by simp [reportsOf]
  | a :: T => by
    simp only [List.map_cons, reportsOf, Finset.mem_image, Finset.mem_product]
    exact ⟨(P.pastType w a, T.map (fun a => (a, P.pastType w a))),
      ⟨P.pastType_mem w a, map_pastType_mem_reportsOf w T⟩, rfl⟩

/-- `|reportsOf T| ≤ q^{|T|}`. -/
theorem card_reportsOf_le : ∀ T : List V,
    (P.reportsOf T).card ≤ (1 + (d + 2) * Fintype.card (Letter d)) ^ T.length
  | [] => by simp [reportsOf]
  | a :: T => by
    simp only [reportsOf, List.length_cons, pow_succ]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, mul_comm]
    exact Nat.mul_le_mul (card_reportsOf_le T) (P.card_pastTypesAt_le a)

/-- **Effective joint outcomes at a departure context `(t, p, c, ℓ)`**: all joint reports
`(reportsOf (T i))_i` of tuples `T` in the joint support.  It depends on the table only through its
supports, and on the problem only through `G[S]`-neighbourhoods. -/
def effOutcomes (𝔗 : PublicTable V d) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    Finset (Fin 𝔗.k → TrialReport V d) :=
  (Fintype.piFinset fun i => 𝔗.supp i t p c ℓ).biUnion fun T =>
    Fintype.piFinset fun i => P.reportsOf (T i)

/-- **Every joint report is an effective outcome**: for every history `w` (in particular every
live `w` whose run ends in the state with arrival `p` and current vertex `c`) and every joint tuple
`T` in the support at `(t, p, c, ℓ)`, the report `P.report w T` lies in `effOutcomes`. -/
theorem report_mem_effOutcomes (𝔗 : PublicTable V d) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) {t' : ℕ} (w : Word d t') {T : Fin 𝔗.k → List V}
    (hT : T ∈ Fintype.piFinset fun i => 𝔗.supp i t p c ℓ) :
    P.report w T ∈ P.effOutcomes 𝔗 t p c ℓ := by
  simp only [effOutcomes, Finset.mem_biUnion]
  refine ⟨T, hT, ?_⟩
  simp only [Fintype.mem_piFinset]
  intro i
  exact P.map_pastType_mem_reportsOf w (T i)

/-- The live form of `report_mem_effOutcomes`, at the departure of the history itself. -/
theorem report_mem_effOutcomes_run (𝔗 : PublicTable V d) {t : ℕ} (w : Word d t)
    {st : WalkState V} (_hst : P.run w = some st) (ℓ : Letter d) {T : Fin 𝔗.k → List V}
    (hT : T ∈ Fintype.piFinset fun i => 𝔗.supp i t st.pred st.cur ℓ) :
    P.report w T ∈ P.effOutcomes 𝔗 t st.pred st.cur ℓ :=
  P.report_mem_effOutcomes 𝔗 t st.pred st.cur ℓ w hT

/-- **Size of the effective outcome set**: with supports of at most `N` tuples of length at most
`m`, `|effOutcomes| ≤ N^k · q^{k m}` with `q = 1 + (d+2)·|Letter d|`. -/
theorem card_effOutcomes_le (𝔗 : PublicTable V d) {N m : ℕ} (hN : 𝔗.SuppCardLE N)
    (hm : 𝔗.TupleLenLE m) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (P.effOutcomes 𝔗 t p c ℓ).card ≤
      N ^ 𝔗.k * (1 + (d + 2) * Fintype.card (Letter d)) ^ (𝔗.k * m) := by
  set q := 1 + (d + 2) * Fintype.card (Letter d) with hq
  have hq1 : 1 ≤ q := by omega
  unfold effOutcomes
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t p c ℓ),
        (Fintype.piFinset fun i => P.reportsOf (T i)).card
      ≤ ∑ _T ∈ Fintype.piFinset (fun i => 𝔗.supp i t p c ℓ), q ^ (𝔗.k * m) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [Fintype.card_piFinset]
        calc ∏ i, (P.reportsOf (T i)).card ≤ ∏ _i : Fin 𝔗.k, q ^ m := by
              refine Finset.prod_le_prod' fun i _ => ?_
              refine (P.card_reportsOf_le (T i)).trans ?_
              exact Nat.pow_le_pow_right hq1
                (hm i t p c ℓ (T i) (Fintype.mem_piFinset.1 hT i))
          _ = q ^ (𝔗.k * m) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← pow_mul, mul_comm]
    _ = (Fintype.piFinset fun i => 𝔗.supp i t p c ℓ).card * q ^ (𝔗.k * m) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N ^ 𝔗.k * q ^ (𝔗.k * m) := by
        gcongr
        rw [Fintype.card_piFinset]
        calc ∏ i, (𝔗.supp i t p c ℓ).card ≤ ∏ _i : Fin 𝔗.k, N :=
              Finset.prod_le_prod' fun i _ => hN i t p c ℓ
          _ = N ^ 𝔗.k := by simp

end DirectedProblem

/-! ## Embedding of the old contact ball (`IntegDefs.InGauge`) into the table gauge

The radius-`r` view `P.ballView r st` reads the residual set `st.R` only on the `G[S]`-ball of
radius `r` around the current vertex (`ballView_congr`), and `st.R` is determined by the past types
(`mem_R_iff`): `z ∈ st.R` iff `z ∈ S`, `z` has not departed, and no departed vertex deleted `z` as
an earlier slot.  A deleting vertex is a `G[S]`-neighbour of the deleted one, so the report of the
ball read of radius `Rb ≥ r + 1` determines the view (`decodeView_eq`).  Averaging the old
matrices with the old draw law gives contractions (`embedMats_norm_le`), so every contact reading
of radius `r` is a reading of `ballRead P Rb` (`IsContactReading.exists_isTableReading`) and every
function of old gauge `N` has table gauge `N` on some ball read
(`InGauge.exists_inGaugeT_ballRead`), and on `𝔗.append (ballRead P Rb)` for every table `𝔗`.
-/

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## The residual set from past types -/

/-- The slot contents deleted by a departure from `v` entered from `p'` with raw letter `ℓ'` (the
slots in positions before the chosen one; `earlier` reads only the current vertex and arrival). -/
def earlierAt (v : V) (p' : Option V) (ℓ' : Letter d) : Finset V :=
  P.earlier ⟨∅, v, p'⟩ ℓ'.1 ℓ'.2

theorem earlier_eq_earlierAt (st : WalkState V) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    P.earlier st π i = P.earlierAt st.cur st.pred (π, i) := rfl

/-- `pastType` one step back, at a history whose prefix runs to `st0`. -/
theorem pastType_succ_of_run {t : ℕ} (w : Word d (t + 1)) {st0 : WalkState V}
    (h0 : P.run (Fin.tail w) = some st0) (z : V) :
    P.pastType w z = if st0.cur = z then some (st0.pred, w 0) else P.pastType (Fin.tail w) z := by
  simp only [pastType, h0]

/-- **The residual set is determined by the past types**: on a live history with state `st`,
`z ∈ st.R` iff `z ∈ S`, `z` has not departed, and no departed vertex deleted `z` as an earlier
slot. -/
theorem mem_R_iff : ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st → ∀ z,
    (z ∈ st.R ↔ z ∈ P.S ∧ P.pastType w z = none ∧
      ∀ v (m : MoveType V d), P.pastType w v = some m → z ∉ P.earlierAt v m.1 m.2)
  | 0, w, st, h, z => by
    simp only [run, Option.some.injEq] at h
    subst h
    simp [pastType]
  | t + 1, w, st, h, z => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have h' := h
    rw [hw, run_ext] at h'
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    have IH := mem_R_iff (Fin.tail w) st0 h0
    have I0 := P.run_inv (Fin.tail w) st0 h0
    have hcur : P.pastType (Fin.tail w) st0.cur = none := ((IH st0.cur).1 I0.cur_mem).2.1
    simp only [P.pastType_succ_of_run w h0]
    by_cases hz : st0.cur = z
    · subst hz
      simp
    · simp only [hz, if_false, Finset.mem_sdiff, Finset.mem_erase, ne_eq, Ne.symm hz,
        not_false_eq_true, true_and]
      rw [IH z, P.earlier_eq_earlierAt]
      constructor
      · rintro ⟨⟨hS, hn, hall⟩, he⟩
        refine ⟨hS, hn, fun v m hv => ?_⟩
        by_cases hvc : st0.cur = v
        · subst hvc
          simp only [if_true, Option.some.injEq] at hv
          subst hv
          exact he
        · simp only [hvc, if_false] at hv
          exact hall v m hv
      · rintro ⟨hS, hn, hall⟩
        refine ⟨⟨hS, hn, fun v m hv => ?_⟩, ?_⟩
        · by_cases hvc : st0.cur = v
          · subst hvc
            rw [hcur] at hv
            cases hv
          · have := hall v m (by simp only [hvc, if_false]; exact hv)
            exact this
        · have := hall st0.cur (st0.pred, w 0) (by simp)
          exact this

/-! ## Locality of the forward exploration -/

section Ball

variable [Fintype V]

theorem gsBall_mono {k k' : ℕ} (hk : k ≤ k') (c : V) : P.gsBall k c ⊆ P.gsBall k' c := by
  intro z hz
  obtain ⟨p, hp⟩ := (P.mem_gsBall_iff k c z).1 hz
  exact (P.mem_gsBall_iff k' c z).2 ⟨p, hp.trans hk⟩

theorem mem_gsBall_succ_of_adj {k : ℕ} {c v u : V} (hv : v ∈ P.gsBall k c) (h : P.GS.Adj v u) :
    u ∈ P.gsBall (k + 1) c := by
  obtain ⟨p, hp⟩ := (P.mem_gsBall_iff k c v).1 hv
  exact (P.mem_gsBall_iff (k + 1) c u).2 ⟨p.concat h, by simp; omega⟩

/-- **The forward exploration is local**: two residual sets inside `S` that agree on the
`G[S]`-ball of radius `r'` around `c` give the same exploration from any `v ∈ S ∩ B_k(c)` along
slot paths of length `≤ r' - k`. -/
theorem seen_congr {R₁ R₂ : Finset V} (h₁ : R₁ ⊆ P.S) (h₂ : R₂ ⊆ P.S) {c : V} {r' : ℕ}
    (hR : ∀ z ∈ P.gsBall r' c, z ∈ R₁ ↔ z ∈ R₂) :
    ∀ (q : List (Fin d)) (v : V) (p : Option V) (k : ℕ), v ∈ P.S → v ∈ P.gsBall k c →
      q.length + k ≤ r' → P.seen R₁ v p q = P.seen R₂ v p q
  | [], v, p, k, _, _, _ => rfl
  | j :: rest, v, p, k, hvS, hvB, hlen => by
    simp only [List.length_cons] at hlen
    rcases hs : P.slots v p j with _ | u
    · simp only [seen, hs]
    · have hadj := (P.slot_adj v p j u hs).1
      by_cases huS : u ∈ P.S
      · have huB : u ∈ P.gsBall (k + 1) c := P.mem_gsBall_succ_of_adj hvB ⟨hadj, hvS, huS⟩
        have hiff := hR u (P.gsBall_mono (by omega) c huB)
        by_cases hu1 : u ∈ R₁
        · have hu2 := hiff.1 hu1
          simp only [seen, hs, hu1, hu2, if_true]
          exact seen_congr h₁ h₂ hR rest u (some v) (k + 1) huS huB (by omega)
        · have hu2 : u ∉ R₂ := fun h => hu1 (hiff.2 h)
          simp only [seen, hs, hu1, hu2, if_false]
      · have hu1 : u ∉ R₁ := fun h => huS (h₁ h)
        have hu2 : u ∉ R₂ := fun h => huS (h₂ h)
        simp only [seen, hs, hu1, hu2, if_false]

/-- The radius-`r` view depends on the residual set only through the `G[S]`-ball of radius `r`
around the current vertex (for a current vertex in `S` and residual sets inside `S`). -/
theorem ballView_congr (r : ℕ) {R₁ R₂ : Finset V} (h₁ : R₁ ⊆ P.S) (h₂ : R₂ ⊆ P.S) {c : V}
    (hc : c ∈ P.S) (p : Option V) (hR : ∀ z ∈ P.gsBall r c, z ∈ R₁ ↔ z ∈ R₂) :
    P.ballView r ⟨R₁, c, p⟩ = P.ballView r ⟨R₂, c, p⟩ := by
  have key : ∀ sp : SlotPath d r, P.seen R₁ c p (List.ofFn sp.2) = P.seen R₂ c p (List.ofFn sp.2) :=
    fun sp => P.seen_congr h₁ h₂ hR (List.ofFn sp.2) c p 0 hc (P.mem_gsBall_self 0 c)
      (by simp only [List.length_ofFn]; have := sp.1.isLt; omega)
  simp only [ballView, key]

/-! ## Decoding the residual set from a ball read -/

/-- The vertices deleted as earlier slots by the departures listed in a report. -/
def delSet (o : TrialReport V d) : Finset V :=
  o.toFinset.biUnion fun e => e.2.elim ∅ fun m => P.earlierAt e.1 m.1 m.2

omit [Fintype V] in
theorem mem_delSet {o : TrialReport V d} {z : V} :
    z ∈ P.delSet o ↔ ∃ e ∈ o, ∃ m : MoveType V d, e.2 = some m ∧ z ∈ P.earlierAt e.1 m.1 m.2 := by
  simp only [delSet, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, hz⟩
    rcases hm : e.2 with _ | m
    · simp [hm] at hz
    · exact ⟨e, he, m, hm, by simpa [hm] using hz⟩
  · rintro ⟨e, he, m, hm, hz⟩
    exact ⟨e, he, by simpa [hm] using hz⟩

/-- **The residual set decoded from a report**: the vertices of `S` reported with empty past
type, minus those deleted as earlier slots by a reported departure. -/
def decodeR (o : TrialReport V d) : Finset V :=
  (P.S.filter fun z => (z, (none : Option (MoveType V d))) ∈ o) \ P.delSet o

omit [Fintype V] in
theorem decodeR_subset (o : TrialReport V d) : P.decodeR o ⊆ P.S := fun _ hz =>
  (Finset.mem_filter.1 (Finset.mem_sdiff.1 hz).1).1

omit [Fintype V] in
/-- A departed vertex lies in `S`. -/
theorem mem_S_of_pastType {t : ℕ} (w : Word d t) {v : V} {m : MoveType V d}
    (h : P.pastType w v = some m) : v ∈ P.S := by
  obtain ⟨t', h', st, hst, hc, -⟩ := P.pastType_eq_some w v m h
  have I := P.run_inv h' st hst
  rw [← hc]
  exact I.sub I.cur_mem

omit [Fintype V] in
/-- A vertex deleted as an earlier slot of a departure from `v` is a slot content of `v`, hence
`G`-adjacent to `v`. -/
theorem adj_of_mem_earlierAt {v z : V} {p' : Option V} {ℓ' : Letter d}
    (h : z ∈ P.earlierAt v p' ℓ') : P.G.Adj v z := by
  obtain ⟨j, -, hj⟩ := P.mem_earlier.1 h
  exact (P.slot_adj _ _ _ _ hj).1

/-- **Decoding is exact on the ball**: if the report lists the past types of the `G[S]`-ball of
radius `Rb` around the current vertex `c` of a live history, then the decoded residual set agrees
with the true one on the ball of radius `r` whenever `r + 1 ≤ Rb` (a deleting departure is a
`G[S]`-neighbour of the deleted vertex). -/
theorem mem_decodeR_iff {t : ℕ} (w : Word d t) {st : WalkState V} (hst : P.run w = some st)
    {r Rb : ℕ} (hr : r + 1 ≤ Rb) {z : V} (hz : z ∈ P.gsBall r st.cur) :
    z ∈ P.decodeR ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a)) ↔ z ∈ st.R := by
  set o := (P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a) with ho
  have hmemo : ∀ e ∈ o, e.2 = P.pastType w e.1 := by
    intro e he
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
    rfl
  have hzRb : z ∈ P.gsBall Rb st.cur := P.gsBall_mono (by omega) _ hz
  rw [P.mem_R_iff w st hst z]
  simp only [decodeR, Finset.mem_sdiff, Finset.mem_filter, P.mem_delSet]
  constructor
  · rintro ⟨⟨hS, hn⟩, hdel⟩
    refine ⟨hS, ?_, fun v m hv hzv => hdel ?_⟩
    · have := hmemo _ hn
      exact this.symm
    · have hadj := P.adj_of_mem_earlierAt hzv
      have hvS := P.mem_S_of_pastType w hv
      have hvB : v ∈ P.gsBall (r + 1) st.cur :=
        P.mem_gsBall_succ_of_adj hz ⟨hadj.symm, hS, hvS⟩
      refine ⟨(v, P.pastType w v), ?_, m, hv, hzv⟩
      exact List.mem_map.2 ⟨v, Finset.mem_toList.2 (P.gsBall_mono hr _ hvB), rfl⟩
  · rintro ⟨hS, hn, hall⟩
    refine ⟨⟨hS, ?_⟩, ?_⟩
    · rw [← hn]
      exact List.mem_map.2 ⟨z, Finset.mem_toList.2 hzRb, rfl⟩
    · rintro ⟨e, he, m, hm, hze⟩
      exact hall e.1 m ((hmemo e he).symm.trans hm) hze

/-- **The view decoded from a ball read**: the radius-`r` view of the state with the decoded
residual set, current vertex `c` and arrival `p`. -/
def decodeView (r : ℕ) (p : Option V) (c : V) (o : TrialReport V d) : BallView d r :=
  P.ballView r ⟨P.decodeR o, c, p⟩

/-- **The ball read of radius `Rb ≥ r + 1` determines the radius-`r` view** at every live
history. -/
theorem decodeView_eq {t : ℕ} (w : Word d t) {st : WalkState V} (hst : P.run w = some st)
    {r Rb : ℕ} (hr : r + 1 ≤ Rb) :
    P.decodeView r st.pred st.cur ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a)) =
      P.ballView r st := by
  have I := P.run_inv w st hst
  unfold decodeView
  rw [P.ballView_congr r (P.decodeR_subset _) I.sub (I.sub I.cur_mem) st.pred
    (fun z hz => P.mem_decodeR_iff w hst hr hz)]

end Ball

end DirectedProblem

/-! ## Embedding of the old contact ball -/

section Embed

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

/-- The table matrices simulating a radius-`r` contact reading on the ball read of radius `Rb`:
decode the view from the report and average the old matrices with the old draw law. -/
noncomputable def embedMats (r Rb : ℕ) {α E : Type} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : BallView d r → Letter d → α → E →L[ℝ] E)
    (law : BallView d r → Letter d → α → ℝ) : TableMats V d (PublicTable.ballRead P Rb).k E :=
  fun _ p c ℓ o =>
    ∑ a, law (P.decodeView r p c (o ⟨0, Nat.one_pos⟩)) ℓ a •
      M (P.decodeView r p c (o ⟨0, Nat.one_pos⟩)) ℓ a

theorem embedMats_norm_le (r Rb : ℕ) {α E : Type} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : BallView d r → Letter d → α → E →L[ℝ] E}
    {law : BallView d r → Letter d → α → ℝ} (hM : ∀ view ℓ a, ‖M view ℓ a‖ ≤ 1)
    (hlaw : ∀ view ℓ, (∀ a, 0 ≤ law view ℓ a) ∧ ∑ a, law view ℓ a ≤ 1) (t : ℕ) (p : Option V)
    (c : V) (ℓ : Letter d) (o : Fin (PublicTable.ballRead P Rb).k → TrialReport V d) :
    ‖embedMats P r Rb M law t p c ℓ o‖ ≤ 1 := by
  set view := P.decodeView r p c (o ⟨0, Nat.one_pos⟩)
  calc ‖∑ a, law view ℓ a • M view ℓ a‖ ≤ ∑ a, ‖law view ℓ a • M view ℓ a‖ := norm_sum_le _ _
    _ = ∑ a, law view ℓ a * ‖M view ℓ a‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hlaw _ ℓ).1 a)]
    _ ≤ ∑ a, law view ℓ a * 1 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hM _ ℓ a) ((hlaw _ ℓ).1 a)
    _ = ∑ a, law view ℓ a := by simp
    _ ≤ 1 := (hlaw _ ℓ).2

/-- **One step of the simulating table reading equals the local step.** -/
theorem tableStep_embed (r Rb : ℕ) (hr : r + 1 ≤ Rb) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : BallView d r → Letter d → α → E →L[ℝ] E)
    (law : BallView d r → Letter d → α → ℝ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    tableStep P (PublicTable.ballRead P Rb) (embedMats P r Rb M law) w ℓ =
      localStep P r M law w ℓ := by
  rcases hst : P.run w with _ | st
  · simp only [tableStep, localStep, hst]
  · simp only [tableStep, localStep, hst]
    have hsupp : (Fintype.piFinset fun i => (PublicTable.ballRead P Rb).supp i t st.pred st.cur ℓ) =
        {fun _ => (P.gsBall Rb st.cur).toList} :=
      Fintype.piFinset_singleton (fun _ => (P.gsBall Rb st.cur).toList)
    rw [hsupp, Finset.sum_singleton]
    have hlaw : ∏ i : Fin (PublicTable.ballRead P Rb).k,
        (((PublicTable.ballRead P Rb).law i t st.pred st.cur ℓ (P.gsBall Rb st.cur).toList : ℚ) : ℝ)
          = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [PublicTable.ballRead]
    rw [hlaw, one_smul]
    simp only [embedMats]
    have key : P.decodeView r st.pred st.cur
        (P.report w (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList)
          ⟨0, Nat.one_pos⟩) = P.ballView r st := P.decodeView_eq w hst hr
    rw [key]

theorem tableAgg_embed (r Rb : ℕ) (hr : r + 1 ≤ Rb) {α E : Type} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
    (M : BallView d r → Letter d → α → E →L[ℝ] E) (law : BallView d r → Letter d → α → ℝ) :
    ∀ (t : ℕ) (w : Word d t),
      tableAgg P (PublicTable.ballRead P Rb) u (embedMats P r Rb M law) t w =
        localAgg P r u M law t w
  | 0, _ => rfl
  | t + 1, w => by
    rw [tableAgg, localAgg, tableStep_embed P r Rb hr, tableAgg_embed r Rb hr u M law t]

/-- **A contact reading of radius `r` is a reading of every ball read of radius `≥ r + 1`.** -/
theorem IsContactReading.exists_isTableReading {g : Fn d} (h : IsContactReading P g) :
    ∃ r : ℕ, ∀ Rb, r + 1 ≤ Rb → IsTableReading P (PublicTable.ballRead P Rb) g := by
  obtain ⟨r, α, E, hα, i1, i2, u, v, M, law, hu, hv, hM, hlaw, hg⟩ := h
  refine ⟨r, fun Rb hr => ⟨E, i1, i2, u, v, embedMats P r Rb M law, hu, hv,
    fun t p c ℓ o => embedMats_norm_le P r Rb hM hlaw t p c ℓ o, fun t w => ?_⟩⟩
  rw [hg, tableAgg_embed P r Rb hr]

/-- **Embedding of the old class (stretch item (8))**: a function of old gauge `N`
(`IntegDefs.InGauge`, view-indexed contact readings) has table gauge `N` on the ball read of some
radius `Rb`, hence on `𝔗.append (ballRead P Rb)` for every table `𝔗`. -/
theorem InGauge.exists_inGaugeT_ballRead {N : ℝ} {f : Fn d} (h : InGauge P N f) :
    ∃ Rb : ℕ, InGaugeT P (PublicTable.ballRead P Rb) N f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  choose r hr using fun i => IsContactReading.exists_isTableReading P (hg i)
  refine ⟨Finset.univ.sup fun i => r i + 1, ι, hι, c, g, hc, fun i => hr i _ ?_, hf⟩
  exact Finset.le_sup (f := fun i => r i + 1) (Finset.mem_univ i)

/-- The embedding with any further table in front: `InGauge P N f → ∃ Rb,
InGaugeT P (𝔗.append (ballRead P Rb)) N f`. -/
theorem InGauge.exists_inGaugeT_append_ballRead (𝔗 : PublicTable V d) {N : ℝ} {f : Fn d}
    (h : InGauge P N f) :
    ∃ Rb : ℕ, InGaugeT P (𝔗.append (PublicTable.ballRead P Rb)) N f := by
  obtain ⟨Rb, hRb⟩ := InGauge.exists_inGaugeT_ballRead P h
  exact ⟨Rb, hRb.lift_right⟩

end Embed

end CritFPTAS
