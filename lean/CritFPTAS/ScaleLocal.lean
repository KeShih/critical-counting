import CritFPTAS.ScaleDefs
import CritFPTAS.ScaleLemma1
import CritFPTAS.Walks
import CritFPTAS.WalksCycle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# HYP-M specification, part 3: locality, the bare walk and the damping (graph level)

Sources: `proof/scale.md` line 146–158 (the "fixed-radius rule"), lines 71 (far rows), 254–277
(§6), `proof/algorithm.md` §§1–3, `paper/parts/products.tex` lines 66–77 (local rules, (eq:damping)),
`proof/walks.md` §2 ((14), (15)).

## Local rules (design requirement 2)

A **radius-`r` view** of a walk state `(R, v, p)` (residual set, current vertex, arrival vertex) is
the forward exploration of the residual graph by slot paths of length `≤ r` from `(v, p)`: for each
slot path it records whether the end is `missing` (empty slot), `absent` (a vertex outside `R`:
never in the problem, erased by an earlier slot deletion, or already departed), `present`, or
`blocked` (an earlier step was missing or absent, so nothing beyond it is visible), and which
present ends coincide. Slot labels are the static slot indices `Fin d` of the directed problem.

`BallView d r` is a **finite type** (`Fintype`), independent of the vertex type. A local rule of
radius `r` is a table `LocalTable d r = BallView d r → Letter d → ℚ`, i.e. finitely many rationals,
and the step factor it induces on a directed problem is
`tableFactor tab t w ℓ = tab(view_r(state of w), ℓ)` on live moves and `1` on failed moves.

* Restrictive: the factor at `(w, ℓ)` is a function of `(view_r, ℓ)` only (by construction), so it
  cannot depend on vertex names, on the graph outside the radius-`r` forward ball, on the time, or
  on Gibbs probabilities. A single table serves all graphs and all `n`.
* Usable by HYP-FIT: membership in the residual set inside the ball is a deterministic function of
  the static graph and of the records (raw letters) of earlier departures at distance `≤ r + 1`, so
  `D/U` is a contact product with fixed-radius deterministic reads (algorithm.md §2, (A2)).
* No smuggling: the only information about the past is the residual status inside the ball, which
  is exactly what the walk itself sees; the source's rules (`J_N`, truncated recursions) factor
  through the view (`far_local`, `zTrunc_local`, `lW_local`).

The damping `U` of §6 is **not** a local rule: its factor also contains the per-vertex scalar
`D⁺(v)` (approximate cycle sum, a global but fixed quantity of the graph). It is a contact product
because per-vertex scalars are allowed in the contact ball (products.tex line 75).
-/

namespace CritFPTAS

open Finset

/-! ## Views and tables -/

/-- What the forward exploration sees at the end of a slot path. -/
inductive SlotSeen
  | blocked
  | missing
  | absent
  | present
  deriving DecidableEq

instance : Fintype SlotSeen :=
  ⟨{.blocked, .missing, .absent, .present}, by intro x; cases x <;> simp⟩

/-- Slot paths of length `≤ r` (first step first). -/
abbrev SlotPath (d r : ℕ) := Σ k : Fin (r + 1), (Fin k → Fin d)

/-- The radius-`r` view: what is seen at the end of each slot path, and which present ends
coincide. A finite type. -/
abbrev BallView (d r : ℕ) := (SlotPath d r → SlotSeen) × (SlotPath d r → SlotPath d r → Bool)

example (d r : ℕ) : Fintype (BallView d r) := inferInstance

/-- A local rule of radius `r`: one rational per view and letter. -/
abbrev LocalTable (d r : ℕ) := BallView d r → Letter d → ℚ

/-- Both the factors and their reciprocals are bounded by `Cb`. -/
def TableBounded {d r : ℕ} (tab : LocalTable d r) (Cb : ℝ) : Prop :=
  ∀ v ℓ, Cb⁻¹ ≤ ((tab v ℓ : ℚ) : ℝ) ∧ ((tab v ℓ : ℚ) : ℝ) ≤ Cb

/-- The end of a slot path, keeping the vertex. -/
inductive Seen (V : Type*)
  | blocked
  | missing
  | absent
  | present (x : V)

/-- Forget the vertex. -/
def Seen.forget {V : Type*} : Seen V → SlotSeen
  | .blocked => .blocked
  | .missing => .missing
  | .absent => .absent
  | .present _ => .present

/-- Two present ends at the same vertex. -/
def Seen.same {V : Type*} [DecidableEq V] : Seen V → Seen V → Bool
  | .present x, .present y => decide (x = y)
  | _, _ => false

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Forward exploration of the residual set `R` from `v` entered from `p` along a slot path. -/
def seen (R : Finset V) : V → Option V → List (Fin d) → Seen V
  | v, _, [] => .present v
  | v, p, j :: rest =>
    match P.slots v p j with
    | none => if rest = [] then .missing else .blocked
    | some u =>
      if u ∈ R then seen R u (some v) rest else if rest = [] then .absent else .blocked

/-- The radius-`r` view of a walk state. -/
def ballView (r : ℕ) (st : WalkState V) : BallView d r :=
  (fun p => (P.seen st.R st.cur st.pred (List.ofFn p.2)).forget,
   fun p p' => Seen.same (P.seen st.R st.cur st.pred (List.ofFn p.2))
     (P.seen st.R st.cur st.pred (List.ofFn p'.2)))

/-- The step factor induced by a local table: the table value on live moves, `1` on failed moves
and on dead histories. -/
noncomputable def tableFactor {r : ℕ} (tab : LocalTable d r) : Factor d := fun _ w ℓ =>
  match P.run w with
  | some st => if (P.step st ℓ).isSome then ((tab (P.ballView r st) ℓ : ℚ) : ℝ) else 1
  | none => 1

/-- The live predicate of the walk as a `LiveP`. -/
def liveP : LiveP d := fun _ w => P.live w

/-! ## Tracking walk states through the exploration (used by `view_agree`, `far_regular_ball`) -/

/-- Follow a slot path through present vertices, returning the end vertex and its arrival
vertex (`none` as soon as a step is missing or absent). -/
def seenSt (R : Finset V) : V → Option V → List (Fin d) → Option (V × Option V)
  | v, p, [] => some (v, p)
  | v, p, j :: rest =>
    match P.slots v p j with
    | none => none
    | some u => if u ∈ R then seenSt R u (some v) rest else none

/-- What is seen one step beyond a fully present path ending at `x` entered from `y`. -/
def nextSeen (R : Finset V) (x : V) (y : Option V) (j : Fin d) : Seen V :=
  match P.slots x y j with
  | none => .missing
  | some u => if u ∈ R then .present u else .absent

theorem loc_seen_append (R : Finset V) : ∀ (v : V) (p : Option V) (q : List (Fin d)) (j : Fin d),
    P.seen R v p (q ++ [j]) = match P.seenSt R v p q with
      | none => .blocked
      | some (x, y) => P.nextSeen R x y j
  | v, p, [], j => by
    simp only [List.nil_append, seen, seenSt, nextSeen]
    cases P.slots v p j with
    | none => simp
    | some u => by_cases hu : u ∈ R <;> simp [hu]
  | v, p, k :: rest, j => by
    simp only [List.cons_append, seen, seenSt]
    cases hk : P.slots v p k with
    | none => simp
    | some u =>
      by_cases hu : u ∈ R
      · simp only [hu, if_true]; exact loc_seen_append R u (some v) rest j
      · simp [hu]

theorem loc_seen_present_iff (R : Finset V) : ∀ (v : V) (p : Option V) (q : List (Fin d)) (x : V),
    P.seen R v p q = .present x ↔ ∃ y, P.seenSt R v p q = some (x, y)
  | v, p, [], x => by
    simp only [seen, seenSt, Seen.present.injEq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨p, rfl, rfl⟩
    · rintro ⟨y, rfl, -⟩; rfl
  | v, p, j :: rest, x => by
    simp only [seen, seenSt]
    cases hj : P.slots v p j with
    | none =>
      simp only [reduceCtorEq, exists_false, iff_false]
      split_ifs <;> simp
    | some u =>
      by_cases hu : u ∈ R
      · simp only [hu, if_true]; exact loc_seen_present_iff R u (some v) rest x
      · simp only [hu, if_false, reduceCtorEq, exists_false, iff_false]
        split_ifs <;> simp

theorem loc_seenSt_append (R : Finset V) : ∀ (v : V) (p : Option V) (q : List (Fin d)) (j : Fin d),
    P.seenSt R v p (q ++ [j]) = (P.seenSt R v p q).bind (fun xy =>
      match P.slots xy.1 xy.2 j with
      | none => none
      | some u => if u ∈ R then some (u, some xy.1) else none)
  | v, p, [], j => by
    simp only [List.nil_append, seenSt, Option.bind_some]
  | v, p, k :: rest, j => by
    simp only [List.cons_append, seenSt]
    cases hk : P.slots v p k with
    | none => rfl
    | some u =>
      by_cases hu : u ∈ R
      · simp only [hu, if_true]; exact loc_seenSt_append R u (some v) rest j
      · simp [hu]

/-- A derived walk state `st` of the walk started at `st₀`: its current vertex is the end of the
slot path `p` (with the right arrival vertex) and its residual set is `st₀.R` minus the present
ends of the slot paths in `L`. -/
structure Track (st₀ st : WalkState V) (p : List (Fin d)) (L : List (List (Fin d))) : Prop where
  pos : P.seenSt st₀.R st₀.cur st₀.pred p = some (st.cur, st.pred)
  res : ∀ x, x ∈ st.R ↔ x ∈ st₀.R ∧ ∀ q ∈ L, P.seen st₀.R st₀.cur st₀.pred q ≠ .present x

theorem loc_track_start (st₀ : WalkState V) : P.Track st₀ st₀ [] [] :=
  ⟨rfl, fun x => by simp⟩

/-- The paths of the earlier slots of the letter `(π, i)` at the end of `p`. -/
def earlierPaths (p : List (Fin d)) (π : Equiv.Perm (Fin d)) (i : Fin d) : List (List (Fin d)) :=
  ((List.finRange d).filter (fun j => decide (j < i))).map (fun j => p ++ [π j])

theorem loc_mem_earlierPaths {p q : List (Fin d)} {π : Equiv.Perm (Fin d)} {i : Fin d} :
    q ∈ earlierPaths p π i ↔ ∃ j, j < i ∧ q = p ++ [π j] := by
  simp only [earlierPaths, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Liveness of a move from a tracked state, in terms of the exploration from `st₀`. -/
theorem loc_track_live {st₀ st : WalkState V} {p : List (Fin d)} {L : List (List (Fin d))}
    (h : P.Track st₀ st p L) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    (P.step st (π, i)).isSome = true ↔
      ∃ u, P.seen st₀.R st₀.cur st₀.pred (p ++ [π i]) = .present u ∧
        ∀ q ∈ L, P.seen st₀.R st₀.cur st₀.pred q ≠ .present u := by
  rw [loc_seen_append, h.pos]
  simp only [step, nextSeen]
  cases hs : P.slots st.cur st.pred (π i) with
  | none => simp
  | some u =>
    simp only
    constructor
    · intro hl
      have hu : u ∈ st.R := by
        by_contra hc; simp [hc] at hl
      have := (h.res u).1 hu
      exact ⟨u, by simp [this.1], this.2⟩
    · rintro ⟨u', hu', hL⟩
      by_cases hR : u ∈ st₀.R
      · simp only [hR, if_true, Seen.present.injEq] at hu'
        subst hu'
        have : u ∈ st.R := (h.res u).2 ⟨hR, hL⟩
        simp [this]
      · simp [hR] at hu'

/-- The tracked state of a live child. -/
theorem loc_track_step {st₀ st st' : WalkState V} {p : List (Fin d)} {L : List (List (Fin d))}
    (h : P.Track st₀ st p L) (π : Equiv.Perm (Fin d)) (i : Fin d)
    (hst : P.step st (π, i) = some st') :
    P.Track st₀ st' (p ++ [π i]) (L ++ p :: earlierPaths p π i) := by
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hst
  have hu0 : u ∈ st₀.R := ((h.res u).1 huR).1
  refine ⟨?_, ?_⟩
  · rw [loc_seenSt_append, h.pos]
    simp only [Option.bind_some, hu, hu0, if_true]
  · intro x
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_append, List.mem_cons]
    rw [h.res x]
    have hcur : ∀ y, P.seen st₀.R st₀.cur st₀.pred p = .present y ↔ y = st.cur := by
      intro y
      rw [loc_seen_present_iff, h.pos]
      simp [eq_comm]
    have hearl : x ∈ st₀.R → (x ∈ P.earlier st π i ↔
        ∃ q ∈ earlierPaths p π i, P.seen st₀.R st₀.cur st₀.pred q = .present x) := by
      intro hx
      rw [P.mem_earlier]
      constructor
      · rintro ⟨j, hj, hjx⟩
        refine ⟨p ++ [π j], loc_mem_earlierPaths.2 ⟨j, hj, rfl⟩, ?_⟩
        rw [loc_seen_append, h.pos]
        simp [nextSeen, hjx, hx]
      · rintro ⟨q, hq, hqx⟩
        obtain ⟨j, hj, rfl⟩ := loc_mem_earlierPaths.1 hq
        rw [loc_seen_append, h.pos] at hqx
        simp only [nextSeen] at hqx
        refine ⟨j, hj, ?_⟩
        cases hs : P.slots st.cur st.pred (π j) with
        | none => simp [hs] at hqx
        | some v =>
          rw [hs] at hqx
          by_cases hv : v ∈ st₀.R
          · simp only [hv, if_true, Seen.present.injEq] at hqx; rw [hqx]
          · simp [hv] at hqx
    constructor
    · rintro ⟨⟨hne, hx0, hL⟩, hne2⟩
      refine ⟨hx0, fun q hq => ?_⟩
      rcases hq with hq | hq | hq
      · exact hL q hq
      · subst hq; intro hc; exact hne ((hcur x).1 hc)
      · intro hc; exact hne2 ((hearl hx0).2 ⟨q, hq, hc⟩)
    · rintro ⟨hx0, hL⟩
      refine ⟨⟨fun hc => hL p (Or.inr (Or.inl rfl)) ((hcur x).2 hc), hx0,
        fun q hq => hL q (Or.inl hq)⟩, fun hc => ?_⟩
      obtain ⟨q, hq, hqx⟩ := (hearl hx0).1 hc
      exact hL q (Or.inr (Or.inr hq)) hqx

/-- The liveness condition is a property of the view. -/
theorem loc_live_iff_view {R : Finset V} {v : V} {pv : Option V} (q : List (Fin d))
    (L : List (List (Fin d))) :
    (∃ u, P.seen R v pv q = .present u ∧ ∀ q' ∈ L, P.seen R v pv q' ≠ .present u) ↔
      (P.seen R v pv q).forget = .present ∧
        ∀ q' ∈ L, Seen.same (P.seen R v pv q) (P.seen R v pv q') = false := by
  cases h : P.seen R v pv q with
  | present u =>
    simp only [Seen.present.injEq, exists_eq_left', Seen.forget, true_and]
    refine forall₂_congr fun q' _ => ?_
    cases P.seen R v pv q' <;> simp [Seen.same, eq_comm]
  | blocked => simp [Seen.forget]
  | missing => simp [Seen.forget]
  | absent => simp [Seen.forget]

/-- Agreement of the liveness structure of two tracked states whose starting views agree on all
slot paths of length `≤ r`. -/
theorem loc_agree_of_track (hd : 2 ≤ d) {V' : Type*} [DecidableEq V'] (P' : DirectedProblem V' d)
    (r : ℕ) (st₀ : WalkState V) (st₀' : WalkState V')
    (hv : ∀ q : List (Fin d), q.length ≤ r →
      (P.seen st₀.R st₀.cur st₀.pred q).forget = (P'.seen st₀'.R st₀'.cur st₀'.pred q).forget)
    (hsame : ∀ q q' : List (Fin d), q.length ≤ r → q'.length ≤ r →
      Seen.same (P.seen st₀.R st₀.cur st₀.pred q) (P.seen st₀.R st₀.cur st₀.pred q') =
        Seen.same (P'.seen st₀'.R st₀'.cur st₀'.pred q) (P'.seen st₀'.R st₀'.cur st₀'.pred q')) :
    ∀ (k t t' : ℕ) (w : Word d t) (w' : Word d t') (st : WalkState V) (st' : WalkState V')
      (p : List (Fin d)) (L : List (List (Fin d))), P.run w = some st → P'.run w' = some st' →
      P.Track st₀ st p L → P'.Track st₀' st' p L → p.length + k ≤ r → (∀ q ∈ L, q.length ≤ r) →
      DeletionTree.Agree (P.toTree hd) (P'.toTree hd) k w w'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, t, t', w, w', st, st', p, L, hst, hst', htr, htr', hlen, hL => by
    intro ℓ
    obtain ⟨π, i⟩ := ℓ
    have hrun : P.run (ext w (π, i)) = P.step st (π, i) := by rw [P.run_ext, hst]; rfl
    have hrun' : P'.run (ext w' (π, i)) = P'.step st' (π, i) := by rw [P'.run_ext, hst']; rfl
    have hlive : (P.toTree hd).live (ext w (π, i)) ↔ (P.step st (π, i)).isSome = true := by
      show P.live _ ↔ _; unfold DirectedProblem.live; rw [hrun]
    have hlive' : (P'.toTree hd).live (ext w' (π, i)) ↔ (P'.step st' (π, i)).isSome = true := by
      show P'.live _ ↔ _; unfold DirectedProblem.live; rw [hrun']
    have hp1 : (p ++ [π i]).length ≤ r := by simp; omega
    have hiff : (P.toTree hd).live (ext w (π, i)) ↔ (P'.toTree hd).live (ext w' (π, i)) := by
      rw [hlive, hlive', P.loc_track_live htr, P'.loc_track_live htr', P.loc_live_iff_view,
        P'.loc_live_iff_view, hv _ hp1]
      refine and_congr Iff.rfl (forall₂_congr fun q hq => ?_)
      rw [hsame _ _ hp1 (hL q hq)]
    refine ⟨hiff, fun hl => ?_⟩
    have hl' := hiff.1 hl
    rw [hlive] at hl
    rw [hlive'] at hl'
    obtain ⟨stc, hstc⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨stc', hstc'⟩ := Option.isSome_iff_exists.1 hl'
    refine loc_agree_of_track hd P' r st₀ st₀' hv hsame k _ _ _ _ stc stc' (p ++ [π i])
      (L ++ p :: earlierPaths p π i) (by rw [hrun, hstc]) (by rw [hrun', hstc'])
      (P.loc_track_step htr π i hstc) (P'.loc_track_step htr' π i hstc') (by simp; omega) ?_
    intro q hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hL q hq
    · omega
    · obtain ⟨j, _, rfl⟩ := loc_mem_earlierPaths.1 hq
      simp; omega

/-- A list of length `≤ r` as a slot path of the view. -/
def toSlotPath {r : ℕ} (q : List (Fin d)) (hq : q.length ≤ r) : SlotPath d r :=
  ⟨⟨q.length, Nat.lt_succ_of_le hq⟩, fun i => q.get i⟩

theorem loc_ofFn_toSlotPath {r : ℕ} (q : List (Fin d)) (hq : q.length ≤ r) :
    List.ofFn (toSlotPath q hq).2 = q := List.ofFn_get q

/-! ## Locality of the source's rules (sanity nodes) -/

/-- **LOC-VIEW.** Equal radius-`r` views of two live states (possibly on different vertex types)
give the same liveness structure of all continuations of length `≤ r`: the walk's own deletions
(current vertex and earlier slots) are vertices of the ball, identified through the coincidence
relation, and the residual status of every target is recorded. -/
theorem view_agree (hd : 2 ≤ d) {r : ℕ} {V' : Type*} [DecidableEq V'] (P' : DirectedProblem V' d)
    {t t' : ℕ} (w : Word d t) (w' : Word d t') (st : WalkState V) (st' : WalkState V')
    (hst : P.run w = some st) (hst' : P'.run w' = some st')
    (hv : P.ballView r st = P'.ballView r st') :
    DeletionTree.Agree (P.toTree hd) (P'.toTree hd) r w w' := by
  have h1 : ∀ q : List (Fin d), q.length ≤ r →
      (P.seen st.R st.cur st.pred q).forget = (P'.seen st'.R st'.cur st'.pred q).forget := by
    intro q hq
    have := congrFun (congrArg Prod.fst hv) (toSlotPath q hq)
    simpa only [ballView, loc_ofFn_toSlotPath] using this
  have h2 : ∀ q q' : List (Fin d), q.length ≤ r → q'.length ≤ r →
      Seen.same (P.seen st.R st.cur st.pred q) (P.seen st.R st.cur st.pred q') =
        Seen.same (P'.seen st'.R st'.cur st'.pred q) (P'.seen st'.R st'.cur st'.pred q') := by
    intro q q' hq hq'
    have := congrFun (congrFun (congrArg Prod.snd hv) (toSlotPath q hq)) (toSlotPath q' hq')
    simpa only [ballView, loc_ofFn_toSlotPath] using this
  exact P.loc_agree_of_track hd P' r st st' h1 h2 r t t' w w' st st' [] [] hst hst'
    (P.loc_track_start st) (P'.loc_track_start st') (by simp) (by simp)

/-- **LOC-FAR.** `J_R` is determined by the radius-`r` view, `r ≥ R`, across problems on different
vertex types. -/
theorem far_local (hd : 2 ≤ d) {R r : ℕ} (hRr : R ≤ r) {V' : Type*} [DecidableEq V']
    (P' : DirectedProblem V' d) {t t' : ℕ} (w : Word d t) (w' : Word d t') (st : WalkState V)
    (st' : WalkState V') (hst : P.run w = some st) (hst' : P'.run w' = some st')
    (hv : P.ballView r st = P'.ballView r st') :
    (P.toTree hd).FullR R w ↔ (P'.toTree hd).FullR R w' :=
  (P.toTree hd).fullR_agree (P'.toTree hd) hRr w w' (P.view_agree hd P' w w' st st' hst hst' hv)

/-- **LOC-TRUNC.** The truncated vacancy at depth `M` is determined by the radius-`r` view,
`r ≥ M`. -/
theorem zTrunc_local (hd : 2 ≤ d) {M r : ℕ} (hMr : M ≤ r) {V' : Type*} [DecidableEq V']
    (P' : DirectedProblem V' d) {t t' : ℕ} (w : Word d t) (w' : Word d t') (st : WalkState V)
    (st' : WalkState V') (hst : P.run w = some st) (hst' : P'.run w' = some st')
    (hv : P.ballView r st = P'.ballView r st') :
    (P.toTree hd).zTrunc M w = (P'.toTree hd).zTrunc M w' :=
  (P.toTree hd).zTrunc_agree (P'.toTree hd) hMr w w' (P.view_agree hd P' w w' st st' hst hst' hv)

/-- **LOC-LW.** The surrogate weights `l` use radius `max R (M + 1)` (balance.tex: "the forward
recursion through distance `M+1`"). -/
theorem lW_local (hd : 2 ≤ d) {R M r : ℕ} (hRr : R ≤ r) (hMr : M + 1 ≤ r) {V' : Type*}
    [DecidableEq V'] (P' : DirectedProblem V' d) {t t' : ℕ} (w : Word d t) (w' : Word d t')
    (st : WalkState V) (st' : WalkState V') (hst : P.run w = some st)
    (hst' : P'.run w' = some st') (hv : P.ballView r st = P'.ballView r st') (ℓ : Letter d) :
    (P.toTree hd).lW R M w ℓ = (P'.toTree hd).lW R M w' ℓ :=
  (P.toTree hd).lW_agree (P'.toTree hd) hRr hMr w w' (P.view_agree hd P' w w' st st' hst hst' hv) ℓ

/-! ## Far rows see a regular ball (scale.md line 71, balance.tex "The regular neighborhood") -/

theorem loc_fullR_mono (hd : 2 ≤ d) : ∀ (m n : ℕ), m ≤ n → ∀ {t : ℕ} (w : Word d t),
    (P.toTree hd).FullR n w → (P.toTree hd).FullR m w
  | 0, _, _, _, _, _ => trivial
  | m + 1, n, h, t, w, hF => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    intro ℓ
    exact ⟨(hF ℓ).1, loc_fullR_mono hd m n' (by omega) _ (hF ℓ).2⟩

/-- Walking along a slot path with each chosen slot ordered first: the reached state is tracked,
its deleted paths are exactly the strict prefixes, and the remaining full depth decreases. -/
theorem loc_walk_path (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) :
    ∀ (n : ℕ) (p : List (Fin d)), p.length = n → n ≤ Nf →
      ∃ (m : ℕ) (u : Word d m) (stp : WalkState V) (L : List (List (Fin d))),
        P.run u = some stp ∧ P.Track st stp p L ∧ (∀ q, q ∈ L ↔ q <+: p ∧ q ≠ p) ∧
        (P.toTree hd).FullR (Nf - n) u
  | 0, p, hp, _ => by
    have : p = [] := List.length_eq_zero_iff.1 hp
    subst this
    refine ⟨t, w, st, [], hst, P.loc_track_start st, fun q => ?_, by simpa using hfar⟩
    simp only [List.not_mem_nil, false_iff, not_and, not_not]
    exact fun h => List.prefix_nil.1 h
  | n + 1, p, hp, hn => by
    have hp0 : p ≠ [] := by rintro rfl; simp at hp
    set q := p.dropLast with hq
    set j := p.getLast hp0 with hj
    have hpq : p = q ++ [j] := (List.dropLast_append_getLast hp0).symm
    have hql : q.length = n := by rw [hq, List.length_dropLast, hp]; rfl
    obtain ⟨m, u, stq, L, hrun, htr, hL, hF⟩ := loc_walk_path hd Nf w st hst hfar n q hql (by omega)
    set o : Fin d := ⟨0, by omega⟩ with ho
    have hF' : (P.toTree hd).FullR ((Nf - (n + 1)) + 1) u := by
      rw [show Nf - (n + 1) + 1 = Nf - n by omega]; exact hF
    obtain ⟨hlive, hFc⟩ := hF' (Equiv.swap o j, o)
    have hrun' : P.run (ext u (Equiv.swap o j, o)) = P.step stq (Equiv.swap o j, o) := by
      rw [P.run_ext, hrun]; rfl
    have hs : (P.step stq (Equiv.swap o j, o)).isSome = true := by
      have : P.live (ext u (Equiv.swap o j, o)) := hlive
      unfold DirectedProblem.live at this; rwa [hrun'] at this
    obtain ⟨stc, hstc⟩ := Option.isSome_iff_exists.1 hs
    have htr' := P.loc_track_step htr (Equiv.swap o j) o hstc
    have hsw : (Equiv.swap o j) o = j := Equiv.swap_apply_left _ _
    have hE : earlierPaths q (Equiv.swap o j) o = [] := by
      simp only [earlierPaths, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_finRange,
        decide_eq_true_eq, true_implies]
      intro k hk; exact absurd hk (by simp [ho, Fin.lt_def])
    rw [hsw, hE, ← hpq] at htr'
    refine ⟨m + 1, ext u (Equiv.swap o j, o), stc, L ++ [q], by rw [hrun', hstc], htr', ?_, hFc⟩
    intro q'
    rw [List.mem_append, hL, List.mem_singleton, hpq, List.prefix_concat_iff]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · refine ⟨Or.inr h1, fun h => ?_⟩
        have := h1.length_le; rw [h] at this; simp at this
      · exact ⟨Or.inr (List.prefix_refl _), fun h => by simp at h⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · by_cases hqq : q' = q
        · exact Or.inr hqq
        · exact Or.inl ⟨h1, hqq⟩

/-- A path does not revisit the end of any strict prefix. -/
theorem loc_no_repeat (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) (p q : List (Fin d))
    (hp : p.length ≤ Nf) (hqp : q <+: p) (hne : q ≠ p) (x : V)
    (hx : P.seen st.R st.cur st.pred p = .present x) :
    P.seen st.R st.cur st.pred q ≠ .present x := by
  obtain ⟨m, u, stp, L, hrun, htr, hL, -⟩ := P.loc_walk_path hd Nf w st hst hfar p.length p rfl hp
  obtain ⟨y, hy⟩ := (P.loc_seen_present_iff _ _ _ _ _).1 hx
  rw [htr.pos] at hy
  have hcur : stp.cur = x := (Option.some.inj hy |> congrArg Prod.fst)
  have hmem : stp.cur ∈ stp.R := (P.run_inv u stp hrun).cur_mem
  rw [hcur] at hmem
  exact ((htr.res x).1 hmem).2 q ((hL q).2 ⟨hqp, hne⟩)

/-- A non-backtracking walk `x → v₁ → v₂ → ⋯` in `G`, where `x` was entered from `z`. -/
def BackChain (G : SimpleGraph V) : V → V → List V → Prop
  | _, _, [] => True
  | x, z, v :: rest => G.Adj x v ∧ v ≠ z ∧ BackChain G v x rest

/-- Walking along a non-backtracking chain of vertices of `S` that ends at a deleted vertex
fails within its length. -/
theorem loc_back_walk (hd : 2 ≤ d) : ∀ (vs : List V) {n : ℕ} (u : Word d n) (S : WalkState V)
    (x z y : V), P.run u = some S → S.cur = x → S.pred = some z → BackChain P.G x z vs →
    (∀ v ∈ vs, v ∈ P.S) → vs.getLast? = some y → y ∉ S.R →
    ¬ (P.toTree hd).FullR vs.length u
  | [], _, _, _, _, _, _, _, _, _, _, _, hy, _ => by simp at hy
  | v :: rest, n, u, S, x, z, y, hrun, hcur, hpred, hB, hS, hy, hyR => by
    obtain ⟨hxv, hvz, hB'⟩ := hB
    have hinv := P.run_inv u S hrun
    have hxz : P.G.Adj S.cur z := hinv.adj z hpred
    obtain ⟨j, hj⟩ := P.slot_cover S.cur S.pred v (hS v (by simp)) (by rw [hcur]; exact hxv)
      (by rw [hpred]; intro h; exact hvz (Option.some.inj h).symm)
      (by rw [hpred]; intro h; cases h) (fun x' hx' => hinv.adj x' hx')
    set o : Fin d := ⟨0, by omega⟩ with ho
    have hsw : (Equiv.swap o j) o = j := Equiv.swap_apply_left _ _
    have hE : P.earlier S (Equiv.swap o j) o = ∅ := by
      ext a; simp only [P.mem_earlier, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro k hk; exact absurd hk (by simp [ho, Fin.lt_def])
    intro hF
    obtain ⟨hlive, hFc⟩ := hF (Equiv.swap o j, o)
    have hrun' : P.run (ext u (Equiv.swap o j, o)) = P.step S (Equiv.swap o j, o) := by
      rw [P.run_ext, hrun]; rfl
    have hstep : P.step S (Equiv.swap o j, o) =
        if v ∈ S.R then some ⟨(S.R.erase S.cur) \ P.earlier S (Equiv.swap o j) o, v, some S.cur⟩
        else none := by
      simp only [step, hsw, hj]
    have hl : P.live (ext u (Equiv.swap o j, o)) := hlive
    unfold DirectedProblem.live at hl
    rw [hrun', hstep] at hl
    by_cases hvR : v ∈ S.R
    · rw [if_pos hvR] at hl hstep
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hy
        subst hy; exact hyR hvR
      | cons v' rest' =>
        have hy' : (v' :: rest').getLast? = some y := by
          rw [List.getLast?_cons_cons] at hy; exact hy
        refine loc_back_walk hd (v' :: rest') (ext u (Equiv.swap o j, o)) _ v x y
          (by rw [hrun', hstep]) rfl (by rw [hcur]) hB' (fun a ha => hS a (by simp [ha])) hy' ?_ hFc
        intro hc
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hc
        exact hyR hc.1.2
    · rw [if_neg hvR] at hl; simp at hl

/-- The vertices along a slot path (start first; stops before a missing or absent step). -/
def pathV (R : Finset V) : V → Option V → List (Fin d) → List V
  | v, _, [] => [v]
  | v, p, j :: rest =>
    match P.slots v p j with
    | none => [v]
    | some u => if u ∈ R then v :: pathV R u (some v) rest else [v]

theorem loc_pathV_append (R : Finset V) : ∀ (v : V) (pv : Option V) (q : List (Fin d)) (j : Fin d)
    (a : V) (b : Option V) (x : V), P.seenSt R v pv q = some (a, b) → P.slots a b j = some x →
    x ∈ R → P.pathV R v pv (q ++ [j]) = P.pathV R v pv q ++ [x]
  | v, pv, [], j, a, b, x, h, hj, hx => by
    simp only [seenSt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [pathV, hj, hx]
  | v, pv, k :: rest, j, a, b, x, h, hj, hx => by
    simp only [seenSt] at h
    simp only [List.cons_append, pathV]
    cases hk : P.slots v pv k with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      by_cases hu : u ∈ R
      · simp only [hu, if_true] at h ⊢
        rw [loc_pathV_append R u (some v) rest j a b x h hj hx]; rfl
      · simp [hu] at h

theorem loc_pathV_head (R : Finset V) : ∀ (v : V) (pv : Option V) (q : List (Fin d)),
    ∃ l, P.pathV R v pv q = v :: l
  | v, pv, [] => ⟨[], rfl⟩
  | v, pv, k :: rest => by
    simp only [pathV]
    cases P.slots v pv k with
    | none => exact ⟨[], rfl⟩
    | some u => by_cases hu : u ∈ R <;> simp [hu]

theorem loc_pathV_last (R : Finset V) : ∀ (v : V) (pv : Option V) (q : List (Fin d)) (a : V)
    (b : Option V), P.seenSt R v pv q = some (a, b) → ∃ l, P.pathV R v pv q = l ++ [a]
  | v, pv, [], a, b, h => by
    simp only [seenSt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], rfl⟩
  | v, pv, k :: rest, a, b, h => by
    simp only [seenSt] at h
    simp only [pathV]
    cases hk : P.slots v pv k with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      by_cases hu : u ∈ R
      · simp only [hu, if_true] at h ⊢
        obtain ⟨l, hl⟩ := loc_pathV_last R u (some v) rest a b h
        exact ⟨v :: l, by rw [hl]; rfl⟩
      · simp [hu] at h

theorem loc_seenSt_mem (R : Finset V) : ∀ (v : V) (pv : Option V) (q : List (Fin d)) (a : V)
    (b : Option V), P.seenSt R v pv q = some (a, b) → q ≠ [] → a ∈ R ∧ ∃ y, b = some y
  | v, pv, [], a, b, _, hq => absurd rfl hq
  | v, pv, k :: rest, a, b, h, _ => by
    simp only [seenSt] at h
    cases hk : P.slots v pv k with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      by_cases hu : u ∈ R
      · simp only [hu, if_true] at h
        cases rest with
        | nil =>
          simp only [seenSt, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hu, v, rfl⟩
        | cons k' rest' => exact loc_seenSt_mem R u (some v) (k' :: rest') a b h (by simp)
      · simp [hu] at h

/-- The reversed interior of a present path is a back chain ending at the start vertex. -/
theorem loc_back_chain (R : Finset V) (hRS : R ⊆ P.S) (v : V) (pv : Option V) (hv : v ∈ R) :
    ∀ (n : ℕ) (q : List (Fin d)), q.length = n → ∀ (x y' z : V),
      P.seenSt R v pv q = some (x, some y') → z ≠ y' →
      BackChain P.G x z (P.pathV R v pv q).reverse.tail ∧
        (∀ a ∈ (P.pathV R v pv q).reverse.tail, a ∈ P.S) ∧
        (q ≠ [] → ((P.pathV R v pv q).reverse.tail).getLast? = some v) ∧
        ((P.pathV R v pv q).reverse.tail).length ≤ n
  | 0, q, hq, x, y', z, h, _ => by
    have : q = [] := List.length_eq_zero_iff.1 hq
    subst this
    simp [pathV, BackChain]
  | n + 1, q, hq, x, y', z, h, hz => by
    have hq0 : q ≠ [] := by rintro rfl; simp at hq
    set q₁ := q.dropLast with hq₁
    set j := q.getLast hq0 with hj
    have hqq : q = q₁ ++ [j] := (List.dropLast_append_getLast hq0).symm
    have hl₁ : q₁.length = n := by rw [hq₁, List.length_dropLast, hq]; rfl
    rw [hqq, loc_seenSt_append] at h
    cases h₁ : P.seenSt R v pv q₁ with
    | none => rw [h₁] at h; simp at h
    | some ab =>
      obtain ⟨a, b⟩ := ab
      rw [h₁] at h
      simp only [Option.bind_some] at h
      cases hs : P.slots a b j with
      | none => rw [hs] at h; simp at h
      | some x' =>
        rw [hs] at h
        by_cases hx' : x' ∈ R
        · simp only [hx', if_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, hay⟩ := h
          subst hay
          rw [hqq, P.loc_pathV_append R v pv q₁ j a b x' h₁ hs hx']
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.tail_cons]
          have hadj : P.G.Adj a x' := (P.slot_adj a b j x' hs).1
          have hbx : b ≠ some x' := (P.slot_adj a b j x' hs).2
          obtain ⟨l₀, hl₀⟩ := P.loc_pathV_last R v pv q₁ a b h₁
          have hl : (P.pathV R v pv q₁).reverse = a :: l₀.reverse := by rw [hl₀]; simp
          rw [hl]
          by_cases hq1 : q₁ = []
          · have hab : a = v ∧ b = pv := by
              rw [hq1] at h₁; simp only [seenSt, Option.some.injEq, Prod.mk.injEq] at h₁
              exact ⟨h₁.1.symm, h₁.2.symm⟩
            have hl0 : l₀.reverse = [] := by
              rw [hq1] at hl₀; simp only [pathV] at hl₀
              cases l₀ with
              | nil => rfl
              | cons c cs => simp at hl₀
            rw [hl0]
            refine ⟨⟨hadj.symm, fun h => hz (h ▸ rfl), trivial⟩, ?_, fun _ => by simp [hab.1], ?_⟩
            · intro c hc; simp only [List.mem_singleton] at hc; subst hc; rw [hab.1]; exact hRS hv
            · simp
          · obtain ⟨haR, y'', hb⟩ := P.loc_seenSt_mem R v pv q₁ a b h₁ hq1
            subst hb
            have hxy : x' ≠ y'' := fun h => hbx (by rw [h])
            obtain ⟨hB, hS, hL, hlen⟩ := loc_back_chain R hRS v pv hv n q₁ hl₁ a y'' x' h₁ hxy
            have hl' : (P.pathV R v pv q₁).reverse.tail = l₀.reverse := by rw [hl]; rfl
            rw [hl'] at hB hS hL hlen
            have hne : l₀.reverse ≠ [] := by
              intro h0; have := hL hq1; rw [h0] at this; simp at this
            refine ⟨⟨hadj.symm, fun h => hz (h ▸ rfl), hB⟩, ?_, fun _ => ?_, ?_⟩
            · intro c hc
              simp only [List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact hRS haR
              · exact hS c hc
            · obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
              rw [hcs] at hL ⊢
              rw [List.getLast?_cons_cons]; exact hL (by intro h; exact hq1 h)
            · simp only [List.length_cons]; omega
        · simp [hx'] at h

/-- Decomposition of a present nonempty path at its last step. -/
theorem loc_seenSt_last {R : Finset V} {v : V} {pv : Option V} {q : List (Fin d)} {j : Fin d}
    {x : V} {y : Option V} (h : P.seenSt R v pv (q ++ [j]) = some (x, y)) :
    ∃ z pz, P.seenSt R v pv q = some (z, pz) ∧ P.slots z pz j = some x ∧ x ∈ R ∧ y = some z := by
  rw [loc_seenSt_append] at h
  cases h₁ : P.seenSt R v pv q with
  | none => rw [h₁] at h; simp at h
  | some zp =>
    obtain ⟨z, pz⟩ := zp
    rw [h₁] at h
    simp only [Option.bind_some] at h
    cases hs : P.slots z pz j with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h
      by_cases hu : u ∈ R
      · simp only [hu, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨z, pz, rfl, hs, hu, rfl⟩
      · simp [hu] at h

/-- At a far row, distinct short slot paths end at distinct vertices (cycle argument). -/
theorem loc_inj (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) :
    ∀ (n : ℕ) (p p' : List (Fin d)), p.length + p'.length ≤ n → p.length ≤ Nf / 3 →
      p'.length ≤ Nf / 3 → ∀ x, P.seen st.R st.cur st.pred p = .present x →
        P.seen st.R st.cur st.pred p' = .present x → p = p' := by
  intro n
  induction n with
  | zero =>
    intro p p' hn _ _ x _ _
    have h1 : p = [] := List.length_eq_zero_iff.1 (by omega)
    have h2 : p' = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h1, h2]
  | succ n ih =>
    intro p p' hn hp hp' x hx hx'
    have hpN : p.length ≤ Nf := le_trans hp (Nat.div_le_self _ _)
    have hpN' : p'.length ≤ Nf := le_trans hp' (Nat.div_le_self _ _)
    by_cases h1 : p <+: p'
    · by_contra hne
      exact P.loc_no_repeat hd Nf w st hst hfar p' p hpN' h1 hne x hx' hx
    by_cases h2 : p' <+: p
    · by_contra hne
      exact P.loc_no_repeat hd Nf w st hst hfar p p' hpN h2 (fun h => hne h.symm) x hx hx'
    have hp0 : p ≠ [] := by rintro rfl; exact h1 (List.nil_prefix)
    have hp0' : p' ≠ [] := by rintro rfl; exact h2 (List.nil_prefix)
    have hdec : p = p.dropLast ++ [p.getLast hp0] := (List.dropLast_append_getLast hp0).symm
    have hdec' : p' = p'.dropLast ++ [p'.getLast hp0'] := (List.dropLast_append_getLast hp0').symm
    obtain ⟨yp, hyp⟩ := (P.loc_seen_present_iff _ _ _ _ _).1 hx
    obtain ⟨yp', hyp'⟩ := (P.loc_seen_present_iff _ _ _ _ _).1 hx'
    rw [hdec] at hyp
    rw [hdec'] at hyp'
    obtain ⟨z, pz, hz, hsz, hxR, hyz⟩ := P.loc_seenSt_last hyp
    obtain ⟨z', pz', hz', hsz', -, hyz'⟩ := P.loc_seenSt_last hyp'
    by_cases hzz : z = z'
    · subst hzz
      exfalso
      have hqq : p.dropLast ≠ p'.dropLast := by
        intro hq
        rw [hq, hz'] at hz
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hz)
        have hab := P.slot_inj z pz' _ _ x hsz hsz'
        exact h1 (by rw [hdec, hdec', hq, hab])
      have hl1 : p.dropLast.length + p'.dropLast.length ≤ n := by
        simp only [List.length_dropLast]
        have := List.length_pos_of_ne_nil hp0
        have := List.length_pos_of_ne_nil hp0'
        omega
      exact hqq (ih _ _ hl1 (by simp; omega) (by simp; omega) z
        ((P.loc_seen_present_iff _ _ _ _ _).2 ⟨pz, hz⟩)
        ((P.loc_seen_present_iff _ _ _ _ _).2 ⟨pz', hz'⟩))
    · exfalso
      obtain ⟨m, u, stp, L, hrun, htr, hL, hF⟩ :=
        P.loc_walk_path hd Nf w st hst hfar p.length p rfl hpN
      have hpos := htr.pos
      rw [hdec, hyp, hyz] at hpos
      obtain ⟨hcur, hpred⟩ := Prod.mk.inj (Option.some.inj hpos)
      have hinv := P.run_inv w st hst
      have hyp2 : P.seenSt st.R st.cur st.pred p' = some (x, some z') := by
        rw [hdec', hyp', hyz']
      obtain ⟨hB, hS, hLast, hlen⟩ := P.loc_back_chain st.R hinv.sub st.cur st.pred hinv.cur_mem
        p'.length p' rfl x z' z hyp2 hzz
      have hstart : st.cur ∉ stp.R := by
        intro hc
        exact ((htr.res st.cur).1 hc).2 [] ((hL []).2 ⟨List.nil_prefix, hp0.symm⟩) rfl
      have hbw := P.loc_back_walk hd _ u stp x z st.cur hrun hcur.symm hpred.symm hB hS
        (hLast hp0') hstart
      apply hbw
      exact P.loc_fullR_mono hd _ _ (by omega) u hF

/-- **REG-BALL.** At a far row (`J_N = 0`) the forward exploration to depth `⌊N/3⌋` is a full
`d`-ary tree in the residual graph: every slot path ends at a present vertex, and distinct slot
paths end at distinct vertices (no repeated vertex, no extra edge inside the ball). -/
theorem far_regular_ball (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) :
    (∀ p : List (Fin d), p.length ≤ Nf / 3 →
      ∃ x ∈ st.R, P.seen st.R st.cur st.pred p = .present x) ∧
    (∀ p p' : List (Fin d), p.length ≤ Nf / 3 → p'.length ≤ Nf / 3 → ∀ x : V,
      P.seen st.R st.cur st.pred p = .present x → P.seen st.R st.cur st.pred p' = .present x →
        p = p') := by
  refine ⟨fun p hp => ?_, fun p p' hp hp' x hx hx' =>
    P.loc_inj hd Nf w st hst hfar _ p p' le_rfl hp hp' x hx hx'⟩
  obtain ⟨m, u, stp, L, hrun, htr, -, -⟩ :=
    P.loc_walk_path hd Nf w st hst hfar p.length p rfl (le_trans hp (Nat.div_le_self _ _))
  have hmem : stp.cur ∈ stp.R := (P.run_inv u stp hrun).cur_mem
  exact ⟨stp.cur, ((htr.res _).1 hmem).1, (P.loc_seen_present_iff _ _ _ _ _).2 ⟨stp.pred, htr.pos⟩⟩

end DirectedProblem

/-! ## The balancing specification and the existence of local tables (scale.md line 158) -/

namespace DeletionTree

variable {d N : ℕ}

/-- A step factor implements the prescription of scale.md §5 at far scale `Nf` and log precision
`ξ`: positive; `1` on failed moves and on far rows; within `ξ` of the ideal log scale on the other
live moves. -/
def BalanceSpec (T : DeletionTree d N) (Nf : ℕ) (ξ : ℝ) (b : Factor d) : Prop :=
  (∀ t w ℓ, 0 < b t w ℓ) ∧
  ∀ t (w : Word d t) ℓ, T.live w →
    (¬ T.live (ext w ℓ) → b t w ℓ = 1) ∧
    (T.live (ext w ℓ) → T.FullR Nf w → b t w ℓ = 1) ∧
    (T.live (ext w ℓ) → ¬ T.FullR Nf w → |Real.log (b t w ℓ) - T.idealLog w ℓ| ≤ ξ)

end DeletionTree

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- Truncated child log vacancy `log(z_j^{(K)}/q)` (`log(1/q)` at a failed slot). -/
noncomputable def xcT (K : ℕ) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  Real.log (T.zcT K w π j / qd d)

/-- The truncated ideal log scale `(Σ_{j>i} x_j^{(K)} - Σ_{j<i} x_j^{(K)})/2`. -/
noncomputable def idealT (K : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j) -
    ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j) / 2

/-- The corrections `c_±` cancel: on a live move the ideal log scale is
`(Σ_{j>i} x_j - Σ_{j<i} x_j)/2`. -/
theorem idealLog_eq (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d)
    (hl : T.live (ext w ℓ)) :
    T.idealLog w ℓ = ((∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xc w ℓ.1 j) -
      ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) / 2 := by
  obtain ⟨π, i⟩ := ℓ
  have hq := qd_pos hd
  have hz := T.z_pos w hw
  have hpos : ∀ j, 0 < T.zc w π j / qd d := fun j => div_pos (T.zc_pos w π j) hq
  have hA : Real.log (T.aStep w π i) =
      T.xv w + ∑ j ∈ Finset.univ.filter (fun j => j < i), T.xc w π j := by
    unfold DeletionTree.aStep DeletionTree.xv DeletionTree.xc
    rw [Real.log_mul (div_pos hz hq).ne' (Finset.prod_pos fun j _ => hpos j).ne',
      Real.log_prod fun j _ => (hpos j).ne']
  have hB : Real.log (T.Bw w π i) = ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), T.xc w π j := by
    unfold DeletionTree.Bw DeletionTree.xc
    rw [Real.log_prod fun j _ => (hpos j).ne']
  have hsplit : ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), T.xc w π j =
      T.xc w π i + ∑ j ∈ Finset.univ.filter (fun j => i < j), T.xc w π j := by
    have e : Finset.univ.filter (fun j : Fin d => i ≤ j) =
        insert i (Finset.univ.filter (fun j => i < j)) := by
      ext j; simp [le_iff_lt_or_eq, eq_comm, or_comm]
    rw [e, Finset.sum_insert (by simp)]
  have hchild : T.xv (ext w (π, i)) = T.xc w π i := by
    unfold DeletionTree.xv DeletionTree.xc DeletionTree.zc
    rw [if_pos hl]
  unfold DeletionTree.idealLog DeletionTree.Uminus DeletionTree.Uplus DeletionTree.cPlus
    DeletionTree.cMinus
  simp only
  rw [hA, hB, hsplit, hchild]
  ring

theorem idealT_agree {N' : ℕ} (T' : DeletionTree d N') {K r : ℕ} (hKr : K + 1 ≤ r) {t t' : ℕ}
    (w : Word d t) (w' : Word d t') (hA : Agree T T' r w w') (ℓ : Letter d) :
    T.idealT K w ℓ = T'.idealT K w' ℓ := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hA' : ∀ ℓ : Letter d, (T.live (ext w ℓ) ↔ T'.live (ext w' ℓ)) ∧
      (T.live (ext w ℓ) → Agree T T' r' (ext w ℓ) (ext w' ℓ)) := hA
  have hx : ∀ j, T.xcT K w ℓ.1 j = T'.xcT K w' ℓ.1 j := by
    intro j
    obtain ⟨hiff, hrec⟩ := hA' (ℓ.1, j)
    unfold DeletionTree.xcT DeletionTree.zcT
    by_cases hl : T.live (ext w (ℓ.1, j))
    · rw [if_pos hl, if_pos (hiff.1 hl), T.zTrunc_agree T' (by omega) _ _ (hrec hl)]
    · rw [if_neg hl, if_neg (fun h => hl (hiff.2 h))]
  unfold DeletionTree.idealT
  simp only [hx]

end DeletionTree

theorem loc_q_ge (hd : 2 ≤ d) : 1 / (1 + lamc d) ≤ qd d := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  rw [← fixed_point hd]
  apply one_div_le_one_div_of_le (by positivity)
  have : qd d ^ d ≤ 1 := pow_le_one₀ hq.le (qd_lt_one hd).le
  nlinarith

/-- Truncation error and boundedness of the truncated ideal. -/
theorem idealT_close (hd : 2 ≤ d) : ∃ C B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (T : DeletionTree d N) (K t : ℕ)
    (w : Word d t) (ℓ : Letter d),
      |T.idealT K w ℓ| ≤ B ∧
      (T.live w → |T.idealT K w ℓ - ((∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xc w ℓ.1 j) -
        ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) / 2| ≤ C / Real.sqrt (K + 1)) := by
  classical
  obtain ⟨Cs, hCs⟩ := zTrunc_ssm hd
  have hl := lamc_pos hd
  have hq := qd_pos hd
  set a : ℝ := 1 / (1 + lamc d) with ha
  have ha0 : 0 < a := by positivity
  have hq0 : a ≤ qd d := loc_q_ge hd
  have hla : ∀ x y : ℝ, a ≤ x → a ≤ y → |Real.log (x / qd d) - Real.log (y / qd d)| ≤
      (1 + lamc d) * |x - y| := by
    intro x y hx hy
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
    have hy0 : 0 < y := lt_of_lt_of_le ha0 hy
    rw [Real.log_div hx0.ne' hq.ne', Real.log_div hy0.ne' hq.ne',
      show Real.log x - Real.log (qd d) - (Real.log y - Real.log (qd d)) = Real.log (x / y) by
        rw [Real.log_div hx0.ne' hy0.ne']; ring]
    have := s1_abs_log_le ha0 hx hy
    calc |Real.log (x / y)| ≤ |x - y| / a := this
      _ = (1 + lamc d) * |x - y| := by rw [ha]; field_simp
  set X : ℝ := (1 + lamc d) with hX
  -- `|log(z/q)| ≤ 1 + λ` on `[a, 1]`
  have hlog : ∀ z, a ≤ z → z ≤ 1 → |Real.log (z / qd d)| ≤ X := by
    intro z hz0 hz1
    have := hla z (qd d) hz0 hq0
    rw [div_self hq.ne', Real.log_one, sub_zero] at this
    have h1 : |z - qd d| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(qd_lt_one hd).le]
    calc |Real.log (z / qd d)| ≤ (1 + lamc d) * |z - qd d| := this
      _ ≤ (1 + lamc d) * 1 := by gcongr
      _ = X := by rw [hX]; ring
  refine ⟨d * (1 + lamc d) * |Cs|, d * X, by positivity, ?_⟩
  intro N T K t w ℓ
  have hzc := s1_zcT_mem hd T K w ℓ.1
  have hxT : ∀ j, |T.xcT K w ℓ.1 j| ≤ X := fun j => hlog _ (hzc j).1 (hzc j).2
  have hsum : ∀ s : Finset (Fin d), |∑ j ∈ s, T.xcT K w ℓ.1 j| ≤ ∑ j ∈ s, X :=
    fun s => le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hxT j)
  have hcardle : ∀ s : Finset (Fin d), (s.card : ℝ) ≤ d := fun s => by
    have := Finset.card_le_univ s; simp only [Fintype.card_fin] at this; exact_mod_cast this
  constructor
  · unfold DeletionTree.idealT
    have h1 := hsum (Finset.univ.filter (fun j => ℓ.2 < j))
    have h2 := hsum (Finset.univ.filter (fun j => j < ℓ.2))
    have hdisj : (Finset.univ.filter (fun j => ℓ.2 < j)).card +
        (Finset.univ.filter (fun j => j < ℓ.2)).card ≤ d := by
      have := Finset.card_union_of_disjoint (s := Finset.univ.filter (fun j : Fin d => ℓ.2 < j))
        (t := Finset.univ.filter (fun j => j < ℓ.2))
        (Finset.disjoint_filter.2 fun j _ h1 h2 => lt_asymm h1 h2)
      have h3 := Finset.card_le_univ (Finset.univ.filter (fun j : Fin d => ℓ.2 < j) ∪
        Finset.univ.filter (fun j => j < ℓ.2))
      simp only [Fintype.card_fin] at h3
      omega
    simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
    have hX0 : 0 ≤ X := by positivity
    have hd' : ((Finset.univ.filter (fun j => ℓ.2 < j)).card : ℝ) +
        (Finset.univ.filter (fun j => j < ℓ.2)).card ≤ d := by exact_mod_cast hdisj
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc |(∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j) -
          ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j|
        ≤ |∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j| +
          |∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j| := abs_sub _ _
      _ ≤ _ := by nlinarith
  · intro hw
    have hMp : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    set δ : ℝ := (1 + lamc d) * (|Cs| / Real.sqrt (K + 1)) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hdiff : ∀ j, |T.xcT K w ℓ.1 j - T.xc w ℓ.1 j| ≤ δ := by
      intro j
      unfold DeletionTree.xcT DeletionTree.xc
      refine le_trans (hla _ _ (hzc j).1 (T.am_zc_ge hd w ℓ.1 j)) ?_
      rw [hδ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold DeletionTree.zcT DeletionTree.zc
      split_ifs with hlj
      · exact le_trans (hCs N T _ _ hlj K) (div_le_div_of_nonneg_right (le_abs_self Cs) hMp.le)
      · simp only [sub_self, abs_zero]; positivity
    have hsd : ∀ s : Finset (Fin d), |∑ j ∈ s, T.xcT K w ℓ.1 j - ∑ j ∈ s, T.xc w ℓ.1 j| ≤
        s.card * δ := by
      intro s
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ j ∈ s, |T.xcT K w ℓ.1 j - T.xc w ℓ.1 j| ≤ ∑ _j ∈ s, δ := Finset.sum_le_sum fun j _ => hdiff j
        _ = s.card * δ := by simp
    have h1 := hsd (Finset.univ.filter (fun j => ℓ.2 < j))
    have h2 := hsd (Finset.univ.filter (fun j => j < ℓ.2))
    have hc1 := hcardle (Finset.univ.filter (fun j => ℓ.2 < j))
    have hc2 := hcardle (Finset.univ.filter (fun j => j < ℓ.2))
    unfold DeletionTree.idealT
    rw [← sub_div, abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have e : (∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j -
        ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j) -
        (∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xc w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) =
        (∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xc w ℓ.1 j) -
        (∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) := by ring
    rw [e]
    have h3 := abs_sub (∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xcT K w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), T.xc w ℓ.1 j)
      (∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xcT K w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j)
    have h4 : (d : ℝ) * (1 + lamc d) * |Cs| / Real.sqrt (K + 1) = d * δ := by rw [hδ]; ring
    rw [h4]
    nlinarith

/-- A realization of a view: a live state, on some directed problem over some vertex type, whose
radius-`r` view is `v`. -/
structure Realization (d r : ℕ) (v : BallView d r) where
  V : Type
  [dec : DecidableEq V]
  P : DirectedProblem V d
  t : ℕ
  w : Word d t
  st : WalkState V
  hrun : P.run w = some st
  hview : P.ballView r st = v

attribute [instance] Realization.dec

/-- Liveness of a move is read off the view (`r ≥ 1`). -/
theorem loc_live_agree {d r : ℕ} (hd : 2 ≤ d) {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (P : DirectedProblem V d) (P' : DirectedProblem V' d) {t t' : ℕ} (w : Word d t)
    (w' : Word d t') (hr : 1 ≤ r) (hA : DeletionTree.Agree (P.toTree hd) (P'.toTree hd) r w w')
    (ℓ : Letter d) : (P.toTree hd).live (ext w ℓ) ↔ (P'.toTree hd).live (ext w' ℓ) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact (hA ℓ).1

/-- **BTAB** (scale.md line 158: "this prescription is a fixed-radius table and the approximation
can use rational positive factors"). For every far scale `Nf` and precision `ξ ∈ (0,1]` there is a
local table of some radius `r ≥ Nf` implementing `BalanceSpec` on every directed problem, with
`Cb⁻¹ ≤ b ≤ Cb` for a constant `Cb` depending only on `d`. -/
theorem scale_btab {d : ℕ} (hd : 2 ≤ d) : ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ (Nf : ℕ) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
    ∃ (r : ℕ) (tab : LocalTable d r), Nf ≤ r ∧ TableBounded tab Cb ∧
      ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        (P.toTree hd).BalanceSpec Nf ξ (P.tableFactor tab) := by
  classical
  obtain ⟨Cc, B, hB0, hclose⟩ := idealT_close hd
  refine ⟨Real.exp (B + 1), Real.one_le_exp (by linarith), ?_⟩
  intro Nf ξ hξ hξ1
  -- rational rounding in log scale
  have hrat : ∀ y : ℝ, ∃ q : ℚ, Real.exp (y - ξ / 2) < q ∧ (q : ℝ) < Real.exp (y + ξ / 2) :=
    fun y => exists_rat_btwn (Real.exp_lt_exp.2 (by linarith))
  choose ratOf hratOf using hrat
  have hratlog : ∀ y, 0 < (ratOf y : ℝ) ∧ |Real.log (ratOf y) - y| ≤ ξ / 2 := by
    intro y
    obtain ⟨h1, h2⟩ := hratOf y
    have hpos : 0 < (ratOf y : ℝ) := lt_trans (Real.exp_pos _) h1
    refine ⟨hpos, ?_⟩
    have l1 := (Real.lt_log_iff_exp_lt hpos).2 h1
    have l2 := (Real.log_lt_iff_lt_exp hpos).2 h2
    rw [abs_le]; constructor <;> linarith
  -- truncation depth
  set K : ℕ := ⌈(2 * |Cc| / ξ) ^ 2⌉₊ with hK
  have hKsq : 2 * |Cc| / ξ ≤ Real.sqrt ((K : ℝ) + 1) := by
    rw [show 2 * |Cc| / ξ = Real.sqrt ((2 * |Cc| / ξ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have := Nat.le_ceil ((2 * |Cc| / ξ) ^ 2)
    rw [← hK] at this
    linarith
  have hKerr : Cc / Real.sqrt ((K : ℝ) + 1) ≤ ξ / 2 := by
    have hs := Real.sqrt_pos.2 (show (0 : ℝ) < (K : ℝ) + 1 by positivity)
    rw [div_le_iff₀ hs]
    calc Cc ≤ |Cc| := le_abs_self Cc
      _ = ξ / 2 * (2 * |Cc| / ξ) := by field_simp
      _ ≤ ξ / 2 * Real.sqrt ((K : ℝ) + 1) := by gcongr
  set r : ℕ := max Nf (K + 1) with hr
  have hNr : Nf ≤ r := le_max_left _ _
  have hKr : K + 1 ≤ r := le_max_right _ _
  -- the table
  let tab : LocalTable d r := fun v ℓ =>
    if h : Nonempty (Realization d r v) then
      (if ((Classical.choice h).P.toTree hd).FullR Nf (Classical.choice h).w ∨
          ¬ ((Classical.choice h).P.toTree hd).live (ext (Classical.choice h).w ℓ) then 1
        else ratOf (((Classical.choice h).P.toTree hd).idealT K (Classical.choice h).w ℓ))
    else 1
  have htabB : TableBounded tab (Real.exp (B + 1)) := by
    intro v ℓ
    have hb : ∀ y : ℝ, |y| ≤ B → (Real.exp (B + 1))⁻¹ ≤ (ratOf y : ℝ) ∧ (ratOf y : ℝ) ≤ Real.exp (B + 1) := by
      intro y hy
      obtain ⟨h1, h2⟩ := hratOf y
      rw [abs_le] at hy
      constructor
      · rw [← Real.exp_neg]
        exact le_trans (Real.exp_le_exp.2 (by linarith)) h1.le
      · exact le_trans h2.le (Real.exp_le_exp.2 (by linarith))
    have h1 : (Real.exp (B + 1))⁻¹ ≤ 1 ∧ (1 : ℝ) ≤ Real.exp (B + 1) := by
      constructor
      · rw [← Real.exp_neg, Real.exp_le_one_iff]; linarith
      · exact Real.one_le_exp (by linarith)
    show (Real.exp (B + 1))⁻¹ ≤ ((tab v ℓ : ℚ) : ℝ) ∧ ((tab v ℓ : ℚ) : ℝ) ≤ Real.exp (B + 1)
    simp only [tab]
    split_ifs with h h'
    · simpa using h1
    · exact hb _ (hclose _ _ _ _ _ _).1
    · simpa using h1
  refine ⟨r, tab, hNr, htabB, ?_⟩
  intro V _ P
  have hreal : ∀ t (w : Word d t) (st : WalkState V), P.run w = some st →
      ∀ R : Realization d r (P.ballView r st), ((P.toTree hd).FullR Nf w ↔
        (R.P.toTree hd).FullR Nf R.w) ∧ (∀ ℓ, (P.toTree hd).live (ext w ℓ) ↔
          (R.P.toTree hd).live (ext R.w ℓ)) ∧
        ∀ ℓ, (P.toTree hd).idealT K w ℓ = (R.P.toTree hd).idealT K R.w ℓ := by
    intro t w st hst R
    have hA := P.view_agree hd R.P w R.w st R.st hst R.hrun R.hview.symm
    exact ⟨(P.toTree hd).fullR_agree (R.P.toTree hd) hNr w R.w hA,
      fun ℓ => loc_live_agree hd P R.P w R.w (by omega) hA ℓ,
      fun ℓ => (P.toTree hd).idealT_agree (R.P.toTree hd) hKr w R.w hA ℓ⟩
  have htabpos : ∀ v ℓ, 0 < ((tab v ℓ : ℚ) : ℝ) :=
    fun v ℓ => lt_of_lt_of_le (inv_pos.2 (Real.exp_pos _)) (htabB v ℓ).1
  refine ⟨fun t w ℓ => ?_, fun t w ℓ hw => ?_⟩
  · simp only [DirectedProblem.tableFactor]
    split
    · split_ifs
      · exact htabpos _ _
      · exact one_pos
    · exact one_pos
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
    have hlive : (P.toTree hd).live (ext w ℓ) ↔ (P.step st ℓ).isSome = true := by
      show P.live _ ↔ _
      unfold DirectedProblem.live; rw [P.run_ext, hst]; rfl
    have hne : Nonempty (Realization d r (P.ballView r st)) := ⟨⟨V, P, t, w, st, hst, rfl⟩⟩
    obtain ⟨hF, hL, hI⟩ := hreal t w st hst (Classical.choice hne)
    have htf : ∀ (hs : (P.step st ℓ).isSome = true), P.tableFactor tab t w ℓ =
        ((tab (P.ballView r st) ℓ : ℚ) : ℝ) := by
      intro hs
      simp only [DirectedProblem.tableFactor, hst, if_pos hs]
    have htab : tab (P.ballView r st) ℓ =
        (if ((Classical.choice hne).P.toTree hd).FullR Nf (Classical.choice hne).w ∨
            ¬ ((Classical.choice hne).P.toTree hd).live (ext (Classical.choice hne).w ℓ) then 1
          else ratOf (((Classical.choice hne).P.toTree hd).idealT K (Classical.choice hne).w ℓ)) := by
      simp only [tab, dif_pos hne]
    refine ⟨fun hl => ?_, fun hl hfar => ?_, fun hl hnf => ?_⟩
    · have hs : ¬ (P.step st ℓ).isSome = true := fun h => hl (hlive.2 h)
      simp only [DirectedProblem.tableFactor, hst, if_neg hs]
    · rw [htf (hlive.1 hl), htab, if_pos (Or.inl (hF.1 hfar))]; simp
    · rw [htf (hlive.1 hl), htab,
        if_neg (fun h => h.elim (fun h' => hnf (hF.2 h')) (fun h' => h' ((hL ℓ).1 hl))),
        ← hI ℓ, (P.toTree hd).idealLog_eq hd w hw ℓ hl]
      obtain ⟨-, hr2⟩ := hratlog ((P.toTree hd).idealT K w ℓ)
      have hc := (hclose _ (P.toTree hd) K t w ℓ).2 hw
      have := abs_sub_le (Real.log (ratOf ((P.toTree hd).idealT K w ℓ) : ℝ))
        ((P.toTree hd).idealT K w ℓ)
        ((∑ j ∈ Finset.univ.filter (fun j => ℓ.2 < j), (P.toTree hd).xc w ℓ.1 j -
          ∑ j ∈ Finset.univ.filter (fun j => j < ℓ.2), (P.toTree hd).xc w ℓ.1 j) / 2)
      linarith

/-! ## The bare walk (algorithm.md §1, scale.md §6) -/

/-- A state of the bare walk: visited vertices, current vertex, arrival vertex. -/
structure BareState (V : Type*) where
  visited : Finset V
  cur : V
  pred : Option V

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- One bare move: only the selected slot matters; failure at an empty slot, at a vertex outside
`S` ("original missing slots") or at a previously visited vertex (repeated arrival). -/
def bareStep (bs : BareState V) (ℓ : Letter d) : Option (BareState V) :=
  match P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | none => none
  | some u => if u ∈ P.S ∧ u ∉ bs.visited then some ⟨insert u bs.visited, u, some bs.cur⟩ else none

/-- Run a history in the bare experiment. -/
def bareRun : ∀ {t : ℕ}, Word d t → Option (BareState V)
  | 0, _ => some ⟨{P.root}, P.root, none⟩
  | _ + 1, w => (bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0))

/-- Bare-live histories. -/
def bareLiveP : LiveP d := fun _ w => (P.bareRun w).isSome = true

/-- `J^b`: a bare failure is possible within the next `r` moves (window `r`). -/
def bareClose (r : ℕ) {t : ℕ} (w : Word d t) : Prop := ¬ AllLive P.bareLiveP r t w

open Classical in
/-- `J^b` as a real indicator. -/
noncomputable def bareCloseInd (r : ℕ) : Fn d := fun _ w => if P.bareClose r w then 1 else 0

/-- **LIVE-BARE.** Live histories are bare-live, with the same current and arrival vertices, and the
residual set avoids the earlier visited vertices. -/
theorem live_bare {t : ℕ} (w : Word d t) (st : WalkState V) (hst : P.run w = some st) :
    ∃ bs : BareState V, P.bareRun w = some bs ∧ bs.cur = st.cur ∧ bs.pred = st.pred ∧
      ∀ x ∈ bs.visited, x ≠ st.cur → x ∉ st.R := by
  induction t generalizing st with
  | zero =>
    have h0 : P.run w = some ⟨P.S, P.root, none⟩ := by simp [run]
    rw [h0, Option.some.injEq] at hst
    subst hst
    refine ⟨⟨{P.root}, P.root, none⟩, by simp [bareRun], rfl, rfl, ?_⟩
    intro x hx hne
    exact absurd (Finset.mem_singleton.1 hx) hne
  | succ t ih =>
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hst' := hst
    rw [hw, P.run_ext] at hst'
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 hst'
    obtain ⟨bs0, hb0, hcur, hpred, hvis⟩ := ih (Fin.tail w) st0 h0
    have I := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hne : st0.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
    have hnv : u ∉ bs0.visited := fun h => hvis u h (Ne.symm hne) huR
    have hbs : P.bareStep bs0 (w 0) = some ⟨insert u bs0.visited, u, some bs0.cur⟩ := by
      unfold bareStep
      rw [hcur, hpred, hu]
      simp [I.sub huR, hnv]
    refine ⟨⟨insert u bs0.visited, u, some bs0.cur⟩, ?_, rfl, by simp [hcur], ?_⟩
    · show (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = _
      rw [hb0]; exact hbs
    · intro x hx hxu hxR
      rcases Finset.mem_insert.1 hx with h | h
      · exact hxu h
      · simp only [Finset.mem_sdiff, Finset.mem_erase] at hxR
        by_cases hxc : x = st0.cur
        · exact hxR.1.1 hxc
        · exact hvis x h hxc hxR.1.2

theorem bareRun_ext {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    P.bareRun (ext w ℓ) = (P.bareRun w).bind (fun bs => P.bareStep bs ℓ) := by
  simp only [bareRun, ext, Fin.tail_cons, Fin.cons_zero]

/-- The strengthened walk/bare invariant: the visited set contains the current vertex and lies in
`S`; visited vertices other than the current one are deleted; every deleted vertex of `S` is
visited or adjacent to a visited vertex other than the current one (the pivot that erased it). -/
theorem bare_inv {t : ℕ} (w : Word d t) (st : WalkState V) (hst : P.run w = some st) :
    ∃ bs : BareState V, P.bareRun w = some bs ∧ bs.cur = st.cur ∧ bs.pred = st.pred ∧
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S ∧
      (∀ x ∈ bs.visited, x ≠ st.cur → x ∉ st.R) ∧
      ∀ y ∈ P.S, y ∉ st.R → y ∈ bs.visited ∨ ∃ x ∈ bs.visited, x ≠ st.cur ∧ P.G.Adj x y := by
  induction t generalizing st with
  | zero =>
    have h0 : P.run w = some ⟨P.S, P.root, none⟩ := by simp [run]
    rw [h0, Option.some.injEq] at hst
    subst hst
    refine ⟨⟨{P.root}, P.root, none⟩, by simp [bareRun], rfl, rfl, Finset.mem_singleton_self _,
      by simp [P.root_mem], ?_, ?_⟩
    · intro x hx hne; exact absurd (Finset.mem_singleton.1 hx) hne
    · intro y hy hyR; exact absurd hy hyR
  | succ t ih =>
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hst' := hst
    rw [hw, P.run_ext] at hst'
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 hst'
    obtain ⟨bs0, hb0, hcur, hpred, hcv, hvS, hvis, hdel⟩ := ih (Fin.tail w) st0 h0
    have I := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hadj : P.G.Adj st0.cur u := (P.slot_adj _ _ _ _ hu).1
    have hne : st0.cur ≠ u := P.G.ne_of_adj hadj
    have hnv : u ∉ bs0.visited := fun h => hvis u h (Ne.symm hne) huR
    have hbs : P.bareStep bs0 (w 0) = some ⟨insert u bs0.visited, u, some bs0.cur⟩ := by
      unfold bareStep
      rw [hcur, hpred, hu]
      simp [I.sub huR, hnv]
    refine ⟨⟨insert u bs0.visited, u, some bs0.cur⟩, ?_, rfl, by simp [hcur],
      Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · show (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = _
      rw [hb0]; exact hbs
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact I.sub huR
      · exact hvS h
    · intro x hx hxu hxR
      rcases Finset.mem_insert.1 hx with h | h
      · exact hxu h
      · simp only [Finset.mem_sdiff, Finset.mem_erase] at hxR
        by_cases hxc : x = st0.cur
        · exact hxR.1.1 hxc
        · exact hvis x h hxc hxR.1.2
    · intro y hy hyR
      simp only [Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_not] at hyR
      by_cases hyR0 : y ∈ st0.R
      · rcases hyR with (h | h) | h
        · exact Or.inl (Finset.mem_insert.2 (Or.inr (h ▸ hcur ▸ hcv)))
        · exact absurd hyR0 h
        · obtain ⟨j, -, hj⟩ := P.mem_earlier.1 h
          exact Or.inr ⟨st0.cur, Finset.mem_insert.2 (Or.inr (hcur ▸ hcv)), hne,
            (P.slot_adj _ _ _ _ hj).1⟩
      · rcases hdel y hy hyR0 with h | ⟨x, hx, hxc, hxy⟩
        · exact Or.inl (Finset.mem_insert.2 (Or.inr h))
        · exact Or.inr ⟨x, Finset.mem_insert.2 (Or.inr hx),
            fun h => hnv (by rw [show u = x from h.symm]; exact hx), hxy⟩

theorem allLive_mono (live : LiveP d) : ∀ (R k t : ℕ) (w : Word d t),
    AllLive live (R + k) t w → AllLive live R t w
  | 0, _, _, _, _ => trivial
  | R + 1, k, t, w, h => by
    have h' : ∀ ℓ : Letter d, live (t + 1) (ext w ℓ) ∧ AllLive live (R + k) (t + 1) (ext w ℓ) := by
      have e : R + 1 + k = (R + k) + 1 := by omega
      rw [e] at h; exact h
    intro ℓ
    exact ⟨(h' ℓ).1, allLive_mono live R k (t + 1) (ext w ℓ) (h' ℓ).2⟩

/-- A live failure at the next move forces a bare failure within two moves. -/
theorem bare_fail_two {t : ℕ} (w : Word d t) (hw : P.live w) (ℓ : Letter d)
    (hℓ : ¬ P.live (ext w ℓ)) : ¬ AllLive P.bareLiveP 2 t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
  obtain ⟨bs, hb, hcur, hpred, hcv, hvS, hvis, hdel⟩ := P.bare_inv w st hst
  have hstep : P.step st ℓ = none := by
    have : (P.run (ext w ℓ)).isSome = false := by
      unfold live at hℓ; simpa using hℓ
    rw [P.run_ext, hst] at this
    simpa using this
  intro hall
  have h1 : ∀ ℓ', P.bareLiveP (t + 1) (ext w ℓ') ∧ AllLive P.bareLiveP 1 (t + 1) (ext w ℓ') := hall
  have hb1 : (P.bareRun (ext w ℓ)).isSome = true := (h1 ℓ).1
  rw [P.bareRun_ext, hb] at hb1
  simp only [Option.bind_some] at hb1
  unfold step at hstep
  unfold bareStep at hb1
  rw [hcur, hpred] at hb1
  cases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at hb1; simp at hb1
  | some u =>
    rw [hs] at hstep hb1
    simp only at hstep hb1
    have huR : u ∉ st.R := by
      intro h; rw [if_pos h] at hstep; simp at hstep
    have hcond : u ∈ P.S ∧ u ∉ bs.visited := by
      by_contra hc; rw [if_neg hc] at hb1; simp at hb1
    obtain ⟨x, hx, hxc, hxu⟩ := (hdel u hcond.1 huR).resolve_left hcond.2
    have hadj : P.G.Adj st.cur u := (P.slot_adj _ _ _ _ hs).1
    obtain ⟨j, hj⟩ := P.slot_cover u (some st.cur) x (hvS hx) hxu.symm
      (fun h => hxc (Option.some.inj h).symm) (fun h => by cases h)
      (fun y hy => by cases hy; exact hadj.symm)
    have h2 := ((h1 ℓ).2 ((1 : Equiv.Perm (Fin d)), j)).1
    have e2 : (P.bareRun (ext (ext w ℓ) ((1 : Equiv.Perm (Fin d)), j))).isSome = true := h2
    rw [P.bareRun_ext, P.bareRun_ext, hb] at e2
    simp only [Option.bind_some] at e2
    have hbs : P.bareStep bs ℓ = some ⟨insert u bs.visited, u, some bs.cur⟩ := by
      unfold bareStep; rw [hcur, hpred, hs]; simp [hcond.1, hcond.2]
    rw [hbs] at e2
    simp only [Option.bind_some] at e2
    unfold bareStep at e2
    simp only [Equiv.Perm.coe_one, id_eq] at e2
    rw [hcur, hj] at e2
    simp [Finset.mem_insert_of_mem hx] at e2

/-- **JN-JB** (scale.md line 272, balance.tex "At any live prefix `I_N ≤ J_{N+1}`"): a live
failure within `Nf` moves forces a bare failure within `Nf + 1` moves (a failure on an erased but
unvisited neighbour is extended by one step back to the earlier pivot that erased it). -/
theorem close_le_bareClose (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w)
    (hc : (P.toTree hd).Close Nf w) : P.bareClose (Nf + 1) w := by
  have key : ∀ (R t : ℕ) (w : Word d t), P.live w → ¬ (P.toTree hd).FullR R w →
      ¬ AllLive P.bareLiveP (R + 1) t w := by
    intro R
    induction R with
    | zero => intro t w _ h; exact absurd trivial h
    | succ R ih =>
      intro t w hw h
      have h' : ¬ ∀ ℓ : Letter d, (P.toTree hd).live (ext w ℓ) ∧ (P.toTree hd).FullR R (ext w ℓ) := h
      push Not at h'
      obtain ⟨ℓ, hℓ⟩ := h'
      by_cases hl : P.live (ext w ℓ)
      · have := ih (t + 1) (ext w ℓ) hl (hℓ hl)
        intro hall
        exact this ((hall : ∀ ℓ', _ ∧ _) ℓ).2
      · intro hall
        exact P.bare_fail_two w hw ℓ hl (allLive_mono P.bareLiveP 2 R t w
          (by rw [show 2 + R = R + 1 + 1 by omega]; exact hall))
  exact key Nf t w hw hc

section BareSum

open DeletionTree

open Classical in
/-- Indicator of bare-live histories. -/
noncomputable def bareInd : Fn d := fun t w => if P.bareLiveP t w then 1 else 0

/-- `S_j(w) = P(bare-alive at t + j | w)`. -/
noncomputable def bareSurv (j : ℕ) : Fn d := fun t w => condE P.bareInd j t w

/-- `Ψ_r = Σ_{j<r} S_j`. -/
noncomputable def barePsi (r : ℕ) : Fn d := fun t w => ∑ j ∈ Finset.range r, P.bareSurv j t w

theorem bareLive_closed (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    P.bareLiveP (t + 1) (ext w ℓ) → P.bareLiveP t w := by
  intro h
  show (P.bareRun w).isSome = true
  have h' : (P.bareRun (ext w ℓ)).isSome = true := h
  rw [P.bareRun_ext] at h'
  cases hb : P.bareRun w with
  | none => rw [hb] at h'; simp at h'
  | some _ => rfl

theorem bareRun_slot {t : ℕ} (w : Word d t) {ℓ ℓ' : Letter d} (h : ℓ.1 ℓ.2 = ℓ'.1 ℓ'.2) :
    P.bareRun (ext w ℓ) = P.bareRun (ext w ℓ') := by
  rw [P.bareRun_ext, P.bareRun_ext]
  congr 1; funext bs
  unfold bareStep; rw [h]

/-- `S_j` depends only on the bare state. -/
theorem bareSurv_state : ∀ (j t : ℕ) (w w' : Word d t), P.bareRun w = P.bareRun w' →
    P.bareSurv j t w = P.bareSurv j t w'
  | 0, t, w, w', h => by
    show P.bareInd t w = P.bareInd t w'
    unfold bareInd bareLiveP; rw [h]
  | j + 1, t, w, w', h => by
    show avgL (fun ℓ => condE P.bareInd j (t + 1) (ext w ℓ)) =
      avgL (fun ℓ => condE P.bareInd j (t + 1) (ext w' ℓ))
    congr 1; funext ℓ
    exact bareSurv_state j (t + 1) _ _ (by rw [P.bareRun_ext, P.bareRun_ext, h])

theorem bareSurv_dead : ∀ (j t : ℕ) (w : Word d t), ¬ P.bareLiveP t w → P.bareSurv j t w = 0
  | 0, t, w, h => by show P.bareInd t w = 0; unfold bareInd; rw [if_neg h]
  | j + 1, t, w, h => by
    show avgL (fun ℓ => condE P.bareInd j (t + 1) (ext w ℓ)) = 0
    have : ∀ ℓ, condE P.bareInd j (t + 1) (ext w ℓ) = 0 := fun ℓ =>
      bareSurv_dead j (t + 1) (ext w ℓ) (fun h' => h (P.bareLive_closed t w ℓ h'))
    simp only [this]; unfold avgL; simp

theorem bareSurv_bounds (hd : 2 ≤ d) (j t : ℕ) (w : Word d t) :
    0 ≤ P.bareSurv j t w ∧ P.bareSurv j t w ≤ 1 := by
  have h0 : ∀ t (w : Word d t), (fun _ _ => (0 : ℝ)) t w ≤ P.bareInd t w := by
    intro t w; unfold bareInd; split_ifs <;> norm_num
  have h1 : ∀ t (w : Word d t), P.bareInd t w ≤ (fun _ _ => (1 : ℝ)) t w := by
    intro t w; unfold bareInd; split_ifs <;> norm_num
  constructor
  · have := s1_condE_mono (F := fun _ _ => (0 : ℝ)) 0 (fun t _ w => h0 t w) j t w (Nat.zero_le _)
    rwa [s1_condE_zero] at this
  · have := s1_condE_mono (G := fun _ _ => (1 : ℝ)) 0 (fun t _ w => h1 t w) j t w (Nat.zero_le _)
    rwa [s1_condE_const hd] at this

/-- A fixed slot is selected with probability `1/d`. -/
theorem avgL_slot_ind (hd : 2 ≤ d) (s : Fin d) :
    avgL (fun ℓ : Letter d => if ℓ.1 ℓ.2 = s then (1 : ℝ) else 0) = 1 / d := by
  rw [am_avgL_eq]
  have h : ∀ π : Equiv.Perm (Fin d), ∑ i, (if π i = s then (1 : ℝ) else 0) = 1 := by
    intro π
    have e : ∀ i, (π i = s) ↔ (i = π.symm s) := fun i => by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  push_cast
  field_simp

/-- A possible bare failure within `R` moves has probability at least `d^{-R}`. -/
theorem bareSurv_close (hd : 2 ≤ d) : ∀ (R t : ℕ) (w : Word d t),
    ¬ AllLive P.bareLiveP R t w → P.bareSurv R t w ≤ 1 - 1 / (d : ℝ) ^ R
  | 0, t, w, h => absurd trivial h
  | R + 1, t, w, h => by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h' : ¬ ∀ ℓ : Letter d, P.bareLiveP (t + 1) (ext w ℓ) ∧
        AllLive P.bareLiveP R (t + 1) (ext w ℓ) := h
    push Not at h'
    obtain ⟨ℓ0, hℓ0⟩ := h'
    have hc : P.bareSurv R (t + 1) (ext w ℓ0) ≤ 1 - 1 / (d : ℝ) ^ R := by
      by_cases hl : P.bareLiveP (t + 1) (ext w ℓ0)
      · exact bareSurv_close hd R (t + 1) (ext w ℓ0) (hℓ0 hl)
      · rw [P.bareSurv_dead R (t + 1) (ext w ℓ0) hl]
        have : 1 / (d : ℝ) ^ R ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ hd1
        linarith
    have hpt : ∀ ℓ : Letter d, P.bareSurv R (t + 1) (ext w ℓ) ≤
        1 - (1 / (d : ℝ) ^ R) * (if ℓ.1 ℓ.2 = ℓ0.1 ℓ0.2 then (1 : ℝ) else 0) := by
      intro ℓ
      by_cases hs : ℓ.1 ℓ.2 = ℓ0.1 ℓ0.2
      · rw [if_pos hs, mul_one, P.bareSurv_state R (t + 1) _ _ (P.bareRun_slot w hs)]
        exact hc
      · rw [if_neg hs, mul_zero, sub_zero]
        exact (P.bareSurv_bounds hd R (t + 1) _).2
    have e : P.bareSurv (R + 1) t w = avgL (fun ℓ => P.bareSurv R (t + 1) (ext w ℓ)) := rfl
    rw [e]
    refine le_trans (am_avgL_mono hpt) (le_of_eq ?_)
    rw [am_avgL_sub, am_avgL_const hd, am_avgL_smul, avgL_slot_ind hd, pow_succ]
    field_simp

theorem barePsi_step (r t : ℕ) (w : Word d t) :
    avgL (fun ℓ => P.barePsi r (t + 1) (ext w ℓ)) = ∑ j ∈ Finset.range r, P.bareSurv (j + 1) t w := by
  unfold barePsi
  induction r with
  | zero => simp only [Finset.sum_range_zero]; unfold avgL; simp
  | succ r ih =>
    simp only [Finset.sum_range_succ]
    rw [am_avgL_add, ih]
    rfl

end BareSum

open DeletionTree in
/-- **JB-SUM** (scale.md line 266, balance.tex "the expected remaining sum of `J_r` is at most
`r d^r`"): from any bare prefix. -/
theorem bareClose_sum (hd : 2 ≤ d) (r : ℕ) :
    UnifRem P.bareLiveP (P.bareCloseInd r) ((r : ℝ) * (d : ℝ) ^ r) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr : (0 : ℝ) < (d : ℝ) ^ r := by positivity
  -- `J ≤ d^r (1 - S_r)` on bare-live rows
  have hJ : ∀ t, 0 ≤ t → ∀ w : Word d t, P.bareLiveP t w →
      P.bareCloseInd r t w ≤ (d : ℝ) ^ r * (1 - P.bareSurv r t w) := by
    intro t _ w _
    unfold bareCloseInd
    split_ifs with hc
    · have := P.bareSurv_close hd r t w hc
      have e : (d : ℝ) ^ r * (1 / (d : ℝ) ^ r) = 1 := by field_simp
      have := mul_le_mul_of_nonneg_left (show 1 / (d : ℝ) ^ r ≤ 1 - P.bareSurv r t w by linarith)
        hdr.le
      linarith
    · exact mul_nonneg hdr.le (by linarith [(P.bareSurv_bounds hd r t w).2])
  -- the potential bound for `1 - S_r`
  have hpot : ∀ k t (w : Word d t), remSum P.bareLiveP (fun t w => 1 - P.bareSurv r t w) k t w ≤
      (r : ℝ) := by
    intro k t w
    have hl : ∀ t, 0 ≤ t → ∀ w : Word d t, P.bareLiveP t w →
        (fun t w => -P.barePsi r t w) t w + (fun t w => 1 - P.bareSurv r t w) t w ≤
          avgL (fun ℓ => (fun t w => -P.barePsi r t w) (t + 1) (ext w ℓ)) := by
      intro t _ w hw
      try dsimp only
      rw [show (fun ℓ => -P.barePsi r (t + 1) (ext w ℓ)) =
          fun ℓ => (-1) * P.barePsi r (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul,
        P.barePsi_step]
      have h0 : P.bareSurv 0 t w = 1 := by
        show P.bareInd t w = 1; unfold bareInd; rw [if_pos hw]
      have tel := Finset.sum_range_sub' (fun j => P.bareSurv j t w) r
      unfold barePsi
      rw [Finset.sum_sub_distrib] at tel
      linarith
    have hdd : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ P.bareLiveP t w →
        (fun t w => -P.barePsi r t w) t w ≤
          avgL (fun ℓ => (fun t w => -P.barePsi r t w) (t + 1) (ext w ℓ)) := by
      intro t _ w hw
      try dsimp only
      rw [show (fun ℓ => -P.barePsi r (t + 1) (ext w ℓ)) =
          fun ℓ => (-1) * P.barePsi r (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul,
        P.barePsi_step]
      unfold barePsi
      simp only [P.bareSurv_dead _ t w hw, Finset.sum_const_zero]
      norm_num
    have h := s1_remSum_le P.bareLiveP P.bareLive_closed (fun t w => -P.barePsi r t w)
      (fun t w => 1 - P.bareSurv r t w) 0 hl hdd k t w (Nat.zero_le _)
    have hc : condE (fun t w => -P.barePsi r t w) k t w ≤ 0 := by
      have := s1_condE_mono (F := fun t w => -P.barePsi r t w) (G := fun _ _ => (0 : ℝ)) 0
        (fun t _ w => by
          try dsimp only
          have : 0 ≤ P.barePsi r t w :=
            Finset.sum_nonneg fun j _ => (P.bareSurv_bounds hd j t w).1
          linarith) k t w (Nat.zero_le _)
      rwa [s1_condE_zero] at this
    have hΨ : P.barePsi r t w ≤ r := by
      unfold barePsi
      calc ∑ j ∈ Finset.range r, P.bareSurv j t w ≤ ∑ _j ∈ Finset.range r, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (P.bareSurv_bounds hd j t w).2
        _ = r := by simp
    try dsimp only at h
    linarith
  intro k t w
  have h1 := s1_remSum_mono P.bareLiveP (Y := P.bareCloseInd r)
    (Y' := fun t w => (d : ℝ) ^ r * (1 - P.bareSurv r t w)) 0 hJ k t w (Nat.zero_le _)
  rw [s1_remSum_smul P.bareLiveP ((d : ℝ) ^ r) (fun t w => 1 - P.bareSurv r t w)] at h1
  have := mul_le_mul_of_nonneg_left (hpot k t w) hdr.le
  linarith

/-! ## Cycle sums (walks.md §2) -/

/-- The graph of the problem restricted to `S`. -/
def GS : SimpleGraph V where
  Adj u v := P.G.Adj u v ∧ u ∈ P.S ∧ v ∈ P.S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => P.G.loopless.irrefl v h.1⟩

instance : DecidableRel P.GS.Adj := fun u v =>
  inferInstanceAs (Decidable (P.G.Adj u v ∧ u ∈ P.S ∧ v ∈ P.S))

/-- **GS-DEG.** The slot structure forces maximum degree `≤ d + 1` in `G[S]` (so walks.md applies). -/
theorem GS_degree_le [Fintype V] (v : V) : P.GS.degree v ≤ d + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : ∃ x, P.G.Adj v x
  · obtain ⟨x, hvx⟩ := hx
    have hsub : P.GS.neighborFinset v ⊆
        insert x ((Finset.univ : Finset (Fin d)).biUnion fun j => (P.slots v (some x) j).toFinset) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨hadj, -, huS⟩ := hu
      by_cases hux : u = x
      · exact Finset.mem_insert.2 (Or.inl hux)
      · obtain ⟨j, hj⟩ := P.slot_cover v (some x) u huS hadj (fun h => hux (Option.some.inj h).symm)
          (fun h => by cases h) (fun y hy => by cases hy; exact hvx)
        refine Finset.mem_insert.2 (Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩))
        simp [hj]
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have hb : ((Finset.univ : Finset (Fin d)).biUnion fun j => (P.slots v (some x) j).toFinset).card ≤ d := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j : Fin d, (P.slots v (some x) j).toFinset.card ≤ ∑ _j : Fin d, 1 :=
            Finset.sum_le_sum fun j _ => by cases P.slots v (some x) j <;> simp
        _ = d := by simp
    omega
  · push Not at hx
    have : P.GS.neighborFinset v = ∅ := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun h => hx u h.1
    rw [this]; simp

end DirectedProblem

/-- The cycle sum `D(v) = Σ_{C ∋ v} d^{-|C|}` over unoriented simple cycles through `v`
(walks.md line 114). A cycle of length `L ≥ 3` through `v` is counted through its two
orientations `v → u → ⋯ → v`, i.e. a neighbour `u` and a simple path from `u` to `v` of length
`L - 1 ≥ 2`, with weight `d^{-1} d^{-(L-1)}`; hence the factor `1/2`. -/
noncomputable def cycleSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) : ℝ :=
  (1 / 2) * ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * Walks.greenTail G d 2 u v

/-- **WALKS-14** (walks.md (T1) second part, (14), D-charge): `sup_a Σ_v G(a,v) D(v) ≤ C_d`. -/
theorem green_cycle_bound {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, ∑ v, Walks.greenFn G d a v * cycleSum G d v ≤ C := by
  -- walks.md (14), D-part: proved in `WalksCycle.lean` with `cycleSum` written out.
  obtain ⟨C, hC⟩ := Walks.green_cycle_bound_explicit hd
  exact ⟨C, fun V _ _ G _ hdeg a => hC V G hdeg a⟩

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The cycle charge `D(v_s)` at the current vertex of a bare history. -/
noncomputable def bareCycleCharge [Fintype V] : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => cycleSum P.GS d bs.cur
  | none => 0


/-! ## The order-independent damping (scale.md (11)) -/

/-- `D⁺` sandwiches the cycle sum: `D(v) ≤ D⁺(v) ≤ min(1, D(v) + 1/(n+1))` (scale.md line 258). -/
def DampSandwich [Fintype V] (Dp : V → ℝ) (n : ℕ) : Prop :=
  ∀ v, cycleSum P.GS d v ≤ Dp v ∧ Dp v ≤ min 1 (cycleSum P.GS d v + 1 / ((n : ℝ) + 1))

/-- `D⁺(v_s)` at the current vertex of a live history. -/
noncomputable def chargeD (Dp : V → ℝ) : Fn d := fun _ w =>
  match P.run w with
  | some st => Dp st.cur
  | none => 0

/-- The damping charge `R_t = Σ_{s<t} (D⁺(v_s) + J^b_s)` over live prefixes, window `rb + 1`
(scale.md (11)). -/
noncomputable def dampCharge (Dp : V → ℝ) (rb : ℕ) : Fn d :=
  cumSum P.liveP (fun t w => P.chargeD Dp t w + P.bareCloseInd (rb + 1) t w)

open Classical in
/-- The damping step factor `g_s = (1 - D⁺(v_s)/2)^b 2^{-b J^b_s}` (scale.md (11)); it depends on
the row only (known before the order is drawn). -/
noncomputable def dampStep (Dp : V → ℝ) (rb bexp : ℕ) : Factor d := fun _ w _ =>
  match P.run w with
  | some st => (1 - Dp st.cur / 2) ^ bexp * (if P.bareClose (rb + 1) w then ((1 : ℝ) / 2) ^ bexp else 1)
  | none => 1

/-- `U_t = ∏_{s<t} g_s`. -/
noncomputable def dampU (Dp : V → ℝ) (rb bexp : ℕ) : Fn d := Dw (P.dampStep Dp rb bexp)

/-- One damping step: `2^{-b(D+J)} ≤ (1-D/2)^b 2^{-bJ} ≤ e^{-b(D+J)/2}` for `D ∈ [0,1]`,
`J ∈ {0,1}`. -/
theorem damp_step_bounds {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (b : ℕ) (J : Prop) [Decidable J] :
    ((1 : ℝ) / 2) ^ ((b : ℝ) * (D + if J then 1 else 0)) ≤
        (1 - D / 2) ^ b * (if J then ((1 : ℝ) / 2) ^ b else 1) ∧
      (1 - D / 2) ^ b * (if J then ((1 : ℝ) / 2) ^ b else 1) ≤
        Real.exp (-(b : ℝ) * (D + if J then 1 else 0) / 2) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hB : ((1 : ℝ) / 2) ^ D ≤ 1 - D / 2 := by
    have := rpow_one_add_le_one_add_mul_self (s := -1 / 2) (by norm_num) hD0 hD1
    have e : (1 : ℝ) + -1 / 2 = 1 / 2 := by norm_num
    rw [e] at this; linarith
  have hE : 1 - D / 2 ≤ Real.exp (-(D / 2)) := by have := Real.add_one_le_exp (-(D / 2)); linarith
  have h12 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  have hDpos : 0 ≤ ((1 : ℝ) / 2) ^ D := Real.rpow_nonneg hhalf.le D
  have hlow1 : ((1 : ℝ) / 2) ^ ((b : ℝ) * D) ≤ (1 - D / 2) ^ b := by
    rw [mul_comm, Real.rpow_mul hhalf.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hDpos hB b
  have hup1 : (1 - D / 2) ^ b ≤ Real.exp (-(b : ℝ) * D / 2) := by
    calc (1 - D / 2) ^ b ≤ Real.exp (-(D / 2)) ^ b := pow_le_pow_left₀ (by linarith) hE b
      _ = Real.exp (-(b : ℝ) * D / 2) := by rw [← Real.exp_nat_mul]; ring_nf
  have hp0 : 0 ≤ (1 - D / 2) ^ b := pow_nonneg (by linarith) b
  by_cases hJ : J
  · simp only [if_pos hJ]
    have e1 : ((1 : ℝ) / 2) ^ ((b : ℝ) * (D + 1)) =
        ((1 : ℝ) / 2) ^ ((b : ℝ) * D) * ((1 : ℝ) / 2) ^ b := by
      rw [mul_add, mul_one, Real.rpow_add hhalf, Real.rpow_natCast]
    have hup2 : ((1 : ℝ) / 2) ^ b ≤ Real.exp (-(b : ℝ) / 2) := by
      calc ((1 : ℝ) / 2) ^ b ≤ Real.exp (-(1 / 2)) ^ b := pow_le_pow_left₀ hhalf.le h12 b
        _ = Real.exp (-(b : ℝ) / 2) := by rw [← Real.exp_nat_mul]; ring_nf
    refine ⟨?_, ?_⟩
    · rw [e1]; exact mul_le_mul_of_nonneg_right hlow1 (pow_nonneg hhalf.le b)
    · have e2 : Real.exp (-(b : ℝ) * (D + 1) / 2) =
          Real.exp (-(b : ℝ) * D / 2) * Real.exp (-(b : ℝ) / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [e2]
      exact mul_le_mul hup1 hup2 (pow_nonneg hhalf.le b) (Real.exp_pos _).le
  · simp only [if_neg hJ, add_zero, mul_one]
    exact ⟨hlow1, hup1⟩

/-- **DAMP-ALG** (scale.md line 272): `2^{-b R_t} ≤ U_t ≤ e^{-b R_t/2}` when `0 ≤ D⁺ ≤ 1`. -/
theorem dampU_bounds (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) {t : ℕ}
    (w : Word d t) (hw : P.live w) :
    ((1 : ℝ) / 2) ^ ((bexp : ℝ) * P.dampCharge Dp rb t w) ≤ P.dampU Dp rb bexp t w ∧
      P.dampU Dp rb bexp t w ≤ Real.exp (-(bexp : ℝ) * P.dampCharge Dp rb t w / 2) := by
  classical
  induction t with
  | zero =>
    have hU : P.dampU Dp rb bexp 0 w = 1 := rfl
    have hR : P.dampCharge Dp rb 0 w = 0 := rfl
    rw [hU, hR]; simp
  | succ t ih =>
    have hw' : P.live (Fin.tail w) := by
      have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
      exact P.live_of_ext (Fin.tail w) (w 0) (by rw [hext]; exact hw)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run (Fin.tail w)).isSome = true from hw')
    obtain ⟨ihl, ihu⟩ := ih (Fin.tail w) hw'
    set R := P.dampCharge Dp rb t (Fin.tail w) with hRdef
    set U := P.dampU Dp rb bexp t (Fin.tail w) with hUdef
    have hU : P.dampU Dp rb bexp (t + 1) w =
        U * ((1 - Dp st.cur / 2) ^ bexp *
          (if P.bareClose (rb + 1) (Fin.tail w) then ((1 : ℝ) / 2) ^ bexp else 1)) := by
      show Dw (P.dampStep Dp rb bexp) t (Fin.tail w) * P.dampStep Dp rb bexp t (Fin.tail w) (w 0) = _
      simp only [dampStep, hst]
      rfl
    have hR : P.dampCharge Dp rb (t + 1) w = R +
        (Dp st.cur + if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) := by
      show cumSum P.liveP _ t (Fin.tail w) + (if P.liveP t (Fin.tail w) then _ else 0) = _
      rw [if_pos (show P.liveP t (Fin.tail w) from hw')]
      simp only [chargeD, bareCloseInd, hst]
      rfl
    obtain ⟨hl, hu⟩ := damp_step_bounds (hDp st.cur).1 (hDp st.cur).2 bexp
      (P.bareClose (rb + 1) (Fin.tail w))
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hU0 : 0 ≤ U := le_trans (Real.rpow_nonneg hhalf.le _) ihl
    rw [hU, hR]
    constructor
    · rw [mul_add, Real.rpow_add hhalf]
      exact mul_le_mul ihl hl (Real.rpow_nonneg hhalf.le _) hU0
    · have e : Real.exp (-(bexp : ℝ) * (R + (Dp st.cur +
          if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0)) / 2) =
          Real.exp (-(bexp : ℝ) * R / 2) * Real.exp (-(bexp : ℝ) * (Dp st.cur +
            if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      exact mul_le_mul ihu hu (le_trans (Real.rpow_nonneg hhalf.le _) hl) (Real.exp_pos _).le

end DirectedProblem

end CritFPTAS
