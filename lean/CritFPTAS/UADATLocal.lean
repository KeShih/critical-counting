import CritFPTAS.PublicTableBall

/-!
# UA-DA-T, part 1: ball-local quantities (algorithm.md §2–§3, scale.md §6)

Sources (verbatim):

* `proof/algorithm.md` §2: "Deterministic reads in a fixed radius are allowed."
* `proof/algorithm.md` §3: "All availability tests need only the fixed neighborhood at arrival."
* `proof/scale.md` §6: "These factors are positive rationals at most one, known at departure before
  the order is drawn. Only previous departures at bounded distance are needed to evaluate `J_s^b`.
  Hence `U_t` itself is a contact product on the table in (A2)."

A quantity `F t w ℓ` attached to a move `(w, ℓ)` is **ball-local of radius `R`** (`BallLocal`) if,
at every live history `w` with state `st`, it is a fixed function of the time, the incoming dart
`(st.pred, st.cur)`, the raw letter and the report `ballRep R w st.cur` of the deterministic ball
read of radius `R` (`PublicTable.ballRead P R`, the `G[S]`-ball of radius `R` around the current
vertex with the past type of each of its vertices).  These are exactly the quantities a matrix of a
table reading on `ballRead P R` may use.

* `ballRep`, `BallLocal`, `BallLocalW` (no letter), closure lemmas (`map`, `map₂`, `toFun`,
  `compW`), monotonicity in the radius (`BallLocal.mono`) and one-step-ahead decoding
  (`BallLocalW.next`: a ball-local quantity of the *child* `ext w ℓ` is decodable from the parent's
  report of radius `R + 1`, the arrival type of the parent being known).
* Base cases: liveness of a move (`ballLocal_liveExt`), the HYP-M table factor
  (`ballLocal_tableFactor`), the damping step `g_s` (`ballLocal_dampStep`, the bare window test
  `J^b`).
* The companion choice (algorithm.md §3, "use a permutation with a live slot first … Select the
  first available such permutation by a fixed order"): `firstLive`, `live_firstLive`,
  `ballLocal_firstLive`, `ballLocal_liveChild`.
-/

namespace CritFPTAS

open Finset

/-- The first position of an order (`d ≥ 2`). -/
def pos0 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Liveness of a move depends on the letter only through the selected slot `ℓ.1 ℓ.2`. -/
theorem step_isSome_congr (st : WalkState V) {ℓ ℓ' : Letter d} (h : ℓ.1 ℓ.2 = ℓ'.1 ℓ'.2) :
    (P.step st ℓ).isSome = (P.step st ℓ').isSome := by
  unfold step
  rw [h]
  cases P.slots st.cur st.pred (ℓ'.1 ℓ'.2) with
  | none => rfl
  | some u => by_cases hu : u ∈ st.R <;> simp [hu]

variable [Fintype V]

/-- The report of the deterministic ball read of radius `R` at the history `w` whose current
vertex is `c`: the vertices of the `G[S]`-ball `B_R(c)` (in the fixed order of `Finset.toList`),
each with its past type. -/
noncomputable def ballRep (R : ℕ) {t : ℕ} (w : Word d t) (c : V) : TrialReport V d :=
  (P.gsBall R c).toList.map fun a => (a, P.pastType w a)

/-- **Ball-local quantities of radius `R`** (algorithm.md §2, "Deterministic reads in a fixed
radius are allowed"): at every live history `w` with state `st`, `F t w ℓ` is a fixed function of
the time, the incoming dart, the raw letter and the ball report of radius `R`. -/
def BallLocal (R : ℕ) {α : Type*} (F : ∀ t : ℕ, Word d t → Letter d → α) : Prop :=
  ∃ f : ℕ → Option V → V → Letter d → TrialReport V d → α,
    ∀ (t : ℕ) (w : Word d t) (st : WalkState V) (ℓ : Letter d), P.run w = some st →
      F t w ℓ = f t st.pred st.cur ℓ (P.ballRep R w st.cur)

/-- Ball-local quantities attached to a history (no letter). -/
def BallLocalW (R : ℕ) {α : Type*} (F : ∀ t : ℕ, Word d t → α) : Prop :=
  P.BallLocal R (fun t w _ => F t w)

variable {P}

/-! ## Closure (proved) -/

theorem BallLocal.map {R : ℕ} {α β : Type*} {F : ∀ t : ℕ, Word d t → Letter d → α}
    (h : P.BallLocal R F) (g : ℕ → Letter d → α → β) :
    P.BallLocal R (fun t w ℓ => g t ℓ (F t w ℓ)) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun t p c ℓ o => g t ℓ (f t p c ℓ o), fun t w st ℓ hst => by dsimp only; rw [hf t w st ℓ hst]⟩

theorem BallLocal.map₂ {R : ℕ} {α β γ : Type*} {F : ∀ t : ℕ, Word d t → Letter d → α}
    {G : ∀ t : ℕ, Word d t → Letter d → β} (hF : P.BallLocal R F) (hG : P.BallLocal R G)
    (g : ℕ → Letter d → α → β → γ) :
    P.BallLocal R (fun t w ℓ => g t ℓ (F t w ℓ) (G t w ℓ)) := by
  obtain ⟨f₁, h₁⟩ := hF
  obtain ⟨f₂, h₂⟩ := hG
  exact ⟨fun t p c ℓ o => g t ℓ (f₁ t p c ℓ o) (f₂ t p c ℓ o),
    fun t w st ℓ hst => by dsimp only; rw [h₁ t w st ℓ hst, h₂ t w st ℓ hst]⟩

theorem BallLocalW.map {R : ℕ} {α β : Type*} {F : ∀ t : ℕ, Word d t → α}
    (h : P.BallLocalW R F) (g : ℕ → α → β) : P.BallLocalW R (fun t w => g t (F t w)) :=
  BallLocal.map h (fun t _ a => g t a)

theorem BallLocalW.map₂ {R : ℕ} {α β γ : Type*} {F : ∀ t : ℕ, Word d t → α}
    {G : ∀ t : ℕ, Word d t → β} (hF : P.BallLocalW R F) (hG : P.BallLocalW R G)
    (g : ℕ → α → β → γ) : P.BallLocalW R (fun t w => g t (F t w) (G t w)) :=
  BallLocal.map₂ hF hG (fun t _ a b => g t a b)

/-- A letter-dependent ball-local quantity, curried: the whole table `ℓ ↦ F t w ℓ` is ball-local. -/
theorem BallLocal.toFun {R : ℕ} {α : Type*} {F : ∀ t : ℕ, Word d t → Letter d → α}
    (h : P.BallLocal R F) : P.BallLocalW R (fun t w => fun ℓ => F t w ℓ) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun t p c _ o => fun ℓ => f t p c ℓ o, fun t w st _ hst => by
    funext ℓ; dsimp only; exact hf t w st ℓ hst⟩

/-- Evaluating a ball-local quantity at a ball-local letter. -/
theorem BallLocal.compW {R : ℕ} {α : Type*} {F : ∀ t : ℕ, Word d t → Letter d → α}
    (hF : P.BallLocal R F) {ℓs : ∀ t : ℕ, Word d t → Letter d} (hℓ : P.BallLocalW R ℓs) :
    P.BallLocalW R (fun t w => F t w (ℓs t w)) :=
  BallLocalW.map₂ hF.toFun hℓ (fun _ φ ℓ => φ ℓ)

/-- A ball-local quantity of the history, as a quantity of the move. -/
theorem BallLocalW.toLocal {R : ℕ} {α : Type*} {F : ∀ t : ℕ, Word d t → α}
    (h : P.BallLocalW R F) : P.BallLocal R (fun t w _ => F t w) := h

/-! ## Looking up past types in a report -/

omit [Fintype V] in
/-- The past type recorded for the address `a` in a report (`none` if `a` is not listed). -/
def lookupRep (o : TrialReport V d) (a : V) : Option (MoveType V d) :=
  (o.find? (fun e => decide (e.1 = a))).bind Prod.snd

variable (P) in
/-- On the ball, the report of radius `R` records the true past types. -/
theorem lookupRep_ballRep {R : ℕ} {t : ℕ} (w : Word d t) {c a : V} (ha : a ∈ P.gsBall R c) :
    lookupRep (P.ballRep R w c) a = P.pastType w a := by
  unfold lookupRep ballRep
  rw [List.find?_map]
  have hfind : ((P.gsBall R c).toList.find?
      ((fun e : V × Option (MoveType V d) => decide (e.1 = a)) ∘ fun a' => (a', P.pastType w a'))) =
      some a := by
    have hsome : ((P.gsBall R c).toList.find?
        ((fun e : V × Option (MoveType V d) => decide (e.1 = a)) ∘
          fun a' => (a', P.pastType w a'))).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨a, Finset.mem_toList.2 ha, by simp⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
    have := List.find?_some hx
    simp only [Function.comp_apply, decide_eq_true_eq] at this
    rw [hx, this]
  rw [hfind]
  rfl

/-! ## Radius and one step ahead -/

/-- **Monotonicity in the radius.**  The report of radius `R' ≥ R` determines the report of
radius `R`: `B_R(c) ⊆ B_{R'}(c)` is a static set and its past types are looked up in the larger
report.  (algorithm.md §2: reads "in a fixed radius"; any larger fixed radius will do.) -/
theorem BallLocal.mono {R R' : ℕ} (hRR : R ≤ R') {α : Type*} {F : ∀ t : ℕ, Word d t → Letter d → α}
    (h : P.BallLocal R F) : P.BallLocal R' F := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun t p c ℓ o => f t p c ℓ ((P.gsBall R c).toList.map fun a => (a, lookupRep o a)),
    fun t w st ℓ hst => ?_⟩
  rw [hf t w st ℓ hst]
  congr 1
  have key := fun a (ha : a ∈ P.gsBall R st.cur) =>
    lookupRep_ballRep P w (R := R') (P.gsBall_mono hRR _ ha)
  unfold ballRep at key ⊢
  refine List.map_congr_left fun a ha => ?_
  rw [key a (Finset.mem_toList.1 ha)]

/-- **One step ahead** (algorithm.md §3, "The final trial block can be moved to the preceding
step, conditioning on the terminal dart and last raw letter … supplying the known last departure
type there"): a ball-local quantity (radius `R`) of the child `ext w ℓ` is a fixed function of the
parent's time, incoming dart, the letter `ℓ` and the parent's ball report of radius `R + 1`.
Indeed the child's dart is `(cur, slot target)`, `B_R(target) ⊆ B_{R+1}(cur)`, and the child's past
types differ from the parent's only at `cur`, whose type is `(pred, ℓ)`. -/
theorem BallLocalW.next {R : ℕ} {α : Type*} {F : ∀ t : ℕ, Word d t → α} (h : P.BallLocalW R F) :
    ∃ f : ℕ → Option V → V → Letter d → TrialReport V d → α,
      ∀ (t : ℕ) (w : Word d t) (st : WalkState V) (ℓ : Letter d), P.run w = some st →
        P.live (ext w ℓ) → F (t + 1) (ext w ℓ) = f t st.pred st.cur ℓ (P.ballRep (R + 1) w st.cur) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun t p c ℓ o => g (t + 1) (some c) ((P.slots c p (ℓ.1 ℓ.2)).getD c) ℓ
    ((P.gsBall R ((P.slots c p (ℓ.1 ℓ.2)).getD c)).toList.map fun a =>
      (a, if c = a then some (p, ℓ) else lookupRep o a)), fun t w st ℓ hst hlive => ?_⟩
  have hrun : P.run (ext w ℓ) = P.step st ℓ := by rw [P.run_ext, hst]; rfl
  obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 (show (P.run (ext w ℓ)).isSome = true from hlive)
  rw [hrun] at hst'
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hst'
  have hrun' : P.run (ext w ℓ) =
      some ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, u, some st.cur⟩ := by
    rw [hrun]; exact hst'
  have hg' := hg (t + 1) (ext w ℓ) _ ℓ hrun'
  simp only at hg'
  rw [hg']
  simp only [hu, Option.getD_some]
  congr 1
  have I := P.run_inv w st hst
  have hadj : P.GS.Adj st.cur u := ⟨(P.slot_adj _ _ _ _ hu).1, I.sub I.cur_mem, I.sub huR⟩
  have key : ∀ a ∈ P.gsBall R u, P.pastType (ext w ℓ) a =
      if st.cur = a then some (st.pred, ℓ) else lookupRep (P.ballRep (R + 1) w st.cur) a := by
    intro a haB
    have haB' : a ∈ P.gsBall (R + 1) st.cur := by
      simp only [DirectedProblem.gsBall, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj, haB⟩
    have hpt := P.pastType_succ_of_run (ext w ℓ) (st0 := st) (by simpa [ext] using hst) a
    rw [hpt, lookupRep_ballRep P w haB']
    simp [ext]
  unfold ballRep
  refine List.map_congr_left fun a ha => ?_
  rw [key a (Finset.mem_toList.1 ha)]
  rfl

/-! ## Base cases -/

/-- **Liveness of a move is ball-local of radius `2`** (algorithm.md §3, "All availability tests
need only the fixed neighborhood at arrival"): the move `(w, ℓ)` is live iff the selected slot holds
a vertex of the residual set, which lies in `B_1(cur)` when it is in `S`, and membership in the
residual set on `B_1(cur)` is decoded from the ball report of radius `2` (`mem_decodeR_iff`). -/
theorem ballLocal_liveExt {R : ℕ} (hR : 2 ≤ R) :
    P.BallLocal R (fun t w ℓ => (P.run (ext w ℓ)).isSome) := by
  classical
  refine ⟨fun _ p c ℓ o => match P.slots c p (ℓ.1 ℓ.2) with
    | none => false
    | some u => decide (u ∈ P.decodeR o), fun t w st ℓ hst => ?_⟩
  have hrun : P.run (ext w ℓ) = P.step st ℓ := by rw [P.run_ext, hst]; rfl
  simp only
  rw [hrun]
  have I := P.run_inv w st hst
  unfold step
  rcases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with _ | u
  · rfl
  · have hiff : u ∈ P.decodeR (P.ballRep R w st.cur) ↔ u ∈ st.R := by
      by_cases huS : u ∈ P.S
      · have hadj := (P.slot_adj _ _ _ _ hs).1
        have hu1 : u ∈ P.gsBall 1 st.cur :=
          P.mem_gsBall_succ_of_adj (P.mem_gsBall_self 0 st.cur) ⟨hadj, I.sub I.cur_mem, huS⟩
        exact P.mem_decodeR_iff w hst (r := 1) (Rb := R) (by omega) hu1
      · constructor
        · intro h; exact absurd (P.decodeR_subset _ h) huS
        · intro h; exact absurd (I.sub h) huS
    by_cases hu : u ∈ st.R
    · simp [hu, hiff.2 hu]
    · simp [hu, mt hiff.1 hu]

/-- **The HYP-M table factor is ball-local** (ScaleLocal: "`D/U` is a contact product with
fixed-radius deterministic reads"): on a live history it is `tab(view_r(st), ℓ)` on live moves and
`1` on failed moves; the view is decoded from the report of radius `R ≥ r + 1` (`decodeView_eq`) and
the liveness of the move from radius `R ≥ 2`. -/
theorem ballLocal_tableFactor {r R : ℕ} (tab : LocalTable d r) (hR : r + 1 ≤ R) (hR2 : 2 ≤ R) :
    P.BallLocal R (P.tableFactor tab) := by
  obtain ⟨f, hf⟩ := ballLocal_liveExt (P := P) hR2
  refine ⟨fun t p c ℓ o => if f t p c ℓ o = true then ((tab (P.decodeView r p c o) ℓ : ℚ) : ℝ)
    else 1, fun t w st ℓ hst => ?_⟩
  have h1 := hf t w st ℓ hst
  have h2 : P.decodeView r st.pred st.cur (P.ballRep R w st.cur) = P.ballView r st :=
    P.decodeView_eq w hst hR
  have h3 : (P.run (ext w ℓ)).isSome = (P.step st ℓ).isSome := by rw [P.run_ext, hst]; rfl
  simp only at h1
  rw [h3] at h1
  simp only [DirectedProblem.tableFactor, hst, h1, h2]

variable (P) in
/-- The bare window test at the level of bare states: every continuation of length `k` is bare-live. -/
def bareAllLiveFrom : ℕ → BareState V → Prop
  | 0, _ => True
  | k + 1, bs => ∀ ℓ : Letter d, ∃ bs', P.bareStep bs ℓ = some bs' ∧ bareAllLiveFrom k bs'

omit [Fintype V] in
/-- `AllLive` of the bare walk is the state-level test of the bare state. -/
theorem allLive_bare_iff : ∀ (k t : ℕ) (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    (AllLive P.bareLiveP k t w ↔ P.bareAllLiveFrom k bs)
  | 0, _, _, _, _ => by simp [AllLive, bareAllLiveFrom]
  | k + 1, t, w, bs, hbs => by
    simp only [AllLive, bareAllLiveFrom]
    refine forall_congr' fun ℓ => ?_
    have hr : P.bareRun (ext w ℓ) = P.bareStep bs ℓ := by rw [P.bareRun_ext, hbs]; rfl
    constructor
    · rintro ⟨hl, hall⟩
      have hl' : (P.bareRun (ext w ℓ)).isSome = true := hl
      rw [hr] at hl'
      obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hl'
      exact ⟨bs', hbs', (allLive_bare_iff k (t + 1) (ext w ℓ) bs' (hr.trans hbs')).1 hall⟩
    · rintro ⟨bs', hbs', hall⟩
      refine ⟨show (P.bareRun (ext w ℓ)).isSome = true by rw [hr, hbs']; rfl, ?_⟩
      exact (allLive_bare_iff k (t + 1) (ext w ℓ) bs' (hr.trans hbs')).2 hall

/-- **Locality of the bare window test**: it depends on the visited set only inside the
`G[S]`-ball of radius `k` around the current vertex. -/
theorem bareAllLiveFrom_congr : ∀ (k : ℕ) (bs₁ bs₂ : BareState V), bs₁.cur = bs₂.cur →
    bs₁.pred = bs₂.pred → bs₁.cur ∈ P.S →
    (∀ z ∈ P.gsBall k bs₁.cur, z ∈ bs₁.visited ↔ z ∈ bs₂.visited) →
    (P.bareAllLiveFrom k bs₁ ↔ P.bareAllLiveFrom k bs₂)
  | 0, _, _, _, _, _, _ => by simp [bareAllLiveFrom]
  | k + 1, bs₁, bs₂, hc, hp, hS, hV => by
    simp only [bareAllLiveFrom]
    refine forall_congr' fun ℓ => ?_
    unfold bareStep
    rw [← hc, ← hp]
    rcases hs : P.slots bs₁.cur bs₁.pred (ℓ.1 ℓ.2) with _ | u
    · simp
    · by_cases huS : u ∈ P.S
      · have hadj : P.GS.Adj bs₁.cur u := ⟨(P.slot_adj _ _ _ _ hs).1, hS, huS⟩
        have hu1 : u ∈ P.gsBall (k + 1) bs₁.cur := by
          simp only [DirectedProblem.gsBall, Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj, P.mem_gsBall_self k u⟩
        have hiff := hV u hu1
        have hsub : ∀ z ∈ P.gsBall k u, z ∈ P.gsBall (k + 1) bs₁.cur := by
          intro z hz
          simp only [DirectedProblem.gsBall, Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj, hz⟩
        have hrec := bareAllLiveFrom_congr k ⟨insert u bs₁.visited, u, some bs₁.cur⟩
          ⟨insert u bs₂.visited, u, some bs₁.cur⟩ rfl rfl huS (by
            intro z hz
            simp only [Finset.mem_insert]
            exact or_congr Iff.rfl (hV z (hsub z hz)))
        by_cases hv : u ∈ bs₁.visited
        · have hv2 : u ∈ bs₂.visited := hiff.1 hv
          simp [huS, hv, hv2]
        · have hv2 : u ∉ bs₂.visited := fun h => hv (hiff.2 h)
          simp only [huS, hv, hv2, not_false_eq_true, and_self, if_true, Option.some.injEq,
            exists_eq_left']
          exact hrec
      · simp [huS]

omit [Fintype V] in
/-- **The visited set of the bare walk on a live history** is the current vertex together with
the vertices having a past type. -/
theorem bare_visited : ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st →
    ∃ bs : BareState V, P.bareRun w = some bs ∧ bs.cur = st.cur ∧ bs.pred = st.pred ∧
      ∀ a, a ∈ bs.visited ↔ a = st.cur ∨ (P.pastType w a).isSome = true
  | 0, w, st, hst => by
    have h0 : P.run w = some ⟨P.S, P.root, none⟩ := by simp [run]
    rw [h0, Option.some.injEq] at hst
    subst hst
    refine ⟨⟨{P.root}, P.root, none⟩, by simp [bareRun], rfl, rfl, fun a => ?_⟩
    simp [pastType]
  | t + 1, w, st, hst => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hst' := hst
    rw [hw, P.run_ext] at hst'
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 hst'
    obtain ⟨bs0, hb0, hcur, hpred, hvis⟩ := bare_visited (Fin.tail w) st0 h0
    obtain ⟨bs0', hb0', -, -, hcv, -, hvis', -⟩ := P.bare_inv (Fin.tail w) st0 h0
    rw [hb0] at hb0'
    cases hb0'
    have I := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hne : st0.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
    have hnv : u ∉ bs0.visited := fun h => hvis' u h (Ne.symm hne) huR
    have hbs : P.bareStep bs0 (w 0) = some ⟨insert u bs0.visited, u, some bs0.cur⟩ := by
      unfold bareStep
      rw [hcur, hpred, hu]
      simp [I.sub huR, hnv]
    refine ⟨⟨insert u bs0.visited, u, some bs0.cur⟩, ?_, rfl, by simp [hcur], fun a => ?_⟩
    · show (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = _
      rw [hb0]; exact hbs
    · have hpt := P.pastType_succ_of_run w h0 a
      rw [Finset.mem_insert, hvis a, hpt]
      by_cases hca : st0.cur = a
      · subst hca
        simp
      · simp only [hca, if_false]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact absurd h.symm hca
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-- **The damping step is ball-local** (scale.md §6: "known at departure before the order is
drawn. Only previous departures at bounded distance are needed to evaluate `J_s^b`"):
`g_s = (1 - D⁺(v_s)/2)^b 2^{-b J^b_s}` with `J^b_s = 1{bare failure possible in the next rb+1
moves}`.  `D⁺(cur)` is a per-vertex scalar; the bare window test depends only on the slots inside
`B_{rb+1}(cur)` and on which of those vertices were visited, i.e. are the current vertex or have a
past type, which the ball report of radius `R ≥ rb + 2` lists. -/
theorem ballLocal_dampStep (Dp : V → ℝ) {rb bexp R : ℕ} (hR : rb + 2 ≤ R) :
    P.BallLocal R (P.dampStep Dp rb bexp) := by
  classical
  refine ⟨fun _ p c _ o => (1 - Dp c / 2) ^ bexp *
    (if P.bareAllLiveFrom (rb + 1)
        ⟨insert c ((o.filter (fun e => e.2.isSome)).map Prod.fst).toFinset, c, p⟩
      then 1 else ((1 : ℝ) / 2) ^ bexp), fun t w st ℓ hst => ?_⟩
  obtain ⟨bs, hbs, hcur, hpred, hvis⟩ := P.bare_visited w st hst
  have I := P.run_inv w st hst
  have hiff : P.bareClose (rb + 1) w ↔ ¬ P.bareAllLiveFrom (rb + 1)
      ⟨insert st.cur (((P.ballRep R w st.cur).filter (fun e => e.2.isSome)).map Prod.fst).toFinset,
        st.cur, st.pred⟩ := by
    unfold bareClose
    rw [P.allLive_bare_iff (rb + 1) t w bs hbs]
    refine not_congr (P.bareAllLiveFrom_congr (rb + 1) _ _ hcur hpred (hcur ▸ I.sub I.cur_mem) ?_)
    intro z hz
    rw [hcur] at hz
    have hzR : z ∈ P.gsBall R st.cur := P.gsBall_mono (by omega) _ hz
    rw [hvis z, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    refine or_congr Iff.rfl ⟨fun h => ⟨(z, P.pastType w z), ?_, rfl⟩, ?_⟩
    · simp only [List.mem_filter, ballRep, List.mem_map, Finset.mem_toList]
      exact ⟨⟨z, hzR, rfl⟩, h⟩
    · rintro ⟨e, he, rfl⟩
      simp only [List.mem_filter, ballRep, List.mem_map, Finset.mem_toList] at he
      obtain ⟨⟨a, -, rfl⟩, h⟩ := he
      exact h
  simp only [dampStep, hst]
  by_cases hc : P.bareClose (rb + 1) w
  · rw [if_pos hc, if_neg (hiff.1 hc)]
  · rw [if_neg hc, if_pos (not_not.1 (mt hiff.2 hc))]

/-! ## The companion choice: a permutation with a live slot first -/

variable (P)

/-- The first permutation, in the fixed enumeration `Finset.univ.toList`, whose first position
leads to a live child (algorithm.md §3, "use a permutation with a live slot first … Select the first
available such permutation by a fixed order"); `1` if there is none. -/
noncomputable def firstLive (hd : 2 ≤ d) {t : ℕ} (w : Word d t) : Equiv.Perm (Fin d) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.find?
    (fun π => (P.run (ext w (π, pos0 hd))).isSome)).getD 1

variable {P}

/-- If some child is live, the chosen permutation leads to a live child in its first position. -/
theorem live_firstLive (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (h : ∃ ℓ, P.live (ext w ℓ)) :
    P.live (ext w (P.firstLive hd w, pos0 hd)) := by
  obtain ⟨⟨π, i⟩, hℓ⟩ := h
  have hlive : ∀ ℓ : Letter d, P.live (ext w ℓ) ↔ ∃ st, P.run w = some st ∧ (P.step st ℓ).isSome := by
    intro ℓ
    unfold live
    rw [P.run_ext]
    cases P.run w with
    | none => simp
    | some st => simp
  obtain ⟨st, hst, hs⟩ := (hlive _).1 hℓ
  set π' : Equiv.Perm (Fin d) := Equiv.swap (pos0 hd) (π i)
  have hπ' : (P.run (ext w (π', pos0 hd))).isSome = true := by
    have h' : P.live (ext w (π', pos0 hd)) := by
      refine (hlive _).2 ⟨st, hst, ?_⟩
      rw [P.step_isSome_congr st (ℓ' := (π, i)) (by simp [π'])]
      exact hs
    exact h'
  have hfind : ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.find?
      (fun π => (P.run (ext w (π, pos0 hd))).isSome)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨π', Finset.mem_toList.2 (Finset.mem_univ _), hπ'⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hfind
  have hpx := List.find?_some hx
  unfold firstLive
  rw [hx]
  exact hpx

/-- The companion choice is ball-local of every radius `R ≥ 2`. -/
theorem ballLocal_firstLive (hd : 2 ≤ d) {R : ℕ} (hR : 2 ≤ R) :
    P.BallLocalW R (fun t w => P.firstLive hd w) := by
  have h := (ballLocal_liveExt (P := P) hR).toFun
  exact h.map (fun _ φ => ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.find?
    (fun π => φ (π, pos0 hd))).getD 1)

/-- "Some child is live" is ball-local of every radius `R ≥ 2`. -/
theorem ballLocal_liveChild {R : ℕ} (hR : 2 ≤ R) :
    P.BallLocalW R (fun t w => decide (∃ ℓ, (P.run (ext w ℓ)).isSome = true)) :=
  (ballLocal_liveExt (P := P) hR).toFun.map (fun _ φ => decide (∃ ℓ, φ ℓ = true))

end DirectedProblem

end CritFPTAS
