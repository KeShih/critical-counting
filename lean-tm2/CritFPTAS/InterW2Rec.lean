import CritFPTAS.InterRun

/-!
# `walk_lemma2`, part 1: the mark records of a walk along `P`

The walk `Q` is read one vertex at a time. The machine `rstep` appends a *record*
`(entry, second vertex, exceptional)` each time a `P`-edge is taken after a non-`P`-edge (or as the
first edge of the walk). The record is *exceptional* if the run starts at the first vertex of the
walk or at a vertex that is not internal to `P` (an endpoint of `P`); otherwise it is *ordinary*
(an arrival from an external port at an internal vertex of `P` that takes an internal port:
`intersection.md` §4, "recorded arrival").

* `recs_snoc2`, `recs_prefix_append`: the records of a prefix are a prefix of the records;
* `recs_decomp` (**the link**): for vertex-simple `P` and `Q`, the `i`-th record consists of the
  first two vertices of the `i`-th mark of the chosen decomposition along `Q`
  (`rfold_runDec` over `segs true`, as `InterRun.fold_runDec`);
* `countP_exc_le`: a vertex-simple `Q` has at most three exceptional records (the first one, and
  entries at the two endpoints of `P`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.W2

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.FewCh Finset

/-- State of the record machine. -/
structure RS (V : Type*) where
  prev : Option V
  cur : Option V
  recs : List (V × V × Bool)

section Machine

variable {V : Type*} [Fintype V] [DecidableEq V] (P : List V)

/-- Whether the current dart is an edge of `P`. -/
def pPE (s : RS V) : Bool :=
  match s.prev, s.cur with
  | some a, some b => decide (PE P a b)
  | _, _ => false

/-- One step of the record machine. -/
def rstep (s : RS V) (w : V) : RS V :=
  ⟨s.cur, some w, match s.cur with
    | some v => if pPE P s = false ∧ PE P v w then
        s.recs ++ [(v, w, s.prev.isNone || !decide (IsInt P v))] else s.recs
    | none => s.recs⟩

/-- The initial state. -/
def rinit : RS V := ⟨none, none, []⟩

/-- The machine run over a (forward) walk. -/
def rrun (L : List V) : RS V := L.foldl (rstep P) rinit

/-- The records of a walk. -/
def recs (L : List V) : List (V × V × Bool) := (rrun P L).recs

theorem rrun_snoc (L : List V) (w : V) : rrun P (L ++ [w]) = rstep P (rrun P L) w := by
  simp [rrun, List.foldl_append]

theorem rrun_cur (L : List V) : (rrun P L).cur = L.getLast? := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L w _ => rw [rrun_snoc]; simp [rstep]

theorem rrun_prev (L : List V) : (rrun P L).prev = L.dropLast.getLast? := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L w _ => rw [rrun_snoc]; simp [rstep, rrun_cur]

theorem recs_nil : recs P ([] : List V) = [] := rfl

theorem recs_single (a : V) : recs P [a] = [] := rfl

theorem recs_pair (a b : V) : recs P [a, b] = if PE P a b then [(a, b, true)] else [] := by
  unfold recs rrun
  by_cases h : PE P a b <;> simp [rstep, rinit, pPE, h]

theorem recs_snoc_cases (L : List V) (w : V) :
    recs P (L ++ [w]) = recs P L ∨
      ∃ v, L.getLast? = some v ∧ pPE P (rrun P L) = false ∧ PE P v w ∧
        recs P (L ++ [w]) =
          recs P L ++ [(v, w, (rrun P L).prev.isNone || !decide (IsInt P v))] := by
  unfold recs
  rw [rrun_snoc]
  cases hc : (rrun P L).cur with
  | none => left; simp [rstep, hc]
  | some v =>
    by_cases h : pPE P (rrun P L) = false ∧ PE P v w
    · right
      refine ⟨v, by rw [← rrun_cur, hc], h.1, h.2, ?_⟩
      simp [rstep, hc, h]
    · left
      simp only [rstep, hc]
      rw [if_neg h]

theorem pPE_snoc2 (L : List V) (u v : V) : pPE P (rrun P (L ++ [u, v])) = decide (PE P u v) := by
  unfold pPE
  rw [rrun_prev, rrun_cur]
  have e1 : (L ++ [u, v]).dropLast = L ++ [u] := by
    rw [show L ++ [u, v] = (L ++ [u]) ++ [v] by simp, List.dropLast_concat]
  rw [e1]
  simp

theorem recs_snoc2 (L : List V) (u v w : V) :
    recs P (L ++ [u, v] ++ [w]) = recs P (L ++ [u, v]) ++
      (if ¬ PE P u v ∧ PE P v w then [(v, w, !decide (IsInt P v))] else []) := by
  unfold recs
  rw [rrun_snoc]
  have hc : (rrun P (L ++ [u, v])).cur = some v := by rw [rrun_cur]; simp
  have hp : (rrun P (L ++ [u, v])).prev = some u := by
    rw [rrun_prev]
    rw [show L ++ [u, v] = (L ++ [u]) ++ [v] by simp, List.dropLast_concat]
    simp
  have hpe := pPE_snoc2 P L u v
  simp only [rstep, hc, hp, hpe]
  by_cases h : PE P u v <;> by_cases h' : PE P v w <;> simp [h, h']

theorem recs_prefix_snoc (L : List V) (w : V) : recs P L <+: recs P (L ++ [w]) := by
  rcases recs_snoc_cases P L w with h | ⟨v, -, -, -, h⟩
  · rw [h]
  · rw [h]; exact List.prefix_append _ _

theorem recs_prefix_append (L T : List V) : recs P L <+: recs P (L ++ T) := by
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T w ih =>
    rw [← List.append_assoc]; exact ih.trans (recs_prefix_snoc P _ w)

theorem recs_length_snoc_le (L : List V) (w : V) :
    (recs P (L ++ [w])).length ≤ (recs P L).length + 1 := by
  rcases recs_snoc_cases P L w with h | ⟨v, -, -, -, h⟩
  · rw [h]; omega
  · rw [h]; simp

theorem recs_of_prev_none (L : List V) (h : (rrun P L).prev = none) : recs P L = [] := by
  rw [rrun_prev] at h
  match L, h with
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: L', h =>
    exfalso
    have hne : (a :: b :: L').dropLast ≠ [] := by simp
    rw [List.getLast?_eq_none_iff] at h
    exact hne h

/-- Every record is a `P`-edge. -/
theorem recs_PE (L : List V) : ∀ r ∈ recs P L, PE P r.1 r.2.1 := by
  induction L using List.reverseRecOn with
  | nil => simp [recs_nil]
  | append_singleton L w ih =>
    rcases recs_snoc_cases P L w with h | ⟨v, -, -, hpe, h⟩
    · rw [h]; exact ih
    · rw [h]
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact ih r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact hpe

/-- Every exceptional record other than the first has a non-internal entry. -/
theorem recs_exc (L : List V) : ∀ r ∈ (recs P L).tail, r.2.2 = true → ¬ IsInt P r.1 := by
  induction L using List.reverseRecOn with
  | nil => simp [recs_nil]
  | append_singleton L w ih =>
    rcases recs_snoc_cases P L w with h | ⟨v, -, -, -, h⟩
    · rw [h]; exact ih
    · rw [h]
      by_cases h0 : recs P L = []
      · rw [h0]; simp
      · have hprev : (rrun P L).prev ≠ none := fun hp => h0 (recs_of_prev_none P L hp)
        rw [List.tail_append_of_ne_nil h0]
        intro r hr hex
        rcases List.mem_append.1 hr with hr | hr
        · exact ih r hr hex
        · simp only [List.mem_singleton] at hr
          subst hr
          simp only at hex
          cases hp : (rrun P L).prev with
          | none => exact absurd hp hprev
          | some a =>
            rw [hp] at hex
            simpa using hex

/-- The entries of the records occur in order along the walk (before its last vertex). -/
theorem recs_entries_sublist (L : List V) : List.Sublist ((recs P L).map (·.1)) L.dropLast := by
  induction L using List.reverseRecOn with
  | nil => simp [recs_nil]
  | append_singleton L w ih =>
    rw [List.dropLast_concat]
    rcases recs_snoc_cases P L w with h | ⟨v, hv, -, -, h⟩
    · rw [h]; exact ih.trans (List.dropLast_sublist L)
    · rw [h, List.map_append]
      have hL : L = L.dropLast ++ [v] := by
        have hne : L ≠ [] := by intro h; rw [h] at hv; simp at hv
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hv
        rw [hv] at this
        exact this.symm
      conv_rhs => rw [hL]
      exact List.Sublist.append ih (by simp)

/-- An endpoint of `P` is its first or last vertex. -/
theorem mem_ends_of_not_int {v : V} (hv : v ∈ P) (hi : ¬ IsInt P v) :
    v ∈ P.head?.toFinset ∪ P.getLast?.toFinset := by
  have hl := pos_lt hv
  have hg := getElem_pos hv
  have hend : pos P v = 0 ∨ pos P v + 1 = P.length := by
    unfold IsInt at hi
    by_contra hc
    exact hi ⟨hv, by omega, by omega⟩
  rcases hend with h0 | h1
  · rw [Finset.mem_union]; left
    rw [List.head?_eq_getElem?]
    have : P[0]? = some v := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [← h0, hg]
    simp [this]
  · rw [Finset.mem_union]; right
    rw [List.getLast?_eq_getElem?]
    have : P[P.length - 1]? = some v := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [show P.length - 1 = pos P v by omega, hg]
    simp [this]

/-- **At most three exceptional records** on a vertex-simple walk. -/
theorem countP_exc_le {L : List V} (hL : L.Nodup) :
    (recs P L).countP (fun r => r.2.2) ≤ 3 := by
  set rs := recs P L with hrs
  have hnd : (rs.map (·.1)).Nodup := (recs_entries_sublist P L).nodup (hL.sublist (List.dropLast_sublist L))
  have htail : List.Sublist ((rs.tail.filter (fun r => r.2.2)).map (·.1)) (rs.map (·.1)) :=
    (List.filter_sublist.trans (List.tail_sublist rs)).map _
  have hnd2 := htail.nodup hnd
  have hsub : ∀ v ∈ (rs.tail.filter (fun r => r.2.2)).map (·.1),
      v ∈ P.head?.toFinset ∪ P.getLast?.toFinset := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    rw [List.mem_filter] at hr
    have hpe := recs_PE P L r (List.mem_of_mem_tail hr.1)
    exact mem_ends_of_not_int P (PE_mem hpe).1 (recs_exc P L r hr.1 hr.2)
  have hcard : ((rs.tail.filter (fun r => r.2.2)).map (·.1)).length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hnd2]
    exact (card_le_card (fun v hv => hsub v (List.mem_toFinset.1 hv))).trans (ends_card_le P)
  rw [List.length_map] at hcard
  have htc : rs.tail.countP (fun r => r.2.2) ≤ 2 := by
    rw [List.countP_eq_length_filter]; exact hcard
  cases hr : rs with
  | nil => simp
  | cons r rest =>
    rw [hr] at htc
    simp only [List.tail_cons] at htc
    rw [List.countP_cons]
    split_ifs <;> omega

end Machine

/-! ### The records of a run decomposition -/

section Fold

variable {V : Type*} [Fintype V] [DecidableEq V] (P : List V)

/-- First two vertices of a record. -/
def pr (r : V × V × Bool) : Option V × Option V := (some r.1, some r.2.1)

/-- First two vertices of a mark. -/
def mk2 (m : List V) : Option V × Option V := (m[0]?, m[1]?)

theorem rfold_piece : ∀ (w : List V) (s : RS V), w ≠ [] → s.cur = w.head? →
    (∀ e ∈ edgesL w, e ∉ edgesL P) →
    (List.foldl (rstep P) s w.tail).recs = s.recs ∧
    (List.foldl (rstep P) s w.tail).cur = w.getLast? ∧
    (2 ≤ w.length → pPE P (List.foldl (rstep P) s w.tail) = false)
  | [], s, h, _, _ => absurd rfl h
  | [b], s, _, hc, _ => by simp [hc]
  | b :: c :: w', s, _, hc, hD => by
    have hbc : ¬ PE P b c := hD s(b, c) (by simp [edgesL_cons_cons])
    have hcb : s.cur = some b := by simpa using hc
    have h1 : (rstep P s c).recs = s.recs := by simp [rstep, hcb, hbc]
    have h2 : (rstep P s c).cur = some c := rfl
    have h3 : pPE P (rstep P s c) = false := by simp [pPE, rstep, hcb, hbc]
    have hD' : ∀ e ∈ edgesL (c :: w'), e ∉ edgesL P := fun e he =>
      hD e (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ he)
    obtain ⟨i1, i2, i3⟩ := rfold_piece (c :: w') (rstep P s c) (by simp) (by simp [h2]) hD'
    simp only [List.tail_cons, List.foldl_cons] at i1 i2 i3 ⊢
    refine ⟨i1.trans h1, by simpa using i2, fun _ => ?_⟩
    cases w' with
    | nil => simpa using h3
    | cons e w'' => exact i3 (by simp)

theorem rfold_along : ∀ (c : V) (m' : List V) (s : RS V), s.cur = some c → pPE P s = true →
    (∀ e ∈ edgesL (c :: m'), e ∈ edgesL P) →
    (List.foldl (rstep P) s m').recs = s.recs ∧
    (List.foldl (rstep P) s m').cur = (c :: m').getLast? ∧
    pPE P (List.foldl (rstep P) s m') = true
  | c, [], s, hc, hp, _ => by simp [hc, hp]
  | c, e :: m'', s, hc, hp, hD => by
    have hce : PE P c e := hD s(c, e) (by simp [edgesL_cons_cons])
    have h1 : (rstep P s e).recs = s.recs := by simp [rstep, hc, hp]
    have h3 : pPE P (rstep P s e) = true := by simp [pPE, rstep, hc, hce]
    obtain ⟨i1, i2, i3⟩ := rfold_along e m'' (rstep P s e) rfl h3
      (fun x hx => hD x (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    exact ⟨i1.trans h1, by simpa using i2, i3⟩

theorem rfold_mark (b c : V) (m' : List V) (s : RS V) (hb : s.cur = some b)
    (hD : ∀ e ∈ edgesL (b :: c :: m'), e ∈ edgesL P) (hp : pPE P s = false) :
    (∃ ex, (List.foldl (rstep P) s (c :: m')).recs = s.recs ++ [(b, c, ex)]) ∧
    (List.foldl (rstep P) s (c :: m')).cur = (b :: c :: m').getLast? ∧
    pPE P (List.foldl (rstep P) s (c :: m')) = true := by
  have hbc : PE P b c := hD s(b, c) (by simp [edgesL_cons_cons])
  have h1 : (rstep P s c).recs = s.recs ++ [(b, c, s.prev.isNone || !decide (IsInt P b))] := by
    simp [rstep, hb, hp, hbc]
  have h3 : pPE P (rstep P s c) = true := by simp [pPE, rstep, hb, hbc]
  obtain ⟨i1, i2, i3⟩ := rfold_along P c m' (rstep P s c) rfl h3
    (fun x hx => hD x (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ hx))
  simp only [List.foldl_cons]
  exact ⟨⟨_, i1.trans h1⟩, by simpa using i2, i3⟩

/-- **Running the record machine over a run decomposition** (`D` = edges of `P`). -/
theorem rfold_runDec {ws : List (List V)} (h : RunDec (fun e => e ∈ edgesL P) ws) :
    ∀ (s : RS V), s.cur = (glue ws).head? →
      (pPE P s = true → ∀ w₁ m₁ r, ws = w₁ :: m₁ :: r → 2 ≤ w₁.length) →
      ((List.foldl (rstep P) s (glue ws).tail).recs).map pr =
        s.recs.map pr ++ (marksOf ws).map mk2 := by
  induction h with
  | single w hw hwD =>
    intro s hc _
    rw [glue_single] at hc ⊢
    simp [marksOf, (rfold_piece P w s hw hc hwD).1]
  | cons w m ws hw hwD hm hmD hj1 hj2 hint hr ih =>
    intro s hc hint0
    obtain ⟨b, c, m', rfl⟩ : ∃ b c m', m = b :: c :: m' := by
      match m, hm with
      | b :: c :: m', _ => exact ⟨b, c, m', rfl⟩
    have hhead : (glue (w :: (b :: c :: m') :: ws)).head? = w.head? := head?_glue_cons _ _ hw
    have htail : (glue (w :: (b :: c :: m') :: ws)).tail =
        w.tail ++ ((c :: m') ++ (glue ws).tail) := by
      rw [glue, List.tail_append_of_ne_nil hw, glue]
      rfl
    rw [htail, List.foldl_append, List.foldl_append]
    rw [hhead] at hc
    obtain ⟨p1, p2, p3⟩ := rfold_piece P w s hw hc hwD
    set s₁ := List.foldl (rstep P) s w.tail with hs₁
    have hs₁b : s₁.cur = some b := by rw [p2, hj1]; rfl
    have hkey : pPE P s₁ = false := by
      by_cases hw2 : 2 ≤ w.length
      · exact p3 hw2
      · obtain ⟨x, rfl⟩ : ∃ x, w = [x] := by
          match w, hw, hw2 with
          | [x], _, _ => exact ⟨x, rfl⟩
          | _ :: _ :: _, _, h => simp at h
        have hs : s₁ = s := rfl
        rw [hs]
        by_contra hp
        have := hint0 (by simpa using hp) [x] (b :: c :: m') ws rfl
        simp at this
    obtain ⟨⟨ex, q1⟩, q3, q4⟩ := rfold_mark P b c m' s₁ hs₁b hmD hkey
    set s₂ := List.foldl (rstep P) s₁ (c :: m') with hs₂
    have hs₂c : s₂.cur = (glue ws).head? := by rw [q3, hj2]
    have := ih s₂ hs₂c (fun _ => hint)
    rw [this, q1, p1]
    simp [marksOf, mk2, pr]

end Fold

/-! ### The link with the mark decomposition -/

section Link

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The records of `Q` are the marks of the chosen decomposition**: for vertex-simple `P`, `Q`,
there are `k` records and the `i`-th one consists of the first two vertices of mark `i` along `Q`. -/
theorem recs_decomp {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) (hPn : P.Nodup) (hQn : Q.Nodup) :
    (recs P Q).length = (decomp P Q).k ∧
      ∀ i (hi : i < (decomp P Q).k) (h' : i < (recs P Q).length),
        some (recs P Q)[i].1 = ((decomp P Q).mkAlong true ⟨i, hi⟩)[0]? ∧
        some (recs P Q)[i].2.1 = ((decomp P Q).mkAlong true ⟨i, hi⟩)[1]? := by
  obtain ⟨hv, hjP, hjQ⟩ := decomp_spec (exists_decomp P Q hP hQ hPn hQn)
  set dp := decomp P Q
  have hr := runDec_segs_true hv
  rw [hjP] at hr
  have hg : glue (dp.segs true) = Q := hjQ
  obtain ⟨q₀, Q', hQ'⟩ := List.exists_cons_of_ne_nil hQ
  have hs0 : rrun P [q₀] = ⟨none, some q₀, []⟩ := rfl
  have key := rfold_runDec P hr (rrun P [q₀]) (by rw [hg, hQ', hs0]; rfl)
    (fun h => by rw [hs0] at h; simp [pPE] at h)
  rw [hg, hQ', List.tail_cons] at key
  have hrecs : recs P Q = (List.foldl (rstep P) (rrun P [q₀]) Q').recs := by
    rw [hQ']; rfl
  rw [← hrecs, hs0] at key
  simp only [List.map_nil, List.nil_append] at key
  obtain ⟨hl, hget⟩ := marksOf_spec (dp.segs true)
  have hslen := DPair.segs_length dp true
  have hmlen : (marksOf (dp.segs true)).length = dp.k := by rw [hl, hslen]; omega
  have hlen : (recs P Q).length = dp.k := by
    have := congrArg List.length key
    simp only [List.length_map] at this
    rw [this, hmlen]
  refine ⟨hlen, fun i hi h' => ?_⟩
  have hmk : (marksOf (dp.segs true))[i]'(by rw [hmlen]; exact hi) = dp.mkAlong true ⟨i, hi⟩ := by
    rw [hget i (by rw [hmlen]; exact hi) (by rw [hslen]; omega), DPair.segs_getElem,
      DPair.seg_odd]
  have e := congrArg (fun l => l[i]?) key
  simp only [List.getElem?_map] at e
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem (by rw [hmlen]; exact hi), hmk] at e
  simp only [Option.map_some, Option.some.injEq, pr, mk2, Prod.mk.injEq] at e
  exact e

end Link

end CritFPTAS.W2
