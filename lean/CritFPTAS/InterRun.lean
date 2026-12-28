import CritFPTAS.InterExc
import CritFPTAS.InterSkel

/-!
# `few_changes`, part 3: the online record of a walk along `P`

The walk `Q` is exposed one vertex at a time. The machine `mstep` records, for the current dart:
the last vertex where a run of `P`-edges ended (`lastEx`, an *exit*), whether the current excursion
started at an exit at an internal vertex of `P` and has not visited an endpoint of `P` (`trk`),
whether a run of `P`-edges has started (`started`), and the list `cmps` of comparisons
`pos(exit of run i) < pos(entry of run i+1)` of successive runs.

* `run_cmps_decomp` (**the link**): for vertex-simple `P` and `Q`, the recorded comparisons are those
  of the marks of the chosen decomposition, `cmps = [π_i < π_{i+1}]_{i < k-1}`
  (`runDec_segs_true`, `pi_lt_iff`);
* invariants of the machine used by the prefix potential of part 4.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.FewCh

open CritFPTAS.Intersection CritFPTAS.IntersectionBound Finset

/-- State of the online record. -/
structure MSt (V : Type*) where
  prev : Option V
  cur : Option V
  lastEx : Option V
  trk : Bool
  started : Bool
  cmps : List Bool

section Machine

variable {V : Type*} [Fintype V] [DecidableEq V] (P : List V)

/-- Whether the current dart is an edge of `P`. -/
def prevPE (s : MSt V) : Bool :=
  match s.prev, s.cur with
  | some a, some b => decide (PE P a b)
  | _, _ => false

/-- One step of the record. -/
def mstep (s : MSt V) (w : V) : MSt V :=
  match s.cur with
  | none => ⟨none, some w, none, false, false, []⟩
  | some b =>
    { prev := some b, cur := some w,
      lastEx := if prevPE P s = true ∧ ¬ PE P b w then some b else s.lastEx,
      trk := if prevPE P s = true ∧ ¬ PE P b w then decide (IsInt P b ∧ ¬ IsEnd P w)
        else if PE P b w then false else (s.trk && decide (¬ IsEnd P w)),
      started := s.started || decide (PE P b w),
      cmps := if prevPE P s = false ∧ PE P b w then
          (match s.lastEx with
            | some x => s.cmps ++ [decide (pos P x < pos P b)]
            | none => s.cmps)
        else s.cmps }

/-- The initial state. -/
def minit : MSt V := ⟨none, none, none, false, false, []⟩

/-- The record of a (forward) walk. -/
def run (L : List V) : MSt V := L.foldl (mstep P) minit

theorem run_append (L : List V) (w : V) : run P (L ++ [w]) = mstep P (run P L) w := by
  simp [run, List.foldl_append]

theorem mstep_cur (s : MSt V) (w : V) : (mstep P s w).cur = some w := by
  unfold mstep; split <;> rfl

theorem mstep_prev (s : MSt V) (w : V) : (mstep P s w).prev = s.cur := by
  unfold mstep; split <;> simp_all

/-- The current dart of the record of a reversed prefix. -/
theorem run_rev_cur : ∀ R : List V, (run P R.reverse).cur = R.head?
  | [] => rfl
  | w :: R => by rw [List.reverse_cons, run_append, mstep_cur]; rfl

theorem run_rev_prev : ∀ R : List V, (run P R.reverse).prev = R.tail.head?
  | [] => rfl
  | w :: R => by rw [List.reverse_cons, run_append, mstep_prev, run_rev_cur]; rfl

theorem run_rev_cons (w : V) (R : List V) :
    run P (w :: R).reverse = mstep P (run P R.reverse) w := by
  rw [List.reverse_cons, run_append]

theorem prevPE_rev (v u : V) (R : List V) :
    prevPE P (run P (v :: u :: R).reverse) = decide (PE P u v) := by
  unfold prevPE
  rw [run_rev_prev, run_rev_cur]; rfl

/-- The step of the record at the dart `(u, v)` to `w`. -/
theorem mstep_some (s : MSt V) (b w : V) (hb : s.cur = some b) :
    mstep P s w =
    { prev := some b, cur := some w,
      lastEx := if prevPE P s = true ∧ ¬ PE P b w then some b else s.lastEx,
      trk := if prevPE P s = true ∧ ¬ PE P b w then decide (IsInt P b ∧ ¬ IsEnd P w)
        else if PE P b w then false else (s.trk && decide (¬ IsEnd P w)),
      started := s.started || decide (PE P b w),
      cmps := if prevPE P s = false ∧ PE P b w then
          (match s.lastEx with
            | some x => s.cmps ++ [decide (pos P x < pos P b)]
            | none => s.cmps)
        else s.cmps } := by
  unfold mstep; rw [hb]

/-- Appending the comparison of an exit `x` (if any) with an entry `h`. -/
def cmpAt (ox : Option V) (h : V) (l : List Bool) : List Bool :=
  match ox with
  | some x => l ++ [decide (pos P x < pos P h)]
  | none => l

theorem mstep_cmps (s : MSt V) (b w : V) (hb : s.cur = some b) :
    (mstep P s w).cmps = if prevPE P s = false ∧ PE P b w then cmpAt P s.lastEx b s.cmps
      else s.cmps := by
  rw [mstep_some P s b w hb]; rfl

theorem mstep_lastEx (s : MSt V) (b w : V) (hb : s.cur = some b) :
    (mstep P s w).lastEx = if prevPE P s = true ∧ ¬ PE P b w then some b else s.lastEx := by
  rw [mstep_some P s b w hb]

theorem mstep_trk (s : MSt V) (b w : V) (hb : s.cur = some b) :
    (mstep P s w).trk = if prevPE P s = true ∧ ¬ PE P b w then decide (IsInt P b ∧ ¬ IsEnd P w)
      else if PE P b w then false else (s.trk && decide (¬ IsEnd P w)) := by
  rw [mstep_some P s b w hb]

theorem mstep_started (s : MSt V) (b w : V) (hb : s.cur = some b) :
    (mstep P s w).started = (s.started || decide (PE P b w)) := by
  rw [mstep_some P s b w hb]

theorem prevPE_mstep (s : MSt V) (b w : V) (hb : s.cur = some b) :
    prevPE P (mstep P s w) = decide (PE P b w) := by
  unfold prevPE; rw [mstep_prev, mstep_cur, hb]

/-! ### Running over pieces and marks -/

/-- Along a piece (no edges of `P`) nothing is recorded; an exit is recorded at the first step if
the walk arrived along `P`. -/
theorem fold_piece : ∀ (w : List V) (s : MSt V), w ≠ [] → s.cur = w.head? →
    (∀ e ∈ edgesL w, e ∉ edgesL P) →
    (List.foldl (mstep P) s w.tail).cmps = s.cmps ∧
    (List.foldl (mstep P) s w.tail).cur = w.getLast? ∧
    (2 ≤ w.length → prevPE P (List.foldl (mstep P) s w.tail) = false ∧
      (List.foldl (mstep P) s w.tail).lastEx = (if prevPE P s = true then w.head? else s.lastEx))
  | [], s, h, _, _ => absurd rfl h
  | [b], s, _, hc, _ => by simp [hc]
  | b :: c :: w', s, _, hc, hD => by
    have hbc : ¬ PE P b c := hD s(b, c) (by simp [edgesL_cons_cons])
    have hcb : s.cur = some b := by simpa using hc
    have h1 : (mstep P s c).cmps = s.cmps := by
      rw [mstep_cmps P s b c hcb, if_neg (fun h => hbc h.2)]
    have h2 : (mstep P s c).cur = some c := mstep_cur P s c
    have h3 : prevPE P (mstep P s c) = false := by
      rw [prevPE_mstep P s b c hcb]; simp [hbc]
    have h4 : (mstep P s c).lastEx = if prevPE P s = true then some b else s.lastEx := by
      rw [mstep_lastEx P s b c hcb]
      by_cases hp : prevPE P s = true
      · rw [if_pos ⟨hp, hbc⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1), if_neg hp]
    have hD' : ∀ e ∈ edgesL (c :: w'), e ∉ edgesL P := fun e he =>
      hD e (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ he)
    obtain ⟨i1, i2, i3⟩ := fold_piece (c :: w') (mstep P s c) (by simp) (by simp [h2]) hD'
    simp only [List.tail_cons, List.foldl_cons] at i1 i2 i3 ⊢
    refine ⟨i1.trans h1, by simpa using i2, fun _ => ?_⟩
    cases w' with
    | nil =>
      simp only [List.foldl_nil]
      refine ⟨h3, ?_⟩
      rw [h4]; simp
    | cons e w'' =>
      obtain ⟨j1, j2⟩ := i3 (by simp)
      refine ⟨j1, ?_⟩
      rw [j2, h3, h4]; simp

/-- Along a mark (all edges of `P`, at least two vertices) the entry is compared with the last
exit if the walk arrived off `P`, and nothing else changes. -/
theorem fold_mark : ∀ (b c : V) (m' : List V) (s : MSt V), s.cur = some b →
    (∀ e ∈ edgesL (b :: c :: m'), e ∈ edgesL P) →
    (List.foldl (mstep P) s (c :: m')).cmps =
      (if prevPE P s = false then cmpAt P s.lastEx b s.cmps else s.cmps) ∧
    (List.foldl (mstep P) s (c :: m')).lastEx = s.lastEx ∧
    (List.foldl (mstep P) s (c :: m')).cur = (b :: c :: m').getLast? ∧
    prevPE P (List.foldl (mstep P) s (c :: m')) = true := by
  intro b c m'
  induction m' generalizing b c with
  | nil =>
    intro s hb hD
    have hbc : PE P b c := hD s(b, c) (by simp [edgesL_cons_cons])
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mstep_cmps P s b c hb]
      by_cases hp : prevPE P s = false
      · rw [if_pos ⟨hp, hbc⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1), if_neg hp]
    · rw [mstep_lastEx P s b c hb, if_neg (fun h => h.2 hbc)]
    · rw [mstep_cur]; simp
    · rw [prevPE_mstep P s b c hb]; simp [hbc]
  | cons e m'' ih =>
    intro s hb hD
    have hbc : PE P b c := hD s(b, c) (by simp [edgesL_cons_cons])
    have hD' : ∀ x ∈ edgesL (c :: e :: m''), x ∈ edgesL P := fun x hx =>
      hD x (by rw [edgesL_cons_cons]; exact List.mem_cons_of_mem _ hx)
    obtain ⟨i1, i2, i3, i4⟩ := ih c e (mstep P s c) (mstep_cur P s c) hD'
    have hp' : prevPE P (mstep P s c) = true := by rw [prevPE_mstep P s b c hb]; simp [hbc]
    rw [List.foldl_cons]
    refine ⟨?_, ?_, ?_, i4⟩
    · rw [i1, if_neg (by simp [hp']), mstep_cmps P s b c hb]
      by_cases hp : prevPE P s = false
      · rw [if_pos ⟨hp, hbc⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1), if_neg hp]
    · rw [i2, mstep_lastEx P s b c hb, if_neg (fun h => h.2 hbc)]
    · rw [i3]; simp

/-! ### The comparisons of a run decomposition -/

/-- The marks (odd segments) of a segment list. -/
def marksOf : List (List V) → List (List V)
  | _ :: m :: ws => m :: marksOf ws
  | _ => []

/-- Comparisons of successive marks, the first one with the exit `ox`. -/
def cmpsE : Option V → List (List V) → List Bool
  | _, [] => []
  | ox, m :: ms => (match ox, m.head? with
      | some x, some h => [decide (pos P x < pos P h)]
      | _, _ => []) ++ cmpsE m.getLast? ms

theorem cmpAt_eq (ox : Option V) (b : V) (l : List Bool) (m : List V) (hm : m.head? = some b) :
    cmpAt P ox b l = l ++ (match ox, m.head? with
      | some x, some h => [decide (pos P x < pos P h)]
      | _, _ => []) := by
  rw [hm]; cases ox <;> simp [cmpAt]

/-- **Running the record over a run decomposition** (`D` = edges of `P`). -/
theorem fold_runDec {ws : List (List V)} (h : RunDec (fun e => e ∈ edgesL P) ws) :
    ∀ (s : MSt V) (e : Option V), s.cur = (glue ws).head? →
      (prevPE P s = true → e = s.cur) → (prevPE P s = false → e = s.lastEx) →
      (prevPE P s = true → ∀ w₁ m₁ r, ws = w₁ :: m₁ :: r → 2 ≤ w₁.length) →
      (List.foldl (mstep P) s (glue ws).tail).cmps = s.cmps ++ cmpsE P e (marksOf ws) := by
  induction h with
  | single w hw hwD =>
    intro s e hc _ _ _
    rw [glue_single] at hc ⊢
    simp [marksOf, cmpsE, (fold_piece P w s hw hc hwD).1]
  | cons w m ws hw hwD hm hmD hj1 hj2 hint hr ih =>
    intro s e hc he1 he2 hint0
    have hm0 : m ≠ [] := by rintro rfl; simp at hm
    obtain ⟨b, c, m', rfl⟩ : ∃ b c m', m = b :: c :: m' := by
      match m, hm with
      | b :: c :: m', _ => exact ⟨b, c, m', rfl⟩
    have hhead : (glue (w :: (b :: c :: m') :: ws)).head? = w.head? := head?_glue_cons _ _ hw
    have htail : (glue (w :: (b :: c :: m') :: ws)).tail = w.tail ++ ((c :: m') ++ (glue ws).tail) := by
      rw [glue, List.tail_append_of_ne_nil hw, glue]
      rfl
    rw [htail, List.foldl_append, List.foldl_append]
    rw [hhead] at hc
    obtain ⟨p1, p2, p3⟩ := fold_piece P w s hw hc hwD
    set s₁ := List.foldl (mstep P) s w.tail with hs₁
    -- after the piece: arrived off `P`, last exit `e`
    have hs₁b : s₁.cur = some b := by rw [p2, hj1]; rfl
    have hkey : prevPE P s₁ = false ∧ s₁.lastEx = e := by
      by_cases hw2 : 2 ≤ w.length
      · obtain ⟨q1, q2⟩ := p3 hw2
        refine ⟨q1, ?_⟩
        rw [q2]
        by_cases hp : prevPE P s = true
        · rw [if_pos hp, he1 hp, hc]
        · rw [if_neg hp, he2 (by simpa using hp)]
      · obtain ⟨x, rfl⟩ : ∃ x, w = [x] := by
          match w, hw, hw2 with
          | [x], _, _ => exact ⟨x, rfl⟩
          | _ :: _ :: _, _, h => simp at h
        have hs : s₁ = s := rfl
        have hp : prevPE P s = false := by
          by_contra hp
          have := hint0 (by simpa using hp) [x] (b :: c :: m') ws rfl
          simp at this
        rw [hs]; exact ⟨hp, (he2 hp).symm⟩
    obtain ⟨q1, q2, q3, q4⟩ := fold_mark P b c m' s₁ hs₁b hmD
    set s₂ := List.foldl (mstep P) s₁ (c :: m') with hs₂
    have hs₂c : s₂.cur = (glue ws).head? := by rw [q3, hj2]
    have := ih s₂ (b :: c :: m').getLast? hs₂c (fun _ => q3.symm) (fun h => by simp [q4] at h)
      (fun _ => hint)
    rw [this, q1, if_pos hkey.1, hkey.2, p1, cmpAt_eq P e b s.cmps (b :: c :: m') rfl]
    simp [marksOf, cmpsE, List.append_assoc]

/-- The record of a walk with a run decomposition. -/
theorem run_runDec {Q : List V} {ws : List (List V)} (h : RunDec (fun e => e ∈ edgesL P) ws)
    (hg : glue ws = Q) : (run P Q).cmps = cmpsE P none (marksOf ws) := by
  have hne : Q ≠ [] := hg ▸ h.ne_nil
  obtain ⟨q₀, Q', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := fold_runDec P h ⟨none, some q₀, none, false, false, []⟩ none (by rw [hg]; rfl)
    (fun h => by simp [prevPE] at h) (fun _ => rfl) (fun h => by simp [prevPE] at h)
  rw [hg] at this
  simpa [run, List.foldl_cons, mstep, minit] using this

/-- Comparison of the last vertex of a mark with the first vertex of the next one. -/
def cmpM (m m' : List V) : Bool :=
  match m.getLast?, m'.head? with
  | some x, some h => decide (pos P x < pos P h)
  | _, _ => false

theorem cmpsE_zip : ∀ (m : List V) (ms : List (List V)), (∀ m' ∈ m :: ms, m' ≠ []) →
    cmpsE P m.getLast? ms = List.zipWith (cmpM P) (m :: ms) ms
  | m, [], _ => by simp [cmpsE]
  | m, m' :: ms, hne => by
    have h1 : m ≠ [] := hne m List.mem_cons_self
    have h2 : m' ≠ [] := hne m' (by simp)
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 h1)
    obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 h2)
    have ih := cmpsE_zip m' ms (fun z hz => hne z (List.mem_cons_of_mem _ hz))
    simp only [cmpsE, hx, hh, List.zipWith_cons_cons, ih, cmpM]
    rfl

theorem cmpsE_none (ms : List (List V)) (hne : ∀ m ∈ ms, m ≠ []) :
    cmpsE P none ms = List.zipWith (cmpM P) ms ms.tail := by
  cases ms with
  | nil => simp [cmpsE]
  | cons m ms =>
    simp only [cmpsE, List.nil_append, List.tail_cons]
    exact cmpsE_zip P m ms hne

theorem marksOf_spec : ∀ (ws : List (List V)), (marksOf ws).length = ws.length / 2 ∧
    ∀ i (h1 : i < (marksOf ws).length) (h2 : 2 * i + 1 < ws.length),
      (marksOf ws)[i] = ws[2 * i + 1]
  | [] => by simp [marksOf]
  | [w] => by simp [marksOf]
  | w :: m :: ws => by
    obtain ⟨ih1, ih2⟩ := marksOf_spec ws
    refine ⟨by simp [marksOf, ih1]; omega, fun i h1 h2 => ?_⟩
    rcases i with _ | i
    · simp [marksOf]
    · simp only [marksOf, List.getElem_cons_succ]
      have := ih2 i (by simp [marksOf] at h1; omega) (by simp at h2; omega)
      rw [this]
      simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getElem_cons_succ]

/-! ### Invariants of the record -/

theorem prevPE_true {s : MSt V} (h : prevPE P s = true) :
    ∃ a b, s.prev = some a ∧ s.cur = some b ∧ PE P a b := by
  unfold prevPE at h
  split at h
  · rename_i a b ha hb; exact ⟨a, b, ha, hb, by simpa using h⟩
  · simp at h

theorem cmpAt_cases (ox : Option V) (b : V) (l : List Bool) :
    cmpAt P ox b l = l ∨ ∃ c, cmpAt P ox b l = l ++ [c] := by
  cases ox with
  | none => left; rfl
  | some x => right; exact ⟨_, rfl⟩

/-- The comparisons only grow. -/
theorem mstep_cmps_cases (s : MSt V) (w : V) (hs : s.cur ≠ none) :
    (mstep P s w).cmps = s.cmps ∨ ∃ c, (mstep P s w).cmps = s.cmps ++ [c] := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hs
  rw [mstep_cmps P s b w hb]
  split_ifs
  · exact cmpAt_cases P _ _ _
  · left; rfl

/-- Invariants of the record of a reversed prefix. -/
def RunInv (R : List V) : Prop :=
  (∀ x, (run P R.reverse).lastEx = some x → x ∈ R.tail ∧ x ∈ P) ∧
  ((run P R.reverse).trk = true → (run P R.reverse).lastEx.isSome ∧
    ∀ v, R.head? = some v → ¬ IsEnd P v) ∧
  ((run P R.reverse).lastEx.isSome → (run P R.reverse).started = true) ∧
  ((run P R.reverse).started = true → prevPE P (run P R.reverse) = false →
    (run P R.reverse).lastEx.isSome) ∧
  (prevPE P (run P R.reverse) = true → (run P R.reverse).started = true)

theorem runInv : ∀ R : List V, RunInv P R
  | [] => by
    refine ⟨fun x h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [run, minit, prevPE] at h
  | w :: R => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := runInv R
    unfold RunInv
    rw [run_rev_cons]
    set st := run P R.reverse with hst
    cases hc : st.cur with
    | none =>
      have : mstep P st w = ⟨none, some w, none, false, false, []⟩ := by
        unfold mstep; rw [hc]
      rw [this]
      refine ⟨fun x h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        simp [prevPE] at h
    | some b =>
      have hbR : R.head? = some b := by rw [← hc, hst, run_rev_cur]
      have hbmem : b ∈ R := List.mem_of_head? hbR
      have hpe := prevPE_mstep P st b w hc
      refine ⟨fun x h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [mstep_lastEx P st b w hc] at h
        split_ifs at h with hf
        · cases h
          obtain ⟨a, b', ha, hb', hab⟩ := prevPE_true P hf.1
          rw [hc] at hb'; cases hb'
          exact ⟨hbmem, (PE_mem hab).2⟩
        · obtain ⟨h1, h2⟩ := i1 x h
          exact ⟨List.mem_of_mem_tail h1, h2⟩
      · rw [mstep_trk P st b w hc] at h
        rw [mstep_lastEx P st b w hc]
        by_cases hf : prevPE P st = true ∧ ¬ PE P b w
        · rw [if_pos hf] at h ⊢
          refine ⟨rfl, fun v hv => ?_⟩
          simp only [List.head?_cons, Option.some.injEq] at hv
          subst hv
          exact (of_decide_eq_true h).2
        · rw [if_neg hf] at h ⊢
          by_cases hf2 : PE P b w
          · rw [if_pos hf2] at h; simp at h
          · rw [if_neg hf2] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            refine ⟨(i2 h.1).1, fun v hv => ?_⟩
            simp only [List.head?_cons, Option.some.injEq] at hv
            subst hv; exact h.2
      · rw [mstep_started P st b w hc]
        rw [mstep_lastEx P st b w hc] at h
        split_ifs at h with hf
        · have := i5 hf.1; simp [this]
        · have := i3 h; simp [this]
      · intro h'
        rw [mstep_started P st b w hc] at h
        rw [hpe] at h'
        rw [mstep_lastEx P st b w hc]
        have hbw : ¬ PE P b w := by simpa using h'
        by_cases hp : prevPE P st = true
        · rw [if_pos ⟨hp, hbw⟩]; rfl
        · rw [if_neg (fun h => hp h.1)]
          simp only [Bool.or_eq_true, decide_eq_true_eq, hbw, or_false] at h
          exact i4 h (by simpa using hp)
      · rw [mstep_started P st b w hc]
        rw [hpe] at h
        simp [of_decide_eq_true h]

end Machine

/-! ### The link with the mark decomposition -/

section Link

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The recorded comparisons are those of the mark matrix**: for vertex-simple `P` and `Q`,
the record of `Q` has `k - 1` comparisons and the `i`-th is `π_i < π_{i+1}`. -/
theorem run_cmps_decomp {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) (hPn : P.Nodup)
    (hQn : Q.Nodup) :
    (run P Q).cmps.length = (decomp P Q).k - 1 ∧
      ∀ i (hi : i + 1 < (decomp P Q).k) (h' : i < (run P Q).cmps.length),
        (run P Q).cmps[i] = decide ((decomp P Q).sk.π ⟨i, by omega⟩ <
          (decomp P Q).sk.π ⟨i + 1, hi⟩) := by
  obtain ⟨hv, hjP, hjQ⟩ := decomp_spec (exists_decomp P Q hP hQ hPn hQn)
  set dp := decomp P Q
  have hdk : dp.k = (decomp P Q).k := rfl
  have hr := runDec_segs_true hv
  rw [hjP] at hr
  have hrun := run_runDec P hr hjQ
  obtain ⟨hl, hget⟩ := marksOf_spec (dp.segs true)
  have hslen := DPair.segs_length dp true
  have hmk : ∀ i (h1 : i < (marksOf (dp.segs true)).length),
      (marksOf (dp.segs true))[i] = dp.mkAlong true ⟨i, by rw [hl, hslen] at h1; omega⟩ := by
    intro i h1
    rw [hget i h1 (by rw [hl, hslen] at h1; rw [hslen]; omega), DPair.segs_getElem,
      DPair.seg_odd]
  have hne : ∀ m ∈ marksOf (dp.segs true), m ≠ [] := by
    intro m hm
    obtain ⟨i, h1, rfl⟩ := List.getElem_of_mem hm
    rw [hmk i h1]
    have := hv.mkAlong_len true ⟨i, by rw [hl, hslen] at h1; omega⟩
    intro h; rw [h] at this; simp at this
  rw [cmpsE_none P _ hne] at hrun
  have hmlen : (marksOf (dp.segs true)).length = dp.k := by rw [hl, hslen]; omega
  refine ⟨by rw [hrun]; simp [hmlen, hdk], fun i hi h' => ?_⟩
  simp only [hrun, List.getElem_zipWith, List.getElem_tail]
  rw [hmk i (by omega), hmk (i + 1) (by omega)]
  unfold cmpM
  have hl1 := hv.mkAlong_len true ⟨i, by omega⟩
  have hl2 := hv.mkAlong_len true ⟨i + 1, hi⟩
  set A := dp.mkAlong true ⟨i, by omega⟩ with hA
  set B := dp.mkAlong true ⟨i + 1, hi⟩ with hB
  have hA0 : A ≠ [] := by intro h; rw [h] at hl1; simp at hl1
  have hB0 : B ≠ [] := by intro h; rw [h] at hl2; simp at hl2
  rw [List.getLast?_eq_some_getLast hA0, List.head?_eq_some_head hB0]
  simp only
  have hxA : A.getLast hA0 ∈ dp.mrk ⟨i, by omega⟩ :=
    (mem_mkAlong_true _ _).1 (List.getLast_mem hA0)
  have hhB : B.head hB0 ∈ dp.mrk ⟨i + 1, hi⟩ := (mem_mkAlong_true _ _).1 (List.head_mem hB0)
  have hne' : (⟨i, by omega⟩ : Fin dp.k) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  have := pi_lt_iff hv hne' hxA hhB
  rw [hjP] at this
  unfold pos
  exact decide_eq_decide.2 this.symm

end Link

end CritFPTAS.FewCh
