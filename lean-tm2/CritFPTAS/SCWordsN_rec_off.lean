import CritFPTAS.SCWordsDefs

/-!
# SC-WORDS node proof: `rec_off` (`SCWordsNodes.lean:109`)

Proves `CritFPTAS.SC.Words.rec_off_proof` (and `CritFPTAS.SC.Words.N.rec_off`) with the verbatim
frozen statement of `SCWordsNodes.rec_off`, reusing `CritFPTAS.SC.Phi.lemmaI` (`d6phiFinal`),
`CritFPTAS.SC.Phi.{reach_exec, gapRule_append}` (`d6phiDefs`), and
`CritFPTAS.SC.Phi.N.{lemmaN_focus_spec, lemmaN_mem_words}` (`d6phiN_lemmaN`).
-/

namespace CritFPTAS.SC.Words

open CritFPTAS.SC.Phi

namespace N

section Helpers

variable {d : ℕ}

/-- Every record in a reachable configuration has `s ≤ e` and every recorded offset `< span`. -/
private def RecOffOK (r : Rec d) : Prop :=
  r.s ≤ r.e ∧ ∀ ev ∈ r.hist, evOff ev < r.span

/-- Item-level invariant: `RecOffOK` on free words and on every piece attached to an obstacle. -/
private def ItemOffOK : Item d → Prop
  | .ob _ _ att => ∀ r ∈ att, RecOffOK r
  | .wd w => RecOffOK w.toRec

/-- Every item in every successful branch window satisfies `ItemOffOK`. -/
private def OutOffOK (os : List (Option (List (Item d)))) : Prop :=
  ∀ o ∈ os, ∀ win, o = some win → ∀ it ∈ win, ItemOffOK it

private theorem outOff_append {a b : List (Option (List (Item d)))} (ha : OutOffOK a)
    (hb : OutOffOK b) : OutOffOK (a ++ b) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact ha o h
  · exact hb o h

private theorem outOff_flatMap {α : Type*} {l : List α} {f : α → List (Option (List (Item d)))}
    (h : ∀ y ∈ l, OutOffOK (f y)) : OutOffOK (l.flatMap f) := by
  intro o ho
  obtain ⟨y, hy, ho⟩ := List.mem_flatMap.mp ho
  exact h y hy o ho

private theorem outOff_map {α : Type*} {l : List α} {f : α → Option (List (Item d))}
    (h : ∀ y ∈ l, OutOffOK [f y]) : OutOffOK (l.map f) := by
  intro o ho
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
  exact h y hy _ List.mem_cons_self

private theorem outOff_single {o : Option (List (Item d))}
    (h : ∀ win, o = some win → ∀ it ∈ win, ItemOffOK it) : OutOffOK [o] := by
  intro o' ho'
  rw [List.mem_singleton.mp ho']
  exact h

private theorem outOff_nil : OutOffOK ([] : List (Option (List (Item d)))) := by
  intro o ho; simp at ho

private theorem outOff_none : OutOffOK ([none] : List (Option (List (Item d)))) := by
  intro o ho win hwin
  rw [List.mem_singleton.mp ho] at hwin
  simp at hwin

private theorem outOff_fin {L R : Item d} {y : WWord d} (hL : ItemOffOK L) (hR : ItemOffOK R)
    (hy : RecOffOK y.toRec) : OutOffOK [some [L, Item.wd y, R]] := by
  refine outOff_single fun win hwin it hit => ?_
  simp only [Option.some.injEq] at hwin
  subst hwin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact hL
  · exact hy
  · exact hR

private theorem recOff_append {r r' : Rec d} (hr : RecOffOK r) (hs : r'.s ≤ r.s) (he : r.e ≤ r'.e)
    {es : List (Ev d)} (hh : r'.hist = r.hist ++ es) (hes : ∀ ev ∈ es, evOff ev < r'.span) :
    RecOffOK r' := by
  obtain ⟨hse, hhist⟩ := hr
  refine ⟨by omega, fun ev hev => ?_⟩
  rw [hh, List.mem_append] at hev
  rcases hev with h | h
  · have := hhist ev h
    simp only [Rec.span] at this ⊢
    omega
  · exact hes ev h

private theorem recOff_append0 {r r' : Rec d} (hr : RecOffOK r) (hs : r'.s ≤ r.s)
    (he : r.e ≤ r'.e) {es : List (Ev d)} (hh : r'.hist = r.hist ++ es)
    (hes : ∀ ev ∈ es, evOff ev = 0) : RecOffOK r' :=
  recOff_append hr hs he hh fun ev hev => by
    rw [hes ev hev]
    have := hr.1
    simp only [Rec.span]
    omega

private theorem recOff_absorb {a b : Rec d} (dir : Dir) (ha : RecOffOK a) (hb : RecOffOK b) :
    RecOffOK (a.absorb b dir) := by
  obtain ⟨hase, hah⟩ := ha
  obtain ⟨hbse, hbh⟩ := hb
  refine ⟨by simp only [Rec.absorb]; omega, fun ev hev => ?_⟩
  simp only [Rec.absorb, List.mem_append, List.mem_cons] at hev
  simp only [Rec.span, Rec.absorb]
  rcases hev with h | rfl | h
  · have := hah ev h; simp only [Rec.span] at this; omega
  · simp only [evOff]; omega
  · have := hbh ev h; simp only [Rec.span] at this; omega

private theorem recOff_applyRun_L {r : Rec d} (hr : RecOffOK r) (sides : List (Side d))
    (o : ROut d) :
    RecOffOK (applyRun .L r sides o).1 ∧
    (applyRun .L r sides o).1.e = r.e ∧
    ((applyRun .L r sides o).2.2 = true → (applyRun .L r sides o).1.s = r.s) := by
  cases o with
  | none => exact ⟨hr, rfl, by simp [applyRun]⟩
  | succ a x =>
    refine ⟨recOff_append0 hr (by simp [applyRun, succRec]) (by simp [applyRun, succRec]) rfl
      (by simp [evOff]), rfl, by simp [applyRun]⟩
  | exh a =>
    exact ⟨recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff]), rfl, fun _ => rfl⟩

private theorem recOff_applyRun_R {r : Rec d} (hr : RecOffOK r) (sides : List (Side d))
    (o : ROut d) :
    RecOffOK (applyRun .R r sides o).1 ∧
    (applyRun .R r sides o).1.s = r.s ∧
    ((applyRun .R r sides o).2.2 = true → (applyRun .R r sides o).1.e = r.e) := by
  cases o with
  | none => exact ⟨hr, rfl, by simp [applyRun]⟩
  | succ a x =>
    refine ⟨recOff_append0 hr (by simp [applyRun, succRec]) (by simp [applyRun, succRec]) rfl
      (by simp [evOff]), rfl, by simp [applyRun]⟩
  | exh a =>
    exact ⟨recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff]), rfl, fun _ => rfl⟩

private theorem recOff_attachWin {L R : Item d} {r : Rec d} {jL jR : Bool}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hr : RecOffOK r)
    (hbL : jL = true → ∀ a b att, L = .ob a b att → b < r.s)
    (hbR : jR = true → ∀ a' b' att', R = .ob a' b' att' → r.e < a') :
    ∀ win, attachWin L r R jL jR = some win → ∀ it ∈ win, ItemOffOK it := by
  intro win hwin it hit
  have mkBoth : ∀ {b a' : ℕ}, b < r.s → r.e < a' →
      RecOffOK ({ r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }) :=
    fun h1 h2 =>
      recOff_append0 hr (by dsimp only; omega) (by dsimp only; omega) rfl (by simp [evOff])
  have mkL : ∀ {b : ℕ}, b < r.s →
      RecOffOK ({ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }) :=
    fun h1 => recOff_append0 hr (by dsimp only; omega) le_rfl rfl (by simp [evOff])
  have mkR : ∀ {a' : ℕ}, r.e < a' →
      RecOffOK ({ r with e := a' - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] }) :=
    fun h2 => recOff_append0 hr le_rfl (by dsimp only; omega) rfl (by simp [evOff])
  cases jL <;> cases L <;> cases jR <;> cases R <;>
    simp only [attachWin, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
      Item.lo, Option.some.injEq, reduceCtorEq] at hwin
  all_goals subst hwin
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  · rcases hit with rfl | rfl
    · exact hL
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact mkR (hbR rfl _ _ _ rfl)
      · exact hR q hq
  · rcases hit with rfl | rfl
    · exact hL
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact mkR (hbR rfl _ _ _ rfl)
      · exact hR q hq
  · rcases hit with rfl | rfl
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hL q hq
      · rw [List.mem_singleton.mp hq]; exact mkL (hbL rfl _ _ _ rfl)
    · exact hR
  · rcases hit with rfl | rfl
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hL q hq
      · rw [List.mem_singleton.mp hq]; exact mkL (hbL rfl _ _ _ rfl)
    · exact hR
  · subst hit
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq | rfl) | hq
    · exact hL q hq
    · exact mkBoth (hbL rfl _ _ _ rfl) (hbR rfl _ _ _ rfl)
    · exact hR q hq
  · subst hit
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hL q hq
    · rw [List.mem_singleton.mp hq]; exact mkL (hbL rfl _ _ _ rfl)
  · subst hit
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact mkR (hbR rfl _ _ _ rfl)
    · exact hR q hq

private theorem itemOff_win {pre suf : List (Item d)} {w : WWord d}
    (hpre : ∀ it ∈ pre, ItemOffOK it) (hw : RecOffOK w.toRec)
    (hsuf : ∀ it ∈ suf, ItemOffOK it) :
    ∀ it ∈ pre ++ [Item.wd w] ++ suf, ItemOffOK it := by
  intro it hit
  simp only [List.mem_append, List.mem_singleton] at hit
  rcases hit with (h | rfl) | h
  · exact hpre it h
  · exact hw
  · exact hsuf it h

private theorem itemOff_nil : ∀ it ∈ ([] : List (Item d)), ItemOffOK it :=
  fun _ h => nomatch h

private theorem itemOff_single {X : Item d} (hX : ItemOffOK X) : ∀ it ∈ [X], ItemOffOK it :=
  fun _ h => List.mem_singleton.mp h ▸ hX

private theorem recOff_classify {L R : Item d} {q : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} {ws we : ℕ}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hq : RecOffOK q)
    (hLw : L.hi < ws) (hwse : ws ≤ we) (hwR : we < R.lo)
    (hsL : jL = true → q.s = ws) (heR : jR = true → q.e = we) :
    ∀ win, classify L q mk sides jL jR R = some win → ∀ it ∈ win, ItemOffOK it := by
  intro win hwin
  cases jL <;> cases L <;> cases jR <;> cases R <;>
    simp only [classify, Option.any_some, Option.any_none, Bool.or_false, Bool.false_or,
      Bool.or_true, Bool.false_eq_true, ↓reduceIte, Item.lo, Item.hi] at hwin hLw hwR ⊢
  all_goals try replace hwin := Phi.N.lemmaC_ite_none hwin
  all_goals first
    | (exact recOff_attachWin hL hR hq
        (fun h _ _ _ h' => by have := hsL h; cases h <;> (cases h' <;> omega))
        (fun h _ _ _ h' => by have := heR h; cases h <;> (cases h' <;> omega)) win hwin)
    | (exact recOff_attachWin hL hR (recOff_absorb .R hq hR)
        (fun h _ _ _ h' => by
          have := hsL h; cases h <;> (cases h' <;> (simp only [Rec.absorb]; omega)))
        (fun h _ _ _ h' => by cases h <;> cases h') win hwin)
    | (exact recOff_attachWin hL hR (recOff_absorb .L hq hL)
        (fun h _ _ _ h' => by cases h <;> cases h')
        (fun h _ _ _ h' => by
          have := heR h; cases h <;> (cases h' <;> (simp only [Rec.absorb]; omega))) win hwin)
    | (obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hwin
       exact itemOff_win
         (by first | exact itemOff_single hL | exact itemOff_nil)
         (by first
           | exact hq
           | exact recOff_absorb .R hq hR
           | exact recOff_absorb .L hq hL
           | exact recOff_absorb .L (recOff_absorb .R hq hR) hL)
         (by first | exact itemOff_single hR | exact itemOff_nil))

private theorem recOff_doPair {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hr : RecOffOK r)
    (hrs : r.s = w.s) (hre : r.e = w.e) (hLw : L.hi < w.s) (hwR : w.e < R.lo) :
    OutOffOK (doPair g L w R r sides rl rr) := by
  have hwse : w.s ≤ w.e := by have := hr.1; omega
  unfold doPair
  refine outOff_flatMap fun oL _ => outOff_map fun oR _ => outOff_single fun win hwin => ?_
  obtain ⟨ha1, ha2, ha3⟩ := recOff_applyRun_L hr sides oL
  obtain ⟨hb1, hb2, hb3⟩ := recOff_applyRun_R ha1 (applyRun .L r sides oL).2.1 oR
  exact recOff_classify hL hR hb1 hLw hwse hwR
    (fun h => by rw [hb2, ha3 h, hrs]) (fun h => by rw [hb3 h, ha2, hre]) win hwin

private theorem recOff_doT {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hr : RecOffOK r)
    (hrs : r.s = w.s) (hre : r.e = w.e) (hLw : L.hi < w.s) (hwR : w.e < R.lo) :
    OutOffOK (doT g L w R r p) := by
  unfold doT
  refine outOff_append ?_ ?_
  · split_ifs with hgap
    · refine outOff_single fun win hwin it hit => ?_
      cases R with
      | ob a' b' att' =>
        simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact hL
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [Item.lo] at hwR ⊢
            exact recOff_append0 hr le_rfl (by dsimp only; omega) rfl (by simp [evOff])
          · exact hR q hq
      | wd x =>
        dsimp only at hwin
        have hr' : RecOffOK (({ r with hist := r.hist ++ [.sTp] } : Rec d).absorb x.toRec .R) :=
          recOff_absorb .R (recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff])) hR
        cases hst : x.st <;> rw [hst] at hwin <;> simp only [Option.some.injEq, reduceCtorEq] at hwin
        all_goals
          subst hwin
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact hL
          · exact hr'
    · exact outOff_nil
  · split_ifs with hgap
    · refine outOff_single fun win hwin it hit => ?_
      cases L with
      | ob a b att =>
        simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hL q hq
          · simp only [Item.hi] at hLw
            exact recOff_append0 hr (by dsimp only; omega) le_rfl rfl (by simp [evOff])
        · exact hR
      | wd x =>
        dsimp only at hwin
        have hr' : RecOffOK (({ r with hist := r.hist ++ [.sTm] } : Rec d).absorb x.toRec .L) :=
          recOff_absorb .L (recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff])) hL
        split_ifs at hwin
        simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact hr'
        · exact hR
    · exact outOff_nil

private theorem recOff_doChain {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hr : RecOffOK r)
    (hrs : r.s = w.s) (hre : r.e = w.e) (hLw : L.hi < w.s) (hwR : w.e < R.lo) :
    OutOffOK (doChain g L w R r p) := by
  unfold doChain
  refine outOff_append (outOff_append ?_ ?_) (recOff_doT hL hR hr hrs hre hLw hwR)
  · exact outOff_fin hL hR (recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff]))
  · refine outOff_flatMap fun x _ => ?_
    rcases x with ⟨sl, bk, fw⟩
    have hr' : RecOffOK { r with hist := r.hist ++ [.sD sl bk fw] } :=
      recOff_append0 hr le_rfl le_rfl rfl (by simp [evOff])
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact recOff_doPair hL hR hr' hrs hre hLw hwR
    · dsimp only
      split_ifs
      · exact recOff_doPair hL hR hr' hrs hre hLw hwR
      · exact recOff_doPair hL hR hr' hrs hre hLw hwR
    · exact outOff_fin hL hR hr'

private theorem mem_sidesRange {a n : ℕ} {y : Side d} (hy : y ∈ sidesRange d a n) :
    a ≤ y.piv ∧ y.piv < a + n := by
  unfold sidesRange at hy
  simp only [List.mem_flatMap, List.mem_map, List.mem_range'] at hy
  obtain ⟨p, ⟨i, hi, rfl⟩, ℓ, -, rfl⟩ := hy
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private theorem recOff_stageAt {g : ℕ} {L R : Item d} {w : WWord d}
    (hL : ItemOffOK L) (hR : ItemOffOK R) (hw : RecOffOK w.toRec)
    (hLw : L.hi < w.s) (hwR : w.e < R.lo) (hpos : w.StPos) :
    OutOffOK (stageAt g L w R) := by
  have hev0 : ∀ (es : List (Ev d)) (wi : List (ℕ × ℕ)), (∀ ev ∈ es, evOff ev = 0) →
      RecOffOK { w.toRec with stg := w.stg + 1, hist := w.hist ++ es, wint := w.wint ++ wi } :=
    fun es wi h => recOff_append0 hw le_rfl le_rfl rfl h
  unfold WWord.StPos at hpos
  obtain ⟨wr, wst, wmk⟩ := w
  cases wmk <;> cases wst <;> simp only [stageAt]
  case true.U1 x =>
    exact outOff_fin hL hR (hev0 _ _ (by simp [evOff]))
  case true.U3 x i =>
    exact outOff_fin hL hR (hev0 _ _ (by simp [evOff]))
  case false.U1 x =>
    refine outOff_append (outOff_append (outOff_append ?_ ?_) ?_) ?_
    · exact recOff_doChain hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
    · refine outOff_map fun y hy => ?_
      have hyr := mem_sidesRange (List.mem_filter.mp hy).1
      refine outOff_fin hL hR (recOff_append hw le_rfl le_rfl rfl fun ev hev => ?_)
      rw [List.mem_singleton.mp hev]
      simp only [evOff, Rec.span]
      omega
    · exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
    · exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
  case false.U2 i Lf =>
    have hi : wr.s ≤ i ∧ i ≤ wr.e := hpos
    cases Lf <;> dsimp only
    · refine outOff_append (outOff_append (outOff_append ?_ outOff_nil) ?_) ?_
      · exact recOff_doChain hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
      · refine outOff_flatMap fun y hy => ?_
        have hyr := mem_sidesRange hy
        refine recOff_doPair hL hR (recOff_append hw le_rfl le_rfl rfl fun ev hev => ?_)
          rfl rfl hLw hwR
        rw [List.mem_singleton.mp hev]
        simp only [evOff, Rec.span]
        omega
      · exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
    · refine outOff_append (outOff_append (outOff_append ?_ (outOff_append ?_ ?_)) ?_) ?_
      · exact outOff_fin hL hR (hev0 _ _ (by simp [evOff]))
      · refine outOff_flatMap fun ℓ _ => outOff_map fun y hy => ?_
        have hyr := mem_sidesRange hy
        refine outOff_fin hL hR (recOff_append hw le_rfl le_rfl rfl fun ev hev => ?_)
        rw [List.mem_singleton.mp hev]
        simp only [evOff, Rec.span]
        omega
      · refine outOff_flatMap fun ℓ _ =>
          recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
      · refine outOff_flatMap fun y hy => ?_
        have hyr := mem_sidesRange hy
        refine recOff_doPair hL hR (recOff_append hw le_rfl le_rfl rfl fun ev hev => ?_)
          rfl rfl hLw hwR
        rw [List.mem_singleton.mp hev]
        simp only [evOff, Rec.span]
        omega
      · exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
  case true.U2 i Lf =>
    cases Lf <;> dsimp only
    · exact outOff_append outOff_nil (recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR)
    · refine outOff_append (outOff_map fun ℓ _ => outOff_fin hL hR (hev0 _ _ (by simp [evOff]))) ?_
      exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
  case false.U3 x i =>
    refine outOff_append (outOff_map fun ℓ _ => outOff_fin hL hR (hev0 _ _ (by simp [evOff]))) ?_
    exact recOff_doPair hL hR (hev0 _ _ (by simp [evOff])) rfl rfl hLw hwR
  all_goals exact outOff_none

private theorem recOff_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, ItemOffOK it := by
  intro it hit
  have h := hc.2.2.2 it hit
  cases it with
  | ob a b att =>
    obtain ⟨-, rfl⟩ := h
    intro r hr
    simp at hr
  | wd w =>
    obtain ⟨-, hse, -, -, -, -, -, -, -, -, hhist, -⟩ := h
    refine ⟨hse, fun ev hev => ?_⟩
    rw [hhist] at hev
    simp at hev

private theorem recOff_step {g : ℕ} {c c' : List (Item d)} (hI : Inv g c)
    (hC : ∀ it ∈ c, ItemOffOK it) (hs : some c' ∈ step g c) : ∀ it ∈ c', ItemOffOK it := by
  unfold step at hs
  split_ifs at hs with hu
  · cases hf : focus c with
    | none => rw [hf] at hs; simp at hs
    | some q =>
      obtain ⟨pre, L, w, R, suf⟩ := q
      rw [hf] at hs
      simp only [List.mem_map] at hs
      obtain ⟨o, ho, heq⟩ := hs
      obtain ⟨win, rfl, rfl⟩ := Option.map_eq_some_iff.mp heq
      have hc := Phi.N.lemmaN_focus_spec hf
      have hmem : ∀ it, (it ∈ pre ∨ it = L ∨ it = Item.wd w ∨ it = R ∨ it ∈ suf) → it ∈ c := by
        intro it hit; rw [hc]; simp only [List.mem_append, List.mem_cons]; tauto
      have hgap : GapRule g (L :: Item.wd w :: R :: suf) := by
        have := hI.gap; rw [hc] at this; exact gapRule_append this
      obtain ⟨h1, h2, -⟩ := hgap
      have h1' : L.hi + g < w.s := h1
      have h2' : w.e + g < R.lo := h2
      have hLw : L.hi < w.s := by omega
      have hwR : w.e < R.lo := by omega
      have hL : ItemOffOK L := hC L (hmem _ (Or.inr (Or.inl rfl)))
      have hw : RecOffOK w.toRec := hC _ (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
      have hR : ItemOffOK R := hC R (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have hpos : w.StPos := (hI.pos w (Phi.N.lemmaN_mem_words.mpr
        (hmem _ (Or.inr (Or.inr (Or.inl rfl)))))).2
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | hit
      · exact hC it (hmem _ (Or.inl hit))
      · exact recOff_stageAt hL hR hw hLw hwR hpos _ ho win rfl it hit
      · exact hC it (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr hit)))))
  · simp at hs

private theorem recOff_reach {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : ∀ it ∈ c', ItemOffOK it := by
  induction hr with
  | refl => exact recOff_init hc
  | tail hr' hs ih => exact recOff_step (lemmaI hc hg hr') ih hs

end Helpers

/-- **REC-OFF** (`SCWordsNodes.lean:109`): every recorded offset is smaller than the final span, and
every attached piece has `s ≤ e`. -/
theorem rec_off {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, ∀ ev ∈ w.hist, evOff ev < w.span) ∧
      (∀ r ∈ attached f, r.s ≤ r.e ∧ ∀ ev ∈ r.hist, evOff ev < r.span) := by
  have hF := recOff_reach hc hg (reach_exec _ c f Reach.refl hf)
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · exact (hF (Item.wd w) (Phi.N.lemmaN_mem_words.mp hw)).2
  · unfold attached at hr
    obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr
    cases it with
    | ob a b att => exact hF (.ob a b att) hit r hrit
    | wd w => simp at hrit

end N

/-- **REC-OFF** (`SCWordsNodes.lean:109`): frozen statement of `rec_off` proved verbatim. -/
theorem rec_off_proof {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, ∀ ev ∈ w.hist, evOff ev < w.span) ∧
      (∀ r ∈ attached f, r.s ≤ r.e ∧ ∀ ev ∈ r.hist, evOff ev < r.span) :=
  N.rec_off hc hg hf

end CritFPTAS.SC.Words
