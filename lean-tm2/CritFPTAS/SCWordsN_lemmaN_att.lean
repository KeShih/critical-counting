import CritFPTAS.d6phiFinal

/-!
# SC-WORDS node proof: `lemmaN_att` (`SCWordsNodes.lean:79`)

Proves `CritFPTAS.SC.Words.lemmaN_att_proof` (and `CritFPTAS.SC.Words.N.lemmaN_att`), reusing
`CritFPTAS.SC.Phi.lemmaI` (`d6phiFinal`) and the free-word invariant `CritFPTAS.SC.Phi.N.lemmaN_*`
(`d6phiN_lemmaN`).
-/

namespace CritFPTAS.SC.Words

open CritFPTAS.SC.Phi

namespace N

section Helpers

variable {d : ℕ}

/-- Every piece attached to an item satisfies `lemmaN_IntOK` on its own span. -/
def lemmaN_att_Item : Item d → Prop
  | .ob _ _ att => ∀ r ∈ att, Phi.N.lemmaN_IntOK r r.s r.e
  | .wd _ => True

/-- Every item of every successful branch window satisfies `lemmaN_att_Item`. -/
def lemmaN_att_OutOK (os : List (Option (List (Item d)))) : Prop :=
  ∀ o ∈ os, ∀ win, o = some win → ∀ it ∈ win, lemmaN_att_Item it

theorem lemmaN_att_OutOK_append {a b : List (Option (List (Item d)))} (ha : lemmaN_att_OutOK a)
    (hb : lemmaN_att_OutOK b) : lemmaN_att_OutOK (a ++ b) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact ha o h
  · exact hb o h

theorem lemmaN_att_OutOK_flatMap {α : Type*} {l : List α} {f : α → List (Option (List (Item d)))}
    (h : ∀ y ∈ l, lemmaN_att_OutOK (f y)) : lemmaN_att_OutOK (l.flatMap f) := by
  intro o ho
  obtain ⟨y, hy, ho⟩ := List.mem_flatMap.mp ho
  exact h y hy o ho

theorem lemmaN_att_OutOK_map {α : Type*} {l : List α} {f : α → Option (List (Item d))}
    (h : ∀ y ∈ l, lemmaN_att_OutOK [f y]) : lemmaN_att_OutOK (l.map f) := by
  intro o ho
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
  exact h y hy _ List.mem_cons_self

theorem lemmaN_att_OutOK_single {o : Option (List (Item d))}
    (h : ∀ win, o = some win → ∀ it ∈ win, lemmaN_att_Item it) : lemmaN_att_OutOK [o] := by
  intro o' ho'
  rw [List.mem_singleton.mp ho']
  exact h

theorem lemmaN_att_OutOK_nil : lemmaN_att_OutOK ([] : List (Option (List (Item d)))) := by
  intro o ho; simp at ho

theorem lemmaN_att_OutOK_none : lemmaN_att_OutOK ([none] : List (Option (List (Item d)))) := by
  intro o ho win hwin
  rw [List.mem_singleton.mp ho] at hwin
  simp at hwin

theorem lemmaN_att_fin {L R : Item d} {y : WWord d}
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R) :
    lemmaN_att_OutOK [some [L, Item.wd y, R]] := by
  refine lemmaN_att_OutOK_single fun win hwin it hit => ?_
  simp only [Option.some.injEq] at hwin
  subst hwin
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact hAL
  · trivial
  · exact hAR

theorem lemmaN_att_record {r r' : Rec d} {lo hi : ℕ} (hr : Phi.N.lemmaN_PartOK r lo hi)
    (hw : r'.wint = r.wint) (hN : r'.N = r.N) (hs : r'.s ≤ lo) (he : hi ≤ r'.e) :
    Phi.N.lemmaN_IntOK r' r'.s r'.e :=
  Phi.N.lemmaN_IntOK_widen (Phi.N.lemmaN_IntOK_congr hw hN hr.1) hs he

theorem lemmaN_att_attachWin {L R : Item d} {r : Rec d} {lo hi : ℕ} {jL jR : Bool}
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R) (hr : Phi.N.lemmaN_PartOK r lo hi)
    (hLob : ∀ a b att, L = .ob a b att → jL = true → b < lo)
    (hRob : ∀ a' b' att', R = .ob a' b' att' → jR = true → hi < a')
    {win : List (Item d)} (h : attachWin L r R jL jR = some win) :
    ∀ it ∈ win, lemmaN_att_Item it := by
  unfold attachWin at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq | rfl) | hq
    · exact hAL q hq
    · have hb := hLob _ _ _ rfl rfl
      have ha' := hRob _ _ _ rfl rfl
      exact lemmaN_att_record hr rfl rfl (by simp; omega) (by simp; omega)
    · exact hAR q hq
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl | hit
    · intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hAL q hq
      · have hb := hLob _ _ _ rfl rfl
        exact lemmaN_att_record hr rfl rfl (by simp; omega) hr.2.2.1
    · split_ifs at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        exact hAR
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with hit | rfl
    · split_ifs at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        exact hAL
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · have ha' := hRob _ _ _ rfl rfl
        exact lemmaN_att_record hr rfl rfl hr.2.1 (by simp [Item.lo]; omega)
      · exact hAR q hq
  · simp at h

theorem lemmaN_att_classify {L R : Item d} {w : WWord d} {r : Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool}
    (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R)
    (hL : ∀ x, L = .wd x → Phi.N.lemmaN_WI x) (hR : ∀ x, R = .wd x → Phi.N.lemmaN_WI x)
    (hr : Phi.N.lemmaN_PartOK r w.s w.e)
    {win : List (Item d)} (hwin : classify L r mk sides jL jR R = some win) :
    ∀ it ∈ win, lemmaN_att_Item it := by
  rcases L with ⟨aL, bL, attL⟩ | xL <;> rcases R with ⟨aR, bR, attR⟩ | xR <;> cases jL <;> cases jR
  all_goals simp only [classify, Option.any_some, Option.any_none, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.or_true, Option.bind_none, Option.bind_some,
    List.nil_append, List.append_nil] at hwin
  all_goals try (rw [Phi.N.lemmaN_ite_none] at hwin; obtain ⟨-, hwin⟩ := hwin)
  all_goals simp only [Item.hi, Item.lo] at hLw hwR
  case ob.ob.true.true =>
    exact lemmaN_att_attachWin hAL hAR hr (fun _ _ _ h _ => by cases h; exact hLw)
      (fun _ _ _ h _ => by cases h; exact hwR) hwin
  case ob.ob.true.false =>
    exact lemmaN_att_attachWin hAL hAR hr (fun _ _ _ h _ => by cases h; exact hLw)
      (fun _ _ _ _ h => by cases h) hwin
  case ob.ob.false.true =>
    exact lemmaN_att_attachWin hAL hAR hr (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h _ => by cases h; exact hwR) hwin
  case ob.wd.true.false =>
    exact lemmaN_att_attachWin hAL hAR hr (fun _ _ _ h _ => by cases h; exact hLw)
      (fun _ _ _ h _ => by cases h) hwin
  case ob.wd.true.true =>
    have hP := Phi.N.lemmaN_PartOK_absorb Dir.R hr (hR xR rfl).1 (Or.inl hwR)
    exact lemmaN_att_attachWin hAL hAR hP
      (fun _ _ _ h _ => by cases h; omega) (fun _ _ _ h _ => by cases h) hwin
  case wd.ob.false.true =>
    exact lemmaN_att_attachWin hAL hAR hr (fun _ _ _ h _ => by cases h)
      (fun _ _ _ h _ => by cases h; exact hwR) hwin
  case wd.ob.true.true =>
    have hP := Phi.N.lemmaN_PartOK_absorb Dir.L hr (hL xL rfl).1 (Or.inr hLw)
    exact lemmaN_att_attachWin hAL hAR hP
      (fun _ _ _ h _ => by cases h) (fun _ _ _ h _ => by cases h; omega) hwin
  all_goals
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hwin
    intro it hit
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hit
    rcases hit with ((rfl | rfl) | rfl) | (rfl | rfl) <;> first | exact hAL | exact hAR | trivial

section Stage

variable {g : ℕ} {L R : Item d} {w : WWord d}

theorem lemmaN_att_doPair (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R)
    (hL : ∀ x, L = .wd x → Phi.N.lemmaN_WI x) (hR : ∀ x, R = .wd x → Phi.N.lemmaN_WI x)
    {r : Rec d} {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)}
    (hr : Phi.N.lemmaN_PartOK r w.s w.e) :
    lemmaN_att_OutOK (doPair g L w R r sides rl rr) := by
  intro o ho win hwin
  subst hwin
  unfold doPair at ho
  simp only [List.mem_flatMap, List.mem_map] at ho
  obtain ⟨oL, -, oR, -, heq⟩ := ho
  exact lemmaN_att_classify hLw hww hwR hAL hAR hL hR
    (Phi.N.lemmaN_applyRun_part _ _ _ (Phi.N.lemmaN_applyRun_part _ _ _ hr)) heq

theorem lemmaN_att_doT (hLw : L.hi < w.s) (hwR : w.e < R.lo)
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R)
    {r : Rec d} {p : ℕ} (hr : Phi.N.lemmaN_PartOK r w.s w.e) :
    lemmaN_att_OutOK (doT g L w R r p) := by
  unfold doT
  refine lemmaN_att_OutOK_append ?_ ?_
  · split_ifs
    · refine lemmaN_att_OutOK_single fun win hwin it hit => ?_
      rcases R with ⟨a', b', att'⟩ | xR
      · simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [Item.lo] at hwR
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
        rcases hit with rfl | rfl
        · exact hAL
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact lemmaN_att_record hr rfl rfl hr.2.1 (by simp [Item.lo]; omega)
          · exact hAR q hq
      · simp only at hwin
        cases hxs : xR.st <;> rw [hxs] at hwin <;> simp only [Option.some.injEq, reduceCtorEq] at hwin
        all_goals
          subst hwin
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
          rcases hit with rfl | rfl
          · exact hAL
          · trivial
    · exact lemmaN_att_OutOK_nil
  · split_ifs
    · refine lemmaN_att_OutOK_single fun win hwin it hit => ?_
      rcases L with ⟨a, b, att⟩ | xL
      · simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [Item.hi] at hLw
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
        rcases hit with rfl | rfl
        · intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hAL q hq
          · exact lemmaN_att_record hr rfl rfl (by simp; omega) hr.2.2.1
        · exact hAR
      · simp only at hwin
        split_ifs at hwin
        simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
        rcases hit with rfl | rfl
        · trivial
        · exact hAR
    · exact lemmaN_att_OutOK_nil

theorem lemmaN_att_doChain (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R)
    (hL : ∀ x, L = .wd x → Phi.N.lemmaN_WI x) (hR : ∀ x, R = .wd x → Phi.N.lemmaN_WI x)
    {r : Rec d} {p : ℕ} (hr : Phi.N.lemmaN_PartOK r w.s w.e) :
    lemmaN_att_OutOK (doChain g L w R r p) := by
  unfold doChain
  refine lemmaN_att_OutOK_append (lemmaN_att_OutOK_append ?_ ?_) (lemmaN_att_doT hLw hwR hAL hAR hr)
  · exact lemmaN_att_fin hAL hAR
  · refine lemmaN_att_OutOK_flatMap fun y _ => ?_
    obtain ⟨sl, bk, fw⟩ := y
    have hr' := Phi.N.lemmaN_PartOK_congr (r := r) (r' := { r with hist := r.hist ++ [Ev.sD sl bk fw] })
      rfl rfl le_rfl le_rfl rfl hr
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR hr'
    · dsimp only
      split_ifs
      · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR hr'
      · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR hr'
    · exact lemmaN_att_fin hAL hAR

theorem lemmaN_att_stage (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hAL : lemmaN_att_Item L) (hAR : lemmaN_att_Item R)
    (hL : ∀ x, L = .wd x → Phi.N.lemmaN_WI x) (hR : ∀ x, R = .wd x → Phi.N.lemmaN_WI x)
    (hw : Phi.N.lemmaN_WI w) (hpos : w.StPos) : lemmaN_att_OutOK (stageAt g L w R) := by
  obtain ⟨wr, wst, wmk⟩ := w
  cases wmk <;> cases wst <;> simp only [stageAt]
  case false.U1 x =>
    refine lemmaN_att_OutOK_append (lemmaN_att_OutOK_append (lemmaN_att_OutOK_append ?_ ?_) ?_) ?_
    · exact lemmaN_att_doChain hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
    · exact lemmaN_att_OutOK_map fun _ _ => lemmaN_att_fin hAL hAR
    · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
    · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
  case true.U1 x => exact lemmaN_att_fin hAL hAR
  case true.U3 x i => exact lemmaN_att_fin hAL hAR
  case false.U2 i Lf =>
    have h0 : wr.wint = [] := hw.2.1 rfl
    have hi : wr.s ≤ i ∧ i ≤ wr.e := hpos
    cases Lf <;> dsimp only
    · refine lemmaN_att_OutOK_append
        (lemmaN_att_OutOK_append (lemmaN_att_OutOK_append ?_ lemmaN_att_OutOK_nil) ?_) ?_
      · exact lemmaN_att_doChain hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
      · exact lemmaN_att_OutOK_flatMap fun _ _ => lemmaN_att_doPair hLw hww hwR hAL hAR hL hR
          (Phi.N.lemmaN_ev1 hw h0 hi.1 hi.2 rfl rfl rfl rfl rfl)
      · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
    · refine lemmaN_att_OutOK_append (lemmaN_att_OutOK_append (lemmaN_att_OutOK_append ?_
        (lemmaN_att_OutOK_append ?_ ?_)) ?_) ?_
      · exact lemmaN_att_fin hAL hAR
      · exact lemmaN_att_OutOK_flatMap fun _ _ => lemmaN_att_OutOK_map fun _ _ =>
          lemmaN_att_fin hAL hAR
      · exact lemmaN_att_OutOK_flatMap fun _ _ => lemmaN_att_doPair hLw hww hwR hAL hAR hL hR
          (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
      · exact lemmaN_att_OutOK_flatMap fun _ _ => lemmaN_att_doPair hLw hww hwR hAL hAR hL hR
          (Phi.N.lemmaN_ev1 hw h0 hi.1 hi.2 rfl rfl rfl rfl rfl)
      · exact lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl)
  case true.U2 i Lf =>
    cases Lf <;> dsimp only
    · exact lemmaN_att_OutOK_append lemmaN_att_OutOK_nil
        (lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl))
    · exact lemmaN_att_OutOK_append (lemmaN_att_OutOK_map fun _ _ => lemmaN_att_fin hAL hAR)
        (lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl))
  case false.U3 x i =>
    exact lemmaN_att_OutOK_append (lemmaN_att_OutOK_map fun _ _ => lemmaN_att_fin hAL hAR)
      (lemmaN_att_doPair hLw hww hwR hAL hAR hL hR (Phi.N.lemmaN_ev0 hw rfl rfl rfl rfl rfl))
  all_goals exact lemmaN_att_OutOK_none

end Stage

theorem lemmaN_att_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, lemmaN_att_Item it := by
  intro it hit
  have h := hc.2.2.2 it hit
  cases it with
  | ob a b att =>
    obtain ⟨-, rfl⟩ := h
    intro r hr; simp at hr
  | wd w => trivial

theorem lemmaN_att_step {g : ℕ} {c c'' : List (Item d)} (hI : Inv g c)
    (hW : ∀ w ∈ words c, Phi.N.lemmaN_WI w) (hA : ∀ it ∈ c, lemmaN_att_Item it)
    (hs : some c'' ∈ step g c) :
    ∀ it ∈ c'', lemmaN_att_Item it := by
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
      have hww : w.s ≤ w.e := hI.lohi (Item.wd w) (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
      have hLw : L.hi < w.s := by omega
      have hwR : w.e < R.lo := by omega
      have hAL : lemmaN_att_Item L := hA L (hmem _ (Or.inr (Or.inl rfl)))
      have hAR : lemmaN_att_Item R := hA R (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have hL : ∀ x, L = .wd x → Phi.N.lemmaN_WI x := fun x hx =>
        hW x (Phi.N.lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inl hx.symm))))
      have hR : ∀ x, R = .wd x → Phi.N.lemmaN_WI x := fun x hx =>
        hW x (Phi.N.lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl hx.symm))))))
      have hwm : w ∈ words c := Phi.N.lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
      have hw : Phi.N.lemmaN_WI w := hW w hwm
      have hpos : w.StPos := (hI.pos w hwm).2
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | hit
      · exact hA it (hmem _ (Or.inl hit))
      · exact lemmaN_att_stage hLw hww hwR hAL hAR hL hR hw hpos _ ho win rfl it hit
      · exact hA it (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr hit)))))
  · simp at hs

theorem lemmaN_att_reach {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : ∀ it ∈ c', lemmaN_att_Item it := by
  induction hr with
  | refl => exact lemmaN_att_init hc
  | tail hr' hs ih =>
    exact lemmaN_att_step (lemmaI hc hg hr')
      (Phi.N.lemmaN_reach (fun hc hg hr => lemmaI hc hg hr) hc hg hr') ih hs

end Helpers

/-- **LEMMA-N-ATT** (`SCWordsNodes.lean:79`): attached-piece working intervals are disjoint, inside
the span, and at most `N`. -/
theorem lemmaN_att {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ r ∈ attached f, r.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e) ∧ r.wint.length ≤ r.N := by
  have hA := lemmaN_att_reach hc hg (reach_exec _ c f Reach.refl hf)
  intro r hr
  unfold attached at hr
  obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr
  cases it with
  | ob a b att =>
    obtain ⟨h1, h2, h3, -⟩ := hA (.ob a b att) hit r hrit
    exact ⟨h1, h2, h3⟩
  | wd w => simp at hrit

end N

/-- **LEMMA-N-ATT** (`SCWordsNodes.lean:79`): frozen statement of `lemmaN_att` proved verbatim. -/
theorem lemmaN_att_proof {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ r ∈ attached f, r.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e) ∧ r.wint.length ≤ r.N :=
  N.lemmaN_att hc hg hf

end CritFPTAS.SC.Words
