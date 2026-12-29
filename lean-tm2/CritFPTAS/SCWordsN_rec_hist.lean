import CritFPTAS.SCWordsDefs

/-!
# SC-WORDS node proof: REC-HIST (`rec_hist`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:94` (`CritFPTAS.SC.Words.rec_hist`).
Source: `proof/packets.md:96`, `proof/words.md:132`.

Reused: `CritFPTAS.SC.Phi.{reach_exec, InitOK, OrigOK, Reach}`,
`CritFPTAS.SC.Phi.N.{lemmaC_focus, lemmaC_ite_none}`, `CritFPTAS.SC.Words.runSum`.
-/

namespace CritFPTAS.SC.Words

open CritFPTAS.SC.Phi

section RecHist

variable {d : ℕ}

private def evRun : Ev d → ℕ
  | .succ _ a _ => a
  | .exh _ a => a
  | _ => 0

private theorem runSum_cons (e : Ev d) (t : List (Ev d)) :
    runSum (e :: t) = evRun e + runSum t := by
  cases e <;> simp [runSum, evRun]

private theorem runSum_append (l₁ l₂ : List (Ev d)) :
    runSum (l₁ ++ l₂) = runSum l₁ + runSum l₂ := by
  induction l₁ with
  | nil => simp [runSum]
  | cons e t ih => simp [runSum_cons, ih, Nat.add_assoc]

private theorem runSum_append_one (l : List (Ev d)) (e : Ev d) :
    runSum (l ++ [e]) = runSum l + evRun e := by
  rw [runSum_append, runSum_cons]
  simp [runSum]

private theorem runSum_append_two (l : List (Ev d)) (e₁ e₂ : Ev d) :
    runSum (l ++ [e₁, e₂]) = runSum l + evRun e₁ + evRun e₂ := by
  rw [runSum_append, runSum_cons, runSum_cons]
  simp [runSum, Nat.add_assoc]

private theorem ite_eq_some_cases {α : Type*} {p : Prop} [Decidable p] {a b : Option α} {x : α}
    (h : (if p then a else b) = some x) : a = some x ∨ b = some x := by
  split_ifs at h <;> simp [h]

/-- Record history invariant with slack `k` (`k = 0` is the target bound). -/
private def HistSlack (k : ℕ) (r : Rec d) : Prop :=
  r.hist.length + k ≤ 4 * r.stg + r.jn ∧ runSum r.hist = r.l

private def HistRec (r : Rec d) : Prop :=
  r.hist.length ≤ 4 * r.stg + r.jn ∧ runSum r.hist = r.l

private def HistItem : Item d → Prop
  | .ob _ _ att => ∀ r ∈ att, HistRec r
  | .wd w => HistRec w.toRec

private theorem histSlack_mono {k k' : ℕ} {r : Rec d} (hk : k' ≤ k) (h : HistSlack k r) :
    HistSlack k' r :=
  ⟨by have := h.1; omega, h.2⟩

private theorem histRec_of_slack {k : ℕ} {r : Rec d} (h : HistSlack k r) : HistRec r :=
  ⟨by have := h.1; omega, h.2⟩

private theorem histSlack_append_ev {k : ℕ} {r : Rec d} {e : Ev d} (he : evRun e = 0)
    (h : HistSlack (k + 1) r) : HistSlack k { r with hist := r.hist ++ [e] } := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [runSum_append_one, he, h2, Nat.add_zero]

private theorem histSlack_stage {w : WWord d} {r : Rec d} {e : Ev d}
    (hst : r.stg = w.stg + 1) (hjn : r.jn = w.jn) (hl : r.l = w.l)
    (hhist : r.hist = w.hist ++ [e]) (he : evRun e = 0) (hw : HistRec w.toRec) :
    HistSlack 3 r := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [hhist, hst, hjn, List.length_append, List.length_singleton]
    omega
  · rw [hhist, hl, runSum_append_one, he, h2, Nat.add_zero]

private theorem hist_absorb {a b : Rec d} (dir : Dir) (ha : HistRec a) (hb : HistRec b) :
    HistRec (a.absorb b dir) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩
  · simp only [Rec.absorb, List.length_append, List.length_cons]
    omega
  · simp only [Rec.absorb, runSum_append, runSum_cons, evRun, ha2, hb2, Nat.zero_add]

private theorem hist_attachWin {L R : Item d} {r : Rec d} {jL jR : Bool} (hL : HistItem L)
    (hR : HistItem R) (hr : HistRec r) {win : List (Item d)}
    (h : attachWin L r R jL jR = some win) : ∀ it ∈ win, HistItem it := by
  obtain ⟨hr1, hr2⟩ := hr
  have h2 : ∀ s' e', HistRec { r with s := s', e := e', jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] } := by
    intro s' e'
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    rw [runSum_append_two, hr2]; rfl
  have h1L : ∀ s', HistRec { r with s := s', jn := r.jn + 1, hist := r.hist ++ [.attach .L] } := by
    intro s'
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [runSum_append_one, hr2]; rfl
  have h1R : ∀ e', HistRec { r with e := e', jn := r.jn + 1, hist := r.hist ++ [.attach .R] } := by
    intro e'
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [runSum_append_one, hr2]; rfl
  cases jL <;> cases jR <;> cases L <;> cases R <;>
    simp only [attachWin, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    intro it hit <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, if_true, if_false,
      List.nil_append] at hit
  all_goals try rcases hit with rfl | rfl
  all_goals try subst hit
  all_goals first
    | exact hL
    | exact hR
    | (intro p hp
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       first
         | (rcases hp with (hp | rfl) | hp <;>
             first | exact hL p hp | exact hR p hp | exact h2 _ _)
         | (rcases hp with rfl | hp <;> first | exact h1R _ | exact hR p hp)
         | (rcases hp with hp | rfl <;> first | exact hL p hp | exact h1L _))

private theorem hist_classify {L R : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} (hL : HistItem L) (hR : HistItem R) (hr : HistRec r) {win : List (Item d)}
    (h : classify L r mk sides jL jR R = some win) : ∀ it ∈ win, HistItem it := by
  unfold classify at h
  dsimp only at h
  replace h := N.lemmaC_ite_none h
  set r1 : Rec d := match (match jR, R with | true, .wd x => some x | _, _ => none) with
    | some x => r.absorb x.toRec .R
    | none => r
  set r2 : Rec d := match (match jL, L with | true, .wd x => some x | _, _ => none) with
    | some x => r1.absorb x.toRec .L
    | none => r1
  have hr1 : HistRec r1 := by
    dsimp only [r1]
    cases jR <;> cases R <;> first | exact hr | exact hist_absorb .R hr hR
  have hr2 : HistRec r2 := by
    dsimp only [r2]
    cases jL <;> cases L <;> first | exact hr1 | exact hist_absorb .L hr1 hL
  rcases ite_eq_some_cases h with h | h
  · exact hist_attachWin hL hR hr2 h
  · obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | rfl) | hit
    · cases jL
      · simp only [Bool.false_eq_true, if_false, List.mem_singleton] at hit
        subst hit; exact hL
      · simp only [if_true, List.not_mem_nil] at hit
    · exact hr2
    · cases jR
      · simp only [Bool.false_eq_true, if_false, List.mem_singleton] at hit
        subst hit; exact hR
      · simp only [if_true, List.not_mem_nil] at hit

private theorem hist_applyRun {k : ℕ} (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d)
    (hr : HistSlack (k + 1) r) : HistSlack k (applyRun dir r sides o).1 := by
  obtain ⟨h1, h2⟩ := hr
  cases o with
  | none => exact ⟨by simp only [applyRun]; omega, h2⟩
  | succ a x =>
    refine ⟨?_, ?_⟩
    · simp only [applyRun, succRec, List.length_append, List.length_singleton]
      omega
    · simp only [applyRun, succRec, runSum_append_one, evRun, h2]
  | exh a =>
    refine ⟨?_, ?_⟩
    · simp only [applyRun, List.length_append, List.length_singleton]
      omega
    · simp only [applyRun, runSum_append_one, evRun, h2]

private theorem hist_doPair {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} (hL : HistItem L) (hR : HistItem R)
    (hr : HistSlack 2 r) {win : List (Item d)} (ho : some win ∈ doPair g L w R r sides rl rr) :
    ∀ it ∈ win, HistItem it := by
  unfold doPair at ho
  simp only [List.mem_flatMap, List.mem_map] at ho
  obtain ⟨oL, -, oR, -, hcl⟩ := ho
  have h1 := hist_applyRun .L r sides oL hr
  have h2 := hist_applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR h1
  exact hist_classify hL hR (histRec_of_slack h2) hcl

private theorem hist_doT {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : HistItem L) (hR : HistItem R) (hr : HistSlack 1 r) {win : List (Item d)}
    (ho : some win ∈ doT g L w R r p) : ∀ it ∈ win, HistItem it := by
  obtain ⟨hr1, hr2⟩ := hr
  unfold doT at ho
  simp only [List.mem_append] at ho
  rcases ho with ho | ho <;> split_ifs at ho <;>
    simp only [List.mem_singleton, List.not_mem_nil] at ho
  · cases R with
    | ob a' b' att' =>
      simp only [Option.some.injEq] at ho
      subst ho
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact hL
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
          rw [runSum_append_two, hr2]; rfl
        · exact hR q hq
    | wd x =>
      have hr' : HistRec (({ r with hist := r.hist ++ [.sTp] } : Rec d).absorb x.toRec .R) :=
        hist_absorb .R (histRec_of_slack (histSlack_append_ev (e := .sTp) rfl ⟨hr1, hr2⟩)) hR
      dsimp only at ho
      cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
        intro it hit <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hit <;>
        rcases hit with rfl | rfl
      all_goals first | exact hL | exact hr'
  · cases L with
    | ob a b att =>
      simp only [Option.some.injEq] at ho
      subst ho
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hL q hq
        · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
          rw [runSum_append_two, hr2]; rfl
      · exact hR
    | wd x =>
      have hr' : HistRec (({ r with hist := r.hist ++ [.sTm] } : Rec d).absorb x.toRec .L) :=
        hist_absorb .L (histRec_of_slack (histSlack_append_ev (e := .sTm) rfl ⟨hr1, hr2⟩)) hL
      dsimp only at ho
      split_ifs at ho
      simp only [Option.some.injEq] at ho
      subst ho
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact hr'
      · exact hR

private theorem hist_fin {L R : Item d} {r : Rec d} {st : WSt d} {mk : Bool} (hL : HistItem L)
    (hR : HistItem R) (hr : HistRec r) {win : List (Item d)}
    (ho : some [L, Item.wd ⟨r, st, mk⟩, R] = some win) : ∀ it ∈ win, HistItem it := by
  simp only [Option.some.injEq] at ho
  subst ho
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact hL
  · exact hr
  · exact hR

private theorem hist_doChain {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : HistItem L) (hR : HistItem R) (hr : HistSlack 3 r) {win : List (Item d)}
    (ho : some win ∈ doChain g L w R r p) : ∀ it ∈ win, HistItem it := by
  unfold doChain at ho
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at ho
  rcases ho with (ho | ⟨⟨sl, bk, fw⟩, -, ho⟩) | ho
  · exact hist_fin hL hR (histRec_of_slack (histSlack_append_ev (e := .sM) rfl hr)) ho.symm
  · have hr' : HistSlack 2 { r with hist := r.hist ++ [.sD sl bk fw] } :=
      histSlack_append_ev (e := .sD sl bk fw) rfl hr
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact hist_doPair hL hR hr' ho
    · dsimp only at ho
      split_ifs at ho <;> exact hist_doPair hL hR hr' ho
    · simp only [List.mem_singleton] at ho
      exact hist_fin hL hR (histRec_of_slack hr') ho.symm
  · exact hist_doT hL hR (histSlack_mono (by omega) hr) ho

private theorem hist_stageAt {g : ℕ} {L R : Item d} {w : WWord d} (hL : HistItem L)
    (hR : HistItem R) (hw : HistRec w.toRec) {win : List (Item d)}
    (ho : some win ∈ stageAt g L w R) : ∀ it ∈ win, HistItem it := by
  unfold stageAt at ho
  cases hmk : w.mrk <;> cases hst : w.st <;> simp only [hmk, hst] at ho
  · -- B: μ = 0, U1 x
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ((ho | ⟨y, -, ho⟩) | ho) | ho
    · refine hist_doChain hL hR ?_ ho; exact histSlack_stage rfl rfl rfl rfl rfl hw
    · refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
    · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
    · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
  · -- C: μ = 0, U2 i Lf
    rename_i i Lf
    cases Lf with
    | F =>
      simp only [List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ⟨y, -, ho⟩) | ho
      · refine hist_doChain hL hR ?_ ho; exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
    | M =>
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at ho
      rcases ho with ((ho | (⟨ℓ, -, y, -, ho⟩ | ⟨ℓ, -, ho⟩)) | ⟨y, -, ho⟩) | ho
      · refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho.symm
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
  · -- E: μ = 0, U3 x i
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨ℓ, -, ho⟩ | ho
    · refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
    · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
  · simp at ho
  · simp at ho
  · simp at ho
  · -- A: μ = 1, U1 x
    simp only [List.mem_singleton] at ho
    refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho.symm
    exact histSlack_stage rfl rfl rfl rfl rfl hw
  · -- D: μ = 1, U2 i Lf
    rename_i i Lf
    cases Lf with
    | F =>
      simp only [List.nil_append] at ho
      refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
      exact histSlack_stage rfl rfl rfl rfl rfl hw
    | M =>
      simp only [List.mem_append, List.mem_map] at ho
      rcases ho with ⟨ℓ, -, ho⟩ | ho
      · refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
      · refine hist_doPair hL hR (histSlack_mono (Nat.le_succ 2) ?_) ho
        exact histSlack_stage rfl rfl rfl rfl rfl hw
  · -- A: μ = 1, U3 x i
    simp only [List.mem_singleton] at ho
    refine hist_fin hL hR (histRec_of_slack (k := 3) ?_) ho.symm
    exact histSlack_stage rfl rfl rfl rfl rfl hw
  · simp at ho
  · simp at ho
  · simp at ho

private theorem hist_step {g : ℕ} {c' c'' : List (Item d)} (hc : ∀ it ∈ c', HistItem it)
    (hs : some c'' ∈ step g c') : ∀ it ∈ c'', HistItem it := by
  unfold step at hs
  split_ifs at hs with hu
  · cases hfoc : focus c' with
    | none => rw [hfoc] at hs; simp at hs
    | some val =>
      obtain ⟨pre, L, w, R, suf⟩ := val
      rw [hfoc] at hs
      simp only [List.mem_map] at hs
      obtain ⟨o, ho, hoc⟩ := hs
      cases o with
      | none => simp at hoc
      | some win =>
        simp only [Option.map_some, Option.some.injEq] at hoc
        subst hoc
        have hcd := N.lemmaC_focus hfoc
        have hL : HistItem L := hc L (by rw [hcd]; simp)
        have hw : HistRec w.toRec := hc (Item.wd w) (by rw [hcd]; simp)
        have hR : HistItem R := hc R (by rw [hcd]; simp)
        intro it hit
        simp only [List.mem_append] at hit
        rcases hit with (hit | hit) | hit
        · exact hc it (by rw [hcd]; simp [hit])
        · exact hist_stageAt hL hR hw ho it hit
        · exact hc it (by rw [hcd]; simp [hit])
  · simp at hs

private theorem hist_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, HistItem it := by
  intro it hit
  have h := hc.2.2.2 it hit
  cases it with
  | ob a b att =>
    obtain ⟨-, rfl⟩ := h
    intro r hr
    simp at hr
  | wd w =>
    obtain ⟨-, -, -, -, -, hl, -, -, -, -, hhist, -⟩ := h
    refine ⟨?_, ?_⟩
    · rw [hhist]; exact Nat.zero_le _
    · rw [hhist, hl]; rfl

private theorem hist_reach {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c)
    (hr : Reach g c c') : ∀ it ∈ c', HistItem it := by
  induction hr with
  | refl => exact hist_init hc
  | tail _ hs ih => exact hist_step ih hs

end RecHist

open CritFPTAS.SC.Phi in
/-- **REC-HIST** (`proof/packets.md:96`, `proof/words.md:132`): history size and run-length sum. -/
theorem rec_hist_proof {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.hist.length ≤ 4 * w.stg + w.jn ∧ runSum w.hist = w.l) ∧
      (∀ r ∈ attached f, r.hist.length ≤ 4 * r.stg + r.jn ∧ runSum r.hist = r.l) := by
  have _ := hg
  have hH := hist_reach hc (reach_exec _ c f Reach.refl hf)
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · unfold words at hw
    obtain ⟨it, hit, hw'⟩ := List.mem_filterMap.mp hw
    cases it with
    | ob _ _ _ => simp at hw'
    | wd w' =>
      simp only [Option.some.injEq] at hw'
      subst hw'
      exact hH _ hit
  · unfold attached at hr
    obtain ⟨it, hit, hr'⟩ := List.mem_flatMap.mp hr
    cases it with
    | ob _ _ _ => exact hH _ hit r hr'
    | wd _ => simp at hr'

end CritFPTAS.SC.Words
