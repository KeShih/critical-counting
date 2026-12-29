import CritFPTAS.SCWordsLocal

/-!
# SC-WORDS node proof: W2-MARK (`w2_mark`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:179`; source: `proof/words.md:25`.
Reused: `CritFPTAS.SC.Phi.{reach_exec, InitOK, OrigOK, Reach}`,
`CritFPTAS.SC.Phi.N.{lemmaI_step_shape, lemmaI_focus_spec, lemmaC_ite_none}`,
`CritFPTAS.SC.Words.mem_of_mem_words`.
-/

namespace CritFPTAS.SC.Words

open CritFPTAS.SC.Phi

section W2Mark

variable {d : ℕ}

/-- Mark invariant on a free word: `CO` and `CD` are unmarked, `CP` is marked (`proof/words.md:25`). -/
private def MarkWord (w : WWord d) : Prop :=
  (∀ x y, w.st = WSt.CO x y → w.mrk = false) ∧
    (∀ i, w.st = WSt.CD i → w.mrk = false) ∧
    (∀ x, w.st = WSt.CP x → w.mrk = true)

/-- Mark invariant on a configuration item (`SCPhiWords.lean:176`). -/
private def MarkItem : Item d → Prop
  | .ob _ _ _ => True
  | .wd w => MarkWord w

private theorem markWord_CO (r : Rec d) (x y : Side d) : MarkWord ⟨r, .CO x y, false⟩ := by
  refine ⟨fun _ _ _ => rfl, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h

private theorem markWord_CD (r : Rec d) (i : ℕ) : MarkWord ⟨r, .CD i, false⟩ := by
  refine ⟨fun _ _ h => ?_, fun _ _ => rfl, fun _ h => ?_⟩ <;> cases h

private theorem markWord_CP (r : Rec d) (x : Side d) : MarkWord ⟨r, .CP x, true⟩ := by
  refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ _ => rfl⟩ <;> cases h

private theorem markWord_U1 (r : Rec d) (x : Side d) (mk : Bool) : MarkWord ⟨r, .U1 x, mk⟩ := by
  refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h

private theorem markWord_U2 (r : Rec d) (i : ℕ) (L : FM) (mk : Bool) : MarkWord ⟨r, .U2 i L, mk⟩ := by
  refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h

private theorem markWord_U3 (r : Rec d) (x : Side d) (i : ℕ) (mk : Bool) :
    MarkWord ⟨r, .U3 x i, mk⟩ := by
  refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h

private theorem ite_eq_some_cases {α : Type*} {p : Prop} [Decidable p] {a b : Option α} {x : α}
    (h : (if p then a else b) = some x) : a = some x ∨ b = some x := by
  split_ifs at h <;> simp [h]

private theorem mark_attachWin {L R : Item d} {r : Rec d} {jL jR : Bool}
    (hL : MarkItem L) (hR : MarkItem R) {win : List (Item d)}
    (h : attachWin L r R jL jR = some win) : ∀ it ∈ win, MarkItem it := by
  unfold attachWin at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    trivial
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl | hit
    · trivial
    · split_ifs at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        exact hR
  · simp only [Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with hit | rfl
    · split_ifs at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        exact hL
    · trivial
  · simp at h

private theorem mark_newSt (r : Rec d) (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ)
    {st : WSt d}
    (h : (if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
      else if !μ && decide (2 ≤ s) then
        (match ord with
          | x :: y :: _ => some (WSt.CO x y)
          | _ => none)
      else if !μ && decide (s = 1) then
        (match ord.head?, cdj with
          | some x, some j => some (WSt.U3 x j)
          | some x, none => some (WSt.U1 x)
          | none, _ => none)
      else cdj.map fun j => WSt.U2 j FM.M) = some st) :
    MarkWord ⟨r, st, μ⟩ := by
  split_ifs at h with h1 h2 h3
  · have hμ : μ = true := by cases μ <;> simp_all
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hμ]
    exact markWord_CP r x
  · have hμ : μ = false := by cases μ <;> simp_all
    cases ord with
    | nil => simp at h
    | cons x rest =>
      cases rest with
      | nil => simp at h
      | cons y _ =>
        simp only [Option.some.injEq] at h
        subst h
        rw [hμ]
        exact markWord_CO r x y
  · rcases hhd : ord.head? with _ | x <;> rcases hcd : cdj with _ | j <;>
      simp only [hhd, hcd, Option.some.injEq, reduceCtorEq] at h
    · subst h; exact markWord_U1 r x μ
    · subst h; exact markWord_U3 r x j μ
  · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact markWord_U2 r j FM.M μ

private theorem mark_classify {L R : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} (hL : MarkItem L) (hR : MarkItem R) {win : List (Item d)}
    (h : classify L r mk sides jL jR R = some win) : ∀ it ∈ win, MarkItem it := by
  unfold classify at h
  dsimp only at h
  replace h := Phi.N.lemmaC_ite_none h
  rcases ite_eq_some_cases h with h | h
  · exact mark_attachWin hL hR h
  · obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | rfl) | hit
    · cases jL
      · simp at hit; subst hit; exact hL
      · simp at hit
    · exact mark_newSt _ _ _ _ _ hst
    · cases jR
      · simp at hit; subst hit; exact hR
      · simp at hit

private theorem mark_doPair {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} (hL : MarkItem L) (hR : MarkItem R)
    {win : List (Item d)} (ho : some win ∈ doPair g L w R r sides rl rr) :
    ∀ it ∈ win, MarkItem it := by
  unfold doPair at ho
  simp only [List.mem_flatMap, List.mem_map] at ho
  obtain ⟨oL, -, oR, -, hcl⟩ := ho
  exact mark_classify hL hR hcl

private theorem mark_doT {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : MarkItem L) (hR : MarkItem R) (hwm : w.mrk = false) {win : List (Item d)}
    (ho : some win ∈ doT g L w R r p) : ∀ it ∈ win, MarkItem it := by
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
      · trivial
    | wd x =>
      dsimp only at ho
      cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
        intro it hit <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hit <;>
        rcases hit with rfl | rfl
      · exact hL
      · have hxm : x.mrk = false := hR.1 _ _ hx
        rw [hwm, hxm]; exact markWord_CO _ _ _
      · exact hL
      · exact markWord_CP _ _
      · exact hL
      · exact markWord_U2 _ _ _ _
  · cases L with
    | ob a b att =>
      simp only [Option.some.injEq] at ho
      subst ho
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · trivial
      · exact hR
    | wd x =>
      dsimp only at ho
      split_ifs at ho
      simp only [Option.some.injEq] at ho
      subst ho
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact markWord_U2 _ _ _ _
      · exact hR

private theorem mark_fin {L R : Item d} {r : Rec d} {st : WSt d} {mk : Bool}
    (hL : MarkItem L) (hR : MarkItem R) (hw : MarkWord ⟨r, st, mk⟩)
    {win : List (Item d)} (ho : some [L, Item.wd ⟨r, st, mk⟩, R] = some win) :
    ∀ it ∈ win, MarkItem it := by
  simp only [Option.some.injEq] at ho
  subst ho
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact hL
  · exact hw
  · exact hR

private theorem mark_doChain {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hL : MarkItem L) (hR : MarkItem R) (hwm : w.mrk = false) {win : List (Item d)}
    (ho : some win ∈ doChain g L w R r p) : ∀ it ∈ win, MarkItem it := by
  unfold doChain at ho
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at ho
  rcases ho with (ho | ⟨⟨sl, bk, fw⟩, -, ho⟩) | ho
  · rw [hwm] at ho
    exact mark_fin hL hR (markWord_CD _ _) ho.symm
  · rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact mark_doPair hL hR ho
    · dsimp only at ho
      split_ifs at ho <;> exact mark_doPair hL hR ho
    · simp only [List.mem_singleton] at ho
      rw [hwm] at ho
      exact mark_fin hL hR (markWord_CO _ _ _) ho.symm
  · exact mark_doT hL hR hwm ho

private theorem mark_stageAt {g : ℕ} {L R : Item d} {w : WWord d}
    (hL : MarkItem L) (hR : MarkItem R) {win : List (Item d)}
    (ho : some win ∈ stageAt g L w R) : ∀ it ∈ win, MarkItem it := by
  unfold stageAt at ho
  cases hmk : w.mrk <;> cases hst : w.st <;> simp only [hmk, hst] at ho
  · -- B: μ = 0, U1 x
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ((ho | ⟨y, -, ho⟩) | ho) | ho
    · exact mark_doChain hL hR hmk ho
    · exact mark_fin hL hR (markWord_CO _ _ _) ho
    · exact mark_doPair hL hR ho
    · exact mark_doPair hL hR ho
  · -- C: μ = 0, U2 i Lf
    rename_i i Lf
    cases Lf with
    | F =>
      simp only [List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ⟨y, -, ho⟩) | ho
      · exact mark_doChain hL hR hmk ho
      · exact mark_doPair hL hR ho
      · exact mark_doPair hL hR ho
    | M =>
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at ho
      rcases ho with ((ho | (⟨ℓ, -, y, -, ho⟩ | ⟨ℓ, -, ho⟩)) | ⟨y, -, ho⟩) | ho
      · exact mark_fin hL hR (markWord_CD _ _) ho.symm
      · exact mark_fin hL hR (markWord_CO _ _ _) ho
      · exact mark_doPair hL hR ho
      · exact mark_doPair hL hR ho
      · exact mark_doPair hL hR ho
  · -- E: μ = 0, U3 x i
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨ℓ, -, ho⟩ | ho
    · exact mark_fin hL hR (markWord_CO _ _ _) ho
    · exact mark_doPair hL hR ho
  · simp at ho
  · simp at ho
  · simp at ho
  · -- A: μ = 1, U1 x
    simp only [List.mem_singleton] at ho
    exact mark_fin hL hR (markWord_CP _ _) ho.symm
  · -- D: μ = 1, U2 i Lf
    rename_i i Lf
    cases Lf with
    | F =>
      simp only [List.nil_append] at ho
      exact mark_doPair hL hR ho
    | M =>
      simp only [List.mem_append, List.mem_map] at ho
      rcases ho with ⟨ℓ, -, ho⟩ | ho
      · exact mark_fin hL hR (markWord_CP _ _) ho
      · exact mark_doPair hL hR ho
  · -- A: μ = 1, U3 x i
    simp only [List.mem_singleton] at ho
    exact mark_fin hL hR (markWord_CP _ _) ho.symm
  · simp at ho
  · simp at ho
  · simp at ho

private theorem mark_step {g : ℕ} {c' c'' : List (Item d)} (hc : ∀ it ∈ c', MarkItem it)
    (hs : some c'' ∈ step g c') : ∀ it ∈ c'', MarkItem it := by
  obtain ⟨pre, L, w, R, suf, win, hfoc, hwin, rfl⟩ := Phi.N.lemmaI_step_shape hs
  obtain ⟨hcd, -, -⟩ := Phi.N.lemmaI_focus_spec hfoc
  have hL : MarkItem L := hc L (by rw [hcd]; simp)
  have hR : MarkItem R := hc R (by rw [hcd]; simp)
  intro it hit
  simp only [List.mem_append] at hit
  rcases hit with (hit | hit) | hit
  · exact hc it (by rw [hcd]; simp [hit])
  · exact mark_stageAt hL hR hwin it hit
  · exact hc it (by rw [hcd]; simp [hit])

private theorem mark_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, MarkItem it := by
  intro it hit
  have h := hc.2.2.2 it hit
  cases it with
  | ob _ _ _ => trivial
  | wd w =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hst⟩ := h
    rcases hst with ⟨x, -, hx⟩ | hx <;>
      (refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> (rw [hx] at h; cases h))

private theorem mark_reach {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c)
    (hr : Reach g c c') : ∀ it ∈ c', MarkItem it := by
  induction hr with
  | refl => exact mark_init hc
  | tail _ hs ih => exact mark_step ih hs

end W2Mark

open CritFPTAS.SC.Phi in
/-- **W2-MARK** (`CritFPTAS/SCWordsNodes.lean:179`, `proof/words.md:25`). -/
theorem w2_mark_proof {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, (∀ x y, w.st = WSt.CO x y → w.mrk = false) ∧
      (∀ i, w.st = WSt.CD i → w.mrk = false) ∧ (∀ x, w.st = WSt.CP x → w.mrk = true) := by
  have _ := hg
  have hM := mark_reach hc (reach_exec _ c f Reach.refl hf)
  intro w hw
  exact hM (Item.wd w) (mem_of_mem_words hw)

end CritFPTAS.SC.Words
