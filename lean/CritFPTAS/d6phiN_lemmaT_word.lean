import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaT_word` (W-L Theorem T per word)

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean`, theorem `lemmaT_word` (v1). Proved here as
`N.lemmaT_word_proof` (alias `N.lemmaT_word`) with the verbatim type; `may_assume` used: none.

Source (W-L §2.5, Theorem T per word): "stages(w) ≤ 2N_w − 1 ≤ 2k_w − 1, runs(w) ≤ 2·stages(w),
word-joins(w) ≤ N_w − 1" for free final words; for attached pieces "(a) ≤ N_w, counting the
attaching stage, and (b) ≤ N_w − 1", and "up to N_w + 1 joins" (Lemma C).

## Proof

An item invariant `TWItem` holds on every reachable configuration (not only on finals):
* a free word: `stg + (2 if unfinished else 1) ≤ 2N`, `rn ≤ 2·stg`, `jn + 1 ≤ N`;
* an attached piece: `stg + 1 ≤ 2N`, `rn ≤ 2·stg`, `jn ≤ N + 1`.

Originals (`OrigOK`: `N = 1`, `stg = rn = jn = 0`) and empty obstacles satisfy it. A stage on the
focused word `w` (unfinished, so `w.stg + 2 ≤ 2 w.N`) adds `1` to `stg` (`r0`), at most `1` to `rn`
per run and at most two runs (`applyRun`), so the working record has `stg + 1 ≤ 2N`,
`rn ≤ 2·stg`, `jn + 1 ≤ N`. `Rec.absorb` adds all counters and one join, so an absorbed result has
`stg + 2 ≤ 2N` (enough even for an unfinished output) and `jn + 1 ≤ N`; attachments add `1` or `2`
joins, which `jn ≤ N + 1` absorbs. The only delicate case is an output word **without** a join: it
is completed, because every call of `doPair` has `(#initial sides) + (#runs) ≥ 2`, or `≥ 1` with
mark `μ = 1` (row D2), and every present run yields a success (one more retained side) or an
exhaustion (a join) — `runOut` never yields `ROut.none`. So `classify` without a join meets (K1)
or (K2). This is the per-word form of the key fact of `lemmaT_pot` ("an unfinished output requires
a join"), proved here directly, so the node assumes no other node.

Finally `reach_exec` specializes the invariant to the finals.
-/

namespace CritFPTAS.SC.Phi.N

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-! ## 1. The invariants -/

/-- The counters of a working record. -/
private def TWBase (r : Rec d) : Prop :=
  r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn + 1 ≤ r.N

/-- The invariant of a free word. -/
private def TWWord (w : WWord d) : Prop :=
  w.stg + (if w.st.unfinished then 2 else 1) ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N

/-- The invariant of an attached piece. -/
private def TWPiece (r : Rec d) : Prop :=
  r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1

/-- The invariant of an item. -/
private def TWItem : Item d → Prop
  | .ob _ _ att => ∀ r ∈ att, TWPiece r
  | .wd w => TWWord w

/-- Every item of an outcome satisfies the invariant. -/
private def TWOut (o : Option (List (Item d))) : Prop :=
  ∀ win, o = some win → ∀ it ∈ win, TWItem it

/-- Every outcome of a list of branches satisfies the invariant. -/
private def TWAll (l : List (Option (List (Item d)))) : Prop := ∀ o ∈ l, TWOut o

private theorem tw_all_append {l₁ l₂ : List (Option (List (Item d)))} (h₁ : TWAll l₁)
    (h₂ : TWAll l₂) : TWAll (l₁ ++ l₂) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  exacts [h₁ o h, h₂ o h]

private theorem tw_all_flatMap {α : Type} {l : List α} {f : α → List (Option (List (Item d)))}
    (h : ∀ x ∈ l, TWAll (f x)) : TWAll (l.flatMap f) := by
  intro o ho
  obtain ⟨x, hx, hox⟩ := List.mem_flatMap.mp ho
  exact h x hx o hox

private theorem tw_all_map {α : Type} {l : List α} {f : α → Option (List (Item d))}
    (h : ∀ x ∈ l, TWOut (f x)) : TWAll (l.map f) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
  exact h x hx

private theorem tw_all_singleton {o : Option (List (Item d))} (h : TWOut o) : TWAll [o] := by
  intro o' ho'
  rw [List.mem_singleton.mp ho']
  exact h

private theorem tw_all_nil : TWAll ([] : List (Option (List (Item d)))) := by
  intro o ho
  simp at ho

private theorem tw_out_none : TWOut (none : Option (List (Item d))) := by
  intro win h
  simp at h

/-! ## 2. Counter arithmetic -/

private theorem tw_absorb {a b : Rec d} (dir : Dir) (ha : TWBase a) (hb : TWBase b) :
    TWBase (a.absorb b dir) ∧ (a.absorb b dir).stg + 2 ≤ 2 * (a.absorb b dir).N := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  simp only [TWBase, Rec.absorb]
  omega

private theorem tw_word_base {w : WWord d} (h : TWWord w) : TWBase w.toRec := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  split_ifs at h1 <;> omega

private theorem tw_word_of_fin {r : Rec d} {st : WSt d} {mk : Bool} (hr : TWBase r)
    (hst : st.unfinished = false) : TWWord (⟨r, st, mk⟩ : WWord d) := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨?_, h2, h3⟩
  simp only [hst, Bool.false_eq_true, if_false]
  exact h1

private theorem tw_word_of_strong {r : Rec d} {st : WSt d} {mk : Bool} (hr : TWBase r)
    (hs : r.stg + 2 ≤ 2 * r.N) : TWWord (⟨r, st, mk⟩ : WWord d) := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨?_, h2, h3⟩
  dsimp only
  split_ifs <;> omega

/-! ## 3. Attachments and the classification -/

private theorem tw_nil : ∀ it ∈ ([] : List (Item d)), TWItem it := by
  intro it h
  simp at h

private theorem tw_single {a : Item d} (h : TWItem a) : ∀ it ∈ [a], TWItem it := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  exact h

private theorem tw_mid {pre suf : List (Item d)} {w : WWord d} (hpre : ∀ it ∈ pre, TWItem it)
    (hw : TWWord w) (hsuf : ∀ it ∈ suf, TWItem it) :
    ∀ it ∈ pre ++ [Item.wd w] ++ suf, TWItem it := by
  intro it hit
  simp only [List.mem_append, List.mem_singleton] at hit
  rcases hit with (h | rfl) | h
  · exact hpre it h
  · exact hw
  · exact hsuf it h

/-- A completed output word between the untouched neighbours. -/
private theorem tw_fin {L R : Item d} {r : Rec d} {st : WSt d} {mk : Bool} (hL : TWItem L)
    (hR : TWItem R) (hr : TWBase r) (hst : st.unfinished = false) :
    TWOut (some [L, .wd ⟨r, st, mk⟩, R]) := by
  intro win hwin
  simp only [Option.some.injEq] at hwin
  subst hwin
  exact tw_mid (pre := [L]) (suf := [R]) (tw_single hL) (tw_word_of_fin hr hst) (tw_single hR)

/-- **(K0)**: attachments keep the old pieces and add a piece with `1` or `2` more joins. -/
private theorem tw_attachWin {L R : Item d} {r : Rec d} {jL jR : Bool} (hL : TWItem L)
    (hR : TWItem R) (hr : TWBase r) : TWOut (attachWin L r R jL jR) := by
  obtain ⟨r1, r2, r3⟩ := hr
  intro win hwin it hit
  cases jL <;> cases jR <;> cases L <;> cases R <;>
    simp only [attachWin, Option.some.injEq, reduceCtorEq] at hwin <;> subst hwin <;>
    simp only [TWItem] at hL hR <;>
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, if_true, if_false,
      List.nil_append] at hit <;>
    rcases hit with rfl | rfl <;> simp only [TWItem] <;> first
    | exact hL
    | exact hR
    | (intro p hp
       simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
       first
       | (rcases hp with (hp | rfl) | hp <;> first | exact hL p hp | exact hR p hp |
           (simp only [TWPiece]; omega))
       | (rcases hp with hp | rfl <;> first | exact hL p hp | exact hR p hp |
           (simp only [TWPiece]; omega)))

/-- **The classification (K0)–(K4)**: an absorbed result has `stg + 2 ≤ 2N` (enough for any
state); without a join, `(mk ∧ s ≥ 1) ∨ s ≥ 2` forces (K1) `CP` or (K2) `CO`. -/
private theorem tw_classify {L R : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} (hL : TWItem L) (hR : TWItem R) (hr : TWBase r)
    (hS : jL = false → jR = false → (mk = true ∧ 1 ≤ sides.length) ∨ 2 ≤ sides.length) :
    TWOut (classify L r mk sides jL jR R) := by
  intro win hwin
  cases jL <;> cases jR
  · -- no join
    have hS' := hS rfl rfl
    simp only [classify, Option.any_none, Option.bind_none, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] at hwin
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hwin
    refine tw_mid (tw_single hL) (tw_word_of_fin hr ?_) (tw_single hR)
    split_ifs at hst with h₁ h₂
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hst
      rfl
    · split at hst
      · cases hst
        rfl
      · cases hst
    all_goals
      exfalso
      cases mk
      · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at h₂
        rcases hS' with ⟨h, -⟩ | h
        · cases h
        · exact h₂ h
      · simp only [Bool.true_and, decide_eq_true_eq] at h₁
        rcases hS' with ⟨-, h⟩ | h
        · exact h₁ h
        · exact h₁ (by omega)
  · -- right join only
    cases R with
    | ob a b att =>
      simp only [classify, Option.any_none, Bool.or_false,
        Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hwin
      exact tw_attachWin hL hR hr win hwin
    | wd y =>
      simp only [classify, Option.any_some, Option.any_none, Option.bind_some,
        Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hwin
      rw [ite_eq_iff] at hwin
      rcases hwin with ⟨-, h⟩ | ⟨-, hwin⟩
      · cases h
      · obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hwin
        have hb := tw_absorb Dir.R hr (tw_word_base hR)
        exact tw_mid (tw_single hL) (tw_word_of_strong hb.1 hb.2) tw_nil
  · -- left join only
    cases L with
    | ob a b att =>
      simp only [classify, Option.any_none, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hwin
      exact tw_attachWin hL hR hr win hwin
    | wd x =>
      simp only [classify, Option.any_some, Option.any_none, Option.bind_none,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hwin
      rw [ite_eq_iff] at hwin
      rcases hwin with ⟨-, h⟩ | ⟨-, hwin⟩
      · cases h
      · obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hwin
        have hb := tw_absorb Dir.L hr (tw_word_base hL)
        exact tw_mid tw_nil (tw_word_of_strong hb.1 hb.2) (tw_single hR)
  · -- both joins
    cases L with
    | ob a b att =>
      cases R with
      | ob a' b' att' =>
        simp only [classify, Option.any_none, Bool.or_false,
          Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hwin
        exact tw_attachWin hL hR hr win hwin
      | wd y =>
        simp only [classify, Option.any_some, Option.any_none,
          Bool.or_false, Bool.false_or,
          ↓reduceIte] at hwin
        rw [ite_eq_iff] at hwin
        rcases hwin with ⟨-, h⟩ | ⟨-, hwin⟩
        · cases h
        · exact tw_attachWin hL hR (tw_absorb Dir.R hr (tw_word_base hR)).1 win hwin
    | wd x =>
      cases R with
      | ob a' b' att' =>
        simp only [classify, Option.any_some, Option.any_none,
          Bool.or_false, Bool.or_true,
          ↓reduceIte] at hwin
        rw [ite_eq_iff] at hwin
        rcases hwin with ⟨-, h⟩ | ⟨-, hwin⟩
        · cases h
        · exact tw_attachWin hL hR (tw_absorb Dir.L hr (tw_word_base hL)).1 win hwin
      | wd y =>
        simp only [classify, Option.any_some, Option.bind_some, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at hwin
        rw [ite_eq_iff] at hwin
        rcases hwin with ⟨-, h⟩ | ⟨-, hwin⟩
        · cases h
        · obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hwin
          have hb := tw_absorb Dir.L (tw_absorb Dir.R hr (tw_word_base hR)).1 (tw_word_base hL)
          exact tw_mid tw_nil (tw_word_of_strong hb.1 hb.2) tw_nil

/-! ## 4. Runs, pairs, the telescope, the scalar chain -/

/-- A run changes only `rn` (by at most one) among the counters of Lemma T, and a run that did not
join added one retained side unless it was absent. -/
private theorem tw_applyRun (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).1.N = r.N ∧ (applyRun dir r sides o).1.stg = r.stg ∧
      (applyRun dir r sides o).1.jn = r.jn ∧ (applyRun dir r sides o).1.rn ≤ r.rn + 1 ∧
      ((applyRun dir r sides o).2.2 = false →
        (applyRun dir r sides o).2.1.length = sides.length + (if o = ROut.none then 0 else 1)) := by
  cases o <;> simp [applyRun, succRec]

/-- A present run never has the outcome `ROut.none` (a success or the exhaustion). -/
private theorem tw_runOut {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    o ≠ ROut.none := by
  unfold runOut at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨a, -, ℓ, -, rfl⟩ | rfl <;> simp
  · simp at h

/-- The facts on the focused word `w` (unfinished) and the working record `r` of its stage. -/
private def TWStage (w : WWord d) (r : Rec d) : Prop :=
  w.stg + 2 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N ∧
    r.N = w.N ∧ r.stg = w.stg + 1 ∧ r.rn = w.rn ∧ r.jn = w.jn

private theorem tw_stage_base {w : WWord d} {r : Rec d} (h : TWStage w r) : TWBase r := by
  obtain ⟨h1, h2, h3, e1, e2, e3, e4⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **A pair**: at most two runs, then the classification; the side count of the call is what
(K1)/(K2) need when no run joins. -/
private theorem tw_doPair (g : ℕ) {L R : Item d} (w : WWord d) {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} (hL : TWItem L) (hR : TWItem R)
    (hs : TWStage w r)
    (hS : (w.mrk = true ∧
        1 ≤ sides.length + (if rl.isSome then 1 else 0) + (if rr.isSome then 1 else 0)) ∨
      2 ≤ sides.length + (if rl.isSome then 1 else 0) + (if rr.isSome then 1 else 0)) :
    TWAll (doPair g L w R r sides rl rr) := by
  obtain ⟨h1, h2, h3, e1, e2, e3, e4⟩ := hs
  unfold doPair
  dsimp only
  apply tw_all_flatMap
  intro oL hoL
  apply tw_all_map
  intro oR hoR
  have eL : (if oL = ROut.none then 0 else 1) = (if rl.isSome then 1 else 0) := by
    rcases rl with _ | ⟨p, b⟩
    · simp only [List.mem_singleton] at hoL
      simp [hoL]
    · simp [tw_runOut hoL]
  have eR : (if oR = ROut.none then 0 else 1) = (if rr.isSome then 1 else 0) := by
    rcases rr with _ | ⟨p, b⟩
    · simp only [List.mem_singleton] at hoR
      simp [hoR]
    · simp [tw_runOut hoR]
  obtain ⟨a1, a2, a3, a4, a5⟩ := tw_applyRun Dir.L r sides oL
  obtain ⟨b1, b2, b3, b4, b5⟩ := tw_applyRun Dir.R (applyRun Dir.L r sides oL).1
    (applyRun Dir.L r sides oL).2.1 oR
  apply tw_classify hL hR
  · refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro hjL hjR
    have l1 := a5 hjL
    have l2 := b5 hjR
    rcases hS with ⟨hm, h⟩ | h
    · exact Or.inl ⟨hm, by omega⟩
    · exact Or.inr (by omega)

/-- **S.T** (T±): every outcome absorbs a neighbour or attaches. -/
private theorem tw_doT (g : ℕ) {L R : Item d} (w : WWord d) {r : Rec d} (p : ℕ)
    (hL : TWItem L) (hR : TWItem R) (hr : TWBase r) : TWAll (doT g L w R r p) := by
  obtain ⟨r1, r2, r3⟩ := hr
  unfold doT
  dsimp only
  apply tw_all_append
  · split_ifs
    · apply tw_all_singleton
      intro win hwin
      cases R with
      | ob a b att =>
        simp only [Option.some.injEq] at hwin
        subst hwin
        intro it hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact hL
        · simp only [TWItem] at hR ⊢
          intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [TWPiece]
            omega
          · exact hR q hq
      | wd x =>
        have hb := tw_absorb (a := { r with hist := r.hist ++ [Ev.sTp] }) Dir.R ⟨r1, r2, r3⟩
          (tw_word_base hR)
        dsimp only at hwin
        split at hwin
        all_goals first
          | (simp only [reduceCtorEq] at hwin)
          | (simp only [Option.some.injEq] at hwin
             subst hwin
             intro it hit
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
             rcases hit with rfl | rfl
             · exact hL
             · exact tw_word_of_strong hb.1 hb.2)
    · exact tw_all_nil
  · split_ifs
    · apply tw_all_singleton
      intro win hwin
      cases L with
      | ob a b att =>
        simp only [Option.some.injEq] at hwin
        subst hwin
        intro it hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · simp only [TWItem] at hL ⊢
          intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hL q hq
          · simp only [TWPiece]
            omega
        · exact hR
      | wd x =>
        have hb := tw_absorb (a := { r with hist := r.hist ++ [Ev.sTm] }) Dir.L ⟨r1, r2, r3⟩
          (tw_word_base hL)
        dsimp only at hwin
        split_ifs at hwin
        · simp only [Option.some.injEq] at hwin
          subst hwin
          intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact tw_word_of_strong hb.1 hb.2
          · exact hR
    · exact tw_all_nil

/-- **The scalar chain** S.M, S.D (sides-first), S.T. -/
private theorem tw_doChain (g : ℕ) {L R : Item d} (w : WWord d) {r : Rec d} (p : ℕ)
    (hL : TWItem L) (hR : TWItem R) (hs : TWStage w r) : TWAll (doChain g L w R r p) := by
  have hb := tw_stage_base hs
  unfold doChain
  refine tw_all_append (tw_all_append (tw_all_singleton ?_) (tw_all_flatMap ?_))
    (tw_doT g w p hL hR hb)
  · exact tw_fin hL hR hb rfl
  · intro x _
    rcases x with ⟨sl, bk, fw⟩
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, t⟩⟩
    · exact tw_doPair g w hL hR hs (Or.inr (by simp))
    · cases bk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact tw_doPair g w hL hR hs (Or.inr (by simp))
    · exact tw_all_singleton (tw_fin hL hR hb rfl)

/-! ## 5. One stage (rows A–E) -/

/-- **One stage** on an unfinished word: rows A–E of W-L §2.2. -/
private theorem tw_stageAt (g : ℕ) {L R : Item d} {w : WWord d} (hL : TWItem L) (hR : TWItem R)
    (hw : TWWord w) : TWAll (stageAt g L w R) := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hU : w.st.unfinished = true → w.stg + 2 ≤ 2 * w.N := by
    intro h
    simpa [h] using hw1
  have hS : w.st.unfinished = true → ∀ r : Rec d, r.N = w.N → r.stg = w.stg + 1 →
      r.rn = w.rn → r.jn = w.jn → TWStage w r :=
    fun h r e1 e2 e3 e4 => ⟨hU h, hw2, hw3, e1, e2, e3, e4⟩
  unfold stageAt
  dsimp only
  split
  next _ _ x hm hs =>
    -- A (U1)
    have hs' := hS (by rw [hs]; rfl)
    exact tw_all_singleton (tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl)
  next _ _ x i hm hs =>
    -- A (U3)
    have hs' := hS (by rw [hs]; rfl)
    exact tw_all_singleton (tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl)
  next _ _ x hm hs =>
    -- B (U1, μ = 0): B0 chain, B1, B2, B3
    have hs' := hS (by rw [hs]; rfl)
    refine tw_all_append (tw_all_append (tw_all_append
      (tw_doChain g w x.piv hL hR (hs' _ rfl rfl rfl rfl))
      (tw_all_map fun y _ => tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl))
      (tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp))))
      (tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp)))
  next _ _ i Lf hm hs =>
    -- C (U2, μ = 0): C0, C1, C2, C3, C4
    have hs' := hS (by rw [hs]; rfl)
    refine tw_all_append (tw_all_append (tw_all_append ?_ ?_)
      (tw_all_flatMap fun y _ =>
        tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp))))
      (tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp)))
    all_goals cases Lf
    · exact tw_doChain g w i hL hR (hs' _ rfl rfl rfl rfl)
    · exact tw_all_singleton (tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl)
    · exact tw_all_nil
    · exact tw_all_append
        (tw_all_flatMap fun ℓ _ => tw_all_map fun y _ =>
          tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl)
        (tw_all_flatMap fun ℓ _ =>
          tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp)))
  next _ _ i Lf hm hs =>
    -- D (U2, μ = 1): D1, D2
    have hs' := hS (by rw [hs]; rfl)
    refine tw_all_append ?_ (tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inl ⟨hm, by simp⟩))
    cases Lf
    · exact tw_all_nil
    · exact tw_all_map fun ℓ _ => tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl
  next _ _ x i hm hs =>
    -- E (U3, μ = 0): E1, E2
    have hs' := hS (by rw [hs]; rfl)
    exact tw_all_append
      (tw_all_map fun ℓ _ => tw_fin hL hR (tw_stage_base (hs' _ rfl rfl rfl rfl)) rfl)
      (tw_doPair g w hL hR (hs' _ rfl rfl rfl rfl) (Or.inr (by simp)))
  next =>
    exact tw_all_singleton tw_out_none

/-! ## 6. The step, reachability, the finals -/

private theorem tw_drop_cons {α : Type} {c : List α} {n : ℕ} {a : α} (h : c[n]? = some a) :
    c.drop n = a :: c.drop (n + 1) := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hn

/-- The focus decomposes the configuration around the focused word. -/
private theorem tw_focus {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) : c = pre ++ L :: Item.wd w :: R :: suf := by
  unfold focus at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · rename_i _ j _ _ _ _ k' w' R' hk hw' hR' _ L' hL'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp only [Nat.succ_eq_add_one] at hk
        rw [hk] at hw' hR' ⊢
        have e1 := tw_drop_cons hL'
        have e2 := tw_drop_cons hw'
        have e3 := tw_drop_cons hR'
        rw [show k' + 1 + 2 = k' + 1 + 1 + 1 from rfl, ← e3, ← e2, ← e1, List.take_append_drop]
      · cases h
    · cases h

/-- One step preserves the item invariant. -/
private theorem tw_step {g : ℕ} {c c' : List (Item d)} (hc : ∀ it ∈ c, TWItem it)
    (hs : some c' ∈ step g c) : ∀ it ∈ c', TWItem it := by
  unfold step at hs
  split_ifs at hs with hu
  · split at hs
    · simp at hs
    · rename_i pre L w R suf hfoc
      obtain ⟨o, ho, hoc⟩ := List.mem_map.mp hs
      cases o with
      | none => simp at hoc
      | some win =>
        simp only [Option.map_some, Option.some.injEq] at hoc
        subst hoc
        have hcd := tw_focus hfoc
        subst hcd
        have hL : TWItem L := hc L (by simp)
        have hw : TWItem (Item.wd w) := hc _ (by simp)
        have hR : TWItem R := hc R (by simp)
        have hwin := tw_stageAt g hL hR hw (some win) ho win rfl
        intro it hit
        simp only [List.mem_append] at hit
        rcases hit with (hit | hit) | hit
        · exact hc it (by simp [hit])
        · exact hwin it hit
        · exact hc it (by simp [hit])
  · simp at hs

/-- Initial configurations satisfy the invariant (`OrigOK`: `N = 1`, `stg = rn = jn = 0`). -/
private theorem tw_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, TWItem it := by
  obtain ⟨-, -, -, hall⟩ := hc
  intro it hit
  have h := hall it hit
  cases it with
  | ob a b att =>
    obtain ⟨-, rfl⟩ := h
    intro r hr
    simp at hr
  | wd w =>
    obtain ⟨hN, -, -, -, -, -, hjn, -, hstg, hrn, -⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [hN, hstg]
      split_ifs <;> omega
    · omega
    · omega

/-- The invariant on every reachable configuration. -/
private theorem tw_reach {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c)
    (hr : Reach g c c') : ∀ it ∈ c', TWItem it := by
  induction hr with
  | refl => exact tw_init hc
  | tail _ hs ih => exact tw_step ih hs

/-! ## 7. The node -/

set_option linter.unusedVariables false in
/-- **W-L Theorem T (per word)**: "stages(w) ≤ 2N_w − 1 ≤ 2k_w − 1, runs(w) ≤ 2·stages(w),
word-joins(w) ≤ N_w − 1" for free final words; for attached pieces "(a) ≤ N_w, counting the attaching
stage, and (b) ≤ N_w − 1", and "up to N_w + 1 joins" (Lemma C). Unconditional: the invariant is
local, so neither the gap hypothesis `hg` nor any other node is used. -/
theorem lemmaT_word_proof {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.stg + 1 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N) ∧
      (∀ r ∈ attached f, r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1) := by
  have hI := tw_reach hc (reach_exec _ c f Reach.refl hf)
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · unfold words at hw
    obtain ⟨it, hit, hitw⟩ := List.mem_filterMap.mp hw
    cases it with
    | ob a b att => simp at hitw
    | wd w' =>
      simp only [Option.some.injEq] at hitw
      subst hitw
      obtain ⟨h1, h2, h3⟩ := hI _ hit
      refine ⟨?_, h2, h3⟩
      split_ifs at h1 <;> omega
  · unfold attached at hr
    obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr
    cases it with
    | ob a b att => exact hI _ hit r hrit
    | wd w' => simp at hrit

/-- The node under its skeleton name (node-file convention, design log §12.5.2). -/
theorem lemmaT_word {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.stg + 1 ≤ 2 * w.N ∧ w.rn ≤ 2 * w.stg ∧ w.jn + 1 ≤ w.N) ∧
      (∀ r ∈ attached f, r.stg + 1 ≤ 2 * r.N ∧ r.rn ≤ 2 * r.stg ∧ r.jn ≤ r.N + 1) :=
  lemmaT_word_proof hc hg hf

end CritFPTAS.SC.Phi.N
