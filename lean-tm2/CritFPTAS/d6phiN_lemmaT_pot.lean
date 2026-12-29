import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaT_pot` (W-L Theorem T, the potential) — proof

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:59`, theorem `CritFPTAS.SC.Phi.lemmaT_pot` (v1).
Proved here as `CritFPTAS.SC.Phi.N.lemmaT_pot_proof` (alias `N.lemmaT_pot`) with the verbatim type.
`may_assume`: `lemmaI` was allowed but is **not used**: the decrease of the potential is local and
holds for every configuration (`lemmaT_pot_step`), not only reachable ones.

Source (W-L Theorem T): "Let Pot = (#free words) + (#unfinished words). Then every stage
decreases Pot by at least 1."

## Proof

1. `lemmaT_pot_focus`: `focus c = some (pre, L, w, R, suf)` gives `c = pre ++ L :: .wd w :: R :: suf`.
2. `pot` is additive, so a stage changes `pot` only on the window `[L, .wd w, R]`; the window has
   `pot L + 2 + pot R` (a branch exists only for an unfinished `w`, `lemmaT_pot_stage_unf`).
3. Every output window `win` of `stageAt g L w R` has `pot win < pot [L] + 2 + pot [R]`
   (`lemmaT_pot_stage`), by the per-row lemmas:
   * rows A, B1, C0 (M), C1, D1, E1, S.M and S.D with two sides give a completed word: `+1`;
   * `doT` (S.T): T+ to an obstacle attaches (`0`), to CO/CP gives a completed word, to `CD(j)` gives
     `U2(j,M)` but absorbs `R` (`2 + 1 → 2`); T− attaches or absorbs the unfinished `L`
     (`2 + 2 → 2`);
   * `doPair` (`runOut` × `applyRun` × `classify`): a present run never yields `ROut.none`
     (`lemmaT_pot_runOut_ne`), so without a join the retained sides number
     `|sides| + #runs` (`lemmaT_pot_applyRun_len`); every call has `|sides| + #runs ≠ 1` or mark `1`
     (row D2), so without a join the result is CP, CO or nothing (`lemmaT_pot_classify`); with a join
     the joined word contributes `≥ 1`, or the piece attaches (`lemmaT_pot_attach`: `pot ≤ pot L +
     pot R`).
-/

namespace CritFPTAS.SC.Phi.N

open CritFPTAS.SC.Phi

set_option linter.unusedSimpArgs false

variable {d : ℕ}

/-! ## 1. `pot` arithmetic -/

theorem lemmaT_pot_append (a b : List (Item d)) : pot (a ++ b) = pot a + pot b := by
  unfold pot; simp [List.map_append, List.sum_append]

theorem lemmaT_pot_cons (x : Item d) (l : List (Item d)) :
    pot (x :: l) = x.free + x.unf + pot l := by
  unfold pot; simp

theorem lemmaT_pot_nil : pot ([] : List (Item d)) = 0 := rfl

theorem lemmaT_pot_unf_le (x : Item d) : x.unf ≤ 1 := by
  cases x with
  | ob a b att => simp [Item.unf]
  | wd w => simp only [Item.unf]; split <;> omega

/-! ## 2. The focus -/

private theorem lemmaT_pot_split3 {α : Type*} (l : List α) (k : ℕ) {a b e : α}
    (ha : l[k]? = some a) (hb : l[k + 1]? = some b) (he : l[k + 2]? = some e) :
    l = l.take k ++ a :: b :: e :: l.drop (k + 3) := by
  obtain ⟨hka, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hkb, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hke, rfl⟩ := List.getElem?_eq_some_iff.mp he
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons hka, List.drop_eq_getElem_cons hkb, List.drop_eq_getElem_cons hke]

theorem lemmaT_pot_focus {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) : c = pre ++ L :: Item.wd w :: R :: suf := by
  unfold focus at h
  split at h
  · simp at h
  dsimp only at h
  split at h
  · rename_i k' w' R' heq h1 h2
    split at h
    · rename_i L' h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rw [heq] at h1 h2 ⊢
      rw [show k'.succ + 2 = k' + 3 by omega]
      exact lemmaT_pot_split3 c k' h3 h1 h2
    · simp at h
  · simp at h

/-! ## 3. Attachments, runs, classification -/

theorem lemmaT_pot_attach {L : Item d} {r : Rec d} {R : Item d} {jL jR : Bool}
    {win : List (Item d)} (h : attachWin L r R jL jR = some win) :
    pot win ≤ pot [L] + pot [R] := by
  cases jL <;> cases jR <;> rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y <;>
    simp [attachWin] at h <;> subst h <;>
    simp [lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf]

theorem lemmaT_pot_runOut_ne {g p b n : ℕ} {dir : Dir} {o : ROut d}
    (h : o ∈ runOut g p b n dir) : o ≠ ROut.none := by
  unfold runOut at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨a, -, ℓ, -, rfl⟩ | rfl <;> simp
  · simp at h

theorem lemmaT_pot_applyRun_len (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d)
    (h : (applyRun dir r sides o).2.2 = false) :
    (applyRun dir r sides o).2.1.length = sides.length + (if o = ROut.none then 0 else 1) := by
  cases o <;> simp [applyRun] at h ⊢

/-- Under `if p then none else x = some y`, the value `x` is `some y`. -/
theorem lemmaT_pot_ite_none {α : Type*} {p : Prop} {_ : Decidable p} {x : Option α} {y : α}
    (h : (if p then none else x) = some y) : x = some y := by
  split_ifs at h
  exact h

/-- **The classification decreases the window potential** provided that, without a join and with
mark `0`, the number of retained sides is not `1` (the only unfinished no-join outcome is (K3)
`U1`). -/
theorem lemmaT_pot_classify {L : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} {R : Item d} {win : List (Item d)}
    (h : classify L r mk sides jL jR R = some win)
    (hs : jL = false → jR = false → mk = false → sides.length ≠ 1) :
    pot win < pot [L] + 2 + pot [R] := by
  cases jL <;> cases jR <;> rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y
  all_goals simp only [classify, Option.any_none, Option.any_some, Option.bind_none,
    Option.bind_some, Bool.or_false, Bool.false_or, Bool.or_self, List.length_nil, Nat.add_zero,
    List.nil_append, List.append_nil, Bool.false_eq_true, ↓reduceIte,
    Bool.or_true, Option.map_none] at h
  case false.false.ob.ob | false.false.ob.wd | false.false.wd.ob | false.false.wd.wd =>
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfin : st.unfinished = false := by
      split_ifs at hst with h1 h2 h3
      · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp hst
        rfl
      · split at hst
        · simp only [Option.some.injEq] at hst
          subst hst
          rfl
        · simp at hst
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
        exact absurd h3.2 (hs rfl rfl h3.1)
    simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, hfin,
      Bool.false_eq_true, ↓reduceIte]
    (try split_ifs) <;> omega
  all_goals first
    | (have h' := lemmaT_pot_attach h
       simp only [lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf] at h' ⊢
       (try split_ifs at h' ⊢) <;> omega)
    | (have h' := lemmaT_pot_attach (lemmaT_pot_ite_none h)
       simp only [lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf] at h' ⊢
       (try split_ifs at h' ⊢) <;> omega)
    | (obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp (lemmaT_pot_ite_none h)
       simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf]
       (try split_ifs) <;> omega)

/-- **A pair decreases the window potential** if, without a join, the retained sides
(`|sides| + #runs`) are not exactly one or the mark is `1`. -/
theorem lemmaT_pot_doPair {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {win : List (Item d)}
    (h : some win ∈ doPair g L w R r sides rl rr)
    (hs : w.mrk = false →
      sides.length + (if rl.isSome then 1 else 0) + (if rr.isSome then 1 else 0) ≠ 1) :
    pot win < pot [L] + 2 + pot [R] := by
  unfold doPair at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨oL, hoL, oR, hoR, hcl⟩ := h
  have hL : (if oL = ROut.none then 0 else 1) = (if rl.isSome then 1 else 0) := by
    rcases rl with _ | ⟨p, b⟩
    · simp at hoL
      simp [hoL]
    · simp [lemmaT_pot_runOut_ne hoL]
  have hR : (if oR = ROut.none then 0 else 1) = (if rr.isSome then 1 else 0) := by
    rcases rr with _ | ⟨p, b⟩
    · simp at hoR
      simp [hoR]
    · simp [lemmaT_pot_runOut_ne hoR]
  refine lemmaT_pot_classify hcl ?_
  intro hjL hjR hmk
  rw [lemmaT_pot_applyRun_len _ _ _ _ hjR, lemmaT_pot_applyRun_len _ _ _ _ hjL, hL, hR]
  exact hs hmk

/-! ## 4. The scalar chain and the telescope -/

/-- **S.T** (`doT`): T+ attaches, completes, or absorbs `R` into `U2(j,M)`; T− attaches or
absorbs the unfinished `L`. -/
theorem lemmaT_pot_doT {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d} {p : ℕ}
    {win : List (Item d)} (h : some win ∈ doT g L w R r p) : pot win < pot [L] + 2 + pot [R] := by
  unfold doT at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · split_ifs at h with hgap
    · rw [List.mem_singleton] at h
      rcases R with ⟨a', b', att'⟩ | x
      · simp only [Option.some.injEq] at h
        subst h
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
        omega
      · cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
          simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte] <;> (try split_ifs) <;> omega
    · simp at h
  · split_ifs at h with hgap
    · rw [List.mem_singleton] at h
      rcases L with ⟨a, b, att⟩ | x
      · simp only [Option.some.injEq] at h
        subst h
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
        omega
      · dsimp only at h
        split_ifs at h with hx
        · simp only [Option.some.injEq] at h
          subst h
          simp only [lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, hx, ↓reduceIte]
          simp only [WSt.unfinished, ↓reduceIte]
          omega
    · simp at h

/-- **The scalar chain** (`doChain`): S.M gives `CD(p)`; S.D with two sides gives `CO`; S.D with
one side is a pair with one run, with no side a pair with two runs; S.T is `doT`. -/
theorem lemmaT_pot_doChain {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d} {p : ℕ}
    {win : List (Item d)} (h : some win ∈ doChain g L w R r p) :
    pot win < pot [L] + 2 + pot [R] := by
  unfold doChain at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at h
  rcases h with (h | ⟨x, -, h⟩) | h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
    omega
  · obtain ⟨sl, bk, fw⟩ := x
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact lemmaT_pot_doPair h (by simp)
    · simp only at h
      split_ifs at h
      · exact lemmaT_pot_doPair h (by simp)
      · exact lemmaT_pot_doPair h (by simp)
    · simp only [List.mem_singleton, Option.some.injEq] at h
      subst h
      simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
      omega
  · exact lemmaT_pot_doT h

/-! ## 5. One stage, one step -/

/-- A stage has a branch only on an unfinished word. -/
theorem lemmaT_pot_stage_unf {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {win : List (Item d)}
    (h : some win ∈ stageAt g L w R) : w.st.unfinished = true := by
  obtain ⟨r, st, mk⟩ := w
  cases mk <;> cases st <;> first | rfl | simp [stageAt] at h

/-- **Every branch of a stage decreases the window potential** (W-L §2.2, rows A–E). -/
theorem lemmaT_pot_stage {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {win : List (Item d)}
    (h : some win ∈ stageAt g L w R) : pot win < pot [L] + 2 + pot [R] := by
  obtain ⟨r, st, mk⟩ := w
  cases mk <;> cases st
  -- mark 0
  case false.U1 x =>
    simp only [stageAt, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact lemmaT_pot_doChain h
    · simp only [List.mem_map, Option.some.injEq] at h
      obtain ⟨y, -, rfl⟩ := h
      simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact lemmaT_pot_doPair h (by simp)
    · exact lemmaT_pot_doPair h (by simp)
  case false.U2 i Lf =>
    cases Lf
    · -- `F`
      simp only [stageAt, List.mem_append, List.append_nil, List.nil_append] at h
      rcases h with (h | h) | h
      · exact lemmaT_pot_doChain h
      · obtain ⟨y, -, h⟩ := List.mem_flatMap.mp h
        exact lemmaT_pot_doPair h (by simp)
      · exact lemmaT_pot_doPair h (by simp)
    · -- `M`
      simp only [stageAt, List.mem_append] at h
      rcases h with (((h | h | h) | h) | h)
      · simp only [List.mem_singleton, Option.some.injEq] at h
        subst h
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [List.mem_flatMap, List.mem_map, Option.some.injEq] at h
        obtain ⟨ℓ, -, y, -, rfl⟩ := h
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
        omega
      · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp h
        exact lemmaT_pot_doPair h (by simp)
      · obtain ⟨y, -, h⟩ := List.mem_flatMap.mp h
        exact lemmaT_pot_doPair h (by simp)
      · exact lemmaT_pot_doPair h (by simp)
  case false.U3 x i =>
    simp only [stageAt, List.mem_append] at h
    rcases h with h | h
    · simp only [List.mem_map, Option.some.injEq] at h
      obtain ⟨ℓ, -, rfl⟩ := h
      simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact lemmaT_pot_doPair h (by simp)
  -- mark 1
  case true.U1 x =>
    simp only [stageAt, List.mem_singleton, Option.some.injEq] at h
    subst h
    simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
    omega
  case true.U3 x i =>
    simp only [stageAt, List.mem_singleton, Option.some.injEq] at h
    subst h
    simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
    omega
  case true.U2 i Lf =>
    cases Lf
    · simp only [stageAt, List.mem_append, List.nil_append] at h
      exact lemmaT_pot_doPair h (by simp)
    · simp only [stageAt, List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_map, Option.some.injEq] at h
        obtain ⟨ℓ, -, rfl⟩ := h
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, WSt.unfinished, Bool.false_eq_true, ↓reduceIte]
        omega
      · exact lemmaT_pot_doPair h (by simp)
  -- completed words have no stage
  all_goals simp [stageAt] at h

/-- **One step decreases `Pot`**, for every configuration. -/
theorem lemmaT_pot_step {g : ℕ} {c c'' : List (Item d)} (hs : some c'' ∈ step g c) :
    pot c'' < pot c := by
  unfold step at hs
  split_ifs at hs with hu
  · split at hs
    · simp at hs
    · rename_i pre L w R suf hfoc
      obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hs
      rcases o with _ | win
      · simp at hoe
      · simp only [Option.map_some, Option.some.injEq] at hoe
        subst hoe
        have hst := lemmaT_pot_stage ho
        have hunf := lemmaT_pot_stage_unf ho
        rw [lemmaT_pot_focus hfoc]
        simp only [lemmaT_pot_append, lemmaT_pot_cons, lemmaT_pot_nil, Item.free, Item.unf, hunf,
          ↓reduceIte] at hst ⊢
        omega
  · simp at hs

/-! ## 6. The node -/

set_option linter.unusedVariables false in
/-- **W-L Theorem T (potential)**, the frozen statement `CritFPTAS.SC.Phi.lemmaT_pot` (v1) verbatim:
"Let Pot = (#free words) + (#unfinished words). Then every stage decreases Pot by at least 1."
The hypotheses `hc`, `hg`, `hr` are not needed (`lemmaT_pot_step` holds for every configuration). -/
theorem lemmaT_pot_proof {g c₁ : ℕ} {c c' c'' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') (hs : some c'' ∈ step g c') : pot c'' < pot c' :=
  lemmaT_pot_step hs

set_option linter.unusedVariables false in
/-- The node under the name of the node-file convention (`reports/SCPHI-design.md` §12.5.2). -/
theorem lemmaT_pot {g c₁ : ℕ} {c c' c'' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') (hs : some c'' ∈ step g c') : pot c'' < pot c' :=
  lemmaT_pot_proof hc hg hr hs

end CritFPTAS.SC.Phi.N
