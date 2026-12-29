import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaX` (W-L Lemma X, closure)

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:53`, theorem `CritFPTAS.SC.Phi.lemmaX` (v1).
Proved here as `CritFPTAS.SC.Phi.N.lemmaX` with the verbatim type, preceded by the explicit
hypothesis `H_lemmaI` (the frozen statement of `lemmaI` at the same `d`; `may_assume = [lemmaI]`).
`N.lemmaX_proof` is the same theorem under the name requested by the round-1 task.

Source (W-L Lemma X, `reports/WL-words-phi.md` §2): "Every reachable configuration has exactly one
applicable row. Every outcome is a state in the table or an attachment" — no stage reaches an
unlisted case (the outcome `none` of `step`).

## Proof

Only four fields of `Inv g c'` (the conclusion of `lemmaI`) are used: `head`, `last`, `nbrL` (first
component) and `nbrR`.

1. **The focus exists** (`lemmaX_focus`). `unfinishedAny` gives an index `j` of `c.reverse` with an
   unfinished item, which is a word; its index `k = |c| − 1 − j` in `c` is neither `0` (`Inv.head`)
   nor `|c| − 1` (`Inv.last`), so `c[k−1]` and `c[k+1]` exist and `focus c = some (…, w, …)` with `w`
   unfinished.
2. **No `none` branch** (`lemmaX_stageAt`). The catch-all `[none]` of `stageAt` needs a completed
   `w`. The `classify` guards hold by `nbrL`/`nbrR`; `attachWin` returns `some` whenever an obstacle
   was joined; and `s = 0` without an absorbed `CD` cannot occur, because every `doPair` call with
   `sides = []` (C4, D2, S.D (back, fwd)) has a right run, whose outcome is a success (a retained
   side) or an exhaustion that joins `R`: an obstacle (attach), `CO` (`s ≥ 2`), `CP` (`s ≥ 1`) or
   `CD j` (`cdj = some j`). The `none` arms of `doT` are excluded by `nbrR` (T+) and `nbrL` (T−).
-/

namespace CritFPTAS.SC.Phi.N

section lemmaXHelpers

variable {d : ℕ}

/-- The new-state computation of `classify`, isolated (same shape as in `classify`). -/
private theorem lemmaX_newSt (μ : Bool) (Rs sides : List (Side d)) (cdj : Option ℕ) :
    (Rs ++ sides.reverse ≠ [] ∨ cdj ≠ none) →
    (if (μ && decide (1 ≤ sides.length + Rs.length)) = true then
        Option.map WSt.CP (Rs ++ sides.reverse).head?
      else if (!μ && decide (2 ≤ sides.length + Rs.length)) = true then
        (match Rs ++ sides.reverse with
          | x :: y :: _ => some (WSt.CO x y)
          | _ => none)
      else if (!μ && decide (sides.length + Rs.length = 1)) = true then
        (match (Rs ++ sides.reverse).head?, cdj with
          | some x, some j => some (WSt.U3 x j)
          | some x, none => some (WSt.U1 x)
          | none, _ => none)
      else Option.map (fun j => WSt.U2 j FM.M) cdj) ≠ none := by
  intro h
  have hlen : (Rs ++ sides.reverse).length = sides.length + Rs.length := by
    simp [Nat.add_comm]
  generalize Rs ++ sides.reverse = ord at h hlen ⊢
  generalize sides.length + Rs.length = s at hlen ⊢
  subst hlen
  rcases ord with _ | ⟨x, _ | ⟨y, t⟩⟩
  · rcases h with h | h
    · exact absurd rfl h
    · cases μ <;> simpa using h
  · cases μ <;> cases cdj <;> simp
  · cases μ <;> simp

/-- **The classification never meets an unlisted case** (W-L (K0)–(K4)) when the guards hold
(`Inv.nbrL`: an absorbed left word is unfinished; `Inv.nbrR`: an absorbed right word is completed) and
the pair either retains a side or joined its right neighbour.  A right join supplies an attachment
(obstacle), two sides (`CO`), one side (`CP`) or `cdj = some j` (`CD j`). -/
private theorem lemmaX_classify (L R : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d))
    (jL jR : Bool)
    (hL : ∀ x, L = .wd x → x.st.unfinished = true)
    (hR : ∀ x, R = .wd x → x.st.unfinished = false)
    (hs : sides ≠ [] ∨ jR = true) :
    classify L r mk sides jL jR R ≠ none := by
  rcases jL <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR <;> rcases R with ⟨a', b', att'⟩ | ⟨ry, sty, mky⟩ <;>
    simp only [classify]
  all_goals
    split
    · rename_i hg
      exfalso
      first
        | (have := hR _ rfl; cases sty <;> simp_all [WSt.unfinished])
        | simp_all
    · split
      · simp_all [attachWin]
      · rename_i hob
        rw [ne_eq, Option.map_eq_none_iff]
        refine lemmaX_newSt _ _ _ _ ?_
        first
          | (have := hR _ rfl; cases sty <;> simp_all [WSt.unfinished, WSt.sides, WSt.cdPiv])
          | simp_all

/-- **The focus exists** on an unfinished configuration whose two end items are obstacles, and its
word is unfinished (the plan's `focus_spec`, existence half). -/
private theorem lemmaX_focus {c : List (Item d)} (hu : unfinishedAny c = true)
    (hh : ∃ a b att, c.head? = some (Item.ob a b att))
    (hl : ∃ a b att, c.getLast? = some (Item.ob a b att)) :
    ∃ pre L w R suf, focus c = some (pre, L, w, R, suf) ∧ w.st.unfinished = true := by
  have hsome : (c.reverse.findIdx? Item.isUnf).isSome := by
    rw [List.findIdx?_isSome, List.any_reverse]; exact hu
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hjlt, hjp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  rw [List.getElem_reverse] at hjp
  rw [List.length_reverse] at hjlt
  have hklt : c.length - 1 - j < c.length := by omega
  obtain ⟨w, hw, hwu⟩ : ∃ w, c[c.length - 1 - j]? = some (Item.wd w) ∧ w.st.unfinished = true := by
    rcases hck : c[c.length - 1 - j] with ⟨a, b, att⟩ | w
    · rw [hck] at hjp; simp [Item.isUnf] at hjp
    · refine ⟨w, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hklt, hck]
      · rw [hck] at hjp; simpa [Item.isUnf] using hjp
  obtain ⟨a, b, att, hh⟩ := hh
  obtain ⟨a', b', att', hl⟩ := hl
  rw [List.head?_eq_getElem?] at hh
  rw [List.getLast?_eq_getElem?] at hl
  have hk0 : c.length - 1 - j ≠ 0 := by
    intro h0; rw [h0, hh] at hw; simp at hw
  have hkl : c.length - 1 - j ≠ c.length - 1 := by
    intro h0; rw [h0, hl] at hw; simp at hw
  obtain ⟨k', hk'⟩ : ∃ k', c.length - 1 - j = k' + 1 := ⟨c.length - 1 - j - 1, by omega⟩
  have hR : c[k' + 1 + 1]? = some (c[k' + 1 + 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hL : c[k']? = some (c[k']'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [hk'] at hw
  refine ⟨c.take k', c[k']'(by omega), w, c[k' + 1 + 1]'(by omega), c.drop (k' + 1 + 2), ?_, hwu⟩
  unfold focus
  rw [hj]
  simp only [hk', hw, hR, hL]

/-- A present run never yields `ROut.none` (success or exhaustion). -/
private theorem lemmaX_runOut {g p b n : ℕ} {dir : Dir} {o : ROut d}
    (h : o ∈ runOut g p b n dir) : o ≠ ROut.none := by
  unfold runOut at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨a, -, ℓ, -, rfl⟩ | rfl <;> simp
  · simp at h

/-- Runs only append retained sides. -/
private theorem lemmaX_applyRun_keep (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d)
    (h : sides ≠ []) : (applyRun dir r sides o).2.1 ≠ [] := by
  cases o <;> simp [applyRun, h]

/-- A present run adds a side (success) or joins (exhaustion). -/
private theorem lemmaX_applyRun_run (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d)
    (h : o ≠ ROut.none) :
    (applyRun dir r sides o).2.1 ≠ [] ∨ (applyRun dir r sides o).2.2 = true := by
  cases o <;> simp_all [applyRun]

/-- **A pair** (rows B2, B3, C2–C4, D2, E2, S.D) never meets an unlisted case when it starts with a
retained side or has a right run. -/
private theorem lemmaX_doPair (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ))
    (hL : ∀ x, L = .wd x → x.st.unfinished = true)
    (hR : ∀ x, R = .wd x → x.st.unfinished = false)
    (hs : sides ≠ [] ∨ rr.isSome = true) :
    none ∉ doPair g L w R r sides rl rr := by
  unfold doPair
  simp only [List.mem_flatMap, List.mem_map, not_exists, not_and]
  intro oL _ oR hoR heq
  refine lemmaX_classify L R _ w.mrk _ _ _ hL hR ?_ heq
  rcases hs with hs | hs
  · exact Or.inl (lemmaX_applyRun_keep _ _ _ _ (lemmaX_applyRun_keep _ _ _ _ hs))
  · obtain ⟨⟨p, b⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
    exact lemmaX_applyRun_run _ _ _ _ (lemmaX_runOut hoR)

/-- **S.T** (T±): the `none` arms are excluded by `Inv.nbrR` (T+) and `Inv.nbrL` (T−). -/
private theorem lemmaX_doT (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (hL : ∀ x, L = .wd x → x.st.unfinished = true)
    (hR : ∀ x, R = .wd x → x.st.unfinished = false) :
    none ∉ doT g L w R r p := by
  unfold doT
  simp only [List.mem_append]
  rintro (h | h)
  · split_ifs at h
    · simp only [List.mem_singleton] at h
      rcases R with ⟨a', b', att'⟩ | ⟨ry, sty, mky⟩
      · simp at h
      · have := hR _ rfl
        cases sty <;> simp_all [WSt.unfinished]
    · simp at h
  · split_ifs at h
    · simp only [List.mem_singleton] at h
      rcases L with ⟨a, b, att⟩ | ⟨rx, stx, mkx⟩
      · simp at h
      · have := hL _ rfl
        simp_all
    · simp at h

/-- **The scalar chain** S.M/S.D/S.T: S.D with one side has that side retained; S.D (back, fwd)
has a right run. -/
private theorem lemmaX_doChain (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (hL : ∀ x, L = .wd x → x.st.unfinished = true)
    (hR : ∀ x, R = .wd x → x.st.unfinished = false) :
    none ∉ doChain g L w R r p := by
  unfold doChain
  simp only [List.mem_append, List.mem_flatMap]
  rintro ((h | ⟨⟨sl, bk, fw⟩, -, h⟩) | h)
  · simp at h
  · rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, t⟩⟩
    · exact lemmaX_doPair g L w R _ _ _ _ hL hR (Or.inr rfl) h
    · dsimp only at h
      split_ifs at h
      · exact lemmaX_doPair g L w R _ _ _ _ hL hR (Or.inl (List.cons_ne_nil _ _)) h
      · exact lemmaX_doPair g L w R _ _ _ _ hL hR (Or.inl (List.cons_ne_nil _ _)) h
    · simp at h
  · exact lemmaX_doT g L w R r p hL hR h

/-- **One stage** on an unfinished word: the catch-all `[none]` of `stageAt` is unreachable, rows
A, B1, C0, C1, D1, E1 give `some`, and every `doPair` call with `sides = []` (C4, D2) has a right
run. -/
private theorem lemmaX_stageAt (g : ℕ) (L : Item d) (w : WWord d) (R : Item d)
    (hw : w.st.unfinished = true)
    (hL : ∀ x, L = .wd x → x.st.unfinished = true)
    (hR : ∀ x, R = .wd x → x.st.unfinished = false) :
    none ∉ stageAt g L w R := by
  rcases w with ⟨rw, st, mk⟩
  rcases st with x | ⟨i, Lf⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  rotate_left 3
  · simp [WSt.unfinished] at hw
  · simp [WSt.unfinished] at hw
  · simp [WSt.unfinished] at hw
  all_goals first | cases Lf | skip
  all_goals cases mk
  all_goals simp only [stageAt]
  all_goals
    simp only [List.mem_append, not_or, List.mem_flatMap, not_exists, not_and, List.mem_map,
      List.mem_singleton, reduceCtorEq, and_false, exists_false, not_false_eq_true, and_true,
      true_and, List.not_mem_nil]
  all_goals repeat' apply And.intro
  all_goals
    intros
    first
      | exact lemmaX_doChain _ _ _ _ _ _ hL hR
      | exact lemmaX_doPair _ _ _ _ _ _ _ _ hL hR (by simp)

end lemmaXHelpers

/-- **W-L Lemma X (closure)**, from W-L Lemma I (`H_lemmaI`, the frozen statement of `lemmaI`):
"Every reachable configuration has exactly one applicable row. Every outcome is a state in the
table or an attachment" — no stage reaches an unlisted case. -/
theorem lemmaX {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : none ∉ step g c' := by
  have hI := H_lemmaI hc hg hr
  unfold step
  split_ifs with hu
  · obtain ⟨pre, L, w, R, suf, hf, hw⟩ := lemmaX_focus hu hI.head hI.last
    simp only [hf, List.mem_map, not_exists, not_and]
    intro o ho heq
    cases o with
    | none =>
      exact lemmaX_stageAt g L w R hw (fun x hx => (hI.nbrL pre L w R suf hf x hx).1)
        (fun x hx => hI.nbrR pre L w R suf hf x hx) ho
    | some _ => simp at heq
  · simp

/-- The same theorem under the name of the round-1 task (`lemmaX_proof`). -/
theorem lemmaX_proof {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : none ∉ step g c' :=
  lemmaX H_lemmaI hc hg hr

end CritFPTAS.SC.Phi.N
