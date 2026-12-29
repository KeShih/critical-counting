import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaN` (W-L Lemma N: the working intervals of a final word) — proved

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:87`, theorem `CritFPTAS.SC.Phi.lemmaN` (v1, sha256 of
`SCPhiNodes.lean` `0598cc6e…d9a8`). Proved here as `N.lemmaN` (node-file convention, design log §12.5.2)
and its alias `N.lemmaN_proof`, both with the verbatim frozen type preceded by one explicit hypothesis
`H_lemmaI` (the frozen statement of `lemmaI` at the node's `d`). `may_assume` used: **`lemmaI` only**
(`lemmaX` and `lemmaT_pot` are not needed).

Source (W-L Lemma N): "The intervals W_j belong to distinct pieces, are pairwise disjoint, and lie in the
final span" (at most one per original piece).

## Proof

An inductive invariant over `Reach` on **every free word** `w` of a reachable configuration
(`lemmaN_WI`):
* (a) the working intervals `wint` are pairwise disjoint, each `I` satisfies `s ≤ I.1 ≤ I.2 ≤ e`, and
  `|wint| ≤ N`, with `1 ≤ N` (`lemmaN_IntOK`);
* (b) a word in state `U1`, `U2` or `CD` has `wint = []` (`lemmaN_clean`);
* (c) a word with `stg = 0` has `wint = []`.

Initial words (`OrigOK`) have `N = 1`, `wint = []`. One stage (`lemmaN_step`) decomposes the
configuration with `lemmaN_focus_spec` (`focus c = some (pre, L, w, R, suf)` gives
`c = pre ++ L :: .wd w :: R :: suf`), so only the window `[L, w, R]` changes. The facts used from
`Inv` (i.e. from `H_lemmaI`) are: the gap rule (`L.hi < s_w`, `e_w < R.lo`), `s_w ≤ e_w`, `StPos w`
(`s_w ≤ i ≤ e_w` for `U2(i,·)`), and `nbrL` (an absorbed left word has `stg = 0`, hence by (c)
`wint = []`). Every branch of `stageAt` is checked (`lemmaN_stage`, through `lemmaN_doChain`,
`lemmaN_doT`, `lemmaN_doPair`, `lemmaN_classify`, `lemmaN_attach`):
* intervals are recorded only at B1 `(s_w, e_w)` on `U1` words and at C1/C3 `(s_w, i)` on `U2(i,·)` words,
  whose `wint` is `[]` by (b); so the stage record has at most one interval, inside `[s_w, e_w]`
  (`lemmaN_ev1`); otherwise it has the word's old intervals (`lemmaN_ev0`);
* runs keep `wint`, `N`, `stg` and only grow the span (`lemmaN_applyRun_part`);
* absorbing a neighbour unites spans and concatenates intervals; the parts' intervals lie in disjoint
  ranges by the gap rule, so disjointness and `|wint| ≤ N` are additive (`lemmaN_IntOK_absorb`,
  `lemmaN_PartOK_absorb`);
* (b) for the outcomes: `CD` and `U2` outcomes of S.M, C0 and S.T come from interval-free records; a
  classification outcome `U1`/`U2` needs `s ≤ 1` retained sides, which excludes C3 and E2 records with
  an interval (their right run either adds a side or joins `R`), and an absorbed right word with
  intervals is `CO`/`CP`, which forces `CO`/`CP` (`lemmaN_newSt`, `lemmaN_Rabs`, `lemmaN_noR`);
* (c): every new word has `stg ≥ 1`.

Finally `reach_exec` specializes the invariant to the leaves of `finals g c`.

All helpers are prefixed `lemmaN_`. Reused: `reach_exec`, `gapRule_append`, `Inv` (`d6phiDefs`);
Mathlib `List.pairwise_append`, `List.pairwise_singleton`, `List.mem_filterMap`, `List.mem_flatMap`,
`List.mem_map`, `List.getElem?_eq_some_iff`, `List.drop_eq_getElem_cons`, `List.take_append_drop`,
`Option.map_eq_some_iff`, `Option.isSome_iff_exists`.
-/

namespace CritFPTAS.SC.Phi.N

section Helpers

variable {d : ℕ}

theorem lemmaN_mem_words {c : List (Item d)} {x : WWord d} : x ∈ words c ↔ Item.wd x ∈ c := by
  unfold words
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | ob a b att => simp at h
    | wd w => simp at h; subst h; exact hit
  · intro h; exact ⟨_, h, rfl⟩

theorem lemmaN_focus_spec {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) : c = pre ++ L :: Item.wd w :: R :: suf := by
  unfold focus at h
  split at h
  · simp at h
  · dsimp only at h
    generalize c.length - 1 - _ = k at h
    rcases k with _ | k'
    · simp at h
    · rcases hw : c[k' + 1]? with _ | ⟨⟨a, b, att⟩ | w'⟩ <;> rw [hw] at h <;> try simp at h
      rcases hR : c[k' + 1 + 1]? with _ | R' <;> rw [hR] at h <;> try simp at h
      rcases hL : c[k']? with _ | L' <;> rw [hL] at h <;> try simp at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨h0, e0⟩ := List.getElem?_eq_some_iff.mp hL
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hw
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hR
      conv_lhs => rw [← List.take_append_drop k' c]
      congr 1
      rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2,
        e0, e1, e2]


/-- Intervals pairwise disjoint, inside `[lo, hi]`, at most `N` of them, `1 ≤ N`. -/
def lemmaN_IntOK (r : Rec d) (lo hi : ℕ) : Prop :=
  r.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
    (∀ I ∈ r.wint, lo ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ hi) ∧ r.wint.length ≤ r.N ∧ 1 ≤ r.N

/-- States that must carry no interval: `U1`, `U2`, `CD`. -/
def lemmaN_clean : WSt d → Bool
  | .U1 _ => true
  | .U2 _ _ => true
  | .CD _ => true
  | _ => false

/-- The word invariant. -/
def lemmaN_WI (w : WWord d) : Prop :=
  lemmaN_IntOK w.toRec w.s w.e ∧ (lemmaN_clean w.st = true → w.wint = []) ∧
    (w.stg = 0 → w.wint = [])

/-- A record inside a stage, with intervals in `[lo, hi]` and span containing `[lo, hi]`. -/
def lemmaN_PartOK (r : Rec d) (lo hi : ℕ) : Prop :=
  lemmaN_IntOK r lo hi ∧ r.s ≤ lo ∧ hi ≤ r.e ∧ 1 ≤ r.stg

theorem lemmaN_IntOK_widen {r : Rec d} {lo hi lo' hi' : ℕ} (h : lemmaN_IntOK r lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : lemmaN_IntOK r lo' hi' := by
  obtain ⟨hp, hin, hlen, hN⟩ := h
  refine ⟨hp, fun I hI => ?_, hlen, hN⟩
  obtain ⟨a, b, c⟩ := hin I hI
  exact ⟨by omega, b, by omega⟩

theorem lemmaN_IntOK_absorb {a b : Rec d} {lo1 hi1 lo2 hi2 : ℕ} (dir : Dir)
    (ha : lemmaN_IntOK a lo1 hi1) (hb : lemmaN_IntOK b lo2 hi2) (hd : hi1 < lo2 ∨ hi2 < lo1) :
    lemmaN_IntOK (a.absorb b dir) (min lo1 lo2) (max hi1 hi2) := by
  obtain ⟨hpa, hina, hlena, hNa⟩ := ha
  obtain ⟨hpb, hinb, hlenb, hNb⟩ := hb
  refine ⟨?_, fun I hI => ?_, ?_, ?_⟩
  · show (a.wint ++ b.wint).Pairwise _
    rw [List.pairwise_append]
    refine ⟨hpa, hpb, fun I hI J hJ => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hina I hI
    obtain ⟨b1, b2, b3⟩ := hinb J hJ
    omega
  · have hI' : I ∈ a.wint ++ b.wint := hI
    rcases List.mem_append.mp hI' with hI' | hI'
    · obtain ⟨a1, a2, a3⟩ := hina I hI'
      exact ⟨by omega, a2, by omega⟩
    · obtain ⟨b1, b2, b3⟩ := hinb I hI'
      exact ⟨by omega, b2, by omega⟩
  · show (a.wint ++ b.wint).length ≤ a.N + b.N
    rw [List.length_append]; omega
  · show 1 ≤ a.N + b.N
    omega

theorem lemmaN_PartOK_absorb {a b : Rec d} {lo hi : ℕ} (dir : Dir) (ha : lemmaN_PartOK a lo hi)
    (hb : lemmaN_IntOK b b.s b.e) (hd : hi < b.s ∨ b.e < lo) :
    lemmaN_PartOK (a.absorb b dir) (min lo b.s) (max hi b.e) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨lemmaN_IntOK_absorb dir h1 hb hd, ?_, ?_, ?_⟩
  · show min a.s b.s ≤ min lo b.s
    omega
  · show max hi b.e ≤ max a.e b.e
    omega
  · show 1 ≤ a.stg + b.stg
    omega

theorem lemmaN_new {r : Rec d} {lo hi : ℕ} {st : WSt d} {mk : Bool} (hr : lemmaN_PartOK r lo hi)
    (hc : lemmaN_clean st = true → r.wint = []) : lemmaN_WI ⟨r, st, mk⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨lemmaN_IntOK_widen h1 h2 h3, hc, fun h => ?_⟩
  exact absurd h (by simp only; omega)

theorem lemmaN_attach {L R : Item d} {r : Rec d} {jL jR : Bool} {win : List (Item d)}
    (h : attachWin L r R jL jR = some win) :
    ∀ x, Item.wd x ∈ win → Item.wd x = L ∨ Item.wd x = R := by
  intro x hx
  unfold attachWin at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp at hx
  · simp only [Option.some.injEq] at h; subst h
    split_ifs at hx <;> simp_all
  · simp only [Option.some.injEq] at h; subst h
    split_ifs at hx <;> simp_all
  · simp at h

theorem lemmaN_newSt {μ : Bool} {s : ℕ} {ord : List (Side d)} {cdj : Option ℕ} {st : WSt d}
    (h : (if (μ && decide (1 ≤ s)) = true then Option.map WSt.CP ord.head?
      else if (!μ && decide (2 ≤ s)) = true then
        (match ord with
          | x :: y :: _ => some (WSt.CO x y)
          | _ => none)
      else if (!μ && decide (s = 1)) = true then
        (match ord.head?, cdj with
          | some x, some j => some (WSt.U3 x j)
          | some x, none => some (WSt.U1 x)
          | none, _ => none)
      else Option.map (fun j => WSt.U2 j FM.M) cdj) = some st)
    (hcl : lemmaN_clean st = true) :
    (μ = false ∧ s = 1 ∧ cdj = none) ∨ (s = 0 ∧ ∃ j, cdj = some j) := by
  split_ifs at h with h1 h2 h3
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [lemmaN_clean] at hcl
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [lemmaN_clean] at hcl
    · simp at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp [lemmaN_clean] at hcl
    · left; exact ⟨h3.1, h3.2, rfl⟩
    · simp at h
  · obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.mp h
    right
    refine ⟨?_, j, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2 h3
    cases μ
    · simp only [Bool.false_eq_true, false_and, not_false_eq_true, true_and] at h1 h2 h3
      omega
    · simp only [true_and] at h1
      omega

theorem lemmaN_ite_none {α : Type*} {c : Prop} [Decidable c] {X : Option α} {v : α} :
    (if c then none else X) = some v ↔ ¬ c ∧ X = some v := by
  by_cases hc : c
  · rw [if_pos hc]; simp [hc]
  · rw [if_neg hc]; simp [hc]

/-- An absorbed right word in a classification whose outcome is `U1`/`U2` is a `CD` word, and the
current record carries no interval. -/
theorem lemmaN_Rabs {xR : WWord d} {r : Rec d} {sides : List (Side d)} {μ' : Bool}
    (hWR : lemmaN_WI xR) (hun : xR.st.unfinished = false)
    (hcond : r.wint = [] ∨ 2 ≤ sides.length ∨ (1 ≤ sides.length ∧ true = true))
    (h : ((μ' || xR.st.isCP) = false ∧ sides.length + xR.st.sides.length = 1 ∧
        xR.st.cdPiv = none) ∨
      (sides.length + xR.st.sides.length = 0 ∧ ∃ j, xR.st.cdPiv = some j)) :
    r.wint = [] ∧ xR.wint = [] := by
  cases hxs : xR.st with
  | U1 x => rw [hxs] at hun; simp [WSt.unfinished] at hun
  | U2 i L => rw [hxs] at hun; simp [WSt.unfinished] at hun
  | U3 x i => rw [hxs] at hun; simp [WSt.unfinished] at hun
  | CO x y => rw [hxs] at h; simp [WSt.sides, WSt.cdPiv] at h
  | CP x => rw [hxs] at h; simp [WSt.sides, WSt.cdPiv, WSt.isCP] at h
  | CD j =>
    rw [hxs] at h
    simp only [WSt.sides, List.length_nil, Nat.add_zero, WSt.cdPiv, reduceCtorEq, and_false,
      Option.some.injEq, exists_eq', and_true, false_or] at h
    refine ⟨?_, hWR.2.1 (by rw [hxs]; rfl)⟩
    rcases hcond with h' | h' | h'
    · exact h'
    · omega
    · omega

/-- No absorbed right word: an outcome `U1`/`U2` has one retained side, so the current record
carries no interval. -/
theorem lemmaN_noR {r : Rec d} {sides : List (Side d)} {μ : Bool}
    (hcond : r.wint = [] ∨ 2 ≤ sides.length ∨ (1 ≤ sides.length ∧ false = true))
    (h : (μ = false ∧ sides.length = 1 ∧ (none : Option ℕ) = none) ∨
      (sides.length = 0 ∧ ∃ j, (none : Option ℕ) = some j)) : r.wint = [] := by
  rcases h with ⟨-, h1, -⟩ | ⟨-, j, hj⟩
  · rcases hcond with h' | h' | h'
    · exact h'
    · omega
    · simp at h'
  · simp at hj

theorem lemmaN_classify {L R : Item d} {w : WWord d} {r : Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool}
    (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0) (hR : ∀ x, R = .wd x → lemmaN_WI x)
    (hr : lemmaN_PartOK r w.s w.e)
    (hcond : r.wint = [] ∨ 2 ≤ sides.length ∨ (1 ≤ sides.length ∧ jR = true))
    {win : List (Item d)} (hwin : classify L r mk sides jL jR R = some win) :
    ∀ x, Item.wd x ∈ win → lemmaN_WI x := by
  rcases L with ⟨aL, bL, attL⟩ | xL <;> rcases R with ⟨aR, bR, attR⟩ | xR <;> cases jL <;> cases jR
  all_goals simp only [classify, Option.any_some, Option.any_none, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bool.or_true, List.length_nil, Nat.add_zero, Option.bind_none,
    Option.bind_some, List.nil_append, List.append_nil] at hwin
  all_goals try (rw [lemmaN_ite_none] at hwin; obtain ⟨hg, hwin⟩ := hwin)
  all_goals try exact fun x hx =>
    (lemmaN_attach hwin x hx).elim (fun h => (hL x h.symm).1) (fun h => hR x h.symm)
  all_goals obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hwin
  all_goals have hnew := lemmaN_newSt hst
  all_goals simp only [Item.hi, Item.lo] at hLw hwR
  all_goals intro x hx
  all_goals simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    Item.wd.injEq, reduceCtorEq, false_or, or_assoc] at hx
  case ob.ob.false.false =>
    subst hx
    exact lemmaN_new hr (fun hcl => lemmaN_noR hcond (hnew hcl))
  case ob.wd.false.false =>
    rcases hx with rfl | rfl
    · exact lemmaN_new hr (fun hcl => lemmaN_noR hcond (hnew hcl))
    · exact hR _ rfl
  case ob.wd.false.true =>
    subst hx
    have hWR := hR xR rfl
    have hP := lemmaN_PartOK_absorb Dir.R hr hWR.1 (Or.inl hwR)
    refine lemmaN_new hP (fun hcl => ?_)
    obtain ⟨h1, h2⟩ := lemmaN_Rabs hWR (by simpa using hg) hcond (hnew hcl)
    show r.wint ++ xR.wint = []
    rw [h1, h2]; rfl
  case wd.ob.false.false =>
    rcases hx with rfl | rfl
    · exact (hL _ rfl).1
    · exact lemmaN_new hr (fun hcl => lemmaN_noR hcond (hnew hcl))
  case wd.ob.true.false =>
    subst hx
    obtain ⟨hWL, hsL⟩ := hL xL rfl
    have hP := lemmaN_PartOK_absorb Dir.L hr hWL.1 (Or.inr hLw)
    refine lemmaN_new hP (fun hcl => ?_)
    show r.wint ++ xL.wint = []
    rw [lemmaN_noR hcond (hnew hcl), hWL.2.2 hsL]; rfl
  case wd.wd.false.false =>
    rcases hx with rfl | rfl | rfl
    · exact (hL _ rfl).1
    · exact lemmaN_new hr (fun hcl => lemmaN_noR hcond (hnew hcl))
    · exact hR _ rfl
  case wd.wd.false.true =>
    rcases hx with rfl | rfl
    · exact (hL _ rfl).1
    have hWR := hR xR rfl
    have hP := lemmaN_PartOK_absorb Dir.R hr hWR.1 (Or.inl hwR)
    refine lemmaN_new hP (fun hcl => ?_)
    obtain ⟨h1, h2⟩ := lemmaN_Rabs hWR (by simpa using hg) hcond (hnew hcl)
    show r.wint ++ xR.wint = []
    rw [h1, h2]; rfl
  case wd.wd.true.false =>
    rcases hx with rfl | rfl
    · obtain ⟨hWL, hsL⟩ := hL xL rfl
      have hP := lemmaN_PartOK_absorb Dir.L hr hWL.1 (Or.inr hLw)
      refine lemmaN_new hP (fun hcl => ?_)
      show r.wint ++ xL.wint = []
      rw [lemmaN_noR hcond (hnew hcl), hWL.2.2 hsL]; rfl
    · exact hR _ rfl
  case wd.wd.true.true =>
    subst hx
    obtain ⟨hWL, hsL⟩ := hL xL rfl
    have hWR := hR xR rfl
    have hP1 := lemmaN_PartOK_absorb Dir.R hr hWR.1 (Or.inl hwR)
    have hP2 := lemmaN_PartOK_absorb Dir.L hP1 hWL.1 (Or.inr (by omega))
    refine lemmaN_new hP2 (fun hcl => ?_)
    obtain ⟨h1, h2⟩ := lemmaN_Rabs hWR (by simp at hg; exact hg.2) hcond (hnew hcl)
    show (r.wint ++ xR.wint) ++ xL.wint = []
    rw [h1, h2, hWL.2.2 hsL]; rfl

/-! ### Runs -/

theorem lemmaN_IntOK_congr {r r' : Rec d} {lo hi : ℕ} (hw : r'.wint = r.wint) (hN : r'.N = r.N)
    (h : lemmaN_IntOK r lo hi) : lemmaN_IntOK r' lo hi := by
  unfold lemmaN_IntOK at h ⊢
  rw [hw, hN]; exact h

theorem lemmaN_PartOK_congr {r r' : Rec d} {lo hi : ℕ} (hw : r'.wint = r.wint) (hN : r'.N = r.N)
    (hs : r'.s ≤ r.s) (he : r.e ≤ r'.e) (hstg : r'.stg = r.stg) (h : lemmaN_PartOK r lo hi) :
    lemmaN_PartOK r' lo hi := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨lemmaN_IntOK_congr hw hN h1, by omega, by omega, by omega⟩

theorem lemmaN_applyRun_wint (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).1.wint = r.wint := by
  cases o <;> rfl

theorem lemmaN_applyRun_part {r : Rec d} {lo hi : ℕ} (dir : Dir) (sides : List (Side d))
    (o : ROut d) (h : lemmaN_PartOK r lo hi) : lemmaN_PartOK (applyRun dir r sides o).1 lo hi := by
  cases o with
  | none => exact h
  | succ a x =>
    show lemmaN_PartOK (succRec dir r a x) lo hi
    refine lemmaN_PartOK_congr (r := r) rfl rfl ?_ ?_ rfl h <;> cases dir <;>
      simp [succRec]
  | exh a => exact lemmaN_PartOK_congr rfl rfl le_rfl le_rfl rfl h

theorem lemmaN_applyRun_sides (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    sides.length ≤ (applyRun dir r sides o).2.1.length := by
  cases o <;> simp [applyRun]

theorem lemmaN_applyRun_succ (dir : Dir) (r : Rec d) (sides : List (Side d)) (a : ℕ) (x : Side d) :
    (applyRun dir r sides (.succ a x)).2.1.length = sides.length + 1 := by
  simp [applyRun]

theorem lemmaN_applyRun_exh (dir : Dir) (r : Rec d) (sides : List (Side d)) (a : ℕ) :
    (applyRun dir r sides (.exh a)).2.1 = sides ∧ (applyRun dir r sides (.exh a)).2.2 = true :=
  ⟨rfl, rfl⟩

theorem lemmaN_runOut {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    (∃ a x, o = .succ a x) ∨ ∃ a, o = .exh a := by
  unfold runOut at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨a, -, ℓ, -, rfl⟩ | rfl
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp at h

/-! ### Outputs of a stage -/

/-- Every word of every successful branch satisfies the invariant. -/
def lemmaN_OutOK (os : List (Option (List (Item d)))) : Prop :=
  ∀ o ∈ os, ∀ win, o = some win → ∀ x, Item.wd x ∈ win → lemmaN_WI x

theorem lemmaN_OutOK_append {a b : List (Option (List (Item d)))} (ha : lemmaN_OutOK a)
    (hb : lemmaN_OutOK b) : lemmaN_OutOK (a ++ b) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact ha o h
  · exact hb o h

theorem lemmaN_OutOK_flatMap {α : Type*} {l : List α} {f : α → List (Option (List (Item d)))}
    (h : ∀ y ∈ l, lemmaN_OutOK (f y)) : lemmaN_OutOK (l.flatMap f) := by
  intro o ho
  obtain ⟨y, hy, ho⟩ := List.mem_flatMap.mp ho
  exact h y hy o ho

theorem lemmaN_OutOK_map {α : Type*} {l : List α} {f : α → Option (List (Item d))}
    (h : ∀ y ∈ l, lemmaN_OutOK [f y]) : lemmaN_OutOK (l.map f) := by
  intro o ho
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
  exact h y hy _ List.mem_cons_self

theorem lemmaN_OutOK_single {o : Option (List (Item d))}
    (h : ∀ win, o = some win → ∀ x, Item.wd x ∈ win → lemmaN_WI x) : lemmaN_OutOK [o] := by
  intro o' ho'
  rw [List.mem_singleton.mp ho']
  exact h

theorem lemmaN_OutOK_nil : lemmaN_OutOK ([] : List (Option (List (Item d)))) := by
  intro o ho; simp at ho

theorem lemmaN_OutOK_none : lemmaN_OutOK ([none] : List (Option (List (Item d)))) := by
  intro o ho win hwin
  rw [List.mem_singleton.mp ho] at hwin
  simp at hwin

theorem lemmaN_new_nc {r : Rec d} {lo hi : ℕ} {st : WSt d} {mk : Bool} (hr : lemmaN_PartOK r lo hi)
    (hst : lemmaN_clean st = false) : lemmaN_WI ⟨r, st, mk⟩ :=
  lemmaN_new hr (fun hcl => by rw [hst] at hcl; exact absurd hcl Bool.false_ne_true)

/-- The stage record without a new interval. -/
theorem lemmaN_ev0 {w : WWord d} (hw : lemmaN_WI w) {r : Rec d} (hs : r.s = w.s) (he : r.e = w.e)
    (hN : r.N = w.N) (hstg : r.stg = w.stg + 1) (hwi : r.wint = w.wint ++ []) :
    lemmaN_PartOK r w.s w.e := by
  refine ⟨lemmaN_IntOK_congr (r := w.toRec) (by rw [hwi, List.append_nil]) hN hw.1, by omega,
    by omega, by omega⟩

/-- The stage record recording the working interval `[s_w, X]` (rows B1, C1, C3). -/
theorem lemmaN_ev1 {w : WWord d} (hw : lemmaN_WI w) (h0 : w.wint = []) {X : ℕ} (hX1 : w.s ≤ X)
    (hX2 : X ≤ w.e) {r : Rec d} (hs : r.s = w.s) (he : r.e = w.e) (hN : r.N = w.N)
    (hstg : r.stg = w.stg + 1) (hwi : r.wint = w.wint ++ [(w.s, X)]) :
    lemmaN_PartOK r w.s w.e := by
  rw [h0, List.nil_append] at hwi
  have hN1 : 1 ≤ w.N := hw.1.2.2.2
  refine ⟨⟨?_, fun I hI => ?_, ?_, by omega⟩, by omega, by omega, by omega⟩
  · rw [hwi]; exact List.pairwise_singleton _ _
  · rw [hwi, List.mem_singleton] at hI
    subst hI
    exact ⟨le_rfl, hX1, hX2⟩
  · rw [hwi, List.length_singleton]; omega

/-- A window `[L, y, R]`. -/
theorem lemmaN_fin {L R : Item d} {y : WWord d} (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0)
    (hR : ∀ x, R = .wd x → lemmaN_WI x) (hy : lemmaN_WI y) :
    lemmaN_OutOK [some [L, Item.wd y, R]] := by
  refine lemmaN_OutOK_single fun win hwin x hx => ?_
  simp only [Option.some.injEq] at hwin
  subst hwin
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with h | h | h
  · exact (hL x h.symm).1
  · simp only [Item.wd.injEq] at h; subst h; exact hy
  · exact hR x h.symm

section Stage

variable {g : ℕ} {L R : Item d} {w : WWord d}

theorem lemmaN_doPair (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0) (hR : ∀ x, R = .wd x → lemmaN_WI x)
    {r : Rec d} {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} (hr : lemmaN_PartOK r w.s w.e)
    (hcond : r.wint = [] ∨ (1 ≤ sides.length ∧ rr.isSome = true)) :
    lemmaN_OutOK (doPair g L w R r sides rl rr) := by
  intro o ho win hwin
  subst hwin
  unfold doPair at ho
  simp only [List.mem_flatMap, List.mem_map] at ho
  obtain ⟨oL, hoL, oR, hoR, heq⟩ := ho
  refine lemmaN_classify hLw hww hwR hL hR
    (lemmaN_applyRun_part _ _ _ (lemmaN_applyRun_part _ _ _ hr)) ?_ heq
  rcases hcond with h0 | ⟨h1, h2⟩
  · left
    rw [lemmaN_applyRun_wint, lemmaN_applyRun_wint, h0]
  · right
    obtain ⟨⟨p, b⟩, rfl⟩ := Option.isSome_iff_exists.mp h2
    have hs1 := lemmaN_applyRun_sides Dir.L r sides oL
    rcases lemmaN_runOut hoR with ⟨a, x, rfl⟩ | ⟨a, rfl⟩
    · left
      rw [lemmaN_applyRun_succ]
      omega
    · right
      rw [(lemmaN_applyRun_exh _ _ _ _).1, (lemmaN_applyRun_exh _ _ _ _).2]
      exact ⟨by omega, rfl⟩

theorem lemmaN_doT (hLw : L.hi < w.s) (hwR : w.e < R.lo)
    (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0) (hR : ∀ x, R = .wd x → lemmaN_WI x)
    {r : Rec d} {p : ℕ} (hr : lemmaN_PartOK r w.s w.e) (hr0 : r.wint = []) :
    lemmaN_OutOK (doT g L w R r p) := by
  unfold doT
  refine lemmaN_OutOK_append ?_ ?_
  · split_ifs with hgap
    · refine lemmaN_OutOK_single fun win hwin x hx => ?_
      rcases R with ⟨a', b', att'⟩ | xR
      · simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq] at hx
        exact (hL x hx.symm).1
      · simp only [Item.lo] at hwR
        have hWR := hR xR rfl
        have hP := lemmaN_PartOK_absorb Dir.R
          (lemmaN_PartOK_congr (r := r) (r' := { r with hist := r.hist ++ [Ev.sTp] }) rfl rfl
            le_rfl le_rfl rfl hr) hWR.1 (Or.inl hwR)
        simp only at hwin
        cases hxs : xR.st with
        | U1 _ => rw [hxs] at hwin; simp at hwin
        | U2 _ _ => rw [hxs] at hwin; simp at hwin
        | U3 _ _ => rw [hxs] at hwin; simp at hwin
        | CO y z =>
          rw [hxs] at hwin
          simp only [Option.some.injEq] at hwin
          subst hwin
          simp only [List.mem_cons, List.mem_nil_iff, or_false, Item.wd.injEq] at hx
          rcases hx with h | rfl
          · exact (hL x h.symm).1
          · exact lemmaN_new_nc hP rfl
        | CP y =>
          rw [hxs] at hwin
          simp only [Option.some.injEq] at hwin
          subst hwin
          simp only [List.mem_cons, List.mem_nil_iff, or_false, Item.wd.injEq] at hx
          rcases hx with h | rfl
          · exact (hL x h.symm).1
          · exact lemmaN_new_nc hP rfl
        | CD j =>
          rw [hxs] at hwin
          simp only [Option.some.injEq] at hwin
          subst hwin
          simp only [List.mem_cons, List.mem_nil_iff, or_false, Item.wd.injEq] at hx
          rcases hx with h | rfl
          · exact (hL x h.symm).1
          · refine lemmaN_new hP fun _ => ?_
            show r.wint ++ xR.wint = []
            rw [hr0, hWR.2.1 (by rw [hxs]; rfl)]; rfl
    · exact lemmaN_OutOK_nil
  · split_ifs with hgap
    · refine lemmaN_OutOK_single fun win hwin x hx => ?_
      rcases L with ⟨a, b, att⟩ | xL
      · simp only [Option.some.injEq] at hwin
        subst hwin
        simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or] at hx
        exact hR x hx.symm
      · simp only [Item.hi] at hLw
        obtain ⟨hWL, hsL⟩ := hL xL rfl
        have hP := lemmaN_PartOK_absorb Dir.L
          (lemmaN_PartOK_congr (r := r) (r' := { r with hist := r.hist ++ [Ev.sTm] }) rfl rfl
            le_rfl le_rfl rfl hr) hWL.1 (Or.inr hLw)
        simp only at hwin
        split_ifs at hwin with hun
        · simp only [Option.some.injEq] at hwin
          subst hwin
          simp only [List.mem_cons, List.mem_nil_iff, or_false, Item.wd.injEq] at hx
          rcases hx with rfl | h
          · refine lemmaN_new hP fun _ => ?_
            show r.wint ++ xL.wint = []
            rw [hr0, hWL.2.2 hsL]; rfl
          · exact hR x h.symm
    · exact lemmaN_OutOK_nil

theorem lemmaN_doChain (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0) (hR : ∀ x, R = .wd x → lemmaN_WI x)
    {r : Rec d} {p : ℕ} (hr : lemmaN_PartOK r w.s w.e) (hr0 : r.wint = []) :
    lemmaN_OutOK (doChain g L w R r p) := by
  unfold doChain
  refine lemmaN_OutOK_append (lemmaN_OutOK_append ?_ ?_) (lemmaN_doT hLw hwR hL hR hr hr0)
  · exact lemmaN_fin hL hR (lemmaN_new (lemmaN_PartOK_congr (r := r) rfl rfl le_rfl le_rfl rfl hr)
      (fun _ => hr0))
  · refine lemmaN_OutOK_flatMap fun y _ => ?_
    obtain ⟨sl, bk, fw⟩ := y
    have hr' := lemmaN_PartOK_congr (r := r) (r' := { r with hist := r.hist ++ [Ev.sD sl bk fw] })
      rfl rfl le_rfl le_rfl rfl hr
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · exact lemmaN_doPair hLw hww hwR hL hR hr' (Or.inl hr0)
    · dsimp only
      split_ifs
      · exact lemmaN_doPair hLw hww hwR hL hR hr' (Or.inl hr0)
      · exact lemmaN_doPair hLw hww hwR hL hR hr' (Or.inl hr0)
    · exact lemmaN_fin hL hR (lemmaN_new_nc hr' rfl)

theorem lemmaN_stage (hLw : L.hi < w.s) (hww : w.s ≤ w.e) (hwR : w.e < R.lo)
    (hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0) (hR : ∀ x, R = .wd x → lemmaN_WI x)
    (hw : lemmaN_WI w) (hpos : w.StPos) : lemmaN_OutOK (stageAt g L w R) := by
  obtain ⟨wr, wst, wmk⟩ := w
  cases wmk <;> cases wst <;> simp only [stageAt]
  case false.U1 x =>
    have h0 : wr.wint = [] := hw.2.1 rfl
    refine lemmaN_OutOK_append (lemmaN_OutOK_append (lemmaN_OutOK_append ?_ ?_) ?_) ?_
    · exact lemmaN_doChain hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (by simp [h0])
    · exact lemmaN_OutOK_map fun y _ =>
        lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev1 hw h0 hww le_rfl rfl rfl rfl rfl rfl) rfl)
    · exact lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inl (by simp [h0]))
    · exact lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inl (by simp [h0]))
  case true.U1 x => exact lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev0 hw rfl rfl rfl rfl rfl) rfl)
  case true.U3 x i => exact lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev0 hw rfl rfl rfl rfl rfl) rfl)
  case false.U2 i Lf =>
    have h0 : wr.wint = [] := hw.2.1 rfl
    have hi : wr.s ≤ i ∧ i ≤ wr.e := hpos
    cases Lf <;> dsimp only
    · refine lemmaN_OutOK_append (lemmaN_OutOK_append (lemmaN_OutOK_append ?_ lemmaN_OutOK_nil) ?_) ?_
      · exact lemmaN_doChain hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (by simp [h0])
      · exact lemmaN_OutOK_flatMap fun y _ => lemmaN_doPair hLw hww hwR hL hR
          (lemmaN_ev1 hw h0 hi.1 hi.2 rfl rfl rfl rfl rfl) (Or.inr ⟨by simp, rfl⟩)
      · exact lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl)
          (Or.inl (by simp [h0]))
    · refine lemmaN_OutOK_append (lemmaN_OutOK_append (lemmaN_OutOK_append ?_
        (lemmaN_OutOK_append ?_ ?_)) ?_) ?_
      · exact lemmaN_fin hL hR (lemmaN_new (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (fun _ => by simp [h0]))
      · exact lemmaN_OutOK_flatMap fun ℓ _ => lemmaN_OutOK_map fun y _ =>
          lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev1 hw h0 hi.1 hi.2 rfl rfl rfl rfl rfl) rfl)
      · exact lemmaN_OutOK_flatMap fun ℓ _ => lemmaN_doPair hLw hww hwR hL hR
          (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inl (by simp [h0]))
      · exact lemmaN_OutOK_flatMap fun y _ => lemmaN_doPair hLw hww hwR hL hR
          (lemmaN_ev1 hw h0 hi.1 hi.2 rfl rfl rfl rfl rfl) (Or.inr ⟨by simp, rfl⟩)
      · exact lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl)
          (Or.inl (by simp [h0]))
  case true.U2 i Lf =>
    have h0 : wr.wint = [] := hw.2.1 rfl
    cases Lf <;> dsimp only
    · exact lemmaN_OutOK_append lemmaN_OutOK_nil (lemmaN_doPair hLw hww hwR hL hR
        (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inl (by simp [h0])))
    · exact lemmaN_OutOK_append
        (lemmaN_OutOK_map fun ℓ _ =>
          lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev0 hw rfl rfl rfl rfl rfl) rfl))
        (lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inl (by simp [h0])))
  case false.U3 x i =>
    exact lemmaN_OutOK_append
      (lemmaN_OutOK_map fun ℓ _ =>
        lemmaN_fin hL hR (lemmaN_new_nc (lemmaN_ev0 hw rfl rfl rfl rfl rfl) rfl))
      (lemmaN_doPair hLw hww hwR hL hR (lemmaN_ev0 hw rfl rfl rfl rfl rfl) (Or.inr ⟨by simp, rfl⟩))
  all_goals exact lemmaN_OutOK_none

end Stage

/-! ### Initial configurations, one step, reachability -/

theorem lemmaN_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ w ∈ words c, lemmaN_WI w := by
  intro w hw
  obtain ⟨-, -, -, hall⟩ := hc
  have hO : OrigOK c₁ w := hall _ (lemmaN_mem_words.mp hw)
  obtain ⟨hN, -, -, -, -, -, -, -, -, -, -, hwint, -⟩ := hO
  have hwint' : w.toRec.wint = [] := hwint
  refine ⟨⟨?_, fun I hI => ?_, ?_, ?_⟩, fun _ => hwint, fun _ => hwint⟩
  · rw [hwint']; exact List.Pairwise.nil
  · rw [hwint'] at hI; simp at hI
  · rw [hwint']; simp
  · show 1 ≤ w.N
    omega

theorem lemmaN_step {g : ℕ} {c c'' : List (Item d)} (hI : Inv g c)
    (hW : ∀ w ∈ words c, lemmaN_WI w) (hs : some c'' ∈ step g c) :
    ∀ w ∈ words c'', lemmaN_WI w := by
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
      have hc := lemmaN_focus_spec hf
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
      have hL : ∀ x, L = .wd x → lemmaN_WI x ∧ x.stg = 0 := fun x hx =>
        ⟨hW x (lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inl hx.symm)))),
          (hI.nbrL pre L w R suf hf x hx).2⟩
      have hR : ∀ x, R = .wd x → lemmaN_WI x := fun x hx =>
        hW x (lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl hx.symm))))))
      have hwm : w ∈ words c := lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
      have hw : lemmaN_WI w := hW w hwm
      have hpos : w.StPos := (hI.pos w hwm).2
      intro x hx
      rw [lemmaN_mem_words] at hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hW x (lemmaN_mem_words.mpr (hmem _ (Or.inl hx)))
      · exact lemmaN_stage hLw hww hwR hL hR hw hpos _ ho win rfl x hx
      · exact hW x (lemmaN_mem_words.mpr (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
  · simp at hs

theorem lemmaN_reach
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g) (hr : Reach g c c') :
    ∀ w ∈ words c', lemmaN_WI w := by
  induction hr with
  | refl => exact lemmaN_init hc
  | tail hr' hs ih => exact lemmaN_step (H_lemmaI hc hg hr') ih hs

end Helpers

/-- **W-L Lemma N (the structural claim behind the description count)**: "The intervals W_j belong
to distinct pieces, are pairwise disjoint, and lie in the final span" (at most one per original
piece). The count `C^{k}·A^{2k}·binom(l+4k,4k)·Π_j (d·|W_j|+1)` is the elementary consequence used
by (W3) in SC-WORDS. **Proved** from the frozen statement of `lemmaI` (hypothesis `H_lemmaI`). -/
theorem lemmaN {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, w.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ w.wint, w.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ w.e) ∧ w.wint.length ≤ w.N := by
  intro w hw
  obtain ⟨⟨h1, h2, h3, -⟩, -, -⟩ :=
    lemmaN_reach H_lemmaI hc hg (reach_exec _ c f Reach.refl hf) w hw
  exact ⟨h1, h2, h3⟩

/-- Alias of `lemmaN` under the name requested by the round-1 task (`lemmaN_proof`); same type. -/
theorem lemmaN_proof {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, w.wint.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) ∧
      (∀ I ∈ w.wint, w.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ w.e) ∧ w.wint.length ≤ w.N :=
  lemmaN H_lemmaI hc hg hf

end CritFPTAS.SC.Phi.N
