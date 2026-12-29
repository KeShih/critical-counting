import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaI` (W-L Lemma I, positional invariants) — **proved**

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:46` (sha256 `0598cc6e…d9a8`), theorem
`CritFPTAS.SC.Phi.lemmaI` (v1). Proved here as `CritFPTAS.SC.Phi.N.lemmaI` with the verbatim type, and
under the task's name `N.lemmaI_proof` (alias). `may_assume`: none. Imports `CritFPTAS.d6phiDefs` only.

Source (W-L Lemma I): "Along every branch: (I1) The gap rule holds. (I2) The left neighbour of the
current word is an untouched original word or an obstacle. The right neighbour is completed or an
obstacle. … (I4) Each state satisfies its precondition", in positional form (`Inv`).

## Proof

`Inv` is strengthened to the inductive invariant `lemmaI_J` over `Reach`:
* the gap rule, `lo ≤ hi` for every item, obstacles at both ends;
* every word has `1 ≤ s` and its state positions in its span (`lemmaI_SP`, equivalent to
  `WWord.StPos` by `lemmaI_stPos_iff`);
* the **frontier**: `c.Pairwise lemmaI_FrR`, i.e. no unfinished item lies to the right of a *touched*
  word (a word that is not `unfinished ∧ stg = 0`).

`lemmaI_J_init` (from `InitOK`; `1 ≤ s` from the head obstacle and `gapRule_tail`),
`lemmaI_J_step` (preservation) and `lemmaI_J_inv` (`J → Inv`: `nbrL` from the frontier, `nbrR` from
`lemmaI_focus_spec`) give the node. Preservation:
* `lemmaI_focus_spec`: `focus c = some (pre, L, w, R, suf)` gives `c = pre ++ L :: .wd w :: R :: suf`,
  `w` unfinished, nothing in `R :: suf` unfinished (`List.findIdx?` on `c.reverse`);
  `lemmaI_step_shape`: a stage replaces `[L, w, R]` by a window `win` from `stageAt g L w R`.
* Every window satisfies `lemmaI_WinOK` (gap rule inside, `lo ≤ hi`, first item starting at `L.lo`
  and an obstacle if `L` is, last item ending at `R.hi` and an obstacle if `R` is, positions, frontier):
  `lemmaI_stage` (rows A–E) ⇐ `lemmaI_doChain` (S.M, S.D with `lemmaI_sd_nodup`, S.T `lemmaI_doT`) ⇐
  `lemmaI_doPair` (`lemmaI_runL`, `lemmaI_runR`: a success after `a + 1 + g ≤ b + n` continuations keeps
  the gap ≥ g, retained pivots are pairwise distinct and inside the new span) ⇐ `lemmaI_classify`
  (16-way case split through the definitionally equal restatement `lemmaI_classify'`, `lemmaI_nst`
  for the new state, `lemmaI_attach` for (K0)); the window shapes are `lemmaI_win3/2l/2r/1`.
* `lemmaI_gap_append`: the gap rule on `l₁ ++ l₂` is the rule on each part plus the seam.

The frozen hypothesis `hg : 2 ≤ g` is not used (the invariant holds for every `g`).

## Reuse

`d6phiDefs`: `gapRule_tail`. Core/Mathlib: `List.findIdx?_eq_some_iff_getElem`,
`List.getElem?_reverse`, `List.getElem?_eq_some_iff`, `List.take_append_drop`,
`List.drop_eq_getElem_cons`, `List.mem_iff_getElem?`, `List.getElem?_drop`, `List.pairwise_append`,
`List.pairwise_cons`, `List.pairwise_of_forall_mem_list`, `List.pairwise_singleton`,
`List.nodup_append`, `List.nodup_reverse`, `List.mem_sublists`, `List.Sublist.nodup`,
`List.nodup_finRange`, `List.head?_append`, `List.getLast?_append`, `List.getLast?_cons_cons`,
`List.mem_filterMap`, `List.mem_flatMap`, `List.mem_range'`, `Option.map_eq_some_iff`.
-/

namespace CritFPTAS.SC.Phi.N

-- style linters only (the case analyses use uniform `first | …` closers)
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {d : ℕ}

/-! ## 1. Auxiliary predicates -/

/-- A touched item: a word that is not an untouched original (unfinished with no stage). -/
def lemmaI_Tch : Item d → Prop
  | .wd x => ¬ (x.st.unfinished = true ∧ x.stg = 0)
  | .ob .. => False

/-- The frontier relation: nothing unfinished to the right of a touched word. -/
def lemmaI_FrR (a b : Item d) : Prop := lemmaI_Tch a → b.isUnf = false

/-- State positions with explicit bounds. -/
def lemmaI_SP (s e : ℕ) : WSt d → Prop
  | .U1 x => s ≤ x.piv ∧ x.piv ≤ e
  | .U2 i _ => s ≤ i ∧ i ≤ e
  | .U3 x i => s ≤ x.piv ∧ x.piv < i ∧ i ≤ e
  | .CO x y => x ≠ y ∧ s ≤ x.piv ∧ x.piv ≤ e ∧ s ≤ y.piv ∧ y.piv ≤ e
  | .CP x => s ≤ x.piv ∧ x.piv ≤ e
  | .CD i => s ≤ i ∧ i ≤ e

/-- Positional facts of an item (a word: `1 ≤ s` and its state positions in its span). -/
def lemmaI_PosI : Item d → Prop
  | .wd x => 1 ≤ x.s ∧ lemmaI_SP x.s x.e x.st
  | .ob .. => True

/-- Obstacle test. -/
def lemmaI_isOb : Item d → Bool
  | .ob .. => true
  | .wd _ => false

theorem lemmaI_stPos_iff (w : WWord d) : w.StPos ↔ lemmaI_SP w.s w.e w.st := by
  rcases w with ⟨r, st, mk⟩
  cases st <;> exact Iff.rfl

theorem lemmaI_SP_mono {s e s' e' : ℕ} {st : WSt d} (h : lemmaI_SP s e st) (h1 : s' ≤ s)
    (h2 : e ≤ e') : lemmaI_SP s' e' st := by
  cases st with
  | CO x y => simp only [lemmaI_SP] at h ⊢; exact ⟨h.1, by omega, by omega, by omega, by omega⟩
  | _ => simp only [lemmaI_SP] at h ⊢; omega

/-- The inductive invariant. -/
structure lemmaI_J (g : ℕ) (c : List (Item d)) : Prop where
  gap : GapRule g c
  lohi : ∀ it ∈ c, it.lo ≤ it.hi
  head : ∃ a b att, c.head? = some (Item.ob a b att)
  last : ∃ a b att, c.getLast? = some (Item.ob a b att)
  pos : ∀ it ∈ c, lemmaI_PosI it
  fr : c.Pairwise lemmaI_FrR

/-- The facts about a window replacing `[L, w, R]`. -/
structure lemmaI_WinOK (g : ℕ) (L R : Item d) (win : List (Item d)) : Prop where
  gap : GapRule g win
  lohi : ∀ it ∈ win, it.lo ≤ it.hi
  hd : ∃ h, win.head? = some h ∧ h.lo = L.lo ∧ (lemmaI_isOb L = true → lemmaI_isOb h = true)
  tl : ∃ h, win.getLast? = some h ∧ h.hi = R.hi ∧ (lemmaI_isOb R = true → lemmaI_isOb h = true)
  pos : ∀ it ∈ win, lemmaI_PosI it
  fr : win.Pairwise lemmaI_FrR

/-- The context of a stage at the focus `L, w, R`. -/
structure lemmaI_Ctx (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : Prop where
  gL : L.hi + g < w.s
  gR : w.e + g < R.lo
  lhL : L.lo ≤ L.hi
  lhR : R.lo ≤ R.hi
  s1 : 1 ≤ w.s
  se : w.s ≤ w.e
  pw : lemmaI_SP w.s w.e w.st
  pL : lemmaI_PosI L
  pR : lemmaI_PosI R
  tL : ¬ lemmaI_Tch L
  uR : R.isUnf = false

/-! ## 2. Windows of each shape -/

theorem lemmaI_win3 {g : ℕ} {L X R : Item d} (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi)
    (hX : X.lo ≤ X.hi) (h1 : L.hi + g < X.lo) (h2 : X.hi + g < R.lo) (pL : lemmaI_PosI L)
    (pX : lemmaI_PosI X) (pR : lemmaI_PosI R) (tL : ¬ lemmaI_Tch L) (uR : R.isUnf = false) :
    lemmaI_WinOK g L R [L, X, R] where
  gap := by simp only [GapRule]; exact ⟨h1, h2, trivial⟩
  lohi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl | rfl) <;> assumption
  hd := ⟨L, rfl, rfl, id⟩
  tl := ⟨R, rfl, rfl, id⟩
  pos := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl | rfl) <;> assumption
  fr := by
    simp [lemmaI_FrR, tL, uR]

theorem lemmaI_win2l {g : ℕ} {L X R : Item d} (hL : L.lo ≤ L.hi) (hX : X.lo ≤ X.hi)
    (h1 : L.hi + g < X.lo) (h2 : X.hi = R.hi) (o2 : lemmaI_isOb R = true → lemmaI_isOb X = true)
    (pL : lemmaI_PosI L) (pX : lemmaI_PosI X) (tL : ¬ lemmaI_Tch L) :
    lemmaI_WinOK g L R [L, X] where
  gap := by simp only [GapRule]; exact ⟨h1, trivial⟩
  lohi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl) <;> assumption
  hd := ⟨L, rfl, rfl, id⟩
  tl := ⟨X, rfl, h2, o2⟩
  pos := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl) <;> assumption
  fr := by
    simp [lemmaI_FrR, tL]

theorem lemmaI_win2r {g : ℕ} {L X R : Item d} (hR : R.lo ≤ R.hi) (hX : X.lo ≤ X.hi)
    (h1 : X.lo = L.lo) (o1 : lemmaI_isOb L = true → lemmaI_isOb X = true) (h2 : X.hi + g < R.lo)
    (pX : lemmaI_PosI X) (pR : lemmaI_PosI R) (uR : R.isUnf = false) :
    lemmaI_WinOK g L R [X, R] where
  gap := by simp only [GapRule]; exact ⟨h2, trivial⟩
  lohi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl) <;> assumption
  hd := ⟨X, rfl, h1, o1⟩
  tl := ⟨R, rfl, rfl, id⟩
  pos := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it (rfl | rfl) <;> assumption
  fr := by
    simp [lemmaI_FrR, uR]

theorem lemmaI_win1 {g : ℕ} {L X R : Item d} (hX : X.lo ≤ X.hi) (h1 : X.lo = L.lo)
    (h2 : X.hi = R.hi) (o1 : lemmaI_isOb L = true → lemmaI_isOb X = true)
    (o2 : lemmaI_isOb R = true → lemmaI_isOb X = true) (pX : lemmaI_PosI X) :
    lemmaI_WinOK g L R [X] where
  gap := trivial
  lohi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it rfl; assumption
  hd := ⟨X, rfl, h1, o1⟩
  tl := ⟨X, rfl, h2, o2⟩
  pos := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro it rfl; assumption
  fr := List.pairwise_singleton _ _

/-! ## 3. `classify` restated (definitionally equal) -/

/-- The joined neighbour word, if any. -/
def lemmaI_optW : Bool → Item d → Option (WWord d)
  | true, .wd x => some x
  | true, .ob .. => none
  | false, _ => none

/-- Whether the neighbour is a joined obstacle. -/
def lemmaI_optO : Bool → Item d → Bool
  | true, .ob .. => true
  | true, .wd _ => false
  | false, _ => false

/-- The new state of `classify`. -/
def lemmaI_NST (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) : Option (WSt d) :=
  if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
  else if !μ && decide (2 ≤ s) then
    (match ord with
      | x :: y :: _ => some (WSt.CO x y)
      | _ => none)
  else if !μ && decide (s = 1) then
    (match ord.head?, cdj with
      | some x, some j => some (WSt.U3 x j)
      | some x, none => some (WSt.U1 x)
      | none, _ => none)
  else cdj.map fun j => WSt.U2 j FM.M

/-- `classify` with named pieces. -/
def lemmaI_classify' (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jL jR : Bool)
    (R : Item d) : Option (List (Item d)) :=
  if ((lemmaI_optW jL L).any fun x => !x.st.unfinished) ||
      ((lemmaI_optW jR R).any fun x => x.st.unfinished) then none else
  if lemmaI_optO jL L || lemmaI_optO jR R then
    attachWin L (match lemmaI_optW jL L with
      | some x => (match lemmaI_optW jR R with
          | some y => r.absorb y.toRec .R
          | none => r).absorb x.toRec .L
      | none => (match lemmaI_optW jR R with
          | some y => r.absorb y.toRec .R
          | none => r)) R jL jR else
  (lemmaI_NST (mk || ((lemmaI_optW jL L).any fun x => x.mrk) ||
      ((lemmaI_optW jR R).any fun x => x.st.isCP))
    (sides.length + (match lemmaI_optW jR R with
      | some x => x.st.sides
      | none => []).length)
    ((match lemmaI_optW jR R with
      | some x => x.st.sides
      | none => []) ++ sides.reverse)
    ((lemmaI_optW jR R).bind fun x => x.st.cdPiv)).map fun st =>
    (if jL then [] else [L]) ++
      [Item.wd ⟨(match lemmaI_optW jL L with
        | some x => (match lemmaI_optW jR R with
            | some y => r.absorb y.toRec .R
            | none => r).absorb x.toRec .L
        | none => (match lemmaI_optW jR R with
            | some y => r.absorb y.toRec .R
            | none => r)), st,
        (mk || ((lemmaI_optW jL L).any fun x => x.mrk) ||
          ((lemmaI_optW jR R).any fun x => x.st.isCP))⟩] ++
      (if jR then [] else [R])

theorem lemmaI_classify_eq (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d))
    (jL jR : Bool) (R : Item d) :
    classify L r mk sides jL jR R = lemmaI_classify' L r mk sides jL jR R := by
  cases jL <;> cases L <;> cases jR <;> cases R <;> rfl

/-! ## 4. The new state of `classify` -/

theorem lemmaI_nst (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) (S E : ℕ)
    (hs : s = ord.length) (hord : ∀ z ∈ ord, S ≤ z.piv ∧ z.piv ≤ E) (hnd : ord.Nodup)
    (hcd : ∀ j, cdj = some j → S ≤ j ∧ j ≤ E ∧ ∀ z ∈ ord, z.piv < j) (st : WSt d)
    (h : lemmaI_NST μ s ord cdj = some st) : lemmaI_SP S E st := by
  unfold lemmaI_NST at h
  split_ifs at h with h1 h2 h3
  · cases ord with
    | nil => simp at h
    | cons x t =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
      subst h
      exact hord x List.mem_cons_self
  · match ord, hord, hnd, h with
    | x :: y :: t, hord, hnd, h =>
      simp only [Option.some.injEq] at h
      subst h
      have hxy : x ≠ y := by
        intro hxy; subst hxy
        simp at hnd
      have hx := hord x (by simp)
      have hy := hord y (by simp)
      exact ⟨hxy, hx.1, hx.2, hy.1, hy.2⟩
  · cases ord with
    | nil => simp at h
    | cons x t =>
      cases cdj with
      | none =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hord x List.mem_cons_self
      | some j =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        obtain ⟨hj1, hj2, hj3⟩ := hcd j rfl
        have hx := hord x List.mem_cons_self
        exact ⟨hx.1, hj3 x List.mem_cons_self, hj2⟩
  · cases cdj with
    | none => simp at h
    | some j =>
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hj1, hj2, -⟩ := hcd j rfl
      exact ⟨hj1, hj2⟩

theorem lemmaI_nst_none {S E : ℕ} (sides : List (Side d))
    (hsd : ∀ z ∈ sides, S ≤ z.piv ∧ z.piv ≤ E) (hnd : sides.Nodup) (μ : Bool) (st : WSt d)
    (hst : lemmaI_NST μ (sides.length + ([] : List (Side d)).length) ([] ++ sides.reverse)
      ((none : Option (WWord d)).bind fun x => x.st.cdPiv) = some st) :
    lemmaI_SP S E st :=
  lemmaI_nst _ _ _ _ S E (by simp) (fun z hz => hsd z (by simpa using hz)) (by simpa using hnd)
    (fun j hj => by simp at hj) st hst

theorem lemmaI_sides_facts {y : WWord d} (hy : lemmaI_SP y.s y.e y.st) :
    y.st.sides.Nodup ∧ (∀ z ∈ y.st.sides, y.s ≤ z.piv ∧ z.piv ≤ y.e) ∧
      ∀ j, y.st.cdPiv = some j → y.s ≤ j ∧ j ≤ y.e ∧ y.st.sides = [] := by
  rcases y with ⟨r, st, mk⟩
  cases st with
  | CO x x' =>
    simp only [lemmaI_SP] at hy
    simp only [WSt.sides, WSt.cdPiv, List.nodup_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, reduceCtorEq,
      false_implies, implies_true]
    refine ⟨hy.1, ?_⟩
    rintro z (rfl | rfl) <;> omega
  | CP x =>
    simp only [lemmaI_SP] at hy
    simp only [WSt.sides, WSt.cdPiv, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true, reduceCtorEq, false_implies, implies_true,
      forall_eq, true_and]
    exact hy
  | CD i =>
    simp only [lemmaI_SP] at hy
    simp only [WSt.sides, WSt.cdPiv, List.nodup_nil, List.not_mem_nil, false_implies,
      implies_true, Option.some.injEq, and_true, true_and]
    rintro j rfl; exact hy
  | _ => simp [WSt.sides, WSt.cdPiv]

theorem lemmaI_nst_some {S T E : ℕ} (sides : List (Side d))
    (hsd : ∀ z ∈ sides, S ≤ z.piv ∧ z.piv ≤ T) (hnd : sides.Nodup) (y : WWord d)
    (hy : lemmaI_SP y.s y.e y.st) (hyse : y.s ≤ y.e) (hTy : T < y.s) (hSy : S ≤ y.s)
    (hyE : y.e ≤ E) (μ : Bool)
    (st : WSt d)
    (hst : lemmaI_NST μ (sides.length + y.st.sides.length) (y.st.sides ++ sides.reverse)
      ((some y).bind fun x => x.st.cdPiv) = some st) :
    lemmaI_SP S E st := by
  obtain ⟨hn, hm, hc⟩ := lemmaI_sides_facts hy
  refine lemmaI_nst _ _ _ _ S E (by simp [Nat.add_comm]) ?_ ?_ ?_ st hst
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · have := hm z hz; omega
    · have := hsd z (List.mem_reverse.mp hz); omega
  · refine List.nodup_append.mpr ⟨hn, List.nodup_reverse.mpr hnd, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := hm a ha
    have h2 := hsd a (List.mem_reverse.mp hb)
    omega
  · intro j hj
    simp only [Option.bind_some] at hj
    obtain ⟨hj1, hj2, hj3⟩ := hc j hj
    refine ⟨by omega, by omega, ?_⟩
    rw [hj3]
    intro z hz
    have := hsd z (List.mem_reverse.mp (by simpa using hz))
    omega

/-! ## 5. Attachments -/

set_option hygiene false in
/-- Closing tactic for the window side conditions (unhygienic: it may use `hsp`). -/
local macro "lemmaI_tac" : tactic =>
  `(tactic| first
    | assumption
    | trivial
    | omega
    | (simp only [Item.lo, Item.hi, Rec.absorb] at *; omega)
    | (simp [lemmaI_isOb]; done)
    | (simp [lemmaI_optW, Rec.absorb, Item.lo, Item.hi] at * <;> omega)
    | (refine ⟨?_, hsp⟩ <;> omega)
    | (refine ⟨?_, hsp⟩ <;> dsimp only <;> omega)
    | (simp only [lemmaI_PosI, lemmaI_SP, Rec.absorb] <;> omega)
    | (refine ⟨?_, lemmaI_SP_mono hsp ?_ ?_⟩ <;> simp only [Rec.absorb] <;> omega))

theorem lemmaI_attach {g : ℕ} {L R : Item d} (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi)
    (pL : lemmaI_PosI L) (pR : lemmaI_PosI R) (tL : ¬ lemmaI_Tch L) (uR : R.isUnf = false)
    (r : Rec d) (jL jR : Bool) (hse : r.s ≤ r.e)
    (hsL : lemmaI_optW jL L = none → L.hi + g < r.s)
    (hsL' : ∀ x, lemmaI_optW jL L = some x → r.s = x.s)
    (heR : lemmaI_optW jR R = none → r.e + g < R.lo)
    (heR' : ∀ y, lemmaI_optW jR R = some y → r.e = y.e) :
    ∀ win, attachWin L r R jL jR = some win → lemmaI_WinOK g L R win := by
  intro win h
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [attachWin, lemmaI_optW, Option.some.injEq, reduceCtorEq, forall_eq', forall_const,
      true_implies, if_true, if_false, Bool.false_eq_true, List.nil_append, List.singleton_append,
      List.cons_append, imp_false, not_true_eq_false, false_implies] at h hsL hsL' heR heR' <;>
    subst h <;> simp only [Item.lo, Item.hi] at hL hR hsL hsL' heR heR'
  all_goals first
    | (apply lemmaI_win1 <;> lemmaI_tac)
    | (apply lemmaI_win2l <;> lemmaI_tac)
    | (apply lemmaI_win2r <;> lemmaI_tac)

/-! ## 6. `classify` -/

theorem lemmaI_classify {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r : Rec d)
    (mk : Bool) (sides : List (Side d)) (jL jR : Bool) (h1 : L.hi + g < r.s) (h2 : r.e + g < R.lo)
    (hse : r.s ≤ r.e) (hsd : ∀ z ∈ sides, r.s ≤ z.piv ∧ z.piv ≤ r.e) (hnd : sides.Nodup) :
    ∀ win, classify L r mk sides jL jR R = some win → lemmaI_WinOK g L R win := by
  intro win h
  rw [lemmaI_classify_eq] at h
  obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [lemmaI_classify', lemmaI_optW, lemmaI_optO, Option.any_some, Option.any_none,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, if_true, if_false,
      Bool.false_eq_true] at h
  all_goals simp only [Item.lo, Item.hi] at h1 h2 lhL lhR gL gR
  all_goals (try (have hx1 : 1 ≤ x.s := (pL : 1 ≤ x.s ∧ _).1))
  all_goals (try split_ifs at h)
  all_goals (try (simp only [reduceCtorEq] at h; done))
  all_goals first
    | (refine lemmaI_attach ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_tac)
    | (obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
       try simp only [List.nil_append, List.append_nil, List.singleton_append, List.cons_append]
       first
        | (have hsp : lemmaI_SP r.s r.e st := lemmaI_nst_none sides hsd hnd _ st hst
           first
            | (apply lemmaI_win3 <;> lemmaI_tac)
            | (apply lemmaI_win2l <;> lemmaI_tac)
            | (apply lemmaI_win2r <;> lemmaI_tac)
            | (apply lemmaI_win1 <;> lemmaI_tac))
        | (have hsp : lemmaI_SP (min r.s y.s) (max r.e y.e) st :=
            lemmaI_nst_some (T := r.e) sides
              (fun z hz => ⟨le_trans (min_le_left _ _) (hsd z hz).1, (hsd z hz).2⟩) hnd y pR.2 lhR
              (by omega) (min_le_right _ _) (le_max_right _ _) _ st hst
           first
            | (apply lemmaI_win3 <;> lemmaI_tac)
            | (apply lemmaI_win2l <;> lemmaI_tac)
            | (apply lemmaI_win2r <;> lemmaI_tac)
            | (apply lemmaI_win1 <;> lemmaI_tac)))

/-! ## 7. Runs -/

theorem lemmaI_runOutL {g p b n : ℕ} {o : ROut d} (h : o ∈ runOut g p b n .L) :
    (∃ a ℓ, a + 1 + g ≤ b + n ∧ o = ROut.succ a ⟨p - (a + 1), ℓ⟩) ∨ ∃ a, o = ROut.exh a := by
  unfold runOut at h
  split_ifs at h with hg
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at h
    rcases h with ⟨a, ha, ℓ, -, rfl⟩ | rfl
    · exact Or.inl ⟨a, ℓ, by omega, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp at h

theorem lemmaI_runOutR {g p b n : ℕ} {o : ROut d} (h : o ∈ runOut g p b n .R) :
    (∃ a ℓ, a + 1 + g ≤ b + n ∧ o = ROut.succ a ⟨p + a + 1, ℓ⟩) ∨ ∃ a, o = ROut.exh a := by
  unfold runOut at h
  split_ifs at h with hg
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at h
    rcases h with ⟨a, ha, ℓ, -, rfl⟩ | rfl
    · exact Or.inl ⟨a, ℓ, by omega, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp at h

/-- Facts after the left run. -/
def lemmaI_LOK (g : ℕ) (L : Item d) (w : WWord d) (q : ℕ) (x : Rec d × List (Side d) × Bool) :
    Prop :=
  x.1.e = w.e ∧ L.hi + g < x.1.s ∧ x.1.s ≤ w.s ∧
    (∀ z ∈ x.2.1, x.1.s ≤ z.piv ∧ z.piv ≤ w.e ∧ z.piv ≤ q) ∧ x.2.1.Nodup

/-- Facts after the right run. -/
def lemmaI_ROK (g : ℕ) (R : Item d) (w : WWord d) (s0 : ℕ) (x : Rec d × List (Side d) × Bool) :
    Prop :=
  x.1.s = s0 ∧ w.e ≤ x.1.e ∧ x.1.e + g < R.lo ∧ (∀ z ∈ x.2.1, s0 ≤ z.piv ∧ z.piv ≤ x.1.e) ∧
    x.2.1.Nodup

theorem lemmaI_runL {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r : Rec d)
    (hrs : r.s = w.s) (hre : r.e = w.e) (sides : List (Side d)) (q : ℕ)
    (hsd : ∀ z ∈ sides, w.s ≤ z.piv ∧ z.piv ≤ w.e ∧ z.piv ≤ q) (hnd : sides.Nodup)
    (rl : Option (ℕ × ℕ))
    (hl : ∀ p b, rl = some (p, b) → w.s ≤ p ∧ p ≤ w.e ∧ b = p - w.s ∧ p ≤ q ∧
      ∀ z ∈ sides, p ≤ z.piv)
    (oL : ROut d) (hoL : oL ∈ (match rl with
      | none => [ROut.none]
      | some (p, b) => runOut g p b (gapB L (.wd w)) .L)) :
    lemmaI_LOK g L w q (applyRun .L r sides oL) := by
  obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
  rcases rl with _ | ⟨p, b⟩
  · simp only [List.mem_singleton] at hoL
    subst hoL
    simp only [applyRun, lemmaI_LOK]
    refine ⟨hre, by omega, by omega, fun z hz => ?_, hnd⟩
    have := hsd z hz; omega
  · obtain ⟨hp1, hp2, hb, hpq, hpz⟩ := hl p b rfl
    rcases lemmaI_runOutL hoL with ⟨a, ℓ, ha, rfl⟩ | ⟨a, rfl⟩
    · simp only [applyRun, succRec, lemmaI_LOK]
      simp only [gapB, Item.lo] at ha
      refine ⟨hre, by omega, by omega, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · have := hsd z hz; omega
        · simp only; omega
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro u hu v hv huv
        simp only [List.mem_singleton] at hv
        subst hv huv
        have := hpz _ hu
        simp only at this
        omega
    · simp only [applyRun, lemmaI_LOK]
      refine ⟨hre, by omega, by omega, fun z hz => ?_, hnd⟩
      have := hsd z hz; omega

theorem lemmaI_runR {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r1 : Rec d)
    (sd1 : List (Side d)) (hr1e : r1.e = w.e) (hr1s : r1.s ≤ w.s)
    (hsd : ∀ z ∈ sd1, r1.s ≤ z.piv ∧ z.piv ≤ w.e) (hnd : sd1.Nodup) (rr : Option (ℕ × ℕ))
    (hr : ∀ p b, rr = some (p, b) → w.s ≤ p ∧ p ≤ w.e ∧ b = w.e - p ∧ ∀ z ∈ sd1, z.piv ≤ p)
    (oR : ROut d) (hoR : oR ∈ (match rr with
      | none => [ROut.none]
      | some (p, b) => runOut g p b (gapB (.wd w) R) .R)) :
    lemmaI_ROK g R w r1.s (applyRun .R r1 sd1 oR) := by
  obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
  rcases rr with _ | ⟨p, b⟩
  · simp only [List.mem_singleton] at hoR
    subst hoR
    simp only [applyRun]
    refine ⟨rfl, ?_, ?_, fun z hz => ?_, hnd⟩
    · show w.e ≤ r1.e; omega
    · show r1.e + g < R.lo; omega
    · have := hsd z hz; show r1.s ≤ z.piv ∧ z.piv ≤ r1.e; omega
  · obtain ⟨hp1, hp2, hb, hpz⟩ := hr p b rfl
    rcases lemmaI_runOutR hoR with ⟨a, ℓ, ha, rfl⟩ | ⟨a, rfl⟩
    · simp only [applyRun]
      simp only [gapB, Item.hi] at ha
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp only [succRec]; omega
      · simp only [succRec]; omega
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        simp only [succRec]
        rcases hz with hz | rfl
        · have := hsd z hz; omega
        · simp only; omega
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro u hu v hv huv
        simp only [List.mem_singleton] at hv
        subst hv huv
        have := hpz _ hu
        simp only at this
        omega
    · simp only [applyRun]
      refine ⟨rfl, ?_, ?_, fun z hz => ?_, hnd⟩
      · show w.e ≤ r1.e; omega
      · show r1.e + g < R.lo; omega
      · have := hsd z hz; show r1.s ≤ z.piv ∧ z.piv ≤ r1.e; omega

/-! ## 8. Pairs -/

theorem lemmaI_doPair {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r : Rec d)
    (hrs : r.s = w.s) (hre : r.e = w.e) (sides : List (Side d)) (rl rr : Option (ℕ × ℕ))
    (hsd : ∀ z ∈ sides, w.s ≤ z.piv ∧ z.piv ≤ w.e) (hnd : sides.Nodup)
    (hl : ∀ p b, rl = some (p, b) → w.s ≤ p ∧ p ≤ w.e ∧ b = p - w.s ∧ ∀ z ∈ sides, p ≤ z.piv)
    (hr : ∀ p b, rr = some (p, b) → w.s ≤ p ∧ p ≤ w.e ∧ b = w.e - p ∧ ∀ z ∈ sides, z.piv ≤ p)
    (hlr : ∀ p b p' b', rl = some (p, b) → rr = some (p', b') → p ≤ p') :
    ∀ win, some win ∈ doPair g L w R r sides rl rr → lemmaI_WinOK g L R win := by
  intro win hwin
  unfold doPair at hwin
  simp only [List.mem_flatMap, List.mem_map] at hwin
  obtain ⟨oL, hoL, oR, hoR, hcl⟩ := hwin
  have hq : ∀ p b, rr = some (p, b) → (rr.map Prod.fst).getD w.e = p := by
    intro p b h; rw [h]; rfl
  have hL := lemmaI_runL C r hrs hre sides ((rr.map Prod.fst).getD w.e) ?_ hnd rl ?_ oL hoL
  rotate_left
  · intro z hz
    refine ⟨(hsd z hz).1, (hsd z hz).2, ?_⟩
    rcases hrr : rr with _ | ⟨p', b'⟩
    · exact (hsd z hz).2
    · show _ ≤ p'; exact (hr p' b' hrr).2.2.2 z hz
  · intro p b hrl
    obtain ⟨h1, h2, h3, h4⟩ := hl p b hrl
    refine ⟨h1, h2, h3, ?_, h4⟩
    rcases hrr : rr with _ | ⟨p', b'⟩
    · exact h2
    · show _ ≤ p'; exact hlr p b p' b' hrl hrr
  generalize hx1 : applyRun .L r sides oL = x1 at hL hcl
  obtain ⟨e1, s1', s1w, sd1, nd1⟩ := hL
  have hR := lemmaI_runR C x1.1 x1.2.1 e1 s1w (fun z hz => ⟨(sd1 z hz).1, (sd1 z hz).2.1⟩) nd1
    rr ?_ oR hoR
  swap
  · intro p b hrr
    obtain ⟨h1, h2, h3, -⟩ := hr p b hrr
    refine ⟨h1, h2, h3, fun z hz => ?_⟩
    have := (sd1 z hz).2.2
    rw [hq p b hrr] at this
    exact this
  generalize hx2 : applyRun .R x1.1 x1.2.1 oR = x2 at hR hcl
  obtain ⟨s2, e2w, e2R, sd2, nd2⟩ := hR
  have hse := C.se
  exact lemmaI_classify C x2.1 w.mrk x2.2.1 x1.2.2 x2.2.2 (by omega) e2R (by omega)
    (fun z hz => ⟨by have := (sd2 z hz).1; omega, (sd2 z hz).2⟩) nd2 win hcl

/-! ## 9. The (W7) telescope and the scalar chain -/

theorem lemmaI_doT {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r : Rec d)
    (hrs : r.s = w.s) (hre : r.e = w.e) (p : ℕ) (hp : w.s ≤ p) (hpe : p ≤ w.e) :
    ∀ win, some win ∈ doT g L w R r p → lemmaI_WinOK g L R win := by
  intro win hwin
  obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
  unfold doT at hwin
  simp only [List.mem_append] at hwin
  rcases hwin with h | h
  · split_ifs at h with hg
    · simp only [List.mem_singleton] at h
      rcases R with ⟨a', b', att'⟩ | ⟨yr, yst, ymk⟩
      · simp only [Option.some.injEq] at h
        subst h
        simp only [Item.lo, Item.hi] at lhR gR
        apply lemmaI_win2l <;> lemmaI_tac
      · have hsp : lemmaI_SP yr.s yr.e yst := pR.2
        have hy1 : 1 ≤ yr.s := pR.1
        simp only [Item.lo, Item.hi] at lhR gR
        cases yst <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
          have hsp2 := hsp <;> simp only [lemmaI_SP] at hsp2 <;>
          (apply lemmaI_win2l <;> lemmaI_tac)
    · simp at h
  · split_ifs at h with hg
    · simp only [List.mem_singleton] at h
      rcases L with ⟨a, b, att⟩ | ⟨xr, xst, xmk⟩
      · simp only [Option.some.injEq] at h
        subst h
        simp only [Item.lo, Item.hi] at lhL gL
        apply lemmaI_win2r <;> lemmaI_tac
      · have hx1 : 1 ≤ xr.s := pL.1
        simp only [Item.lo, Item.hi] at lhL gL
        dsimp only at h
        split_ifs at h with hu
        · simp only [Option.some.injEq] at h
          subst h
          apply lemmaI_win2r <;> lemmaI_tac
    · simp at h

theorem lemmaI_sd_nodup {x : List (Fin (d - 1)) × Bool × Bool} (hx : x ∈ sdProducts d) :
    x.1.Nodup := by
  unfold sdProducts at hx
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  obtain ⟨⟨sl, hsl, bk, -, fw, -, rfl⟩, -⟩ := hx
  exact (List.mem_sublists.mp hsl).nodup (List.nodup_finRange _)

set_option hygiene false in
/-- Closing tactic for the `doPair` side conditions (unhygienic: it may use `hrs`, `hre`). -/
local macro "lemmaI_ptac" : tactic =>
  `(tactic| first
    | rfl
    | exact hrs
    | exact hre
    | (simp; done)
    | (simp <;> omega)
    | (intro _ _ h0; simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h0
       obtain ⟨rfl, rfl⟩ := h0; simp <;> omega)
    | (intro _ _ _ _ h0 h0'; simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h0 h0'
       obtain ⟨rfl, rfl⟩ := h0; obtain ⟨rfl, rfl⟩ := h0'; omega))

theorem lemmaI_doChain {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) (r : Rec d)
    (hrs : r.s = w.s) (hre : r.e = w.e) (p : ℕ) (hp : w.s ≤ p) (hpe : p ≤ w.e) :
    ∀ win, some win ∈ doChain g L w R r p → lemmaI_WinOK g L R win := by
  intro win hwin
  unfold doChain at hwin
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hwin
  rcases hwin with (h | ⟨x, hx, h⟩) | h
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
    apply lemmaI_win3 <;> lemmaI_tac
  · have hnd := lemmaI_sd_nodup hx
    rcases x with ⟨sl, bk, fw⟩
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, t⟩⟩
    · refine lemmaI_doPair C _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
    · cases bk
      · simp only [Bool.false_eq_true, if_false] at h
        refine lemmaI_doPair C _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
      · simp only [if_true] at h
        refine lemmaI_doPair C _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
    · simp only [List.mem_singleton, Option.some.injEq] at h
      subst h
      have h01 : ℓ₀ ≠ ℓ₁ := by
        intro h01; subst h01; simp at hnd
      obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
      have hsp : lemmaI_SP r.s r.e (WSt.CO (⟨p, ℓ₀⟩ : Side d) ⟨p, ℓ₁⟩) :=
        ⟨fun h => h01 (by cases h; rfl), by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      apply lemmaI_win3 <;> lemmaI_tac
  · exact lemmaI_doT C r hrs hre p hp hpe win h

/-! ## 10. One stage (rows A–E) -/

theorem lemmaI_mem_sidesRange {a n : ℕ} {y : Side d} (h : y ∈ sidesRange d a n) :
    a ≤ y.piv ∧ y.piv < a + n := by
  unfold sidesRange at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range'] at h
  obtain ⟨q, ⟨i, hi, rfl⟩, ℓ, -, rfl⟩ := h
  simp only
  omega

theorem lemmaI_stage {g : ℕ} {L R : Item d} {w : WWord d} (C : lemmaI_Ctx g L w R) :
    ∀ win, some win ∈ stageAt g L w R → lemmaI_WinOK g L R win := by
  intro win hwin
  rcases w with ⟨wr, st, mk⟩
  have hC := C
  obtain ⟨gL, gR, lhL, lhR, s1, se, pw, pL, pR, tL, uR⟩ := C
  simp only at gL gR s1 se pw
  cases mk <;> cases st <;>
    simp only [stageAt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_filter, List.mem_flatMap, reduceCtorEq, false_or] at hwin <;>
    simp only [lemmaI_SP] at pw
  case true.U1 x =>
    simp only [Option.some.injEq] at hwin; subst hwin
    have hsp : lemmaI_SP wr.s wr.e (WSt.CP x) := pw
    apply lemmaI_win3 <;> lemmaI_tac
  case true.U3 x i =>
    simp only [Option.some.injEq] at hwin; subst hwin
    have hsp : lemmaI_SP wr.s wr.e (WSt.CP x) := ⟨pw.1, by omega⟩
    apply lemmaI_win3 <;> lemmaI_tac
  case true.U2 i Lf =>
    obtain ⟨pw1, pw2⟩ := pw
    rcases hwin with h | h
    · cases Lf
      · simp at h
      · simp only [List.mem_map] at h
        obtain ⟨ℓ, -, h⟩ := h
        simp only [Option.some.injEq] at h; subst h
        have hsp : lemmaI_SP wr.s wr.e (WSt.CP (⟨i, ℓ⟩ : Side d)) := ⟨pw1, pw2⟩
        apply lemmaI_win3 <;> lemmaI_tac
    · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
  case false.U1 x =>
    obtain ⟨pw1, pw2⟩ := pw
    rcases hwin with ((h | ⟨y, ⟨hy, hyx⟩, h⟩) | h) | h
    · refine lemmaI_doChain hC _ ?_ ?_ x.piv ?_ ?_ win h <;> lemmaI_ptac
    · simp only [decide_eq_true_eq] at hyx
      have hy' := lemmaI_mem_sidesRange hy
      simp only [Option.some.injEq] at h; subst h
      have hsp : lemmaI_SP wr.s wr.e (WSt.CO x y) :=
        ⟨fun h => hyx h.symm, pw1, pw2, hy'.1, by omega⟩
      apply lemmaI_win3 <;> lemmaI_tac
    · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
    · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
  case false.U2 i Lf =>
    obtain ⟨pw1, pw2⟩ := pw
    rcases hwin with ((h | h) | ⟨y, hy, h⟩) | h
    · cases Lf
      · refine lemmaI_doChain hC _ ?_ ?_ i ?_ ?_ win h <;> lemmaI_ptac
      · simp only [List.mem_singleton, Option.some.injEq] at h; subst h
        have hsp : lemmaI_SP wr.s wr.e (WSt.CD (d := d) i) := ⟨pw1, pw2⟩
        apply lemmaI_win3 <;> lemmaI_tac
    · cases Lf
      · simp at h
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
        rcases h with ⟨ℓ, -, y, hy, h⟩ | ⟨ℓ, -, h⟩
        · have hy' := lemmaI_mem_sidesRange hy
          simp only [Option.some.injEq] at h; subst h
          have hsp : lemmaI_SP wr.s wr.e (WSt.CO (⟨i, ℓ⟩ : Side d) y) :=
            ⟨fun h => by subst h; simp only at hy'; omega, pw1, pw2, hy'.1, by omega⟩
          apply lemmaI_win3 <;> lemmaI_tac
        · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
    · have hy' := lemmaI_mem_sidesRange hy
      refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
    · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac
  case false.U3 x i =>
    obtain ⟨pw1, pw2, pw3⟩ := pw
    rcases hwin with ⟨ℓ, -, h⟩ | h
    · simp only [Option.some.injEq] at h; subst h
      have hsp : lemmaI_SP wr.s wr.e (WSt.CO x (⟨i, ℓ⟩ : Side d)) :=
        ⟨fun h => by subst h; simp only at pw2; omega, pw1, by omega, by dsimp only; omega,
          by dsimp only; omega⟩
      apply lemmaI_win3 <;> lemmaI_tac
    · refine lemmaI_doPair hC _ ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ win h <;> lemmaI_ptac

/-! ## 11. The focus and the step -/

theorem lemmaI_focus_spec {c pre : List (Item d)} {L : Item d} {w : WWord d} {R : Item d}
    {suf : List (Item d)} (h : focus c = some (pre, L, w, R, suf)) :
    c = pre ++ L :: Item.wd w :: R :: suf ∧ w.st.unfinished = true ∧
      ∀ it ∈ R :: suf, it.isUnf = false := by
  unfold focus at h
  rcases hj : c.reverse.findIdx? Item.isUnf with _ | j
  · rw [hj] at h; simp at h
  · rw [hj] at h
    obtain ⟨hjlt, hpj, hlt⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    have hjc : j < c.length := by simpa using hjlt
    simp only at h
    generalize hk : c.length - 1 - j = k at h
    split at h
    · split at h
      · rename_i k0 o1 o2 k' w' R' hA hB o3 L' hC
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp only [Nat.succ_eq_add_one] at hk hA hB ⊢
        obtain ⟨hA1, hA2⟩ := List.getElem?_eq_some_iff.mp hA
        obtain ⟨hB1, hB2⟩ := List.getElem?_eq_some_iff.mp hB
        obtain ⟨hC1, hC2⟩ := List.getElem?_eq_some_iff.mp hC
        refine ⟨?_, ?_, ?_⟩
        · have e := (List.take_append_drop k' c).symm
          rw [List.drop_eq_getElem_cons hC1, List.drop_eq_getElem_cons hA1,
            List.drop_eq_getElem_cons hB1] at e
          refine e.trans ?_
          simp only [hA2, hB2, hC2]
        · have h1 : c.reverse[j]? = some (Item.wd w') := by
            rw [List.getElem?_reverse hjc, hk]; exact hA
          obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp h1
          rw [h2] at hpj
          simpa [Item.isUnf] using hpj
        · intro it hit
          have hex : ∃ i, k' + 2 ≤ i ∧ i < c.length ∧ c[i]? = some it := by
            rcases List.mem_cons.mp hit with rfl | hit
            · exact ⟨k' + 1 + 1, le_rfl, hB1, hB⟩
            · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hit
              rw [List.getElem?_drop] at hi
              exact ⟨k' + 1 + 2 + i, by omega, (List.getElem?_eq_some_iff.mp hi).1, hi⟩
          obtain ⟨i, hi1, hi2, hi3⟩ := hex
          have hlt' := hlt (c.length - 1 - i) (by omega)
          have h1 : c.reverse[c.length - 1 - i]? = some it := by
            rw [List.getElem?_reverse (by omega)]
            rw [show c.length - 1 - (c.length - 1 - i) = i by omega]
            exact hi3
          obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp h1
          rw [h2] at hlt'
          simpa using hlt'
      · simp at h
    · simp at h

theorem lemmaI_step_shape {g : ℕ} {c c'' : List (Item d)} (h : some c'' ∈ step g c) :
    ∃ pre L w R suf win, focus c = some (pre, L, w, R, suf) ∧ some win ∈ stageAt g L w R ∧
      c'' = pre ++ win ++ suf := by
  unfold step at h
  split_ifs at h with hu
  · rcases hf : focus c with _ | ⟨pre, L, w, R, suf⟩
    · rw [hf] at h; simp at h
    · rw [hf] at h
      simp only [List.mem_map] at h
      obtain ⟨o, ho, he⟩ := h
      cases o with
      | none => simp at he
      | some win => exact ⟨pre, L, w, R, suf, win, rfl, ho, by simpa using he.symm⟩
  · simp at h

theorem lemmaI_gap_append {g : ℕ} : ∀ {l₁ l₂ : List (Item d)},
    GapRule g (l₁ ++ l₂) ↔ GapRule g l₁ ∧ GapRule g l₂ ∧
      ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a.hi + g < b.lo
  | [], l₂ => by simp [GapRule]
  | [x], [] => by simp [GapRule]
  | [x], y :: t => by simp only [List.cons_append, List.nil_append, GapRule]; simp; tauto
  | x :: y :: t, l₂ => by
      have ih := lemmaI_gap_append (g := g) (l₁ := y :: t) (l₂ := l₂)
      simp only [List.cons_append, GapRule] at ih ⊢
      rw [ih, List.getLast?_cons_cons]
      tauto

/-! ## 12. The invariant: initial, preserved, implies `Inv` -/

theorem lemmaI_J_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) : lemmaI_J g c := by
  obtain ⟨⟨a0, b0, hh⟩, ⟨a1, b1, hl⟩, hgap, hall⟩ := hc
  have hlohi : ∀ it ∈ c, it.lo ≤ it.hi := by
    intro it hit
    have := hall it hit
    rcases it with ⟨a, b, att⟩ | w
    · exact this.1
    · obtain ⟨-, h, -⟩ := this; exact h
  refine ⟨hgap, hlohi, ⟨a0, b0, [], hh⟩, ⟨a1, b1, [], hl⟩, ?_, ?_⟩
  · intro it hit
    rcases it with ⟨a, b, att⟩ | w
    · trivial
    · obtain ⟨-, hse, -, -, -, -, -, -, -, -, -, -, hst⟩ := hall _ hit
      have h1 : 1 ≤ w.s := by
        cases c with
        | nil => simp at hit
        | cons it0 rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          rcases List.mem_cons.mp hit with h | h
          · cases h
          · have := gapRule_tail hgap (fun it hit' => hlohi it (List.mem_cons_of_mem _ hit')) _ h
            simp only [Item.hi, Item.lo] at this
            omega
      refine ⟨h1, ?_⟩
      rcases hst with ⟨x, hx, hxs⟩ | hxs <;> rw [hxs] <;> simp only [lemmaI_SP] <;> omega
  · apply List.pairwise_of_forall_mem_list
    intro a ha b _ hT
    exfalso
    rcases a with ⟨_, _, _⟩ | w
    · exact hT
    · obtain ⟨-, -, -, -, -, -, -, -, hstg, -, -, -, hst⟩ := hall _ ha
      apply hT
      refine ⟨?_, hstg⟩
      rcases hst with ⟨x, -, hxs⟩ | hxs <;> rw [hxs] <;> rfl

theorem lemmaI_J_step {g : ℕ} {c c'' : List (Item d)} (hJ : lemmaI_J g c)
    (hs : some c'' ∈ step g c) : lemmaI_J g c'' := by
  obtain ⟨pre, L, w, R, suf, win, hf, hwin, rfl⟩ := lemmaI_step_shape hs
  obtain ⟨hc, hu, hRs⟩ := lemmaI_focus_spec hf
  subst hc
  obtain ⟨hgap, hlohi, hhead, hlast, hpos, hfr⟩ := hJ
  rw [lemmaI_gap_append] at hgap
  obtain ⟨gpre, gmid, gseam⟩ := hgap
  have gmid' : L.hi + g < w.s ∧ w.e + g < R.lo ∧ GapRule g (R :: suf) := by
    simpa [GapRule, Item.lo, Item.hi] using gmid
  obtain ⟨gLw, gwR, gRs⟩ := gmid'
  obtain ⟨-, gsuf, gRseam⟩ := (lemmaI_gap_append (l₁ := [R]) (l₂ := suf)).mp gRs
  rw [List.pairwise_append] at hfr
  obtain ⟨frpre, frmid, frcross⟩ := hfr
  have hwU : (Item.wd w).isUnf = true := hu
  have tpre : ∀ a ∈ pre, ¬ lemmaI_Tch a := fun a ha hT => by
    have := frcross a ha (Item.wd w) (by simp) hT
    rw [hwU] at this; exact absurd this (by simp)
  have tL : ¬ lemmaI_Tch L := fun hT => by
    have := (List.pairwise_cons.mp frmid).1 (Item.wd w) (by simp) hT
    rw [hwU] at this; exact absurd this (by simp)
  have frsuf : suf.Pairwise lemmaI_FrR := by
    have h1 := (List.pairwise_cons.mp frmid).2
    have h2 := (List.pairwise_cons.mp h1).2
    exact (List.pairwise_cons.mp h2).2
  have memc : ∀ it, (it ∈ pre ∨ it = L ∨ it = Item.wd w ∨ it = R ∨ it ∈ suf) →
      it ∈ pre ++ L :: Item.wd w :: R :: suf := by
    intro it h; simp only [List.mem_append, List.mem_cons]; tauto
  have hwlh := hlohi (Item.wd w) (memc _ (by tauto))
  simp only [Item.lo, Item.hi] at hwlh
  have C : lemmaI_Ctx g L w R :=
    { gL := gLw, gR := gwR, lhL := hlohi L (memc L (by tauto)),
      lhR := hlohi R (memc R (by tauto)), s1 := (hpos (Item.wd w) (memc _ (by tauto))).1,
      se := hwlh, pw := (hpos (Item.wd w) (memc _ (by tauto))).2,
      pL := hpos L (memc L (by tauto)), pR := hpos R (memc R (by tauto)), tL := tL,
      uR := hRs R List.mem_cons_self }
  obtain ⟨wgap, wlohi, ⟨h0, hh0, hlo0, ho0⟩, ⟨h1, hh1, hhi1, ho1⟩, wpos, wfr⟩ :=
    lemmaI_stage C win hwin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, lemmaI_gap_append, lemmaI_gap_append]
    refine ⟨gpre, ⟨wgap, gsuf, ?_⟩, ?_⟩
    · intro a ha b hb
      simp only [hh1, Option.mem_def, Option.some.injEq] at ha
      subst ha
      rw [hhi1]
      exact gRseam R rfl b hb
    · intro a ha b hb
      rw [List.head?_append, hh0] at hb
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [hlo0]
      exact gseam a ha L rfl
  · intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (h | h) | h
    · exact hlohi it (memc it (by tauto))
    · exact wlohi it h
    · exact hlohi it (memc it (by tauto))
  · cases pre with
    | nil =>
      obtain ⟨a, b, att, hab⟩ := hhead
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hab
      subst hab
      have := ho0 rfl
      rcases h0 with ⟨a', b', att'⟩ | w'
      · exact ⟨a', b', att', by simp [List.head?_append, hh0]⟩
      · simp [lemmaI_isOb] at this
    | cons p0 pt =>
      obtain ⟨a, b, att, hab⟩ := hhead
      exact ⟨a, b, att, by simpa using hab⟩
  · rcases suf with _ | ⟨s0, st⟩
    · obtain ⟨a, b, att, hab⟩ := hlast
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or, Option.some.injEq] at hab
      subst hab
      have := ho1 rfl
      rcases h1 with ⟨a', b', att'⟩ | w'
      · exact ⟨a', b', att', by simp [List.getLast?_append, hh1]⟩
      · simp [lemmaI_isOb] at this
    · obtain ⟨a, b, att, hab⟩ := hlast
      refine ⟨a, b, att, ?_⟩
      cases hz : (s0 :: st).getLast? with
      | none => simp at hz
      | some z =>
        simp only [List.getLast?_append, List.getLast?_cons_cons, hz, Option.some_or] at hab ⊢
        exact hab
  · intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (h | h) | h
    · exact hpos it (memc it (by tauto))
    · exact wpos it h
    · exact hpos it (memc it (by tauto))
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨frpre, wfr, fun a ha b _ hT => absurd hT (tpre a ha)⟩, frsuf, ?_⟩
    intro a _ b hb _
    exact hRs b (List.mem_cons_of_mem _ hb)

theorem lemmaI_J_inv {g : ℕ} {c : List (Item d)} (hJ : lemmaI_J g c) : Inv g c := by
  obtain ⟨hgap, hlohi, hhead, hlast, hpos, hfr⟩ := hJ
  refine ⟨hgap, hlohi, hhead, hlast, ?_, ?_, ?_⟩
  · intro pre L w R suf hf x hx
    obtain ⟨hc, hu, -⟩ := lemmaI_focus_spec hf
    subst hc
    rw [List.pairwise_append] at hfr
    have hLw := (List.pairwise_cons.mp hfr.2.1).1 (Item.wd w) (by simp)
    subst hx
    by_contra hn
    have := hLw hn
    simp [Item.isUnf, hu] at this
  · intro pre L w R suf hf x hx
    obtain ⟨-, -, hRs⟩ := lemmaI_focus_spec hf
    have := hRs R List.mem_cons_self
    subst hx
    simpa [Item.isUnf] using this
  · intro w hw
    have hmem : Item.wd w ∈ c := by
      unfold words at hw
      obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp hw
      rcases it with ⟨_, _, _⟩ | w' <;> simp at h
      subst h; exact hit
    obtain ⟨h1, h2⟩ := hpos _ hmem
    exact ⟨h1, (lemmaI_stPos_iff w).mpr h2⟩

/-! ## 13. The node -/

set_option linter.unusedVariables false in
/-- **W-L Lemma I (invariants)**, "Along every branch: (I1) The gap rule holds. (I2) The left
neighbour of the current word is an untouched original word or an obstacle. The right neighbour is
completed or an obstacle. (I3) `args(w) ⊆ [s_w−1, e_w+1]` … (I4) Each state satisfies its
precondition", in positional form (`Inv`). (I3) and (I5) are **not** covered (statement review v1, P7; the v0
docstring wrongly called them spin-level): they are positional facts about argument sets, which
`WWord` does not track, and are open SC-WORDS / D6-VALS obligations (design log §12.4). -/
theorem lemmaI {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : Inv g c' := by
  have key : ∀ c', Reach g c c' → lemmaI_J g c' := by
    intro c' hr
    induction hr with
    | refl => exact lemmaI_J_init hc
    | tail _ hs ih => exact lemmaI_J_step ih hs
  exact lemmaI_J_inv (key c' hr)

set_option linter.unusedVariables false in
/-- Alias of `N.lemmaI` (the name requested by the prover task). -/
theorem lemmaI_proof {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hr : Reach g c c') : Inv g c' :=
  lemmaI hc hg hr

end CritFPTAS.SC.Phi.N
