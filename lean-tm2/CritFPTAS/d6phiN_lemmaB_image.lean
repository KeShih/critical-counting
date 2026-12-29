import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaB_image` (W-L Lemma B, image; R01 Lemma B′)

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:108`, theorem `CritFPTAS.SC.Phi.lemmaB_image` (v1).
Proved here as `CritFPTAS.SC.Phi.N.lemmaB_image_proof` (alias `N.lemmaB_image`), with the frozen
type verbatim, preceded by **one** explicit hypothesis `H_lemmaI` = the frozen statement of the node
`lemmaI` (`SCPhiNodes.lean:46`; `may_assume` allowed `lemmaI`, `lemmaX`, `lemmaT_pot`; only `lemmaI`
is used).  Imports: `CritFPTAS.d6phiDefs` only (sorry-free).  All helpers are `private`.

Source (W-L §2.8): "Map each pair (original placement, rightmost-first branch) to its final
configuration … Its image is exactly the set of tuples of component descriptions … placed with
final gaps ≥ g, with attachments at their recorded offsets"; R01 Lemma B′: "The set of position
tuples reachable with that shape is exactly the set of tuples whose consecutive gaps are all ≥ g".

## Proof (a backward simulation)

* **Shifts.** `shI t` shifts a free word by `t` (`WWord.shift`) and fixes obstacles (with their
  attached pieces), exactly as `shiftItems` does item by item; `ShI it it'` says `it'` is `it`
  shifted by an amount keeping the word start `≥ 1`.  `shiftItems δ f` is `Forall₂ ShI`-related to
  `f` (`forall₂_shiftItems`, from `hpos`).
* **One stage** (`stageAt_sim`, via `stageF_sim`, `doChain_sim`, `doT_sim`, `doPair_sim`,
  `classify_sim`, `attachWin_sim`, `runL_sim`, `runR_sim`): every branch of the stage on
  `(L, w, R)` has a window `asm jL L Y jR R` (`L`/`R` dropped iff joined, `Y` the item containing
  `w`), and for every compatible choice of shifts `tL, tw, tR` (`Compat`: joined items move with
  `w`, attached words do not move, positivity, and the gaps to the unjoined neighbours stay `> g`)
  the shifted window is a branch of the stage on the shifted triple.  Branch availability depends
  on the gaps only through `runOut` (a success after `a` continuations needs `a ≤ b+n−g−1`, which
  is "the new gap to the unjoined neighbour is `> g`"; an exhaustion length `b+n−g` is a gap to a
  joined item, hence unchanged) and the `gapB = g` tests of `doT` (T± joins, hence unshifted).
* **Backward step** (`step_sim`): given a stage `c → c₂` (`Inv g c` from `H_lemmaI`) and a shift
  `c₂'` of `c₂` satisfying the gap rule, the shifts of `L, w, R` are read off the window of `c₂'`
  (or set equal to the word's shift when joined, `0` when attached), giving a shift `c'` of `c`
  that satisfies the gap rule and has `c₂'` as a stage (`focus_spec`, `focus_of`).
* **Execution** (`exec_sim`): induction on the fuel; base: an initial configuration shifted
  word-by-word is initial (`initOK_of`), with the same shapes (`forall₂_shape`) and the same
  potential (`forall₂_pot`), so the fuel `pot c` of `finals` is unchanged.

## Reuse

Mathlib / core: `List.Forall₂` (`forall₂_cons_left_iff`, `rel_append`), `List.IsChain`
(`isChain_append`, `isChain_cons_cons`, `isChain_cons`), `List.findIdx?_eq_some_iff_getElem`,
`List.findIdx?_append`, `List.findIdx?_eq_none_iff`, `List.findIdx?_cons`, `List.getElem_reverse`,
`List.getElem?_eq_some_iff`, `List.drop_eq_getElem_cons`, `List.take_append_drop`,
`List.drop_left'`, `List.getElem?_append_right`, `List.mapIdx_cons`, `List.mem_range'_1`,
`List.mem_finRange`, `List.getLast?_append`, `List.getLast?_cons_cons`; `d6phiDefs`: `Inv`,
`mem_words`, `shiftItems`, `WWord.shift`, `WSt.shift`, `Side.shift`, `Item.shape`.
Negative searches: no translation/shift simulation for this algorithm exists in `CritFPTAS`,
`CriticalCounting` or the d6phi node files (the hint names `focus_spec` as a fresh helper).
-/

namespace CritFPTAS.SC.Phi.N

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-! ## 1. Shifts of the objects -/

/-- A free word. -/
private def isW : Item d → Bool
  | .wd _ => true
  | .ob .. => false

/-- Shifting the positions of a record (`WWord.shift` on the record part). -/
private def shR (t : ℤ) (r : Rec d) : Rec d :=
  { r with s := (r.s + t).toNat, e := (r.e + t).toNat,
           wint := r.wint.map fun I => ((I.1 + t).toNat, (I.2 + t).toNat) }

/-- Shifting an item (obstacles fixed), as in `shiftItems`. -/
private def shI (t : ℤ) : Item d → Item d
  | .ob a b att => .ob a b att
  | .wd w => .wd (w.shift t)

/-- Shifting a run outcome. -/
private def shO (t : ℤ) : ROut d → ROut d
  | .none => .none
  | .succ a x => .succ a (x.shift t)
  | .exh a => .exh a

/-- Shifting a run start `(p, b)`. -/
private def shP (t : ℤ) (pb : ℕ × ℕ) : ℕ × ℕ := ((pb.1 + t).toNat, pb.2)

/-- Positivity of a shift on an item (words only). -/
private def PosI (t : ℤ) (it : Item d) : Prop := ∀ w, it = .wd w → 1 ≤ (w.s : ℤ) + t

/-- `it'` is `it` shifted by a positive amount. -/
private def ShI (it it' : Item d) : Prop := ∃ t, PosI t it ∧ it' = shI t it

private theorem shift_mk (t : ℤ) (r : Rec d) (st : WSt d) (mk : Bool) :
    WWord.shift t ⟨r, st, mk⟩ = ⟨shR t r, st.shift t, mk⟩ := rfl

private theorem shift_toRec (t : ℤ) (w : WWord d) : (w.shift t).toRec = shR t w.toRec := rfl

private theorem shift_st (t : ℤ) (w : WWord d) : (w.shift t).st = w.st.shift t := rfl

private theorem shift_mrk (t : ℤ) (w : WWord d) : (w.shift t).mrk = w.mrk := rfl

private theorem shift_s (t : ℤ) (w : WWord d) : (w.shift t).s = (w.s + t).toNat := rfl

private theorem shift_e (t : ℤ) (w : WWord d) : (w.shift t).e = (w.e + t).toNat := rfl

private theorem shR_zero (r : Rec d) : shR 0 r = r := by
  cases r
  simp [shR]

private theorem side_shift_zero (x : Side d) : x.shift 0 = x := by
  cases x
  simp [Side.shift]

private theorem wst_shift_zero (st : WSt d) : st.shift 0 = st := by
  cases st <;> simp [WSt.shift, side_shift_zero]

private theorem wword_shift_zero (w : WWord d) : w.shift 0 = w := by
  rcases w with ⟨r, st, mk⟩
  rw [shift_mk, shR_zero, wst_shift_zero]

private theorem shI_zero (it : Item d) : shI 0 it = it := by
  cases it <;> simp [shI, wword_shift_zero]

private theorem isUnf_shI (t : ℤ) (it : Item d) : (shI t it).isUnf = it.isUnf := by
  cases it with
  | ob a b att => rfl
  | wd w =>
    simp only [shI, Item.isUnf, shift_st]
    cases w.st <;> rfl

private theorem isW_shI (t : ℤ) (it : Item d) : isW (shI t it) = isW it := by
  cases it <;> rfl

private theorem lo_shI (t : ℤ) (it : Item d) (h : isW it = false → t = 0) :
    (shI t it).lo = (it.lo + t).toNat := by
  cases it with
  | ob a b att => simp [isW] at h; subst h; simp [shI, Item.lo]
  | wd w => rfl

private theorem hi_shI (t : ℤ) (it : Item d) (h : isW it = false → t = 0) :
    (shI t it).hi = (it.hi + t).toNat := by
  cases it with
  | ob a b att => simp [isW] at h; subst h; simp [shI, Item.hi]
  | wd w => rfl

private theorem shR_absorb (t : ℤ) (a b : Rec d) (dir : Dir) :
    shR t (a.absorb b dir) = (shR t a).absorb (shR t b) dir := by
  cases a; cases b
  simp only [shR, Rec.absorb, List.map_append, Rec.mk.injEq]
  refine ⟨by omega, by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial⟩

/-! ## 2. Runs -/

private theorem mem_runOut_R {g p b n : ℕ} {o : ROut d} :
    o ∈ runOut g p b n .R ↔
      (∃ a ℓ, a < b + n - g ∧ o = .succ a ⟨p + a + 1, ℓ⟩) ∨ (g ≤ b + n ∧ o = .exh (b + n - g)) := by
  unfold runOut
  split_ifs with h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, labels,
      List.mem_finRange, true_and, List.mem_singleton]
    constructor
    · rintro (⟨a, ha, ℓ, rfl⟩ | rfl)
      · exact Or.inl ⟨a, ℓ, ha, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rintro (⟨a, ℓ, ha, rfl⟩ | ⟨-, rfl⟩)
      · exact Or.inl ⟨a, ha, ℓ, rfl⟩
      · exact Or.inr rfl
  · simp only [List.not_mem_nil, false_iff, not_or, not_exists, not_and]
    exact ⟨fun a ℓ ha => by omega, fun h' => absurd h' h⟩

private theorem mem_runOut_L {g p b n : ℕ} {o : ROut d} :
    o ∈ runOut g p b n .L ↔
      (∃ a ℓ, a < b + n - g ∧ o = .succ a ⟨p - (a + 1), ℓ⟩) ∨ (g ≤ b + n ∧ o = .exh (b + n - g)) := by
  unfold runOut
  split_ifs with h
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, labels,
      List.mem_finRange, true_and, List.mem_singleton]
    constructor
    · rintro (⟨a, ha, ℓ, rfl⟩ | rfl)
      · exact Or.inl ⟨a, ℓ, ha, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rintro (⟨a, ℓ, ha, rfl⟩ | ⟨-, rfl⟩)
      · exact Or.inl ⟨a, ha, ℓ, rfl⟩
      · exact Or.inr rfl
  · simp only [List.not_mem_nil, false_iff, not_or, not_exists, not_and]
    exact ⟨fun a ℓ ha => by omega, fun h' => absurd h' h⟩

private theorem applyRun_shift (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d)
    (t : ℤ) :
    applyRun dir (shR t r) (sides.map (Side.shift t)) (shO t o) =
      (shR t (applyRun dir r sides o).1, (applyRun dir r sides o).2.1.map (Side.shift t),
        (applyRun dir r sides o).2.2) := by
  cases o with
  | none => rfl
  | exh a => rfl
  | succ a x =>
    cases r
    cases dir <;>
    · simp only [applyRun, shO, succRec, shR, Side.shift, List.map_append, List.map_cons,
        List.map_nil, Prod.mk.injEq, Rec.mk.injEq, and_true, true_and]
      omega

/-- The run outcomes as a function of the run start. -/
private def oList (g n : ℕ) (dir : Dir) : Option (ℕ × ℕ) → List (ROut d)
  | none => [.none]
  | some (p, b) => runOut g p b n dir

private theorem doPair_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ)) :
    doPair g L w R r sides rl rr =
      (oList g (gapB L (.wd w)) .L rl).flatMap fun oL =>
        (oList g (gapB (.wd w) R) .R rr).map fun oR =>
          classify L (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1
            w.mrk (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.1
            (applyRun .L r sides oL).2.2
            (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 R := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨p', b'⟩ <;> rfl

/-! ## 3. The classification -/

/-- The output item containing the current word, with the bounds of the record it came from. -/
private structure JF (L R : Item d) (s0 e0 : ℕ) (jL jR : Bool) (Y : Item d) : Prop where
  lo : Y.lo ≤ s0
  hi : e0 ≤ Y.hi
  jl : jL = true → Y.lo ≤ L.lo ∧ (isW L = false → isW Y = false)
  jr : jR = true → R.hi ≤ Y.hi ∧ (isW R = false → isW Y = false)

private theorem JF.mono {L R Y : Item d} {s0 e0 s1 e1 : ℕ} {jL jR : Bool}
    (h : JF L R s0 e0 jL jR Y) (hs : s0 ≤ s1) (he : e1 ≤ e0) : JF L R s1 e1 jL jR Y :=
  ⟨le_trans h.lo hs, le_trans he h.hi, h.jl, h.jr⟩

/-- The window `[L?, Y, R?]` (an item is dropped when it was joined). -/
private def asm (jL : Bool) (L Y : Item d) (jR : Bool) (R : Item d) : List (Item d) :=
  (if jL then [] else [L]) ++ [Y] ++ (if jR then [] else [R])

/-- The obstacle produced by `attachWin`. -/
private def attY (L : Item d) (r : Rec d) (R : Item d) (jL jR : Bool) : Item d :=
  match jL, L, jR, R with
  | true, .ob a b att, true, .ob a' b' att' =>
      .ob a b' (att ++ [{ r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }] ++ att')
  | true, .ob a b att, _, _ =>
      .ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }])
  | _, _, true, .ob _ b' att' =>
      .ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] } :: att')
  | _, _, _, _ => .ob 0 0 []

private theorem attachWin_sim {L R : Item d} {r : Rec d} {jL jR : Bool} {win : List (Item d)}
    (h : attachWin L r R jL jR = some win) :
    win = asm jL L (attY L r R jL jR) jR R ∧ isW (attY L r R jL jR) = false ∧
      (∀ tL tR : ℤ, attachWin (shI tL L) r (shI tR R) jL jR =
        some (asm jL (shI tL L) (attY L r R jL jR) jR (shI tR R))) ∧
      (L.lo ≤ r.s → r.e ≤ R.hi → (jL = true → isW L = true → r.s ≤ L.lo) →
        (jR = true → isW R = true → R.hi ≤ r.e) → L.lo ≤ L.hi → R.lo ≤ R.hi →
        JF L R r.s r.e jL jR (attY L r R jL jR)) := by
  cases jL <;> cases jR <;> rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [attachWin, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;>
    refine ⟨rfl, rfl, fun tL tR => rfl, fun h1 h2 h3 h4 h5 h6 => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp_all [attY, Item.lo, Item.hi, isW]

/-- `classify`'s joined left (or right) word. -/
private def wJ (j : Bool) (L : Item d) : Option (WWord d) :=
  match j, L with
  | true, .wd x => some x
  | _, _ => none

/-- `classify`'s obstacle-join flag. -/
private def obJf (jL : Bool) (L : Item d) (jR : Bool) (R : Item d) : Bool :=
  (match jL, L with
    | true, .ob .. => true
    | _, _ => false) || (match jR, R with
    | true, .ob .. => true
    | _, _ => false)

private def r1f (r : Rec d) (wR : Option (WWord d)) : Rec d :=
  match wR with
  | some x => r.absorb x.toRec .R
  | none => r

private def r2f (r : Rec d) (wL : Option (WWord d)) : Rec d :=
  match wL with
  | some x => r.absorb x.toRec .L
  | none => r

private def Rsf (wR : Option (WWord d)) : List (Side d) :=
  match wR with
  | some x => x.st.sides
  | none => []

private def newStF (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) : Option (WSt d) :=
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

private theorem classify_eq (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d))
    (jL jR : Bool) (R : Item d) :
    classify L r mk sides jL jR R =
      if ((wJ jL L).any fun x => !x.st.unfinished) || ((wJ jR R).any fun x => x.st.unfinished)
      then none
      else if obJf jL L jR R then attachWin L (r2f (r1f r (wJ jR R)) (wJ jL L)) R jL jR
      else (newStF (mk || ((wJ jL L).any fun x => x.mrk) || ((wJ jR R).any fun x => x.st.isCP))
          (sides.length + (Rsf (wJ jR R)).length) (Rsf (wJ jR R) ++ sides.reverse)
          ((wJ jR R).bind fun x => x.st.cdPiv)).map fun st =>
        (if jL then [] else [L]) ++
          [Item.wd ⟨r2f (r1f r (wJ jR R)) (wJ jL L), st,
            mk || ((wJ jL L).any fun x => x.mrk) || ((wJ jR R).any fun x => x.st.isCP)⟩] ++
          (if jR then [] else [R]) := by
  cases jL <;> cases jR <;> cases L <;> cases R <;> rfl

private theorem wst_unf_shift (t : ℤ) (st : WSt d) : (st.shift t).unfinished = st.unfinished := by
  cases st <;> rfl

private theorem wst_isCP_shift (t : ℤ) (st : WSt d) : (st.shift t).isCP = st.isCP := by
  cases st <;> rfl

private theorem wst_cdPiv_shift (t : ℤ) (st : WSt d) :
    (st.shift t).cdPiv = st.cdPiv.map fun j => (j + t).toNat := by
  cases st <;> rfl

private theorem wst_sides_shift (t : ℤ) (st : WSt d) :
    (st.shift t).sides = st.sides.map (Side.shift t) := by
  cases st <;> rfl

private theorem wJ_shI {j : Bool} {L : Item d} {tL tw : ℤ} (h : j = true → isW L = true → tL = tw) :
    wJ j (shI tL L) = (wJ j L).map (WWord.shift tw) := by
  cases j <;> cases L <;> simp_all [wJ, shI, isW]

private theorem obJf_shI (jL : Bool) (L : Item d) (jR : Bool) (R : Item d) (tL tR : ℤ) :
    obJf jL (shI tL L) jR (shI tR R) = obJf jL L jR R := by
  cases jL <;> cases jR <;> cases L <;> cases R <;> rfl

private theorem r12_shift (t : ℤ) (r : Rec d) (wL wR : Option (WWord d)) :
    r2f (r1f (shR t r) (wR.map (WWord.shift t))) (wL.map (WWord.shift t)) =
      shR t (r2f (r1f r wR) wL) := by
  cases wL <;> cases wR <;> simp [r1f, r2f, shift_toRec, shR_absorb]

private theorem Rsf_shift (t : ℤ) (wR : Option (WWord d)) :
    Rsf (wR.map (WWord.shift t)) = (Rsf wR).map (Side.shift t) := by
  cases wR <;> simp [Rsf, shift_st, wst_sides_shift]

private theorem newStF_shift (t : ℤ) (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) :
    newStF μ s (ord.map (Side.shift t)) (cdj.map fun j => (j + t).toNat) =
      (newStF μ s ord cdj).map (WSt.shift t) := by
  unfold newStF
  rcases ord with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> cases cdj <;> split_ifs <;> simp [WSt.shift]

private theorem r12_facts {L R : Item d} {r : Rec d} {jL jR : Bool}
    (hLr : L.lo ≤ r.s) (hRr : r.e ≤ R.hi) (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi)
    (hLR : L.hi ≤ R.lo) :
    L.lo ≤ (r2f (r1f r (wJ jR R)) (wJ jL L)).s ∧ (r2f (r1f r (wJ jR R)) (wJ jL L)).e ≤ R.hi ∧
      (jL = true → isW L = true → (r2f (r1f r (wJ jR R)) (wJ jL L)).s ≤ L.lo) ∧
      (jR = true → isW R = true → R.hi ≤ (r2f (r1f r (wJ jR R)) (wJ jL L)).e) ∧
      (r2f (r1f r (wJ jR R)) (wJ jL L)).s ≤ r.s ∧ r.e ≤ (r2f (r1f r (wJ jR R)) (wJ jL L)).e := by
  cases jL <;> cases jR <;> cases L <;> cases R <;>
    simp only [wJ, r1f, r2f, Rec.absorb, Item.lo, Item.hi, isW, Bool.false_eq_true, false_implies,
      forall_const, true_and] at * <;> omega

private theorem obJf_L {jL jR : Bool} {L R : Item d} (h1 : jL = true) (h2 : isW L = false) :
    obJf jL L jR R = true := by
  subst h1; cases L <;> simp_all [obJf, isW]

private theorem obJf_R {jL jR : Bool} {L R : Item d} (h1 : jR = true) (h2 : isW R = false) :
    obJf jL L jR R = true := by
  subst h1; cases R <;> cases jL <;> cases L <;> simp_all [obJf, isW]

private theorem classify_sim {L R : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)}
    {jL jR : Bool} {win : List (Item d)} (h : classify L r mk sides jL jR R = some win)
    (hLr : L.lo ≤ r.s) (hRr : r.e ≤ R.hi) (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi)
    (hLR : L.hi ≤ R.lo) :
    ∃ Y, win = asm jL L Y jR R ∧ JF L R r.s r.e jL jR Y ∧
      ∀ tL tw tR : ℤ, (isW Y = false → tw = 0) → (jL = true → isW L = true → tL = tw) →
        (jR = true → isW R = true → tR = tw) →
        classify (shI tL L) (shR tw r) mk (sides.map (Side.shift tw)) jL jR (shI tR R) =
          some (asm jL (shI tL L) (shI tw Y) jR (shI tR R)) := by
  have hguard : ∀ (tw : ℤ),
      ((((wJ jL L).map (WWord.shift tw)).any fun x => !x.st.unfinished) ||
        (((wJ jR R).map (WWord.shift tw)).any fun x => x.st.unfinished)) =
      (((wJ jL L).any fun x => !x.st.unfinished) || ((wJ jR R).any fun x => x.st.unfinished)) := by
    intro tw
    cases wJ jL L <;> cases wJ jR R <;> simp only [Option.map, Option.any, shift_st, wst_unf_shift]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := r12_facts (jL := jL) (jR := jR) hLr hRr hL hR hLR
  rw [classify_eq] at h
  by_cases hg : (((wJ jL L).any fun x => !x.st.unfinished) ||
      ((wJ jR R).any fun x => x.st.unfinished)) = true
  · rw [if_pos hg] at h; exact absurd h (by simp)
  rw [if_neg hg] at h
  by_cases hob : obJf jL L jR R = true
  · -- attachment
    rw [if_pos hob] at h
    obtain ⟨hw, hY, hsh, hJF⟩ := attachWin_sim h
    refine ⟨_, hw, JF.mono (hJF f1 f2 f3 f4 hL hR) f5 f6, fun tL tw tR h0 hl hr => ?_⟩
    have htw := h0 hY
    subst htw
    rw [classify_eq, wJ_shI hl, wJ_shI hr, hguard, if_neg hg, obJf_shI, if_pos hob, r12_shift,
      shR_zero, hsh, shI_zero]
  · -- a word
    rw [if_neg hob] at h
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨.wd ⟨r2f (r1f r (wJ jR R)) (wJ jL L), st,
      mk || ((wJ jL L).any fun x => x.mrk) || ((wJ jR R).any fun x => x.st.isCP)⟩, rfl,
      ⟨f5, f6, ?_, ?_⟩, fun tL tw tR h0 hl hr => ?_⟩
    · intro h1
      refine ⟨?_, fun h2 => absurd (obJf_L h1 h2) hob⟩
      cases hLw : isW L
      · exact absurd (obJf_L h1 hLw) hob
      · exact f3 h1 hLw
    · intro h1
      refine ⟨?_, fun h2 => absurd (obJf_R h1 h2) hob⟩
      cases hRw : isW R
      · exact absurd (obJf_R h1 hRw) hob
      · exact f4 h1 hRw
    · rw [classify_eq, wJ_shI hl, wJ_shI hr, hguard, if_neg hg, obJf_shI, if_neg hob, r12_shift,
        Rsf_shift]
      have hord : (Rsf (wJ jR R)).map (Side.shift tw) ++ (sides.map (Side.shift tw)).reverse =
          (Rsf (wJ jR R) ++ sides.reverse).map (Side.shift tw) := by
        simp [List.map_reverse]
      have hcdj : (((wJ jR R).map (WWord.shift tw)).bind fun x => x.st.cdPiv) =
          ((wJ jR R).bind fun x => x.st.cdPiv).map fun j => (j + tw).toNat := by
        cases wJ jR R with
        | none => rfl
        | some x => simp [shift_st, wst_cdPiv_shift]
      have hmk : (((wJ jL L).map (WWord.shift tw)).any fun x => x.mrk) =
          ((wJ jL L).any fun x => x.mrk) := by
        cases wJ jL L <;> simp only [Option.map, Option.any, shift_mrk]
      have hcp : (((wJ jR R).map (WWord.shift tw)).any fun x => x.st.isCP) =
          ((wJ jR R).any fun x => x.st.isCP) := by
        cases wJ jR R <;> simp only [Option.map, Option.any, shift_st, wst_isCP_shift]
      rw [hord, hcdj, hmk, hcp, List.length_map, List.length_map, newStF_shift, hst]
      rfl

/-! ## 4. The simulation property of a branch list -/

/-- The compatibility of shifts `tL, tw, tR` of `L, w, R` with a branch whose window is
`asm jL L Y jR R`: positivity, joined items move together, attached words do not move, and the
gaps to the unjoined neighbours stay `> g`. -/
private structure Compat (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (jL jR : Bool)
    (Y : Item d) (tL tw tR : ℤ) : Prop where
  pw : 1 ≤ (w.s : ℤ) + tw
  pY : isW Y = true → 1 ≤ (Y.lo : ℤ) + tw
  oY : isW Y = false → tw = 0
  pL : PosI tL L
  pR : PosI tR R
  jl : jL = true → isW L = true → tL = tw
  jr : jR = true → isW R = true → tR = tw
  gl : jL = false → (shI tL L).hi + g < (shI tw Y).lo
  gr : jR = false → (shI tw Y).hi + g < (shI tR R).lo

/-- **The simulation property** of a branch list `out` of the stage on `(L, w, R)` against the
shifted branch lists `out' tL tw tR`: every branch has a window `asm jL L Y jR R`, and for every
compatible choice of shifts the shifted window is a branch of the shifted stage. -/
private def SimP (g : ℕ) (L : Item d) (w : WWord d) (R : Item d)
    (out : List (Option (List (Item d)))) (out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))) :
    Prop :=
  ∀ win, some win ∈ out → ∃ jL jR Y, win = asm jL L Y jR R ∧ JF L R w.s w.e jL jR Y ∧
    ∀ tL tw tR, Compat g L w R jL jR Y tL tw tR →
      some (asm jL (shI tL L) (shI tw Y) jR (shI tR R)) ∈ out' tL tw tR

private theorem SimP_append {g : ℕ} {L R : Item d} {w : WWord d} {o1 o2}
    {out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))}
    (h1 : SimP g L w R o1 out') (h2 : SimP g L w R o2 out') : SimP g L w R (o1 ++ o2) out' := by
  intro win h
  rcases List.mem_append.mp h with h | h
  · exact h1 win h
  · exact h2 win h

private theorem SimP_flatMap {α : Type} {g : ℕ} {L R : Item d} {w : WWord d} {l : List α}
    {F : α → List (Option (List (Item d)))} {out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))}
    (h : ∀ x ∈ l, SimP g L w R (F x) out') : SimP g L w R (l.flatMap F) out' := by
  intro win hw
  obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
  exact h x hx win hw

private theorem SimP_map {α : Type} {g : ℕ} {L R : Item d} {w : WWord d} {l : List α}
    {F : α → Option (List (Item d))} {out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))}
    (h : ∀ x ∈ l, SimP g L w R [F x] out') : SimP g L w R (l.map F) out' := by
  intro win hw
  obtain ⟨x, hx, hw⟩ := List.mem_map.mp hw
  exact h x hx win (by rw [hw]; exact List.mem_singleton_self _)

private theorem SimP_none {g : ℕ} {L R : Item d} {w : WWord d}
    {out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))} : SimP g L w R [none] out' := by
  intro win hw
  simp at hw

private theorem SimP_nil {g : ℕ} {L R : Item d} {w : WWord d}
    {out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))} : SimP g L w R [] out' := by
  intro win hw
  simp at hw

private theorem SimP_mono {g : ℕ} {L R : Item d} {w : WWord d} {out}
    {G out' : ℤ → ℤ → ℤ → List (Option (List (Item d)))} (h : SimP g L w R out G)
    (hsub : ∀ tL tw tR, 1 ≤ (w.s : ℤ) + tw → ∀ o ∈ G tL tw tR, o ∈ out' tL tw tR) :
    SimP g L w R out out' := by
  intro win hw
  obtain ⟨jL, jR, Y, h1, h2, h3⟩ := h win hw
  exact ⟨jL, jR, Y, h1, h2, fun tL tw tR hc => hsub tL tw tR hc.pw _ (h3 tL tw tR hc)⟩

/-- A branch that keeps both neighbours and the span. -/
private theorem fin_sim {g : ℕ} {L R : Item d} {w : WWord d} (r : Rec d) (st : WSt d) (mk : Bool)
    (hs : r.s = w.s) (he : r.e = w.e) :
    SimP g L w R [some [L, .wd ⟨r, st, mk⟩, R]]
      (fun tL tw tR => [some [shI tL L, .wd ⟨shR tw r, st.shift tw, mk⟩, shI tR R]]) := by
  intro win hw
  simp only [List.mem_singleton, Option.some.injEq] at hw
  subst hw
  refine ⟨false, false, .wd ⟨r, st, mk⟩, rfl, ⟨?_, ?_, ?_, ?_⟩, fun tL tw tR _ => ?_⟩
  · show r.s ≤ w.s; omega
  · show w.e ≤ r.e; omega
  · intro h; cases h
  · intro h; cases h
  · simp only [asm, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_singleton]
    rfl

/-! ## 5. Pairs -/

private theorem runL_sim {g n n' s0 h' : ℕ} {rl : Option (ℕ × ℕ)} {oL : ROut d} {tw : ℤ}
    (hoL : oL ∈ oList g n .L rl) (hrl : ∀ p b, rl = some (p, b) → s0 + b = p)
    (hpw : 1 ≤ (s0 : ℤ) + tw) (hn : n ≤ s0)
    (hn' : n' = (s0 + tw).toNat - (h' + 1))
    (hexh : ∀ a, oL = .exh a → n' = n)
    (hsuc : ∀ a x, oL = .succ a x → h' + g < (x.piv + tw).toNat ∧ h' + g < (s0 + tw).toNat ∧
      0 ≤ (x.piv : ℤ) + tw) :
    shO tw oL ∈ oList g n' .L (rl.map (shP tw)) := by
  rcases rl with _ | ⟨p, b⟩
  · simp only [oList, List.mem_singleton] at hoL
    subst hoL
    simp [oList, shO]
  · have hp := hrl p b rfl
    simp only [oList, Option.map_some, shP] at hoL ⊢
    rcases mem_runOut_L.mp hoL with ⟨a, ℓ, ha, rfl⟩ | ⟨hgb, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hsuc a _ rfl
      dsimp only at h1 h3
      refine mem_runOut_L.mpr (Or.inl ⟨a, ℓ, ?_, ?_⟩)
      · omega
      · simp only [shO, Side.shift, ROut.succ.injEq, Side.mk.injEq, true_and, and_true]
        omega
    · have := hexh _ rfl
      refine mem_runOut_L.mpr (Or.inr ⟨by omega, ?_⟩)
      simp only [shO, ROut.exh.injEq]
      omega

private theorem runR_sim {g n n' e0 l' : ℕ} {rr : Option (ℕ × ℕ)} {oR : ROut d} {tw : ℤ}
    (hoR : oR ∈ oList g n .R rr) (hrr : ∀ p b, rr = some (p, b) → p + b = e0)
    (hpe : ∀ p b, rr = some (p, b) → 0 ≤ (p : ℤ) + tw)
    (hn' : n' = l' - ((e0 + tw).toNat + 1))
    (hexh : ∀ a, oR = .exh a → n' = n)
    (hsuc : ∀ a x, oR = .succ a x → (x.piv + tw).toNat + g < l' ∧ (e0 + tw).toNat + g < l') :
    shO tw oR ∈ oList g n' .R (rr.map (shP tw)) := by
  rcases rr with _ | ⟨p, b⟩
  · simp only [oList, List.mem_singleton] at hoR
    subst hoR
    simp [oList, shO]
  · have hp := hrr p b rfl
    have hp' := hpe p b rfl
    simp only [oList, Option.map_some, shP] at hoR ⊢
    rcases mem_runOut_R.mp hoR with ⟨a, ℓ, ha, rfl⟩ | ⟨hgb, rfl⟩
    · obtain ⟨h1, h2⟩ := hsuc a _ rfl
      dsimp only at h1
      refine mem_runOut_R.mpr (Or.inl ⟨a, ℓ, ?_, ?_⟩)
      · omega
      · simp only [shO, Side.shift, ROut.succ.injEq, Side.mk.injEq, true_and, and_true]
        omega
    · have := hexh _ rfl
      refine mem_runOut_R.mpr (Or.inr ⟨by omega, ?_⟩)
      simp only [shO, ROut.exh.injEq]
      omega

private theorem runL_facts {g : ℕ} {L : Item d} {w : WWord d} {r : Rec d} {sides : List (Side d)}
    {rl : Option (ℕ × ℕ)} {oL : ROut d} (hoL : oL ∈ oList g (gapB L (.wd w)) .L rl)
    (hrl : ∀ p b, rl = some (p, b) → w.s + b = p) (hrs : r.s = w.s) (hLw : L.hi < w.s)
    (hL : L.lo ≤ L.hi) :
    L.lo ≤ (applyRun .L r sides oL).1.s ∧ (applyRun .L r sides oL).1.s ≤ r.s ∧
      (applyRun .L r sides oL).1.e = r.e ∧
      (∀ a y, oL = .succ a y → (applyRun .L r sides oL).1.s ≤ y.piv) ∧
      ((applyRun .L r sides oL).2.2 = true → ∃ a, oL = .exh a) ∧
      ((applyRun .L r sides oL).2.2 = false → ∀ a, oL ≠ .exh a) := by
  rcases rl with _ | ⟨p, b⟩
  · simp only [oList, List.mem_singleton] at hoL
    subst hoL
    refine ⟨?_, le_refl _, rfl, (fun a y h => by cases h), (fun h => by cases h),
      (fun _ a h => by cases h)⟩
    show L.lo ≤ r.s
    omega
  · have hp := hrl p b rfl
    simp only [oList] at hoL
    have hgap : gapB L (.wd w) = w.s - (L.hi + 1) := rfl
    rcases mem_runOut_L.mp hoL with ⟨a, ℓ, ha, rfl⟩ | ⟨hgb, rfl⟩
    · rw [hgap] at ha
      have hs : (applyRun .L r sides (.succ a ⟨p - (a + 1), ℓ⟩)).1.s = min r.s (p - (a + 1)) := rfl
      refine ⟨?_, ?_, rfl, ?_, (fun h => by cases h), (fun _ a' h => by cases h)⟩
      · rw [hs]; omega
      · rw [hs]; omega
      · intro a' y h
        cases h
        rw [hs]
        show min r.s (p - (a + 1)) ≤ p - (a + 1)
        omega
    · refine ⟨?_, le_refl _, rfl, (fun a y h => by cases h), fun _ => ⟨_, rfl⟩, (fun h => by cases h)⟩
      show L.lo ≤ r.s
      omega

private theorem runR_facts {g : ℕ} {R : Item d} {w : WWord d} {r : Rec d} {sides : List (Side d)}
    {rr : Option (ℕ × ℕ)} {oR : ROut d} (hoR : oR ∈ oList g (gapB (.wd w) R) .R rr)
    (hrr : ∀ p b, rr = some (p, b) → p + b = w.e ∧ w.s ≤ p) (hre : r.e = w.e)
    (hwR : w.e < R.lo) (hR : R.lo ≤ R.hi) :
    (applyRun .R r sides oR).1.e ≤ R.hi ∧ r.e ≤ (applyRun .R r sides oR).1.e ∧
      (applyRun .R r sides oR).1.s = r.s ∧
      (∀ a y, oR = .succ a y → y.piv ≤ (applyRun .R r sides oR).1.e) ∧
      ((applyRun .R r sides oR).2.2 = true → ∃ a, oR = .exh a) ∧
      ((applyRun .R r sides oR).2.2 = false → ∀ a, oR ≠ .exh a) := by
  rcases rr with _ | ⟨p, b⟩
  · simp only [oList, List.mem_singleton] at hoR
    subst hoR
    refine ⟨?_, le_refl _, rfl, (fun a y h => by cases h), (fun h => by cases h),
      (fun _ a h => by cases h)⟩
    show r.e ≤ R.hi
    omega
  · have hp := hrr p b rfl
    simp only [oList] at hoR
    have hgap : gapB (.wd w) R = R.lo - (w.e + 1) := rfl
    rcases mem_runOut_R.mp hoR with ⟨a, ℓ, ha, rfl⟩ | ⟨hgb, rfl⟩
    · rw [hgap] at ha
      have he : (applyRun .R r sides (.succ a ⟨p + a + 1, ℓ⟩)).1.e = max r.e (p + a + 1) := rfl
      refine ⟨?_, ?_, rfl, ?_, (fun h => by cases h), (fun _ a' h => by cases h)⟩
      · rw [he]; omega
      · rw [he]; omega
      · intro a' y h
        cases h
        rw [he]
        show p + a + 1 ≤ max r.e (p + a + 1)
        omega
    · refine ⟨?_, le_refl _, rfl, (fun a y h => by cases h), fun _ => ⟨_, rfl⟩, (fun h => by cases h)⟩
      show r.e ≤ R.hi
      omega

private theorem posI_wd {t : ℤ} {x : WWord d} (h : PosI t (.wd x)) : 1 ≤ (x.s : ℤ) + t := h x rfl

/-- **Pairs** (`doPair`): the run outcomes and the classification commute with compatible
shifts. -/
private theorem doPair_sim {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)}
    (hrs : r.s = w.s) (hre : r.e = w.e)
    (hrl : ∀ p b, rl = some (p, b) → w.s + b = p)
    (hrr : ∀ p b, rr = some (p, b) → p + b = w.e ∧ w.s ≤ p)
    (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi) (hw : w.s ≤ w.e) (hLw : L.hi < w.s)
    (hwR : w.e < R.lo) :
    SimP g L w R (doPair g L w R r sides rl rr)
      (fun tL tw tR => doPair g (shI tL L) (w.shift tw) (shI tR R) (shR tw r)
        (sides.map (Side.shift tw)) (rl.map (shP tw)) (rr.map (shP tw))) := by
  intro win hwin
  rw [doPair_eq] at hwin
  simp only [List.mem_flatMap, List.mem_map] at hwin
  obtain ⟨oL, hoL, oR, hoR, hcl⟩ := hwin
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := runL_facts (sides := sides) hoL hrl hrs hLw hL
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := runR_facts (r := (applyRun .L r sides oL).1)
    (sides := (applyRun .L r sides oL).2.1) hoR hrr (by rw [l3, hre]) hwR hR
  obtain ⟨Y, hwinY, hJF, hsh⟩ := classify_sim hcl (by rw [q3]; exact l1) q1 hL hR (by omega)
  refine ⟨_, _, Y, hwinY, JF.mono hJF (by rw [q3]; omega) (by omega), fun tL tw tR hc => ?_⟩
  have hYlo : (shI tw Y).lo = (Y.lo + tw).toNat := lo_shI tw Y hc.oY
  have hYhi : (shI tw Y).hi = (Y.hi + tw).toNat := hi_shI tw Y hc.oY
  have hYpos : 0 ≤ (Y.lo : ℤ) + tw := by
    cases hYw : isW Y
    · rw [hc.oY hYw]; omega
    · have := hc.pY hYw; omega
  have hpw := hc.pw
  beta_reduce
  rw [doPair_eq]
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨shO tw oL, ?_, shO tw oR, ?_, ?_⟩
  · -- the left run
    refine runL_sim (h' := (shI tL L).hi) hoL hrl hpw (Nat.sub_le _ _) rfl ?_ ?_
    · intro a ha
      have hj : (applyRun .L r sides oL).2.2 = true := by rw [ha]; rfl
      have hY := hJF.jl hj
      show (w.shift tw).s - ((shI tL L).hi + 1) = w.s - (L.hi + 1)
      rw [shift_s]
      cases hLw' : isW L
      · have h0 := hc.oY (hY.2 hLw')
        subst h0
        cases L with
        | ob a b att => simp [shI, Item.hi]
        | wd x => simp [isW] at hLw'
      · have h0 := hc.jl hj hLw'
        subst h0
        cases L with
        | ob a b att => simp [isW] at hLw'
        | wd x =>
          have := posI_wd hc.pL
          simp only [shI, Item.hi, Item.lo, shift_e] at hL hLw ⊢
          omega
    · intro a y hy
      have hj : (applyRun .L r sides oL).2.2 = false := by rw [hy]; rfl
      have hg := hc.gl hj
      have h4 := l4 a y hy
      rw [hYlo] at hg
      have hYs : Y.lo ≤ (applyRun .L r sides oL).1.s := by
        have := hJF.lo; rw [q3] at this; exact this
      refine ⟨by omega, by omega, by omega⟩
  · -- the right run
    refine runR_sim (l' := (shI tR R).lo) hoR (fun p b h => (hrr p b h).1)
      (fun p b h => by have := (hrr p b h).2; omega) rfl ?_ ?_
    · intro a ha
      have hj : (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 =
          true := by rw [ha]; rfl
      have hY := hJF.jr hj
      show (shI tR R).lo - ((w.shift tw).e + 1) = R.lo - (w.e + 1)
      rw [shift_e]
      cases hRw' : isW R
      · have h0 := hc.oY (hY.2 hRw')
        subst h0
        cases R with
        | ob a b att => simp [shI, Item.lo]
        | wd x => simp [isW] at hRw'
      · have h0 := hc.jr hj hRw'
        subst h0
        cases R with
        | ob a b att => simp [isW] at hRw'
        | wd x =>
          have := posI_wd hc.pR
          simp only [shI, Item.lo, shift_s] at hwR ⊢
          omega
    · intro a y hy
      have hj : (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 =
          false := by rw [hy]; rfl
      have hg := hc.gr hj
      have h4 := q4 a y hy
      rw [hYhi] at hg
      have hYe := hJF.hi
      refine ⟨by omega, by omega⟩
  · rw [applyRun_shift, applyRun_shift]
    exact hsh tL tw tR hc.oY hc.jl hc.jr

/-! ## 6. The (W7) telescope `doT` -/

private def plusO (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) : Option (List (Item d)) :=
  match R with
  | .ob _ b' att' =>
      some [L, .ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.sTp, .attach .R] } :: att')]
  | .wd x =>
      let r' := (({ r with hist := r.hist ++ [.sTp] } : Rec d)).absorb x.toRec .R
      match x.st with
      | .CO y z => some [L, .wd ⟨r', .CO y z, w.mrk || x.mrk⟩]
      | .CP y => some [L, .wd ⟨r', .CP y, true⟩]
      | .CD j => some [L, .wd ⟨r', .U2 j .M, w.mrk || x.mrk⟩]
      | _ => none

private def minusO (L : Item d) (R : Item d) (r : Rec d) (p : ℕ) : Option (List (Item d)) :=
  match L with
  | .ob a b att =>
      some [.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.sTm, .attach .L] }]), R]
  | .wd x =>
      if x.st.unfinished then
        some [.wd ⟨(({ r with hist := r.hist ++ [.sTm] } : Rec d)).absorb x.toRec .L,
          .U2 (p - 1) .F, x.mrk⟩, R]
      else none

private theorem doT_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    doT g L w R r p = (if gapB (.wd w) R = g then [plusO L w R r] else []) ++
      (if gapB L (.wd w) = g then [minusO L R r p] else []) := by
  rfl

private theorem shR_hist (t : ℤ) (r : Rec d) (h : List (Ev d)) :
    shR t { r with hist := h } = { shR t r with hist := h } := rfl

private theorem doT_sim {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hrs : r.s = w.s) (hre : r.e = w.e) (hp1 : w.s ≤ p)
    (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi) (hw : w.s ≤ w.e) (hLw : L.hi < w.s)
    (hwR : w.e < R.lo) :
    SimP g L w R (doT g L w R r p)
      (fun tL tw tR => doT g (shI tL L) (w.shift tw) (shI tR R) (shR tw r) ((p + tw).toNat)) := by
  rw [doT_eq]
  refine SimP_append ?_ ?_
  · -- T+
    intro win hwin
    split_ifs at hwin with hgap
    swap
    · simp at hwin
    simp only [List.mem_singleton] at hwin
    rcases R with ⟨a', b', att'⟩ | x
    · simp only [plusO, Option.some.injEq] at hwin
      subst hwin
      refine ⟨false, true, _, rfl, ⟨?_, ?_, (fun h => by cases h), fun _ => ⟨le_refl _, fun _ => rfl⟩⟩,
        fun tL tw tR hc => ?_⟩
      · show r.s ≤ w.s; omega
      · simp only [Item.hi, Item.lo] at hR hwR ⊢; omega
      · have h0 := hc.oY rfl
        subst h0
        beta_reduce
        rw [wword_shift_zero, shR_zero, shI_zero, doT_eq]
        refine List.mem_append_left _ ?_
        rw [if_pos (by simpa [shI] using hgap)]
        simp [plusO, shI, asm]
    · simp only [Item.lo, Item.hi] at hR hwR
      cases hxs : x.st <;> simp only [plusO, hxs, reduceCtorEq, Option.some.injEq] at hwin
      all_goals
        subst hwin
        refine ⟨false, true, _, rfl, ⟨?_, ?_, (fun h => by cases h),
          fun _ => ⟨?_, (fun h => by cases h)⟩⟩, fun tL tw tR hc => ?_⟩
        · show min r.s x.s ≤ w.s; omega
        · show w.e ≤ max r.e x.e; omega
        · show x.e ≤ max r.e x.e; omega
        · have h0 := hc.jr rfl rfl
          subst h0
          have hpw := hc.pw
          beta_reduce
          rw [doT_eq]
          refine List.mem_append_left _ ?_
          rw [if_pos ?_]
          · simp only [List.mem_singleton, plusO, shI, shift_st, hxs, WSt.shift, asm, shift_mk,
              shR_absorb, shR_hist, shift_toRec, shift_mrk, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.append_nil]
            rfl
          · show (x.s + tR).toNat - ((w.e + tR).toNat + 1) = g
            simp only [gapB, Item.lo, Item.hi] at hgap
            omega
  · -- T−
    intro win hwin
    split_ifs at hwin with hgap
    swap
    · simp at hwin
    simp only [List.mem_singleton] at hwin
    rcases L with ⟨a, b, att⟩ | x
    · simp only [minusO, Option.some.injEq] at hwin
      subst hwin
      simp only [Item.hi, Item.lo] at hL hLw
      refine ⟨true, false, _, rfl, ⟨?_, ?_, fun _ => ⟨le_refl _, fun _ => rfl⟩, (fun h => by cases h)⟩,
        fun tL tw tR hc => ?_⟩
      · show a ≤ w.s; omega
      · show w.e ≤ r.e; omega
      · have h0 := hc.oY rfl
        subst h0
        beta_reduce
        rw [wword_shift_zero, shR_zero, shI_zero, doT_eq]
        refine List.mem_append_right _ ?_
        rw [if_pos (by simpa [shI] using hgap)]
        simp [minusO, shI, asm]
    · simp only [Item.lo, Item.hi] at hL hLw
      simp only [minusO] at hwin
      by_cases hu : x.st.unfinished = true
      swap
      · rw [if_neg hu] at hwin; simp at hwin
      rw [if_pos hu] at hwin
      simp only [Option.some.injEq] at hwin
      subst hwin
      refine ⟨true, false, _, rfl, ⟨?_, ?_, fun _ => ⟨?_, (fun h => by cases h)⟩,
        (fun h => by cases h)⟩, fun tL tw tR hc => ?_⟩
      · show min r.s x.s ≤ w.s; omega
      · show w.e ≤ max r.e x.e; omega
      · show min r.s x.s ≤ x.s; omega
      · have h0 := hc.jl rfl rfl
        subst h0
        have hpw := hc.pw
        have hpY : 1 ≤ ((min r.s x.s : ℕ) : ℤ) + tL := hc.pY rfl
        beta_reduce
        rw [doT_eq]
        refine List.mem_append_right _ ?_
        rw [if_pos ?_]
        · have hp' : (((p - 1 : ℕ) : ℤ) + tL).toNat = (p + tL).toNat - 1 := by omega
          have hU2 : (WSt.U2 (p - 1) FM.F : WSt d).shift tL = .U2 ((((p - 1 : ℕ) : ℤ) + tL).toNat) .F :=
            rfl
          simp only [List.mem_singleton, minusO, shI, shift_st, wst_unf_shift, hu, ↓reduceIte,
            hU2, asm, shift_mk, shR_absorb, shR_hist, shift_toRec, shift_mrk,
            Bool.false_eq_true, List.cons_append, List.nil_append, hp']
          rfl
        · show (w.s + tL).toNat - ((x.e + tL).toNat + 1) = g
          simp only [gapB, Item.lo, Item.hi] at hgap
          omega

/-! ## 7. The scalar chain `doChain` -/

private def sdBranch (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) : List (Option (List (Item d))) :=
  let r' : Rec d := { r with hist := r.hist ++ [.sD x.1 x.2.1 x.2.2] }
  match x.1 with
  | ℓ₀ :: ℓ₁ :: _ => [some [L, .wd ⟨r', .CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩, w.mrk⟩, R]]
  | [ℓ] =>
      if x.2.1 then doPair g L w R r' [⟨p, ℓ⟩] (some (p, p - w.s)) none
      else doPair g L w R r' [⟨p, ℓ⟩] none (some (p, w.e - p))
  | [] => doPair g L w R r' [] (some (p, p - w.s)) (some (p, w.e - p))

private theorem doChain_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    doChain g L w R r p =
      [some [L, .wd ⟨{ r with hist := r.hist ++ [.sM] }, .CD p, w.mrk⟩, R]] ++
        (sdProducts d).flatMap (sdBranch g L w R r p) ++ doT g L w R r p := rfl

private theorem doChain_sim {g : ℕ} {L R : Item d} {w : WWord d} {r : Rec d} {p : ℕ}
    (hrs : r.s = w.s) (hre : r.e = w.e) (hp1 : w.s ≤ p) (hp2 : p ≤ w.e)
    (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi) (hw : w.s ≤ w.e) (hLw : L.hi < w.s)
    (hwR : w.e < R.lo) :
    SimP g L w R (doChain g L w R r p)
      (fun tL tw tR => doChain g (shI tL L) (w.shift tw) (shI tR R) (shR tw r)
        ((p + tw).toNat)) := by
  rw [doChain_eq]
  refine SimP_append (SimP_append ?_ ?_) ?_
  · refine SimP_mono (fin_sim _ _ _ hrs hre) ?_
    intro tL tw tR _ o ho
    rw [List.mem_singleton] at ho
    subst ho
    rw [doChain_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
  · refine SimP_flatMap fun x hx => ?_
    have hincl : ∀ tL tw tR : ℤ, ∀ o ∈ sdBranch g (shI tL L) (w.shift tw) (shI tR R) (shR tw r)
        ((p + tw).toNat) x,
        o ∈ doChain g (shI tL L) (w.shift tw) (shI tR R) (shR tw r) ((p + tw).toNat) := by
      intro tL tw tR o ho
      rw [doChain_eq]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ho⟩))
    rcases x with ⟨sl, bk, fw⟩
    rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · -- (back, forward)
      refine SimP_mono (doPair_sim (rl := some (p, p - w.s)) (rr := some (p, w.e - p)) hrs hre
        (fun p' b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
        (fun p' b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
        hL hR hw hLw hwR) ?_
      intro tL tw tR hpw o ho
      refine hincl tL tw tR o ?_
      have e1 : (p - w.s) = (p + tw).toNat - (w.s + tw).toNat := by omega
      have e2 : (w.e - p) = (w.e + tw).toNat - (p + tw).toNat := by omega
      simp only [Option.map_some, shP, List.map_nil, e1, e2] at ho
      exact ho
    · -- one side
      cases bk
      · refine SimP_mono (doPair_sim (rl := none) (rr := some (p, w.e - p)) hrs hre
          (fun p' b h => by cases h)
          (fun p' b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          hL hR hw hLw hwR) ?_
        · intro tL tw tR hpw o ho
          refine hincl tL tw tR o ?_
          have e2 : (w.e - p) = (w.e + tw).toNat - (p + tw).toNat := by omega
          simp only [Option.map_some, Option.map_none, shP, List.map_cons, List.map_nil, e2] at ho
          exact ho
      · refine SimP_mono (doPair_sim (rl := some (p, p - w.s)) (rr := none) hrs hre
          (fun p' b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          (fun p' b h => by cases h)
          hL hR hw hLw hwR) ?_
        · intro tL tw tR hpw o ho
          refine hincl tL tw tR o ?_
          have e1 : (p - w.s) = (p + tw).toNat - (w.s + tw).toNat := by omega
          simp only [Option.map_some, Option.map_none, shP, List.map_cons, List.map_nil, e1] at ho
          exact ho
    · -- two sides
      refine SimP_mono (fin_sim _ _ _ hrs hre) ?_
      intro tL tw tR _ o ho
      refine hincl tL tw tR o ?_
      rw [List.mem_singleton] at ho
      subst ho
      exact List.mem_singleton.mpr rfl
  · exact SimP_mono (doT_sim hrs hre hp1 hL hR hw hLw hwR) fun tL tw tR _ o ho => by
      rw [doChain_eq]; exact List.mem_append_right _ ho

/-! ## 8. One stage -/

/-- The stage record with events `es` and working intervals `wi`. -/
private def evR (w : WWord d) (es : List (Ev d)) (wi : List (ℕ × ℕ)) : Rec d :=
  { w.toRec with stg := w.stg + 1, hist := w.hist ++ es, wint := w.wint ++ wi }

private def finO (L R : Item d) (r : Rec d) (st : WSt d) (mk : Bool) : Option (List (Item d)) :=
  some [L, .wd ⟨r, st, mk⟩, R]

/-- `stageAt` with the record of the stage written as `evR`. -/
private def stageF (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) :
    Bool → WSt d → List (Option (List (Item d)))
  | true, .U1 x => [finO L R (evR w [.rowA] []) (.CP x) true]
  | true, .U3 x _ => [finO L R (evR w [.rowA] []) (.CP x) true]
  | false, .U1 x =>
      doChain g L w R (evR w [.rowB0] []) x.piv ++
      ((sidesRange d w.s (w.e + 1 - w.s)).filter (fun y => decide (y ≠ x))).map (fun y =>
        finO L R (evR w [.rowB1 (y.piv - w.s) y.lab] [(w.s, w.e)]) (.CO x y) false) ++
      doPair g L w R (evR w [.rowB2] []) [x] (some (w.s, 0)) none ++
      doPair g L w R (evR w [.rowB3] []) [x] none (some (w.e, 0))
  | false, .U2 i Lf =>
      (match Lf with
        | .M => [finO L R (evR w [.rowC0] []) (.CD i) false]
        | .F => doChain g L w R (evR w [.rowC0] []) i) ++
      (match Lf with
        | .M =>
            ((labels d).flatMap fun ℓ => (sidesRange d w.s (i - w.s)).map fun y =>
              finO L R (evR w [.rowC1 ℓ (y.piv - w.s) y.lab] [(w.s, i)]) (.CO ⟨i, ℓ⟩ y) false) ++
            (labels d).flatMap (fun ℓ =>
              doPair g L w R (evR w [.rowC2 ℓ] []) [⟨i, ℓ⟩] (some (w.s, 0)) none)
        | .F => []) ++
      (sidesRange d w.s (i - w.s)).flatMap (fun y =>
        doPair g L w R (evR w [.rowC3 (y.piv - w.s) y.lab] [(w.s, i)]) [y] none (some (i, w.e - i))) ++
      doPair g L w R (evR w [.rowC4] []) [] (some (w.s, 0)) (some (i, w.e - i))
  | true, .U2 i Lf =>
      (match Lf with
        | .M => (labels d).map fun ℓ => finO L R (evR w [.rowD1 ℓ] []) (.CP ⟨i, ℓ⟩) true
        | .F => []) ++
      doPair g L w R (evR w [.rowD2] []) [] none (some (i, w.e - i))
  | false, .U3 x i =>
      (labels d).map (fun ℓ => finO L R (evR w [.rowE1 ℓ] []) (.CO x ⟨i, ℓ⟩) false) ++
      doPair g L w R (evR w [.rowE2] []) [x] none (some (i, w.e - i))
  | _, _ => [none]

private theorem stageAt_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) :
    stageAt g L w R = stageF g L w R w.mrk w.st := by
  rcases w with ⟨r, st, mk⟩
  cases mk <;> rcases st with x | ⟨i, Lf⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i <;> (try cases Lf) <;> rfl

private theorem mem_sidesRange {a n : ℕ} {y : Side d} :
    y ∈ sidesRange d a n ↔ a ≤ y.piv ∧ y.piv < a + n := by
  unfold sidesRange labels
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, List.mem_range'_1]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, ℓ, rfl⟩
    exact ⟨h1, h2⟩
  · intro h
    exact ⟨y.piv, h, y.lab, rfl⟩

private theorem mem_labels (ℓ : Fin (d - 1)) : ℓ ∈ labels d := List.mem_finRange ℓ

private theorem side_shift_inj {x y : Side d} {t : ℤ} (hx : 0 ≤ (x.piv : ℤ) + t)
    (hy : 0 ≤ (y.piv : ℤ) + t) (h : x.shift t = y.shift t) : x = y := by
  rcases x with ⟨p, ℓ⟩
  rcases y with ⟨q, ℓ'⟩
  simp only [Side.shift, Side.mk.injEq] at h hx hy ⊢
  exact ⟨by omega, h.2⟩

private theorem rrI {w : WWord d} {i : ℕ} {tw : ℤ} (hpw : 1 ≤ (w.s : ℤ) + tw) (hi : w.s ≤ i) :
    (some (i, w.e - i)).map (shP tw) = some ((i + tw).toNat, (w.shift tw).e - (i + tw).toNat) := by
  simp only [Option.map_some, shP, Option.some.injEq, Prod.mk.injEq, true_and, shift_e]
  omega

private theorem ev_shift0 (t : ℤ) (w : WWord d) (es : List (Ev d)) :
    shR t (evR w es []) = evR (w.shift t) es [] := by
  simp only [shR, evR, List.map_append, List.map_nil]
  rfl

private theorem ev_shift1 (t : ℤ) (w : WWord d) (es : List (Ev d)) (a b : ℕ) :
    shR t (evR w es [(a, b)]) = evR (w.shift t) es [((a + t).toNat, (b + t).toNat)] := by
  simp only [shR, evR, List.map_append, List.map_cons, List.map_nil]
  rfl

/-- `stageF` (hence `stageAt`) has the simulation property. -/
private theorem stageF_sim {g : ℕ} {L R : Item d} {w : WWord d}
    (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi) (hw : w.s ≤ w.e) (hLw : L.hi < w.s)
    (hwR : w.e < R.lo) (hst : w.StPos) :
    SimP g L w R (stageF g L w R w.mrk w.st)
      (fun tL tw tR => stageF g (shI tL L) (w.shift tw) (shI tR R) w.mrk (w.st.shift tw)) := by
  unfold WWord.StPos at hst
  have hws : ∀ tw : ℤ, (w.shift tw).s = (w.s + tw).toNat := fun _ => rfl
  have hwe : ∀ tw : ℤ, (w.shift tw).e = (w.e + tw).toNat := fun _ => rfl
  generalize w.mrk = mk
  generalize w.st = st at hst ⊢
  rcases st with x | ⟨i, Lf⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  · -- U1
    cases mk
    · -- row B
      simp only [stageF, WSt.shift]
      refine SimP_append (SimP_append (SimP_append ?_ ?_) ?_) ?_
      · refine SimP_mono (doChain_sim rfl rfl hst.1 hst.2 hL hR hw hLw hwR) ?_
        intro tL tw tR _ o ho
        rw [ev_shift0] at ho
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ho))
      · refine SimP_map fun y hy => ?_
        rw [List.mem_filter, mem_sidesRange, decide_eq_true_eq] at hy
        refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
        intro tL tw tR hpw o ho
        rw [List.mem_singleton] at ho
        subst ho
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        refine List.mem_map.mpr ⟨y.shift tw, ?_, ?_⟩
        · rw [List.mem_filter, mem_sidesRange, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, fun h => hy.2 (side_shift_inj (by omega) (by omega) h)⟩
          · simp only [Side.shift, hws]; omega
          · simp only [Side.shift, hws, hwe]; omega
        · have e1 : (y.shift tw).piv - (w.shift tw).s = y.piv - w.s := by
            simp only [Side.shift, hws]; omega
          rw [e1, ev_shift1]
          rfl
      · refine SimP_mono (doPair_sim rfl rfl
          (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          (fun p b h => by cases h) hL hR hw hLw hwR) ?_
        intro tL tw tR _ o ho
        rw [ev_shift0] at ho
        exact List.mem_append_left _ (List.mem_append_right _ ho)
      · refine SimP_mono (doPair_sim rfl rfl (fun p b h => by cases h)
          (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          hL hR hw hLw hwR) ?_
        intro tL tw tR _ o ho
        rw [ev_shift0] at ho
        exact List.mem_append_right _ ho
    · -- row A
      simp only [stageF, WSt.shift]
      refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
      intro tL tw tR _ o ho
      rw [List.mem_singleton] at ho
      subst ho
      rw [ev_shift0]
      exact List.mem_singleton.mpr rfl
  · -- U2
    cases mk
    · -- row C
      cases Lf
      · -- F
        simp only [stageF, WSt.shift]
        refine SimP_append (SimP_append (SimP_append ?_ SimP_nil) ?_) ?_
        · refine SimP_mono (doChain_sim rfl rfl hst.1 hst.2 hL hR hw hLw hwR) ?_
          intro tL tw tR _ o ho
          rw [ev_shift0] at ho
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ho))
        · refine SimP_flatMap fun y hy => ?_
          rw [mem_sidesRange] at hy
          refine SimP_mono (doPair_sim rfl rfl (fun p b h => by cases h)
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            hL hR hw hLw hwR) ?_
          intro tL tw tR hpw o ho
          have e1 : y.piv - w.s = (y.shift tw).piv - (w.shift tw).s := by
            simp only [Side.shift, hws]; omega
          rw [ev_shift1, rrI hpw hst.1, e1] at ho
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨y.shift tw, ?_, ho⟩))
          rw [mem_sidesRange]
          simp only [Side.shift, hws]
          omega
        · refine SimP_mono (doPair_sim rfl rfl
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            hL hR hw hLw hwR) ?_
          intro tL tw tR hpw o ho
          rw [ev_shift0, rrI hpw hst.1] at ho
          exact List.mem_append_right _ ho
      · -- M
        simp only [stageF, WSt.shift]
        refine SimP_append (SimP_append (SimP_append ?_ (SimP_append ?_ ?_)) ?_) ?_
        · refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
          intro tL tw tR _ o ho
          rw [List.mem_singleton] at ho
          subst ho
          rw [ev_shift0]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_singleton.mpr rfl)))
        · refine SimP_flatMap fun ℓ _ => SimP_map fun y hy => ?_
          rw [mem_sidesRange] at hy
          refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
          intro tL tw tR hpw o ho
          rw [List.mem_singleton] at ho
          subst ho
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_left _ ?_)))
          refine List.mem_flatMap.mpr ⟨ℓ, mem_labels ℓ, List.mem_map.mpr ⟨y.shift tw, ?_, ?_⟩⟩
          · rw [mem_sidesRange]
            simp only [Side.shift, hws]
            omega
          · have e1 : (y.shift tw).piv - (w.shift tw).s = y.piv - w.s := by
              simp only [Side.shift, hws]; omega
            rw [e1, ev_shift1]
            rfl
        · refine SimP_flatMap fun ℓ _ => ?_
          refine SimP_mono (doPair_sim rfl rfl
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            (fun p b h => by cases h) hL hR hw hLw hwR) ?_
          intro tL tw tR _ o ho
          rw [ev_shift0] at ho
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ℓ, mem_labels ℓ, ho⟩))))
        · refine SimP_flatMap fun y hy => ?_
          rw [mem_sidesRange] at hy
          refine SimP_mono (doPair_sim rfl rfl (fun p b h => by cases h)
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            hL hR hw hLw hwR) ?_
          intro tL tw tR hpw o ho
          have e1 : y.piv - w.s = (y.shift tw).piv - (w.shift tw).s := by
            simp only [Side.shift, hws]; omega
          rw [ev_shift1, rrI hpw hst.1, e1] at ho
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨y.shift tw, ?_, ho⟩))
          rw [mem_sidesRange]
          simp only [Side.shift, hws]
          omega
        · refine SimP_mono (doPair_sim rfl rfl
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
            hL hR hw hLw hwR) ?_
          intro tL tw tR hpw o ho
          rw [ev_shift0, rrI hpw hst.1] at ho
          exact List.mem_append_right _ ho
    · -- row D
      have hD2 : SimP g L w R (doPair g L w R (evR w [.rowD2] []) [] none (some (i, w.e - i)))
          (fun tL tw tR => stageF g (shI tL L) (w.shift tw) (shI tR R) true
            ((WSt.U2 i Lf).shift tw)) := by
        refine SimP_mono (doPair_sim rfl rfl (fun p b h => by cases h)
          (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          hL hR hw hLw hwR) ?_
        intro tL tw tR hpw o ho
        rw [ev_shift0, rrI hpw hst.1] at ho
        simp only [stageF, WSt.shift]
        exact List.mem_append_right _ ho
      cases Lf
      · simp only [stageF, WSt.shift] at hD2 ⊢
        exact SimP_append SimP_nil hD2
      · simp only [stageF, WSt.shift] at hD2 ⊢
        refine SimP_append ?_ hD2
        refine SimP_map fun ℓ _ => ?_
        refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
        intro tL tw tR _ o ho
        rw [List.mem_singleton] at ho
        subst ho
        refine List.mem_append_left _ (List.mem_map.mpr ⟨ℓ, mem_labels ℓ, ?_⟩)
        rw [ev_shift0]
        rfl
  · -- U3
    cases mk
    · -- row E
      simp only [stageF, WSt.shift]
      refine SimP_append ?_ ?_
      · refine SimP_map fun ℓ _ => ?_
        refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
        intro tL tw tR _ o ho
        rw [List.mem_singleton] at ho
        subst ho
        refine List.mem_append_left _ (List.mem_map.mpr ⟨ℓ, mem_labels ℓ, ?_⟩)
        rw [ev_shift0]
        rfl
      · refine SimP_mono (doPair_sim rfl rfl (fun p b h => by cases h)
          (fun p b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
          hL hR hw hLw hwR) ?_
        intro tL tw tR hpw o ho
        rw [ev_shift0, rrI hpw (by omega)] at ho
        exact List.mem_append_right _ ho
    · -- row A
      simp only [stageF, WSt.shift]
      refine SimP_mono (fin_sim _ _ _ rfl rfl) ?_
      intro tL tw tR _ o ho
      rw [List.mem_singleton] at ho
      subst ho
      rw [ev_shift0]
      exact List.mem_singleton.mpr rfl
  · cases mk <;> exact SimP_none
  · cases mk <;> exact SimP_none
  · cases mk <;> exact SimP_none

private theorem stageAt_sim {g : ℕ} {L R : Item d} {w : WWord d}
    (hL : L.lo ≤ L.hi) (hR : R.lo ≤ R.hi) (hw : w.s ≤ w.e) (hLw : L.hi < w.s)
    (hwR : w.e < R.lo) (hst : w.StPos) :
    SimP g L w R (stageAt g L w R)
      (fun tL tw tR => stageAt g (shI tL L) (w.shift tw) (shI tR R)) := by
  rw [stageAt_eq]
  refine SimP_mono (stageF_sim hL hR hw hLw hwR hst) ?_
  intro tL tw tR _ o ho
  rw [stageAt_eq, shift_mrk, shift_st]
  exact ho

/-! ## 9. Configurations: the focus, lists, the gap rule -/

private theorem decomp3 {c : List (Item d)} {k : ℕ} {A B C : Item d} (hA : c[k]? = some A)
    (hB : c[k + 1]? = some B) (hC : c[k + 2]? = some C) :
    c = c.take k ++ A :: B :: C :: c.drop (k + 3) := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hA
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hB
  obtain ⟨h3, e3⟩ := List.getElem?_eq_some_iff.mp hC
  conv_lhs => rw [← List.take_append_drop k c]
  congr 1
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3, e1,
    e2, e3]

private theorem focus_spec {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) :
    c = pre ++ L :: .wd w :: R :: suf ∧ w.st.unfinished = true ∧
      ∀ it ∈ R :: suf, it.isUnf = false := by
  unfold focus at h
  rcases hf : c.reverse.findIdx? Item.isUnf with _ | j
  · rw [hf] at h; cases h
  rw [hf] at h
  obtain ⟨hj, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  rw [List.length_reverse] at hj
  simp only at h
  split at h
  next k' w' R' hk hw' hR' =>
    split at h
    next L' hL' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rw [hk] at hw' hR'
      have hR'' : c[k' + 2]? = some R' := hR'
      have hc := decomp3 hL' hw' hR''
      have hlen : (c.take k').length = k' := by
        rw [List.length_take]
        have := (List.getElem?_eq_some_iff.mp hL').1
        omega
      refine ⟨by rw [hk]; exact hc, ?_, ?_⟩
      · obtain ⟨hj2, hpj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        have e : c[c.length - 1 - j]? = some (Item.wd w') := by rw [hk]; exact hw'
        obtain ⟨hb, e2⟩ := List.getElem?_eq_some_iff.mp e
        rw [List.getElem_reverse] at hpj
        rw [e2] at hpj
        exact hpj
      · intro it hit
        rw [hk] at hit
        have hit' : it ∈ R' :: c.drop (k' + 3) := hit
        have hrev : c.reverse = (R' :: c.drop (k' + 3)).reverse ++ (Item.wd w' :: L' :: (c.take k').reverse) := by
          conv_lhs => rw [hc]
          simp
        rw [hrev, List.findIdx?_append] at hf
        have hlc : c.length = k' + 3 + (c.drop (k' + 3)).length := by
          conv_lhs => rw [hc]
          simp only [List.length_append, List.length_cons, hlen]
          omega
        cases hA : ((R' :: c.drop (k' + 3)).reverse).findIdx? Item.isUnf with
        | none =>
          have := List.findIdx?_eq_none_iff.mp hA it (List.mem_reverse.mpr hit')
          simpa using this
        | some j₀ =>
          rw [hA, Option.some_or] at hf
          obtain ⟨hj₀, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hA
          simp only [List.length_reverse, List.length_cons] at hj₀
          simp only [Option.some.injEq] at hf
          omega
    next => cases h
  next => cases h

private theorem focus_of {pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (hw : w.st.unfinished = true) (hrest : ∀ it ∈ R :: suf, it.isUnf = false) :
    focus (pre ++ L :: .wd w :: R :: suf) = some (pre, L, w, R, suf) := by
  have hfind : (pre ++ L :: .wd w :: R :: suf).reverse.findIdx? Item.isUnf =
      some (suf.length + 1) := by
    have e : (pre ++ L :: .wd w :: R :: suf).reverse =
        (R :: suf).reverse ++ (Item.wd w :: L :: pre.reverse) := by simp
    rw [e, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr, List.findIdx?_cons]
    · simp [Item.isUnf, hw]
    · intro x hx
      simpa using hrest x (List.mem_reverse.mp hx)
  unfold focus
  simp only [hfind]
  have hk : (pre ++ L :: Item.wd w :: R :: suf).length - 1 - (suf.length + 1) = pre.length + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  simp only [hk]
  have h1 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1]? = some (Item.wd w) := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have h2 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1 + 1]? = some R := by
    rw [List.getElem?_append_right (by omega)]
    rw [show pre.length + 1 + 1 - pre.length = 2 by omega]
    rfl
  have h3 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length]? = some L := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simp only [h1, h2, h3]
  have h4 : (pre ++ L :: Item.wd w :: R :: suf).take pre.length = pre := by simp
  have h5 : (pre ++ L :: Item.wd w :: R :: suf).drop (pre.length + 1 + 2) = suf := by
    rw [show pre ++ L :: Item.wd w :: R :: suf = (pre ++ [L, Item.wd w, R]) ++ suf by simp,
      List.drop_left' (by simp)]
  rw [h4, h5]

private theorem forall₂_append_split {α β : Type} {Rl : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m : List β}, List.Forall₂ Rl (l₁ ++ l₂) m →
      ∃ m₁ m₂, m = m₁ ++ m₂ ∧ List.Forall₂ Rl l₁ m₁ ∧ List.Forall₂ Rl l₂ m₂
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | a :: l₁, l₂, m, h => by
    obtain ⟨b, m', hab, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨m₁, m₂, rfl, h1, h2⟩ := forall₂_append_split h'
    exact ⟨b :: m₁, m₂, rfl, .cons hab h1, h2⟩

private theorem forall₂_asm {jL jR : Bool} {L Y R : Item d} {win' : List (Item d)}
    (h : List.Forall₂ ShI (asm jL L Y jR R) win') :
    ∃ L₁ Y₁ R₁, win' = asm jL L₁ Y₁ jR R₁ ∧ (jL = false → ShI L L₁) ∧ ShI Y Y₁ ∧
      (jR = false → ShI R R₁) := by
  cases jL <;> cases jR <;>
    simp only [asm, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      ] at h
  · rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩
    exact ⟨_, _, _, rfl, fun _ => h1, h2, fun _ => h3⟩
  · rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
    exact ⟨_, _, R, rfl, fun _ => h1, h2, (fun h => by cases h)⟩
  · rcases h with _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩
    exact ⟨L, _, _, rfl, (fun h => by cases h), h2, fun _ => h3⟩
  · rcases h with _ | ⟨h2, _ | _⟩
    exact ⟨L, _, R, rfl, (fun h => by cases h), h2, (fun h => by cases h)⟩

private theorem ShI.isUnf {it it' : Item d} (h : ShI it it') : it'.isUnf = it.isUnf := by
  obtain ⟨t, -, rfl⟩ := h
  exact isUnf_shI t it

private theorem forall₂_unf {l l' : List (Item d)} (h : List.Forall₂ ShI l l') :
    (∀ it ∈ l, it.isUnf = false) → ∀ it ∈ l', it.isUnf = false := by
  induction h with
  | nil => intro _ it hit; cases hit
  | cons hab _ ih =>
    intro hl it hit
    rcases List.mem_cons.mp hit with rfl | hit
    · rw [hab.isUnf]; exact hl _ List.mem_cons_self
    · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) it hit

private theorem forall₂_unfAny {l l' : List (Item d)} (h : List.Forall₂ ShI l l') :
    unfinishedAny l' = unfinishedAny l := by
  unfold unfinishedAny
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.any_cons, hab.isUnf, ih]

private theorem gapRule_iff {g : ℕ} :
    ∀ {l : List (Item d)}, GapRule g l ↔ List.IsChain (fun A B : Item d => A.hi + g < B.lo) l
  | [] => by simp [GapRule]
  | [_] => by simp [GapRule]
  | A :: B :: l => by
    rw [List.isChain_cons_cons, ← gapRule_iff]
    rfl

/-- A shift of `Y` normalized to `0` on obstacles. -/
private theorem ShI.norm {Y Y₁ : Item d} (h : ShI Y Y₁) :
    ∃ tw : ℤ, (isW Y = true → 1 ≤ (Y.lo : ℤ) + tw) ∧ (isW Y = false → tw = 0) ∧ Y₁ = shI tw Y := by
  obtain ⟨t, hp, rfl⟩ := h
  cases Y with
  | ob a b att => exact ⟨0, (fun h => by cases h), fun _ => rfl, rfl⟩
  | wd x => exact ⟨t, fun _ => hp x rfl, (fun h => by cases h), rfl⟩

private theorem posI_lo {t : ℤ} {L : Item d} (h : PosI t L) (hw : isW L = true) :
    1 ≤ (L.lo : ℤ) + t := by
  cases L with
  | ob a b att => cases hw
  | wd x => exact h x rfl

private theorem lo_wd (x : WWord d) : (Item.wd x).lo = x.s := rfl
private theorem hi_wd (x : WWord d) : (Item.wd x).hi = x.e := rfl
private theorem lo_ob (a b : ℕ) (att : List (Rec d)) : (Item.ob a b att).lo = a := rfl
private theorem hi_ob (a b : ℕ) (att : List (Rec d)) : (Item.ob a b att).hi = b := rfl

private theorem asm_chain {Rl : Item d → Item d → Prop} {jL jR : Bool} {L₁ Y R₁ : Item d}
    (h : List.IsChain Rl (asm jL L₁ Y jR R₁)) :
    (jL = false → Rl L₁ Y) ∧ (jR = false → Rl Y R₁) := by
  cases jL <;> cases jR <;>
    simp_all [asm, List.isChain_cons_cons]

private theorem asm_head (jL jR : Bool) (L₁ Y R₁ : Item d) :
    (asm jL L₁ Y jR R₁).head? = some (if jL then Y else L₁) := by
  cases jL <;> cases jR <;> rfl

private theorem asm_last (jL jR : Bool) (L₁ Y R₁ : Item d) :
    (asm jL L₁ Y jR R₁).getLast? = some (if jR then Y else R₁) := by
  cases jL <;> cases jR <;> rfl

private theorem asm_congr {jL jR : Bool} {L₁ L' Y R₁ R' : Item d} (hL : jL = false → L₁ = L')
    (hR : jR = false → R₁ = R') : asm jL L₁ Y jR R₁ = asm jL L' Y jR R' := by
  cases jL <;> cases jR <;> simp_all [asm]

private theorem lo_shI' {t tw : ℤ} {L : Item d} (h1 : isW L = true → t = tw)
    (h2 : isW L = false → tw = 0) : (shI t L).lo = (L.lo + tw).toNat := by
  cases L with
  | ob a b att => simp [isW] at h2; subst h2; simp [shI, Item.lo]
  | wd x => simp [isW] at h1; subst h1; rfl

private theorem hi_shI' {t tw : ℤ} {L : Item d} (h1 : isW L = true → t = tw)
    (h2 : isW L = false → tw = 0) : (shI t L).hi = (L.hi + tw).toNat := by
  cases L with
  | ob a b att => simp [isW] at h2; subst h2; simp [shI, Item.hi]
  | wd x => simp [isW] at h1; subst h1; rfl

/-- A shift choice for a neighbour: read off from the window if the neighbour is kept, equal to
the word's shift if it was joined. -/
private theorem nbr_shift {jL : Bool} {L L₁ Y : Item d} {tw : ℤ}
    (hL₁ : jL = false → ShI L L₁) (hjl : jL = true → Y.lo ≤ L.lo ∧ (isW L = false → isW Y = false))
    (hpY : isW Y = true → 1 ≤ (Y.lo : ℤ) + tw) (hoY : isW Y = false → tw = 0)
    (hpos : ∀ x, L = .wd x → 1 ≤ x.s) :
    ∃ tL, PosI tL L ∧ (jL = true → isW L = true → tL = tw) ∧ (jL = false → L₁ = shI tL L) ∧
      (jL = true → isW L = false → tw = 0) := by
  cases jL
  · obtain ⟨t, hp, rfl⟩ := hL₁ rfl
    exact ⟨t, hp, (fun h => by cases h), fun _ => rfl, (fun h => by cases h)⟩
  · obtain ⟨h1, h2⟩ := hjl rfl
    refine ⟨tw, fun x hx => ?_, fun _ _ => rfl, (fun h => by cases h), fun _ h => hoY (h2 h)⟩
    subst hx
    cases hY : isW Y
    · have := hoY hY; have := hpos x rfl; rw [lo_wd] at h1; omega
    · have := hpY hY; rw [lo_wd] at h1; omega

/-- **The backward step**: a compatible shift of the next configuration lifts to a shift of the
current one, and the shifted next configuration is a stage of the shifted current one. -/
private theorem step_sim {g : ℕ} {c c₂ c₂' : List (Item d)} (hinv : Inv g c)
    (hs : some c₂ ∈ step g c) (hF : List.Forall₂ ShI c₂ c₂') (hG : GapRule g c₂') :
    ∃ c', List.Forall₂ ShI c c' ∧ GapRule g c' ∧ some c₂' ∈ step g c' := by
  unfold step at hs
  by_cases hu : unfinishedAny c = true
  swap
  · rw [if_neg hu] at hs; simp at hs
  rw [if_pos hu] at hs
  rcases hfoc : focus c with _ | ⟨pre, L, w, R, suf⟩
  · rw [hfoc] at hs; simp at hs
  rw [hfoc] at hs
  obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hs
  cases o with
  | none => simp at hoe
  | some win =>
  simp only [Option.map_some, Option.some.injEq] at hoe
  subst hoe
  obtain ⟨hc, hwu, hrest⟩ := focus_spec hfoc
  -- facts from the invariant
  have hgc := gapRule_iff.mp hinv.gap
  rw [hc] at hgc
  have hw3 := (List.isChain_append.mp hgc).2.1
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hw3
  obtain ⟨hLw, hwR, -⟩ := hw3
  rw [lo_wd] at hLw
  rw [hi_wd] at hwR
  have hmem : ∀ it ∈ L :: Item.wd w :: R :: suf, it ∈ c := fun it hit => by
    rw [hc]; exact List.mem_append_right _ hit
  have hLl := hinv.lohi L (hmem L (by simp))
  have hRl := hinv.lohi R (hmem R (by simp))
  have hwl : w.s ≤ w.e := hinv.lohi (.wd w) (hmem _ (by simp))
  have hwp := hinv.pos w (mem_words (hmem _ (by simp)))
  have hpL : ∀ x, L = .wd x → 1 ≤ x.s := fun x hx =>
    (hinv.pos x (mem_words (by rw [← hx]; exact hmem L (by simp)))).1
  have hpR : ∀ x, R = .wd x → 1 ≤ x.s := fun x hx =>
    (hinv.pos x (mem_words (by rw [← hx]; exact hmem R (by simp)))).1
  -- the simulation of the stage
  obtain ⟨jL, jR, Y, rfl, hJF, hsim⟩ :=
    stageAt_sim (g := g) hLl hRl hwl (by omega) (by omega) hwp.2 win ho
  -- the shifted window
  obtain ⟨m₁, m₂, rfl, hF1, hF2⟩ := forall₂_append_split hF
  obtain ⟨pre', win', rfl, hFp, hFw⟩ := forall₂_append_split hF1
  obtain ⟨L₁, Y₁, R₁, rfl, hL₁, hY₁, hR₁⟩ := forall₂_asm hFw
  obtain ⟨tw, hpY, hoY, rfl⟩ := hY₁.norm
  obtain ⟨tL, hpL', hjl', hL₁', hoL⟩ := nbr_shift hL₁ hJF.jl hpY hoY hpL
  obtain ⟨tR, hpR', hjr', hR₁', hoR⟩ :=
    nbr_shift hR₁ (fun h => ⟨le_trans hJF.lo (by omega), (hJF.jr h).2⟩) hpY hoY hpR
  have hY'lo : (shI tw Y).lo = (Y.lo + tw).toNat := lo_shI tw Y hoY
  have hY'hi : (shI tw Y).hi = (Y.hi + tw).toNat := hi_shI tw Y hoY
  have hgc2 := gapRule_iff.mp hG
  obtain ⟨hch1, hchs, hseam2⟩ := List.isChain_append.mp hgc2
  obtain ⟨hchp, hchw, hseam1⟩ := List.isChain_append.mp hch1
  obtain ⟨hgl, hgr⟩ := asm_chain hchw
  have hpw : 1 ≤ (w.s : ℤ) + tw := by
    cases hYw : isW Y
    · rw [hoY hYw]; omega
    · have := hpY hYw; have := hJF.lo; omega
  have hc' : Compat g L w R jL jR Y tL tw tR :=
    { pw := hpw, pY := hpY, oY := hoY, pL := hpL', pR := hpR', jl := hjl', jr := hjr',
      gl := fun h => by rw [← hL₁' h]; exact hgl h,
      gr := fun h => by rw [← hR₁' h]; exact hgr h }
  have hmemS := hsim tL tw tR hc'
  rw [← asm_congr hL₁' hR₁'] at hmemS
  -- nonnegativity of the joined neighbours' shifted ends
  have hLnn : jL = true → 0 ≤ (L.hi : ℤ) + tw := by
    intro hj
    cases hLw' : isW L
    · rw [hoL hj hLw']; omega
    · have := posI_lo hpL' hLw'; rw [hjl' hj hLw'] at this; omega
  have hRnn : jR = true → 0 ≤ (R.lo : ℤ) + tw := by
    intro hj
    cases hRw' : isW R
    · rw [hoR hj hRw']; omega
    · have := posI_lo hpR' hRw'; rw [hjr' hj hRw'] at this; omega
  refine ⟨pre' ++ shI tL L :: Item.wd (w.shift tw) :: shI tR R :: m₂, ?_, ?_, ?_⟩
  · rw [hc]
    exact List.rel_append hFp (.cons ⟨tL, hpL', rfl⟩ (.cons ⟨tw, fun x hx => by cases hx; exact hpw,
      rfl⟩ (.cons ⟨tR, hpR', rfl⟩ hF2)))
  · rw [gapRule_iff, List.isChain_append]
    refine ⟨hchp, ?_, ?_⟩
    · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons]
      refine ⟨?_, ?_, ?_, hchs⟩
      · show (shI tL L).hi + g < (w.s + tw).toNat
        cases jL
        · have h1 := hgl rfl
          rw [hL₁' rfl, hY'lo] at h1
          have := hJF.lo
          omega
        · rw [hi_shI' (hjl' rfl) (hoL rfl)]
          have := hLnn rfl
          omega
      · show (w.e + tw).toNat + g < (shI tR R).lo
        cases jR
        · have h1 := hgr rfl
          rw [hR₁' rfl, hY'hi] at h1
          have := hJF.hi
          omega
        · rw [lo_shI' (hjr' rfl) (hoR rfl)]
          have := hRnn rfl
          omega
      · intro y hy
        have h1 := hseam2 (if jR then shI tw Y else R₁) (by
          rw [List.getLast?_append, asm_last]; rfl) y hy
        cases jR
        · rw [hR₁' rfl] at h1; exact h1
        · simp only [↓reduceIte] at h1
          rw [hY'hi] at h1
          rw [hi_shI' (hjr' rfl) (hoR rfl)]
          have := (hJF.jr rfl).1
          have := hRnn rfl
          omega
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have h1 := hseam1 x hx (if jL then shI tw Y else L₁) (by rw [asm_head]; rfl)
      cases jL
      · rw [hL₁' rfl] at h1; exact h1
      · simp only [↓reduceIte] at h1
        rw [hY'lo] at h1
        rw [lo_shI' (hjl' rfl) (hoL rfl)]
        have := (hJF.jl rfl).1
        have := hLnn rfl
        omega
  · unfold step
    have hw'u : (w.shift tw).st.unfinished = true := by rw [shift_st, wst_unf_shift]; exact hwu
    have hU : unfinishedAny (pre' ++ shI tL L :: Item.wd (w.shift tw) :: shI tR R :: m₂) = true :=
      List.any_eq_true.mpr ⟨Item.wd (w.shift tw), by simp, hw'u⟩
    rw [if_pos hU, focus_of hw'u (forall₂_unf (.cons ⟨tR, hpR', rfl⟩ hF2) hrest)]
    exact List.mem_map.mpr ⟨some (asm jL L₁ (shI tw Y) jR R₁), hmemS, rfl⟩

/-! ## 10. The execution, the shifted final configuration, the initial configuration -/

private theorem exec_sim {g : ℕ} {c₀ : List (Item d)} (hI : ∀ c', Reach g c₀ c' → Inv g c') :
    ∀ (n : ℕ) (c f f' : List (Item d)), Reach g c₀ c → some f ∈ exec g n c →
      List.Forall₂ ShI f f' → GapRule g f' →
      ∃ c', List.Forall₂ ShI c c' ∧ GapRule g c' ∧ some f' ∈ exec g n c'
  | 0, c, f, f', _, hf, hF, hG => by
    simp only [exec, List.mem_singleton, Option.some.injEq] at hf
    subst hf
    exact ⟨f', hF, hG, by simp [exec]⟩
  | n + 1, c, f, f', hr, hf, hF, hG => by
    simp only [exec] at hf
    by_cases hu : unfinishedAny c = true
    · rw [if_pos hu] at hf
      obtain ⟨o, ho, hfo⟩ := List.mem_flatMap.mp hf
      cases o with
      | none => simp at hfo
      | some c₂ =>
        obtain ⟨c₂', hF2, hG2, hf2⟩ := exec_sim hI n c₂ f f' (Reach.tail hr ho) hfo hF hG
        obtain ⟨c', hF', hG', hs'⟩ := step_sim (hI c hr) ho hF2 hG2
        refine ⟨c', hF', hG', ?_⟩
        simp only [exec]
        rw [if_pos (by rw [forall₂_unfAny hF']; exact hu)]
        exact List.mem_flatMap.mpr ⟨some c₂', hs', hf2⟩
    · rw [if_neg hu] at hf
      simp only [List.mem_singleton, Option.some.injEq] at hf
      subst hf
      refine ⟨f', hF, hG, ?_⟩
      simp only [exec]
      rw [if_neg (by rw [forall₂_unfAny hF]; exact hu)]
      exact List.mem_singleton.mpr rfl

private theorem forall₂_shiftItems :
    ∀ (f : List (Item d)) (δ : ℕ → ℤ), (∀ i w, f[i]? = some (Item.wd w) → 1 ≤ (w.s : ℤ) + δ i) →
      List.Forall₂ ShI f (shiftItems δ f)
  | [], δ, _ => by simp [shiftItems]
  | it :: f, δ, h => by
    have e : shiftItems δ (it :: f) = shI (δ 0) it :: shiftItems (fun i => δ (i + 1)) f := by
      simp only [shiftItems, List.mapIdx_cons]
      cases it <;> rfl
    rw [e]
    refine .cons ⟨δ 0, fun w hw => ?_, rfl⟩
      (forall₂_shiftItems f _ fun i w hw => h (i + 1) w (by simpa using hw))
    subst hw
    exact h 0 w rfl

private theorem forall₂_pot {l l' : List (Item d)} (h : List.Forall₂ ShI l l') : pot l' = pot l := by
  unfold pot
  induction h with
  | nil => rfl
  | @cons a b l₁ l₂ hab _ ih =>
    obtain ⟨t, -, rfl⟩ := hab
    simp only [List.map_cons, List.sum_cons, ih]
    congr 1
    cases a with
    | ob x y z => rfl
    | wd w => simp only [shI, Item.free, Item.unf, shift_st, wst_unf_shift]

private theorem forall₂_mem {l l' : List (Item d)} (h : List.Forall₂ ShI l l') :
    ∀ it' ∈ l', ∃ it ∈ l, ShI it it' := by
  induction h with
  | nil => intro it' h; cases h
  | cons hab _ ih =>
    intro it' hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨it, hit, h⟩ := ih it' hit
      exact ⟨it, List.mem_cons_of_mem _ hit, h⟩

private theorem forall₂_head {l l' : List (Item d)} (h : List.Forall₂ ShI l l') {a b : ℕ}
    {att : List (Rec d)} (hl : l.head? = some (.ob a b att)) : l'.head? = some (.ob a b att) := by
  cases h with
  | nil => cases hl
  | cons hab _ =>
    simp only [List.head?_cons, Option.some.injEq] at hl ⊢
    subst hl
    obtain ⟨t, -, rfl⟩ := hab
    rfl

private theorem forall₂_last {l l' : List (Item d)} (h : List.Forall₂ ShI l l') {a b : ℕ}
    {att : List (Rec d)} (hl : l.getLast? = some (.ob a b att)) :
    l'.getLast? = some (.ob a b att) := by
  induction h with
  | nil => cases hl
  | cons hab ht ih =>
    rename_i x y xs ys
    cases ht with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl ⊢
      subst hl
      obtain ⟨t, -, rfl⟩ := hab
      rfl
    | cons hab' ht' =>
      rw [List.getLast?_cons_cons] at hl ⊢
      exact ih hl

private theorem initItem_shI {c₁ : ℕ} {it it' : Item d} (h : ShI it it') (hi : InitItem c₁ it) :
    InitItem c₁ it' := by
  obtain ⟨t, hp, rfl⟩ := h
  cases it with
  | ob a b att => exact hi
  | wd w =>
    have hpw := hp w rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hi
    have e1 : (w.s + t).toNat ≤ (w.e + t).toNat := by clear h13; omega
    have e2 : w.osp = (w.e + t).toNat + 1 - (w.s + t).toNat := by clear h13; omega
    refine ⟨h1, e1, e2, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_⟩
    · show w.wint.map _ = []; rw [h12]; rfl
    · rcases h13 with ⟨x, hx, hst⟩ | hst
      · left
        refine ⟨x.shift t, ?_, ?_⟩
        · show (x.piv + t).toNat = (w.e + t).toNat; rw [hx]
        · show w.st.shift t = _; rw [hst]; rfl
      · right
        show w.st.shift t = _; rw [hst]; rfl

private theorem shape_shI {it it' : Item d} (h : ShI it it') : it'.shape = it.shape := by
  obtain ⟨t, hp, rfl⟩ := h
  cases it with
  | ob a b att => rfl
  | wd w =>
    have hpw := hp w rfl
    simp only [shI, Item.shape, shift_s, shift_e, shift_mrk, shift_st]
    have e1 : (w.e + t).toNat - (w.s + t).toNat = w.e - w.s := by omega
    rw [e1]
    cases w.st <;> rfl

private theorem forall₂_shape {l l' : List (Item d)} (h : List.Forall₂ ShI l l') :
    l'.map Item.shape = l.map Item.shape := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, shape_shI hab, ih]

private theorem initOK_of {g c₁ : ℕ} {c c' : List (Item d)} (hc : InitOK g c₁ c)
    (hF : List.Forall₂ ShI c c') (hG : GapRule g c') : InitOK g c₁ c' := by
  obtain ⟨⟨a, b, hh⟩, ⟨a', b', hl⟩, -, hall⟩ := hc
  refine ⟨⟨a, b, forall₂_head hF hh⟩, ⟨a', b', forall₂_last hF hl⟩, hG, fun it' hit' => ?_⟩
  obtain ⟨it, hit, h⟩ := forall₂_mem hF it' hit'
  exact initItem_shI h (hall it hit)

/-! ## 11. The node -/

/-- **W-L Lemma B (the (W2) correspondence), image** (frozen statement `lemmaB_image` of
`SCPhiNodes.lean`, verbatim, preceded by the assumed frozen node `lemmaI`).  Proof: the backward
simulation `exec_sim`, from the shifted final configuration to a shifted original placement. -/
theorem lemmaB_image_proof
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) (δ : ℕ → ℤ)
    (hpos : ∀ i w, f[i]? = some (Item.wd w) → 1 ≤ (w.s : ℤ) + δ i)
    (hgap : GapRule g (shiftItems δ f)) :
    ∃ c', InitOK g c₁ c' ∧ c'.map Item.shape = c.map Item.shape ∧
      some (shiftItems δ f) ∈ finals g c' := by
  obtain ⟨c', hF, hG, hex⟩ := exec_sim (fun c' hr => H_lemmaI hc hg hr) (pot c) c f
    (shiftItems δ f) Reach.refl hf (forall₂_shiftItems f δ hpos) hgap
  refine ⟨c', initOK_of hc hF hG, forall₂_shape hF, ?_⟩
  unfold finals
  rw [forall₂_pot hF]
  exact hex

/-- The node under its frozen name (`N.lemmaB_image`, the convention of design log §12.5.2);
identical to `lemmaB_image_proof`. -/
theorem lemmaB_image
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) (δ : ℕ → ℤ)
    (hpos : ∀ i w, f[i]? = some (Item.wd w) → 1 ≤ (w.s : ℤ) + δ i)
    (hgap : GapRule g (shiftItems δ f)) :
    ∃ c', InitOK g c₁ c' ∧ c'.map Item.shape = c.map Item.shape ∧
      some (shiftItems δ f) ∈ finals g c' :=
  lemmaB_image_proof H_lemmaI hc hg hf δ hpos hgap

end CritFPTAS.SC.Phi.N
