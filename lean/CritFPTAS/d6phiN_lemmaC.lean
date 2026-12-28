import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaC` (W-L Lemma C, the span bound of (W3))

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean`, theorem `CritFPTAS.SC.Phi.lemmaC` (v1, sha256 of
the skeleton `0598cc6e…d9a8`). Proved here as `N.lemmaC` (and `N.lemmaC_proof`, the same theorem
under the name requested by the workflow) with the verbatim type, preceded by **one** explicit
hypothesis `H_lemmaI` (the frozen statement of `lemmaI` at the node's own `d`). Of the allowed
`may_assume` entries (`lemmaI`, `lemmaX`, `lemmaT_pot`) only `lemmaI` is used.

Source (W-L Lemma C): "span(w) ≤ Σ_{o∈A_w} span(o) + g·joins(w) + l_w + #successes(w)", with
"Every original interval has input degree ≥ 1" and the original span constant `c₁`.

## Proof

An inductive invariant over `Reach`, for every record of a configuration (free words and the pieces
attached to obstacles): `lemmaC_RP g c₁ r`, i.e.
`span ≤ osp + g·jn + l + sc`, `osp ≤ c₁·deg`, `1 ≤ N ≤ deg`, `sc ≤ rn`.

* **Initially** (`lemmaC_init`): `OrigOK` gives `span = osp`, `jn = l = sc = rn = 0`, `N = 1 ≤ deg`.
* **One stage** (`lemmaC_step`): `focus` decomposes the configuration as
  `pre ++ L :: w :: R :: suf` (`lemmaC_focus`), the stage replaces `[L, w, R]` by a window `win`
  (`step`), and every item of `win` satisfies the invariant (`lemmaC_stageAt`). The positional facts
  used are those of `Inv` (from `H_lemmaI`): the gap rule at `L, w, R` (`gapRule_append`), `lo ≤ hi`,
  and `StPos w` (run start pivots lie in `[s_w, e_w]`).
* **Accounting.**
  - A success after `a` continuations grows the span by at most `a + 1 = Δl + Δsc`
    (`lemmaC_runL`, `lemmaC_runR`, through `succRec`'s `min`/`max` with the success pivot).
  - An exhaustion adds `b + n − g` to `l`; the join across the gap `n ≤ g + (b+n−g)` is paid by
    `g·Δjn + Δl` (`lemmaC_Pre`, consumed by `lemmaC_classify`).
  - (T±) joins across a gap of exactly `g` (`lemmaC_doT`).
  - `attachWin` covers the gap to the obstacle(s) by the same accounting (two obstacles: two joins).
  - `Rec.absorb` adds all budgets; the union span is the sum of the spans plus the gap, by the gap
    rule and `lo ≤ hi`.
* **Conclusion**: specialize at the final configuration with `reach_exec`.

The finishing step of every branch is `lemmaC_fin` (a local macro: split the window's list
membership, then each record by `omega` after unfolding the record updates and distributing `g·` and
`c₁·` over sums). The `set_option`s below are linter switches and `hygiene false` for the local
macros only (so that they may name the stage hypotheses); none affects soundness.

## Reuse

`d6phiDefs`: `Inv`, `gapRule_append`, `mem_words`, `reach_exec`. Mathlib/core: `List.getElem?_eq_some_iff`,
`List.drop_eq_getElem_cons`, `List.take_append_drop`, `List.mem_filterMap`, `List.mem_flatMap`,
`List.mem_map`, `Option.map_eq_some_iff`, `Nat.mul_add`. Negative search: no `focus`/rightmost-unfinished
decomposition in the root or in `CriticalCounting` (the sibling node files have their own private
copies, which node files may not import), no span-accounting lemma for `Rec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace CritFPTAS.SC.Phi.N

variable {d : ℕ}

/-- The budget `osp + g·jn + l + sc` of a record (right side of Lemma C). -/
def lemmaC_bud (g : ℕ) (r : Rec d) : ℕ := r.osp + g * r.jn + r.l + r.sc

/-- The non-span part of the Lemma C invariant. -/
def lemmaC_Q (c₁ : ℕ) (r : Rec d) : Prop :=
  r.osp ≤ c₁ * r.deg ∧ 1 ≤ r.N ∧ r.N ≤ r.deg ∧ r.sc ≤ r.rn

/-- **The Lemma C invariant of one record.** -/
def lemmaC_RP (g c₁ : ℕ) (r : Rec d) : Prop := r.span ≤ lemmaC_bud g r ∧ lemmaC_Q c₁ r

/-- The invariant of one configuration item (a free word, or every piece attached to an obstacle). -/
def lemmaC_IP (g c₁ : ℕ) : Item d → Prop
  | .ob _ _ att => ∀ r ∈ att, lemmaC_RP g c₁ r
  | .wd w => lemmaC_RP g c₁ w.toRec

/-- A list splits at a known entry. -/
theorem lemmaC_drop_cons {α : Type*} {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) :
    l.drop n = a :: l.drop (n + 1) := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hn

/-- **The focus decomposition**: the stage acts on three consecutive items `L, w, R`. -/
theorem lemmaC_focus {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) : c = pre ++ L :: Item.wd w :: R :: suf := by
  unfold focus at h
  split at h
  · cases h
  · rename_i j hj
    dsimp only at h
    generalize c.length - 1 - j = k at h
    split at h
    · rename_i k' w' R' hw hR
      split at h
      · rename_i L' hL
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        conv_lhs => rw [← List.take_append_drop k' c, lemmaC_drop_cons hL, lemmaC_drop_cons hw,
          lemmaC_drop_cons hR]
      · cases h
    · cases h

/-- The runs' outcomes. -/
theorem lemmaC_runOut_mem {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    g ≤ b + n ∧ ((∃ a ℓ, a < b + n - g ∧ o = ROut.succ a ⟨(match dir with
        | .R => p + a + 1
        | .L => p - (a + 1)), ℓ⟩) ∨ o = ROut.exh (b + n - g)) := by
  unfold runOut at h
  split_ifs at h with hg
  · refine ⟨hg, ?_⟩
    rw [List.mem_append, List.mem_flatMap] at h
    rcases h with ⟨a, ha, hm⟩ | hm
    · rw [List.mem_map] at hm
      obtain ⟨ℓ, -, rfl⟩ := hm
      exact Or.inl ⟨a, ℓ, List.mem_range.mp ha, rfl⟩
    · exact Or.inr (List.mem_singleton.mp hm)
  · simp at h

/-- The left run of a pair. -/
theorem lemmaC_runL {g nL : ℕ} {r : Rec d} {sides : List (Side d)} {oL : ROut d}
    (ho : oL = ROut.none ∨ ∃ p b, r.s ≤ p ∧ oL ∈ runOut g p b nL .L) :
    (applyRun .L r sides oL).1.N = r.N ∧ (applyRun .L r sides oL).1.osp = r.osp ∧
    (applyRun .L r sides oL).1.deg = r.deg ∧ (applyRun .L r sides oL).1.jn = r.jn ∧
    (applyRun .L r sides oL).1.e = r.e ∧ (applyRun .L r sides oL).1.s ≤ r.s ∧
    (applyRun .L r sides oL).1.sc + r.rn ≤ (applyRun .L r sides oL).1.rn + r.sc ∧
    ((applyRun .L r sides oL).2.2 = true → (applyRun .L r sides oL).1.s = r.s) ∧
    (applyRun .L r sides oL).1.span + (if (applyRun .L r sides oL).2.2 then nL else 0) + r.l +
        r.sc ≤ r.span + (applyRun .L r sides oL).1.l + (applyRun .L r sides oL).1.sc +
        (if (applyRun .L r sides oL).2.2 then g else 0) := by
  rcases ho with rfl | ⟨p, b, hp, ho⟩
  · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega
  · obtain ⟨hg, ⟨a, ℓ, ha, rfl⟩ | rfl⟩ := lemmaC_runOut_mem ho
    · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega
    · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega

/-- The right run of a pair. -/
theorem lemmaC_runR {g nR : ℕ} {r : Rec d} {sides : List (Side d)} {oR : ROut d}
    (ho : oR = ROut.none ∨ ∃ p b, p ≤ r.e ∧ oR ∈ runOut g p b nR .R) :
    (applyRun .R r sides oR).1.N = r.N ∧ (applyRun .R r sides oR).1.osp = r.osp ∧
    (applyRun .R r sides oR).1.deg = r.deg ∧ (applyRun .R r sides oR).1.jn = r.jn ∧
    (applyRun .R r sides oR).1.s = r.s ∧ r.e ≤ (applyRun .R r sides oR).1.e ∧
    (applyRun .R r sides oR).1.sc + r.rn ≤ (applyRun .R r sides oR).1.rn + r.sc ∧
    ((applyRun .R r sides oR).2.2 = true → (applyRun .R r sides oR).1.e = r.e) ∧
    (applyRun .R r sides oR).1.span + (if (applyRun .R r sides oR).2.2 then nR else 0) + r.l +
        r.sc ≤ r.span + (applyRun .R r sides oR).1.l + (applyRun .R r sides oR).1.sc +
        (if (applyRun .R r sides oR).2.2 then g else 0) := by
  rcases ho with rfl | ⟨p, b, hp, ho⟩
  · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega
  · obtain ⟨hg, ⟨a, ℓ, ha, rfl⟩ | rfl⟩ := lemmaC_runOut_mem ho
    · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega
    · simp only [applyRun, succRec, Rec.span, Bool.false_eq_true, ite_false, ite_true, if_false,
      if_true, true_and, and_true, false_implies, true_implies, forall_const, le_refl] <;> omega

/-- The record after the runs of a pair, as `classify` needs it. -/
structure lemmaC_Pre (g c₁ : ℕ) (q : Rec d) (jL jR : Bool) (nL nR ws we : ℕ) : Prop where
  span : q.span + (if jL then nL else 0) + (if jR then nR else 0) ≤
    lemmaC_bud g q + (if jL then g else 0) + (if jR then g else 0)
  Q : lemmaC_Q c₁ q
  s : q.s ≤ ws
  e : we ≤ q.e
  sL : jL = true → q.s = ws
  eR : jR = true → q.e = we

/-- Eliminating a `none` guard. -/
theorem lemmaC_ite_none {α : Type*} {c : Prop} [Decidable c] {x : Option α} {y : α}
    (h : (if c then none else x) = some y) : x = some y := by
  split_ifs at h
  exact h

/-- **The classification (K0)–(K4) preserves the invariant**, given the post-run record. -/
theorem lemmaC_classify {g c₁ : ℕ} {L R : Item d} {q : Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool} {ws we : ℕ} (hL : lemmaC_IP g c₁ L)
    (hR : lemmaC_IP g c₁ R) (hLlo : L.lo ≤ L.hi) (hLw : L.hi < ws) (hRlo : R.lo ≤ R.hi)
    (hwR : we < R.lo) (hwse : ws ≤ we)
    (hq : lemmaC_Pre g c₁ q jL jR (ws - (L.hi + 1)) (R.lo - (we + 1)) ws we)
    {win : List (Item d)} (h : classify L q mk sides jL jR R = some win) :
    ∀ it ∈ win, lemmaC_IP g c₁ it := by
  obtain ⟨hspan, hQ, hs, he, hsL, heR⟩ := hq
  cases jL <;> cases jR <;> cases L <;> cases R <;>
    simp only [classify, attachWin, Option.any_none, Option.any_some, Bool.or_false,
      Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte, if_true, if_false,
      Item.lo, Item.hi, lemmaC_IP, forall_const, IsEmpty.forall_iff, Nat.add_zero] at h hspan hsL heR hL hR hLlo hLw hRlo hwR ⊢
  all_goals (try replace h := lemmaC_ite_none h)
  all_goals (try obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h)
  all_goals (try (simp only [Option.some.injEq] at h; subst h))
  all_goals simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nil_append, List.append_nil, forall_eq_or_imp, forall_eq, lemmaC_IP, List.cons_append,
    List.singleton_append, false_or, IsEmpty.forall_iff, implies_true, and_true]
  all_goals (try clear h)
  all_goals (try simp only [or_imp, forall_and, forall_eq])
  all_goals (repeat' constructor)
  all_goals first
    | assumption
    | (simp only [lemmaC_RP, lemmaC_bud, lemmaC_Q, Rec.span, Rec.absorb, Nat.mul_add,
        Nat.mul_one] at *
       omega)


/-- Closing tactic for window outputs: split the list membership, then each record by `omega`. -/
local macro "lemmaC_fin" : tactic => `(tactic| (
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nil_append, List.append_nil, forall_eq_or_imp, forall_eq, lemmaC_IP, List.cons_append,
    List.singleton_append, false_or, IsEmpty.forall_iff, implies_true, and_true]
  try simp only [or_imp, forall_and, forall_eq]
  repeat' constructor
  all_goals first
    | assumption
    | (simp only [lemmaC_RP, lemmaC_bud, lemmaC_Q, lemmaC_IP, Rec.span, Rec.absorb, Nat.mul_add,
        Nat.mul_one, gapB, Item.lo, Item.hi] at *
       omega)))

/-- **A pair** (runs, then the classification) preserves the invariant. -/
theorem lemmaC_doPair {g c₁ : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} (hL : lemmaC_IP g c₁ L)
    (hR : lemmaC_IP g c₁ R) (hLlo : L.lo ≤ L.hi) (hLw : L.hi < w.s) (hRlo : R.lo ≤ R.hi)
    (hwR : w.e < R.lo) (hwse : w.s ≤ w.e) (hr : lemmaC_RP g c₁ r) (hrs : r.s = w.s)
    (hre : r.e = w.e) (hrl : ∀ p b, rl = some (p, b) → w.s ≤ p)
    (hrr : ∀ p b, rr = some (p, b) → p ≤ w.e) {win : List (Item d)}
    (ho : some win ∈ doPair g L w R r sides rl rr) : ∀ it ∈ win, lemmaC_IP g c₁ it := by
  unfold doPair at ho
  simp only [List.mem_flatMap, List.mem_map] at ho
  obtain ⟨oL, hoL, oR, hoR, hcl⟩ := ho
  have hL' : oL = ROut.none ∨ ∃ p b, r.s ≤ p ∧ oL ∈ runOut g p b (gapB L (.wd w)) .L := by
    rcases rl with _ | ⟨p, b⟩
    · simp only [List.mem_singleton] at hoL; exact Or.inl hoL
    · exact Or.inr ⟨p, b, hrs ▸ hrl p b rfl, hoL⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := lemmaC_runL (sides := sides) hL'
  have hR' : oR = ROut.none ∨ ∃ p b, p ≤ (applyRun .L r sides oL).1.e ∧
      oR ∈ runOut g p b (gapB (.wd w) R) .R := by
    rcases rr with _ | ⟨p, b⟩
    · simp only [List.mem_singleton] at hoR; exact Or.inl hoR
    · exact Or.inr ⟨p, b, by rw [a5, hre]; exact hrr p b rfl, hoR⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    lemmaC_runR (sides := (applyRun .L r sides oL).2.1) hR'
  refine lemmaC_classify hL hR hLlo hLw hRlo hwR hwse ?_ hcl
  obtain ⟨hr1, hr2⟩ := hr
  have hgL : gapB L (.wd w) = w.s - (L.hi + 1) := rfl
  have hgR : gapB (.wd w) R = R.lo - (w.e + 1) := rfl
  rw [hgL] at a9
  rw [hgR] at b9
  refine ⟨?_, ?_, by omega, by omega, fun h => by rw [b5, a8 h, hrs], fun h => by
    rw [b8 h, a5, hre]⟩
  · unfold lemmaC_bud at hr1 ⊢
    rw [b2, a2, b4, a4]
    split_ifs at a9 b9 ⊢ <;> omega
  · obtain ⟨q1, q2, q3, q4⟩ := hr2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [b2, a2, b3, a3]; exact q1
    · rw [b1, a1]; exact q2
    · rw [b1, a1, b3, a3]; exact q3
    · omega

/-- **S.T** (the (W7) telescope; joins across a gap of exactly `g`) preserves the invariant. -/
theorem lemmaC_doT {g c₁ : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d} {p : ℕ}
    (hL : lemmaC_IP g c₁ L) (hR : lemmaC_IP g c₁ R) (hLlo : L.lo ≤ L.hi) (hLw : L.hi < w.s)
    (hRlo : R.lo ≤ R.hi) (hwR : w.e < R.lo) (hwse : w.s ≤ w.e) (hr : lemmaC_RP g c₁ r)
    (hrs : r.s = w.s) (hre : r.e = w.e) {win : List (Item d)}
    (ho : some win ∈ doT g L w R r p) : ∀ it ∈ win, lemmaC_IP g c₁ it := by
  unfold doT at ho
  simp only [List.mem_append] at ho
  rcases ho with ho | ho <;> split_ifs at ho with hgap <;>
    simp only [List.mem_singleton, List.not_mem_nil] at ho
  · cases R with
    | ob a' b' att' =>
      simp only [Option.some.injEq] at ho
      subst ho
      lemmaC_fin
    | wd x =>
      cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
        lemmaC_fin
  · cases L with
    | ob a b att =>
      simp only [Option.some.injEq] at ho
      subst ho
      lemmaC_fin
    | wd x =>
      simp only at ho
      split_ifs at ho
      · simp only [Option.some.injEq] at ho
        subst ho
        lemmaC_fin


/-- **The scalar chain** (S.M, S.D, S.T) preserves the invariant. -/
theorem lemmaC_doChain {g c₁ : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d} {p : ℕ}
    (hL : lemmaC_IP g c₁ L) (hR : lemmaC_IP g c₁ R) (hLlo : L.lo ≤ L.hi) (hLw : L.hi < w.s)
    (hRlo : R.lo ≤ R.hi) (hwR : w.e < R.lo) (hwse : w.s ≤ w.e) (hr : lemmaC_RP g c₁ r)
    (hrs : r.s = w.s) (hre : r.e = w.e) (hp1 : w.s ≤ p) (hp2 : p ≤ w.e) {win : List (Item d)}
    (ho : some win ∈ doChain g L w R r p) : ∀ it ∈ win, lemmaC_IP g c₁ it := by
  unfold doChain at ho
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at ho
  rcases ho with (ho | ⟨⟨sl, bk, fw⟩, -, ho⟩) | ho
  · simp only [Option.some.injEq] at ho
    subst ho
    lemmaC_fin
  · rcases sl with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · simp only at ho
      refine lemmaC_doPair hL hR hLlo hLw hRlo hwR hwse ?_ ?_ ?_ ?_ ?_ ho
      · exact hr
      · exact hrs
      · exact hre
      · intro p' b h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · intro p' b h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · simp only at ho
      split_ifs at ho
      · refine lemmaC_doPair hL hR hLlo hLw hRlo hwR hwse ?_ ?_ ?_ ?_ ?_ ho
        · exact hr
        · exact hrs
        · exact hre
        · intro p' b h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
        · intro p' b h; simp at h
      · refine lemmaC_doPair hL hR hLlo hLw hRlo hwR hwse ?_ ?_ ?_ ?_ ?_ ho
        · exact hr
        · exact hrs
        · exact hre
        · intro p' b h; simp at h
        · intro p' b h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · simp only [List.mem_singleton, Option.some.injEq] at ho
      subst ho
      lemmaC_fin
  · exact lemmaC_doT hL hR hLlo hLw hRlo hwR hwse hr hrs hre ho


set_option hygiene false in
/-- A `doPair` branch of a stage (the record is the stage record, runs start inside the span). -/
local macro "lemmaC_pair " h:ident : tactic => `(tactic| (
  refine lemmaC_doPair hL hR hLlo hLw hRlo hwR hwse ?_ ?_ ?_ ?_ ?_ $h
  · exact hw
  · rfl
  · rfl
  · intro p' b h'
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h' <;> omega
  · intro p' b h'
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h' <;> omega))

set_option hygiene false in
/-- A `doChain` branch of a stage. -/
local macro "lemmaC_chain " h:ident : tactic => `(tactic| (
  refine lemmaC_doChain hL hR hLlo hLw hRlo hwR hwse ?_ ?_ ?_ ?_ ?_ $h
  · exact hw
  · rfl
  · rfl
  · omega
  · omega))

set_option hygiene false in
/-- A single-configuration branch of a stage. -/
local macro "lemmaC_one " h:ident : tactic => `(tactic| (
  simp only [Option.some.injEq] at $h:ident
  subst $h:ident
  lemmaC_fin))

/-- **One stage** (rows A–E) preserves the invariant on the window. -/
theorem lemmaC_stageAt {g c₁ : ℕ} {L : Item d} {w : WWord d} {R : Item d}
    (hL : lemmaC_IP g c₁ L) (hR : lemmaC_IP g c₁ R) (hLlo : L.lo ≤ L.hi) (hLw : L.hi < w.s)
    (hRlo : R.lo ≤ R.hi) (hwR : w.e < R.lo) (hwse : w.s ≤ w.e) (hw : lemmaC_RP g c₁ w.toRec)
    (hpos : w.StPos) {win : List (Item d)}
    (ho : some win ∈ stageAt g L w R) : ∀ it ∈ win, lemmaC_IP g c₁ it := by
  unfold WWord.StPos at hpos
  unfold stageAt at ho
  cases hmk : w.mrk <;> cases hst : w.st <;> rw [hst] at hpos <;> simp only [hmk, hst] at ho
  · -- B: μ = 0, U1 x
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ((ho | ⟨y, -, ho⟩) | ho) | ho
    · lemmaC_chain ho
    · lemmaC_one ho
    · lemmaC_pair ho
    · lemmaC_pair ho
  · -- C: μ = 0, U2 i L
    rename_i i Lf
    cases Lf <;> simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton,
      List.nil_append, List.append_nil, List.not_mem_nil, false_or] at ho
    · rcases ho with (ho | ⟨y, -, ho⟩) | ho
      · lemmaC_chain ho
      · lemmaC_pair ho
      · lemmaC_pair ho
    · rcases ho with ((ho | (⟨ℓ, -, y, -, ho⟩ | ⟨ℓ, -, ho⟩)) | ⟨y, -, ho⟩) | ho
      · lemmaC_one ho
      · lemmaC_one ho
      · lemmaC_pair ho
      · lemmaC_pair ho
      · lemmaC_pair ho
  · -- E: μ = 0, U3 x i
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨ℓ, -, ho⟩ | ho
    · lemmaC_one ho
    · lemmaC_pair ho
  · simp at ho
  · simp at ho
  · simp at ho
  · -- A: μ = 1, U1 x
    simp only [List.mem_singleton] at ho
    lemmaC_one ho
  · -- D: μ = 1, U2 i L
    rename_i i Lf
    cases Lf <;> simp only [List.mem_append, List.mem_map, List.nil_append, List.not_mem_nil,
      false_or] at ho
    · lemmaC_pair ho
    · rcases ho with ⟨ℓ, -, ho⟩ | ho
      · lemmaC_one ho
      · lemmaC_pair ho
  · -- A: μ = 1, U3 x i
    simp only [List.mem_singleton] at ho
    lemmaC_one ho
  · simp at ho
  · simp at ho
  · simp at ho


/-- **One step** preserves the invariant (positions from `Inv`). -/
theorem lemmaC_step {g c₁ : ℕ} {c' c'' : List (Item d)} (hinv : Inv g c')
    (hJ : ∀ it ∈ c', lemmaC_IP g c₁ it) (hs : some c'' ∈ step g c') :
    ∀ it ∈ c'', lemmaC_IP g c₁ it := by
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
        have hc := lemmaC_focus hfoc
        have hgap := hinv.gap
        rw [hc] at hgap
        have hg3 : GapRule g (L :: Item.wd w :: R :: suf) := gapRule_append hgap
        obtain ⟨h1, h2, -⟩ := hg3
        have hmem : ∀ it, it = L ∨ it = Item.wd w ∨ it = R → it ∈ c' := by
          intro it hit
          rw [hc]
          simp only [List.mem_append, List.mem_cons]
          tauto
        have hLlo := hinv.lohi L (hmem L (Or.inl rfl))
        have hwlo := hinv.lohi (Item.wd w) (hmem _ (Or.inr (Or.inl rfl)))
        have hRlo := hinv.lohi R (hmem R (Or.inr (Or.inr rfl)))
        have hwpos := (hinv.pos w (mem_words (hmem _ (Or.inr (Or.inl rfl))))).2
        have hJL := hJ L (hmem L (Or.inl rfl))
        have hJw := hJ (Item.wd w) (hmem _ (Or.inr (Or.inl rfl)))
        have hJR := hJ R (hmem R (Or.inr (Or.inr rfl)))
        have h1' : L.hi + g < w.s := h1
        have h2' : w.e + g < R.lo := h2
        have hwlo' : w.s ≤ w.e := hwlo
        intro it hit
        simp only [List.mem_append] at hit
        rcases hit with (hit | hit) | hit
        · exact hJ it (by rw [hc]; simp [hit])
        · exact lemmaC_stageAt hJL hJR hLlo (by omega) hRlo (by omega) hwlo' hJw hwpos ho it hit
        · exact hJ it (by rw [hc]; simp [hit])
  · simp at hs

/-- The invariant on an initial configuration (`OrigOK`). -/
theorem lemmaC_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    ∀ it ∈ c, lemmaC_IP g c₁ it := by
  intro it hit
  have h := hc.2.2.2 it hit
  cases it with
  | ob a b att =>
    obtain ⟨-, rfl⟩ := h
    intro r hr
    simp at hr
  | wd w =>
    obtain ⟨hN, hse, hosp, hdeg, hosp', hl, hjn, hsc, -, hrn, -⟩ := h
    simp only [lemmaC_IP, lemmaC_RP, lemmaC_bud, lemmaC_Q, Rec.span]
    rw [hjn, Nat.mul_zero]
    omega

/-- The invariant on every reachable configuration. -/
theorem lemmaC_reach {g c₁ : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {c c' : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g) (hr : Reach g c c') :
    ∀ it ∈ c', lemmaC_IP g c₁ it := by
  induction hr with
  | refl => exact lemmaC_init hc
  | tail hr' hs ih => exact lemmaC_step (H_lemmaI hc hg hr') ih hs

/-- **W-L Lemma C (span bound of (W3))**: "span(w) ≤ Σ_{o∈A_w} span(o) + g·joins(w) + l_w +
#successes(w)", for final words free or attached, with "Every original interval has input degree
≥ 1" (`N ≤ deg`), the original span constant (`osp ≤ c₁ deg`), and successes at most runs. -/
theorem lemmaC {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.span ≤ w.osp + g * w.jn + w.l + w.sc ∧ w.osp ≤ c₁ * w.deg ∧ 1 ≤ w.N ∧
        w.N ≤ w.deg ∧ w.sc ≤ w.rn) ∧
      (∀ r ∈ attached f, r.span ≤ r.osp + g * r.jn + r.l + r.sc ∧ r.osp ≤ c₁ * r.deg ∧ 1 ≤ r.N ∧
        r.N ≤ r.deg ∧ r.sc ≤ r.rn) := by
  have hJ := lemmaC_reach H_lemmaI hc hg (reach_exec _ c f Reach.refl hf)
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · unfold words at hw
    obtain ⟨it, hit, hw'⟩ := List.mem_filterMap.mp hw
    cases it with
    | ob a b att => simp at hw'
    | wd w' =>
      simp only [Option.some.injEq] at hw'
      subst hw'
      exact hJ _ hit
  · unfold attached at hr
    obtain ⟨it, hit, hr'⟩ := List.mem_flatMap.mp hr
    cases it with
    | ob a b att => exact hJ _ hit r hr'
    | wd w' => simp at hr'

/-- `lemmaC` under the name requested by the workflow (same type as `N.lemmaC`). -/
theorem lemmaC_proof {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    (∀ w ∈ words f, w.span ≤ w.osp + g * w.jn + w.l + w.sc ∧ w.osp ≤ c₁ * w.deg ∧ 1 ≤ w.N ∧
        w.N ≤ w.deg ∧ w.sc ≤ w.rn) ∧
      (∀ r ∈ attached f, r.span ≤ r.osp + g * r.jn + r.l + r.sc ∧ r.osp ≤ c₁ * r.deg ∧ 1 ≤ r.N ∧
        r.N ≤ r.deg ∧ r.sc ≤ r.rn) :=
  lemmaC H_lemmaI hc hg hf

end CritFPTAS.SC.Phi.N
