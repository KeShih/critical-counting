import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P25
import CritFPTAS.SCWordsFinal
import CritFPTAS.d6phiFinal

/-!
# CA-1 v2, P25 (altAgy). Configuration invariants and piece recovery

Helper module for `CA1V2_P25_alt_agy_Configs.lean`:
1. `initial_span`: `InitOK g c₁` on `D2.spans` with `g + 2 ≤ c₁`.
2. `ObsOK` and `reconstruct_inj`: `pieces ys` uniquely determines `ys` at fixed initial obstacles.
3. `pieces_starts_strict`, `encodePiece_recover`, and `totalDeg_reach`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.Configs

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Cut P3.Barrier
open SC.Phi.N.lemmaB_inj_aux

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## 1. Initial span bound with `c1WL = cSpanT d + g` -/

section InitSpan
variable {d t g R : ℕ} {s : Source d t} {P : Finset ℕ} {z : D2.Span}

private theorem used_charge (hs : s ∈ sources d t) {k : Fin t} (hk : Used s k) :
    k.val ∈ s.need ∨ k.val + 1 ∈ s.need ∨ ∃ b, (axisLabels (row s k) b).Nonempty := by
  obtain ⟨pin, f, e, v, C, rfl, _, _⟩ := source_mem hs
  rcases hk with h | h
  · change f k ≠ none at h
    have hn (i : ℕ) (hi : i ∈ armNeed k.val (e k) (f k)) :
        i ∈ (source pin f e v C).need :=
      mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, hi⟩))
    rcases he : f k with _ | (_ | _ | r)
    · contradiction
    · exact Or.inr (Or.inl (hn _ (by simp [he, armNeed])))
    · exact Or.inl (hn _ (by simp [he, armNeed]))
    · have hl := long_valid hs k (r := r) he
      exact Or.inl (hn _ (by simp [he, armNeed, hl]))
  · rw [row_source] at h ⊢
    obtain ⟨j, hj⟩ := h
    by_cases hj' : (v k j).1 = true
    · left
      exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, by
        rw [sideNeed, if_pos (show ∃ a, (v k a).1 = true from ⟨j, hj'⟩)]
        exact mem_singleton_self _⟩)
    · have hu := (mem_filter.mp hj).2
      rcases hv : (v k j).2 with _ | b
      · simp [selected, hj', hv] at hu
      · exact Or.inr (Or.inr ⟨b, j, mem_filter.mpr ⟨mem_univ _, hv⟩⟩)

private theorem support_charge (hs : s ∈ sources d t) (hr : 1 ≤ R)
    {i : ℕ} (hi : i ∈ support R s) (h0 : i ≠ 0) :
    (∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1) ∨
    ∃ k : Fin t, i = k.val ∧ ∃ b, (axisLabels (row s k) b).Nonempty := by
  have pay (j : ℕ) (hj : j ∈ s.need) (hij : i ≤ j) (hji : j ≤ i + 1) :
      ∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1 :=
    ⟨j + R - 1, mem_biUnion.mpr ⟨j, hj, mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega, by omega⟩
  have use (k : Fin t) (hk : i = k.val) (hu : Used s k) :
      (∃ q ∈ raw R s, q - R ≤ i ∧ i ≤ q - R + 1) ∨
      ∃ k : Fin t, i = k.val ∧ ∃ b, (axisLabels (row s k) b).Nonempty := by
    rcases used_charge hs hu with h | h | h
    · exact .inl (pay _ h (by omega) (by omega))
    · exact .inl (pay _ h (by omega) (by omega))
    · exact .inr ⟨k, hk, h⟩
  simp only [support, mem_union, mem_biUnion, mem_univ, true_and, mem_image] at hi
  rcases hi with ((hi | ⟨q, hq, he⟩) | ⟨k, hk⟩) | ⟨k, hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp_all only [mem_singleton, notMem_empty]
  · exact .inl ⟨q, hq, he.le, by omega⟩
  · have hu : Used s k := .inl (by intro he; simp [he, armSites] at hk)
    by_cases he : i = k.val
    · exact use k he hu
    left
    apply pay (i + 1) _ (by omega) le_rfl
    obtain ⟨pin, f, e, v, C, rfl, _, _⟩ := source_mem hs
    change i ∈ armSites k.val (f k) at hk
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩))
    rcases ha : f k with _ | (_ | _ | r) <;> simp [ha, armSites, he] at hk
    exact mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨by omega, by omega⟩))
  · split at hk
    · rename_i h
      exact use k (mem_singleton.mp hk) (.inr h)
    · contradiction

private def owners (t : ℕ) (z : D2.Span) :=
  univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2

private def axisStarts (s : Source d t) (z : D2.Span) (b : Bool) :=
  ((owners t z).filter fun k => (axisLabels (row s k) b).Nonempty).image Fin.val

private theorem axisStarts_bound (s : Source d t) (z : D2.Span) (b : Bool) :
    (axisStarts s z b).card ≤ ∑ k ∈ owners t z, (axisLabels (row s k) b).card := by
  refine card_image_le.trans ?_
  refine le_trans (b := ∑ k ∈ owners t z, if (axisLabels (row s k) b).Nonempty then 1 else 0) ?_ ?_
  · simp
  exact sum_le_sum fun k _ => by
    split
    · exact card_pos.mpr (by assumption)
    · exact Nat.zero_le _

private def bitOwners (R : ℕ) (s : Source d t) (z : D2.Span) :=
  (raw R s).filter fun q => q - R ∈ Icc z.1 z.2

private def starts (R : ℕ) (s : Source d t) (z : D2.Span) :=
  ((bitOwners R s z).image fun q => q - R) ∪ axisStarts s z false ∪ axisStarts s z true

private theorem starts_bound :
    (starts R s z).card ≤ (freeWord R s z).deg :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (axisStarts_bound s z false)))
    (axisStarts_bound s z true))

private theorem free_span (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P)
    (hi : Interval g t (support R s ∪ P) z) (hf : Disjoint P (Icc z.1 z.2)) :
    (freeWord R s z).osp ≤ (g + 2) * (freeWord R s z).deg := by
  have hu : ∀ i ∈ support R s ∪ P, i ≤ t :=
    fun i h => (mem_union.mp h).elim (support_bound hs i) (hp i)
  have hcover : Icc z.1 z.2 ⊆ (starts R s z).biUnion (fun q => Icc q (q + g + 1)) := by
    intro x hx
    obtain ⟨a, ha, b, _, h₁, h₂, h₃⟩ := (mem_filter.mp (hi.fill hx)).2
    rw [mem_Icc] at hx
    have haz := hi.gap hu ha ⟨by omega, by omega⟩
    have hn : a ∉ P := fun h => disjoint_left.mp hf h haz
    obtain h | ⟨k, hk, b, hb⟩ := support_charge hs hr ((mem_union.mp ha).resolve_right hn)
      (by rintro rfl; contradiction)
    · obtain ⟨q, hq, hqa, haq⟩ := h
      have hm : q - R ∈ support R s := mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨q, hq, rfl⟩)))
      rw [mem_Icc] at haz
      have hz := hi.gap hu (mem_union_left _ hm) ⟨by omega, by omega⟩
      exact mem_biUnion.mpr ⟨q - R, mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hz⟩, rfl⟩)), mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · have hm : a ∈ axisStarts s z b :=
        mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hk ▸ haz⟩, hb⟩, hk.symm⟩
      refine mem_biUnion.mpr ⟨a, ?_, mem_Icc.mpr ⟨h₁, by omega⟩⟩
      cases b
      · exact mem_union_left _ (mem_union_right _ hm)
      · exact mem_union_right _ hm
  have hcard := (card_le_card hcover).trans
    (card_biUnion_le_card_mul _ _ (g + 2) fun q _ => by rw [Nat.card_Icc]; omega)
  rw [Nat.card_Icc, mul_comm] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ starts_bound)

theorem initial_span (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P) {c₁ : ℕ} (hc : g + 2 ≤ c₁) :
    InitOK g c₁ ((spans g t (support R s ∪ P)).map (item R s P)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := initial_ok hs hr hg hp h0 ht
  refine ⟨h₁, h₂, h₃, fun y hy => ?_⟩
  have hy' := h₄ y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  unfold item at hy' ⊢
  split at hy' <;> rename_i hf
  · rw [if_pos hf]
    obtain ⟨a, b, c, d', _, e⟩ := hy'
    exact ⟨a, b, c, d', (free_span hs hr hg hp h0 (mem_spans.mp hz) hf).trans
      (Nat.mul_le_mul_right _ hc), e⟩
  · rw [if_neg hf]
    exact hy'

end InitSpan

/-! ## 2. Obstacle-union invariant and injectivity from `pieces` -/

section ObsInv
variable {d : ℕ}

inductive Piece (d : ℕ)
  | wd (w : WWord d)
  | att (r : SC.Phi.Rec d)
  deriving DecidableEq

def Piece.start : Piece d → ℕ
  | .wd w => w.s
  | .att r => r.s

def Piece.deg : Piece d → ℕ
  | .wd w => w.deg
  | .att r => r.deg

def Piece.l : Piece d → ℕ
  | .wd w => w.l
  | .att r => r.l

def Piece.isWd : Piece d → Bool
  | .wd _ => true
  | .att _ => false

def pieces : List (Item d) → List (Piece d)
  | [] => []
  | .wd w :: rest => .wd w :: pieces rest
  | .ob _ _ att :: rest => att.map .att ++ pieces rest

theorem pieces_append (xs ys : List (Item d)) :
    pieces (xs ++ ys) = pieces xs ++ pieces ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [pieces, ih, List.append_assoc]

theorem words_of_pieces (ys : List (Item d)) :
    words ys = (pieces ys).filterMap fun | .wd w => some w | .att _ => none := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | wd w =>
      change w :: words ys = w :: ((pieces ys).filterMap fun | .wd w => some w | .att _ => none)
      rw [ih]
    | ob a b att =>
      change words ys = (att.map Piece.att ++ pieces ys).filterMap _
      rw [List.filterMap_append, List.filterMap_map, ih]
      have hnil : att.filterMap ((fun | Piece.wd w => some w | Piece.att _ => none) ∘ Piece.att) = [] := by
        induction att <;> simp_all
      rw [hnil, List.nil_append]

theorem attached_of_pieces (ys : List (Item d)) :
    attached ys = (pieces ys).filterMap fun | .wd _ => none | .att r => some r := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | wd w =>
      change attached ys = (pieces ys).filterMap _
      exact ih
    | ob a b att =>
      change att ++ attached ys = (att.map Piece.att ++ pieces ys).filterMap _
      rw [List.filterMap_append, List.filterMap_map, ih]
      have hid : att.filterMap ((fun | Piece.wd _ => none | Piece.att r => some r) ∘ Piece.att) = att := by
        induction att <;> simp_all
      rw [hid]

def obUnion (ys : List (Item d)) : Finset ℕ :=
  ys.foldr (fun it acc => match it with | .ob a b _ => Icc a b ∪ acc | .wd _ => acc) ∅

def attUnion (att : List (SC.Phi.Rec d)) : Finset ℕ :=
  att.foldr (fun r acc => Icc r.s r.e ∪ acc) ∅

theorem obUnion_append (xs ys : List (Item d)) :
    obUnion (xs ++ ys) = obUnion xs ∪ obUnion ys := by
  induction xs with
  | nil => simp [obUnion]
  | cons x xs ih =>
    cases x with
    | wd w => exact ih
    | ob a b att =>
      change Icc a b ∪ obUnion (xs ++ ys) = (Icc a b ∪ obUnion xs) ∪ obUnion ys
      rw [ih, union_assoc]

theorem attUnion_append (xs ys : List (SC.Phi.Rec d)) :
    attUnion (xs ++ ys) = attUnion xs ∪ attUnion ys := by
  induction xs with
  | nil => simp [attUnion]
  | cons x xs ih =>
    change Icc x.s x.e ∪ attUnion (xs ++ ys) = (Icc x.s x.e ∪ attUnion xs) ∪ attUnion ys
    rw [ih, union_assoc]

theorem mem_attUnion {att : List (SC.Phi.Rec d)} {i : ℕ} :
    i ∈ attUnion att ↔ ∃ r ∈ att, i ∈ Icc r.s r.e := by
  induction att with
  | nil => simp [attUnion]
  | cons r att ih =>
    change i ∈ Icc r.s r.e ∪ attUnion att ↔ _
    rw [mem_union, ih]
    simp

theorem attached_append (xs ys : List (Item d)) :
    attached (xs ++ ys) = attached xs ++ attached ys := by
  simp [attached, List.flatMap_append]

def ObsOK (obs₀ : Finset ℕ) (ys : List (Item d)) : Prop :=
  obUnion ys = obs₀ ∪ attUnion (attached ys) ∧
  ∀ a b att, Item.ob a b att ∈ ys →
    (∀ r ∈ att, a ≤ r.s ∧ r.s ≤ r.e ∧ r.e ≤ b) ∧
    att.Pairwise (fun r₁ r₂ => r₁.e < r₂.s)

private theorem icc_union_left {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    Icc a c = Icc a b ∪ Icc (b + 1) c := by
  ext i; simp only [mem_union, mem_Icc]; omega

private theorem icc_union_right {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) :
    Icc a c = Icc a (b - 1) ∪ Icc b c := by
  ext i; simp only [mem_union, mem_Icc]; omega

private theorem icc_union_mid {a b c d' : ℕ} (hab : a ≤ b) (hbc : b + 1 < c) (hcd : c ≤ d') :
    Icc a d' = Icc a b ∪ (Icc (b + 1) (c - 1) ∪ Icc c d') := by
  ext i; simp only [mem_union, mem_Icc]; omega

private theorem applyRun_se (dir : Dir) (r : SC.Phi.Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).1.s ≤ r.s ∧ r.e ≤ (applyRun dir r sides o).1.e := by
  cases dir <;> cases o <;> simp [applyRun, succRec]

private theorem att_bounds_cons_left {a b a' b' : ℕ} {r : SC.Phi.Rec d} {att' : List (SC.Phi.Rec d)}
    (h1 : r.s + 2 ≤ a') (h2 : a' ≤ b')
    (hR : (∀ u ∈ att', a' ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b') ∧ att'.Pairwise (fun u v => u.e < v.s))
    (hs : a = r.s) (he : b = b') :
    let r' := { r with e := a' - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] }
    (∀ u ∈ r' :: att', a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ (r' :: att').Pairwise (fun u v => u.e < v.s) := by
  subst hs; subst he
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · dsimp only; omega
    · have := hR.1 u hu; omega
  · rw [List.pairwise_cons]
    exact ⟨fun v hv => by have := hR.1 v hv; dsimp only; omega, hR.2⟩

private theorem att_bounds_snoc_right {a b : ℕ} {r : SC.Phi.Rec d} {att : List (SC.Phi.Rec d)}
    (h1 : a ≤ b) (h2 : b + 2 ≤ r.e)
    (hL : (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) :
    let r' := { r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }
    (∀ u ∈ att ++ [r'], a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ r.e) ∧ (att ++ [r']).Pairwise (fun u v => u.e < v.s) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · have := hL.1 u hu; omega
    · rw [List.mem_singleton] at hu; subst hu; dsimp only; omega
  · rw [List.pairwise_append]
    refine ⟨hL.2, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
    rw [List.mem_singleton] at hv; subst hv
    have := hL.1 u hu; dsimp only; omega

private theorem att_bounds_mid {a b a' b' : ℕ} {r : SC.Phi.Rec d} {att att' : List (SC.Phi.Rec d)}
    (h1 : a ≤ b) (h2 : b + 2 ≤ a') (h3 : a' ≤ b')
    (hL : (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hR : (∀ u ∈ att', a' ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b') ∧ att'.Pairwise (fun u v => u.e < v.s)) :
    let r' := { r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }
    (∀ u ∈ att ++ [r'] ++ att', a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b') ∧
      (att ++ [r'] ++ att').Pairwise (fun u v => u.e < v.s) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | rfl) | hu
    · have := hL.1 u hu; omega
    · dsimp only; omega
    · have := hR.1 u hu; omega
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hL.2, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩, hR.2, fun u hu v hv => ?_⟩
    · rw [List.mem_singleton] at hv; subst hv; have := hL.1 u hu; dsimp only; omega
    · simp only [List.mem_append, List.mem_singleton] at hu
      have hvr := hR.1 v hv
      rcases hu with hu | rfl
      · have := hL.1 u hu; omega
      · dsimp only; omega

private theorem attachWin_eq_union {L R : Item d} {r : SC.Phi.Rec d} {jL jR : Bool}
    {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLr : L.hi + 2 ≤ r.e) (hrR : r.s + 2 ≤ R.lo) (hLR : L.hi + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : attachWin L r R jL jR = some win) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  cases jL <;> cases L <;> cases jR <;> cases R <;>
    simp only [attachWin, Option.some.injEq, reduceCtorEq] at hwin
  all_goals subst win
  all_goals simp only [Item.lo, Item.hi] at hLlo hRlo hLr hrR hLR
  · -- false, ob a₁ b₁ att₁, true, ob a₂ b₂ att₂
    rename_i a₁ b₁ att₁ a₂ b₂ att₂
    refine ⟨⟨Icc r.s (a₂ - 1), ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_false,
        List.singleton_append, union_empty, icc_union_right (by omega : r.s < a₂) hRlo]
      ext i; simp only [mem_union]; tauto
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true,
        ite_false, List.singleton_append, List.append_nil, Item.lo, mem_union, mem_attUnion,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [Bool.false_eq_true, ite_false, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · cases hmem; exact hLatt _ _ _ rfl
      · cases hmem; exact att_bounds_cons_left hrR hRlo (hRatt a₂ b₂ att₂ rfl) rfl rfl
  · -- false, wd w, true, ob a₂ b₂ att₂
    rename_i w a₂ b₂ att₂
    refine ⟨⟨Icc r.s (a₂ - 1), ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_false,
        List.singleton_append, union_empty, icc_union_right (by omega : r.s < a₂) hRlo]
      ext i; simp only [mem_union]; tauto
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true,
        ite_false, List.singleton_append, List.append_nil, List.nil_append, Item.lo, mem_union,
        mem_attUnion, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [Bool.false_eq_true, ite_false, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · cases hmem
      · cases hmem; exact att_bounds_cons_left hrR hRlo (hRatt a₂ b₂ att₂ rfl) rfl rfl
  · -- true, ob a₁ b₁ att₁, false, ob a₂ b₂ att₂
    rename_i a₁ b₁ att₁ a₂ b₂ att₂
    refine ⟨⟨Icc (b₁ + 1) r.e, ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_false,
        union_empty, icc_union_left hLlo (by omega : b₁ < r.e)]
      ext i; simp only [mem_union]; tauto
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true,
        ite_false, List.append_nil, mem_union, mem_attUnion, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · cases hmem; exact att_bounds_snoc_right hLlo hLr (hLatt a₁ b₁ att₁ rfl)
      · cases hmem; exact hRatt _ _ _ rfl
  · -- true, ob a₁ b₁ att₁, false, wd w
    rename_i a₁ b₁ att₁ w
    refine ⟨⟨Icc (b₁ + 1) r.e, ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_false,
        union_empty, icc_union_left hLlo (by omega : b₁ < r.e)]
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true,
        ite_false, List.append_nil, mem_union, mem_attUnion, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · cases hmem; exact att_bounds_snoc_right hLlo hLr (hLatt a₁ b₁ att₁ rfl)
      · cases hmem
  · -- true, ob a₁ b₁ att₁, true, ob a₂ b₂ att₂
    rename_i a₁ b₁ att₁ a₂ b₂ att₂
    refine ⟨⟨Icc (b₁ + 1) (a₂ - 1), ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, union_empty,
        icc_union_mid hLlo (by omega : b₁ + 1 < a₂) hRlo]
      ext i; simp only [mem_union]; tauto
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        mem_union, mem_attUnion, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      rw [List.mem_singleton] at hmem
      cases hmem
      exact att_bounds_mid hLlo hLR hRlo (hLatt a₁ b₁ att₁ rfl) (hRatt a₂ b₂ att₂ rfl)
  · -- true, ob a₁ b₁ att₁, true, wd w
    rename_i a₁ b₁ att₁ w
    refine ⟨⟨Icc (b₁ + 1) r.e, ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, ite_true, union_empty,
        icc_union_left hLlo (by omega : b₁ < r.e)]
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, ite_true, List.append_nil,
        mem_union, mem_attUnion, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [ite_true, List.mem_singleton] at hmem
      cases hmem
      exact att_bounds_snoc_right hLlo hLr (hLatt a₁ b₁ att₁ rfl)
  · -- true, wd w, true, ob a₂ b₂ att₂
    rename_i w a₂ b₂ att₂
    refine ⟨⟨Icc r.s (a₂ - 1), ?_, ?_⟩, ?_⟩
    · simp only [obUnion, List.foldr_cons, List.foldr_nil, ite_true, List.nil_append, union_empty,
        icc_union_right (by omega : r.s < a₂) hRlo]
      ext i; simp only [mem_union]; tauto
    · ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil, ite_true,
        List.nil_append, List.append_nil, Item.lo, mem_union, mem_attUnion, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]; aesop
    · intro a b att hmem
      simp only [ite_true, List.nil_append, List.mem_singleton] at hmem
      cases hmem
      exact att_bounds_cons_left hrR hRlo (hRatt a₂ b₂ att₂ rfl) rfl rfl

private theorem classify_eq_union {L R : Item d} {r : SC.Phi.Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool} {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLr : L.hi + 2 ≤ r.e) (hrR : r.s + 2 ≤ R.lo) (hLR : L.hi + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : classify L r mk sides jL jR R = some win) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  rw [classify_eq] at hwin
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hwin
  unfold clNew at hy
  split at hy
  · cases hy
  dsimp only at hy
  let r1 := ((jw jR R).map fun x => r.absorb x.toRec .R).getD r
  let r2 := ((jw jL L).map fun x => r1.absorb x.toRec .L).getD r1
  change (if jo jL L || jo jR R then attNew L r2 R jL jR else _) = some y at hy
  split at hy
  · have hse : r2.s ≤ r.s ∧ r.e ≤ r2.e := by
      dsimp only [r2, r1]
      cases jL <;> cases L <;> cases jR <;> cases R <;>
        simp [jw, SC.Phi.Rec.absorb] <;> omega
    have hwin' : attachWin L r2 R jL jR = some (wrap L R jL jR y) := by
      rw [attachWin_eq, hy]; rfl
    exact attachWin_eq_union hLlo hRlo (by omega) (by omega) hLR hLatt hRatt hwin'
  · rename_i _ h2
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    refine ⟨⟨∅, ?_, ?_⟩, ?_⟩
    · cases jL <;> cases L <;> cases jR <;> cases R <;> simp_all [wrap, jo, obUnion]
    · cases jL <;> cases L <;> cases jR <;> cases R <;> simp_all [wrap, jo, attUnion, attached]
    · intro a b att hmem
      simp only [wrap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (hL | hW) | hR
      · split at hL
        · simp at hL
        · rw [List.mem_singleton] at hL; exact hLatt a b att hL.symm
      · cases hW
      · split at hR
        · simp at hR
        · rw [List.mem_singleton] at hR; exact hRatt a b att hR.symm

private theorem doPair_eq_union {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLr : L.hi + 2 ≤ r.e) (hrR : r.s + 2 ≤ R.lo) (hLR : L.hi + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : some win ∈ doPair g L w R r sides rl rr) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  unfold doPair at hwin
  obtain ⟨oL, -, hwin⟩ := List.mem_flatMap.mp hwin
  obtain ⟨oR, -, hwin⟩ := List.mem_map.mp hwin
  have h1 := applyRun_se .L r sides oL
  have h2 := applyRun_se .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR
  exact classify_eq_union hLlo hRlo (by omega) (by omega) hLR hLatt hRatt hwin

private theorem doT_eq_union {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d} {p : ℕ}
    {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLr : L.hi + 2 ≤ r.e) (hrR : r.s + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : some win ∈ doT g L w R r p) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  unfold doT at hwin
  rcases List.mem_append.mp hwin with h | h
  · split_ifs at h with hg
    · rw [List.mem_singleton] at h
      cases R with
      | ob a' b' att' =>
        simp only [Option.some.injEq] at h
        subst win
        simp only [Item.lo, Item.hi] at hRlo hrR
        obtain ⟨hR1, hR2⟩ := hRatt a' b' att' rfl
        refine ⟨⟨Icc r.s (a' - 1), ?_, ?_⟩, ?_⟩
        · cases L <;>
            simp only [obUnion, List.foldr_cons, List.foldr_nil, union_empty,
              icc_union_right (by omega : r.s < a') hRlo] <;>
            (ext i; simp only [mem_union]; tauto)
        · cases L <;> (ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, Item.lo, mem_union, mem_attUnion, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]; aesop)
        · intro a b att hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | hmem
          · exact hLatt a b att rfl
          · cases hmem
            refine ⟨fun u hu => ?_, ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · simp only [Item.lo]; omega
              · have := hR1 u hu; omega
            · rw [List.pairwise_cons]
              exact ⟨fun v hv => by have := hR1 v hv; simp only [Item.lo]; omega, hR2⟩
      | wd x =>
        cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at h
        all_goals subst win
        all_goals refine ⟨⟨∅, by simp [obUnion], by simp [attUnion, attached]⟩, ?_⟩
        all_goals
          intro a b att hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | hmem
          · exact hLatt a b att rfl
          · cases hmem
    · simp at h
  · split_ifs at h with hg
    · rw [List.mem_singleton] at h
      cases L with
      | ob a b att =>
        simp only [Option.some.injEq] at h
        subst win
        simp only [Item.lo, Item.hi] at hLlo hLr
        obtain ⟨hL1, hL2⟩ := hLatt a b att rfl
        refine ⟨⟨Icc (b + 1) r.e, ?_, ?_⟩, ?_⟩
        · cases R <;>
            simp only [obUnion, List.foldr_cons, List.foldr_nil, union_empty,
              icc_union_left hLlo (by omega : b < r.e)] <;>
            (ext i; simp only [mem_union]; tauto)
        · cases R <;> (ext i; simp only [attached, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, mem_union, mem_attUnion, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]; aesop)
        · intro a' b' att' hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hmem | rfl
          · cases hmem
            refine ⟨fun u hu => ?_, ?_⟩
            · rcases List.mem_append.mp hu with hu | hu
              · have := hL1 u hu; omega
              · rw [List.mem_singleton] at hu; subst u; dsimp only; omega
            · rw [List.pairwise_append]
              refine ⟨hL2, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
              rw [List.mem_singleton] at hv; subst v
              have := hL1 u hu; dsimp only; omega
          · exact hRatt a' b' att' rfl
      | wd x =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h
          subst win
          refine ⟨⟨∅, by simp [obUnion], by simp [attUnion, attached]⟩, ?_⟩
          intro a b att hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hmem | rfl
          · cases hmem
          · exact hRatt a b att rfl
        · cases h
    · simp at h

private theorem doChain_eq_union {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d} {p : ℕ}
    {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLr : L.hi + 2 ≤ r.e) (hrR : r.s + 2 ≤ R.lo) (hLR : L.hi + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : some win ∈ doChain g L w R r p) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  have hkeep : ∀ (w' : WWord d),
      win = [L, .wd w', R] →
      (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
        attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
      (∀ a b att, Item.ob a b att ∈ win →
        (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
    intro w' hw; subst hw
    refine ⟨⟨∅, by simp [obUnion], by simp [attUnion, attached]⟩, ?_⟩
    intro a b att hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hmem | rfl
    · exact hLatt a b att rfl
    · cases hmem
    · exact hRatt a b att rfl
  unfold doChain at hwin
  rcases List.mem_append.mp hwin with h | h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton, Option.some.injEq] at h
      exact hkeep _ h
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
      dsimp only at hx
      cases h1 : x.1 with
      | nil =>
        rw [h1] at hx; dsimp only at hx
        exact doPair_eq_union hLlo hRlo (by exact hLr) (by exact hrR) hLR hLatt hRatt hx
      | cons l0 tl =>
        cases tl with
        | nil =>
          rw [h1] at hx; dsimp only at hx
          split at hx <;>
            exact doPair_eq_union hLlo hRlo (by exact hLr) (by exact hrR) hLR hLatt hRatt hx
        | cons l1 tl' =>
          rw [h1] at hx; dsimp only at hx
          rw [List.mem_singleton, Option.some.injEq] at hx
          exact hkeep _ hx
  · exact doT_eq_union hLlo hRlo (by exact hLr) (by exact hrR) hLatt hRatt h

private theorem stageAt_eq_union {g : ℕ} {L R : Item d} {w : WWord d} {win : List (Item d)}
    (hLlo : L.lo ≤ L.hi) (hRlo : R.lo ≤ R.hi)
    (hLw : L.hi + 2 ≤ w.e) (hwR : w.s + 2 ≤ R.lo) (hLR : L.hi + 2 ≤ R.lo)
    (hLatt : ∀ a b att, L = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hRatt : ∀ a b att, R = .ob a b att →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s))
    (hwin : some win ∈ stageAt g L w R) :
    (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
      attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
    (∀ a b att, Item.ob a b att ∈ win →
      (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
  have hkeep : ∀ (w' : WWord d),
      win = [L, .wd w', R] →
      (∃ E : Finset ℕ, obUnion win = obUnion [L, R] ∪ E ∧
        attUnion (attached win) = attUnion (attached [L, R]) ∪ E) ∧
      (∀ a b att, Item.ob a b att ∈ win →
        (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s)) := by
    intro w' hw; subst hw
    refine ⟨⟨∅, by simp [obUnion], by simp [attUnion, attached]⟩, ?_⟩
    intro a b att hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hmem | rfl
    · exact hLatt a b att rfl
    · cases hmem
    · exact hRatt a b att rfl
  unfold stageAt at hwin
  cases hmk : w.mrk <;> cases hst : w.st <;> simp only [hmk, hst] at hwin
  · simp only [List.mem_append, List.mem_map, Option.some.injEq] at hwin
    rcases hwin with ((h | ⟨y, -, h⟩) | h) | h
    · exact doChain_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
    · exact hkeep _ h.symm
    · exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
    · exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
  · rename_i i Lf
    simp only [List.mem_append] at hwin
    rcases hwin with ((h | h) | h) | h
    · cases Lf with
      | M =>
        dsimp only at h
        rw [List.mem_singleton, Option.some.injEq] at h
        exact hkeep _ h
      | F =>
        dsimp only at h
        exact doChain_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
    · cases Lf with
      | M =>
        dsimp only at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨y, -, h⟩ := List.mem_map.mp h
          exact hkeep _ (Option.some.inj h).symm
        · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp h
          exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
      | F => simp at h
    · obtain ⟨y, -, h⟩ := List.mem_flatMap.mp h
      exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
    · exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
  · rcases List.mem_append.mp hwin with h | h
    · obtain ⟨ℓ, -, h⟩ := List.mem_map.mp h
      exact hkeep _ (Option.some.inj h).symm
    · exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
  · simp at hwin
  · simp at hwin
  · simp at hwin
  · rw [List.mem_singleton, Option.some.injEq] at hwin; exact hkeep _ hwin
  · rename_i i Lf
    rcases List.mem_append.mp hwin with h | h
    · cases Lf with
      | M =>
        dsimp only at h
        obtain ⟨ℓ, -, h⟩ := List.mem_map.mp h
        exact hkeep _ (Option.some.inj h).symm
      | F => simp at h
    · exact doPair_eq_union hLlo hRlo (by exact hLw) (by exact hwR) hLR hLatt hRatt h
  · rw [List.mem_singleton, Option.some.injEq] at hwin; exact hkeep _ hwin
  · simp at hwin
  · simp at hwin
  · simp at hwin

private theorem obsOK_init {g c₁ : ℕ} {c₀ : List (Item d)} (hc : InitOK g c₁ c₀) :
    ObsOK (obUnion c₀) c₀ := by
  have hatt : attached c₀ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨it, hit, hr⟩ := List.mem_flatMap.mp hr
    cases it with
    | ob a b att =>
      have := (hc.2.2.2 _ hit).2
      subst this; simp at hr
    | wd _ => simp at hr
  refine ⟨by simp [hatt, attUnion], fun a b att hmem => ?_⟩
  have := (hc.2.2.2 _ hmem).2
  subst this
  simp

theorem obsOK_reach {g c₁ : ℕ} {c₀ ys : List (Item d)} (hc : InitOK g c₁ c₀)
    (hg : 2 ≤ g) (hr : SC.Phi.Reach g c₀ ys) : ObsOK (obUnion c₀) ys := by
  induction hr with
  | refl => exact obsOK_init hc
  | @tail c' c'' hr hstep ih =>
    have hinv := SC.Phi.lemmaI hc hg hr
    unfold SC.Phi.step at hstep
    split_ifs at hstep with hunf
    swap
    · simp at hstep
    cases hfc : focus c' with
    | none => simp [hfc] at hstep
    | some q =>
      rcases q with ⟨pre, L, w, R, suf⟩
      rw [hfc] at hstep
      obtain ⟨o, ho, hmap⟩ := List.mem_map.mp hstep
      cases o with
      | none => simp at hmap
      | some win =>
        simp only [Option.map_some, Option.some.injEq] at hmap
        subst c''
        have heq : c' = pre ++ L :: .wd w :: R :: suf := (focus_spec hfc).1
        have hgap := hinv.gap
        rw [heq] at hgap
        obtain ⟨hLw, hwR⟩ := gap_win hgap
        have hLmem : L ∈ c' := by rw [heq]; simp
        have hWmem : Item.wd w ∈ c' := by rw [heq]; simp
        have hRmem : R ∈ c' := by rw [heq]; simp
        have hLlo := hinv.lohi L hLmem
        have hWlo := hinv.lohi (.wd w) hWmem
        have hRlo := hinv.lohi R hRmem
        have hLatt : ∀ a b att, L = .ob a b att →
            (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s) :=
          fun a b att h => ih.2 a b att (h ▸ hLmem)
        have hRatt : ∀ a b att, R = .ob a b att →
            (∀ u ∈ att, a ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ b) ∧ att.Pairwise (fun u v => u.e < v.s) :=
          fun a b att h => ih.2 a b att (h ▸ hRmem)
        obtain ⟨⟨E, hEob, hEatt⟩, hwinAtt⟩ :=
          stageAt_eq_union hLlo hRlo (by change L.hi + 2 ≤ w.e; change w.s ≤ w.e at hWlo; omega)
            (by change w.s + 2 ≤ R.lo; change w.s ≤ w.e at hWlo; omega)
            (by change w.s ≤ w.e at hWlo; omega) hLatt hRatt ho
        have hmid_ob : obUnion [L, .wd w, R] = obUnion [L, R] := by simp [obUnion]
        have hmid_att : attached [L, .wd w, R] = attached [L, R] := by simp [attached]
        constructor
        · have hc'_ob : obUnion c' = obUnion pre ∪ obUnion [L, R] ∪ obUnion suf := by
            rw [heq, show pre ++ L :: .wd w :: R :: suf = pre ++ [L, .wd w, R] ++ suf by simp,
              obUnion_append, obUnion_append, hmid_ob]
          have hc'_att : attUnion (attached c') =
              attUnion (attached pre) ∪ attUnion (attached [L, R]) ∪ attUnion (attached suf) := by
            rw [heq, show pre ++ L :: .wd w :: R :: suf = pre ++ [L, .wd w, R] ++ suf by simp,
              attached_append, attached_append, attUnion_append, attUnion_append, hmid_att]
          rw [obUnion_append, obUnion_append, hEob,
            attached_append, attached_append, attUnion_append, attUnion_append, hEatt]
          have hih := ih.1
          rw [hc'_ob, hc'_att] at hih
          ext i
          have hihi : i ∈ obUnion pre ∪ obUnion [L, R] ∪ obUnion suf ↔
              i ∈ obUnion c₀ ∪ (attUnion (attached pre) ∪ attUnion (attached [L, R]) ∪ attUnion (attached suf)) := by
            rw [hih]
          simp only [mem_union] at hihi ⊢
          tauto
        · intro a b att hmem
          simp only [List.mem_append] at hmem
          rcases hmem with (hmem | hmem) | hmem
          · exact ih.2 a b att (by rw [heq]; simp [hmem])
          · exact hwinAtt a b att hmem
          · exact ih.2 a b att (by rw [heq]; simp [hmem])

/-! ### Reconstructing `ys` from `pieces ys` -/

theorem pairwise_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β} {xs : List α} (hp : xs.Pairwise R)
    (h : ∀ x y, R x y → ∀ a b, f x = some a → f y = some b → S a b) :
    (xs.filterMap f).Pairwise S := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rw [List.filterMap_cons]
    cases hx : f x with
    | none => exact ih hp.2
    | some a =>
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih hp.2⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
      exact h x y (hp.1 y hy) a b hx hfy

private def ivListUnion (L : List (ℕ × ℕ)) : Finset ℕ :=
  L.foldr (fun p acc => Icc p.1 p.2 ∪ acc) ∅

private theorem mem_ivListUnion {L : List (ℕ × ℕ)} {i : ℕ} :
    i ∈ ivListUnion L ↔ ∃ p ∈ L, i ∈ Icc p.1 p.2 := by
  induction L with
  | nil => simp [ivListUnion]
  | cons p L ih =>
    change i ∈ Icc p.1 p.2 ∪ ivListUnion L ↔ _
    rw [mem_union, ih]
    simp

private theorem intervals_eq_of_union_eq :
    ∀ {L₁ L₂ : List (ℕ × ℕ)},
      (∀ p ∈ L₁, p.1 ≤ p.2) → L₁.Pairwise (fun p q => p.2 + 1 < q.1) →
      (∀ p ∈ L₂, p.1 ≤ p.2) → L₂.Pairwise (fun p q => p.2 + 1 < q.1) →
      ivListUnion L₁ = ivListUnion L₂ → L₁ = L₂
  | [], [], _, _, _, _, _ => rfl
  | [], p :: L₂, _, _, ho₂, _, hU => by
    exfalso
    have hp : p.1 ∈ ivListUnion (p :: L₂) :=
      mem_ivListUnion.mpr ⟨p, List.mem_cons_self, mem_Icc.mpr ⟨le_rfl, ho₂ p List.mem_cons_self⟩⟩
    rw [← hU] at hp; simp [ivListUnion] at hp
  | p :: L₁, [], ho₁, _, _, _, hU => by
    exfalso
    have hp : p.1 ∈ ivListUnion (p :: L₁) :=
      mem_ivListUnion.mpr ⟨p, List.mem_cons_self, mem_Icc.mpr ⟨le_rfl, ho₁ p List.mem_cons_self⟩⟩
    rw [hU] at hp; simp [ivListUnion] at hp
  | (a₁, b₁) :: L₁, (a₂, b₂) :: L₂, ho₁, hp₁, ho₂, hp₂, hU => by
    have h1le : a₁ ≤ b₁ := ho₁ (a₁, b₁) List.mem_cons_self
    have h2le : a₂ ≤ b₂ := ho₂ (a₂, b₂) List.mem_cons_self
    rw [List.pairwise_cons] at hp₁ hp₂
    have ha1_in : a₁ ∈ ivListUnion ((a₂, b₂) :: L₂) := by
      rw [← hU]; exact mem_ivListUnion.mpr ⟨(a₁, b₁), List.mem_cons_self, mem_Icc.mpr ⟨le_rfl, h1le⟩⟩
    have ha2_in : a₂ ∈ ivListUnion ((a₁, b₁) :: L₁) := by
      rw [hU]; exact mem_ivListUnion.mpr ⟨(a₂, b₂), List.mem_cons_self, mem_Icc.mpr ⟨le_rfl, h2le⟩⟩
    have ha2_le : a₂ ≤ a₁ := by
      obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp ha1_in
      rw [mem_Icc] at hqi
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqi.1
      · have := hp₂.1 q hq; omega
    have ha1_le : a₁ ≤ a₂ := by
      obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp ha2_in
      rw [mem_Icc] at hqi
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqi.1
      · have := hp₁.1 q hq; omega
    have ha : a₁ = a₂ := le_antisymm ha1_le ha2_le
    subst ha
    have hb1_not : b₁ + 1 ∉ ivListUnion ((a₁, b₁) :: L₁) := by
      intro hm
      obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp hm
      rw [mem_Icc] at hqi
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hp₁.1 q hq; omega
    have hb2_not : b₂ + 1 ∉ ivListUnion ((a₁, b₂) :: L₂) := by
      intro hm
      obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp hm
      rw [mem_Icc] at hqi
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hp₂.1 q hq; omega
    have hb : b₁ = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hb1_not
        rw [hU]
        exact mem_ivListUnion.mpr ⟨(a₁, b₂), List.mem_cons_self, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · apply hb2_not
        rw [← hU]
        exact mem_ivListUnion.mpr ⟨(a₁, b₁), List.mem_cons_self, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    subst hb
    have hU' : ivListUnion L₁ = ivListUnion L₂ := by
      ext i
      constructor
      · intro hi
        obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp hi
        have hqgt := hp₁.1 q hq
        rw [mem_Icc] at hqi
        have hin : i ∈ ivListUnion ((a₁, b₁) :: L₂) := by
          rw [← hU]; exact mem_ivListUnion.mpr ⟨q, List.mem_cons_of_mem _ hq, mem_Icc.mpr hqi⟩
        obtain ⟨q', hq', hqi'⟩ := mem_ivListUnion.mp hin
        rw [mem_Icc] at hqi'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · omega
        · exact mem_ivListUnion.mpr ⟨q', hq', mem_Icc.mpr hqi'⟩
      · intro hi
        obtain ⟨q, hq, hqi⟩ := mem_ivListUnion.mp hi
        have hqgt := hp₂.1 q hq
        rw [mem_Icc] at hqi
        have hin : i ∈ ivListUnion ((a₁, b₁) :: L₁) := by
          rw [hU]; exact mem_ivListUnion.mpr ⟨q, List.mem_cons_of_mem _ hq, mem_Icc.mpr hqi⟩
        obtain ⟨q', hq', hqi'⟩ := mem_ivListUnion.mp hin
        rw [mem_Icc] at hqi'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · omega
        · exact mem_ivListUnion.mpr ⟨q', hq', mem_Icc.mpr hqi'⟩
    rw [intervals_eq_of_union_eq (fun p hp => ho₁ p (List.mem_cons_of_mem _ hp)) hp₁.2
      (fun p hp => ho₂ p (List.mem_cons_of_mem _ hp)) hp₂.2 hU']

private def obsSpans (ys : List (Item d)) : List (ℕ × ℕ) :=
  ys.filterMap fun | .ob a b _ => some (a, b) | .wd _ => none

private def obsItems (ys : List (Item d)) : List (Item d) :=
  ys.filter fun | .ob .. => true | .wd _ => false

private theorem ivListUnion_obsSpans (ys : List (Item d)) :
    ivListUnion (obsSpans ys) = obUnion ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | wd _ => exact ih
    | ob a b att =>
      change Icc a b ∪ ivListUnion (obsSpans ys) = Icc a b ∪ obUnion ys
      rw [ih]

private theorem obsItems_eq_map_filter {ys : List (Item d)} {obs₀ : Finset ℕ} {g : ℕ}
    (hg : 2 ≤ g) (hinv : Inv g ys) (hobs : ObsOK obs₀ ys) :
    obsItems ys = (obsSpans ys).map fun ab =>
      Item.ob ab.1 ab.2 ((attached ys).filter fun r => decide (ab.1 ≤ r.s ∧ r.e ≤ ab.2)) := by
  have hp := all_gaps hinv.gap hinv.lohi
  suffices ∀ (zs : List (Item d)),
      zs.Pairwise (fun x y => x.hi + g < y.lo) →
      (∀ a b att, Item.ob a b att ∈ zs → ∀ r ∈ att, a ≤ r.s ∧ r.s ≤ r.e ∧ r.e ≤ b) →
      obsItems zs = (obsSpans zs).map fun ab =>
        Item.ob ab.1 ab.2 ((attached zs).filter fun r => decide (ab.1 ≤ r.s ∧ r.e ≤ ab.2)) by
    exact this ys hp (fun a b att hm => (hobs.2 a b att hm).1)
  intro zs hpw hatt
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.pairwise_cons] at hpw
    have ih' := ih hpw.2 (fun a b att hm => hatt a b att (List.mem_cons_of_mem _ hm))
    cases z with
    | wd w => simpa [obsItems, obsSpans, attached] using ih'
    | ob a b att =>
      have h1 : att.filter (fun r => decide (a ≤ r.s ∧ r.e ≤ b)) = att :=
        List.filter_eq_self.mpr fun r hr => decide_eq_true (by
          have := hatt a b att List.mem_cons_self r hr; exact ⟨this.1, this.2.2⟩)
      have h2 : (attached zs).filter (fun r => decide (a ≤ r.s ∧ r.e ≤ b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        obtain ⟨it, hit, hr⟩ := List.mem_flatMap.mp hr
        cases it with
        | wd _ => simp at hr
        | ob a' b' att' =>
          have hlt := hpw.1 _ hit
          have hr' := hatt a' b' att' (List.mem_cons_of_mem _ hit) r hr
          simp only [Item.hi, Item.lo] at hlt
          simp only [decide_eq_true_eq]
          omega
      change Item.ob a b att :: obsItems zs =
        Item.ob a b ((att ++ attached zs).filter fun r => decide (a ≤ r.s ∧ r.e ≤ b)) ::
          (obsSpans zs).map fun ab =>
            Item.ob ab.1 ab.2 ((att ++ attached zs).filter fun r => decide (ab.1 ≤ r.s ∧ r.e ≤ ab.2))
      congr 1
      · rw [List.filter_append, h1, h2, List.append_nil]
      · rw [ih']
        refine List.map_congr_left fun ab hab => ?_
        obtain ⟨it, hit, heq⟩ := List.mem_filterMap.mp hab
        cases it with
        | wd _ => simp at heq
        | ob a' b' att' =>
          simp only [Option.some.injEq] at heq
          subst heq
          have hlt := hpw.1 _ hit
          simp only [Item.hi, Item.lo] at hlt
          have hzero : att.filter (fun r => decide (a' ≤ r.s ∧ r.e ≤ b')) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            have hr' := hatt a b att List.mem_cons_self r hr
            simp only [decide_eq_true_eq]
            omega
          rw [List.filter_append, hzero, List.nil_append]

private theorem list_eq_of_words_obsItems :
    ∀ {xs ys : List (Item d)},
      xs.Pairwise (fun x y => x.lo < y.lo) →
      ys.Pairwise (fun x y => x.lo < y.lo) →
      words xs = words ys →
      obsItems xs = obsItems ys →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | [], .wd w :: ys, _, _, hw, _ => by simp [words] at hw
  | [], .ob a b att :: ys, _, _, _, ho => by simp [obsItems] at ho
  | .wd w :: xs, [], _, _, hw, _ => by simp [words] at hw
  | .ob a b att :: xs, [], _, _, _, ho => by simp [obsItems] at ho
  | .wd w₁ :: xs, .wd w₂ :: ys, hpx, hpy, hw, ho => by
    simp only [words, List.filterMap_cons, List.cons.injEq] at hw
    obtain ⟨rfl, hw'⟩ := hw
    rw [List.pairwise_cons] at hpx hpy
    simp only [obsItems, List.filter_cons, Bool.false_eq_true, ite_false] at ho
    exact congrArg (.wd w₁ :: ·) (list_eq_of_words_obsItems hpx.2 hpy.2 hw' ho)
  | .ob a₁ b₁ att₁ :: xs, .ob a₂ b₂ att₂ :: ys, hpx, hpy, hw, ho => by
    simp only [obsItems, List.filter_cons, ite_true, List.cons.injEq] at ho
    obtain ⟨heq, ho'⟩ := ho
    cases heq
    rw [List.pairwise_cons] at hpx hpy
    simp only [words, List.filterMap_cons] at hw
    exact congrArg (.ob a₁ b₁ att₁ :: ·) (list_eq_of_words_obsItems hpx.2 hpy.2 hw ho')
  | .wd w :: xs, .ob a b att :: ys, hpx, hpy, hw, ho => by
    exfalso
    rw [List.pairwise_cons] at hpx hpy
    have hw_mem : w ∈ words (.ob a b att :: ys) := by rw [← hw]; simp [words]
    have hwd_in_ys : Item.wd w ∈ ys := by
      simp only [words, List.filterMap_cons, List.mem_filterMap] at hw_mem
      obtain ⟨it, hit, heq⟩ := hw_mem
      cases it <;> simp_all
    have ho_mem : Item.ob a b att ∈ obsItems (.wd w :: xs) := by rw [ho]; simp [obsItems]
    have hob_in_xs : Item.ob a b att ∈ xs := by
      simp only [obsItems, List.filter_cons, Bool.false_eq_true, ite_false, List.mem_filter] at ho_mem
      exact ho_mem.1
    have h1 := hpy.1 _ hwd_in_ys
    have h2 := hpx.1 _ hob_in_xs
    simp only [Item.lo] at h1 h2
    omega
  | .ob a b att :: xs, .wd w :: ys, hpx, hpy, hw, ho => by
    exfalso
    rw [List.pairwise_cons] at hpx hpy
    have hw_mem : w ∈ words (.ob a b att :: xs) := by rw [hw]; simp [words]
    have hwd_in_xs : Item.wd w ∈ xs := by
      simp only [words, List.filterMap_cons, List.mem_filterMap] at hw_mem
      obtain ⟨it, hit, heq⟩ := hw_mem
      cases it <;> simp_all
    have ho_mem : Item.ob a b att ∈ obsItems (.wd w :: ys) := by rw [← ho]; simp [obsItems]
    have hob_in_ys : Item.ob a b att ∈ ys := by
      simp only [obsItems, List.filter_cons, Bool.false_eq_true, ite_false, List.mem_filter] at ho_mem
      exact ho_mem.1
    have h1 := hpx.1 _ hwd_in_xs
    have h2 := hpy.1 _ hob_in_ys
    simp only [Item.lo] at h1 h2
    omega

theorem reconstruct_inj {g c₁ : ℕ} {c₀ ys₁ ys₂ : List (Item d)}
    (hc : InitOK g c₁ c₀) (hg : 2 ≤ g)
    (hf₁ : some ys₁ ∈ SC.Phi.finals g c₀) (hf₂ : some ys₂ ∈ SC.Phi.finals g c₀)
    (hp : pieces ys₁ = pieces ys₂) : ys₁ = ys₂ := by
  have hw : words ys₁ = words ys₂ := by rw [words_of_pieces, words_of_pieces, hp]
  have ha : attached ys₁ = attached ys₂ := by rw [attached_of_pieces, attached_of_pieces, hp]
  have hinv₁ := SC.Phi.final_facts hc hg hf₁
  have hinv₂ := SC.Phi.final_facts hc hg hf₂
  have hobs₁ := obsOK_reach hc hg (SC.Phi.reach_exec _ c₀ ys₁ SC.Phi.Reach.refl hf₁)
  have hobs₂ := obsOK_reach hc hg (SC.Phi.reach_exec _ c₀ ys₂ SC.Phi.Reach.refl hf₂)
  have hobU : obUnion ys₁ = obUnion ys₂ := by rw [hobs₁.1, hobs₂.1, ha]
  have hsp : obsSpans ys₁ = obsSpans ys₂ := by
    apply intervals_eq_of_union_eq
    · intro p hp
      obtain ⟨it, hit, heq⟩ := List.mem_filterMap.mp hp
      cases it with
      | wd _ => simp at heq
      | ob a b att => simp only [Option.some.injEq] at heq; subst heq; exact hinv₁.lohi _ hit
    · exact pairwise_filterMap (all_gaps hinv₁.gap hinv₁.lohi) fun x y hxy p q hp hq => by
        cases x <;> cases y <;> simp at hp hq
        subst hp; subst hq; simp only [Item.hi, Item.lo] at hxy; omega
    · intro p hp
      obtain ⟨it, hit, heq⟩ := List.mem_filterMap.mp hp
      cases it with
      | wd _ => simp at heq
      | ob a b att => simp only [Option.some.injEq] at heq; subst heq; exact hinv₂.lohi _ hit
    · exact pairwise_filterMap (all_gaps hinv₂.gap hinv₂.lohi) fun x y hxy p q hp hq => by
        cases x <;> cases y <;> simp at hp hq
        subst hp; subst hq; simp only [Item.hi, Item.lo] at hxy; omega
    · rw [ivListUnion_obsSpans, ivListUnion_obsSpans, hobU]
  have hoi : obsItems ys₁ = obsItems ys₂ := by
    rw [obsItems_eq_map_filter hg hinv₁ hobs₁, obsItems_eq_map_filter hg hinv₂ hobs₂, hsp, ha]
  have hlt₁ : ys₁.Pairwise (fun x y => x.lo < y.lo) :=
    (all_gaps hinv₁.gap hinv₁.lohi).imp_of_mem fun {x y} hx _ hxy => by
      have := hinv₁.lohi x hx; omega
  have hlt₂ : ys₂.Pairwise (fun x y => x.lo < y.lo) :=
    (all_gaps hinv₂.gap hinv₂.lohi).imp_of_mem fun {x y} hx _ hxy => by
      have := hinv₂.lohi x hx; omega
  exact list_eq_of_words_obsItems hlt₁ hlt₂ hw hoi

/-! ## 3. Piece ordering, normalization recovery, and degree invariance -/

private theorem piece_start_gt_of_all_lo_gt :
    ∀ {zs : List (Item d)} {y : ℕ},
      (∀ a b att, Item.ob a b att ∈ zs → ∀ r ∈ att, a ≤ r.s) →
      (∀ u ∈ zs, y < u.lo) →
      ∀ pc ∈ pieces zs, y < pc.start
  | [], _, _, _, _, hpc => by simp [pieces] at hpc
  | .wd w :: us, y, hatt, hlo, pc, hpc => by
    simp only [pieces, List.mem_cons] at hpc
    rcases hpc with rfl | hpc
    · exact hlo (.wd w) List.mem_cons_self
    · exact piece_start_gt_of_all_lo_gt
        (fun a b att hm => hatt a b att (List.mem_cons_of_mem _ hm))
        (fun u hu => hlo u (List.mem_cons_of_mem _ hu)) pc hpc
  | .ob a b att :: us, y, hatt, hlo, pc, hpc => by
    simp only [pieces, List.mem_append, List.mem_map] at hpc
    rcases hpc with ⟨r, hr, rfl⟩ | hpc
    · have h1 := hatt a b att List.mem_cons_self r hr
      have h2 := hlo (.ob a b att) List.mem_cons_self
      simp only [Item.lo, Piece.start] at h2 ⊢
      omega
    · exact piece_start_gt_of_all_lo_gt
        (fun a' b' att' hm => hatt a' b' att' (List.mem_cons_of_mem _ hm))
        (fun u hu => hlo u (List.mem_cons_of_mem _ hu)) pc hpc

theorem pieces_starts_strict {g : ℕ} {obs₀ : Finset ℕ} {ys : List (Item d)}
    (hinv : Inv g ys) (hobs : ObsOK obs₀ ys) :
    ((pieces ys).map Piece.start).Pairwise (· < ·) := by
  have hp := all_gaps hinv.gap hinv.lohi
  suffices ∀ (zs : List (Item d)),
      zs.Pairwise (fun x y => x.hi + g < y.lo) →
      (∀ z ∈ zs, z.lo ≤ z.hi) →
      (∀ a b att, Item.ob a b att ∈ zs →
        (∀ r ∈ att, a ≤ r.s ∧ r.s ≤ r.e ∧ r.e ≤ b) ∧ att.Pairwise (fun r₁ r₂ => r₁.e < r₂.s)) →
      ((pieces zs).map Piece.start).Pairwise (· < ·) by
    exact this ys hp hinv.lohi hobs.2
  intro zs hpw hlohi hatt
  induction zs with
  | nil => simp [pieces]
  | cons z zs ih =>
    rw [List.pairwise_cons] at hpw
    have ih' := ih hpw.2 (fun y hy => hlohi y (List.mem_cons_of_mem _ hy))
      (fun a b att hm => hatt a b att (List.mem_cons_of_mem _ hm))
    have hatt_tail : ∀ a b att, Item.ob a b att ∈ zs → ∀ r ∈ att, a ≤ r.s :=
      fun a b att hm r hr => ((hatt a b att (List.mem_cons_of_mem _ hm)).1 r hr).1
    cases z with
    | wd w =>
      simp only [pieces, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih'⟩
      intro s hs
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hs
      have hlo := hlohi (.wd w) List.mem_cons_self
      exact piece_start_gt_of_all_lo_gt hatt_tail (fun u hu => by
        have hlt := hpw.1 u hu
        change w.e + g < u.lo at hlt
        change w.s ≤ w.e at hlo
        change w.s < u.lo
        omega) pc hpc
    | ob a b att =>
      simp only [pieces, List.map_append, List.map_map, List.pairwise_append]
      obtain ⟨h1, h2⟩ := hatt a b att List.mem_cons_self
      refine ⟨?_, ih', ?_⟩
      · rw [List.pairwise_map]
        exact h2.imp_of_mem fun {r₁ r₂} hr₁ _ hlt => by
          have := h1 r₁ hr₁; simp only [Function.comp_def, Piece.start]; omega
      · intro s₁ hs₁ s₂ hs₂
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs₁
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hs₂
        have hr' := h1 r hr
        exact piece_start_gt_of_all_lo_gt hatt_tail (fun u hu => by
          have hlt := hpw.1 u hu
          change b + g < u.lo at hlt
          change r.s < u.lo
          omega) pc hpc

def encodePiece : Piece d → ℕ × (WWord d ⊕ SC.Phi.Rec d)
  | .wd w => (w.s, .inl (descOf w))
  | .att r => (r.s, .inr (attDescOf r))

private theorem side_shift_cancel {a : ℕ} {x : Side d} (h : a ≤ x.piv) :
    (x.shift (-(a : ℤ))).shift (a : ℤ) = x := by
  cases x with
  | mk piv lab =>
    dsimp only at h
    simp only [Side.shift]
    congr 1
    omega

private theorem descOf_recover {w : WWord d} (hle : w.s ≤ w.e) (hpos : w.StPos)
    (hwint : ∀ I ∈ w.wint, w.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ w.e) :
    (descOf w).shift (w.s : ℤ) = w := by
  cases w with
  | mk r st mrk =>
    cases r with
    | mk s e N osp deg l jn sc stg rn hist wint =>
      dsimp only at hle hwint
      simp only [descOf, WWord.shift]
      have hs : (((s : ℤ) + -(s : ℤ)).toNat + (s : ℤ)).toNat = s := by omega
      have he : (((e : ℤ) + -(s : ℤ)).toNat + (s : ℤ)).toNat = e := by omega
      have hst : (st.shift (-(s : ℤ))).shift (s : ℤ) = st := by
        unfold WWord.StPos at hpos
        dsimp only at hpos
        cases st with
        | U1 x => simp [WSt.shift, side_shift_cancel hpos.1]
        | U2 i L => simp [WSt.shift]; omega
        | U3 x i => simp [WSt.shift, side_shift_cancel hpos.1]; omega
        | CO x y => simp [WSt.shift, side_shift_cancel hpos.2.1, side_shift_cancel hpos.2.2.2.1]
        | CP x => simp [WSt.shift, side_shift_cancel hpos.1]
        | CD i => simp [WSt.shift]; omega
      have hwi : (wint.map fun I => ((I.1 + -(s : ℤ)).toNat, (I.2 + -(s : ℤ)).toNat)).map
          (fun I => ((I.1 + (s : ℤ)).toNat, (I.2 + (s : ℤ)).toNat)) = wint := by
        rw [List.map_map]
        calc wint.map ((fun I : ℕ × ℕ => ((I.1 + (s : ℤ)).toNat, (I.2 + (s : ℤ)).toNat)) ∘
              fun I : ℕ × ℕ => ((I.1 + -(s : ℤ)).toNat, (I.2 + -(s : ℤ)).toNat))
            = wint.map id := List.map_congr_left fun I hI => by
              have hI' := hwint I hI
              simp only [Function.comp_def, id_eq]
              ext <;> dsimp only <;> omega
          _ = wint := List.map_id wint
      rw [hs, he, hwi, hst]

private theorem attDescOf_recover {r : SC.Phi.Rec d} (hle : r.s ≤ r.e)
    (hwint : ∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e) :
    recShift (r.s : ℤ) (attDescOf r) = r := by
  cases r with
  | mk s e N osp deg l jn sc stg rn hist wint =>
    dsimp only at hle hwint
    simp only [attDescOf, recShift]
    have hs : (((s : ℤ) + -(s : ℤ)).toNat + (s : ℤ)).toNat = s := by omega
    have he : (((e : ℤ) + -(s : ℤ)).toNat + (s : ℤ)).toNat = e := by omega
    have hwi : (wint.map fun I => ((I.1 + -(s : ℤ)).toNat, (I.2 + -(s : ℤ)).toNat)).map
        (fun I => ((I.1 + (s : ℤ)).toNat, (I.2 + (s : ℤ)).toNat)) = wint := by
      rw [List.map_map]
      calc wint.map ((fun I : ℕ × ℕ => ((I.1 + (s : ℤ)).toNat, (I.2 + (s : ℤ)).toNat)) ∘
            fun I : ℕ × ℕ => ((I.1 + -(s : ℤ)).toNat, (I.2 + -(s : ℤ)).toNat))
          = wint.map id := List.map_congr_left fun I hI => by
            have hI' := hwint I hI
            simp only [Function.comp_def, id_eq]
            ext <;> dsimp only <;> omega
        _ = wint := List.map_id wint
    congr 1

theorem encodePiece_recover {g c₁ : ℕ} {c₀ ys : List (Item d)}
    (hc : InitOK g c₁ c₀) (hg : 2 ≤ g) (hf : some ys ∈ SC.Phi.finals g c₀)
    {pc : Piece d} (hpc : pc ∈ pieces ys) :
    (match encodePiece pc with
      | (s, .inl D) => Piece.wd (D.shift (s : ℤ))
      | (s, .inr D) => Piece.att (recShift (s : ℤ) D)) = pc := by
  have hinv := SC.Phi.final_facts hc hg hf
  cases pc with
  | wd w =>
    have hw : w ∈ words ys := by
      rw [words_of_pieces]; exact List.mem_filterMap.mpr ⟨.wd w, hpc, rfl⟩
    have hle : w.s ≤ w.e := hinv.lohi (.wd w) (SC.Phi.N.lemmaN_mem_words.mp hw)
    have hpos := (hinv.pos w hw).2
    have hwi := (SC.Phi.lemmaN hc hg hf w hw).2.1
    simp only [encodePiece, descOf_recover hle hpos hwi]
  | att r =>
    have hr : r ∈ attached ys := by
      rw [attached_of_pieces]; exact List.mem_filterMap.mpr ⟨.att r, hpc, rfl⟩
    have hle := ((SC.Words.rec_off hc hg hf).2 r hr).1
    have hwi := (SC.Words.lemmaN_att hc hg hf r hr).2.1
    simp only [encodePiece, attDescOf_recover hle hwi]

/-! ### Total degree invariance along `Reach` -/

def totalDeg (ys : List (Item d)) : ℕ := ((pieces ys).map Piece.deg).sum

theorem totalDeg_append (xs ys : List (Item d)) :
    totalDeg (xs ++ ys) = totalDeg xs + totalDeg ys := by
  simp [totalDeg, pieces_append]

private theorem totalDeg_two (x y : Item d) :
    totalDeg [x, y] = totalDeg [x] + totalDeg [y] := by
  simpa using totalDeg_append [x] [y]

private theorem totalDeg_three (x y z : Item d) :
    totalDeg [x, y, z] = totalDeg [x] + totalDeg [y] + totalDeg [z] := by
  simpa [totalDeg_two] using totalDeg_append [x, y] [z]

private theorem totalDeg_wd (w : WWord d) : totalDeg [.wd w] = w.deg := by
  simp [totalDeg, pieces, Piece.deg]

private theorem totalDeg_ob (a b : ℕ) (att : List (SC.Phi.Rec d)) :
    totalDeg [.ob a b att] = (att.map (·.deg)).sum := by
  simp [totalDeg, pieces, Piece.deg, List.map_map, Function.comp_def]

private theorem applyRun_deg (dir : Dir) (r : SC.Phi.Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).1.deg = r.deg := by
  cases dir <;> cases o <;> rfl

private theorem attachWin_deg {L R : Item d} {r : SC.Phi.Rec d} {jL jR : Bool} {win : List (Item d)}
    (hwin : attachWin L r R jL jR = some win) :
    totalDeg win = (if jL then 0 else totalDeg [L]) + r.deg +
      (match jL, L with | true, .ob _ _ att => (att.map (·.deg)).sum | _, _ => 0) +
      (if jR then 0 else totalDeg [R]) +
      (match jR, R with | true, .ob _ _ att => (att.map (·.deg)).sum | _, _ => 0) := by
  cases jL <;> cases L <;> cases jR <;> cases R <;>
    simp only [attachWin, Option.some.injEq, reduceCtorEq] at hwin
  all_goals subst win
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.singleton_append,
      totalDeg_two, totalDeg_wd, totalDeg_ob, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    omega

private theorem classify_deg {L R : Item d} {r : SC.Phi.Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool} {win : List (Item d)}
    (hwin : classify L r mk sides jL jR R = some win) :
    totalDeg win = totalDeg [L] + r.deg + totalDeg [R] := by
  rw [classify_eq] at hwin
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hwin
  unfold clNew at hy
  split at hy
  · cases hy
  dsimp only at hy
  let r1 := ((jw jR R).map fun x => r.absorb x.toRec .R).getD r
  let r2 := ((jw jL L).map fun x => r1.absorb x.toRec .L).getD r1
  change (if jo jL L || jo jR R then attNew L r2 R jL jR else _) = some y at hy
  split at hy
  · have hwin' : attachWin L r2 R jL jR = some (wrap L R jL jR y) := by
      rw [attachWin_eq, hy]; rfl
    have h := attachWin_deg hwin'
    dsimp only [r2, r1] at h
    cases jL <;> cases L <;> cases jR <;> cases R <;>
      simp [jw, SC.Phi.Rec.absorb, totalDeg_wd, totalDeg_ob] at h ⊢ <;> omega
  · rename_i _ h2
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    have hnil : totalDeg ([] : List (Item d)) = 0 := rfl
    cases jL <;> cases L <;> cases jR <;> cases R <;>
      simp [wrap, jo, jw, SC.Phi.Rec.absorb, totalDeg, pieces, Piece.deg] at h2 ⊢ <;>
      omega

private theorem doPair_deg {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {win : List (Item d)}
    (hwin : some win ∈ doPair g L w R r sides rl rr) :
    totalDeg win = totalDeg [L] + r.deg + totalDeg [R] := by
  unfold doPair at hwin
  obtain ⟨oL, -, hwin⟩ := List.mem_flatMap.mp hwin
  obtain ⟨oR, -, hwin⟩ := List.mem_map.mp hwin
  rw [classify_deg hwin, applyRun_deg, applyRun_deg]

private theorem doT_deg {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d} {p : ℕ}
    {win : List (Item d)} (hwin : some win ∈ doT g L w R r p) :
    totalDeg win = totalDeg [L] + r.deg + totalDeg [R] := by
  unfold doT at hwin
  rcases List.mem_append.mp hwin with h | h
  · split_ifs at h with hg
    · rw [List.mem_singleton] at h
      cases R with
      | ob a' b' att' =>
        simp only [Option.some.injEq] at h; subst win
        rw [totalDeg_two, totalDeg_ob, totalDeg_ob, List.map_cons, List.sum_cons]
        dsimp only
        omega
      | wd x =>
        cases hx : x.st <;> simp only [hx, Option.some.injEq, reduceCtorEq] at h
        all_goals subst win
        all_goals
          rw [totalDeg_two, totalDeg_wd, totalDeg_wd]
          simp only [SC.Phi.Rec.absorb]
          omega
    · simp at h
  · split_ifs at h with hg
    · rw [List.mem_singleton] at h
      cases L with
      | ob a b att =>
        simp only [Option.some.injEq] at h; subst win
        rw [totalDeg_two, totalDeg_ob, totalDeg_ob, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
      | wd x =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst win
          rw [totalDeg_two, totalDeg_wd, totalDeg_wd]
          simp only [SC.Phi.Rec.absorb]
          omega
        · cases h
    · simp at h

private theorem doChain_deg {g : ℕ} {L R : Item d} {w : WWord d} {r : SC.Phi.Rec d} {p : ℕ}
    {win : List (Item d)} (hwin : some win ∈ doChain g L w R r p) :
    totalDeg win = totalDeg [L] + r.deg + totalDeg [R] := by
  have h3 : ∀ w' : WWord d,
      totalDeg [L, .wd w', R] = totalDeg [L] + w'.deg + totalDeg [R] := fun w' => by
    rw [totalDeg_three, totalDeg_wd]
  unfold doChain at hwin
  rcases List.mem_append.mp hwin with h | h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton, Option.some.injEq] at h; subst win
      exact h3 _
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
      dsimp only at hx
      cases h1 : x.1 with
      | nil => rw [h1] at hx; dsimp only at hx; rw [doPair_deg hx]
      | cons l0 tl =>
        cases tl with
        | nil => rw [h1] at hx; dsimp only at hx; split at hx <;> rw [doPair_deg hx]
        | cons l1 tl' =>
          rw [h1] at hx; dsimp only at hx; rw [List.mem_singleton, Option.some.injEq] at hx; subst win
          exact h3 _
  · rw [doT_deg h]

private theorem stageAt_deg {g : ℕ} {L R : Item d} {w : WWord d} {win : List (Item d)}
    (hwin : some win ∈ stageAt g L w R) :
    totalDeg win = totalDeg [L, .wd w, R] := by
  have h3 : ∀ w' : WWord d,
      totalDeg [L, .wd w', R] = totalDeg [L] + w'.deg + totalDeg [R] := fun w' => by
    rw [totalDeg_three, totalDeg_wd]
  have hgoal : totalDeg [L, .wd w, R] = totalDeg [L] + w.deg + totalDeg [R] := by
    rw [totalDeg_three, totalDeg_wd]
  rw [hgoal]
  unfold stageAt at hwin
  cases hmk : w.mrk <;> cases hst : w.st <;> simp only [hmk, hst] at hwin
  · simp only [List.mem_append, List.mem_map, Option.some.injEq] at hwin
    rcases hwin with ((h | ⟨y, -, h⟩) | h) | h
    · rw [doChain_deg h]
    · subst win; exact h3 _
    · rw [doPair_deg h]
    · rw [doPair_deg h]
  · rename_i i Lf
    simp only [List.mem_append] at hwin
    rcases hwin with ((h | h) | h) | h
    · cases Lf with
      | M => dsimp only at h; rw [List.mem_singleton, Option.some.injEq] at h; subst win; exact h3 _
      | F => dsimp only at h; rw [doChain_deg h]
    · cases Lf with
      | M =>
        dsimp only at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨y, -, h⟩ := List.mem_map.mp h
          have := Option.some.inj h; subst win; exact h3 _
        · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp h
          rw [doPair_deg h]
      | F => simp at h
    · obtain ⟨y, -, h⟩ := List.mem_flatMap.mp h
      rw [doPair_deg h]
    · rw [doPair_deg h]
  · rcases List.mem_append.mp hwin with h | h
    · obtain ⟨ℓ, -, h⟩ := List.mem_map.mp h
      have := Option.some.inj h; subst win; exact h3 _
    · rw [doPair_deg h]
  · simp at hwin
  · simp at hwin
  · simp at hwin
  · rw [List.mem_singleton, Option.some.injEq] at hwin; subst win; exact h3 _
  · rename_i i Lf
    rcases List.mem_append.mp hwin with h | h
    · cases Lf with
      | M =>
        dsimp only at h
        obtain ⟨ℓ, -, h⟩ := List.mem_map.mp h
        have := Option.some.inj h; subst win; exact h3 _
      | F => simp at h
    · rw [doPair_deg h]
  · rw [List.mem_singleton, Option.some.injEq] at hwin; subst win; exact h3 _
  · simp at hwin
  · simp at hwin
  · simp at hwin

theorem totalDeg_reach {g : ℕ} {c₀ ys : List (Item d)} (hr : SC.Phi.Reach g c₀ ys) :
    totalDeg ys = totalDeg c₀ := by
  induction hr with
  | refl => rfl
  | @tail c' c'' _ hstep ih =>
    unfold SC.Phi.step at hstep
    split_ifs at hstep with hunf
    swap
    · simp at hstep
    cases hfc : focus c' with
    | none => simp [hfc] at hstep
    | some q =>
      rcases q with ⟨pre, L, w, R, suf⟩
      rw [hfc] at hstep
      obtain ⟨o, ho, hmap⟩ := List.mem_map.mp hstep
      cases o with
      | none => simp at hmap
      | some win =>
        simp only [Option.map_some, Option.some.injEq] at hmap
        subst c''
        have heq : c' = pre ++ [L, .wd w, R] ++ suf := by
          simpa [List.append_assoc] using (focus_spec hfc).1
        rw [totalDeg_append, totalDeg_append, stageAt_deg ho, ← totalDeg_append,
          ← totalDeg_append, ← heq, ih]

end ObsInv

end CritFPTAS.CA1V2J.P25.altAgy.Configs
end
