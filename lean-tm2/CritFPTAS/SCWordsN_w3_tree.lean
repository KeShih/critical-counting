import CritFPTAS.SCWordsDefs
import CritFPTAS.SCWordsN_lemmaN_att
import CritFPTAS.SCWordsN_orig_shape_count

/-!
# SC-WORDS node proof: W3-TREE (`w3_tree`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:146`; source: `proof/words.md:132–134`.
Reused: `CritFPTAS.SC.Phi.{lemmaI, lemmaC, lemmaT_word, lemmaN, lemmaC_bound, reach_exec,
gapRule_append}`, `CritFPTAS.SC.Phi.N.{lemmaI_focus_spec, lemmaI_step_shape, lemmaI_runOutL,
lemmaI_runOutR, lemmaI_mem_sidesRange, lemmaN_reach, lemmaN_mem_words}`,
`CritFPTAS.SC.Words.{DTree, LeafRec, leaves, StageOK, atLen, count, PathHyps, descOf, recShift,
attDescOf, descSet, attSet, sum_len_le_of_disjoint, w3_pos, span_att, origShape, origShapes,
lemmaN_att_proof, orig_shape_count_proof}`, `CritFPTAS.SC.Words.N.lemmaN_att_reach`.
-/

namespace CritFPTAS.SC.Words

open Real Finset

section W3Tree

open CritFPTAS.SC.Phi

/-! ## 1. Value-carrying description trees (`LTree`) -/

private inductive LTree (α : Type)
  | dead
  | leaf (x : α)
  | orig (n : ℕ) (kids : ℕ → LTree α)
  | stage (n : ℕ) (kids : ℕ → LTree α)
  | run (M : ℕ) (kids : ℕ → LTree α)
  | pos (m : ℕ) (kids : ℕ → LTree α)

private def LTree.toDTree {α : Type} : LTree α → DTree
  | .dead => .stage 0 (fun _ => .leaf 0)
  | .leaf _ => .leaf 0
  | .orig n k => .orig n (fun i => (k i).toDTree)
  | .stage n k => .stage n (fun i => (k i).toDTree)
  | .run M k => .run M (fun a => (k a).toDTree)
  | .pos m k => .pos m (fun i => (k i).toDTree)

private def LTree.vals {α : Type} (Dp : ℕ) : LTree α → List α
  | .dead => []
  | .leaf x => [x]
  | .orig n k => (List.range n).flatMap fun i => (k i).vals Dp
  | .stage n k => (List.range n).flatMap fun i => (k i).vals Dp
  | .run M k => (List.range (M + 1)).flatMap fun a => (k a).vals Dp
  | .pos m k => (List.range (Dp * m + 1)).flatMap fun i => (k i).vals Dp

private theorem vals_length_eq {α : Type} (Dp : ℕ) :
    ∀ T : LTree α, (T.vals Dp).length = (leaves Dp T.toDTree).length
  | .dead => by simp [LTree.vals, LTree.toDTree, leaves]
  | .leaf _ => by simp [LTree.vals, LTree.toDTree, leaves]
  | .orig n k => by
      simp only [LTree.vals, LTree.toDTree, leaves, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.length_map, vals_length_eq Dp (k i)]
  | .stage n k => by
      simp only [LTree.vals, LTree.toDTree, leaves, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.length_map, vals_length_eq Dp (k i)]
  | .run M k => by
      simp only [LTree.vals, LTree.toDTree, leaves, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [List.length_map, vals_length_eq Dp (k a)]
  | .pos m k => by
      simp only [LTree.vals, LTree.toDTree, leaves, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.length_map, vals_length_eq Dp (k i)]

private theorem list_filter_eq_self {α : Type} (L : List α) (p : α → Bool)
    (h : ∀ x ∈ L, p x = true) : L.filter p = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      simp only [List.filter_cons, h a List.mem_cons_self, if_true]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem ncard_le_count_of_subset_vals {α : Type} {S : Set α} (Dp l : ℕ) (T : LTree α)
    (hlen : ∀ p ∈ leaves Dp T.toDTree, p.len = l)
    (hsub : ∀ x ∈ S, x ∈ T.vals Dp) :
    S.Finite ∧ S.ncard ≤ count Dp T.toDTree l := by
  classical
  have hsub' : S ⊆ ((T.vals Dp).toFinset : Set α) := fun x hx => by
    simpa using hsub x hx
  have hcnt : count Dp T.toDTree l = (T.vals Dp).length := by
    unfold count atLen
    rw [list_filter_eq_self _ _ (fun p hp => by simp [hlen p hp]), vals_length_eq]
  refine ⟨((T.vals Dp).toFinset.finite_toSet).subset hsub', ?_⟩
  rw [hcnt]
  calc S.ncard ≤ ((T.vals Dp).toFinset : Set α).ncard :=
          Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
    _ = (T.vals Dp).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (T.vals Dp).length := List.toFinset_card_le _

private def LeavesOK (Dp C0 k l ns nr cl np ws : ℕ) (t : DTree) : Prop :=
  ∀ p ∈ leaves Dp t,
    p.ao = 1 ∧ ns + p.ns ≤ 2 * k ∧ nr + p.nr ≤ 2 * (ns + p.ns) ∧
      cl + p.len = l ∧ np + p.np ≤ k ∧ ws + p.ws ≤ C0 * k + l

private theorem leavesOK_dead {α : Type} {Dp C0 k l ns nr cl np ws : ℕ} :
    LeavesOK Dp C0 k l ns nr cl np ws (LTree.dead (α := α)).toDTree := by
  intro p hp; simp [LTree.toDTree, leaves] at hp

private theorem stageOK_dead {α : Type} {A : ℕ} :
    StageOK A (LTree.dead (α := α)).toDTree := by
  simp [LTree.toDTree, StageOK]

private theorem leavesOK_leaf {α : Type} {Dp C0 k l ns nr cl np ws : ℕ} {x : α}
    (h1 : ns ≤ 2 * k) (h2 : nr ≤ 2 * ns) (h3 : cl = l) (h4 : np ≤ k) (h5 : ws ≤ C0 * k + l) :
    LeavesOK Dp C0 k l ns nr cl np ws (LTree.leaf x).toDTree := by
  intro p hp
  simp [LTree.toDTree, leaves] at hp
  subst hp
  exact ⟨rfl, by simpa, by simpa, by simpa, by simpa, by simpa⟩

private theorem leavesOK_stage {α : Type} {Dp C0 k l ns nr cl np ws n : ℕ} {f : ℕ → LTree α}
    (h : ∀ i < n, LeavesOK Dp C0 k l (ns + 1) nr cl np ws (f i).toDTree) :
    LeavesOK Dp C0 k l ns nr cl np ws (LTree.stage n f).toDTree := by
  intro p hp
  simp only [LTree.toDTree, leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨i, hi, q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i hi q hq
  exact ⟨h1, by dsimp; omega, by dsimp; omega, h4, h5, h6⟩

private theorem leavesOK_run {α : Type} {Dp C0 k l ns nr cl np ws M : ℕ} {f : ℕ → LTree α}
    (h : ∀ a ≤ M, LeavesOK Dp C0 k l ns (nr + 1) (cl + a) np ws (f a).toDTree) :
    LeavesOK Dp C0 k l ns nr cl np ws (LTree.run M f).toDTree := by
  intro p hp
  simp only [LTree.toDTree, leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨a, ha, q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a (by omega) q hq
  exact ⟨h1, h2, by dsimp; omega, by dsimp; omega, h5, h6⟩

private theorem leavesOK_pos {α : Type} {Dp C0 k l ns nr cl np ws m : ℕ} {f : ℕ → LTree α}
    (h : ∀ i < Dp * m + 1, LeavesOK Dp C0 k l ns nr cl (np + 1) (ws + m) (f i).toDTree) :
    LeavesOK Dp C0 k l ns nr cl np ws (LTree.pos m f).toDTree := by
  intro p hp
  simp only [LTree.toDTree, leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨i, hi, q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i hi q hq
  exact ⟨h1, h2, h3, h4, by dsimp; omega, by dsimp; omega⟩

private theorem pathHyps_of_orig {α : Type} {Dp Cv C0 k l n : ℕ} {f : ℕ → LTree α}
    (hn : n ≤ Cv ^ k) (h : ∀ i < n, LeavesOK Dp C0 k l 0 0 0 0 0 (f i).toDTree) :
    PathHyps Dp Cv C0 k l (LTree.orig n f).toDTree ∧
      ∀ p ∈ leaves Dp (LTree.orig n f).toDTree, p.len = l := by
  have hall : ∀ p ∈ leaves Dp (LTree.orig n f).toDTree,
      p.ao ≤ Cv ^ k ∧ p.ns ≤ 2 * k ∧ p.nr ≤ 2 * p.ns ∧ p.len = l ∧ p.np ≤ k ∧
        p.ws ≤ C0 * k + l := by
    intro p hp
    simp only [LTree.toDTree, leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, hi, q, hq, rfl⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i hi q hq
    refine ⟨?_, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5,
      by simpa using h6⟩
    dsimp; rw [h1, mul_one]; exact hn
  refine ⟨fun p hp => ?_, fun p hp => (hall p hp).2.2.2.1⟩
  have hp' : p ∈ leaves Dp (LTree.orig n f).toDTree := (List.mem_filter.mp hp).1
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hall p hp'
  exact ⟨h1, h2, h3, h5, h6⟩

private theorem mem_vals_orig {α : Type} {Dp n i : ℕ} {f : ℕ → LTree α} {x : α}
    (hi : i < n) (hx : x ∈ (f i).vals Dp) : x ∈ (LTree.orig n f).vals Dp := by
  simp only [LTree.vals, List.mem_flatMap, List.mem_range]
  exact ⟨i, hi, hx⟩

private theorem mem_vals_stage {α : Type} {Dp n i : ℕ} {f : ℕ → LTree α} {x : α}
    (hi : i < n) (hx : x ∈ (f i).vals Dp) : x ∈ (LTree.stage n f).vals Dp := by
  simp only [LTree.vals, List.mem_flatMap, List.mem_range]
  exact ⟨i, hi, hx⟩

private theorem mem_vals_run {α : Type} {Dp M a : ℕ} {f : ℕ → LTree α} {x : α}
    (ha : a ≤ M) (hx : x ∈ (f a).vals Dp) : x ∈ (LTree.run M f).vals Dp := by
  simp only [LTree.vals, List.mem_flatMap, List.mem_range]
  exact ⟨a, by omega, hx⟩

private theorem mem_vals_pos {α : Type} {Dp m i : ℕ} {f : ℕ → LTree α} {x : α}
    (hi : i < Dp * m + 1) (hx : x ∈ (f i).vals Dp) : x ∈ (LTree.pos m f).vals Dp := by
  simp only [LTree.vals, List.mem_flatMap, List.mem_range]
  exact ⟨i, hi, hx⟩

/-! ## 2. Schedules and original-shape helpers -/

private abbrev OrigShape (d : ℕ) := ℕ × Bool × ℕ × Option (Fin (d - 1))

private def boolListsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolListsOfLen n).map (false :: ·) ++ (boolListsOfLen n).map (true :: ·)

private theorem boolListsOfLen_length (n : ℕ) : (boolListsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => simp [boolListsOfLen]
  | succ n ih => simp [boolListsOfLen, ih, pow_succ]; omega

private theorem mem_boolListsOfLen : ∀ (L : List Bool), L ∈ boolListsOfLen L.length
  | [] => by simp [boolListsOfLen]
  | false :: t => by
      simp only [List.length_cons, boolListsOfLen, List.mem_append, List.mem_map]
      exact Or.inl ⟨t, mem_boolListsOfLen t, rfl⟩
  | true :: t => by
      simp only [List.length_cons, boolListsOfLen, List.mem_append, List.mem_map]
      exact Or.inr ⟨t, mem_boolListsOfLen t, rfl⟩

private def schedList (m : ℕ) : List (List Bool) :=
  (List.range (m + 1)).flatMap boolListsOfLen

private theorem mem_schedList {m : ℕ} {L : List Bool} (h : L.length ≤ m) : L ∈ schedList m := by
  simp only [schedList, List.mem_flatMap, List.mem_range]
  exact ⟨L.length, by omega, mem_boolListsOfLen L⟩

private theorem schedList_length (m : ℕ) : (schedList m).length < 2 ^ (m + 1) := by
  unfold schedList
  induction m with
  | zero => simp [boolListsOfLen]
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, boolListsOfLen_length]
      rw [pow_succ]
      omega

private theorem two_pow_three_mul_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (3 * k + 1) ≤ 16 ^ k := by
  have h1 : 2 ^ (3 * k + 1) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (4 * k) = 16 ^ k := by rw [pow_mul]; norm_num
  omega

private theorem length_flatMap_pair {α β : Type} (L : List α) (M : List β) :
    (L.flatMap fun a => M.map fun b => (a, b)).length = L.length * M.length := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

private theorem origShapes_append {d c₁ k₁ k₂ : ℕ} {o₁ o₂ : List (OrigShape d)}
    (h1 : o₁ ∈ origShapes d c₁ k₁) (h2 : o₂ ∈ origShapes d c₁ k₂) :
    o₁ ++ o₂ ∈ origShapes d c₁ (k₁ + k₂) := by
  obtain ⟨s1, m1⟩ := h1
  obtain ⟨s2, m2⟩ := h2
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.map_append, List.sum_append, s1, s2]
  · rcases List.mem_append.mp hx with h | h
    · exact m1 x h
    · exact m2 x h

/-! ## 3. Working-interval sums and shift equivariance -/

private def wintSum (L : List (ℕ × ℕ)) : ℕ := (L.map fun I => I.2 + 1 - I.1).sum

private theorem wintSum_nil : wintSum [] = 0 := rfl

private theorem wintSum_append (a b : List (ℕ × ℕ)) :
    wintSum (a ++ b) = wintSum a + wintSum b := by
  simp [wintSum, List.map_append, List.sum_append]

private theorem wintSum_singleton (a b : ℕ) : wintSum [(a, b)] = b + 1 - a := by
  simp [wintSum]

private def RecPosOK {d : ℕ} (r : Rec d) : Prop :=
  r.s ≤ r.e ∧ ∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e

private def WordPosOK {d : ℕ} (w : WWord d) : Prop :=
  RecPosOK w.toRec ∧ w.StPos

private theorem wordPosOK_of_inv_wi {d g : ℕ} {c : List (Item d)} {w : WWord d}
    (hI : Inv g c) (hW : ∀ x ∈ words c, Phi.N.lemmaN_WI x) (hw : w ∈ words c) :
    WordPosOK w := by
  have hmem : Item.wd w ∈ c := Phi.N.lemmaN_mem_words.mp hw
  have hse : w.s ≤ w.e := hI.lohi (Item.wd w) hmem
  exact ⟨⟨hse, (hW w hw).1.2.1⟩, (hI.pos w hw).2⟩

private theorem recShift_toRec {d : ℕ} (δ : ℤ) (w : WWord d) :
    (w.shift δ).toRec = recShift δ w.toRec := rfl

private theorem toNat_add_shift {a : ℕ} {δ₁ δ₂ : ℤ} (h1 : 0 ≤ (a : ℤ) + δ₁) :
    (((a : ℤ) + δ₁).toNat + δ₂).toNat = ((a : ℤ) + (δ₁ + δ₂)).toNat := by
  rw [Int.toNat_of_nonneg h1, add_assoc]

private theorem recShift_add {d : ℕ} (δ₁ δ₂ : ℤ) {r : Rec d} (hr : RecPosOK r)
    (h1 : 0 ≤ (r.s : ℤ) + δ₁) :
    recShift δ₂ (recShift δ₁ r) = recShift (δ₁ + δ₂) r := by
  cases r with
  | mk s e N osp deg l jn sc stg rn hist wint =>
      rcases hr with ⟨hse, hwi⟩
      dsimp only at h1 hse hwi
      simp only [recShift, List.map_map, Rec.mk.injEq, true_and]
      refine ⟨toNat_add_shift h1, toNat_add_shift (by omega), ?_⟩
      refine List.map_congr_left fun I hI => ?_
      obtain ⟨hI1, hI2, -⟩ := hwi I hI
      exact Prod.ext (toNat_add_shift (by omega)) (toNat_add_shift (by omega))

private theorem side_shift_add {d : ℕ} (δ₁ δ₂ : ℤ) {x : Side d} (h1 : 0 ≤ (x.piv : ℤ) + δ₁) :
    (x.shift δ₁).shift δ₂ = x.shift (δ₁ + δ₂) := by
  cases x
  simp only [Side.shift, Side.mk.injEq, and_true]
  exact toNat_add_shift h1

private theorem wword_shift_add {d : ℕ} (δ₁ δ₂ : ℤ) {w : WWord d} (hw : WordPosOK w)
    (h1 : 0 ≤ (w.s : ℤ) + δ₁) :
    (w.shift δ₁).shift δ₂ = w.shift (δ₁ + δ₂) := by
  rcases w with ⟨r, st, mk⟩
  obtain ⟨hr, hsp⟩ := hw
  have h1' : 0 ≤ (r.s : ℤ) + δ₁ := h1
  show WWord.mk (recShift δ₂ (recShift δ₁ r)) ((st.shift δ₁).shift δ₂) mk =
    WWord.mk (recShift (δ₁ + δ₂) r) (st.shift (δ₁ + δ₂)) mk
  congr 1
  · exact recShift_add δ₁ δ₂ hr h1'
  · unfold WWord.StPos at hsp
    cases st with
    | U1 x =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega)]
    | U2 i Lf =>
        dsimp only at hsp
        simp only [WSt.shift, toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | U3 x i =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega),
          toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | CO x y =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega),
          side_shift_add δ₁ δ₂ (x := y) (by omega)]
    | CP x =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega)]
    | CD i =>
        dsimp only at hsp
        simp only [WSt.shift, toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]

private theorem shift_descOf {d : ℕ} {w : WWord d} (hw : WordPosOK w) (b : ℤ) :
    (descOf w).shift b = w.shift (b - (w.s : ℤ)) := by
  unfold descOf
  rw [wword_shift_add _ _ hw (by omega)]
  congr 1; omega

private theorem descOf_shift {d : ℕ} {w : WWord d} (hw : WordPosOK w) (δ : ℤ)
    (h1 : 0 ≤ (w.s : ℤ) + δ) : descOf (w.shift δ) = descOf w := by
  unfold descOf
  have hs : ((w.shift δ).s : ℤ) = (w.s : ℤ) + δ := by
    show (((w.s : ℤ) + δ).toNat : ℤ) = (w.s : ℤ) + δ
    exact Int.toNat_of_nonneg h1
  rw [hs, wword_shift_add δ _ hw h1]
  congr 1; omega

private theorem attDescOf_recShift {d : ℕ} {r : Rec d} (hr : RecPosOK r) (δ : ℤ)
    (h1 : 0 ≤ (r.s : ℤ) + δ) : attDescOf (recShift δ r) = attDescOf r := by
  unfold attDescOf
  have hs : ((recShift δ r).s : ℤ) = (r.s : ℤ) + δ := by
    show (((r.s : ℤ) + δ).toNat : ℤ) = (r.s : ℤ) + δ
    exact Int.toNat_of_nonneg h1
  rw [hs, recShift_add δ _ hr h1]
  congr 1; omega

private theorem descOf_s {d : ℕ} (w : WWord d) : (descOf w).s = 0 := by
  show ((w.s : ℤ) + -(w.s : ℤ)).toNat = 0; simp

private theorem descOf_e {d : ℕ} {w : WWord d} (h : w.s ≤ w.e) : (descOf w).e = w.e - w.s := by
  show ((w.e : ℤ) + -(w.s : ℤ)).toNat = w.e - w.s; omega

private theorem recShift_absorb {d : ℕ} (δ : ℤ) (a b : Rec d) (dir : Dir) :
    recShift δ (a.absorb b dir) = (recShift δ a).absorb (recShift δ b) dir := by
  cases a; cases b
  simp only [recShift, Rec.absorb, List.map_append, Rec.mk.injEq, and_true]
  exact ⟨by omega, by omega⟩

private def routShift {d : ℕ} (δ : ℤ) : ROut d → ROut d
  | .none => .none
  | .succ a x => .succ a (x.shift δ)
  | .exh a => .exh a

private theorem applyRun_recShift {d : ℕ} (δ : ℤ) (dir : Dir) (r : Rec d)
    (sides : List (Side d)) (o : ROut d) :
    applyRun dir (recShift δ r) (sides.map (Side.shift δ)) (routShift δ o) =
      (recShift δ (applyRun dir r sides o).1, (applyRun dir r sides o).2.1.map (Side.shift δ),
        (applyRun dir r sides o).2.2) := by
  cases o with
  | none => rfl
  | exh a => rfl
  | succ a x =>
      cases r
      cases dir <;>
      · simp only [applyRun, routShift, succRec, recShift, Side.shift, List.map_append,
          List.map_cons, List.map_nil, Prod.mk.injEq, Rec.mk.injEq, and_true, true_and]
        omega

private theorem wst_unfinished_shift {d : ℕ} (δ : ℤ) (st : WSt d) :
    (st.shift δ).unfinished = st.unfinished := by
  cases st <;> rfl

private theorem wst_sides_shift {d : ℕ} (δ : ℤ) (st : WSt d) :
    (st.shift δ).sides = st.sides.map (Side.shift δ) := by
  cases st <;> rfl

private theorem wst_isCP_shift {d : ℕ} (δ : ℤ) (st : WSt d) :
    (st.shift δ).isCP = st.isCP := by
  cases st <;> rfl

private theorem wst_cdPiv_shift {d : ℕ} (δ : ℤ) (st : WSt d) :
    (st.shift δ).cdPiv = st.cdPiv.map (fun j => ((j : ℤ) + δ).toNat) := by
  cases st <;> rfl

/-- Matching item for shifted neighbour in `classify`: unjoined items become empty obstacles;
joined words shift by `δ`; joined obstacles keep only their shifted boundary (`hi` for L, `lo` for R). -/
private def MatchL {d : ℕ} (δ : ℤ) (jL : Bool) (L L' : Item d) : Prop :=
  match jL, L with
  | true, .wd x => L' = .wd (x.shift δ)
  | true, .ob _ b _ => 0 ≤ (b : ℤ) + δ ∧ ∃ a', L' = .ob a' ((b : ℤ) + δ).toNat []
  | false, _ => ∃ a' b', L' = .ob a' b' []

private def MatchR {d : ℕ} (δ : ℤ) (jR : Bool) (R R' : Item d) : Prop :=
  match jR, R with
  | true, .wd x => R' = .wd (x.shift δ)
  | true, .ob a _ _ => 1 ≤ a ∧ 0 ≤ (a : ℤ) - 1 + δ ∧ ∃ b', R' = .ob ((a : ℤ) + δ).toNat b' []
  | false, _ => ∃ a' b', R' = .ob a' b' []

private theorem attachWin_shift {d : ℕ} {δ : ℤ} {L L' R R' : Item d} {r : Rec d} {jL jR : Bool}
    (hL : MatchL δ jL L L') (hR : MatchR δ jR R R')
    (hrs : 0 ≤ (r.s : ℤ) + δ)
    (hrse : r.s ≤ r.e)
    (hLob : ∀ a b att, L = .ob a b att → jL = true → b < r.s)
    (hRob : ∀ a' b' att', R = .ob a' b' att' → jR = true → r.e < a')
    {win : List (Item d)} (h : attachWin L r R jL jR = some win) :
    ∃ (rNew : Rec d) (win' : List (Item d)),
      attachWin L' (recShift δ r) R' jL jR = some win' ∧
      words win' = [] ∧
      attached win' = [recShift δ rNew] ∧
      rNew ∈ attached win ∧
      rNew.s ≤ rNew.e ∧
      0 ≤ (rNew.s : ℤ) + δ ∧
      (rNew.N = r.N ∧ rNew.deg = r.deg ∧ rNew.stg = r.stg ∧
        rNew.rn = r.rn ∧ rNew.l = r.l ∧ rNew.wint = r.wint) ∧
      (∀ it ∈ win, match it with
        | .wd x => x ∈ words [L, R]
        | .ob _ _ att => ∀ q ∈ att, q = rNew ∨ q ∈ attached [L, R]) := by
  cases jL <;> cases L <;> cases jR <;> cases R
  all_goals
    simp only [MatchL, MatchR] at hL hR
    simp only [attachWin] at h
  all_goals try (cases h; done)
  -- Case 1: jL = false, L = ob, jR = true, R = ob
  · rename_i a b att a' b' att'
    obtain ⟨la, lb, rfl⟩ := hL
    obtain ⟨ha1, haδ, rb, rfl⟩ := hR
    have hlt := hRob a' b' att' rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with e := a' - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, hrs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append,
        attached, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons.injEq, and_true]
      cases r; simp only [recShift, Item.lo, Rec.mk.injEq, true_and, and_true]; omega
    · simp [attached, Item.lo]
    · intro it hit
      simp at hit
      rcases hit with rfl | rfl
      · intro q hq; exact Or.inr (by simp [attached, hq])
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (by simp [attached, hq])
  -- Case 2: jL = false, L = wd, jR = true, R = ob
  · rename_i wL a' b' att'
    obtain ⟨la, lb, rfl⟩ := hL
    obtain ⟨ha1, haδ, rb, rfl⟩ := hR
    have hlt := hRob a' b' att' rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with e := a' - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, hrs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append,
        attached, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons.injEq, and_true]
      cases r; simp only [recShift, Item.lo, Rec.mk.injEq, true_and, and_true]; omega
    · simp [attached, Item.lo]
    · intro it hit
      simp at hit
      rcases hit with rfl | rfl
      · simp [words]
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (by simp [attached, hq])
  -- Case 3: jL = true, L = ob, jR = false, R = ob
  · rename_i a b att a' b' att'
    obtain ⟨hbδ, la, rfl⟩ := hL
    obtain ⟨ra, rb, rfl⟩ := hR
    have hlt := hLob a b att rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, by dsimp; omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
        attached, List.flatMap_cons, List.flatMap_nil, List.cons.injEq, and_true]
      cases r; simp only [recShift, Rec.mk.injEq, and_true]; omega
    · simp [attached]
    · intro it hit
      simp at hit
      rcases hit with rfl | rfl
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact Or.inr (by simp [attached, hq])
        · exact Or.inl rfl
      · intro q hq; exact Or.inr (by simp [attached, hq])
  -- Case 4: jL = true, L = ob, jR = false, R = wd
  · rename_i a b att wR
    obtain ⟨hbδ, la, rfl⟩ := hL
    obtain ⟨ra, rb, rfl⟩ := hR
    have hlt := hLob a b att rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, by dsimp; omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
        attached, List.flatMap_cons, List.flatMap_nil, List.cons.injEq, and_true]
      cases r; simp only [recShift, Rec.mk.injEq, and_true]; omega
    · simp [attached]
    · intro it hit
      simp at hit
      rcases hit with rfl | rfl
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact Or.inr (by simp [attached, hq])
        · exact Or.inl rfl
      · simp [words]
  -- Case 5: jL = true, L = ob, jR = true, R = ob
  · rename_i a b att a' b' att'
    obtain ⟨hbδ, la, rfl⟩ := hL
    obtain ⟨ha1, haδ, rb, rfl⟩ := hR
    have hltL := hLob a b att rfl rfl
    have hltR := hRob a' b' att' rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, by dsimp; omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [List.nil_append, List.append_nil, attached, List.flatMap_cons, List.flatMap_nil,
        List.cons.injEq, and_true]
      cases r; simp only [recShift, Rec.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
    · simp [attached]
    · intro it hit
      simp at hit; subst hit
      intro q hq
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact Or.inr (by simp [attached, hq])
      · exact Or.inl rfl
      · exact Or.inr (by simp [attached, hq])
  -- Case 6: jL = true, L = ob, jR = true, R = wd
  · rename_i a b att wR
    obtain ⟨hbδ, la, rfl⟩ := hL
    subst hR
    have hlt := hLob a b att rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, by dsimp; omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [if_true, List.nil_append, List.append_nil, attached, List.flatMap_cons,
        List.flatMap_nil, List.cons.injEq, and_true]
      cases r; simp only [recShift, Rec.mk.injEq, and_true]; omega
    · simp [attached]
    · intro it hit
      simp at hit; subst hit
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact Or.inr (by simp [attached, hq])
      · exact Or.inl rfl
  -- Case 7: jL = true, L = wd, jR = true, R = ob
  · rename_i wL a' b' att'
    subst hL
    obtain ⟨ha1, haδ, rb, rfl⟩ := hR
    have hlt := hRob a' b' att' rfl rfl
    simp only [Option.some.injEq] at h; subst h
    refine ⟨{ r with e := a' - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] }, _,
      rfl, ?_, ?_, ?_, by dsimp; omega, hrs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [words]
    · simp only [if_true, List.nil_append, List.append_nil, attached, List.flatMap_cons,
        List.flatMap_nil, List.cons.injEq, and_true]
      cases r; simp only [recShift, Item.lo, Rec.mk.injEq, true_and, and_true]; omega
    · simp [attached, Item.lo]
    · intro it hit
      simp at hit; subst hit
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (by simp [attached, hq])

private def joinWd {d : ℕ} (j : Bool) (it : Item d) : Option (WWord d) :=
  match j, it with | true, .wd x => some x | _, _ => none

private def joinOb {d : ℕ} (j : Bool) (it : Item d) : Bool :=
  match j, it with | true, .ob _ _ _ => true | _, _ => false

private def absorbR {d : ℕ} (R : Item d) (r : Rec d) (jR : Bool) : Rec d :=
  match joinWd jR R with | some x => r.absorb x.toRec .R | none => r

private def absorbLR {d : ℕ} (L R : Item d) (r : Rec d) (jL jR : Bool) : Rec d :=
  match joinWd jL L with | some x => (absorbR R r jR).absorb x.toRec .L | none => absorbR R r jR

private theorem classify_eq_helpers {d : ℕ} (L : Item d) (r : Rec d) (mk : Bool)
    (sides : List (Side d)) (jL jR : Bool) (R : Item d) :
    classify L r mk sides jL jR R =
      let wL := joinWd jL L
      let wR := joinWd jR R
      if wL.any (fun x => !x.st.unfinished) || wR.any (fun x => x.st.unfinished) then none
      else if joinOb jL L || joinOb jR R then
        attachWin L (absorbLR L R r jL jR) R jL jR
      else
        let r2 := absorbLR L R r jL jR
        let Rs := match wR with | some x => x.st.sides | none => []
        let μ := mk || wL.any (fun x => x.mrk) || wR.any (fun x => x.st.isCP)
        let ord := Rs ++ sides.reverse
        let cdj := wR.bind fun x => x.st.cdPiv
        let s := sides.length + Rs.length
        let newSt : Option (WSt d) :=
          if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
          else if !μ && decide (2 ≤ s) then
            match ord with | x :: y :: _ => some (WSt.CO x y) | _ => none
          else if !μ && decide (s = 1) then
            match ord.head?, cdj with
            | some x, some j => some (WSt.U3 x j)
            | some x, none => some (WSt.U1 x)
            | none, _ => none
          else cdj.map fun j => WSt.U2 j FM.M
        newSt.map fun st =>
          (if jL then [] else [L]) ++ [Item.wd ⟨r2, st, μ⟩] ++ (if jR then [] else [R]) := by
  cases jL <;> cases L <;> cases jR <;> cases R <;> rfl

private theorem classify_shift {d : ℕ} {δ : ℤ} {L L' R R' : Item d} {r : Rec d} {mk : Bool}
    {sides : List (Side d)} {jL jR : Bool}
    (hL : MatchL δ jL L L') (hR : MatchR δ jR R R')
    (hrs : 0 ≤ (r.s : ℤ) + δ)
    (hrse : r.s ≤ r.e)
    (hLw : ∀ wL, L = .wd wL → jL = true → 0 ≤ (wL.s : ℤ) + δ ∧ wL.s ≤ wL.e ∧ wL.e < r.s)
    (hRw : ∀ wR, R = .wd wR → jR = true → 0 ≤ (wR.s : ℤ) + δ ∧ wR.s ≤ wR.e ∧ r.e < wR.s)
    (hLob : ∀ a b att, L = .ob a b att → jL = true → b < r.s)
    (hRob : ∀ a' b' att', R = .ob a' b' att' → jR = true → r.e < a')
    {win : List (Item d)} (h : classify L r mk sides jL jR R = some win) :
    let r2 := absorbLR L R r jL jR
    ∃ win', classify L' (recShift δ r) mk (sides.map (Side.shift δ)) jL jR R' = some win' ∧
      ((∃ wNew : WWord d,
          words win' = [wNew.shift δ] ∧ attached win' = [] ∧
          wNew ∈ words win ∧ 0 ≤ (wNew.s : ℤ) + δ ∧ wNew.toRec = r2 ∧
          ∀ it ∈ win, match it with
            | .wd x => x = wNew ∨ x ∈ words [L, R]
            | .ob _ _ att => ∀ q ∈ att, q ∈ attached [L, R]) ∨
       (∃ rNew : Rec d,
          words win' = [] ∧ attached win' = [recShift δ rNew] ∧
          rNew ∈ attached win ∧ rNew.s ≤ rNew.e ∧ 0 ≤ (rNew.s : ℤ) + δ ∧
          (rNew.N = r2.N ∧ rNew.deg = r2.deg ∧ rNew.stg = r2.stg ∧
            rNew.rn = r2.rn ∧ rNew.l = r2.l ∧ rNew.wint = r2.wint) ∧
          (∀ it ∈ win, match it with
            | .wd x => x ∈ words [L, R]
            | .ob _ _ att => ∀ q ∈ att, q = rNew ∨ q ∈ attached [L, R]))) := by
  dsimp only
  have hwL : joinWd jL L' = (joinWd jL L).map (WWord.shift δ) := by
    cases jL <;> cases L <;> simp only [MatchL] at hL
    · obtain ⟨a', b', rfl⟩ := hL; rfl
    · obtain ⟨a', b', rfl⟩ := hL; rfl
    · obtain ⟨-, a', rfl⟩ := hL; rfl
    · subst hL; rfl
  have hwR : joinWd jR R' = (joinWd jR R).map (WWord.shift δ) := by
    cases jR <;> cases R <;> simp only [MatchR] at hR
    · obtain ⟨a', b', rfl⟩ := hR; rfl
    · obtain ⟨a', b', rfl⟩ := hR; rfl
    · obtain ⟨-, -, b', rfl⟩ := hR; rfl
    · subst hR; rfl
  have hobL : joinOb jL L' = joinOb jL L := by
    cases jL <;> cases L <;> simp only [MatchL] at hL
    · obtain ⟨a', b', rfl⟩ := hL; rfl
    · obtain ⟨a', b', rfl⟩ := hL; rfl
    · obtain ⟨-, a', rfl⟩ := hL; rfl
    · subst hL; rfl
  have hobR : joinOb jR R' = joinOb jR R := by
    cases jR <;> cases R <;> simp only [MatchR] at hR
    · obtain ⟨a', b', rfl⟩ := hR; rfl
    · obtain ⟨a', b', rfl⟩ := hR; rfl
    · obtain ⟨-, -, b', rfl⟩ := hR; rfl
    · subst hR; rfl
  have hguard : (((joinWd jL L).map (WWord.shift δ)).any (fun x => !x.st.unfinished) ||
      ((joinWd jR R).map (WWord.shift δ)).any (fun x => x.st.unfinished)) =
      ((joinWd jL L).any (fun x => !x.st.unfinished) ||
        (joinWd jR R).any (fun x => x.st.unfinished)) := by
    have h1 : ((joinWd jL L).map (WWord.shift δ)).any (fun x => !x.st.unfinished) =
        (joinWd jL L).any (fun x => !x.st.unfinished) := by
      cases joinWd jL L with | none => rfl | some x => simp [WWord.shift, wst_unfinished_shift]
    have h2 : ((joinWd jR R).map (WWord.shift δ)).any (fun x => x.st.unfinished) =
        (joinWd jR R).any (fun x => x.st.unfinished) := by
      cases joinWd jR R with | none => rfl | some x => simp [WWord.shift, wst_unfinished_shift]
    rw [h1, h2]
  have habsorbR : absorbR R' (recShift δ r) jR = recShift δ (absorbR R r jR) := by
    unfold absorbR; rw [hwR]
    cases joinWd jR R with
    | none => rfl
    | some x => simp only [Option.map_some, recShift_toRec, recShift_absorb]
  have habsorb : absorbLR L' R' (recShift δ r) jL jR = recShift δ (absorbLR L R r jL jR) := by
    unfold absorbLR; rw [hwL, habsorbR]
    cases joinWd jL L with
    | none => rfl
    | some x => simp only [Option.map_some, recShift_toRec, recShift_absorb]
  have hr1_s : (absorbR R r jR).s = r.s ∧ r.e ≤ (absorbR R r jR).e ∧
      0 ≤ ((absorbR R r jR).s : ℤ) + δ := by
    unfold absorbR joinWd
    cases jR <;> cases R
    all_goals try exact ⟨rfl, le_rfl, hrs⟩
    rename_i y
    obtain ⟨hyδ, hyse, hylt⟩ := hRw y rfl rfl
    simp only [Rec.absorb]
    exact ⟨by omega, by omega, by omega⟩
  have hr2_bounds : 0 ≤ ((absorbLR L R r jL jR).s : ℤ) + δ ∧
      (absorbLR L R r jL jR).s ≤ (absorbLR L R r jL jR).e ∧
      (∀ a b att, L = .ob a b att → jL = true → b < (absorbLR L R r jL jR).s) ∧
      (∀ a' b' att', R = .ob a' b' att' → jR = true → (absorbLR L R r jL jR).e < a') := by
    unfold absorbLR joinWd
    cases jL <;> cases L
    all_goals dsimp only
    · refine ⟨hr1_s.2.2, by omega, (fun _ _ _ _ h => by cases h), ?_⟩
      intro a' b' att' hReq hjR; subst hReq; subst hjR
      exact hRob a' b' att' rfl rfl
    · refine ⟨hr1_s.2.2, by omega, (fun _ _ _ h _ => by cases h), ?_⟩
      intro a' b' att' hReq hjR; subst hReq; subst hjR
      exact hRob a' b' att' rfl rfl
    · rename_i a b att
      refine ⟨hr1_s.2.2, by omega, ?_, ?_⟩
      · intro a0 b0 att0 hLeq _; cases hLeq; exact hr1_s.1.symm ▸ hLob a b att rfl rfl
      · intro a' b' att' hReq hjR; subst hReq; subst hjR
        exact hRob a' b' att' rfl rfl
    · rename_i x
      obtain ⟨hxδ, hxse, hxlt⟩ := hLw x rfl rfl
      simp only [Rec.absorb]
      refine ⟨by omega, by omega, (fun _ _ _ h _ => by cases h), ?_⟩
      intro a' b' att' hReq hjR; subst hReq; subst hjR
      have : absorbR (.ob a' b' att') r true = r := rfl
      rw [this]; have := hRob a' b' att' rfl rfl; omega
  rw [classify_eq_helpers] at h
  dsimp only at h
  have hbad : ¬ (((joinWd jL L).any (fun x => !x.st.unfinished) ||
      (joinWd jR R).any (fun x => x.st.unfinished)) = true) := by
    intro hbad; rw [if_pos hbad] at h; cases h
  rw [if_neg hbad] at h
  by_cases hob : (joinOb jL L || joinOb jR R) = true
  · rw [if_pos hob] at h
    have hcls' : classify L' (recShift δ r) mk (sides.map (Side.shift δ)) jL jR R' =
        attachWin L' (recShift δ (absorbLR L R r jL jR)) R' jL jR := by
      rw [classify_eq_helpers]; dsimp only
      rw [hwL, hwR, hobL, hobR, hguard, if_neg hbad, if_pos hob, habsorb]
    obtain ⟨rNew, win', hwin', hw', ha', hrIn, hrse', hrδ', hfields, hmem⟩ :=
      attachWin_shift hL hR hr2_bounds.1 hr2_bounds.2.1 hr2_bounds.2.2.1 hr2_bounds.2.2.2 h
    exact ⟨win', hcls'.trans hwin', Or.inr ⟨rNew, hw', ha', hrIn, hrse', hrδ', hfields, hmem⟩⟩
  · rw [if_neg hob] at h
    let Rs := match joinWd jR R with | some x => x.st.sides | none => []
    let μ := mk || (joinWd jL L).any (fun x => x.mrk) || (joinWd jR R).any (fun x => x.st.isCP)
    let ord := Rs ++ sides.reverse
    let cdj := (joinWd jR R).bind fun x => x.st.cdPiv
    let s := sides.length + Rs.length
    let newSt : Option (WSt d) :=
      if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
      else if !μ && decide (2 ≤ s) then
        match ord with | x :: y :: _ => some (WSt.CO x y) | _ => none
      else if !μ && decide (s = 1) then
        match ord.head?, cdj with
        | some x, some j => some (WSt.U3 x j)
        | some x, none => some (WSt.U1 x)
        | none, _ => none
      else cdj.map fun j => WSt.U2 j FM.M
    have hRs : (match (joinWd jR R).map (WWord.shift δ) with | some x => x.st.sides | none => []) =
        Rs.map (Side.shift δ) := by
      dsimp only [Rs]
      cases joinWd jR R with | none => rfl | some x => simp [WWord.shift, wst_sides_shift]
    have hμ : (mk || ((joinWd jL L).map (WWord.shift δ)).any (fun x => x.mrk) ||
        ((joinWd jR R).map (WWord.shift δ)).any (fun x => x.st.isCP)) = μ := by
      have h1 : ((joinWd jL L).map (WWord.shift δ)).any (fun x => x.mrk) =
          (joinWd jL L).any (fun x => x.mrk) := by
        cases joinWd jL L with | none => rfl | some x => rfl
      have h2 : ((joinWd jR R).map (WWord.shift δ)).any (fun x => x.st.isCP) =
          (joinWd jR R).any (fun x => x.st.isCP) := by
        cases joinWd jR R with | none => rfl | some x => simp [WWord.shift, wst_isCP_shift]
      dsimp only [μ]; rw [h1, h2]
    have hcdj : (((joinWd jR R).map (WWord.shift δ)).bind fun x => x.st.cdPiv) =
        cdj.map (fun j => ((j : ℤ) + δ).toNat) := by
      dsimp only [cdj]
      cases joinWd jR R with | none => rfl | some x => simp [WWord.shift, wst_cdPiv_shift]
    have hord : Rs.map (Side.shift δ) ++ (sides.map (Side.shift δ)).reverse =
        ord.map (Side.shift δ) := by
      dsimp only [ord]; rw [← List.map_reverse, ← List.map_append]
    have hs_len : (sides.map (Side.shift δ)).length + (Rs.map (Side.shift δ)).length = s := by
      dsimp only [s]; simp
    have hnewSt :
        (if μ && decide (1 ≤ s) then (ord.map (Side.shift δ)).head?.map WSt.CP
         else if !μ && decide (2 ≤ s) then
           match ord.map (Side.shift δ) with | x :: y :: _ => some (WSt.CO x y) | _ => none
         else if !μ && decide (s = 1) then
           match (ord.map (Side.shift δ)).head?, cdj.map (fun j => ((j : ℤ) + δ).toNat) with
           | some x, some j => some (WSt.U3 x j)
           | some x, none => some (WSt.U1 x)
           | none, _ => none
         else (cdj.map (fun j => ((j : ℤ) + δ).toNat)).map fun j => WSt.U2 j FM.M) =
        newSt.map (WSt.shift δ) := by
      dsimp only [newSt]
      split_ifs
      · cases ord <;> rfl
      · rcases ord with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rfl
      · cases ord <;> cases cdj <;> rfl
      · cases cdj <;> rfl
    have hcls' : classify L' (recShift δ r) mk (sides.map (Side.shift δ)) jL jR R' =
        (newSt.map (WSt.shift δ)).map (fun st =>
          (if jL then [] else [L']) ++ [Item.wd ⟨recShift δ (absorbLR L R r jL jR), st, μ⟩] ++
            (if jR then [] else [R'])) := by
      rw [classify_eq_helpers]; dsimp only
      rw [hwL, hwR, hobL, hobR, hguard, if_neg hbad, if_neg hob, habsorb,
        hRs, hμ, hcdj, hord, hs_len, hnewSt]
    change newSt.map (fun st =>
      (if jL then [] else [L]) ++ [Item.wd ⟨absorbLR L R r jL jR, st, μ⟩] ++
        (if jR then [] else [R])) = some win at h
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hst] at hcls'
    simp only [Option.map_some] at hcls'
    refine ⟨_, hcls', Or.inl ⟨⟨absorbLR L R r jL jR, st, μ⟩, ?_, ?_, ?_, hr2_bounds.1, rfl, ?_⟩⟩
    · cases jL <;> cases jR
      · obtain ⟨a', b', rfl⟩ := hL; obtain ⟨c', d', rfl⟩ := hR; rfl
      · obtain ⟨a', b', rfl⟩ := hL; rfl
      · obtain ⟨c', d', rfl⟩ := hR; rfl
      · rfl
    · cases jL <;> cases jR
      · obtain ⟨a', b', rfl⟩ := hL; obtain ⟨c', d', rfl⟩ := hR; rfl
      · obtain ⟨a', b', rfl⟩ := hL; rfl
      · obtain ⟨c', d', rfl⟩ := hR; rfl
      · rfl
    · exact Phi.N.lemmaN_mem_words.mpr (by simp)
    · intro it hit
      simp only [List.mem_append, List.mem_singleton] at hit
      rcases hit with (hit | rfl) | hit
      · split_ifs at hit with hjL
        · simp at hit
        · simp only [List.mem_singleton] at hit; subst hit
          cases it with
          | wd x => exact Or.inr (by simp [words])
          | ob a b att => intro q hq; simp [attached, hq]
      · exact Or.inl rfl
      · split_ifs at hit with hjR
        · simp at hit
        · simp only [List.mem_singleton] at hit; subst hit
          cases it with
          | wd x => exact Or.inr (by simp [words])
          | ob a b att => intro q hq; simp [attached, hq]

/-! ## 4. Stage alphabet and postorder stack machine -/

private def mkOrig {d : ℕ} (sh : OrigShape d) : WWord d :=
  let len := sh.1
  let mrk := sh.2.1
  let deg := sh.2.2.1
  let st := match sh.2.2.2 with
    | some ℓ => WSt.U1 ⟨len, ℓ⟩
    | none => WSt.U2 len .F
  ⟨⟨0, len, 1, len + 1, deg, 0, 0, 0, 0, 0, [], []⟩, st, mrk⟩

private theorem mkOrig_origShape {d c₁ : ℕ} {w : WWord d} (h : OrigOK c₁ w) :
    mkOrig (origShape w) = descOf w := by
  obtain ⟨hN, hse, hosp, -, -, hl, hjn, hsc, hstg, hrn, hhist, hwint, hst⟩ := h
  rcases w with ⟨⟨s, e, N, osp, deg, l, jn, sc, stg, rn, hist, wint⟩, st, mrk⟩
  simp only at hN hse hosp hl hjn hsc hstg hrn hhist hwint hst
  subst hN; subst hl; subst hjn; subst hsc; subst hstg; subst hrn; subst hhist; subst hwint
  rcases hst with ⟨⟨xp, xl⟩, hx, rfl⟩ | rfl
  · simp only at hx; subst hx
    simp only [mkOrig, origShape, descOf, WWord.shift, WSt.shift, Side.shift, List.map_nil,
      WWord.mk.injEq, Rec.mk.injEq, WSt.U1.injEq, Side.mk.injEq, and_true, true_and]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · simp only [mkOrig, origShape, descOf, WWord.shift, WSt.shift, List.map_nil,
      WWord.mk.injEq, Rec.mk.injEq, WSt.U2.injEq, and_true, true_and]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

private inductive RKind (d : ℕ)
  | succ (ℓ : Fin (d - 1))
  | exhWd
  | exhOb
  deriving DecidableEq

private def allRKinds (d : ℕ) : List (RKind d) :=
  .exhWd :: .exhOb :: (labels d).map RKind.succ

private theorem mem_allRKinds {d : ℕ} (rk : RKind d) : rk ∈ allRKinds d := by
  cases rk with
  | exhWd => simp [allRKinds]
  | exhOb => simp [allRKinds]
  | succ ℓ => simp [allRKinds, labels]

private inductive ChainTag (d : ℕ)
  | sM
  | sD0 (x : List (Fin (d - 1)) × Bool × Bool)
  | sDL (x : List (Fin (d - 1)) × Bool × Bool) (rkL : RKind d)
  | sDR (x : List (Fin (d - 1)) × Bool × Bool) (rkR : RKind d)
  | sDLR (x : List (Fin (d - 1)) × Bool × Bool) (rkL rkR : RKind d)
  | sTp (isOb : Bool)
  | sTm (isOb : Bool)
  deriving DecidableEq

private def allChainTags (d : ℕ) : List (ChainTag d) :=
  [.sM, .sTp false, .sTp true, .sTm false, .sTm true] ++
  (sdProducts d).flatMap fun x =>
    match x.1 with
    | _ :: _ :: _ => [.sD0 x]
    | [_] =>
        if x.2.1 then (allRKinds d).map (ChainTag.sDL x)
        else (allRKinds d).map (ChainTag.sDR x)
    | [] => (allRKinds d).flatMap fun rkL => (allRKinds d).map (ChainTag.sDLR x rkL)

private inductive StageTag (d : ℕ)
  | rowA
  | rowB0 (ct : ChainTag d)
  | rowB1
  | rowB2 (rkL : RKind d)
  | rowB3 (rkR : RKind d)
  | rowC0M
  | rowC0F (ct : ChainTag d)
  | rowC1
  | rowC2 (ℓ : Fin (d - 1)) (rkL : RKind d)
  | rowC3 (rkR : RKind d)
  | rowC4 (rkL rkR : RKind d)
  | rowD1 (ℓ : Fin (d - 1))
  | rowD2 (rkR : RKind d)
  | rowE1 (ℓ : Fin (d - 1))
  | rowE2 (rkR : RKind d)
  deriving DecidableEq

private def allStageTags (d : ℕ) : List (StageTag d) :=
  [.rowA, .rowB1, .rowC0M, .rowC1] ++
  (allChainTags d).map StageTag.rowB0 ++
  (allChainTags d).map StageTag.rowC0F ++
  (allRKinds d).map StageTag.rowB2 ++
  (allRKinds d).map StageTag.rowB3 ++
  ((labels d).flatMap fun ℓ => (allRKinds d).map (StageTag.rowC2 ℓ)) ++
  (allRKinds d).map StageTag.rowC3 ++
  ((allRKinds d).flatMap fun rkL => (allRKinds d).map (StageTag.rowC4 rkL)) ++
  (labels d).map StageTag.rowD1 ++
  (allRKinds d).map StageTag.rowD2 ++
  (labels d).map StageTag.rowE1 ++
  (allRKinds d).map StageTag.rowE2

private theorem allStageTags_pos (d : ℕ) : 1 ≤ (allStageTags d).length := by
  simp [allStageTags]

private def rkNeedWd {d : ℕ} : RKind d → Bool
  | .exhWd => true
  | _ => false

private def chainNeedL {d : ℕ} : ChainTag d → Bool
  | .sDL _ rkL => rkNeedWd rkL
  | .sDLR _ rkL _ => rkNeedWd rkL
  | .sTm false => true
  | _ => false

private def chainNeedR {d : ℕ} : ChainTag d → Bool
  | .sDR _ rkR => rkNeedWd rkR
  | .sDLR _ _ rkR => rkNeedWd rkR
  | .sTp false => true
  | _ => false

private def tagNeedL {d : ℕ} : StageTag d → Bool
  | .rowB0 ct => chainNeedL ct
  | .rowC0F ct => chainNeedL ct
  | .rowB2 rkL => rkNeedWd rkL
  | .rowC2 _ rkL => rkNeedWd rkL
  | .rowC4 rkL _ => rkNeedWd rkL
  | _ => false

private def tagNeedR {d : ℕ} : StageTag d → Bool
  | .rowB0 ct => chainNeedR ct
  | .rowC0F ct => chainNeedR ct
  | .rowB3 rkR => rkNeedWd rkR
  | .rowC3 rkR => rkNeedWd rkR
  | .rowC4 _ rkR => rkNeedWd rkR
  | .rowD2 rkR => rkNeedWd rkR
  | .rowE2 rkR => rkNeedWd rkR
  | _ => false

private def popChildren {d : ℕ} (needL needR : Bool) (stk : List (WWord d)) :
    Option (Option (WWord d) × Option (WWord d) × WWord d × List (WWord d)) :=
  match needL, needR, stk with
  | false, false, w :: rest => some (none, none, w, rest)
  | false, true, wR :: w :: rest => some (none, some wR, w, rest)
  | true, false, wL :: w :: rest => some (some wL, none, w, rest)
  | true, true, wL :: wR :: w :: rest => some (some wL, some wR, w, rest)
  | _, _, _ => none

/-- Deterministic evaluation of one `doPair` stage on normalized inputs. -/
private def evalPairStep {d : ℕ} (g : ℕ) (w : WWord d) (mL mR : Option (WWord d))
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (rlInfo rrInfo : Option (ℕ × ℕ × RKind d × ℕ)) : Option (WWord d ⊕ Rec d) :=
  let aL := match rlInfo with | some (_, _, _, a) => a | none => 0
  let base := (match mL with | some wL => wL.e + 1 | none => 0) + aL + g + 2
  let w' := w.shift (base : ℤ)
  let L' : Item d := match rlInfo with
    | some (_, bL, .exhOb, a) => Item.ob 0 (base - 1 - (a + g - bL)) []
    | some (_, bL, .exhWd, a) =>
        match mL with
        | some wL => Item.wd (wL.shift ((base - 1 - (a + g - bL) - wL.e : ℕ) : ℤ))
        | none => Item.ob 0 0 []
    | _ => Item.ob 0 0 []
  let R' : Item d := match rrInfo with
    | some (_, bR, .exhOb, a) =>
        Item.ob (w'.e + 1 + (a + g - bR)) (w'.e + 1 + (a + g - bR)) []
    | some (_, bR, .exhWd, a) =>
        match mR with
        | some wR => Item.wd (wR.shift ((w'.e + 1 + (a + g - bR) : ℕ) : ℤ))
        | none => Item.ob (w'.e + g + 2) (w'.e + g + 2) []
    | _ => Item.ob (w'.e + g + 2) (w'.e + g + 2) []
  let oL : ROut d := match rlInfo with
    | none => .none
    | some (pL, _, .succ ℓ, a) => .succ a ⟨base + pL - (a + 1), ℓ⟩
    | some (_, _, .exhWd, a) => .exh a
    | some (_, _, .exhOb, a) => .exh a
  let oR : ROut d := match rrInfo with
    | none => .none
    | some (pR, _, .succ ℓ, a) => .succ a ⟨base + pR + a + 1, ℓ⟩
    | some (_, _, .exhWd, a) => .exh a
    | some (_, _, .exhOb, a) => .exh a
  let x1 := applyRun .L (mkRec w') (mkSides w') oL
  let x2 := applyRun .R x1.1 x1.2.1 oR
  match classify L' x2.1 w'.mrk x2.2.1 x1.2.2 x2.2.2 R' with
  | none => none
  | some win' =>
      match words win', attached win' with
      | [wOut], [] => some (.inl (descOf wOut))
      | [], [rOut] => some (.inr (attDescOf rOut))
      | _, _ => none

/-- Deterministic evaluation of one `doT` branch on normalized inputs. -/
private def evalTStep {d : ℕ} (g : ℕ) (w : WWord d) (mL mR : Option (WWord d))
    (ev0 : Ev d) (p_off : ℕ) (isPlus isOb : Bool) : Option (WWord d ⊕ Rec d) :=
  if isPlus then
    let base := g + 2
    let w' := w.shift (base : ℤ)
    let r0 : Rec d := { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [ev0] }
    if isOb then
      some (.inr (attDescOf { r0 with e := w'.e + g, jn := r0.jn + 1, hist := r0.hist ++ [.sTp, .attach .R] }))
    else
      match mR with
      | none => none
      | some wR =>
          let x := wR.shift ((w'.e + 1 + g : ℕ) : ℤ)
          let r' := ({ r0 with hist := r0.hist ++ [.sTp] } : Rec d).absorb x.toRec .R
          match x.st with
          | .CO y z => some (.inl (descOf ⟨r', .CO y z, w'.mrk || x.mrk⟩))
          | .CP y => some (.inl (descOf ⟨r', .CP y, true⟩))
          | .CD j => some (.inl (descOf ⟨r', .U2 j .M, w'.mrk || x.mrk⟩))
          | _ => none
  else
    let base := (match mL with | some wL => wL.e + 1 | none => 0) + g + 2
    let w' := w.shift (base : ℤ)
    let r0 : Rec d := { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [ev0] }
    if isOb then
      some (.inr (attDescOf { r0 with s := base - g, jn := r0.jn + 1, hist := r0.hist ++ [.sTm, .attach .L] }))
    else
      match mL with
      | none => none
      | some wL =>
          let x := wL.shift ((base - 1 - g - wL.e : ℕ) : ℤ)
          if x.st.unfinished then
            let r' := ({ r0 with hist := r0.hist ++ [.sTm] } : Rec d).absorb x.toRec .L
            some (.inl (descOf ⟨r', .U2 (base + p_off - 1) .F, x.mrk⟩))
          else none

private def execRuns {d : ℕ} {α : Type} (g l_tot : ℕ)
    (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (rlSpec rrSpec : Option (ℕ × ℕ × RKind d))
    (ns nr cl np ws : ℕ) : LTree α :=
  let finish (rlInfo rrInfo : Option (ℕ × ℕ × RKind d × ℕ)) (nr' cl' : ℕ) : LTree α :=
    match evalPairStep g w mL mR mkRec mkSides rlInfo rrInfo with
    | none => .dead
    | some (.inl wOut) => onFree wOut stk_rest ns nr' cl' np ws
    | some (.inr rOut) => onAtt rOut stk_rest ns nr' cl' np ws
  match rlSpec, rrSpec with
  | none, none => finish none none nr cl
  | some (pL, bL, rkL), none =>
      .run (l_tot - cl) fun aL => finish (some (pL, bL, rkL, aL)) none (nr + 1) (cl + aL)
  | none, some (pR, bR, rkR) =>
      .run (l_tot - cl) fun aR => finish none (some (pR, bR, rkR, aR)) (nr + 1) (cl + aR)
  | some (pL, bL, rkL), some (pR, bR, rkR) =>
      .run (l_tot - cl) fun aL =>
        .run (l_tot - (cl + aL)) fun aR =>
          finish (some (pL, bL, rkL, aL)) (some (pR, bR, rkR, aR)) (nr + 2) (cl + aL + aR)

private def execChain {d : ℕ} {α : Type} (g l_tot : ℕ)
    (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (ev0 : Ev d) (p_off : ℕ) (ct : ChainTag d)
    (ns nr cl np ws : ℕ) : LTree α :=
  let r0 : Rec d := { w.toRec with stg := w.stg + 1, hist := w.hist ++ [ev0] }
  match ct with
  | .sM =>
      onFree (descOf ⟨{ r0 with hist := r0.hist ++ [.sM] }, .CD p_off, w.mrk⟩)
        stk_rest ns nr cl np ws
  | .sD0 x =>
      match x.1 with
      | ℓ₀ :: ℓ₁ :: _ =>
          onFree (descOf ⟨{ r0 with hist := r0.hist ++ [.sD x.1 x.2.1 x.2.2] },
            .CO ⟨p_off, ℓ₀⟩ ⟨p_off, ℓ₁⟩, w.mrk⟩) stk_rest ns nr cl np ws
      | _ => .dead
  | .sDL x rkL =>
      match x.1 with
      | [ℓ] =>
          execRuns g l_tot onFree onAtt w mL mR stk_rest
            (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD x.1 x.2.1 x.2.2] })
            (fun w' => [⟨w'.s + p_off, ℓ⟩])
            (some (p_off, p_off, rkL)) none ns nr cl np ws
      | _ => .dead
  | .sDR x rkR =>
      match x.1 with
      | [ℓ] =>
          execRuns g l_tot onFree onAtt w mL mR stk_rest
            (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD x.1 x.2.1 x.2.2] })
            (fun w' => [⟨w'.s + p_off, ℓ⟩])
            none (some (p_off, w.e - p_off, rkR)) ns nr cl np ws
      | _ => .dead
  | .sDLR x rkL rkR =>
      execRuns g l_tot onFree onAtt w mL mR stk_rest
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD x.1 x.2.1 x.2.2] })
        (fun _ => [])
        (some (p_off, p_off, rkL)) (some (p_off, w.e - p_off, rkR)) ns nr cl np ws
  | .sTp isOb =>
      match evalTStep g w mL mR ev0 p_off true isOb with
      | none => .dead
      | some (.inl wOut) => onFree wOut stk_rest ns nr cl np ws
      | some (.inr rOut) => onAtt rOut stk_rest ns nr cl np ws
  | .sTm isOb =>
      match evalTStep g w mL mR ev0 p_off false isOb with
      | none => .dead
      | some (.inl wOut) => onFree wOut stk_rest ns nr cl np ws
      | some (.inr rOut) => onAtt rOut stk_rest ns nr cl np ws

private def execTag {d : ℕ} {α : Type} (hd : 2 ≤ d) (g l_tot : ℕ)
    (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (tag : StageTag d) (stk : List (WWord d)) (ns nr cl np ws : ℕ) : LTree α :=
  match popChildren (tagNeedL tag) (tagNeedR tag) stk with
  | none => .dead
  | some (mL, mR, w, stk_rest) =>
      let rBase : Rec d := { w.toRec with stg := w.stg + 1 }
      match tag with
      | .rowA =>
          match w.mrk, w.st with
          | true, .U1 x =>
              onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowA] }, .CP x, true⟩)
                stk_rest ns nr cl np ws
          | true, .U3 x _ =>
              onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowA] }, .CP x, true⟩)
                stk_rest ns nr cl np ws
          | _, _ => .dead
      | .rowB0 ct =>
          match w.mrk, w.st with
          | false, .U1 x =>
              execChain g l_tot onFree onAtt w mL mR stk_rest .rowB0 x.piv ct ns nr cl np ws
          | _, _ => .dead
      | .rowB1 =>
          match w.mrk, w.st with
          | false, .U1 x =>
              let m := w.e + 1
              .pos m fun idx =>
                let off := idx / (d - 1)
                let ℓ : Fin (d - 1) := ⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩
                onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowB1 off ℓ], wint := rBase.wint ++ [(0, w.e)] }, .CO x ⟨off, ℓ⟩, false⟩)
                  stk_rest ns nr cl (np + 1) (ws + m)
          | _, _ => .dead
      | .rowB2 rkL =>
          match w.mrk, w.st with
          | false, .U1 x =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowB2] })
                (fun w' => [⟨w'.s + x.piv, x.lab⟩])
                (some (0, 0, rkL)) none ns nr cl np ws
          | _, _ => .dead
      | .rowB3 rkR =>
          match w.mrk, w.st with
          | false, .U1 x =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowB3] })
                (fun w' => [⟨w'.s + x.piv, x.lab⟩])
                none (some (w.e, 0, rkR)) ns nr cl np ws
          | _, _ => .dead
      | .rowC0M =>
          match w.mrk, w.st with
          | false, .U2 i .M =>
              onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowC0] }, .CD i, false⟩)
                stk_rest ns nr cl np ws
          | _, _ => .dead
      | .rowC0F ct =>
          match w.mrk, w.st with
          | false, .U2 i .F =>
              execChain g l_tot onFree onAtt w mL mR stk_rest .rowC0 i ct ns nr cl np ws
          | _, _ => .dead
      | .rowC1 =>
          match w.mrk, w.st with
          | false, .U2 i .M =>
              let m := i + 1
              .pos m fun idx =>
                let q := idx / (d - 1)
                let ℓ' : Fin (d - 1) := ⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩
                let off := q / (d - 1)
                let ℓ : Fin (d - 1) := ⟨q % (d - 1), Nat.mod_lt _ (by omega)⟩
                onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowC1 ℓ off ℓ'], wint := rBase.wint ++ [(0, i)] }, .CO ⟨i, ℓ⟩ ⟨off, ℓ'⟩, false⟩)
                  stk_rest ns nr cl (np + 1) (ws + m)
          | _, _ => .dead
      | .rowC2 ℓ rkL =>
          match w.mrk, w.st with
          | false, .U2 i .M =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC2 ℓ] })
                (fun w' => [⟨w'.s + i, ℓ⟩])
                (some (0, 0, rkL)) none ns nr cl np ws
          | _, _ => .dead
      | .rowC3 rkR =>
          match w.mrk, w.st with
          | false, .U2 i _ =>
              let m := i + 1
              .pos m fun idx =>
                let off := idx / (d - 1)
                let ℓ : Fin (d - 1) := ⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩
                execRuns g l_tot onFree onAtt w mL mR stk_rest
                  (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC3 off ℓ], wint := w'.wint ++ [(w'.s, w'.s + i)] })
                  (fun w' => [⟨w'.s + off, ℓ⟩])
                  none (some (i, w.e - i, rkR)) ns nr cl (np + 1) (ws + m)
          | _, _ => .dead
      | .rowC4 rkL rkR =>
          match w.mrk, w.st with
          | false, .U2 i _ =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC4] })
                (fun _ => [])
                (some (0, 0, rkL)) (some (i, w.e - i, rkR)) ns nr cl np ws
          | _, _ => .dead
      | .rowD1 ℓ =>
          match w.mrk, w.st with
          | true, .U2 i .M =>
              onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowD1 ℓ] }, .CP ⟨i, ℓ⟩, true⟩)
                stk_rest ns nr cl np ws
          | _, _ => .dead
      | .rowD2 rkR =>
          match w.mrk, w.st with
          | true, .U2 i _ =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowD2] })
                (fun _ => [])
                none (some (i, w.e - i, rkR)) ns nr cl np ws
          | _, _ => .dead
      | .rowE1 ℓ =>
          match w.mrk, w.st with
          | false, .U3 x i =>
              onFree (descOf ⟨{ rBase with hist := rBase.hist ++ [.rowE1 ℓ] }, .CO x ⟨i, ℓ⟩, false⟩)
                stk_rest ns nr cl np ws
          | _, _ => .dead
      | .rowE2 rkR =>
          match w.mrk, w.st with
          | false, .U3 x i =>
              execRuns g l_tot onFree onAtt w mL mR stk_rest
                (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowE2] })
                (fun w' => [⟨w'.s + x.piv, x.lab⟩])
                none (some (i, w.e - i, rkR)) ns nr cl np ws
          | _, _ => .dead

private def execOneStage {d : ℕ} {α : Type} (hd : 2 ≤ d) (g l_tot : ℕ)
    (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) : LTree α :=
  .stage (allStageTags d).length fun i =>
    match (allStageTags d)[i]? with
    | none => .dead
    | some tag => execTag hd g l_tot onFree onAtt tag stk (ns + 1) nr cl np ws

private def execSteps {d : ℕ} {α : Type} (hd : 2 ≤ d) (g l_tot : ℕ)
    (cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α) :
    List (OrigShape d) → List Bool → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α
  | origs, [], stk, ns, nr, cl, np, ws => cont origs stk ns nr cl np ws
  | origs, true :: rest, stk, ns, nr, cl, np, ws =>
      match origs with
      | [] => .dead
      | sh :: origs' => execSteps hd g l_tot cont origs' rest (mkOrig sh :: stk) ns nr cl np ws
  | origs, false :: rest, stk, ns, nr, cl, np, ws =>
      execOneStage hd g l_tot
        (fun w' stk' ns' nr' cl' np' ws' =>
          execSteps hd g l_tot cont origs rest (w' :: stk') ns' nr' cl' np' ws')
        (fun _ _ _ _ _ _ _ => .dead)
        stk ns nr cl np ws

private def execAtt {d : ℕ} (hd : 2 ≤ d) (g l_tot : ℕ)
    (contA : Rec d → ℕ → ℕ → ℕ → ℕ → ℕ → LTree (Rec d))
    (origs : List (OrigShape d)) (sched : List Bool) : LTree (Rec d) :=
  match sched.reverse with
  | false :: revPre =>
      execSteps hd g l_tot
        (fun remO stk ns nr cl np ws =>
          match remO with
          | [] =>
              execOneStage hd g l_tot
                (fun _ _ _ _ _ _ _ => .dead)
                (fun r stk' ns' nr' cl' np' ws' =>
                  match stk' with
                  | [] => contA r ns' nr' cl' np' ws'
                  | _ => .dead)
                stk ns nr cl np ws
          | _ => .dead)
        origs revPre.reverse [] 0 0 0 0 0
  | _ => .dead

private theorem execSteps_append {d : ℕ} {α : Type} (hd : 2 ≤ d) (g l_tot : ℕ)
    (cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
    (origs : List (OrigShape d)) (s₁ s₂ : List Bool) (stk : List (WWord d))
    (ns nr cl np ws : ℕ) :
    execSteps hd g l_tot cont origs (s₁ ++ s₂) stk ns nr cl np ws =
      execSteps hd g l_tot
        (fun remO stk' ns' nr' cl' np' ws' =>
          execSteps hd g l_tot cont remO s₂ stk' ns' nr' cl' np' ws')
        origs s₁ stk ns nr cl np ws := by
  induction s₁ generalizing origs stk ns nr cl np ws with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | true =>
          cases origs with
          | nil => rfl
          | cons sh origs' => exact ih origs' (mkOrig sh :: stk) ns nr cl np ws
      | false =>
          simp only [List.cons_append, execSteps]
          congr 1
          funext w' stk' ns' nr' cl' np' ws'
          exact ih origs (w' :: stk') ns' nr' cl' np' ws'

/-! ## 5. `StageOK` and `LeavesOK` for the stack machine -/

private theorem execRuns_stageOK {d : ℕ} {α : Type} {A g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, StageOK A (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, StageOK A (onAtt r stk ns nr cl np ws).toDTree)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (rlSpec rrSpec : Option (ℕ × ℕ × RKind d)) (ns nr cl np ws : ℕ) :
    StageOK A (execRuns g l_tot onFree onAtt w mL mR stk_rest mkRec mkSides
      rlSpec rrSpec ns nr cl np ws).toDTree := by
  have hfin : ∀ rlI rrI nr' cl', StageOK A (match evalPairStep g w mL mR mkRec mkSides rlI rrI with
      | none => (LTree.dead (α := α))
      | some (.inl wOut) => onFree wOut stk_rest ns nr' cl' np ws
      | some (.inr rOut) => onAtt rOut stk_rest ns nr' cl' np ws).toDTree := by
    intro rlI rrI nr' cl'
    cases evalPairStep g w mL mR mkRec mkSides rlI rrI with
    | none => exact stageOK_dead
    | some x => cases x with
      | inl wOut => exact hf _ _ _ _ _ _ _
      | inr rOut => exact ha _ _ _ _ _ _ _
  cases rlSpec <;> cases rrSpec <;>
    simp only [execRuns, LTree.toDTree, StageOK]
  · exact hfin _ _ _ _
  · intro aR; exact hfin _ _ _ _
  · intro aL; exact hfin _ _ _ _
  · intro aL aR; exact hfin _ _ _ _

private theorem execChain_stageOK {d : ℕ} {α : Type} {A g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, StageOK A (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, StageOK A (onAtt r stk ns nr cl np ws).toDTree)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (ev0 : Ev d) (p_off : ℕ) (ct : ChainTag d) (ns nr cl np ws : ℕ) :
    StageOK A (execChain g l_tot onFree onAtt w mL mR stk_rest ev0 p_off ct
      ns nr cl np ws).toDTree := by
  cases ct with
  | sM => exact hf _ _ _ _ _ _ _
  | sD0 x =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | ⟨_, _⟩⟩
      · exact stageOK_dead
      · exact stageOK_dead
      · exact hf _ _ _ _ _ _ _
  | sDL x rkL =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | _⟩
      · exact stageOK_dead
      · apply execRuns_stageOK hf ha
      · exact stageOK_dead
  | sDR x rkR =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | _⟩
      · exact stageOK_dead
      · apply execRuns_stageOK hf ha
      · exact stageOK_dead
  | sDLR x rkL rkR => unfold execChain; dsimp only; apply execRuns_stageOK hf ha
  | sTp isOb =>
      unfold execChain; dsimp only
      cases evalTStep g w mL mR ev0 p_off true isOb with
      | none => exact stageOK_dead
      | some x => cases x with
        | inl _ => exact hf _ _ _ _ _ _ _
        | inr _ => exact ha _ _ _ _ _ _ _
  | sTm isOb =>
      unfold execChain; dsimp only
      cases evalTStep g w mL mR ev0 p_off false isOb with
      | none => exact stageOK_dead
      | some x => cases x with
        | inl _ => exact hf _ _ _ _ _ _ _
        | inr _ => exact ha _ _ _ _ _ _ _

private theorem execTag_stageOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {A g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, StageOK A (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, StageOK A (onAtt r stk ns nr cl np ws).toDTree)
    (tag : StageTag d) (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    StageOK A (execTag hd g l_tot onFree onAtt tag stk ns nr cl np ws).toDTree := by
  unfold execTag
  cases popChildren (tagNeedL tag) (tagNeedR tag) stk with
  | none => exact stageOK_dead
  | some p =>
      rcases p with ⟨mL, mR, w, stk_rest⟩
      dsimp only
      cases tag with
      | rowA => cases w.mrk <;> cases w.st <;> first | exact stageOK_dead | exact hf _ _ _ _ _ _ _
      | rowB0 ct =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execChain_stageOK hf ha
      | rowB1 =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | (simp only [LTree.toDTree, StageOK]; intro idx; exact hf _ _ _ _ _ _ _)
      | rowB2 rkL =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execRuns_stageOK hf ha
      | rowB3 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execRuns_stageOK hf ha
      | rowC0M =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact stageOK_dead | exact hf _ _ _ _ _ _ _
          | _ => exact stageOK_dead
      | rowC0F ct =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact stageOK_dead | apply execChain_stageOK hf ha
          | _ => exact stageOK_dead
      | rowC1 =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact stageOK_dead | (simp only [LTree.toDTree, StageOK]; intro idx; exact hf _ _ _ _ _ _ _)
          | _ => exact stageOK_dead
      | rowC2 ℓ rkL =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact stageOK_dead | apply execRuns_stageOK hf ha
          | _ => exact stageOK_dead
      | rowC3 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | (simp only [LTree.toDTree, StageOK]; intro idx; apply execRuns_stageOK hf ha)
      | rowC4 rkL rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execRuns_stageOK hf ha
      | rowD1 ℓ =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact stageOK_dead | exact hf _ _ _ _ _ _ _
          | _ => exact stageOK_dead
      | rowD2 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execRuns_stageOK hf ha
      | rowE1 ℓ =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | exact hf _ _ _ _ _ _ _
      | rowE2 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact stageOK_dead | apply execRuns_stageOK hf ha

private theorem execOneStage_stageOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, StageOK (allStageTags d).length (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, StageOK (allStageTags d).length (onAtt r stk ns nr cl np ws).toDTree)
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    StageOK (allStageTags d).length
      (execOneStage hd g l_tot onFree onAtt stk ns nr cl np ws).toDTree := by
  refine ⟨le_rfl, fun i => ?_⟩
  dsimp only [LTree.toDTree]
  cases (allStageTags d)[i]? with
  | none => exact stageOK_dead
  | some tag => exact execTag_stageOK hd hf ha tag stk (ns + 1) nr cl np ws

private theorem execSteps_stageOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {g l_tot : ℕ}
    {cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hc : ∀ o stk ns nr cl np ws, StageOK (allStageTags d).length (cont o stk ns nr cl np ws).toDTree)
    (origs : List (OrigShape d)) (sched : List Bool) (stk : List (WWord d))
    (ns nr cl np ws : ℕ) :
    StageOK (allStageTags d).length
      (execSteps hd g l_tot cont origs sched stk ns nr cl np ws).toDTree := by
  induction sched generalizing origs stk ns nr cl np ws with
  | nil => exact hc origs stk ns nr cl np ws
  | cons b rest ih =>
      cases b with
      | true =>
          cases origs with
          | nil => exact stageOK_dead
          | cons sh origs' => exact ih origs' (mkOrig sh :: stk) ns nr cl np ws
      | false =>
          exact execOneStage_stageOK hd
            (fun w' stk' ns' nr' cl' np' ws' => ih origs (w' :: stk') ns' nr' cl' np' ws')
            (fun _ _ _ _ _ _ _ => stageOK_dead) stk ns nr cl np ws

private theorem execAtt_stageOK {d : ℕ} (hd : 2 ≤ d) {g l_tot : ℕ}
    {contA : Rec d → ℕ → ℕ → ℕ → ℕ → ℕ → LTree (Rec d)}
    (hc : ∀ r ns nr cl np ws, StageOK (allStageTags d).length (contA r ns nr cl np ws).toDTree)
    (origs : List (OrigShape d)) (sched : List Bool) :
    StageOK (allStageTags d).length (execAtt hd g l_tot contA origs sched).toDTree := by
  unfold execAtt
  cases sched.reverse with
  | nil => exact stageOK_dead
  | cons b revPre =>
      cases b with
      | true => exact stageOK_dead
      | false =>
          refine execSteps_stageOK hd (fun remO stk ns nr cl np ws => ?_) _ _ _ _ _ _ _ _
          cases remO with
          | cons _ _ => exact stageOK_dead
          | nil =>
              refine execOneStage_stageOK hd (fun _ _ _ _ _ _ _ => stageOK_dead)
                (fun r stk' ns' nr' cl' np' ws' => ?_) stk ns nr cl np ws
              cases stk' with
              | nil => exact hc r ns' nr' cl' np' ws'
              | cons _ _ => exact stageOK_dead

private theorem execRuns_leavesOK {d : ℕ} {α : Type} {Dp C0 k l g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onAtt r stk ns nr cl np ws).toDTree)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (rlSpec rrSpec : Option (ℕ × ℕ × RKind d)) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws
      (execRuns g l_tot onFree onAtt w mL mR stk_rest mkRec mkSides
        rlSpec rrSpec ns nr cl np ws).toDTree := by
  have hfin : ∀ rlI rrI nr' cl', LeavesOK Dp C0 k l ns nr' cl' np ws
      (match evalPairStep g w mL mR mkRec mkSides rlI rrI with
        | none => (LTree.dead (α := α))
        | some (.inl wOut) => onFree wOut stk_rest ns nr' cl' np ws
        | some (.inr rOut) => onAtt rOut stk_rest ns nr' cl' np ws).toDTree := by
    intro rlI rrI nr' cl'
    cases evalPairStep g w mL mR mkRec mkSides rlI rrI with
    | none => exact leavesOK_dead
    | some x => cases x with
      | inl wOut => exact hf _ _ _ _ _ _ _
      | inr rOut => exact ha _ _ _ _ _ _ _
  cases rlSpec <;> cases rrSpec <;> simp only [execRuns]
  · exact hfin _ _ _ _
  · exact leavesOK_run fun aR _ => hfin _ _ _ _
  · exact leavesOK_run fun aL _ => hfin _ _ _ _
  · exact leavesOK_run fun aL _ => leavesOK_run fun aR _ => by
      simpa only [Nat.add_assoc] using hfin _ _ (nr + 2) (cl + aL + aR)

private theorem execChain_leavesOK {d : ℕ} {α : Type} {Dp C0 k l g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onAtt r stk ns nr cl np ws).toDTree)
    (w : WWord d) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
    (ev0 : Ev d) (p_off : ℕ) (ct : ChainTag d) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws
      (execChain g l_tot onFree onAtt w mL mR stk_rest ev0 p_off ct ns nr cl np ws).toDTree := by
  cases ct with
  | sM => exact hf _ _ _ _ _ _ _
  | sD0 x =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | ⟨_, _⟩⟩
      · exact leavesOK_dead
      · exact leavesOK_dead
      · exact hf _ _ _ _ _ _ _
  | sDL x rkL =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | _⟩
      · exact leavesOK_dead
      · apply execRuns_leavesOK hf ha
      · exact leavesOK_dead
  | sDR x rkR =>
      unfold execChain; dsimp only
      rcases x.1 with _ | ⟨_, _ | _⟩
      · exact leavesOK_dead
      · apply execRuns_leavesOK hf ha
      · exact leavesOK_dead
  | sDLR x rkL rkR => unfold execChain; dsimp only; apply execRuns_leavesOK hf ha
  | sTp isOb =>
      unfold execChain; dsimp only
      cases evalTStep g w mL mR ev0 p_off true isOb with
      | none => exact leavesOK_dead
      | some x => cases x with
        | inl _ => exact hf _ _ _ _ _ _ _
        | inr _ => exact ha _ _ _ _ _ _ _
  | sTm isOb =>
      unfold execChain; dsimp only
      cases evalTStep g w mL mR ev0 p_off false isOb with
      | none => exact leavesOK_dead
      | some x => cases x with
        | inl _ => exact hf _ _ _ _ _ _ _
        | inr _ => exact ha _ _ _ _ _ _ _

private theorem execTag_leavesOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {Dp C0 k l g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onAtt r stk ns nr cl np ws).toDTree)
    (tag : StageTag d) (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws
      (execTag hd g l_tot onFree onAtt tag stk ns nr cl np ws).toDTree := by
  unfold execTag
  cases popChildren (tagNeedL tag) (tagNeedR tag) stk with
  | none => exact leavesOK_dead
  | some p =>
      rcases p with ⟨mL, mR, w, stk_rest⟩
      dsimp only
      cases tag with
      | rowA => cases w.mrk <;> cases w.st <;> first | exact leavesOK_dead | exact hf _ _ _ _ _ _ _
      | rowB0 ct =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execChain_leavesOK hf ha
      | rowB1 =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | exact leavesOK_pos fun _ _ => hf _ _ _ _ _ _ _
      | rowB2 rkL =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execRuns_leavesOK hf ha
      | rowB3 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execRuns_leavesOK hf ha
      | rowC0M =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact leavesOK_dead | exact hf _ _ _ _ _ _ _
          | _ => exact leavesOK_dead
      | rowC0F ct =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact leavesOK_dead | apply execChain_leavesOK hf ha
          | _ => exact leavesOK_dead
      | rowC1 =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact leavesOK_dead | exact leavesOK_pos fun _ _ => hf _ _ _ _ _ _ _
          | _ => exact leavesOK_dead
      | rowC2 ℓ rkL =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact leavesOK_dead | apply execRuns_leavesOK hf ha
          | _ => exact leavesOK_dead
      | rowC3 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | (apply leavesOK_pos; intro _ _; apply execRuns_leavesOK hf ha)
      | rowC4 rkL rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execRuns_leavesOK hf ha
      | rowD1 ℓ =>
          cases w.mrk <;> cases w.st with
          | U2 i Lf => cases Lf <;> first | exact leavesOK_dead | exact hf _ _ _ _ _ _ _
          | _ => exact leavesOK_dead
      | rowD2 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execRuns_leavesOK hf ha
      | rowE1 ℓ =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | exact hf _ _ _ _ _ _ _
      | rowE2 rkR =>
          cases w.mrk <;> cases w.st <;>
            first | exact leavesOK_dead | apply execRuns_leavesOK hf ha

private theorem execOneStage_leavesOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {Dp C0 k l g l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hf : ∀ w stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onFree w stk ns nr cl np ws).toDTree)
    (ha : ∀ r stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (onAtt r stk ns nr cl np ws).toDTree)
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws
      (execOneStage hd g l_tot onFree onAtt stk ns nr cl np ws).toDTree := by
  refine leavesOK_stage fun i _ => ?_
  cases (allStageTags d)[i]? with
  | none => exact leavesOK_dead
  | some tag => exact execTag_leavesOK hd hf ha tag stk (ns + 1) nr cl np ws

private theorem execSteps_leavesOK {d : ℕ} {α : Type} (hd : 2 ≤ d) {Dp C0 k l g l_tot : ℕ}
    {cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    (hc : ∀ o stk ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (cont o stk ns nr cl np ws).toDTree)
    (origs : List (OrigShape d)) (sched : List Bool) (stk : List (WWord d))
    (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws
      (execSteps hd g l_tot cont origs sched stk ns nr cl np ws).toDTree := by
  induction sched generalizing origs stk ns nr cl np ws with
  | nil => exact hc origs stk ns nr cl np ws
  | cons b rest ih =>
      cases b with
      | true =>
          cases origs with
          | nil => exact leavesOK_dead
          | cons sh origs' => exact ih origs' (mkOrig sh :: stk) ns nr cl np ws
      | false =>
          exact execOneStage_leavesOK hd
            (fun w' stk' ns' nr' cl' np' ws' => ih origs (w' :: stk') ns' nr' cl' np' ws')
            (fun _ _ _ _ _ _ _ => leavesOK_dead) stk ns nr cl np ws

private theorem execAtt_leavesOK {d : ℕ} (hd : 2 ≤ d) {Dp C0 k l g l_tot : ℕ}
    {contA : Rec d → ℕ → ℕ → ℕ → ℕ → ℕ → LTree (Rec d)}
    (hc : ∀ r ns nr cl np ws, LeavesOK Dp C0 k l ns nr cl np ws (contA r ns nr cl np ws).toDTree)
    (origs : List (OrigShape d)) (sched : List Bool) :
    LeavesOK Dp C0 k l 0 0 0 0 0 (execAtt hd g l_tot contA origs sched).toDTree := by
  unfold execAtt
  cases sched.reverse with
  | nil => exact leavesOK_dead
  | cons b revPre =>
      cases b with
      | true => exact leavesOK_dead
      | false =>
          refine execSteps_leavesOK hd (fun remO stk ns nr cl np ws => ?_) _ _ _ _ _ _ _ _
          cases remO with
          | cons _ _ => exact leavesOK_dead
          | nil =>
              refine execOneStage_leavesOK hd (fun _ _ _ _ _ _ _ => leavesOK_dead)
                (fun r stk' ns' nr' cl' np' ws' => ?_) stk ns nr cl np ws
              cases stk' with
              | nil => exact hc r ns' nr' cl' np' ws'
              | cons _ _ => exact leavesOK_dead

/-! ## 6. Reachability simulation (`BuildsW`, `BuildsA`) -/

private def BuildsW {d : ℕ} (g c₁ Dp : ℕ) (hd : 2 ≤ d) (w : WWord d)
    (origs : List (OrigShape d)) (sched : List Bool) : Prop :=
  origs ∈ origShapes d c₁ w.deg ∧
  origs.length = w.N ∧
  sched.length = w.N + w.stg ∧
  ∀ {α : Type} (l_tot : ℕ) (origs' : List (OrigShape d)) (stk : List (WWord d))
    (ns nr cl np ws : ℕ)
    (cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α) (x : α),
    cl + w.l ≤ l_tot →
    x ∈ (cont origs' (descOf w :: stk) (ns + w.stg) (nr + w.rn) (cl + w.l)
          (np + w.wint.length) (ws + wintSum w.wint)).vals Dp →
    x ∈ (execSteps hd g l_tot cont (origs ++ origs') sched stk ns nr cl np ws).vals Dp

private def BuildsA {d : ℕ} (g c₁ Dp : ℕ) (hd : 2 ≤ d) (r : Rec d)
    (origs : List (OrigShape d)) (sched : List Bool) : Prop :=
  origs ∈ origShapes d c₁ r.deg ∧
  origs.length = r.N ∧
  sched.length = r.N + r.stg ∧
  ∀ (l_tot : ℕ) (contA : Rec d → ℕ → ℕ → ℕ → ℕ → ℕ → LTree (Rec d)) (x : Rec d),
    r.l ≤ l_tot →
    x ∈ (contA (attDescOf r) r.stg r.rn r.l r.wint.length (wintSum r.wint)).vals Dp →
    x ∈ (execAtt hd g l_tot contA origs sched).vals Dp

private def ItemBuilds {d : ℕ} (g c₁ Dp : ℕ) (hd : 2 ≤ d) : Item d → Prop
  | .wd w => ∃ origs sched, BuildsW g c₁ Dp hd w origs sched
  | .ob _ _ att => ∀ r ∈ att, ∃ origs sched, BuildsA g c₁ Dp hd r origs sched

private theorem mem_vals_execOneStage {d : ℕ} {α : Type} {hd : 2 ≤ d} {g Dp l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {tag : StageTag d} {stk : List (WWord d)} {ns nr cl np ws : ℕ} {x : α}
    (htag : tag ∈ allStageTags d)
    (hx : x ∈ (execTag hd g l_tot onFree onAtt tag stk (ns + 1) nr cl np ws).vals Dp) :
    x ∈ (execOneStage hd g l_tot onFree onAtt stk ns nr cl np ws).vals Dp := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htag
  obtain ⟨hilt, -⟩ := List.getElem?_eq_some_iff.mp hi
  refine mem_vals_stage hilt ?_
  simpa [hi] using hx

/-- Lifting a single free-word stage with no absorbed neighbours to `BuildsW`. -/
private theorem buildsW_step1 {d g c₁ Dp dnp dws : ℕ} {hd : 2 ≤ d} {w w' : WWord d}
    {origs : List (OrigShape d)} {sched : List Bool}
    (hw : BuildsW g c₁ Dp hd w origs sched)
    (hdeg : w'.deg = w.deg) (hN : w'.N = w.N) (hstg : w'.stg = w.stg + 1)
    (hrn : w'.rn = w.rn) (hl : w'.l = w.l)
    (hnp : w'.wint.length = w.wint.length + dnp) (hws : wintSum w'.wint = wintSum w.wint + dws)
    (hstep : ∀ {α : Type} (l_tot : ℕ) (stk : List (WWord d)) (ns nr cl np ws : ℕ)
      (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α) (x : α),
      cl + w.l ≤ l_tot →
      x ∈ (onFree (descOf w') stk (ns + w.stg + 1) (nr + w.rn) (cl + w.l)
            (np + w.wint.length + dnp) (ws + wintSum w.wint + dws)).vals Dp →
      x ∈ (execOneStage hd g l_tot onFree (fun _ _ _ _ _ _ _ => .dead)
            (descOf w :: stk) (ns + w.stg) (nr + w.rn) (cl + w.l)
            (np + w.wint.length) (ws + wintSum w.wint)).vals Dp) :
    BuildsW g c₁ Dp hd w' origs (sched ++ [false]) := by
  obtain ⟨ho, hlen, hslen, hrun⟩ := hw
  refine ⟨hdeg ▸ ho, hN ▸ hlen, by simp [hslen, hstg]; omega, ?_⟩
  intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
  rw [execSteps_append]
  refine hrun l_tot origs' stk ns nr cl np ws _ x (by omega) ?_
  simp only [execSteps]
  refine hstep l_tot stk ns nr cl np ws
    (fun wOut stk' ns' nr' cl' np' ws' => cont origs' (wOut :: stk') ns' nr' cl' np' ws') x
    (by omega) ?_
  simpa [hstg, hrn, hl, hnp, hws, Nat.add_assoc] using hx

/-- Helper for `fin` windows `[L, .wd w', R]`. -/
private theorem itemBuilds_fin {d g c₁ Dp : ℕ} {hd : 2 ≤ d} {L R : Item d} {w' : WWord d}
    (hL : ItemBuilds g c₁ Dp hd L) (hR : ItemBuilds g c₁ Dp hd R)
    (hw' : ∃ origs sched, BuildsW g c₁ Dp hd w' origs sched) :
    ∀ it ∈ [L, Item.wd w', R], ItemBuilds g c₁ Dp hd it := by
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact hL
  · exact hw'
  · exact hR

private def pushOpt {d : ℕ} (m : Option (WWord d)) : List (WWord d) :=
  match m with | some w => [descOf w] | none => []

/-- Running the prefix schedules for `w` plus optional absorbed `wR` and `wL`. -/
private theorem builds_with_children {d g c₁ Dp : ℕ} {hd : 2 ≤ d}
    {w : WWord d} {mL mR : Option (WWord d)}
    {ow : List (OrigShape d)} {sw : List Bool}
    (hw : BuildsW g c₁ Dp hd w ow sw)
    (hR : ∀ wR, mR = some wR → ∃ oR sR, BuildsW g c₁ Dp hd wR oR sR)
    (hL : ∀ wL, mL = some wL → ∃ oL sL, BuildsW g c₁ Dp hd wL oL sL) :
    ∃ (origs : List (OrigShape d)) (schedPre : List Bool),
      origs ∈ origShapes d c₁ (w.deg + (mR.map fun x => x.deg).getD 0 + (mL.map fun x => x.deg).getD 0) ∧
      origs.length = w.N + (mR.map fun x => x.N).getD 0 + (mL.map fun x => x.N).getD 0 ∧
      schedPre.length = (w.N + w.stg) +
        (mR.map fun x => x.N + x.stg).getD 0 + (mL.map fun x => x.N + x.stg).getD 0 ∧
      (∀ {α : Type} (l_tot : ℕ) (origs' : List (OrigShape d)) (stk : List (WWord d))
        (ns nr cl np ws : ℕ)
        (cont : List (OrigShape d) → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α) (x : α),
        cl + (w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0) ≤ l_tot →
        x ∈ (cont origs'
          (pushOpt mL ++ pushOpt mR ++ (descOf w :: stk))
          (ns + w.stg + (mR.map fun x => x.stg).getD 0 + (mL.map fun x => x.stg).getD 0)
          (nr + w.rn + (mR.map fun x => x.rn).getD 0 + (mL.map fun x => x.rn).getD 0)
          (cl + w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0)
          (np + w.wint.length + (mR.map fun x => x.wint.length).getD 0 +
            (mL.map fun x => x.wint.length).getD 0)
          (ws + wintSum w.wint + (mR.map fun x => wintSum x.wint).getD 0 +
            (mL.map fun x => wintSum x.wint).getD 0)).vals Dp →
        x ∈ (execSteps hd g l_tot cont (origs ++ origs') schedPre stk ns nr cl np ws).vals Dp) := by
  obtain ⟨how, hNw, hsw, hrunw⟩ := hw
  cases mR with
  | none =>
      cases mL with
      | none =>
          refine ⟨ow, sw, by simpa using how, by simpa using hNw, by simpa using hsw, ?_⟩
          intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
          exact hrunw l_tot origs' stk ns nr cl np ws cont x (by simpa using hcl)
            (by simpa [pushOpt] using hx)
      | some wL =>
          obtain ⟨oL, sL, hoL, hNL, hsL, hrunL⟩ := hL wL rfl
          refine ⟨ow ++ oL, sw ++ sL, by simpa using origShapes_append how hoL,
            by simp [hNw, hNL], by simp [hsw, hsL], ?_⟩
          intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
          rw [List.append_assoc, execSteps_append]
          refine hrunw l_tot (oL ++ origs') stk ns nr cl np ws _ x (by simp at hcl; omega) ?_
          exact hrunL l_tot origs' (descOf w :: stk) _ _ _ _ _ cont x (by simp at hcl; omega)
            (by simpa [pushOpt, Nat.add_assoc] using hx)
  | some wR =>
      obtain ⟨oR, sR, hoR, hNR, hsR, hrunR⟩ := hR wR rfl
      cases mL with
      | none =>
          refine ⟨ow ++ oR, sw ++ sR, by simpa using origShapes_append how hoR,
            by simp [hNw, hNR], by simp [hsw, hsR], ?_⟩
          intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
          rw [List.append_assoc, execSteps_append]
          refine hrunw l_tot (oR ++ origs') stk ns nr cl np ws _ x (by simp at hcl; omega) ?_
          exact hrunR l_tot origs' (descOf w :: stk) _ _ _ _ _ cont x (by simp at hcl; omega)
            (by simpa [pushOpt, Nat.add_assoc] using hx)
      | some wL =>
          obtain ⟨oL, sL, hoL, hNL, hsL, hrunL⟩ := hL wL rfl
          refine ⟨ow ++ oR ++ oL, sw ++ sR ++ sL,
            by simpa using origShapes_append (origShapes_append how hoR) hoL,
            by simp [hNw, hNR, hNL]; omega, by simp [hsw, hsR, hsL]; omega, ?_⟩
          intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
          rw [List.append_assoc, List.append_assoc, execSteps_append, execSteps_append]
          refine hrunw l_tot (oR ++ (oL ++ origs')) stk ns nr cl np ws _ x (by simp at hcl; omega) ?_
          refine hrunR l_tot (oL ++ origs') (descOf w :: stk) _ _ _ _ _ _ x
            (by simp at hcl; omega) ?_
          exact hrunL l_tot origs' (descOf wR :: descOf w :: stk) _ _ _ _ _ cont x
            (by simp at hcl; omega) (by simpa [pushOpt, Nat.add_assoc] using hx)

private theorem popChildren_match {d : ℕ} (mL mR : Option (WWord d)) (w : WWord d)
    (stk : List (WWord d)) :
    popChildren mL.isSome mR.isSome
      (pushOpt mL ++ pushOpt mR ++ (descOf w :: stk)) =
      some (mL.map descOf, mR.map descOf, descOf w, stk) := by
  cases mL <;> cases mR <;> rfl

private def RunLSpec {d : ℕ} (g : ℕ) (L : Item d) (w : WWord d)
    (rl : Option (ℕ × ℕ)) (oL : ROut d) : Prop :=
  match rl with
  | none => oL = .none
  | some (pL, bL) => w.s ≤ pL ∧ pL ≤ w.e ∧ bL = pL - w.s ∧ oL ∈ runOut g pL bL (gapB L (.wd w)) .L

private def RunRSpec {d : ℕ} (g : ℕ) (w : WWord d) (R : Item d)
    (rr : Option (ℕ × ℕ)) (oR : ROut d) : Prop :=
  match rr with
  | none => oR = .none
  | some (pR, bR) => w.s ≤ pR ∧ pR ≤ w.e ∧ bR = w.e - pR ∧ oR ∈ runOut g pR bR (gapB (.wd w) R) .R

private def MatchRunInfo {d : ℕ} (ws : ℕ) (nbr : Item d) (o : ROut d)
    (rOpt : Option (ℕ × ℕ)) (rI : Option (ℕ × ℕ × RKind d × ℕ)) (m : Option (WWord d)) : Prop :=
  match rOpt, rI with
  | none, none => m = none
  | some (p, b), some (p', b', rk, a') =>
      p' = p - ws ∧ b' = b ∧
      (match o with
        | .succ a x => rk = .succ x.lab ∧ a' = a ∧ m = none
        | .exh a => a' = a ∧ match nbr with
          | .wd wN => rk = .exhWd ∧ m = some wN
          | .ob _ _ _ => rk = .exhOb ∧ m = none
        | .none => False)
  | _, _ => False

private def MatchRunSpec {d : ℕ} (ws : ℕ)
    (rOpt : Option (ℕ × ℕ)) (rSpec : Option (ℕ × ℕ × RKind d)) : Prop :=
  match rOpt, rSpec with
  | none, none => True
  | some (p, b), some (p', b', _) => p' = p - ws ∧ b' = b
  | _, _ => False

private def MatchSpecInfo {d : ℕ}
    (rSpec : Option (ℕ × ℕ × RKind d)) (rI : Option (ℕ × ℕ × RKind d × ℕ)) : Prop :=
  match rSpec, rI with
  | none, none => True
  | some (p, b, rk), some (p', b', rk', _) => p = p' ∧ b = b' ∧ rk = rk'
  | _, _ => False

/-- Core shift theorem for `evalPairStep`: given a real `doPair` branch, `evalPairStep` on
normalized inputs produces the exact normalized free word or attached piece. -/
private theorem evalPairStep_spec {d g : ℕ} (hg : 2 ≤ g)
    {L R : Item d} {w : WWord d} {r : Rec d} {sides : List (Side d)}
    {rl rr : Option (ℕ × ℕ)} {oL oR : ROut d} {win : List (Item d)}
    (hgL : L.hi + g < w.s) (hgR : w.e + g < R.lo)
    (_hw1 : 1 ≤ w.s) (hwP : WordPosOK w)
    (hLP : ∀ wL, L = .wd wL → WordPosOK wL)
    (hRP : ∀ wR, R = .wd wR → WordPosOK wR)
    (hrS : r.s = w.s) (hrE : r.e = w.e)
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (hmkRec : ∀ (base : ℕ), 2 ≤ base →
      mkRec ((descOf w).shift (base : ℤ)) = recShift ((base : ℤ) - (w.s : ℤ)) r)
    (hmkSides : ∀ (base : ℕ), 2 ≤ base →
      mkSides ((descOf w).shift (base : ℤ)) = sides.map (Side.shift ((base : ℤ) - (w.s : ℤ))))
    (hrl : RunLSpec g L w rl oL)
    (hrr : RunRSpec g w R rr oR)
    (hcls : classify L (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1
      w.mrk (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.1
      (applyRun .L r sides oL).2.2
      (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 R = some win)
    (hwinW : ∀ x ∈ words win, WordPosOK x)
    (hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e) :
    ∃ (rlI rrI : Option (ℕ × ℕ × RKind d × ℕ)) (mL mR : Option (WWord d)),
      MatchRunInfo w.s L oL rl rlI mL ∧
      MatchRunInfo w.s R oR rr rrI mR ∧
      (let x1 := applyRun .L r sides oL
       let x2 := applyRun .R x1.1 x1.2.1 oR
       let r2 := absorbLR L R x2.1 x1.2.2 x2.2.2
       (∃ wNew : WWord d,
          evalPairStep g (descOf w) (mL.map descOf) (mR.map descOf) mkRec mkSides rlI rrI =
            some (.inl (descOf wNew)) ∧
          wNew.toRec = r2 ∧
          ∀ it ∈ win, match it with
            | .wd x => x = wNew ∨ x ∈ words [L, R]
            | .ob _ _ att => ∀ q ∈ att, q ∈ attached [L, R]) ∨
       (∃ rNew : Rec d,
          evalPairStep g (descOf w) (mL.map descOf) (mR.map descOf) mkRec mkSides rlI rrI =
            some (.inr (attDescOf rNew)) ∧
          (rNew.N = r2.N ∧ rNew.deg = r2.deg ∧ rNew.stg = r2.stg ∧
            rNew.rn = r2.rn ∧ rNew.l = r2.l ∧ rNew.wint = r2.wint) ∧
          ∀ it ∈ win, match it with
            | .wd x => x ∈ words [L, R]
            | .ob _ _ att => ∀ q ∈ att, q = rNew ∨ q ∈ attached [L, R])) := by
  have hLinfo : ∃ (rlI : Option (ℕ × ℕ × RKind d × ℕ)) (mL : Option (WWord d)),
      MatchRunInfo w.s L oL rl rlI mL ∧
      (∀ (aL0 : ℕ), aL0 = (match rlI with | some (_, _, _, a) => a | none => 0) →
        let base := (match mL.map descOf with | some wL => wL.e + 1 | none => 0) + aL0 + g + 2
        let δ : ℤ := (base : ℤ) - (w.s : ℤ)
        (match rlI with
          | none => ROut.none
          | some (pL, _, .succ ℓ, a) => ROut.succ a ⟨base + pL - (a + 1), ℓ⟩
          | some (_, _, .exhWd, a) => ROut.exh a
          | some (_, _, .exhOb, a) => ROut.exh a) = routShift δ oL ∧
        MatchL δ (applyRun .L r sides oL).2.2 L
          (match rlI with
            | some (_, bL, .exhOb, a) => Item.ob 0 (base - 1 - (a + g - bL)) []
            | some (_, bL, .exhWd, a) =>
                match mL.map descOf with
                | some wL => Item.wd (wL.shift ((base - 1 - (a + g - bL) - wL.e : ℕ) : ℤ))
                | none => Item.ob 0 0 []
            | _ => Item.ob 0 0 []) ∧
        0 ≤ ((applyRun .L r sides oL).1.s : ℤ) + δ ∧
        L.hi < (applyRun .L r sides oL).1.s ∧
        (applyRun .L r sides oL).1.s ≤ w.s ∧
        (applyRun .L r sides oL).1.e = w.e ∧
        (∀ wL, L = .wd wL → (applyRun .L r sides oL).2.2 = true → 0 ≤ (wL.s : ℤ) + δ)) := by
    cases rl with
    | none =>
        dsimp only [RunLSpec] at hrl
        subst hrl
        refine ⟨none, none, rfl, fun aL0 haL0 => ?_⟩
        dsimp only
        refine ⟨rfl, ⟨0, 0, rfl⟩, by simp [applyRun, hrS]; omega, by simp [applyRun, hrS]; omega,
          by simp [applyRun, hrS], by simp [applyRun, hrE], fun _ _ h => by simp [applyRun] at h⟩
    | some pbL =>
        rcases pbL with ⟨pL, bL⟩
        obtain ⟨hpL1, hpL2, hbL, hoL⟩ := hrl
        have hnL : g ≤ gapB L (.wd w) := by unfold gapB; simp [Item.lo]; omega
        rcases Phi.N.lemmaI_runOutL hoL with ⟨a, ℓ, ha, rfl⟩ | ⟨a, rfl⟩
        · refine ⟨some (pL - w.s, bL, .succ ℓ, a), none, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            fun aL0 haL0 => ?_⟩
          dsimp only at haL0; subst aL0
          have hgap : gapB L (.wd w) = w.s - (L.hi + 1) := rfl
          have hpa : a + 1 ≤ pL := by omega
          refine ⟨?_, ⟨0, 0, rfl⟩, ?_, ?_, ?_, by simp [applyRun, succRec, hrE],
            fun _ _ h => by simp [applyRun] at h⟩
          · simp only [routShift, Side.shift, ROut.succ.injEq, Side.mk.injEq, true_and, and_true]
            omega
          · simp only [applyRun, succRec, hrS]; omega
          · simp only [applyRun, succRec, hrS]; omega
          · simp only [applyRun, succRec, hrS]; omega
        · have ha_eq : a = bL + gapB L (.wd w) - g := by
            unfold runOut at hoL
            rw [if_pos (by omega)] at hoL
            simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
              List.mem_singleton] at hoL
            rcases hoL with ⟨_, _, _, _, h⟩ | h
            · cases h
            · exact ROut.exh.inj h
          have hgap : gapB L (.wd w) = w.s - (L.hi + 1) := rfl
          have hn_eq : a + g - bL = gapB L (.wd w) := by omega
          cases L with
          | ob la lb latt =>
              refine ⟨some (pL - w.s, bL, .exhOb, a), none, ⟨rfl, rfl, rfl, rfl, rfl⟩,
                fun aL0 haL0 => ?_⟩
              dsimp only at haL0; subst aL0
              simp only [Item.hi] at hgL hgap
              refine ⟨rfl, ?_, by simp [applyRun, hrS]; omega, by simp [applyRun, hrS, Item.hi]; omega,
                by simp [applyRun, hrS], by simp [applyRun, hrE], fun _ h _ => by cases h⟩
              simp only [applyRun, MatchL]
              refine ⟨by omega, 0, ?_⟩
              congr 1; omega
          | wd wL =>
              have hwLP := hLP wL rfl
              have hwLse : wL.s ≤ wL.e := hwLP.1.1
              have hwLe : (descOf wL).e = wL.e - wL.s := descOf_e hwLse
              refine ⟨some (pL - w.s, bL, .exhWd, a), some wL, ⟨rfl, rfl, rfl, rfl, rfl⟩,
                fun aL0 haL0 => ?_⟩
              dsimp only at haL0; subst aL0
              simp only [Item.hi] at hgL hgap
              have hbase_eq : (match Option.map descOf (some wL) with
                  | some wL => wL.e + 1 | none => 0) + a + g + 2 =
                  wL.e - wL.s + 1 + a + g + 2 := by
                simp only [Option.map_some, hwLe]
              have h1 : (wL.e - wL.s + 1 + a + g + 2) - 1 - (a + g - bL) - (wL.e - wL.s) =
                  bL + 2 := by omega
              have hbase_sum : (wL.e - wL.s + 1 + a + g + 2) + wL.s = bL + 2 + w.s := by omega
              have h2 : ((wL.e - wL.s + 1 + a + g + 2 : ℕ) : ℤ) - (w.s : ℤ) =
                  ((bL + 2 : ℕ) : ℤ) - (wL.s : ℤ) := by omega
              refine ⟨rfl, ?_, by simp [applyRun, hrS]; omega, by simp [applyRun, hrS, Item.hi]; omega,
                by simp [applyRun, hrS], by simp [applyRun, hrE], ?_⟩
              · simp only [applyRun, MatchL]
                rw [hbase_eq, Option.map_some]
                dsimp only
                congr 1
                rw [shift_descOf hwLP, hwLe, h1, h2]
              · intro wL' hEq _; cases hEq
                rw [hbase_eq, h2]
                omega
  have hRinfo : ∃ (rrI : Option (ℕ × ℕ × RKind d × ℕ)) (mR : Option (WWord d)),
      MatchRunInfo w.s R oR rr rrI mR ∧
      (∀ (base : ℕ), 2 ≤ base →
        let w' := (descOf w).shift (base : ℤ)
        let δ : ℤ := (base : ℤ) - (w.s : ℤ)
        (match rrI with
          | none => ROut.none
          | some (pR, _, .succ ℓ, a) => ROut.succ a ⟨base + pR + a + 1, ℓ⟩
          | some (_, _, .exhWd, a) => ROut.exh a
          | some (_, _, .exhOb, a) => ROut.exh a) = routShift δ oR ∧
        MatchR δ (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 R
          (match rrI with
            | some (_, bR, .exhOb, a) =>
                Item.ob (w'.e + 1 + (a + g - bR)) (w'.e + 1 + (a + g - bR)) []
            | some (_, bR, .exhWd, a) =>
                match mR.map descOf with
                | some wR => Item.wd (wR.shift ((w'.e + 1 + (a + g - bR) : ℕ) : ℤ))
                | none => Item.ob (w'.e + g + 2) (w'.e + g + 2) []
            | _ => Item.ob (w'.e + g + 2) (w'.e + g + 2) [])) ∧
      (∀ (x1 : Rec d × List (Side d) × Bool), x1.1.e = w.e →
        (applyRun .R x1.1 x1.2.1 oR).1.s = x1.1.s ∧
        w.e ≤ (applyRun .R x1.1 x1.2.1 oR).1.e ∧
        (applyRun .R x1.1 x1.2.1 oR).1.e < R.lo) := by
    cases rr with
    | none =>
        dsimp only [RunRSpec] at hrr
        subst hrr
        refine ⟨none, none, rfl, fun base hbase => ⟨rfl, ⟨_, _, rfl⟩⟩,
          fun x1 hx1e => ⟨rfl, by simp [applyRun, hx1e], by simp [applyRun, hx1e]; omega⟩⟩
    | some pbR =>
        rcases pbR with ⟨pR, bR⟩
        obtain ⟨hpR1, hpR2, hbR, hoR⟩ := hrr
        have hnR : g ≤ gapB (.wd w) R := by unfold gapB; simp [Item.hi]; omega
        rcases Phi.N.lemmaI_runOutR hoR with ⟨a, ℓ, ha, rfl⟩ | ⟨a, rfl⟩
        · refine ⟨some (pR - w.s, bR, .succ ℓ, a), none, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            fun base hbase => ?_, fun x1 hx1e => ?_⟩
          · refine ⟨?_, ⟨_, _, rfl⟩⟩
            simp only [routShift, Side.shift, ROut.succ.injEq, Side.mk.injEq, true_and, and_true]
            omega
          · have hgap : gapB (.wd w) R = R.lo - (w.e + 1) := rfl
            simp only [applyRun, succRec, hx1e, true_and]
            exact ⟨by omega, by omega⟩
        · have ha_eq : a = bR + gapB (.wd w) R - g := by
            unfold runOut at hoR
            rw [if_pos (by omega)] at hoR
            simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
              List.mem_singleton] at hoR
            rcases hoR with ⟨_, _, _, _, h⟩ | h
            · cases h
            · exact ROut.exh.inj h
          have hgap : gapB (.wd w) R = R.lo - (w.e + 1) := rfl
          have hn_eq : a + g - bR = gapB (.wd w) R := by omega
          have hw'e : ∀ (base : ℕ), ((descOf w).shift (base : ℤ)).e = base + (w.e - w.s) := by
            intro base
            rw [shift_descOf hwP]
            show ((w.e : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat = base + (w.e - w.s)
            have := hwP.1.1; omega
          cases R with
          | ob ra rb ratt =>
              refine ⟨some (pR - w.s, bR, .exhOb, a), none, ⟨rfl, rfl, rfl, rfl, rfl⟩,
                fun base hbase => ?_,
                fun x1 hx1e => ⟨rfl, by simp [applyRun, hx1e], by simp [applyRun, hx1e]; omega⟩⟩
              simp only [Item.lo] at hgR hgap
              refine ⟨rfl, ?_⟩
              simp only [applyRun, MatchR]
              have := hwP.1.1
              refine ⟨by omega, by omega, ((descOf w).shift (base : ℤ)).e + 1 + (a + g - bR), ?_⟩
              rw [hw'e base]
              congr 1; omega
          | wd wR =>
              have hwRP := hRP wR rfl
              refine ⟨some (pR - w.s, bR, .exhWd, a), some wR, ⟨rfl, rfl, rfl, rfl, rfl⟩,
                fun base hbase => ?_,
                fun x1 hx1e => ⟨rfl, by simp [applyRun, hx1e], by simp [applyRun, hx1e]; omega⟩⟩
              simp only [Item.lo] at hgR hgap
              refine ⟨rfl, ?_⟩
              simp only [applyRun, MatchR, Option.map_some]
              congr 1
              rw [shift_descOf hwRP, hw'e base]
              congr 1
              have := hwP.1.1; omega
  obtain ⟨rlI, mL, hrl1, hLshift⟩ := hLinfo
  obtain ⟨rrI, mR, hrr1, hRshift, hRx2⟩ := hRinfo
  refine ⟨rlI, rrI, mL, mR, hrl1, hrr1, ?_⟩
  set aL0 := match rlI with | some (_, _, _, a) => a | none => 0
  set base := (match mL.map descOf with | some wL => wL.e + 1 | none => 0) + aL0 + g + 2
  set δ : ℤ := (base : ℤ) - (w.s : ℤ)
  have hbase : 2 ≤ base := by omega
  obtain ⟨hoL', hML, hx1s, hLhi_lt, hx1sle, hx1e, hwLs⟩ := hLshift aL0 rfl
  obtain ⟨hoR', hMR⟩ := hRshift base hbase
  obtain ⟨hx2s, hx2ege, hx2elt⟩ := hRx2 (applyRun .L r sides oL) hx1e
  have hx2sδ : 0 ≤ ((applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.s : ℤ) + δ := by
    rw [hx2s]; exact hx1s
  have hx2se : (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.s ≤
      (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.e := by
    have := hwP.1.1; omega
  have hLw' : ∀ wL, L = .wd wL → (applyRun .L r sides oL).2.2 = true →
      0 ≤ (wL.s : ℤ) + δ ∧ wL.s ≤ wL.e ∧
        wL.e < (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.s := by
    intro wL hLeq hjL
    refine ⟨hwLs wL hLeq hjL, (hLP wL hLeq).1.1, ?_⟩
    rw [hx2s]; subst hLeq; exact hLhi_lt
  have hRw' : ∀ wR, R = .wd wR →
      (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 = true →
      0 ≤ (wR.s : ℤ) + δ ∧ wR.s ≤ wR.e ∧
        (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.e < wR.s := by
    intro wR hReq _
    subst hReq
    have := hwP.1.1
    simp only [Item.lo] at hgR hx2elt
    exact ⟨by omega, (hRP wR rfl).1.1, hx2elt⟩
  have hLob' : ∀ a b att, L = .ob a b att → (applyRun .L r sides oL).2.2 = true →
      b < (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.s := by
    intro a b att hLeq _
    rw [hx2s]; subst hLeq; exact hLhi_lt
  have hRob' : ∀ a' b' att', R = .ob a' b' att' →
      (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2 = true →
      (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1.e < a' := by
    intro a' b' att' hReq _
    subst hReq; exact hx2elt
  obtain ⟨win', hwin', hres⟩ :=
    classify_shift hML hMR hx2sδ hx2se hLw' hRw' hLob' hRob' hcls
  have heval : evalPairStep g (descOf w) (mL.map descOf) (mR.map descOf) mkRec mkSides rlI rrI =
      match words win', attached win' with
      | [wOut], [] => some (.inl (descOf wOut))
      | [], [rOut] => some (.inr (attDescOf rOut))
      | _, _ => none := by
    unfold evalPairStep
    dsimp only
    rw [hmkRec base hbase, hmkSides base hbase, hoL', hoR']
    rw [applyRun_recShift, applyRun_recShift]
    have hmrk : ((descOf w).shift (base : ℤ)).mrk = w.mrk := rfl
    rw [hmrk, hwin']
  rw [heval]
  rcases hres with ⟨wNew, hw', ha', hwIn, hwδ, hrec, hmem⟩ |
      ⟨rNew, hw', ha', hrIn, hrse, hrδ, hfields, hmem⟩
  · left
    refine ⟨wNew, ?_, hrec, hmem⟩
    rw [hw', ha']
    dsimp only
    exact congrArg (some ∘ Sum.inl) (descOf_shift (hwinW wNew hwIn) δ hwδ)
  · right
    refine ⟨rNew, ?_, hfields, hmem⟩
    have hrPos : RecPosOK rNew := ⟨hrse, (hwinA rNew hrIn).2.1⟩
    rw [hw', ha']
    dsimp only
    exact congrArg (some ∘ Sum.inr) (attDescOf_recShift hrPos δ hrδ)

private def runLen {d : ℕ} : Option (ℕ × ℕ × RKind d × ℕ) → ℕ
  | some (_, _, _, a) => a
  | none => 0

/-- Membership lemma for `execRuns` matching `evalPairStep_spec`. -/
private theorem mem_vals_execRuns {d : ℕ} {α : Type} {g Dp l_tot : ℕ}
    {onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α}
    {w : WWord d} {mL mR : Option (WWord d)} {stk_rest : List (WWord d)}
    {mkRec : WWord d → Rec d} {mkSides : WWord d → List (Side d)}
    {rlSpec rrSpec : Option (ℕ × ℕ × RKind d)}
    {rlI rrI : Option (ℕ × ℕ × RKind d × ℕ)}
    {ns nr cl np ws : ℕ} {x : α}
    (hrl : MatchSpecInfo rlSpec rlI)
    (hrr : MatchSpecInfo rrSpec rrI)
    (hcl : cl + runLen rlI + runLen rrI ≤ l_tot)
    (hx : x ∈ (match evalPairStep g w mL mR mkRec mkSides rlI rrI with
      | none => (LTree.dead (α := α))
      | some (.inl wOut) =>
          onFree wOut stk_rest ns
            (nr + (if rlI.isSome then 1 else 0) + (if rrI.isSome then 1 else 0))
            (cl + runLen rlI + runLen rrI)
            np ws
      | some (.inr rOut) =>
          onAtt rOut stk_rest ns
            (nr + (if rlI.isSome then 1 else 0) + (if rrI.isSome then 1 else 0))
            (cl + runLen rlI + runLen rrI)
            np ws).vals Dp) :
    x ∈ (execRuns g l_tot onFree onAtt w mL mR stk_rest mkRec mkSides
      rlSpec rrSpec ns nr cl np ws).vals Dp := by
  cases rlSpec with
  | none =>
      cases rlI with
      | some _ => exact False.elim hrl
      | none =>
          cases rrSpec with
          | none =>
              cases rrI with
              | some _ => exact False.elim hrr
              | none => simpa [execRuns, runLen] using hx
          | some sR =>
              rcases sR with ⟨pR, bR, rkR⟩
              cases rrI with
              | none => exact False.elim hrr
              | some iR =>
                  rcases iR with ⟨pR', bR', rkR', aR⟩
                  obtain ⟨rfl, rfl, rfl⟩ := hrr
                  simp only [execRuns]
                  refine mem_vals_run (a := aR) (by simp [runLen] at hcl; omega) ?_
                  simpa [runLen] using hx
  | some sL =>
      rcases sL with ⟨pL, bL, rkL⟩
      cases rlI with
      | none => exact False.elim hrl
      | some iL =>
          rcases iL with ⟨pL', bL', rkL', aL⟩
          obtain ⟨rfl, rfl, rfl⟩ := hrl
          cases rrSpec with
          | none =>
              cases rrI with
              | some _ => exact False.elim hrr
              | none =>
                  simp only [execRuns]
                  refine mem_vals_run (a := aL) (by simp [runLen] at hcl; omega) ?_
                  simpa [runLen] using hx
          | some sR =>
              rcases sR with ⟨pR, bR, rkR⟩
              cases rrI with
              | none => exact False.elim hrr
              | some iR =>
                  rcases iR with ⟨pR', bR', rkR', aR⟩
                  obtain ⟨rfl, rfl, rfl⟩ := hrr
                  simp only [execRuns]
                  refine mem_vals_run (a := aL) (by simp [runLen] at hcl; omega) ?_
                  refine mem_vals_run (a := aR) (by simp [runLen] at hcl; omega) ?_
                  simpa [runLen, Nat.add_assoc] using hx

private theorem absorbLR_counters {d : ℕ} (L R : Item d) (r : Rec d) (jL jR : Bool) :
    let mL := joinWd jL L
    let mR := joinWd jR R
    let r2 := absorbLR L R r jL jR
    r2.deg = r.deg + (mR.map fun x => x.deg).getD 0 + (mL.map fun x => x.deg).getD 0 ∧
    r2.N = r.N + (mR.map fun x => x.N).getD 0 + (mL.map fun x => x.N).getD 0 ∧
    r2.stg = r.stg + (mR.map fun x => x.stg).getD 0 + (mL.map fun x => x.stg).getD 0 ∧
    r2.rn = r.rn + (mR.map fun x => x.rn).getD 0 + (mL.map fun x => x.rn).getD 0 ∧
    r2.l = r.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 ∧
    r2.wint.length = r.wint.length + (mR.map fun x => x.wint.length).getD 0 +
      (mL.map fun x => x.wint.length).getD 0 ∧
    wintSum r2.wint = wintSum r.wint + (mR.map fun x => wintSum x.wint).getD 0 +
      (mL.map fun x => wintSum x.wint).getD 0 := by
  dsimp only [absorbLR, absorbR]
  cases joinWd jR R <;> cases joinWd jL L
  all_goals
    simp only [Rec.absorb, List.length_append, wintSum_append,
      Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Nat.add_zero]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem applyRun_counters {d : ℕ} (dir : Dir) (r : Rec d) (sides : List (Side d))
    (o : ROut d) (ws : ℕ) (nbr : Item d) (rOpt : Option (ℕ × ℕ))
    (rI : Option (ℕ × ℕ × RKind d × ℕ)) (m : Option (WWord d))
    (h0 : rOpt = none → o = .none)
    (hM : MatchRunInfo ws nbr o rOpt rI m) :
    let x := applyRun dir r sides o
    x.1.rn = r.rn + (if rI.isSome then 1 else 0) ∧
    x.1.l = r.l + runLen rI ∧
    x.1.N = r.N ∧ x.1.deg = r.deg ∧ x.1.stg = r.stg ∧ x.1.wint = r.wint ∧
    m = joinWd x.2.2 nbr ∧
    m.isSome = (match rI with | some (_, _, rk, _) => rkNeedWd rk | none => false) := by
  cases rOpt with
  | none =>
      have ho := h0 rfl; subst ho
      cases rI with
      | some _ => exact False.elim hM
      | none =>
          dsimp only [MatchRunInfo] at hM; subst hM
          simp [applyRun, joinWd, runLen]
  | some pb =>
      rcases pb with ⟨p, b⟩
      cases rI with
      | none => exact False.elim hM
      | some q =>
          rcases q with ⟨p', b', rk, a'⟩
          obtain ⟨-, -, hq⟩ := hM
          cases o with
          | none => exact False.elim hq
          | succ a y =>
              obtain ⟨rfl, rfl, rfl⟩ := hq
              simp [applyRun, succRec, joinWd, rkNeedWd, runLen]
          | exh a =>
              obtain ⟨rfl, hnbr⟩ := hq
              cases nbr with
              | wd wN =>
                  obtain ⟨rfl, rfl⟩ := hnbr
                  simp [applyRun, joinWd, rkNeedWd, runLen]
              | ob _ _ _ =>
                  obtain ⟨rfl, rfl⟩ := hnbr
                  simp [applyRun, joinWd, rkNeedWd, runLen]

/-- Lifting ANY `doPair` branch to `∀ it ∈ win, ItemBuilds g c₁ Dp hd it`. -/
private theorem builds_doPair {d g c₁ Dp dnp dws : ℕ} {hd : 2 ≤ d} (hg : 2 ≤ g)
    {L R : Item d} {w : WWord d} {r0 : Rec d} {sides : List (Side d)}
    {rl rr : Option (ℕ × ℕ)} {win : List (Item d)}
    (hwin : some win ∈ doPair g L w R r0 sides rl rr)
    (hgL : L.hi + g < w.s) (hgR : w.e + g < R.lo)
    (hw1 : 1 ≤ w.s) (hwP : WordPosOK w)
    (hLP : ∀ wL, L = .wd wL → WordPosOK wL)
    (hRP : ∀ wR, R = .wd wR → WordPosOK wR)
    (hBL : ItemBuilds g c₁ Dp hd L) (hBw : ItemBuilds g c₁ Dp hd (.wd w))
    (hBR : ItemBuilds g c₁ Dp hd R)
    (hrS : r0.s = w.s) (hrE : r0.e = w.e)
    (hrN : r0.N = w.N) (hrDeg : r0.deg = w.deg)
    (hrStg : r0.stg = w.stg + 1) (hrRn : r0.rn = w.rn) (hrL : r0.l = w.l)
    (hrWintLen : r0.wint.length = w.wint.length + dnp)
    (hrWintSum : wintSum r0.wint = wintSum w.wint + dws)
    (hrlValid : ∀ pL bL, rl = some (pL, bL) → w.s ≤ pL ∧ pL ≤ w.e ∧ bL = pL - w.s)
    (hrrValid : ∀ pR bR, rr = some (pR, bR) → w.s ≤ pR ∧ pR ≤ w.e ∧ bR = w.e - pR)
    (mkRec : WWord d → Rec d) (mkSides : WWord d → List (Side d))
    (hmkRec : ∀ (base : ℕ), 2 ≤ base →
      mkRec ((descOf w).shift (base : ℤ)) = recShift ((base : ℤ) - (w.s : ℤ)) r0)
    (hmkSides : ∀ (base : ℕ), 2 ≤ base →
      mkSides ((descOf w).shift (base : ℤ)) = sides.map (Side.shift ((base : ℤ) - (w.s : ℤ))))
    (hExec : ∀ (rlSpec rrSpec : Option (ℕ × ℕ × RKind d)),
      MatchRunSpec w.s rl rlSpec →
      MatchRunSpec w.s rr rrSpec →
      ∀ {α : Type} (l_tot : ℕ) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
        (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (ns nr cl np ws : ℕ) (x : α),
        mL.isSome = (match rlSpec with | some (_, _, rk) => rkNeedWd rk | none => false) →
        mR.isSome = (match rrSpec with | some (_, _, rk) => rkNeedWd rk | none => false) →
        x ∈ (execRuns g l_tot onFree onAtt (descOf w) (mL.map descOf) (mR.map descOf) stk_rest
              mkRec mkSides rlSpec rrSpec (ns + 1) nr cl (np + dnp) (ws + dws)).vals Dp →
        x ∈ (execOneStage hd g l_tot onFree onAtt
              (pushOpt mL ++ pushOpt mR ++ (descOf w :: stk_rest))
              ns nr cl np ws).vals Dp)
    (hwinW : ∀ x ∈ words win, WordPosOK x)
    (hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e) :
    ∀ it ∈ win, ItemBuilds g c₁ Dp hd it := by
  unfold doPair at hwin
  simp only [List.mem_flatMap, List.mem_map] at hwin
  obtain ⟨oL, hoL, oR, hoR, hcls⟩ := hwin
  have hrl' : RunLSpec g L w rl oL := by
    cases rl with
    | none => simpa [RunLSpec] using hoL
    | some pb =>
        rcases pb with ⟨pL, bL⟩
        obtain ⟨h1, h2, h3⟩ := hrlValid pL bL rfl
        exact ⟨h1, h2, h3, hoL⟩
  have hrr' : RunRSpec g w R rr oR := by
    cases rr with
    | none => simpa [RunRSpec] using hoR
    | some pb =>
        rcases pb with ⟨pR, bR⟩
        obtain ⟨h1, h2, h3⟩ := hrrValid pR bR rfl
        exact ⟨h1, h2, h3, hoR⟩
  obtain ⟨rlI, rrI, mL, mR, hrl1, hrr1, hres⟩ :=
    evalPairStep_spec hg hgL hgR hw1 hwP hLP hRP hrS hrE mkRec mkSides hmkRec hmkSides
      hrl' hrr' hcls hwinW hwinA
  set x1 := applyRun .L r0 sides oL
  set x2 := applyRun .R x1.1 x1.2.1 oR
  set r2 := absorbLR L R x2.1 x1.2.2 x2.2.2
  have hL_c := applyRun_counters .L r0 sides oL w.s L rl rlI mL
    (fun h => by subst h; exact hrl') hrl1
  have hR_c := applyRun_counters .R x1.1 x1.2.1 oR w.s R rr rrI mR
    (fun h => by subst h; exact hrr') hrr1
  obtain ⟨hx1rn, hx1l, hx1N, hx1deg, hx1stg, hx1wint, hmL_spec, hmL_is0⟩ := hL_c
  obtain ⟨hx2rn, hx2l, hx2N, hx2deg, hx2stg, hx2wint, hmR_spec, hmR_is0⟩ := hR_c
  let rlSpec : Option (ℕ × ℕ × RKind d) := rlI.map fun q => (q.1, q.2.1, q.2.2.1)
  let rrSpec : Option (ℕ × ℕ × RKind d) := rrI.map fun q => (q.1, q.2.1, q.2.2.1)
  have hmL_isSome : mL.isSome = (match rlSpec with | some (_, _, rk) => rkNeedWd rk | none => false) := by
    rw [hmL_is0]; cases rlI <;> rfl
  have hmR_isSome : mR.isSome = (match rrSpec with | some (_, _, rk) => rkNeedWd rk | none => false) := by
    rw [hmR_is0]; cases rrI <;> rfl
  have hrlSpec : MatchRunSpec w.s rl rlSpec := by
    cases rl <;> cases rlI
    · exact trivial
    · exact False.elim hrl1
    · exact False.elim hrl1
    · exact ⟨hrl1.1, hrl1.2.1⟩
  have hrrSpec : MatchRunSpec w.s rr rrSpec := by
    cases rr <;> cases rrI
    · exact trivial
    · exact False.elim hrr1
    · exact False.elim hrr1
    · exact ⟨hrr1.1, hrr1.2.1⟩
  have hrlM : MatchSpecInfo rlSpec rlI := by
    cases rlI with | none => trivial | some q => exact ⟨rfl, rfl, rfl⟩
  have hrrM : MatchSpecInfo rrSpec rrI := by
    cases rrI with | none => trivial | some q => exact ⟨rfl, rfl, rfl⟩
  have hr2_raw := absorbLR_counters L R x2.1 x1.2.2 x2.2.2
  rw [← hmL_spec, ← hmR_spec] at hr2_raw
  obtain ⟨hr2deg, hr2N, hr2stg, hr2rn, hr2l, hr2wlen, hr2wsum⟩ := hr2_raw
  have hr2_c :
      r2.deg = w.deg + (mR.map fun x => x.deg).getD 0 + (mL.map fun x => x.deg).getD 0 ∧
      r2.N = w.N + (mR.map fun x => x.N).getD 0 + (mL.map fun x => x.N).getD 0 ∧
      r2.stg = w.stg + (mR.map fun x => x.stg).getD 0 + (mL.map fun x => x.stg).getD 0 + 1 ∧
      r2.rn = w.rn + (mR.map fun x => x.rn).getD 0 + (mL.map fun x => x.rn).getD 0 +
        (if rlI.isSome then 1 else 0) + (if rrI.isSome then 1 else 0) ∧
      r2.l = w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 +
        runLen rlI + runLen rrI ∧
      r2.wint.length = w.wint.length + (mR.map fun x => x.wint.length).getD 0 +
        (mL.map fun x => x.wint.length).getD 0 + dnp ∧
      wintSum r2.wint = wintSum w.wint + (mR.map fun x => wintSum x.wint).getD 0 +
        (mL.map fun x => wintSum x.wint).getD 0 + dws := by
    refine ⟨by rw [hr2deg, hx2deg, hx1deg, hrDeg],
      by rw [hr2N, hx2N, hx1N, hrN],
      by rw [hr2stg, hx2stg, hx1stg, hrStg]; ring,
      by rw [hr2rn, hx2rn, hx1rn, hrRn]; ring,
      by rw [hr2l, hx2l, hx1l, hrL]; ring,
      by rw [hr2wlen, hx2wint, hx1wint, hrWintLen]; ring,
      by rw [hr2wsum, hx2wint, hx1wint, hrWintSum]; ring⟩
  obtain ⟨ow, sw, hwB⟩ := hBw
  have hBR' : ∀ wR, mR = some wR → ∃ oR sR, BuildsW g c₁ Dp hd wR oR sR := by
    intro wR hEq
    rw [hmR_spec] at hEq
    cases hxb : x2.2.2 <;> cases hR : R <;> rw [hxb, hR] at hEq <;> simp [joinWd] at hEq
    subst hEq; rw [hR] at hBR; exact hBR
  have hBL' : ∀ wL, mL = some wL → ∃ oL sL, BuildsW g c₁ Dp hd wL oL sL := by
    intro wL hEq
    rw [hmL_spec] at hEq
    cases hxb : x1.2.2 <;> cases hL : L <;> rw [hxb, hL] at hEq <;> simp [joinWd] at hEq
    subst hEq; rw [hL] at hBL; exact hBL
  obtain ⟨origs, schedPre, hoM, hNo, hsPre, hrunPre⟩ := builds_with_children hwB hBR' hBL'
  -- Helper: inheriting `ItemBuilds` for unchanged items of `[L, R]`
  have hOldW : ∀ x ∈ words [L, R], ∃ o s, BuildsW g c₁ Dp hd x o s := by
    intro x hx
    have hmem : Item.wd x ∈ [L, R] := Phi.N.lemmaN_mem_words.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · rw [← h] at hBL; exact hBL
    · rw [← h] at hBR; exact hBR
  have hOldA : ∀ q ∈ attached [L, R], ∃ o s, BuildsA g c₁ Dp hd q o s := by
    intro q hq
    simp only [attached, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hq
    rcases hq with hq | hq
    · cases hL : L <;> rw [hL] at hq hBL <;> simp at hq
      exact hBL q hq
    · cases hR : R <;> rw [hR] at hq hBR <;> simp at hq
      exact hBR q hq
  have hsLen : (schedPre ++ [false]).length = r2.N + r2.stg := by
    rw [List.length_append, List.length_singleton, hsPre, hr2_c.2.1, hr2_c.2.2.1]
    cases mL <;> cases mR <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some] <;> ring
  rcases hres with ⟨wNew, hev, hrec, hmem⟩ | ⟨rNew, hev, hfields, hmem⟩
  · have hNewB : BuildsW g c₁ Dp hd wNew origs (schedPre ++ [false]) := by
      have hdeg : wNew.deg = r2.deg := congrArg Rec.deg hrec
      have hN : wNew.N = r2.N := congrArg Rec.N hrec
      have hstg : wNew.stg = r2.stg := congrArg Rec.stg hrec
      have hrn : wNew.rn = r2.rn := congrArg Rec.rn hrec
      have hl : wNew.l = r2.l := congrArg Rec.l hrec
      have hwint : wNew.wint = r2.wint := congrArg Rec.wint hrec
      refine ⟨by rw [hdeg, hr2_c.1]; exact hoM, by rw [hN, hr2_c.2.1]; exact hNo,
        by rw [hN, hstg]; exact hsLen, ?_⟩
      intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
      have e1 : ns + w.stg + (mR.map fun x => x.stg).getD 0 + (mL.map fun x => x.stg).getD 0 + 1 =
          ns + wNew.stg := by rw [hstg, hr2_c.2.2.1]; ring
      have e2 : nr + w.rn + (mR.map fun x => x.rn).getD 0 + (mL.map fun x => x.rn).getD 0 +
          (if rlI.isSome then 1 else 0) + (if rrI.isSome then 1 else 0) = nr + wNew.rn := by
        rw [hrn, hr2_c.2.2.2.1]; ring
      have e3 : cl + w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 +
          runLen rlI + runLen rrI = cl + wNew.l := by
        rw [hl, hr2_c.2.2.2.2.1]; ring
      have e4 : np + w.wint.length + (mR.map fun x => x.wint.length).getD 0 +
          (mL.map fun x => x.wint.length).getD 0 + dnp = np + wNew.wint.length := by
        rw [hwint, hr2_c.2.2.2.2.2.1]; ring
      have e5 : ws + wintSum w.wint + (mR.map fun x => wintSum x.wint).getD 0 +
          (mL.map fun x => wintSum x.wint).getD 0 + dws = ws + wintSum wNew.wint := by
        rw [hwint, hr2_c.2.2.2.2.2.2]; ring
      have hcl1 : cl + (w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0) ≤ l_tot := by
        rw [hl, hr2_c.2.2.2.2.1] at hcl
        exact Nat.le_trans
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ (runLen rlI))
            (Nat.le_add_right _ (runLen rrI))) cl) hcl
      have hcl2 : cl + w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 +
          runLen rlI + runLen rrI ≤ l_tot := by rw [e3]; exact hcl
      rw [execSteps_append]
      refine hrunPre l_tot origs' stk ns nr cl np ws _ x hcl1 ?_
      simp only [execSteps]
      refine hExec rlSpec rrSpec hrlSpec hrrSpec l_tot mL mR stk
        (fun wOut stk' ns' nr' cl' np' ws' => cont origs' (wOut :: stk') ns' nr' cl' np' ws')
        (fun _ _ _ _ _ _ _ => .dead) _ _ _ _ _ x hmL_isSome hmR_isSome ?_
      refine mem_vals_execRuns hrlM hrrM hcl2 ?_
      rw [hev]
      dsimp only
      rw [e1, e2, e3, e4, e5]
      exact hx
    intro it hit
    have hm := hmem it hit
    cases it with
    | wd x =>
        rcases hm with rfl | hx'
        · exact ⟨origs, schedPre ++ [false], hNewB⟩
        · exact hOldW x hx'
    | ob a b att => exact fun q hq => hOldA q (hm q hq)
  · obtain ⟨hN, hdeg, hstg, hrn, hl, hwint⟩ := hfields
    have hNewA : BuildsA g c₁ Dp hd rNew origs (schedPre ++ [false]) := by
      refine ⟨by rw [hdeg, hr2_c.1]; exact hoM, by rw [hN, hr2_c.2.1]; exact hNo,
        by rw [hN, hstg]; exact hsLen, ?_⟩
      intro l_tot contA x hcl hx
      have e1 : 0 + w.stg + (mR.map fun x => x.stg).getD 0 + (mL.map fun x => x.stg).getD 0 + 1 =
          rNew.stg := by rw [hstg, hr2_c.2.2.1]; ring
      have e2 : 0 + w.rn + (mR.map fun x => x.rn).getD 0 + (mL.map fun x => x.rn).getD 0 +
          (if rlI.isSome then 1 else 0) + (if rrI.isSome then 1 else 0) = rNew.rn := by
        rw [hrn, hr2_c.2.2.2.1]; ring
      have e3 : 0 + w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 +
          runLen rlI + runLen rrI = rNew.l := by
        rw [hl, hr2_c.2.2.2.2.1]; ring
      have e4 : 0 + w.wint.length + (mR.map fun x => x.wint.length).getD 0 +
          (mL.map fun x => x.wint.length).getD 0 + dnp = rNew.wint.length := by
        rw [hwint, hr2_c.2.2.2.2.2.1]; ring
      have e5 : 0 + wintSum w.wint + (mR.map fun x => wintSum x.wint).getD 0 +
          (mL.map fun x => wintSum x.wint).getD 0 + dws = wintSum rNew.wint := by
        rw [hwint, hr2_c.2.2.2.2.2.2]; ring
      have hcl1 : 0 + (w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0) ≤ l_tot := by
        rw [Nat.zero_add]
        rw [hl, hr2_c.2.2.2.2.1] at hcl
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (runLen rlI))
          (Nat.le_add_right _ (runLen rrI))) hcl
      have hcl2 : 0 + w.l + (mR.map fun x => x.l).getD 0 + (mL.map fun x => x.l).getD 0 +
          runLen rlI + runLen rrI ≤ l_tot := by rw [e3]; exact hcl
      unfold execAtt
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse]
      have ho_eq : origs = origs ++ [] := (List.append_nil origs).symm
      rw [ho_eq]
      refine hrunPre l_tot [] [] 0 0 0 0 0 _ x hcl1 ?_
      dsimp only
      refine hExec rlSpec rrSpec hrlSpec hrrSpec l_tot mL mR []
        (fun _ _ _ _ _ _ _ => .dead)
        (fun r stk' ns' nr' cl' np' ws' => match stk' with | [] => contA r ns' nr' cl' np' ws' | _ => .dead)
        _ _ _ _ _ x hmL_isSome hmR_isSome ?_
      refine mem_vals_execRuns hrlM hrrM hcl2 ?_
      rw [hev]
      dsimp only
      rw [e1, e2, e3, e4, e5]
      exact hx
    intro it hit
    have hm := hmem it hit
    cases it with
    | wd x => exact hOldW x hm
    | ob a b att =>
        intro q hq
        rcases hm q hq with rfl | hq'
        · exact ⟨origs, schedPre ++ [false], hNewA⟩
        · exact hOldA q hq'

/-- Lifting `doT` (both `rowB0` and `rowC0F`) to `∀ it ∈ win, ItemBuilds g c₁ Dp hd it`. -/
private theorem builds_doT {d g c₁ Dp : ℕ} {hd : 2 ≤ d} (hg : 2 ≤ g)
    {L R : Item d} {w : WWord d} {ev0 : Ev d} {p : ℕ} {win : List (Item d)}
    (hwin : some win ∈ doT g L w R { w.toRec with stg := w.stg + 1, hist := w.hist ++ [ev0] } p)
    (hgL : L.hi + g < w.s) (hgR : w.e + g < R.lo)
    (_hw1 : 1 ≤ w.s) (hwP : WordPosOK w) (hp1 : w.s ≤ p) (hp2 : p ≤ w.e)
    (hLP : ∀ wL, L = .wd wL → WordPosOK wL)
    (hRP : ∀ wR, R = .wd wR → WordPosOK wR)
    (hBL : ItemBuilds g c₁ Dp hd L) (hBw : ItemBuilds g c₁ Dp hd (.wd w))
    (hBR : ItemBuilds g c₁ Dp hd R)
    (hTagT : ∀ (isPlus isOb : Bool),
      ∀ {α : Type} (l_tot : ℕ) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
        (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (ns nr cl np ws : ℕ) (x : α),
        mL.isSome = (!isPlus && !isOb) →
        mR.isSome = (isPlus && !isOb) →
        x ∈ (match evalTStep g (descOf w) (mL.map descOf) (mR.map descOf) ev0 (p - w.s) isPlus isOb with
          | none => (LTree.dead (α := α))
          | some (.inl wOut) => onFree wOut stk_rest (ns + 1) nr cl np ws
          | some (.inr rOut) => onAtt rOut stk_rest (ns + 1) nr cl np ws).vals Dp →
        x ∈ (execOneStage hd g l_tot onFree onAtt
              (pushOpt mL ++ pushOpt mR ++ (descOf w :: stk_rest))
              ns nr cl np ws).vals Dp)
    (hwinW : ∀ x ∈ words win, WordPosOK x)
    (hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e) :
    ∀ it ∈ win, ItemBuilds g c₁ Dp hd it := by
  unfold doT at hwin
  simp only [List.mem_append] at hwin
  obtain ⟨ow, sw, hwB⟩ := hBw
  set r0 : Rec d := { w.toRec with stg := w.stg + 1, hist := w.hist ++ [ev0] }
  rcases hwin with hP | hM
  · split_ifs at hP with hgapR
    · simp only [List.mem_singleton] at hP
      have hgapEq : R.lo - (w.e + 1) = g := hgapR
      cases R with
      | ob ra rb ratt =>
          dsimp only at hP
          simp only [Item.lo] at hgR hgapEq
          simp only [Option.some.injEq] at hP; subst hP
          set rNew : Rec d := { r0 with e := ra - 1, jn := r0.jn + 1, hist := r0.hist ++ [.sTp, .attach .R] }
          have hrIn : rNew ∈ attached [L, Item.ob r0.s rb (rNew :: ratt)] := by simp [attached]
          have hrse : rNew.s ≤ rNew.e := by
            have := hwP.1.1; show w.s ≤ ra - 1; omega
          have hrPos : RecPosOK rNew := ⟨hrse, (hwinA rNew hrIn).2.1⟩
          set base := g + 2
          set δ : ℤ := (base : ℤ) - (w.s : ℤ)
          have hev : evalTStep g (descOf w) none none ev0 (p - w.s) true true =
              some (.inr (attDescOf rNew)) := by
            unfold evalTStep
            simp only [if_true]
            congr 2
            have heq :
                ({ ((descOf w).shift (base : ℤ)).toRec with stg := ((descOf w).shift (base : ℤ)).stg + 1, e := ((descOf w).shift (base : ℤ)).e + g, jn := ((descOf w).shift (base : ℤ)).jn + 1, hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sTp, .attach .R] } : Rec d) =
                recShift δ rNew := by
              rw [shift_descOf hwP]
              have hwse := hwP.1.1
              rcases w with ⟨⟨ws, we, wN, wosp, wdeg, wl, wjn, wsc, wstg, wrn, whist, wwint⟩, st, mk⟩
              dsimp only [rNew, r0, WWord.shift, recShift, base, δ] at hwse hgR hgapEq ⊢
              simp only [Rec.mk.injEq, true_and, and_true]
              omega
            change attDescOf _ = attDescOf rNew
            rw [heq]
            exact attDescOf_recShift hrPos δ (by show 0 ≤ (w.s : ℤ) + δ; dsimp only [δ, base]; omega)
          have hNewA : BuildsA g c₁ Dp hd rNew ow (sw ++ [false]) := by
            obtain ⟨how, hNw, hsw, hrunw⟩ := hwB
            refine ⟨how, hNw, by simp [hsw, rNew, r0]; omega, ?_⟩
            intro l_tot contA x hcl hx
            unfold execAtt
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append, List.reverse_reverse]
            rw [← List.append_nil ow]
            refine hrunw l_tot [] [] 0 0 0 0 0 _ x (by simpa using hcl) ?_
            dsimp only
            refine hTagT true true l_tot none none []
              (fun _ _ _ _ _ _ _ => .dead)
              (fun r stk' ns' nr' cl' np' ws' => match stk' with | [] => contA r ns' nr' cl' np' ws' | _ => .dead)
              _ _ _ _ _ x rfl rfl ?_
            simp only [Option.map_none, hev]
            simpa [rNew, r0] using hx
          intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact hBL
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact ⟨ow, sw ++ [false], hNewA⟩
            · exact hBR q hq
      | wd wR =>
          dsimp only at hP
          simp only [Item.lo] at hgR hgapEq
          have hwRP := hRP wR rfl
          obtain ⟨oR, sR, hwRB⟩ := hBR
          obtain ⟨origs, schedPre, hoM, hNo, hsPre, hrunPre⟩ :=
            builds_with_children hwB (mL := none) (mR := some wR)
              (fun y hy => by simp at hy; subst hy; exact ⟨oR, sR, hwRB⟩)
              (fun _ h => by cases h)
          set base := g + 2
          set δ : ℤ := (base : ℤ) - (w.s : ℤ)
          have hwR_sh : (descOf wR).shift ((((descOf w).shift (base : ℤ)).e + 1 + g : ℕ) : ℤ) =
              wR.shift δ := by
            rw [shift_descOf hwRP, shift_descOf hwP]
            congr 1
            have hwe : (((w.shift ((base : ℤ) - (w.s : ℤ))).e : ℕ) : ℤ) =
                (w.e : ℤ) + ((base : ℤ) - (w.s : ℤ)) := by
              show (((w.e : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat : ℤ) =
                (w.e : ℤ) + ((base : ℤ) - (w.s : ℤ))
              have := hwP.1.1; dsimp only [base]; omega
            have := hwP.1.1; dsimp only [δ, base] at hwe ⊢; omega
          have hr_abs :
              ({ ((descOf w).shift (base : ℤ)).toRec with stg := ((descOf w).shift (base : ℤ)).stg + 1, hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sTp] } : Rec d).absorb
              (wR.shift δ).toRec .R =
              recShift δ (({ r0 with hist := r0.hist ++ [.sTp] } : Rec d).absorb wR.toRec .R) := by
            rw [recShift_absorb, ← recShift_toRec, shift_descOf hwP]
            congr 1
          have hfin_wR : ∀ (stOut : WSt d) (mkOut : Bool),
              win = [L, .wd ⟨({ r0 with hist := r0.hist ++ [.sTp] } : Rec d).absorb wR.toRec .R, stOut, mkOut⟩] →
              evalTStep g (descOf w) none (some (descOf wR)) ev0 (p - w.s) true false =
                some (.inl (descOf (WWord.mk (({ r0 with hist := r0.hist ++ [.sTp] } : Rec d).absorb wR.toRec .R) stOut mkOut |>.shift δ))) →
              ∀ it ∈ win, ItemBuilds g c₁ Dp hd it := by
            intro stOut mkOut hwinEq hev0
            set wNew : WWord d := ⟨({ r0 with hist := r0.hist ++ [.sTp] } : Rec d).absorb wR.toRec .R, stOut, mkOut⟩
            have hwIn : wNew ∈ words win := by rw [hwinEq]; exact Phi.N.lemmaN_mem_words.mpr (by simp)
            have hwNewP := hwinW wNew hwIn
            have hwNewδ : 0 ≤ (wNew.s : ℤ) + δ := by
              show 0 ≤ ((min w.s wR.s : ℕ) : ℤ) + δ; have := hwP.1.1; dsimp only [δ, base]; omega
            have hev : evalTStep g (descOf w) none (some (descOf wR)) ev0 (p - w.s) true false =
                some (.inl (descOf wNew)) := by
              rw [hev0, descOf_shift hwNewP δ hwNewδ]
            have hNewB : BuildsW g c₁ Dp hd wNew origs (schedPre ++ [false]) := by
              refine ⟨by simpa [wNew, r0, Rec.absorb] using hoM,
                by simpa [wNew, r0, Rec.absorb] using hNo,
                by simp [hsPre, wNew, r0, Rec.absorb]; omega, ?_⟩
              intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
              rw [execSteps_append]
              refine hrunPre l_tot origs' stk ns nr cl np ws _ x
                (by simpa [wNew, r0, Rec.absorb] using hcl) ?_
              simp only [execSteps]
              refine hTagT true false l_tot none (some wR) stk
                (fun wOut stk' ns' nr' cl' np' ws' => cont origs' (wOut :: stk') ns' nr' cl' np' ws')
                (fun _ _ _ _ _ _ _ => .dead) _ _ _ _ _ x rfl rfl ?_
              simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, hev]
              have e1 : ns + w.stg + wR.stg + 0 + 1 = ns + wNew.stg := by
                simp [wNew, r0, Rec.absorb]; omega
              have e2 : nr + w.rn + wR.rn + 0 = nr + wNew.rn := by
                simp [wNew, r0, Rec.absorb]; omega
              have e3 : cl + w.l + wR.l + 0 = cl + wNew.l := by
                simp [wNew, r0, Rec.absorb]; omega
              have e4 : np + w.wint.length + wR.wint.length + 0 = np + wNew.wint.length := by
                simp [wNew, r0, Rec.absorb, List.length_append]; omega
              have e5 : ws + wintSum w.wint + wintSum wR.wint + 0 = ws + wintSum wNew.wint := by
                simp [wNew, r0, Rec.absorb, wintSum_append]; omega
              rw [e1, e2, e3, e4, e5]
              exact hx
            rw [hwinEq]
            intro it hit
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
            rcases hit with rfl | rfl
            · exact hBL
            · exact ⟨origs, schedPre ++ [false], hNewB⟩
          cases hstR : wR.st <;> rw [hstR] at hP <;> simp only [Option.some.injEq] at hP
          all_goals try (cases hP; done)
          · rename_i y z
            refine hfin_wR (.CO y z) (w.mrk || wR.mrk) hP ?_
            unfold evalTStep; simp only [if_true, Bool.false_eq_true, if_false]
            rw [hwR_sh, hr_abs]
            simp only [WWord.shift, hstR, WSt.shift]
            rfl
          · rename_i y
            refine hfin_wR (.CP y) true hP ?_
            unfold evalTStep; simp only [if_true, Bool.false_eq_true, if_false]
            rw [hwR_sh, hr_abs]
            simp only [WWord.shift, hstR, WSt.shift]
            rfl
          · rename_i j
            refine hfin_wR (.U2 j .M) (w.mrk || wR.mrk) hP ?_
            unfold evalTStep; simp only [if_true, Bool.false_eq_true, if_false]
            rw [hwR_sh, hr_abs]
            simp only [WWord.shift, hstR, WSt.shift]
            rfl
    · simp at hP
  · split_ifs at hM with hgapL
    · simp only [List.mem_singleton] at hM
      have hgapEq : w.s - (L.hi + 1) = g := hgapL
      cases L with
      | ob la lb latt =>
          dsimp only at hM
          simp only [Item.hi] at hgL hgapEq
          simp only [Option.some.injEq] at hM; subst hM
          set rNew : Rec d := { r0 with s := lb + 1, jn := r0.jn + 1, hist := r0.hist ++ [.sTm, .attach .L] }
          have hrIn : rNew ∈ attached [Item.ob la r0.e (latt ++ [rNew]), R] := by simp [attached]
          have hrse : rNew.s ≤ rNew.e := by
            have := hwP.1.1; show lb + 1 ≤ w.e; omega
          have hrPos : RecPosOK rNew := ⟨hrse, (hwinA rNew hrIn).2.1⟩
          set base := 0 + g + 2
          set δ : ℤ := (base : ℤ) - (w.s : ℤ)
          have hev : evalTStep g (descOf w) none none ev0 (p - w.s) false true =
              some (.inr (attDescOf rNew)) := by
            unfold evalTStep
            simp only [Bool.false_eq_true, if_false, if_true]
            congr 2
            have heq :
                ({ ((descOf w).shift (base : ℤ)).toRec with stg := ((descOf w).shift (base : ℤ)).stg + 1, hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sTm, .attach .L], s := base - g, jn := ((descOf w).shift (base : ℤ)).jn + 1 } : Rec d) =
                recShift δ rNew := by
              rw [shift_descOf hwP]
              rcases w with ⟨⟨ws, we, wN, wosp, wdeg, wl, wjn, wsc, wstg, wrn, whist, wwint⟩, st, mk⟩
              dsimp only [rNew, r0, WWord.shift, recShift, base, δ] at hgL hgapEq ⊢
              simp only [Rec.mk.injEq, and_true]
              omega
            change attDescOf _ = attDescOf rNew
            rw [heq]
            exact attDescOf_recShift hrPos δ (by show 0 ≤ ((lb + 1 : ℕ) : ℤ) + δ; dsimp only [δ, base]; omega)
          have hNewA : BuildsA g c₁ Dp hd rNew ow (sw ++ [false]) := by
            obtain ⟨how, hNw, hsw, hrunw⟩ := hwB
            refine ⟨how, hNw, by simp [hsw, rNew, r0]; omega, ?_⟩
            intro l_tot contA x hcl hx
            unfold execAtt
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append, List.reverse_reverse]
            rw [← List.append_nil ow]
            refine hrunw l_tot [] [] 0 0 0 0 0 _ x (by simpa using hcl) ?_
            dsimp only
            refine hTagT false true l_tot none none []
              (fun _ _ _ _ _ _ _ => .dead)
              (fun r stk' ns' nr' cl' np' ws' => match stk' with | [] => contA r ns' nr' cl' np' ws' | _ => .dead)
              _ _ _ _ _ x rfl rfl ?_
            simp only [Option.map_none, hev]
            simpa [rNew, r0] using hx
          intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hBL q hq
            · exact ⟨ow, sw ++ [false], hNewA⟩
          · exact hBR
      | wd wL =>
          dsimp only at hM
          simp only [Item.hi] at hgL hgapEq
          by_cases hunf : wL.st.unfinished = true
          · rw [if_pos hunf] at hM
            simp only [Option.some.injEq] at hM; subst hM
            have hwLP := hLP wL rfl
            obtain ⟨oL, sL, hwLB⟩ := hBL
            obtain ⟨origs, schedPre, hoM, hNo, hsPre, hrunPre⟩ :=
              builds_with_children hwB (mL := some wL) (mR := none)
                (fun _ h => by cases h)
                (fun y hy => by simp at hy; subst hy; exact ⟨oL, sL, hwLB⟩)
            set base := (descOf wL).e + 1 + g + 2
            set δ : ℤ := (base : ℤ) - (w.s : ℤ)
            have hwLe : (descOf wL).e = wL.e - wL.s := descOf_e hwLP.1.1
            have hwL_sh : (descOf wL).shift ((base - 1 - g - (descOf wL).e : ℕ) : ℤ) =
                wL.shift δ := by
              rw [shift_descOf hwLP]
              congr 1
              have := hwLP.1.1; dsimp only [δ, base]; omega
            set wNew : WWord d := ⟨({ r0 with hist := r0.hist ++ [.sTm] } : Rec d).absorb wL.toRec .L,
              .U2 (p - 1) .F, wL.mrk⟩
            have hwIn : wNew ∈ words [.wd wNew, R] := Phi.N.lemmaN_mem_words.mpr (by simp)
            have hwNewP := hwinW wNew hwIn
            have hwNewδ : 0 ≤ (wNew.s : ℤ) + δ := by
              show 0 ≤ ((min w.s wL.s : ℕ) : ℤ) + δ; have := hwLP.1.1; dsimp only [δ, base]; omega
            have hev : evalTStep g (descOf w) (some (descOf wL)) none ev0 (p - w.s) false false =
                some (.inl (descOf wNew)) := by
              unfold evalTStep
              simp only [Bool.false_eq_true, if_false]
              rw [hwL_sh]
              have hunf' : (wL.shift δ).st.unfinished = true := by
                rw [show (wL.shift δ).st = wL.st.shift δ from rfl, wst_unfinished_shift]; exact hunf
              rw [if_pos hunf']
              congr 2
              have hwEq : WWord.mk
                  (({ ((descOf w).shift (base : ℤ)).toRec with stg := ((descOf w).shift (base : ℤ)).stg + 1, hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sTm] } : Rec d).absorb
                    (wL.shift δ).toRec .L)
                  (.U2 (base + (p - w.s) - 1) .F) (wL.shift δ).mrk = wNew.shift δ := by
                have hr_abs :
                    ({ ((descOf w).shift (base : ℤ)).toRec with stg := ((descOf w).shift (base : ℤ)).stg + 1, hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sTm] } : Rec d).absorb
                    (wL.shift δ).toRec .L =
                    recShift δ (({ r0 with hist := r0.hist ++ [.sTm] } : Rec d).absorb wL.toRec .L) := by
                  rw [recShift_absorb, ← recShift_toRec, shift_descOf hwP]
                  congr 1
                rw [hr_abs]
                show WWord.mk _ (.U2 (base + (p - w.s) - 1) .F) wL.mrk =
                  WWord.mk _ (.U2 (((p - 1 : ℕ) : ℤ) + δ).toNat .F) wL.mrk
                congr 2
                dsimp only [δ, base]; omega
              rw [hwEq]
              exact descOf_shift hwNewP δ hwNewδ
            have hNewB : BuildsW g c₁ Dp hd wNew origs (schedPre ++ [false]) := by
              refine ⟨by simpa [wNew, r0, Rec.absorb] using hoM,
                by simpa [wNew, r0, Rec.absorb] using hNo,
                by simp [hsPre, wNew, r0, Rec.absorb]; omega, ?_⟩
              intro α l_tot origs' stk ns nr cl np ws cont x hcl hx
              rw [execSteps_append]
              refine hrunPre l_tot origs' stk ns nr cl np ws _ x
                (by simpa [wNew, r0, Rec.absorb] using hcl) ?_
              simp only [execSteps]
              refine hTagT false false l_tot (some wL) none stk
                (fun wOut stk' ns' nr' cl' np' ws' => cont origs' (wOut :: stk') ns' nr' cl' np' ws')
                (fun _ _ _ _ _ _ _ => .dead) _ _ _ _ _ x rfl rfl ?_
              simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, hev]
              have e1 : ns + w.stg + 0 + wL.stg + 1 = ns + wNew.stg := by
                simp [wNew, r0, Rec.absorb]; omega
              have e2 : nr + w.rn + 0 + wL.rn = nr + wNew.rn := by
                simp [wNew, r0, Rec.absorb]; omega
              have e3 : cl + w.l + 0 + wL.l = cl + wNew.l := by
                simp [wNew, r0, Rec.absorb]; omega
              have e4 : np + w.wint.length + 0 + wL.wint.length = np + wNew.wint.length := by
                simp [wNew, r0, Rec.absorb, List.length_append]; omega
              have e5 : ws + wintSum w.wint + 0 + wintSum wL.wint = ws + wintSum wNew.wint := by
                simp [wNew, r0, Rec.absorb, wintSum_append]; omega
              rw [e1, e2, e3, e4, e5]
              exact hx
            intro it hit
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
            rcases hit with rfl | rfl
            · exact ⟨origs, schedPre ++ [false], hNewB⟩
            · exact hBR
          · rw [if_neg hunf] at hM; cases hM
    · simp at hM

/-- Lifting `doChain` (both `rowB0` and `rowC0F`) to `∀ it ∈ win, ItemBuilds g c₁ Dp hd it`. -/
private theorem builds_doChain {d g c₁ Dp : ℕ} {hd : 2 ≤ d} (hg : 2 ≤ g)
    {L R : Item d} {w : WWord d} {ev0 : Ev d} {p : ℕ} {win : List (Item d)}
    (hwin : some win ∈ doChain g L w R { w.toRec with stg := w.stg + 1, hist := w.hist ++ [ev0] } p)
    (hgL : L.hi + g < w.s) (hgR : w.e + g < R.lo)
    (hw1 : 1 ≤ w.s) (hwP : WordPosOK w) (hp1 : w.s ≤ p) (hp2 : p ≤ w.e)
    (hLP : ∀ wL, L = .wd wL → WordPosOK wL)
    (hRP : ∀ wR, R = .wd wR → WordPosOK wR)
    (hBL : ItemBuilds g c₁ Dp hd L) (hBw : ItemBuilds g c₁ Dp hd (.wd w))
    (hBR : ItemBuilds g c₁ Dp hd R)
    (hExecChain : ∀ (ct : ChainTag d), ct ∈ allChainTags d →
      ∀ {α : Type} (l_tot : ℕ) (mL mR : Option (WWord d)) (stk_rest : List (WWord d))
        (onFree : WWord d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (onAtt : Rec d → List (WWord d) → ℕ → ℕ → ℕ → ℕ → ℕ → LTree α)
        (ns nr cl np ws : ℕ) (x : α),
        mL.isSome = chainNeedL ct → mR.isSome = chainNeedR ct →
        x ∈ (execChain g l_tot onFree onAtt (descOf w) (mL.map descOf) (mR.map descOf) stk_rest
              ev0 (p - w.s) ct (ns + 1) nr cl np ws).vals Dp →
        x ∈ (execOneStage hd g l_tot onFree onAtt
              (pushOpt mL ++ pushOpt mR ++ (descOf w :: stk_rest))
              ns nr cl np ws).vals Dp)
    (hwinW : ∀ x ∈ words win, WordPosOK x)
    (hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e) :
    ∀ it ∈ win, ItemBuilds g c₁ Dp hd it := by
  unfold doChain at hwin
  simp only [List.mem_append] at hwin
  set r0 : Rec d := { w.toRec with stg := w.stg + 1, hist := w.hist ++ [ev0] }
  rcases hwin with (hM | hD) | hT
  · -- S.M
    simp only [List.mem_singleton, Option.some.injEq] at hM; subst hM
    obtain ⟨ow, sw, hwB⟩ := hBw
    set wNew : WWord d := ⟨{ r0 with hist := r0.hist ++ [.sM] }, .CD p, w.mrk⟩
    have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sM] }, .CD (p - w.s), w.mrk⟩ = descOf wNew := by
      have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
      have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sM] } (.CD (p - w.s)) w.mrk =
          wNew.shift (-(w.s : ℤ)) := by
        simp only [wNew, r0, descOf, WWord.shift, WSt.shift, WWord.mk.injEq, WSt.CD.injEq,
          and_true, true_and]
        omega
      rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
    refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
      rfl rfl rfl rfl rfl rfl rfl ?_⟩
    intro α l_tot stk ns nr cl np ws onFree x _ hx
    have hct : ChainTag.sM ∈ allChainTags d := by simp [allChainTags]
    refine hExecChain .sM hct l_tot none none stk onFree (fun _ _ _ _ _ _ _ => .dead)
      _ _ _ _ _ x rfl rfl ?_
    unfold execChain; dsimp only
    change x ∈ (onFree (descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sM] }, .CD (p - w.s), w.mrk⟩)
      stk (ns + w.stg + 1) (nr + w.rn) (cl + w.l) (np + w.wint.length) (ws + wintSum w.wint)).vals Dp
    rw [hdesc]; exact hx
  · -- S.D
    simp only [List.mem_flatMap] at hD
    obtain ⟨sd, hsd, hsdWin⟩ := hD
    set r' : Rec d := { r0 with hist := r0.hist ++ [.sD sd.1 sd.2.1 sd.2.2] }
    have hmkRec : ∀ (base : ℕ), 2 ≤ base →
        ({ ((descOf w).shift (base : ℤ)).toRec with
          stg := ((descOf w).shift (base : ℤ)).stg + 1,
          hist := (((descOf w).shift (base : ℤ)).hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] } : Rec d) =
        recShift ((base : ℤ) - (w.s : ℤ)) r' := by
      intro base _
      rw [shift_descOf hwP]; rfl
    rcases hsl : sd.1 with _ | ⟨ℓ₀, _ | ⟨ℓ₁, rest⟩⟩
    · -- sd.1 = []: 2 runs
      rw [hsl] at hsdWin
      refine builds_doPair (dnp := 0) (dws := 0) hg hsdWin hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun pL bL h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hp1, hp2, rfl⟩)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hp1, hp2, rfl⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] })
        (fun _ => []) hmkRec (fun _ _ => rfl) ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x hmL hmR hx
      cases rlSpec with
      | none => exact False.elim hrlS
      | some sL =>
          rcases sL with ⟨pL', bL', rkL⟩
          obtain ⟨rfl, rfl⟩ := hrlS
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have hct : ChainTag.sDLR sd rkL rkR ∈ allChainTags d := by
                simp only [allChainTags, List.mem_append, List.mem_flatMap]
                right; refine ⟨sd, hsd, ?_⟩
                rw [hsl]; dsimp only
                simp only [List.mem_flatMap, List.mem_map]
                exact ⟨rkL, mem_allRKinds rkL, rkR, mem_allRKinds rkR, rfl⟩
              refine hExecChain (.sDLR sd rkL rkR) hct l_tot mL mR stk_rest onFree onAtt
                ns nr cl np ws x hmL hmR ?_
              have he : (descOf w).e - (p - w.s) = w.e - p := by
                rw [descOf_e hwP.1.1]; omega
              simpa [execChain, he] using hx
    · -- sd.1 = [ℓ₀]: 1 run (L if sd.2.1 else R)
      rw [hsl] at hsdWin
      have hmkS : ∀ (base : ℕ), 2 ≤ base →
          ([⟨((descOf w).shift (base : ℤ)).s + (p - w.s), ℓ₀⟩] : List (Side d)) =
            ([⟨p, ℓ₀⟩] : List (Side d)).map (Side.shift ((base : ℤ) - (w.s : ℤ))) := by
        intro base _
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq,
          and_true]
        rw [shift_descOf hwP]
        show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (p - w.s) =
          ((p : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
        omega
      cases hbk : sd.2.1
      · rw [hbk] at hsdWin; simp only [Bool.false_eq_true, if_false] at hsdWin
        refine builds_doPair (dnp := 0) (dws := 0) hg hsdWin hgL hgR hw1 hwP hLP hRP hBL hBw hBR
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ _ h => by cases h)
          (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hp1, hp2, rfl⟩)
          (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] })
          (fun w' => [⟨w'.s + (p - w.s), ℓ₀⟩]) hmkRec hmkS ?_ hwinW hwinA
        intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x hmL hmR hx
        cases rlSpec with
        | some _ => exact False.elim hrlS
        | none =>
            cases rrSpec with
            | none => exact False.elim hrrS
            | some sR =>
                rcases sR with ⟨pR', bR', rkR⟩
                obtain ⟨rfl, rfl⟩ := hrrS
                have hct : ChainTag.sDR sd rkR ∈ allChainTags d := by
                  simp only [allChainTags, List.mem_append, List.mem_flatMap]
                  right; refine ⟨sd, hsd, ?_⟩
                  rw [hsl, hbk]; simp [mem_allRKinds rkR]
                refine hExecChain (.sDR sd rkR) hct l_tot mL mR stk_rest onFree onAtt
                  ns nr cl np ws x hmL hmR ?_
                have he : (descOf w).e - (p - w.s) = w.e - p := by
                  rw [descOf_e hwP.1.1]; omega
                simpa [execChain, hsl, he] using hx
      · rw [hbk] at hsdWin; simp only [if_true] at hsdWin
        refine builds_doPair (dnp := 0) (dws := 0) hg hsdWin hgL hgR hw1 hwP hLP hRP hBL hBw hBR
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun pL bL h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hp1, hp2, rfl⟩)
          (fun _ _ h => by cases h)
          (fun w' => { w'.toRec with stg := w'.stg + 1, hist := (w'.hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] })
          (fun w' => [⟨w'.s + (p - w.s), ℓ₀⟩]) hmkRec hmkS ?_ hwinW hwinA
        intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x hmL hmR hx
        cases rrSpec with
        | some _ => exact False.elim hrrS
        | none =>
            cases rlSpec with
            | none => exact False.elim hrlS
            | some sL =>
                rcases sL with ⟨pL', bL', rkL⟩
                obtain ⟨rfl, rfl⟩ := hrlS
                have hct : ChainTag.sDL sd rkL ∈ allChainTags d := by
                  simp only [allChainTags, List.mem_append, List.mem_flatMap]
                  right; refine ⟨sd, hsd, ?_⟩
                  rw [hsl, hbk]; simp [mem_allRKinds rkL]
                refine hExecChain (.sDL sd rkL) hct l_tot mL mR stk_rest onFree onAtt
                  ns nr cl np ws x hmL hmR ?_
                simpa [execChain, hsl] using hx
    · -- sd.1 = ℓ₀ :: ℓ₁ :: rest: 0 runs
      rw [hsl] at hsdWin
      simp only [List.mem_singleton, Option.some.injEq] at hsdWin; subst hsdWin
      obtain ⟨ow, sw, hwB⟩ := hBw
      set wNew : WWord d := ⟨r', .CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩, w.mrk⟩
      have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] },
          .CO ⟨p - w.s, ℓ₀⟩ ⟨p - w.s, ℓ₁⟩, w.mrk⟩ = descOf wNew := by
        have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
        have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sD sd.1 sd.2.1 sd.2.2] }
            (.CO ⟨p - w.s, ℓ₀⟩ ⟨p - w.s, ℓ₁⟩) w.mrk = wNew.shift (-(w.s : ℤ)) := by
          simp only [wNew, r', r0, descOf, WWord.shift, WSt.shift, Side.shift, WWord.mk.injEq,
            WSt.CO.injEq, Side.mk.injEq, and_true, true_and]
          exact ⟨by omega, by omega⟩
        rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
      refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
        rfl rfl rfl rfl rfl rfl rfl ?_⟩
      intro α l_tot stk ns nr cl np ws onFree x _ hx
      have hct : ChainTag.sD0 sd ∈ allChainTags d := by
        simp only [allChainTags, List.mem_append, List.mem_flatMap]
        right; refine ⟨sd, hsd, ?_⟩
        rw [hsl]; simp
      refine hExecChain (.sD0 sd) hct l_tot none none stk onFree (fun _ _ _ _ _ _ _ => .dead)
        _ _ _ _ _ x rfl rfl ?_
      unfold execChain; dsimp only; rw [hsl]; dsimp only
      change x ∈ (onFree (descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := ((descOf w).hist ++ [ev0]) ++ [.sD (ℓ₀ :: ℓ₁ :: rest) sd.2.1 sd.2.2] },
        .CO ⟨p - w.s, ℓ₀⟩ ⟨p - w.s, ℓ₁⟩, w.mrk⟩)
        stk (ns + w.stg + 1) (nr + w.rn) (cl + w.l) (np + w.wint.length) (ws + wintSum w.wint)).vals Dp
      rw [← hsl, hdesc]; exact hx
  · -- S.T
    refine builds_doT hg hT hgL hgR hw1 hwP hp1 hp2 hLP hRP hBL hBw hBR ?_ hwinW hwinA
    intro isPlus isOb α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x hmL hmR hx
    cases isPlus
    · have hct : ChainTag.sTm isOb ∈ allChainTags d := by cases isOb <;> simp [allChainTags]
      have hneedL : chainNeedL (ChainTag.sTm (d := d) isOb) = (!false && !isOb) := by cases isOb <;> rfl
      refine hExecChain (.sTm isOb) hct l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x
        (by rw [hneedL]; exact hmL) (by cases isOb <;> exact hmR) ?_
      simpa [execChain] using hx
    · have hct : ChainTag.sTp isOb ∈ allChainTags d := by cases isOb <;> simp [allChainTags]
      have hneedR : chainNeedR (ChainTag.sTp (d := d) isOb) = (true && !isOb) := by cases isOb <;> rfl
      refine hExecChain (.sTp isOb) hct l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x
        (by cases isOb <;> exact hmL) (by rw [hneedR]; exact hmR) ?_
      simpa [execChain] using hx

/-- One stage preserves `ItemBuilds` on every item of the output window. -/
private theorem builds_stage {d g c₁ Dp : ℕ} {hd : 2 ≤ d} (hg : 2 ≤ g)
    (hDp : max d ((d - 1) ^ 2) ≤ Dp)
    {L R : Item d} {w : WWord d} {win : List (Item d)}
    (hgL : L.hi + g < w.s) (hgR : w.e + g < R.lo)
    (hw1 : 1 ≤ w.s) (hwP : WordPosOK w)
    (hLP : ∀ wL, L = .wd wL → WordPosOK wL)
    (hRP : ∀ wR, R = .wd wR → WordPosOK wR)
    (hBL : ItemBuilds g c₁ Dp hd L) (hBw : ItemBuilds g c₁ Dp hd (.wd w))
    (hBR : ItemBuilds g c₁ Dp hd R)
    (hwin : some win ∈ stageAt g L w R)
    (hwinW : ∀ x ∈ words win, WordPosOK x)
    (hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e) :
    ∀ it ∈ win, ItemBuilds g c₁ Dp hd it := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hd1_le : d - 1 ≤ Dp := le_trans (by omega) (le_trans (le_max_left d _) hDp)
  have hd1sq_le : (d - 1) ^ 2 ≤ Dp := le_trans (le_max_right d _) hDp
  -- Helper to extract `w.StPos` and normalized `descOf w`
  have hwStPos : w.StPos := hwP.2
  have hwse : w.s ≤ w.e := hwP.1.1
  -- Case split on `w.mrk` and `w.st`
  unfold stageAt at hwin
  dsimp only at hwin
  simp only [List.append_nil] at hwin
  cases hmk : w.mrk <;> cases hst : w.st <;> rw [hmk, hst] at hwin
  all_goals try (simp at hwin; done)
  · -- false, U1 x (rows B0, B1, B2, B3)
    rename_i x
    have hxPos : w.s ≤ x.piv ∧ x.piv ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U1 ⟨x.piv - w.s, x.lab⟩ := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, Side.shift, WSt.U1.injEq, Side.mk.injEq, and_true]; omega
    have hdescMk : (descOf w).mrk = false := hmk
    simp only [List.mem_append] at hwin
    rcases hwin with ((hB0 | hB1) | hB2) | hB3
    · -- B0: doChain
      refine builds_doChain hg hB0 hgL hgR hw1 hwP hxPos.1 hxPos.2 hLP hRP hBL hBw hBR ?_ hwinW hwinA
      intro ct hct α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      have htag : StageTag.rowB0 ct ∈ allStageTags d := by
        simp only [allStageTags, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; left; left; left; right
        exact ⟨ct, hct, rfl⟩
      refine mem_vals_execOneStage htag ?_
      unfold execTag
      have hneedL : tagNeedL (.rowB0 ct) = mL.isSome := hmL.symm
      have hneedR : tagNeedR (.rowB0 ct) = mR.isSome := hmR.symm
      rw [hneedL, hneedR, popChildren_match]
      dsimp only
      rw [hdescMk, hdescSt]
      exact hx'
    · -- B1: nonconstant position choice in `[w.s, w.e]`
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hB1
      obtain ⟨y, ⟨hyMem, -⟩, hwinEq⟩ := hB1
      simp only [Option.some.injEq] at hwinEq; subst hwinEq
      obtain ⟨hy1, hy2⟩ := Phi.N.lemmaI_mem_sidesRange hyMem
      obtain ⟨ow, sw, hwB⟩ := hBw
      set off := y.piv - w.s
      have hoff : off < w.e + 1 - w.s := by omega
      set m := (descOf w).e + 1
      have hm_eq : m = w.e + 1 - w.s := by dsimp only [m]; rw [descOf_e hwse]; omega
      set idx := off * (d - 1) + y.lab.val
      have hidx_lt : idx < Dp * m + 1 := by
        have h1 : idx < m * (d - 1) := by
          have h0 : off + 1 ≤ m := by omega
          have h1' : (off + 1) * (d - 1) ≤ m * (d - 1) := Nat.mul_le_mul_right _ h0
          have hlab := y.lab.isLt
          calc off * (d - 1) + y.lab.val < off * (d - 1) + (d - 1) := by omega
            _ = (off + 1) * (d - 1) := by ring
            _ ≤ m * (d - 1) := h1'
        have h2 : m * (d - 1) ≤ Dp * m := by
          rw [mul_comm Dp m]; exact Nat.mul_le_mul_left m hd1_le
        omega
      have hdiv : idx / (d - 1) = off := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt y.lab.isLt,
          Nat.zero_add]
      have hmod : idx % (d - 1) = y.lab.val := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.lab.isLt]
      set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowB1 off y.lab], wint := w.wint ++ [(w.s, w.e)] }, .CO x y, false⟩
      have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowB1 off y.lab], wint := (descOf w).wint ++ [(0, (descOf w).e)] },
          .CO ⟨x.piv - w.s, x.lab⟩ ⟨off, y.lab⟩, false⟩ = descOf wNew := by
        have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
        have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowB1 off y.lab], wint := (descOf w).wint ++ [(0, (descOf w).e)] }
            (.CO ⟨x.piv - w.s, x.lab⟩ ⟨off, y.lab⟩) false = wNew.shift (-(w.s : ℤ)) := by
          simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, List.map_append,
            List.map_cons, List.map_nil, WWord.mk.injEq, Rec.mk.injEq, WSt.CO.injEq,
            Side.mk.injEq, Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq,
            and_true, true_and]
          exact ⟨by omega, by omega, by dsimp only [off]; omega⟩
        rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
      refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 1) (dws := m) hwB
        rfl rfl rfl rfl rfl (by simp [wNew]) (by simp [wNew, wintSum_append, wintSum_singleton, hm_eq]) ?_⟩
      intro α l_tot stk ns nr cl np ws onFree x' _ hx'
      have htag : StageTag.rowB1 ∈ allStageTags d := by simp [allStageTags]
      refine mem_vals_execOneStage htag ?_
      unfold execTag
      rw [show tagNeedL (StageTag.rowB1 (d := d)) = false from rfl,
          show tagNeedR (StageTag.rowB1 (d := d)) = false from rfl,
          show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
      dsimp only
      rw [hdescMk, hdescSt]
      refine mem_vals_pos hidx_lt ?_
      have hℓeq : (⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = y.lab :=
        Fin.ext hmod
      simpa only [hdiv, hℓeq, hdesc] using hx'
    · -- B2: left run from (w.s, 0)
      refine builds_doPair (dnp := 0) (dws := 0) hg hB2 hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun pL bL h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, hwse, by omega⟩)
        (fun _ _ h => by cases h)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowB2] })
        (fun w' => [⟨w'.s + (x.piv - w.s), x.lab⟩])
        (fun base _ => by rw [shift_descOf hwP]; rfl)
        (fun base _ => by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq, and_true]
          rw [shift_descOf hwP]
          show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (x.piv - w.s) =
            ((x.piv : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
          omega)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rrSpec with
      | some _ => exact False.elim hrrS
      | none =>
          cases rlSpec with
          | none => exact False.elim hrlS
          | some sL =>
              rcases sL with ⟨pL', bL', rkL⟩
              obtain ⟨rfl, rfl⟩ := hrlS
              have htag : StageTag.rowB2 rkL ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_map]
                left; left; left; left; left; left; left; left; right
                exact ⟨rkL, mem_allRKinds rkL, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowB2 rkL) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowB2 rkL) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              simpa [Nat.sub_self] using hx'
    · -- B3: right run from (w.e, 0)
      refine builds_doPair (dnp := 0) (dws := 0) hg hB3 hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ h => by cases h)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hwse, le_rfl, by omega⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowB3] })
        (fun w' => [⟨w'.s + (x.piv - w.s), x.lab⟩])
        (fun base _ => by rw [shift_descOf hwP]; rfl)
        (fun base _ => by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq, and_true]
          rw [shift_descOf hwP]
          show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (x.piv - w.s) =
            ((x.piv : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
          omega)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rlSpec with
      | some _ => exact False.elim hrlS
      | none =>
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have htag : StageTag.rowB3 rkR ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_map]
                left; left; left; left; left; left; left; right
                exact ⟨rkR, mem_allRKinds rkR, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowB3 rkR) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowB3 rkR) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              simpa [descOf_e hwse] using hx'
  · -- false, U2 i Lf (rows C0, C1, C2, C3, C4)
    rename_i i Lf
    have hiPos : w.s ≤ i ∧ i ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U2 (i - w.s) Lf := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, WSt.U2.injEq, and_true]; omega
    have hdescMk : (descOf w).mrk = false := hmk
    simp only [List.mem_append] at hwin
    rcases hwin with ((hC0 | hC12) | hC3) | hC4
    · -- C0: M -> CD i, F -> doChain
      cases Lf with
      | M =>
          dsimp only at hC0
          simp only [List.mem_singleton, Option.some.injEq] at hC0; subst hC0
          obtain ⟨ow, sw, hwB⟩ := hBw
          set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowC0] }, .CD i, false⟩
          have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowC0] }, .CD (i - w.s), false⟩ = descOf wNew := by
            have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
            have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowC0] } (.CD (i - w.s)) false =
                wNew.shift (-(w.s : ℤ)) := by
              simp only [wNew, descOf, WWord.shift, WSt.shift, WWord.mk.injEq, WSt.CD.injEq,
                and_true, true_and]
              omega
            rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
          refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
            rfl rfl rfl rfl rfl rfl rfl ?_⟩
          intro α l_tot stk ns nr cl np ws onFree x' _ hx'
          have htag : StageTag.rowC0M ∈ allStageTags d := by simp [allStageTags]
          refine mem_vals_execOneStage htag ?_
          unfold execTag
          rw [show tagNeedL (StageTag.rowC0M (d := d)) = false from rfl,
              show tagNeedR (StageTag.rowC0M (d := d)) = false from rfl]
          rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
          dsimp only
          rw [hdescMk, hdescSt]
          dsimp only
          rw [hdesc]; exact hx'
      | F =>
          dsimp only at hC0
          refine builds_doChain hg hC0 hgL hgR hw1 hwP hiPos.1 hiPos.2 hLP hRP hBL hBw hBR ?_ hwinW hwinA
          intro ct hct α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
          have htag : StageTag.rowC0F ct ∈ allStageTags d := by
            simp only [allStageTags, List.mem_append, List.mem_map]
            left; left; left; left; left; left; left; left; left; right
            exact ⟨ct, hct, rfl⟩
          refine mem_vals_execOneStage htag ?_
          unfold execTag
          rw [show tagNeedL (.rowC0F ct) = mL.isSome from hmL.symm,
              show tagNeedR (.rowC0F ct) = mR.isSome from hmR.symm, popChildren_match]
          dsimp only
          rw [hdescMk, hdescSt]
          exact hx'
    · -- C1 or C2 (only for M)
      cases Lf with
      | F => simp at hC12
      | M =>
          dsimp only at hC12
          simp only [List.mem_append] at hC12
          rcases hC12 with hC1 | hC2
          · -- C1: nonconstant position choice `(ℓ, off, ℓ')` in `[w.s, i]`
            simp only [List.mem_flatMap, List.mem_map] at hC1
            obtain ⟨ℓ, -, y, hyMem, hwinEq⟩ := hC1
            simp only [Option.some.injEq] at hwinEq; subst hwinEq
            obtain ⟨hy1, hy2⟩ := Phi.N.lemmaI_mem_sidesRange hyMem
            obtain ⟨ow, sw, hwB⟩ := hBw
            set off := y.piv - w.s
            set m := (i - w.s) + 1
            have hoff : off < m := by omega
            set idx := (off * (d - 1) + ℓ.val) * (d - 1) + y.lab.val
            have hidx_lt : idx < Dp * m + 1 := by
              have hq_lt : off * (d - 1) + ℓ.val < m * (d - 1) := by
                have h1 : (off + 1) * (d - 1) ≤ m * (d - 1) := Nat.mul_le_mul_right _ (by omega)
                have hℓlt := ℓ.isLt
                calc off * (d - 1) + ℓ.val < off * (d - 1) + (d - 1) := by omega
                  _ = (off + 1) * (d - 1) := by ring
                  _ ≤ m * (d - 1) := h1
              have h1 : idx < m * (d - 1) ^ 2 := by
                have h2 : (off * (d - 1) + ℓ.val + 1) * (d - 1) ≤ m * (d - 1) * (d - 1) :=
                  Nat.mul_le_mul_right _ hq_lt
                have hlab := y.lab.isLt
                calc idx < (off * (d - 1) + ℓ.val) * (d - 1) + (d - 1) := by omega
                  _ = (off * (d - 1) + ℓ.val + 1) * (d - 1) := by ring
                  _ ≤ m * (d - 1) * (d - 1) := h2
                  _ = m * (d - 1) ^ 2 := by ring
              have h2 : m * (d - 1) ^ 2 ≤ Dp * m := by
                rw [mul_comm Dp m]; exact Nat.mul_le_mul_left m hd1sq_le
              omega
            have hq_div : idx / (d - 1) = off * (d - 1) + ℓ.val := by
              dsimp only [idx]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt y.lab.isLt,
                Nat.zero_add]
            have hℓ'_mod : idx % (d - 1) = y.lab.val := by
              dsimp only [idx]
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.lab.isLt]
            have hoff_div : (off * (d - 1) + ℓ.val) / (d - 1) = off := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ℓ.isLt,
                Nat.zero_add]
            have hℓ_mod : (off * (d - 1) + ℓ.val) % (d - 1) = ℓ.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ℓ.isLt]
            set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowC1 ℓ off y.lab], wint := w.wint ++ [(w.s, i)] },
              .CO ⟨i, ℓ⟩ y, false⟩
            have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowC1 ℓ off y.lab], wint := (descOf w).wint ++ [(0, i - w.s)] },
                .CO ⟨i - w.s, ℓ⟩ ⟨off, y.lab⟩, false⟩ = descOf wNew := by
              have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
              have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowC1 ℓ off y.lab], wint := (descOf w).wint ++ [(0, i - w.s)] }
                  (.CO ⟨i - w.s, ℓ⟩ ⟨off, y.lab⟩) false = wNew.shift (-(w.s : ℤ)) := by
                simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, List.map_append,
                  List.map_cons, List.map_nil, WWord.mk.injEq, Rec.mk.injEq, WSt.CO.injEq,
                  Side.mk.injEq, Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq,
                  and_true, true_and]
                refine ⟨⟨by omega, by omega⟩, by omega, by dsimp only [off]; omega⟩
              rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
            refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 1) (dws := m) hwB
              rfl rfl rfl rfl rfl (by simp [wNew])
              (by simp [wNew, wintSum_append, wintSum_singleton, m]; omega) ?_⟩
            intro α l_tot stk ns nr cl np ws onFree x' _ hx'
            have htag : StageTag.rowC1 ∈ allStageTags d := by simp [allStageTags]
            refine mem_vals_execOneStage htag ?_
            unfold execTag
            rw [show tagNeedL (StageTag.rowC1 (d := d)) = false from rfl,
                show tagNeedR (StageTag.rowC1 (d := d)) = false from rfl]
            rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
            dsimp only
            rw [hdescMk, hdescSt]
            refine mem_vals_pos hidx_lt ?_
            have hℓ'eq : (⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = y.lab :=
              Fin.ext hℓ'_mod
            have hℓeq : (⟨(off * (d - 1) + ℓ.val) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ℓ :=
              Fin.ext hℓ_mod
            simpa only [hq_div, hoff_div, hℓ'eq, hℓeq, hdesc] using hx'
          · -- C2: left run from (w.s, 0)
            simp only [List.mem_flatMap] at hC2
            obtain ⟨ℓ, -, hC2w⟩ := hC2
            refine builds_doPair (dnp := 0) (dws := 0) hg hC2w hgL hgR hw1 hwP hLP hRP hBL hBw hBR
              rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun pL bL h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, hwse, by omega⟩)
              (fun _ _ h => by cases h)
              (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC2 ℓ] })
              (fun w' => [⟨w'.s + (i - w.s), ℓ⟩])
              (fun base _ => by rw [shift_descOf hwP]; rfl)
              (fun base _ => by
                simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq, and_true]
                rw [shift_descOf hwP]
                show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (i - w.s) =
                  ((i : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
                omega)
              ?_ hwinW hwinA
            intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
            cases rrSpec with
            | some _ => exact False.elim hrrS
            | none =>
                cases rlSpec with
                | none => exact False.elim hrlS
                | some sL =>
                    rcases sL with ⟨pL', bL', rkL⟩
                    obtain ⟨rfl, rfl⟩ := hrlS
                    have htag : StageTag.rowC2 ℓ rkL ∈ allStageTags d := by
                      simp only [allStageTags, List.mem_append, List.mem_flatMap, List.mem_map]
                      left; left; left; left; left; left; right
                      exact ⟨ℓ, by simp [labels], rkL, mem_allRKinds rkL, rfl⟩
                    refine mem_vals_execOneStage htag ?_
                    unfold execTag
                    rw [show tagNeedL (.rowC2 ℓ rkL) = mL.isSome from hmL.symm,
                        show tagNeedR (.rowC2 ℓ rkL) = mR.isSome from hmR.symm, popChildren_match]
                    dsimp only
                    rw [hdescMk, hdescSt]
                    simpa [Nat.sub_self] using hx'
    · -- C3: nonconstant position choice `(off, ℓ)` in `[w.s, i]` + right run from `(i, w.e - i)`
      simp only [List.mem_flatMap] at hC3
      obtain ⟨y, hyMem, hC3w⟩ := hC3
      obtain ⟨hy1, hy2⟩ := Phi.N.lemmaI_mem_sidesRange hyMem
      set off := y.piv - w.s
      set m := (i - w.s) + 1
      have hoff : off < m := by omega
      set idx := off * (d - 1) + y.lab.val
      have hidx_lt : idx < Dp * m + 1 := by
        have h1 : idx < m * (d - 1) := by
          have h1' : (off + 1) * (d - 1) ≤ m * (d - 1) := Nat.mul_le_mul_right _ (by omega)
          have hlab := y.lab.isLt
          calc off * (d - 1) + y.lab.val < off * (d - 1) + (d - 1) := by omega
            _ = (off + 1) * (d - 1) := by ring
            _ ≤ m * (d - 1) := h1'
        have h2 : m * (d - 1) ≤ Dp * m := by
          rw [mul_comm Dp m]; exact Nat.mul_le_mul_left m hd1_le
        omega
      have hdiv : idx / (d - 1) = off := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt y.lab.isLt,
          Nat.zero_add]
      have hmod : idx % (d - 1) = y.lab.val := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.lab.isLt]
      refine builds_doPair (dnp := 1) (dws := m) hg hC3w hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl (by simp)
        (by simp [wintSum_append, wintSum_singleton, m]; omega)
        (fun _ _ h => by cases h)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hiPos.1, hiPos.2, rfl⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC3 off y.lab], wint := w'.wint ++ [(w'.s, w'.s + (i - w.s))] })
        (fun w' => [⟨w'.s + off, y.lab⟩])
        (fun base _ => by
          rw [shift_descOf hwP]
          simp only [WWord.shift, recShift, List.map_append, List.map_cons, List.map_nil,
            Rec.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq,
            and_true, true_and]
          omega)
        (fun base _ => by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq, and_true]
          rw [shift_descOf hwP]
          show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (y.piv - w.s) =
            ((y.piv : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
          omega)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rlSpec with
      | some _ => exact False.elim hrlS
      | none =>
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have htag : StageTag.rowC3 rkR ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_map]
                left; left; left; left; left; right
                exact ⟨rkR, mem_allRKinds rkR, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowC3 rkR) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowC3 rkR) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              refine mem_vals_pos hidx_lt ?_
              have hℓeq : (⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = y.lab :=
                Fin.ext hmod
              have he : (descOf w).e - (i - w.s) = w.e - i := by rw [descOf_e hwse]; omega
              simpa only [hdiv, hℓeq, he] using hx'
    · -- C4: both runs `(w.s, 0)` and `(i, w.e - i)`
      refine builds_doPair (dnp := 0) (dws := 0) hg hC4 hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun pL bL h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, hwse, by omega⟩)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hiPos.1, hiPos.2, rfl⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowC4] })
        (fun _ => [])
        (fun base _ => by rw [shift_descOf hwP]; rfl)
        (fun _ _ => rfl)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rlSpec with
      | none => exact False.elim hrlS
      | some sL =>
          rcases sL with ⟨pL', bL', rkL⟩
          obtain ⟨rfl, rfl⟩ := hrlS
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have htag : StageTag.rowC4 rkL rkR ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_flatMap, List.mem_map]
                left; left; left; left; right
                exact ⟨rkL, mem_allRKinds rkL, rkR, mem_allRKinds rkR, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowC4 rkL rkR) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowC4 rkL rkR) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              have he : (descOf w).e - (i - w.s) = w.e - i := by rw [descOf_e hwse]; omega
              simpa [Nat.sub_self, he] using hx'
  · -- false, U3 x i (rows E1, E2)
    rename_i x i
    have hxiPos : w.s ≤ x.piv ∧ x.piv < i ∧ i ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U3 ⟨x.piv - w.s, x.lab⟩ (i - w.s) := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, Side.shift, WSt.U3.injEq, Side.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    have hdescMk : (descOf w).mrk = false := hmk
    simp only [List.mem_append] at hwin
    rcases hwin with hE1 | hE2
    · -- E1
      simp only [List.mem_map] at hE1
      obtain ⟨ℓ, -, hwinEq⟩ := hE1
      simp only [Option.some.injEq] at hwinEq; subst hwinEq
      obtain ⟨ow, sw, hwB⟩ := hBw
      set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowE1 ℓ] },
        .CO x ⟨i, ℓ⟩, false⟩
      have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowE1 ℓ] },
          .CO ⟨x.piv - w.s, x.lab⟩ ⟨i - w.s, ℓ⟩, false⟩ = descOf wNew := by
        have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
        have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowE1 ℓ] }
            (.CO ⟨x.piv - w.s, x.lab⟩ ⟨i - w.s, ℓ⟩) false = wNew.shift (-(w.s : ℤ)) := by
          simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, WWord.mk.injEq,
            WSt.CO.injEq, Side.mk.injEq, and_true, true_and]
          exact ⟨by omega, by omega⟩
        rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
      refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
        rfl rfl rfl rfl rfl rfl rfl ?_⟩
      intro α l_tot stk ns nr cl np ws onFree x' _ hx'
      have htag : StageTag.rowE1 ℓ ∈ allStageTags d := by
        simp only [allStageTags, List.mem_append, List.mem_map]
        left; right; exact ⟨ℓ, by simp [labels], rfl⟩
      refine mem_vals_execOneStage htag ?_
      unfold execTag
      rw [show tagNeedL (.rowE1 ℓ) = false from rfl, show tagNeedR (.rowE1 ℓ) = false from rfl]
      rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
      dsimp only
      rw [hdescMk, hdescSt]
      dsimp only
      rw [hdesc]; exact hx'
    · -- E2
      refine builds_doPair (dnp := 0) (dws := 0) hg hE2 hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ h => by cases h)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by omega, hxiPos.2.2, rfl⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowE2] })
        (fun w' => [⟨w'.s + (x.piv - w.s), x.lab⟩])
        (fun base _ => by rw [shift_descOf hwP]; rfl)
        (fun base _ => by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Side.shift, Side.mk.injEq, and_true]
          rw [shift_descOf hwP]
          show ((w.s : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat + (x.piv - w.s) =
            ((x.piv : ℤ) + ((base : ℤ) - (w.s : ℤ))).toNat
          omega)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rlSpec with
      | some _ => exact False.elim hrlS
      | none =>
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have htag : StageTag.rowE2 rkR ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_map]
                right; exact ⟨rkR, mem_allRKinds rkR, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowE2 rkR) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowE2 rkR) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              have he : (descOf w).e - (i - w.s) = w.e - i := by rw [descOf_e hwse]; omega
              simpa [he] using hx'
  · -- true, U1 x (row A)
    rename_i x
    simp only [List.mem_singleton, Option.some.injEq] at hwin; subst hwin
    have hxPos : w.s ≤ x.piv ∧ x.piv ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U1 ⟨x.piv - w.s, x.lab⟩ := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, Side.shift, WSt.U1.injEq, Side.mk.injEq, and_true]; omega
    have hdescMk : (descOf w).mrk = true := hmk
    obtain ⟨ow, sw, hwB⟩ := hBw
    set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowA] }, .CP x, true⟩
    have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowA] }, .CP ⟨x.piv - w.s, x.lab⟩, true⟩ = descOf wNew := by
      have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
      have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowA] } (.CP ⟨x.piv - w.s, x.lab⟩) true =
          wNew.shift (-(w.s : ℤ)) := by
        simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, WWord.mk.injEq,
          WSt.CP.injEq, Side.mk.injEq, and_true, true_and]
        omega
      rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
    refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
      rfl rfl rfl rfl rfl rfl rfl ?_⟩
    intro α l_tot stk ns nr cl np ws onFree x' _ hx'
    have htag : StageTag.rowA ∈ allStageTags d := by simp [allStageTags]
    refine mem_vals_execOneStage htag ?_
    unfold execTag
    rw [show tagNeedL (StageTag.rowA (d := d)) = false from rfl,
        show tagNeedR (StageTag.rowA (d := d)) = false from rfl]
    rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
    dsimp only
    rw [hdescMk, hdescSt]
    dsimp only
    rw [hdesc]; exact hx'
  · -- true, U2 i Lf (rows D1, D2)
    rename_i i Lf
    have hiPos : w.s ≤ i ∧ i ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U2 (i - w.s) Lf := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, WSt.U2.injEq, and_true]; omega
    have hdescMk : (descOf w).mrk = true := hmk
    simp only [List.mem_append] at hwin
    rcases hwin with hD1 | hD2
    · -- D1 (only M)
      cases Lf with
      | F => simp at hD1
      | M =>
          dsimp only at hD1
          simp only [List.mem_map] at hD1
          obtain ⟨ℓ, -, hwinEq⟩ := hD1
          simp only [Option.some.injEq] at hwinEq; subst hwinEq
          obtain ⟨ow, sw, hwB⟩ := hBw
          set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowD1 ℓ] },
            .CP ⟨i, ℓ⟩, true⟩
          have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowD1 ℓ] }, .CP ⟨i - w.s, ℓ⟩, true⟩ = descOf wNew := by
            have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
            have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowD1 ℓ] } (.CP ⟨i - w.s, ℓ⟩) true =
                wNew.shift (-(w.s : ℤ)) := by
              simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, WWord.mk.injEq,
                WSt.CP.injEq, Side.mk.injEq, and_true, true_and]
              omega
            rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
          refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
            rfl rfl rfl rfl rfl rfl rfl ?_⟩
          intro α l_tot stk ns nr cl np ws onFree x' _ hx'
          have htag : StageTag.rowD1 ℓ ∈ allStageTags d := by
            simp only [allStageTags, List.mem_append, List.mem_map]
            left; left; left; right; exact ⟨ℓ, by simp [labels], rfl⟩
          refine mem_vals_execOneStage htag ?_
          unfold execTag
          rw [show tagNeedL (.rowD1 ℓ) = false from rfl, show tagNeedR (.rowD1 ℓ) = false from rfl]
          rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
          dsimp only
          rw [hdescMk, hdescSt]
          dsimp only
          rw [hdesc]; exact hx'
    · -- D2
      refine builds_doPair (dnp := 0) (dws := 0) hg hD2 hgL hgR hw1 hwP hLP hRP hBL hBw hBR
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ h => by cases h)
        (fun pR bR h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hiPos.1, hiPos.2, rfl⟩)
        (fun w' => { w'.toRec with stg := w'.stg + 1, hist := w'.hist ++ [.rowD2] })
        (fun _ => [])
        (fun base _ => by rw [shift_descOf hwP]; rfl)
        (fun _ _ => rfl)
        ?_ hwinW hwinA
      intro rlSpec rrSpec hrlS hrrS α l_tot mL mR stk_rest onFree onAtt ns nr cl np ws x' hmL hmR hx'
      cases rlSpec with
      | some _ => exact False.elim hrlS
      | none =>
          cases rrSpec with
          | none => exact False.elim hrrS
          | some sR =>
              rcases sR with ⟨pR', bR', rkR⟩
              obtain ⟨rfl, rfl⟩ := hrrS
              have htag : StageTag.rowD2 rkR ∈ allStageTags d := by
                simp only [allStageTags, List.mem_append, List.mem_map]
                left; left; right; exact ⟨rkR, mem_allRKinds rkR, rfl⟩
              refine mem_vals_execOneStage htag ?_
              unfold execTag
              rw [show tagNeedL (.rowD2 rkR) = mL.isSome from hmL.symm,
                  show tagNeedR (.rowD2 rkR) = mR.isSome from hmR.symm, popChildren_match]
              dsimp only
              rw [hdescMk, hdescSt]
              have he : (descOf w).e - (i - w.s) = w.e - i := by rw [descOf_e hwse]; omega
              simpa [he] using hx'
  · -- true, U3 x i (row A)
    rename_i x i
    simp only [List.mem_singleton, Option.some.injEq] at hwin; subst hwin
    have hxiPos : w.s ≤ x.piv ∧ x.piv < i ∧ i ≤ w.e := by
      unfold WWord.StPos at hwStPos; rw [hst] at hwStPos; exact hwStPos
    have hdescSt : (descOf w).st = .U3 ⟨x.piv - w.s, x.lab⟩ (i - w.s) := by
      show w.st.shift (-(w.s : ℤ)) = _; rw [hst]
      simp only [WSt.shift, Side.shift, WSt.U3.injEq, Side.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    have hdescMk : (descOf w).mrk = true := hmk
    obtain ⟨ow, sw, hwB⟩ := hBw
    set wNew : WWord d := ⟨{ w.toRec with stg := w.stg + 1, hist := w.hist ++ [.rowA] }, .CP x, true⟩
    have hdesc : descOf ⟨{ (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowA] }, .CP ⟨x.piv - w.s, x.lab⟩, true⟩ = descOf wNew := by
      have hwNewP := hwinW wNew (Phi.N.lemmaN_mem_words.mpr (by simp))
      have h1 : WWord.mk { (descOf w).toRec with stg := (descOf w).stg + 1, hist := (descOf w).hist ++ [.rowA] } (.CP ⟨x.piv - w.s, x.lab⟩) true =
          wNew.shift (-(w.s : ℤ)) := by
        simp only [wNew, descOf, WWord.shift, WSt.shift, Side.shift, WWord.mk.injEq,
          WSt.CP.injEq, Side.mk.injEq, and_true, true_and]
        omega
      rw [h1, descOf_shift hwNewP _ (by show 0 ≤ (w.s : ℤ) + -(w.s : ℤ); omega)]
    refine itemBuilds_fin hBL hBR ⟨ow, sw ++ [false], buildsW_step1 (dnp := 0) (dws := 0) hwB
      rfl rfl rfl rfl rfl rfl rfl ?_⟩
    intro α l_tot stk ns nr cl np ws onFree x' _ hx'
    have htag : StageTag.rowA ∈ allStageTags d := by simp [allStageTags]
    refine mem_vals_execOneStage htag ?_
    unfold execTag
    rw [show tagNeedL (StageTag.rowA (d := d)) = false from rfl,
        show tagNeedR (StageTag.rowA (d := d)) = false from rfl]
    rw [show popChildren false false (descOf w :: stk) = some (none, none, descOf w, stk) from rfl]
    dsimp only
    rw [hdescMk, hdescSt]
    dsimp only
    rw [hdesc]; exact hx'

/-- Inductive invariant over `Reach`: every item in every reachable configuration has a stack-machine
derivation. -/
private theorem builds_reach {d g c₁ Dp : ℕ} {hd : 2 ≤ d} (hg : 2 ≤ g)
    (hDp : max d ((d - 1) ^ 2) ≤ Dp) {c c' : List (Item d)}
    (hc : InitOK g c₁ c) (hr : Reach g c c') :
    ∀ it ∈ c', ItemBuilds g c₁ Dp hd it := by
  induction hr with
  | refl =>
      intro it hit
      have hI := hc.2.2.2 it hit
      cases it with
      | ob a b att =>
          obtain ⟨-, rfl⟩ := hI
          intro r hr; cases hr
      | wd w =>
          have hI' := hI
          obtain ⟨hN, hse, hosp, hdeg, hc1, hl, -, -, hstg, hrn, -, hwint, -⟩ := hI'
          refine ⟨[origShape w], [true], ?_, by simp [hN], by simp [hN, hstg], ?_⟩
          · refine ⟨by simp [origShape], fun x hx => ?_⟩
            simp only [List.mem_singleton] at hx; subst hx
            refine ⟨hdeg, ?_⟩
            show w.e - w.s + 1 ≤ c₁ * w.deg; omega
          · intro α l_tot origs' stk ns nr cl np ws cont x _ hx
            simp only [List.cons_append, List.nil_append, execSteps, mkOrig_origShape hI]
            simpa [hstg, hrn, hl, hwint, wintSum] using hx
  | @tail c₁' c₂' hr' hs ih =>
      obtain ⟨pre, L, w, R, suf, win, hfocus, hst, rfl⟩ := Phi.N.lemmaI_step_shape hs
      obtain ⟨hcEq, -, -⟩ := Phi.N.lemmaI_focus_spec hfocus
      have hInv1 := lemmaI hc hg hr'
      have hWI1 := Phi.N.lemmaN_reach (fun hc hg hr => lemmaI hc hg hr) hc hg hr'
      have hr2 : Reach g c (pre ++ win ++ suf) := Reach.tail hr' hs
      have hInv2 := lemmaI hc hg hr2
      have hWI2 := Phi.N.lemmaN_reach (fun hc hg hr => lemmaI hc hg hr) hc hg hr2
      have hAtt2 := N.lemmaN_att_reach hc hg hr2
      have hgap3 : GapRule g (L :: Item.wd w :: R :: suf) := by
        have := hInv1.gap; rw [hcEq] at this; exact gapRule_append this
      have hgL : L.hi + g < w.s := hgap3.1
      have hgR : w.e + g < R.lo := hgap3.2.1
      have hmem1 : ∀ it, it ∈ pre ∨ it = L ∨ it = .wd w ∨ it = R ∨ it ∈ suf → it ∈ c₁' := by
        intro it hit; rw [hcEq]
        rcases hit with h | rfl | rfl | rfl | h <;> simp [*]
      have hwm : w ∈ words c₁' := Phi.N.lemmaN_mem_words.mpr (hmem1 _ (Or.inr (Or.inr (Or.inl rfl))))
      have hw1 : 1 ≤ w.s := (hInv1.pos w hwm).1
      have hwP : WordPosOK w := wordPosOK_of_inv_wi hInv1 hWI1 hwm
      have hLP : ∀ wL, L = .wd wL → WordPosOK wL := fun wL hEq =>
        wordPosOK_of_inv_wi hInv1 hWI1
          (Phi.N.lemmaN_mem_words.mpr (hmem1 _ (Or.inr (Or.inl hEq.symm))))
      have hRP : ∀ wR, R = .wd wR → WordPosOK wR := fun wR hEq =>
        wordPosOK_of_inv_wi hInv1 hWI1
          (Phi.N.lemmaN_mem_words.mpr (hmem1 _ (Or.inr (Or.inr (Or.inr (Or.inl hEq.symm))))))
      have hwinW : ∀ x ∈ words win, WordPosOK x := fun x hx =>
        wordPosOK_of_inv_wi hInv2 hWI2
          (Phi.N.lemmaN_mem_words.mpr (by
            have := Phi.N.lemmaN_mem_words.mp hx; simp [this]))
      have hwinA : ∀ q ∈ attached win, Phi.N.lemmaN_IntOK q q.s q.e := by
        intro q hq
        unfold attached at hq
        obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
        cases it with
        | wd _ => simp at hqit
        | ob a b att => exact hAtt2 (.ob a b att) (by simp [hit]) q hqit
      have hWinB := builds_stage hg hDp hgL hgR hw1 hwP hLP hRP
        (ih L (hmem1 _ (Or.inr (Or.inl rfl))))
        (ih (.wd w) (hmem1 _ (Or.inr (Or.inr (Or.inl rfl)))))
        (ih R (hmem1 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        hst hwinW hwinA
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | hit
      · exact ih it (hmem1 _ (Or.inl hit))
      · exact hWinB it hit
      · exact ih it (hmem1 _ (Or.inr (Or.inr (Or.inr (Or.inr hit)))))

/-! ## 7. Leaf continuations and final assembly -/

private def leafFreeCont {d : ℕ} (C0 k l : ℕ) (remO : List (OrigShape d))
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) : LTree (WWord d) :=
  match remO, stk with
  | [], [w] =>
      if cl = l ∧ ns ≤ 2 * k ∧ nr ≤ 2 * ns ∧ np ≤ k ∧ ws ≤ C0 * k + l then .leaf w else .dead
  | _, _ => .dead

private def leafAttCont {d : ℕ} (C0 k l : ℕ) (r : Rec d)
    (ns nr cl np ws : ℕ) : LTree (Rec d) :=
  if cl = l ∧ ns ≤ 2 * k ∧ nr ≤ 2 * ns ∧ np ≤ k ∧ ws ≤ C0 * k + l then .leaf r else .dead

private theorem leafFreeCont_stageOK {d : ℕ} (A C0 k l : ℕ) (remO : List (OrigShape d))
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    StageOK A (leafFreeCont C0 k l remO stk ns nr cl np ws).toDTree := by
  unfold leafFreeCont
  cases remO with
  | cons _ _ => exact stageOK_dead
  | nil =>
      cases stk with
      | nil => exact stageOK_dead
      | cons w rest =>
          cases rest with
          | cons _ _ => exact stageOK_dead
          | nil =>
              split_ifs
              · trivial
              · exact stageOK_dead

private theorem leafFreeCont_leavesOK {d : ℕ} (Dp C0 k l : ℕ) (remO : List (OrigShape d))
    (stk : List (WWord d)) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws (leafFreeCont C0 k l remO stk ns nr cl np ws).toDTree := by
  unfold leafFreeCont
  cases remO with
  | cons _ _ => exact leavesOK_dead
  | nil =>
      cases stk with
      | nil => exact leavesOK_dead
      | cons w rest =>
          cases rest with
          | cons _ _ => exact leavesOK_dead
          | nil =>
              split_ifs with h
              · exact leavesOK_leaf h.2.1 h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2
              · exact leavesOK_dead

private theorem leafAttCont_stageOK {d : ℕ} (A C0 k l : ℕ) (r : Rec d) (ns nr cl np ws : ℕ) :
    StageOK A (leafAttCont C0 k l r ns nr cl np ws).toDTree := by
  unfold leafAttCont
  split_ifs
  · trivial
  · exact stageOK_dead

private theorem leafAttCont_leavesOK {d : ℕ} (Dp C0 k l : ℕ) (r : Rec d) (ns nr cl np ws : ℕ) :
    LeavesOK Dp C0 k l ns nr cl np ws (leafAttCont C0 k l r ns nr cl np ws).toDTree := by
  unfold leafAttCont
  split_ifs with h
  · exact leavesOK_leaf h.2.1 h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2
  · exact leavesOK_dead

end W3Tree

open CritFPTAS.SC.Phi in
/-- **W3-TREE** (`SCWordsNodes.lean:146`, `proof/words.md:132–134`). -/
theorem w3_tree_proof {d g c₁ : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g) :
    ∃ Cv A Dp : ℕ, 1 ≤ Cv ∧ 1 ≤ A ∧ 1 ≤ Dp ∧ ∀ k l : ℕ,
      (∃ t : DTree, StageOK A t ∧ PathHyps Dp Cv (c₁ + 2 * g + 4) k l t ∧
        (descSet (d := d) g c₁ k l).Finite ∧ (descSet (d := d) g c₁ k l).ncard ≤ count Dp t l) ∧
      (∃ t : DTree, StageOK A t ∧ PathHyps Dp Cv (c₁ + 2 * g + 4) k l t ∧
        (attSet (d := d) g c₁ k l).Finite ∧ (attSet (d := d) g c₁ k l).ncard ≤ count Dp t l) := by
  obtain ⟨Cs, hCs, hOrig⟩ := orig_shape_count_proof d c₁
  set Cv := 16 * Cs
  set A := (allStageTags d).length
  set Dp := max d ((d - 1) ^ 2)
  have hCv : 1 ≤ Cv := by omega
  have hA : 1 ≤ A := allStageTags_pos d
  have hDp1 : 1 ≤ Dp := le_trans (by omega) (le_max_left d _)
  refine ⟨Cv, A, Dp, hCv, hA, hDp1, fun k l => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- k = 0: both description sets are empty because every component has degree ≥ 1
    have hD0 : descSet (d := d) g c₁ 0 l = ∅ := by
      ext D; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, f, w, hc, hf, hw, hdeg, -, -⟩
      obtain ⟨-, -, hN1, hNdeg, -⟩ := (lemmaC hc hg hf).1 w hw
      omega
    have hA0 : attSet (d := d) g c₁ 0 l = ∅ := by
      ext D; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, f, r, hc, hf, hr, hdeg, -, -⟩
      obtain ⟨-, -, hN1, hNdeg, -⟩ := (lemmaC hc hg hf).2 r hr
      omega
    refine ⟨⟨(LTree.dead (α := WWord d)).toDTree, stageOK_dead,
      fun p hp => by simp [atLen, LTree.toDTree, leaves] at hp,
      by rw [hD0]; exact Set.finite_empty, by rw [hD0]; simp⟩,
      ⟨(LTree.dead (α := Rec d)).toDTree, stageOK_dead,
      fun p hp => by simp [atLen, LTree.toDTree, leaves] at hp,
      by rw [hA0]; exact Set.finite_empty, by rw [hA0]; simp⟩⟩
  · -- k ≥ 1: build the universal postorder stack-machine trees
    classical
    obtain ⟨hOfin, hOcard⟩ := hOrig k
    let origList : List (List (OrigShape d)) := hOfin.toFinset.toList
    have horig_mem : ∀ o ∈ origShapes d c₁ k, o ∈ origList := fun o ho =>
      Finset.mem_toList.mpr (hOfin.mem_toFinset.mpr ho)
    have horig_len : origList.length ≤ Cs ^ k := by
      have h1 : origList.length = hOfin.toFinset.card := Finset.length_toList _
      have h2 : (origShapes d c₁ k).ncard = hOfin.toFinset.card := by
        rw [← Set.ncard_coe_finset hOfin.toFinset]
        congr 1; ext x; simp
      omega
    let pairs : List (List (OrigShape d) × List Bool) :=
      origList.flatMap fun o => (schedList (3 * k)).map fun s => (o, s)
    have hpairs_len : pairs.length ≤ Cv ^ k := by
      have h1 : pairs.length = origList.length * (schedList (3 * k)).length :=
        length_flatMap_pair origList (schedList (3 * k))
      have h2 : (schedList (3 * k)).length ≤ 16 ^ k :=
        le_trans (Nat.le_of_lt (schedList_length (3 * k))) (two_pow_three_mul_add_one_le hk)
      rw [h1, show Cv ^ k = 16 ^ k * Cs ^ k from by rw [show Cv = 16 * Cs from rfl, mul_pow]]
      rw [mul_comm (16 ^ k)]
      exact Nat.mul_le_mul horig_len h2
    have hpairs_mem : ∀ o s, o ∈ origShapes d c₁ k → s.length ≤ 3 * k → (o, s) ∈ pairs := by
      intro o s ho hs
      simp only [pairs, List.mem_flatMap, List.mem_map]
      exact ⟨o, horig_mem o ho, s, mem_schedList hs, rfl⟩
    set C0 := c₁ + 2 * g + 4
    -- 1. Free-word tree
    let Tfree : LTree (WWord d) :=
      .orig pairs.length fun i =>
        match pairs[i]? with
        | none => .dead
        | some (o, s) => execSteps hd g l (leafFreeCont C0 k l) o s [] 0 0 0 0 0
    have hTfree_st : StageOK A Tfree.toDTree := by
      dsimp only [Tfree, LTree.toDTree, StageOK]
      intro i
      cases pairs[i]? with
      | none => exact stageOK_dead
      | some p => exact execSteps_stageOK hd (leafFreeCont_stageOK A C0 k l) p.1 p.2 [] 0 0 0 0 0
    have hTfree_ph : PathHyps Dp Cv C0 k l Tfree.toDTree ∧
        ∀ p ∈ leaves Dp Tfree.toDTree, p.len = l := by
      dsimp only [Tfree]
      refine pathHyps_of_orig hpairs_len fun i _ => ?_
      cases pairs[i]? with
      | none => exact leavesOK_dead
      | some p => exact execSteps_leavesOK hd (leafFreeCont_leavesOK Dp C0 k l) p.1 p.2 [] 0 0 0 0 0
    have hTfree_sub : ∀ D ∈ descSet (d := d) g c₁ k l, D ∈ Tfree.vals Dp := by
      rintro D ⟨c, f, w, hc, hf, hw, hdeg, hl, rfl⟩
      have hr : Reach g c f := reach_exec _ c f Reach.refl hf
      have hB := builds_reach (Dp := Dp) (hd := hd) hg le_rfl hc hr (.wd w)
        (Phi.N.lemmaN_mem_words.mp hw)
      obtain ⟨ow, sw, hoM, hNw, hsw, hrunw⟩ := hB
      obtain ⟨hst, hrn, hnp, hws0⟩ := w3_pos hc hg hf w hw
      obtain ⟨-, -, -, hNdeg, -⟩ := (lemmaC hc hg hf).1 w hw
      have hws : wintSum w.wint ≤ C0 * k + l := by
        have e : C0 * k = (c₁ + g + 4) * k + g * k := by show (c₁ + 2 * g + 4) * k = _; ring
        rw [hdeg, hl] at hws0
        show (w.wint.map fun I => I.2 + 1 - I.1).sum ≤ C0 * k + l
        omega
      have hmemP : (ow, sw) ∈ pairs := hpairs_mem ow sw (hdeg ▸ hoM) (by omega)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmemP
      obtain ⟨hilt, -⟩ := List.getElem?_eq_some_iff.mp hi
      dsimp only [Tfree]
      refine mem_vals_orig hilt ?_
      rw [hi]
      rw [← List.append_nil ow]
      refine hrunw l [] [] 0 0 0 0 0 (leafFreeCont C0 k l) (descOf w) (by omega) ?_
      simp only [leafFreeCont, Nat.zero_add, hl, hdeg] at hst hrn hnp ⊢
      rw [if_pos ⟨trivial, hst, hrn, hnp, hws⟩]
      simp [LTree.vals]
    have hFreeCard := ncard_le_count_of_subset_vals Dp l Tfree hTfree_ph.2 hTfree_sub
    -- 2. Attached-piece tree
    let Tatt : LTree (Rec d) :=
      .orig pairs.length fun i =>
        match pairs[i]? with
        | none => .dead
        | some (o, s) => execAtt hd g l (leafAttCont C0 k l) o s
    have hTatt_st : StageOK A Tatt.toDTree := by
      dsimp only [Tatt, LTree.toDTree, StageOK]
      intro i
      cases pairs[i]? with
      | none => exact stageOK_dead
      | some p => exact execAtt_stageOK hd (leafAttCont_stageOK A C0 k l) p.1 p.2
    have hTatt_ph : PathHyps Dp Cv C0 k l Tatt.toDTree ∧
        ∀ p ∈ leaves Dp Tatt.toDTree, p.len = l := by
      dsimp only [Tatt]
      refine pathHyps_of_orig hpairs_len fun i _ => ?_
      cases pairs[i]? with
      | none => exact leavesOK_dead
      | some p => exact execAtt_leavesOK hd (leafAttCont_leavesOK Dp C0 k l) p.1 p.2
    have hTatt_sub : ∀ D ∈ attSet (d := d) g c₁ k l, D ∈ Tatt.vals Dp := by
      rintro D ⟨c, f, r, hc, hf, hr_att, hdeg, hl, rfl⟩
      have hreach : Reach g c f := reach_exec _ c f Reach.refl hf
      have hB : ∃ oa sa, BuildsA g c₁ Dp hd r oa sa := by
        unfold attached at hr_att
        obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr_att
        cases it with
        | wd _ => simp at hrit
        | ob a b att => exact builds_reach (Dp := Dp) (hd := hd) hg le_rfl hc hreach (.ob a b att) hit r hrit
      obtain ⟨oa, sa, hoM, hNa, hsa, hruna⟩ := hB
      obtain ⟨ht1, ht2, -⟩ := (lemmaT_word hc hg hf).2 r hr_att
      obtain ⟨-, -, -, hNdeg, -⟩ := (lemmaC hc hg hf).2 r hr_att
      obtain ⟨hpw, hin, hlen⟩ := lemmaN_att_proof hc hg hf r hr_att
      have hsp := span_att hc hg hf r hr_att
      have hws : wintSum r.wint ≤ C0 * k + l := by
        have h1 := sum_len_le_of_disjoint r.wint r.s r.e hpw hin
        have h2 : r.span = r.e + 1 - r.s := rfl
        rw [hdeg, hl] at hsp
        show (r.wint.map fun I => I.2 + 1 - I.1).sum ≤ (c₁ + 2 * g + 4) * k + l
        omega
      have hmemP : (oa, sa) ∈ pairs := hpairs_mem oa sa (hdeg ▸ hoM) (by omega)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmemP
      obtain ⟨hilt, -⟩ := List.getElem?_eq_some_iff.mp hi
      dsimp only [Tatt]
      refine mem_vals_orig hilt ?_
      rw [hi]
      refine hruna l (leafAttCont C0 k l) (attDescOf r) (by omega) ?_
      simp only [leafAttCont]
      rw [if_pos ⟨hl, by omega, ht2, by omega, hws⟩]
      simp [LTree.vals]
    have hAttCard := ncard_le_count_of_subset_vals Dp l Tatt hTatt_ph.2 hTatt_sub
    exact ⟨⟨Tfree.toDTree, hTfree_st, hTfree_ph.1, hFreeCard.1, hFreeCard.2⟩,
      ⟨Tatt.toDTree, hTatt_st, hTatt_ph.1, hAttCard.1, hAttCard.2⟩⟩

end CritFPTAS.SC.Words
