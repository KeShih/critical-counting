import CritFPTAS.CA1V2_P25_alt_agy_ConfigsInv

/-!
# CA-1 v2, P25 (altAgy). Configuration count at a fixed source

Proves `P25.SourceCount.Configurations p x hd Q ε h` (for `1 ≤ p.R`) using
the structural invariants from `CA1V2_P25_alt_agy_ConfigsInv`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Cut P3.Barrier
open P25.SourceCount

open private P4.Has P4.loc P4.region P4.Account P4.Account.cover P4.Account.inside
  P4.accounts P4.Slices P4.Slices.cover P4.Slices.sep P4.Slices.ord P4.grouped_slices
  P4.piece_degree P4.decorate_data P4.from_block P4.has_loc P4.piece_bounds P4.piece_gap
  P4.Apart P4.contains_of_cover P4.apart_spans P4.cover_spans from CritFPTAS.CA1V2_P4
open private P5.Shape P5.Shape.first P5.Shape.last P5.shape_of_frame from CritFPTAS.CA1V2_P5
open private SourceCount.work_done SourceCount.all_starts SourceCount.fixed
  SourceCount.prod_at SourceCount.required_at from CritFPTAS.CA1V2_P25_Sources
open private Budget.base Budget.base_one Budget.eighteen Budget.fees from CritFPTAS.CA1V2_P25_Budget

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Configs

/-! ## 4. Attachment coverage in `a.walls` and localization to `places` -/

section WallCover
open SC.Phi.N.lemmaB_inj_aux
variable {d m t g : ℕ}

private def AttCovered (a : Replay d t) : Prop :=
  ∀ lo hi att, Item.ob lo hi att ∈ a.work → ∀ r ∈ att,
    ∀ j ∈ Icc r.s r.e, ∃ z ∈ a.walls, j ∈ Icc z.1 z.2

private theorem attNew_covered {L R : Item d} {r : SC.Phi.Rec d} {jL jR : Bool}
    {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hres : attNew L r R jL jR = some (.ob lo hi att)) :
    ∀ u ∈ att,
      (∃ a b attL, jL = true ∧ L = .ob a b attL ∧ u ∈ attL) ∨
      (∃ a' b' attR, jR = true ∧ R = .ob a' b' attR ∧ u ∈ attR) ∨
      ((if jL && isOb L then L.hi else lo) ≤ u.s ∧
       u.e ≤ (if jR && isOb R then R.lo else hi)) := by
  cases jL <;> cases L <;> cases jR <;> cases R <;>
    simp only [attNew, Option.some.injEq, Item.ob.injEq, reduceCtorEq] at hres
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := hres
    intro u hu
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      isOb, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and,
      ite_true, ite_false, Item.lo, Item.hi] at hu ⊢
  · rcases hu with rfl | hu
    · exact Or.inr (Or.inr ⟨le_rfl, Nat.sub_le _ _⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, trivial, rfl, hu⟩)
  · rcases hu with rfl | hu
    · exact Or.inr (Or.inr ⟨le_rfl, Nat.sub_le _ _⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, trivial, rfl, hu⟩)
  · rcases hu with hu | rfl
    · exact Or.inl ⟨_, _, _, trivial, rfl, hu⟩
    · exact Or.inr (Or.inr ⟨Nat.le_succ _, le_rfl⟩)
  · rcases hu with hu | rfl
    · exact Or.inl ⟨_, _, _, trivial, rfl, hu⟩
    · exact Or.inr (Or.inr ⟨Nat.le_succ _, le_rfl⟩)
  · rcases hu with (hu | rfl) | hu
    · exact Or.inl ⟨_, _, _, trivial, rfl, hu⟩
    · exact Or.inr (Or.inr ⟨Nat.le_succ _, Nat.sub_le _ _⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, trivial, rfl, hu⟩)
  · rcases hu with hu | rfl
    · exact Or.inl ⟨_, _, _, trivial, rfl, hu⟩
    · exact Or.inr (Or.inr ⟨Nat.le_succ _, le_rfl⟩)
  · rcases hu with rfl | hu
    · exact Or.inr (Or.inr ⟨le_rfl, Nat.sub_le _ _⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, trivial, rfl, hu⟩)

private theorem nw_att_covered {b c : Item d} {v : WWord d} {es : List (Ev d)}
    {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hy : nw g b v c es = some (.ob lo hi att)) :
    ∀ u ∈ att,
      (∃ a₁ b₁ attL, b = .ob a₁ b₁ attL ∧ u ∈ attL) ∨
      (∃ a₂ b₂ attR, c = .ob a₂ b₂ attR ∧ u ∈ attR) ∨
      ((if jLE es && isOb b then b.hi else lo) ≤ u.s ∧
       u.e ≤ (if jRE es && isOb c then c.lo else hi)) := by
  obtain ⟨B, hB, ho⟩ := Option.bind_eq_some_iff.mp hy
  have hcl : ∀ {a : SC.Phi.Rec d} {mk : Bool} {xs : List (Side d)} {l r : Bool},
      clNew b a mk xs l r c = some (.ob lo hi att) →
      jLE es = l → jRE es = r →
      ∀ u ∈ att,
        (∃ a₁ b₁ attL, b = .ob a₁ b₁ attL ∧ u ∈ attL) ∨
        (∃ a₂ b₂ attR, c = .ob a₂ b₂ attR ∧ u ∈ attR) ∨
        ((if jLE es && isOb b then b.hi else lo) ≤ u.s ∧
         u.e ≤ (if jRE es && isOb c then c.lo else hi)) := by
    intro a mk xs l r hcl hl hr
    unfold clNew at hcl
    split at hcl
    · cases hcl
    dsimp only at hcl
    split at hcl
    · rw [hl, hr]
      intro u hu
      rcases attNew_covered hcl u hu with ⟨a₁, b₁, attL, -, hb, hu⟩ | ⟨a₂, b₂, attR, -, hc, hu⟩ | h
      · exact Or.inl ⟨a₁, b₁, attL, hb, hu⟩
      · exact Or.inr (Or.inl ⟨a₂, b₂, attR, hc, hu⟩)
      · exact Or.inr (Or.inr h)
    · obtain ⟨st, -, heq⟩ := Option.map_eq_some_iff.mp hcl
      cases heq
  cases B with
  | fin ev wi st mk =>
    simp only [nwBr, Option.some.injEq, reduceCtorEq] at ho
  | pair ev wi xs ls rs tail =>
    obtain ⟨he, hcl⟩ := brOf_spec hB
    simp only [brPre] at hcl
    rw [he, brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    unfold nwPair at ho
    have hpair : ∀ (o o' : ROut d),
        pairNew b v c (evR v ev wi) xs o o' = some (.ob lo hi att) →
        jLE tail = isExh o → jRE tail = isExh o' →
        ∀ u ∈ att,
          (∃ a₁ b₁ attL, b = .ob a₁ b₁ attL ∧ u ∈ attL) ∨
          (∃ a₂ b₂ attR, c = .ob a₂ b₂ attR ∧ u ∈ attR) ∨
          ((if jLE tail && isOb b then b.hi else lo) ≤ u.s ∧
           u.e ≤ (if jRE tail && isOb c then c.lo else hi)) := by
      intro o o' hp hl hr
      simp only [pairNew, applyRun_j] at hp
      have hcl' : clNew b (applyRun .R (applyRun .L (evR v ev wi) xs o).1
          (applyRun .L (evR v ev wi) xs o).2.1 o').1 v.mrk
          (applyRun .R (applyRun .L (evR v ev wi) xs o).1
          (applyRun .L (evR v ev wi) xs o).2.1 o').2.1 (isExh o) (isExh o') c =
          some (.ob lo hi att) := hp
      unfold clNew at hcl'
      split at hcl'
      · cases hcl'
      dsimp only at hcl'
      split at hcl'
      · rw [hl, hr]
        intro u hu
        rcases attNew_covered hcl' u hu with ⟨a₁, b₁, attL, -, hb, hu⟩ | ⟨a₂, b₂, attR, -, hc, hu⟩ | h
        · exact Or.inl ⟨a₁, b₁, attL, hb, hu⟩
        · exact Or.inr (Or.inl ⟨a₂, b₂, attR, hc, hu⟩)
        · exact Or.inr (Or.inr h)
      · obtain ⟨st, -, heq⟩ := Option.map_eq_some_iff.mp hcl'
        cases heq
    split at ho
    · exact hpair .none .none ho rfl rfl
    · obtain ⟨o, hoo, h⟩ := Option.bind_eq_some_iff.mp ho
      exact hpair o .none h (by simp [jLE, (decRun_L hoo).1]) (by simp [jRE, (decRun_L hoo).2, isExh])
    · obtain ⟨o, hoo, h⟩ := Option.bind_eq_some_iff.mp ho
      exact hpair .none o h (by simp [jLE, (decRun_R hoo).2, isExh]) (by simp [jRE, (decRun_R hoo).1])
    · obtain ⟨o, hoo, h⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨o', hoo', h⟩ := Option.bind_eq_some_iff.mp h
      exact hpair o o' h (by simp [jLE, (decRun_L hoo).1, (decRun_R hoo').2])
        (by simp [jRE, (decRun_L hoo).2, (decRun_R hoo').1])
    · cases ho
  | tp ev =>
    obtain ⟨he, hcl⟩ := brOf_spec hB
    simp only [brPre] at hcl
    rw [he, brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases c with
      | wd x =>
        unfold tpNew at ho
        cases hx : x.st <;> simp [hx] at ho
      | ob a₂ b₂ attR =>
        simp only [tpNew, Option.some.injEq, Item.ob.injEq] at ho
        obtain ⟨rfl, rfl, rfl⟩ := ho
        intro u hu
        simp only [List.mem_cons, jLE, jRE, isJL, isJR, isOb, Bool.false_and, Bool.true_and,
          ite_false, ite_true, Item.lo] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inr (Or.inr ⟨le_rfl, Nat.sub_le _ _⟩)
        · exact Or.inr (Or.inl ⟨a₂, b₂, attR, rfl, hu⟩)
    · cases ho
  | tm ev i =>
    obtain ⟨he, hcl⟩ := brOf_spec hB
    simp only [brPre] at hcl
    rw [he, brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases b with
      | wd x =>
        simp only [tmNew] at ho
        split at ho <;> simp at ho
      | ob a₁ b₁ attL =>
        simp only [tmNew, Option.some.injEq, Item.ob.injEq] at ho
        obtain ⟨rfl, rfl, rfl⟩ := ho
        intro u hu
        simp only [List.mem_append, List.mem_singleton, jLE, jRE, isJL, isJR, isOb,
          Bool.false_and, Bool.true_and, ite_false, ite_true, Item.hi] at hu ⊢
        rcases hu with hu | rfl
        · exact Or.inl ⟨a₁, b₁, attL, rfl, hu⟩
        · exact Or.inr (Or.inr ⟨Nat.le_succ _, le_rfl⟩)
    · cases ho

private theorem layer_att_covered {L : Plan d} {p : Par} {x : Instc d} {v : Word d x.t}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ layer L p x v n) : AttCovered a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
    intro lo hi att hmem r hr'
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
    unfold D2.item at hz
    split at hz
    · cases hz
    · cases hz; simp at hr'
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a', ha', hred⟩ := List.mem_flatMap.mp ha
    unfold reduce at hred
    split at hred
    · obtain ⟨⟨b, idx⟩, hidx, rfl⟩ := List.mem_map.mp hred
      have hm : b ∈ moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hidx)
      let l : D3.Layer d := ⟨a'.work, fun _ _ => 0, []⟩
      obtain ⟨hf, -, hy⟩ := Coordinates.move_focus (l := l) hm
      have he : a'.work = b.pre ++ b.left :: .wd b.word :: b.right :: b.post := (focus_spec hf).1
      have hinv := (layer_valid p x L v hr hg ha').1
      have ha_mem : D3.advance L.block.g (permanents x.P v) a' b idx ∈ layer L p x v (n + 1) := by
        rw [layer_succ]
        refine List.mem_flatMap.mpr ⟨a', ha', ?_⟩
        unfold reduce
        rw [if_pos (by assumption)]
        exact List.mem_map.mpr ⟨(b, idx), hidx, rfl⟩
      have hinv' := (layer_valid p x L v hr hg ha_mem).1
      have ht' : ∀ y ∈ b.work, y.hi ≤ x.t := by
        obtain ⟨z, hz, -, hze⟩ := (layer_protected p x L v hr hg ha_mem).last
        obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz
        have hp : b.work.Pairwise (fun a b => a.hi + L.block.g < b.lo) := all_gaps hinv'.gap hinv'.lohi
        change b.work = lst ++ [z] at hlst
        have hzl := hinv'.lohi z (by change z ∈ b.work; rw [hlst]; simp)
        intro y hy
        rw [hlst] at hy hp
        rcases List.mem_append.mp hy with hy | hy
        · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
          omega
        · rw [List.mem_singleton.mp hy, hze]
      have hht : ∀ y ∈ a'.work, y.hi ≤ x.t := by
        obtain ⟨z₀, hz₀, -, hze₀⟩ := (layer_protected p x L v hr hg ha').last
        obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz₀
        have hp := all_gaps hinv.gap hinv.lohi
        have hzl := hinv.lohi z₀ (by rw [hlst]; simp)
        intro y hy
        rw [hlst] at hy hp
        rcases List.mem_append.mp hy with hy | hy
        · have := (List.pairwise_append.mp hp).2.2 y hy z₀ List.mem_cons_self
          omega
        · rw [List.mem_singleton.mp hy, hze₀]
      have hold_walls : ∀ z ∈ a'.walls, ∀ j ∈ Icc z.1 z.2,
          ∃ z' ∈ b.walls L.block.g x.t a'.walls, j ∈ Icc z'.1 z'.2 := by
        intro z hz j hj
        unfold Move.walls
        split
        · have hz_le : j ≤ x.t := by
            have hacc := P4.accounts hd p x L v hr hg ha'
            obtain ⟨y, hy, hyh⟩ := P4.Account.inside hacc j ⟨z, hz, hj⟩
            cases y with
            | wd _ => exact False.elim hyh
            | ob _ b' _ => exact hyh.2.trans (hht _ hy)
          exact P4.cover_spans L.block.g
            (mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz), hj⟩) hz_le
        · exact ⟨z, hz, hj⟩
      intro lo hi att hmem r hr' j hj
      change Item.ob lo hi att ∈ b.work at hmem
      unfold Move.work at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with (hmem | hmem) | hmem
      · obtain ⟨z, hz, hzj⟩ := ih ha' lo hi att (by rw [he]; simp [hmem]) r hr' j hj
        exact hold_walls z hz j hzj
      · unfold wrap at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (hmem | hres) | hmem
        · split at hmem
          · simp at hmem
          · rw [List.mem_singleton] at hmem
            obtain ⟨z, hz, hzj⟩ := ih ha' lo hi att (by rw [he, ← hmem]; simp) r hr' j hj
            exact hold_walls z hz j hzj
        · have hres' : b.result = Item.ob lo hi att := hres.symm
          rw [hres'] at hy
          have hcov := nw_att_covered hy r hr'
          rcases hcov with ⟨a₁, b₁, attL, hbL, hrL⟩ | ⟨a₂, b₂, attR, hbR, hrR⟩ | ⟨hlo, hhi⟩
          · obtain ⟨z, hz, hzj⟩ := ih ha' a₁ b₁ attL (by rw [he, ← hbL]; simp) r hrL j hj
            exact hold_walls z hz j hzj
          · obtain ⟨z, hz, hzj⟩ := ih ha' a₂ b₂ attR (by rw [he, ← hbR]; simp) r hrR j hj
            exact hold_walls z hz j hzj
          · have hj_hull : j ∈ Icc b.hull.1 b.hull.2 := by
              rw [mem_Icc] at hj ⊢
              simp only [Move.hull, hres']
              change (if (jLE b.events && isOb b.left) = true then b.left.hi else lo) ≤ j ∧
                j ≤ (if (jRE b.events && isOb b.right) = true then b.right.lo else hi)
              omega
            have hj_le : j ≤ x.t := by
              have := (Coordinates.hull_ok (l := l) hinv hm hinv' hres').2 j hj_hull
              obtain ⟨y, hy_mem, hy_h⟩ := this
              cases y with
              | wd _ => exact False.elim hy_h
              | ob _ b' _ =>
                have := ht' _ hy_mem
                exact hy_h.2.trans this
            change ∃ z ∈ b.walls L.block.g x.t a'.walls, j ∈ Icc z.1 z.2
            rw [Move.walls, hres', if_pos (by rfl : isOb (Item.ob lo hi att) = true)]
            exact P4.cover_spans L.block.g
              (mem_biUnion.mpr ⟨b.hull, List.mem_toFinset.mpr List.mem_cons_self, hj_hull⟩) hj_le
        · split at hmem
          · simp at hmem
          · rw [List.mem_singleton] at hmem
            obtain ⟨z, hz, hzj⟩ := ih ha' lo hi att (by rw [he, ← hmem]; simp) r hr' j hj
            exact hold_walls z hz j hzj
      · obtain ⟨z, hz, hzj⟩ := ih ha' lo hi att (by rw [he]; simp [hmem]) r hr' j hj
        exact hold_walls z hz j hzj
    · rw [List.mem_singleton.mp hred]
      exact ih ha'

private theorem att_in_wallSpan {L : Plan d} {p : Par} {x : Instc d} {v : Word d x.t}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ layer L p x v n)
    {lo hi : ℕ} {att : List (SC.Phi.Rec d)} (hmem : Item.ob lo hi att ∈ a.work)
    {r : SC.Phi.Rec d} (hr' : r ∈ att) (hrle : r.s ≤ r.e) (hsub : lo ≤ r.s ∧ r.e ≤ hi)
    (stop : Bool) :
    ∃ z ∈ D4.wallSpans L.block.g a lo hi stop, D4.enclosed z (r.s, r.e) = true := by
  have hinv := (layer_valid p x L v hr hg ha).1
  have hcov := layer_att_covered hd hr hg ha lo hi att hmem r hr'
  have hacc := P4.accounts hd p x L v hr hg ha
  have hp := all_gaps hinv.gap hinv.lohi
  have hht : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z₀, hz₀, -, hze₀⟩ := (layer_protected p x L v hr hg ha).last
    obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz₀
    have hzl := hinv.lohi z₀ (by rw [hlst]; simp)
    intro y hy
    rw [hlst] at hy hp
    rcases List.mem_append.mp hy with hy | hy
    · have := (List.pairwise_append.mp hp).2.2 y hy z₀ List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy, hze₀]
  have hhi_le : hi ≤ x.t := hht (.ob lo hi att) hmem
  let paid := (a.walls.filter (D4.enclosed (lo, hi))).toFinset.biUnion fun z => Icc z.1 z.2
  let U := if stop then insert lo paid else paid
  have hpaid : ∀ j ∈ Icc r.s r.e, j ∈ paid := by
    intro j hj
    obtain ⟨z, hz, hzj⟩ := hcov j hj
    have hz_encl : D4.enclosed (lo, hi) z = true := by
      -- Every `k ∈ Icc z.1 z.2` lies in some `.ob` of `a.work`; since `j ∈ Icc z.1 z.2 ∩ Icc lo hi`
      -- and distinct items of `a.work` have gap `> g ≥ 2`, `Icc z.1 z.2 ⊆ Icc lo hi`.
      have hz_all : ∀ k ∈ Icc z.1 z.2, P4.Has (a.work.map P4.loc) k := by
        intro k hk
        obtain ⟨y, hy, hyh⟩ := P4.Account.inside hacc k ⟨z, hz, hk⟩
        cases y with
        | wd _ => exact False.elim hyh
        | ob l' r' _ => exact ⟨(l', r'), List.mem_map.mpr ⟨_, hy, rfl⟩, mem_Icc.mpr hyh⟩
      have hpw_loc : (a.work.map P4.loc).Pairwise (P4.Apart L.block.g) :=
        List.pairwise_map.mpr hp
      have hloc_mem : (lo, hi) ∈ a.work.map P4.loc :=
        List.mem_map.mpr ⟨.ob lo hi att, hmem, rfl⟩
      have hj_ob : j ∈ P4.region (lo, hi) := by
        rw [mem_Icc] at hj ⊢; omega
      have hinc := P4.contains_of_cover (by omega : 1 ≤ L.block.g) hpw_loc hloc_mem
        hj_ob hzj hz_all
      exact decide_eq_true hinc
    exact mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hz, hz_encl⟩), hzj⟩
  have hU_le : ∀ j ∈ U, j ≤ x.t := by
    intro j hj
    have hpaid_le : ∀ k ∈ paid, k ≤ x.t := by
      intro k hk
      obtain ⟨z, hz, hzk⟩ := mem_biUnion.mp hk
      have hz' := (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
      simp only [D4.enclosed, decide_eq_true_eq] at hz'
      rw [mem_Icc] at hzk
      omega
    unfold U at hj
    split_ifs at hj
    · rcases mem_insert.mp hj with hjeq | hj
      · rw [hjeq]; have := hinv.lohi (.ob lo hi att) hmem; simp only [Item.lo, Item.hi] at this; omega
      · exact hpaid_le j hj
    · exact hpaid_le j hj
  have hr_in_U : ∀ j ∈ Icc r.s r.e, j ∈ U := by
    intro j hj
    have := hpaid j hj
    unfold U
    split_ifs
    · exact mem_insert_of_mem this
    · exact this
  obtain ⟨z, hz, hzs⟩ := P4.cover_spans (t := x.t) L.block.g (hr_in_U r.s (mem_Icc.mpr ⟨le_rfl, hrle⟩)) (by omega)
  have hpw := P4.apart_spans L.block.g x.t U hU_le
  have hcov_U : ∀ j ∈ P4.region (r.s, r.e), P4.Has (D2.spans L.block.g x.t U) j := by
    intro j hj
    obtain ⟨z', hz', hzj'⟩ := P4.cover_spans (t := x.t) L.block.g (hr_in_U j hj) (by rw [mem_Icc] at hj; omega)
    exact ⟨z', hz', hzj'⟩
  have hinc := P4.contains_of_cover (by omega : 1 ≤ L.block.g) hpw hz hzs
    (mem_Icc.mpr ⟨le_rfl, hrle⟩) hcov_U
  exact ⟨z, hz, decide_eq_true hinc⟩

private theorem group_words_and_att_l {L : Plan d} {p : Par} {x : Instc d} {v : Word d x.t}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ layer L p x v n)
    (hobs : ∀ lo hi att, Item.ob lo hi att ∈ a.work → ∀ r ∈ att, lo ≤ r.s ∧ r.s ≤ r.e ∧ r.e ≤ hi)
    {ys : List (Item d)} (hsub : ys ⊆ a.work)
    (hpw : ys.Pairwise (fun x y => x.hi + L.block.g < y.lo))
    {ws : List (WWord d)} (hws_ord : ∀ u ∈ ws, ∀ y ∈ ys, u.s ≤ y.lo)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g a ys ws) :
    (∀ w ∈ ws, ∃ B ∈ bs, Item.wd w ∈ B.work) ∧
    (∀ w ∈ words ys, ∃ B ∈ bs, Item.wd w ∈ B.work) ∧
    (∀ r ∈ attached ys, ∃ B ∈ bs, r.s ∈ Icc B.span.1 B.span.2) ∧
    (ws.map (·.l)).sum + ((pieces ys).map Piece.l).sum ≤
      (bs.map fun B => (B.stretch.map (·.l)).sum +
        match B.terminal with | .wd u => u.l | .ob _ _ att' => (att'.map (·.l)).sum).sum := by
  have hinv := (layer_valid p x L v hr hg ha).1
  have hp := all_gaps hinv.gap hinv.lohi
  have hht : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z₀, hz₀, -, hze₀⟩ := (layer_protected p x L v hr hg ha).last
    obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz₀
    have hzl := hinv.lohi z₀ (by rw [hlst]; simp)
    intro y hy
    rw [hlst] at hy hp
    rcases List.mem_append.mp hy with hy | hy
    · have := (List.pairwise_append.mp hp).2.2 y hy z₀ List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy, hze₀]
  induction ys generalizing ws bs with
  | nil =>
    rw [D4.group] at hbs
    split at hbs
    · rename_i hws
      have hws' : ws = [] := List.isEmpty_iff.mp hws
      subst hws'
      rw [List.mem_singleton] at hbs; subst hbs
      simp [words, attached, pieces]
    · simp at hbs
  | cons y ys ih =>
    have hsub' : ys ⊆ a.work := fun u hu => hsub (List.mem_cons_of_mem _ hu)
    rw [List.pairwise_cons] at hpw
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp hbs
      obtain ⟨-, ihw, iha, ihl⟩ := ih hsub' hpw.2 (by simp) hrs
      have hmem : Item.ob lo hi att ∈ a.work := hsub List.mem_cons_self
      have hlo_le : lo ≤ x.t := (hinv.lohi _ hmem).trans (hht _ hmem)
      have hsum_att : ∀ (zs : List D2.Span),
          (∀ r ∈ att, ∃ z ∈ zs, D4.enclosed z (r.s, r.e) = true) →
          (att.map (·.l)).sum ≤
            (zs.map fun z => ((att.filter fun r => D4.enclosed z (r.s, r.e)).map (·.l)).sum).sum := by
        intro zs hzs
        have hstep : ∀ (att' : List (SC.Phi.Rec d)),
            (∀ r ∈ att', ∃ z ∈ zs, D4.enclosed z (r.s, r.e) = true) →
            (att'.map (·.l)).sum ≤
              (zs.map fun z => ((att'.filter fun r => D4.enclosed z (r.s, r.e)).map (·.l)).sum).sum := by
          intro att' hatt'
          induction att' with
          | nil => simp
          | cons r att' ih' =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            obtain ⟨z₀, hz₀, hz₀e⟩ := hatt' r List.mem_cons_self
            have htail := ih' fun u hu => hatt' u (List.mem_cons_of_mem _ hu)
            have hsplit : (zs.map fun z =>
                (((if D4.enclosed z (r.s, r.e) = true then r :: att'.filter (fun r' => D4.enclosed z (r'.s, r'.e))
                  else att'.filter (fun r' => D4.enclosed z (r'.s, r'.e))).map (·.l)).sum)) =
                (zs.map fun z => (if D4.enclosed z (r.s, r.e) = true then r.l else 0) +
                  ((att'.filter fun r' => D4.enclosed z (r'.s, r'.e)).map (·.l)).sum) := by
              refine List.map_congr_left fun z _ => ?_
              split_ifs <;> simp
            have hadd : ∀ (l : List D2.Span) (f g : D2.Span → ℕ),
                (l.map fun z => f z + g z).sum = (l.map f).sum + (l.map g).sum := by
              intro l f g; induction l <;> simp_all <;> omega
            rw [hsplit, hadd]
            have hrl : r.l ≤ (zs.map fun z => if D4.enclosed z (r.s, r.e) = true then r.l else 0).sum := by
              have hmem_z : (if D4.enclosed z₀ (r.s, r.e) = true then r.l else 0) ∈
                  zs.map fun z => if D4.enclosed z (r.s, r.e) = true then r.l else 0 :=
                List.mem_map.mpr ⟨z₀, hz₀, rfl⟩
              rw [if_pos hz₀e] at hmem_z
              exact List.le_sum_of_mem hmem_z
            omega
        exact hstep att hzs
      have hatt_cov : ∀ r ∈ att, ∃ z ∈ D4.wallSpans L.block.g a lo hi (!ws.isEmpty),
          D4.enclosed z (r.s, r.e) = true := by
        intro r hr'
        have hr'' := hobs lo hi att hmem r hr'
        exact att_in_wallSpan hd hr hg ha hmem hr' hr''.2.1 ⟨hr''.1, hr''.2.2⟩ (!ws.isEmpty)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        have hne : (!ws.isEmpty) = true := by cases ws <;> simp_all
        cases hwsp : D4.wallSpans L.block.g a lo hi (!ws.isEmpty) with
        | nil =>
          simp only [D4.wallSpans, if_pos hne] at hwsp
          obtain ⟨z, hz, _⟩ := P4.cover_spans L.block.g (mem_insert_self lo _) hlo_le
          rw [hwsp] at hz; simp at hz
        | cons z0 zs =>
          refine ⟨⟨ws, D4.sliceItem att z0⟩, List.mem_append_left _ (by simp [D4.wallBlocks, hwsp]), ?_⟩
          simp [D4.Block.work, hw]
      · intro w hw
        simp only [words, List.filterMap_cons] at hw
        obtain ⟨B, hB, hBw⟩ := ihw w hw
        exact ⟨B, List.mem_append_right _ hB, hBw⟩
      · intro r hr'
        simp only [attached, List.flatMap_cons, List.mem_append] at hr'
        rcases hr' with hr' | hr'
        · obtain ⟨z, hz, hze⟩ := hatt_cov r hr'
          have hr'' := hobs lo hi att hmem r hr'
          have hzr : r.s ∈ Icc z.1 z.2 := by
            simp only [D4.enclosed, decide_eq_true_eq] at hze
            exact mem_Icc.mpr ⟨hze.1, hr''.2.1.trans hze.2⟩
          cases hwsp : D4.wallSpans L.block.g a lo hi (!ws.isEmpty) with
          | nil => rw [hwsp] at hz; simp at hz
          | cons z0 zs =>
            rw [hwsp] at hz
            rcases List.mem_cons.mp hz with rfl | hz
            · refine ⟨⟨ws, D4.sliceItem att z⟩, List.mem_append_left _ (by simp [D4.wallBlocks, hwsp]), ?_⟩
              have hle_span : (D4.Block.mk ws (D4.sliceItem att z)).span.1 ≤ r.s := by
                cases ws with
                | nil =>
                  simp only [D4.Block.span, List.head?_nil, Option.map_none, Option.getD_none,
                    D4.sliceItem, Item.lo]
                  exact (mem_Icc.mp hzr).1
                | cons u us =>
                  simp only [D4.Block.span, List.head?_cons, Option.map_some, Option.getD_some]
                  exact (hws_ord u List.mem_cons_self (.ob lo hi att) List.mem_cons_self).trans hr''.1
              exact mem_Icc.mpr ⟨hle_span, (mem_Icc.mp hzr).2⟩
            · refine ⟨⟨[], D4.sliceItem att z⟩,
                List.mem_append_left _ (by
                  rw [D4.wallBlocks, hwsp]
                  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz, rfl⟩)), ?_⟩
              simpa [D4.Block.span, D4.sliceItem, Item.lo, Item.hi] using hzr
        · obtain ⟨B, hB, hBr⟩ := iha r hr'
          exact ⟨B, List.mem_append_right _ hB, hBr⟩
      · simp only [pieces, List.map_append, List.map_map, List.sum_append, Function.comp_def,
          Piece.l, List.map_nil, List.sum_nil, zero_add] at ihl ⊢
        have hwb : (ws.map (·.l)).sum + (att.map (·.l)).sum ≤
            ((D4.wallBlocks L.block.g a lo hi att ws).map fun B =>
              (B.stretch.map (·.l)).sum +
                match B.terminal with | .wd u => u.l | .ob _ _ att' => (att'.map (·.l)).sum).sum := by
          have hsum := hsum_att _ hatt_cov
          cases hwsp : D4.wallSpans L.block.g a lo hi (!ws.isEmpty) with
          | nil =>
            have hws_nil : ws = [] := by
              by_contra hne
              have hne' : (!ws.isEmpty) = true := by cases ws <;> simp_all
              simp only [D4.wallSpans, if_pos hne'] at hwsp
              obtain ⟨z, hz, _⟩ := P4.cover_spans L.block.g (mem_insert_self lo _) hlo_le
              rw [hwsp] at hz; simp at hz
            subst hws_nil
            rw [hwsp] at hsum
            unfold D4.wallBlocks
            simp only [List.isEmpty_nil, Bool.not_false] at hwsp ⊢
            rw [hwsp]
            simp at hsum ⊢
            omega
          | cons z0 zs =>
            rw [hwsp] at hsum
            simp only [D4.wallBlocks, hwsp, List.map_cons, List.sum_cons, List.map_map,
              Function.comp_def, D4.sliceItem, List.map_nil, List.sum_nil, zero_add] at hsum ⊢
            omega
        omega
    | wd w₀ =>
      rw [D4.group] at hbs
      split at hbs
      · simp at hbs
      have hclose : ∀ bs ∈ (D4.group L.block.g a ys []).map (⟨ws, .wd w₀⟩ :: ·),
          (∀ w ∈ ws, ∃ B ∈ bs, Item.wd w ∈ B.work) ∧
          (∀ w ∈ words (.wd w₀ :: ys), ∃ B ∈ bs, Item.wd w ∈ B.work) ∧
          (∀ r ∈ attached (.wd w₀ :: ys), ∃ B ∈ bs, r.s ∈ Icc B.span.1 B.span.2) ∧
          (ws.map (·.l)).sum + ((pieces (.wd w₀ :: ys)).map Piece.l).sum ≤
            (bs.map fun B => (B.stretch.map (·.l)).sum +
              match B.terminal with | .wd w' => w'.l | .ob _ _ att' => (att'.map (·.l)).sum).sum := by
        intro bs hcl
        obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp hcl
        obtain ⟨-, ihw, iha, ihl⟩ := ih hsub' hpw.2 (by simp) hrs
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w hw
          exact ⟨⟨ws, .wd w₀⟩, List.mem_cons_self, by simp [D4.Block.work, hw]⟩
        · intro w hw
          simp only [words, List.filterMap_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨⟨ws, .wd w⟩, List.mem_cons_self, by simp [D4.Block.work]⟩
          · obtain ⟨B, hB, hBw⟩ := ihw w hw
            exact ⟨B, List.mem_cons_of_mem _ hB, hBw⟩
        · intro r hr'
          simp only [attached, List.flatMap_cons, List.nil_append] at hr'
          obtain ⟨B, hB, hBr⟩ := iha r hr'
          exact ⟨B, List.mem_cons_of_mem _ hB, hBr⟩
        · simp only [pieces, List.map_cons, List.sum_cons, Piece.l, List.map_nil,
            List.sum_nil, zero_add] at ihl ⊢
          omega
      split at hbs
      · rcases List.mem_append.mp hbs with hcl | hcont
        · exact hclose bs hcl
        · have hws_next : ∀ w ∈ ws ++ [w₀], ∀ y ∈ ys, w.s ≤ y.lo := by
            intro w hw y hy
            rcases List.mem_append.mp hw with hw | hw
            · exact hws_ord w hw y (List.mem_cons_of_mem _ hy)
            · rw [List.mem_singleton] at hw; subst hw
              have hlo := hinv.lohi (.wd w) (hsub List.mem_cons_self)
              have hlt := hpw.1 y hy
              simp only [Item.lo, Item.hi] at hlo hlt ⊢
              omega
          obtain ⟨ihws, ihw, iha, ihl⟩ := ih hsub' hpw.2 hws_next hcont
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro w hw
            exact ihws w (List.mem_append_left _ hw)
          · intro w hw
            simp only [words, List.filterMap_cons, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact ihws w (List.mem_append_right _ List.mem_cons_self)
            · exact ihw w hw
          · simpa [attached] using iha
          · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ihl
            simp only [pieces, List.map_cons, List.sum_cons, Piece.l]
            omega
      · exact hclose bs hbs

end WallCover

/-! ## 5. Combinatorial counting and main `Configurations` theorem -/

section Cardinality

private theorem strict_mono_eq_of_image_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (heq : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hfg : ∀ j : Fin m, j.val < k → f j = g j := fun j hj => ih j.val hj j rfl
    have hfi : f i ∈ Finset.univ.image g := by
      rw [← heq]; exact mem_image_of_mem f (mem_univ i)
    obtain ⟨j, -, hgj⟩ := mem_image.mp hfi
    have hgi : g i ∈ Finset.univ.image f := by
      rw [heq]; exact mem_image_of_mem g (mem_univ i)
    obtain ⟨j', -, hfj'⟩ := mem_image.mp hgi
    have hj_ge : i ≤ j := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : f j = g j := hfg j (by omega)
      have h2 : f j < f i := hf hlt
      omega
    have hj'_ge : i ≤ j' := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : f j' = g j' := hfg j' (by omega)
      have h2 : g j' < g i := hg hlt
      omega
    have hle1 : g i ≤ f i := hgj ▸ hg.monotone hj_ge
    have hle2 : f i ≤ g i := hfj' ▸ hf.monotone hj'_ge
    exact le_antisymm hle2 hle1

private theorem card_compositions_le (m q : ℕ) :
    (univ.filter fun f : Fin m → Fin (q + 1) => ∑ j, (f j).val ≤ q).card ≤ 2 ^ (m + q + 1) := by
  let S := univ.filter fun f : Fin m → Fin (q + 1) => ∑ j, (f j).val ≤ q
  let ps : (Fin m → Fin (q + 1)) → Fin m → ℕ := fun f j =>
    j.val + ∑ i ∈ univ.filter (· ≤ j), (f i).val
  have hstrict : ∀ f, StrictMono (ps f) := by
    intro f j₁ j₂ hlt
    dsimp only [ps]
    have hsub : univ.filter (· ≤ j₁) ⊆ univ.filter (· ≤ j₂) := by
      intro i hi; rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, hi.2.trans hlt.le⟩
    have hle : ∑ i ∈ univ.filter (· ≤ j₁), (f i).val ≤ ∑ i ∈ univ.filter (· ≤ j₂), (f i).val :=
      sum_le_sum_of_subset hsub
    have hval : j₁.val < j₂.val := hlt
    omega
  let enc : (Fin m → Fin (q + 1)) → Finset (Fin (m + q + 1)) := fun f =>
    (univ : Finset (Fin m)).image fun j =>
      if h : ps f j < m + q + 1 then ⟨ps f j, h⟩ else ⟨0, Nat.succ_pos _⟩
  have hlt_bound : ∀ f ∈ S, ∀ j : Fin m, ps f j < m + q + 1 := by
    intro f hf j
    have hsum : ∑ i ∈ univ.filter (· ≤ j), (f i).val ≤ q :=
      (sum_le_sum_of_subset (subset_univ _)).trans (mem_filter.mp hf).2
    dsimp only [ps]
    omega
  have hinj : Set.InjOn enc (S : Set (Fin m → Fin (q + 1))) := by
    intro f hf g hg heq
    have hval_img : univ.image (ps f) = univ.image (ps g) := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have hx : (⟨ps f j, hlt_bound f hf j⟩ : Fin (m + q + 1)) ∈ enc f := by
          simp only [enc, mem_image, mem_univ, true_and]
          exact ⟨j, by simp [hlt_bound f hf j]⟩
        rw [heq] at hx
        obtain ⟨j', -, hj'⟩ := mem_image.mp hx
        simp only [hlt_bound g hg j', dite_true, Fin.mk.injEq] at hj'
        exact ⟨j', hj'⟩
      · rintro ⟨j, rfl⟩
        have hx : (⟨ps g j, hlt_bound g hg j⟩ : Fin (m + q + 1)) ∈ enc g := by
          simp only [enc, mem_image, mem_univ, true_and]
          exact ⟨j, by simp [hlt_bound g hg j]⟩
        rw [← heq] at hx
        obtain ⟨j', -, hj'⟩ := mem_image.mp hx
        simp only [hlt_bound f hf j', dite_true, Fin.mk.injEq] at hj'
        exact ⟨j', hj'⟩
    have hps : ps f = ps g := strict_mono_eq_of_image_eq (hstrict f) (hstrict g) hval_img
    funext j
    apply Fin.ext
    have hcur : ps f j = ps g j := congrFun hps j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hflt : univ.filter (· ≤ j) = {j} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_iff_val_le_val,
          Fin.ext_iff]; omega
      simp only [ps, hflt, sum_singleton] at hcur
      omega
    · let jprev : Fin m := ⟨j.val - 1, by omega⟩
      have hprev : ps f jprev = ps g jprev := congrFun hps jprev
      have hsplit : univ.filter (· ≤ j) = insert j (univ.filter (· ≤ jprev)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val,
          Fin.ext_iff, jprev]; omega
      have hnotmem : j ∉ univ.filter (· ≤ jprev) := by
        simp [jprev, Fin.le_iff_val_le_val]; omega
      simp only [ps, hsplit, sum_insert hnotmem] at hcur hprev
      omega
  refine (card_le_card_of_injOn enc (fun _ _ => mem_univ _) hinj).trans ?_
  simp [Fintype.card_finset, Fintype.card_fin]

private theorem card_list_in_sets {α : Type*} [DecidableEq α] :
    ∀ (specs : List (Set α)), (∀ A ∈ specs, A.Finite) →
      ∀ (F : Finset (List α)),
        (∀ xs ∈ F, ∃ hlen : xs.length = specs.length, ∀ (i : ℕ) (hi : i < specs.length),
          xs[i]'(hlen ▸ hi) ∈ specs[i]) →
        (F.card : ℝ) ≤ (specs.map fun A => (A.ncard : ℝ)).prod
  | [], _, F, hF => by
    have hsub : F ⊆ {[]} := by
      intro xs hxs
      rw [mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hF xs hxs).1
    have hc : F.card ≤ 1 := (card_le_card hsub).trans (by simp)
    simp only [List.map_nil, List.prod_nil]
    exact_mod_cast hc
  | A :: rest, hfin, F, hF => by
    have hAfin : A.Finite := hfin A List.mem_cons_self
    have hrfin : ∀ B ∈ rest, B.Finite := fun B hB => hfin B (List.mem_cons_of_mem _ hB)
    let F_tail : Finset (List α) := F.image List.tail
    have htail : ∀ ys ∈ F_tail, ∃ hlen : ys.length = rest.length, ∀ (i : ℕ) (hi : i < rest.length),
        ys[i]'(hlen ▸ hi) ∈ rest[i] := by
      intro ys hys
      obtain ⟨xs, hxs, rfl⟩ := mem_image.mp hys
      obtain ⟨hlen, hget⟩ := hF xs hxs
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.tail_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
        refine ⟨hlen, fun i hi => ?_⟩
        simpa using hget (i + 1) (Nat.succ_lt_succ hi)
    have hih := card_list_in_sets rest hrfin F_tail htail
    let enc : List α → Option α × List α := fun xs => (xs.head?, xs.tail)
    have hinj : Set.InjOn enc (F : Set (List α)) := by
      intro xs hxs ys hys heq
      have h1 := (hF xs hxs).1
      have h2 := (hF ys hys).1
      cases xs with
      | nil => simp at h1
      | cons a xs =>
        cases ys with
        | nil => simp at h2
        | cons b ys =>
          simp only [enc, List.head?_cons, List.tail_cons, Prod.mk.injEq, Option.some.injEq] at heq
          rw [heq.1, heq.2]
    let B_set : Finset (Option α × List α) := (hAfin.toFinset.image some) ×ˢ F_tail
    have hmap : Set.MapsTo enc (F : Set (List α)) (B_set : Set (Option α × List α)) := by
      intro xs hxs
      obtain ⟨hlen, hget⟩ := hF xs hxs
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        simp only [mem_coe, B_set, mem_product, mem_image, Set.Finite.mem_toFinset, enc,
          List.head?_cons, List.tail_cons]
        refine ⟨⟨a, ?_, rfl⟩, mem_image.mpr ⟨a :: tl, hxs, rfl⟩⟩
        simpa using hget 0 (Nat.succ_pos _)
    have hcard : F.card ≤ A.ncard * F_tail.card := by
      calc F.card ≤ B_set.card := card_le_card_of_injOn enc hmap hinj
        _ = (hAfin.toFinset.image some).card * F_tail.card := card_product _ _
        _ ≤ hAfin.toFinset.card * F_tail.card := Nat.mul_le_mul_right _ card_image_le
        _ = A.ncard * F_tail.card := by rw [Set.ncard_eq_toFinset_card A hAfin]
    simp only [List.map_cons, List.prod_cons]
    calc (F.card : ℝ) ≤ (A.ncard : ℝ) * (F_tail.card : ℝ) := by exact_mod_cast hcard
      _ ≤ (A.ncard : ℝ) * (rest.map fun B => (B.ncard : ℝ)).prod :=
        mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)

private theorem sorted_list_eq_of_toFinset_eq {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (heq : L₁.toFinset = L₂.toFinset) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b L₂ =>
      have : b ∈ ([] : List ℕ).toFinset := by rw [heq]; simp
      simp at this
  | cons a L₁ ih =>
    cases L₂ with
    | nil =>
      have : a ∈ ([] : List ℕ).toFinset := by rw [← heq]; simp
      simp at this
    | cons b L₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_in : a ∈ (b :: L₂).toFinset := by rw [← heq]; simp
      have hb_in : b ∈ (a :: L₁).toFinset := by rw [heq]; simp
      simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at ha_in hb_in
      have hab : a = b := by
        rcases ha_in with rfl | ha_in
        · rfl
        · rcases hb_in with rfl | hb_in
          · rfl
          · have := h₂.1 a ha_in; have := h₁.1 b hb_in; omega
      subst hab
      have htail : L₁.toFinset = L₂.toFinset := by
        ext x
        simp only [List.mem_toFinset]
        have hxa : x ∈ (a :: L₁).toFinset ↔ x ∈ (a :: L₂).toFinset := by rw [heq]
        simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hxa
        constructor
        · intro hx
          have hne : x ≠ a := ne_of_gt (h₁.1 x hx)
          exact (hxa.mp (Or.inr hx)).resolve_left hne
        · intro hx
          have hne : x ≠ a := ne_of_gt (h₂.1 x hx)
          exact (hxa.mpr (Or.inr hx)).resolve_left hne
      rw [ih h₁.2 h₂.2 htail]

private theorem kw_le_base {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    (D0.words hd ε).choose ≤ Budget.base hd ε h := by
  have hK1 : 1 ≤ (D0.words hd ε).choose := (D0.words hd ε).choose_spec.1
  have hK0 : 0 ≤ (D0.words hd ε).choose := zero_le_one.trans hK1
  have hKabs : |(D0.words hd ε).choose| = (D0.words hd ε).choose := abs_of_nonneg hK0
  have h1 : (D0.words hd ε).choose ≤ D0.reserve hd ε h := by
    unfold D0.reserve
    have hpow : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ D0.padding hd ε :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hsm : 0 ≤ 1 / D0.small hd ε := by have := D0.small_pos hd h; positivity
    have hsum : (D0.words hd ε).choose ≤
        1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| + |(D0.layout hd ε).BZ12| +
        |(D0.words hd ε).choose| + |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε := by
      rw [hKabs]
      linarith [abs_nonneg (D0.proj5 hd ε), abs_nonneg (D0.proj6 hd ε h).choose,
        abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.coeff3 hd (D0.small hd ε))]
    calc (D0.words hd ε).choose
        ≤ (1 + |D0.proj5 hd ε| + |(D0.proj6 hd ε h).choose| + |(D0.layout hd ε).BZ12| +
          |(D0.words hd ε).choose| + |D0.coeff3 hd (D0.small hd ε)| + 1 / D0.small hd ε) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith)
  have h2 : D0.reserve hd ε h ≤ D0.envelope hd ε h := by
    unfold D0.envelope D0.tieCount
    have htc : 0 ≤ ((D0.words hd ε).choose / (min (D0.small hd ε / 2) 1) ^ 5) ^ 2 := by positivity
    linarith [abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0),
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose,
      abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose,
      abs_nonneg (D0.stageUnit d)]
  have h3 : D0.envelope hd ε h ≤ Budget.fees hd ε h := by
    unfold Budget.fees
    linarith [abs_nonneg (D0.fibrePrice hd ε), abs_nonneg (D0.staticPrice hd ε),
      abs_nonneg (D0.layout hd ε).BZ12, abs_nonneg (D0.layout hd ε).CZ12,
      abs_nonneg (D0.tube hd ε h)⁻¹, abs_nonneg D0.bumpCost,
      (Real.exp_pos |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|).le]
  have h4 : Budget.fees hd ε h ≤ Budget.base hd ε h := by
    unfold Budget.base
    exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  exact h1.trans (h2.trans (h3.trans h4))

private theorem contour_room {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    5 ≤ D0.contour hd ε / 4 - 17 - (2 * d + 5) := by
  have hs : 1 ≤ (D0.layout hd ε).Dstar d := one_le_pow₀ (by omega)
  have hn : 8 * (2 * (d + 3) + 1) * 3 ≤ D0.contour hd ε := by
    unfold D0.contour
    dsimp only
    refine le_trans ?_ (Nat.le_succ _)
    refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ ?_) _)) ?_
    · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact Nat.add_le_add_right ((Nat.le_mul_of_pos_right (d + 2) (Nat.succ_pos (D0.roles d))).trans
        (Nat.le_mul_of_pos_right _ hs)) 1
    · have hh : 1 ≤ (D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
  omega

private theorem product_sum_le {α β : Type} {xs : List α} {ys : List β} {f : α → List β}
    (p : α → ℕ) (q : β → ℕ) (hm : ys ∈ D4.product (xs.map f))
    (h : ∀ a ∈ xs, ∀ b ∈ f a, p a ≤ q b) :
    (xs.map p).sum ≤ (ys.map q).sum := by
  induction xs generalizing ys with
  | nil =>
    simp [D4.product] at hm; simp [hm]
  | cons x xs ih =>
    rw [List.map_cons, D4.product] at hm
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self y hy)
      (ih hl fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem sum_disjoint_filter_le {α : Type*} {xs : List (ℕ × ℕ)}
    (hpw : xs.Pairwise (fun u v => u.2 < v.1)) (A : Finset α) (pos : α → ℕ) (f : α → ℕ) :
    (xs.map fun z => ∑ a ∈ A.filter (fun a => pos a ∈ Icc z.1 z.2), f a).sum ≤ ∑ a ∈ A, f a := by
  have hsum : (xs.map fun z => ∑ a ∈ A.filter (fun a => pos a ∈ Icc z.1 z.2), f a).sum =
      ∑ a ∈ A, (xs.map fun z => if pos a ∈ Icc z.1 z.2 then f a else 0).sum := by
    clear hpw
    induction xs with
    | nil => simp
    | cons z xs ih =>
      rw [List.map_cons, List.sum_cons, ih, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [List.map_cons, List.sum_cons]
  rw [hsum]
  refine sum_le_sum fun a _ => ?_
  clear hsum
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.sum_cons]
    by_cases h : pos a ∈ Icc z.1 z.2
    · rw [if_pos h]
      have hzero : (xs.map fun z' => if pos a ∈ Icc z'.1 z'.2 then f a else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hv
        have hlt := hpw.1 z' hz'
        rw [mem_Icc] at h
        rw [if_neg (by rw [mem_Icc]; omega)]
      omega
    · rw [if_neg h, zero_add]
      exact ih hpw.2

private theorem start_totalDeg_le {d t g R : ℕ} {P : Finset ℕ} {s : Source d t}
    (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P) :
    totalDeg ((spans g t (support R s ∪ P)).map (item R s P)) ≤
      (s.degree R).1 + (s.degree R).2.1 + (s.degree R).2.2 := by
  have hinit := initial_ok hs hr hg hp h0 ht
  have hpw_items := all_gaps hinit.2.2.1 (fun y hy => by
    have := hinit.2.2.2 y hy
    cases y with
    | ob a b att => exact this.1
    | wd w => exact this.2.1)
  have hatt_nil : attached ((spans g t (support R s ∪ P)).map (item R s P)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr'
    obtain ⟨it, hit, hr'⟩ := List.mem_flatMap.mp hr'
    cases it with
    | ob a b att =>
      have := (hinit.2.2.2 _ hit).2; subst this; simp at hr'
    | wd _ => simp at hr'
  have hpieces_eq : totalDeg ((spans g t (support R s ∪ P)).map (item R s P)) =
      ((words ((spans g t (support R s ∪ P)).map (item R s P))).map (·.deg)).sum := by
    have haux : ∀ (ys : List (Item d)), attached ys = [] →
        totalDeg ys = ((words ys).map (·.deg)).sum := by
      intro ys hatt
      induction ys with
      | nil => simp [totalDeg, pieces, words]
      | cons y ys ih =>
        cases y with
        | wd w =>
          simp only [attached, List.flatMap_cons, List.nil_append] at hatt
          change w.deg + totalDeg ys = w.deg + ((words ys).map (·.deg)).sum
          rw [ih hatt]
        | ob a b att =>
          simp only [attached, List.flatMap_cons, List.append_eq_nil_iff] at hatt
          rw [hatt.1]
          change totalDeg ys = ((words ys).map (·.deg)).sum
          rw [ih hatt.2]
    exact haux _ hatt_nil
  rw [hpieces_eq]
  -- Each `w ∈ words _` is `freeWord R s (w.s, w.e)` and spans are pairwise disjoint.
  let ws := words ((spans g t (support R s ∪ P)).map (item R s P))
  have hpw_ws : (ws.map fun w => (w.s, w.e)).Pairwise (fun u v => u.2 < v.1) := by
    have h1 : ws.Pairwise (fun u v => u.e + g < v.s) :=
      pairwise_filterMap hpw_items fun x y hxy u v hu hv => by
        cases x <;> cases y <;> simp at hu hv
        subst hu; subst hv; exact hxy
    rw [List.pairwise_map]
    exact h1.imp fun h => by omega
  have hdeg_eq : ∀ w ∈ ws,
      w.deg = ((raw R s).filter (fun q => q - R ∈ Icc w.s w.e)).card +
        ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc w.s w.e), (axisLabels (row s k) false).card +
        ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc w.s w.e), (axisLabels (row s k) true).card := by
    intro w hw
    obtain ⟨it, hit, hweq⟩ := List.mem_filterMap.mp hw
    cases it with
    | ob _ _ _ => simp at hweq
    | wd w' =>
      simp only [Option.some.injEq] at hweq; subst hweq
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hit
      unfold item at hz
      split at hz
      · obtain rfl := Item.wd.inj hz
        rfl
      · cases hz
  have hsplit : (ws.map (·.deg)).sum =
      ((ws.map fun w => (w.s, w.e)).map fun z => ∑ _q ∈ (raw R s).filter (fun q => q - R ∈ Icc z.1 z.2), 1).sum +
      ((ws.map fun w => (w.s, w.e)).map fun z => ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
        (axisLabels (row s k) false).card).sum +
      ((ws.map fun w => (w.s, w.e)).map fun z => ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
        (axisLabels (row s k) true).card).sum := by
    have hadd3 : ∀ (l : List (WWord d)) (f₁ f₂ f₃ : WWord d → ℕ),
        (l.map fun w => f₁ w + f₂ w + f₃ w).sum = (l.map f₁).sum + (l.map f₂).sum + (l.map f₃).sum := by
      intro l f₁ f₂ f₃; induction l <;> simp_all <;> omega
    rw [List.map_congr_left hdeg_eq, hadd3]
    simp only [List.map_map, Function.comp_def, sum_const, smul_eq_mul, mul_one]
  rw [hsplit]
  have h1 := sum_disjoint_filter_le hpw_ws (raw R s) (fun q => q - R) (fun _ => 1)
  have h2 := sum_disjoint_filter_le hpw_ws (univ : Finset (Fin t)) Fin.val (fun k => (axisLabels (row s k) false).card)
  have h3 := sum_disjoint_filter_le hpw_ws (univ : Finset (Fin t)) Fin.val (fun k => (axisLabels (row s k) true).card)
  obtain ⟨pin, f, e, v, C, rfl, -, -⟩ := source_mem hs
  have h1' : ((ws.map fun w => (w.s, w.e)).map fun z =>
      ∑ _q ∈ (raw R (source pin f e v C)).filter (fun q => q - R ∈ Icc z.1 z.2), 1).sum ≤
      (raw R (source pin f e v C)).card := by
    simpa [sum_const] using h1
  have h2' : ((ws.map fun w => (w.s, w.e)).map fun z =>
      ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
        (axisLabels (row (source pin f e v C) k) false).card).sum ≤
      ∑ k : Fin t, (axisLabels (v k) false).card := by
    simpa only [row_source] using h2
  have h3' : ((ws.map fun w => (w.s, w.e)).map fun z =>
      ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
        (axisLabels (row (source pin f e v C) k) true).card).sum ≤
      ∑ k : Fin t, (axisLabels (v k) true).card := by
    simpa only [row_source] using h3
  change _ ≤ (raw R (source pin f e v C)).card +
    (∑ k : Fin t, (axisLabels (v k) false).card) +
    (∑ k : Fin t, (axisLabels (v k) true).card)
  omega

/-- Main configuration count bound: discharges `P25.SourceCount.Configurations`. -/
theorem configurations {d m : ℕ} (p : Par) (x : Instc d)
    (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (hr : 1 ≤ p.R) :
    P25.SourceCount.Configurations p x hd Q ε h := by
  classical
  let L₀ := plan hd Q ε h
  let g := L₀.block.g
  let c₁ := L₀.block.c1WL
  have hg : 2 ≤ g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc₁ : g + 2 ≤ c₁ := by
    change D0.gap d (D0.small hd ε) + 2 ≤ ConcreteCA1.L.cSpanT d + D0.gap d (D0.small hd ε)
    unfold ConcreteCA1.L.cSpanT
    omega
  intro v hv U q hq hU r hrV hfits
  let P₀ := permanents x.P v
  let a₀ := start L₀ p x P₀ r.src
  let W := works L₀ p x v U q r
  have hP₀ : ∀ i ∈ insert 0 (insert x.t P₀), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl | rfl | hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x v i hi
  have ha₀ : InitOK g c₁ a₀.work :=
    initial_span hrV.mem hr (by omega) hP₀ (mem_insert_self ..)
      (mem_insert_of_mem (mem_insert_self ..)) hc₁
  let S_pos : Finset ℕ := (places x v U).image Fin.val ∪ {x.t}
  have hS_card : S_pos.card ≤ q + 2 := by
    calc S_pos.card ≤ ((places x v U).image Fin.val).card + ({x.t} : Finset ℕ).card := card_union_le _ _
      _ ≤ (places x v U).card + 1 := Nat.add_le_add card_image_le (by simp)
      _ ≤ U.card + 1 := Nat.add_le_add_right (place_bound x v hv U) 1
      _ ≤ q + 2 := by omega
  have hwork_props : ∀ ys ∈ W,
      some ys ∈ SC.Phi.finals g a₀.work ∧
      ((pieces ys).map Piece.start).Pairwise (· < ·) ∧
      (∀ pc ∈ pieces ys, pc.start ∈ S_pos ∧ 1 ≤ pc.deg) ∧
      ((pieces ys).map Piece.deg).sum ≤ q ∧
      ((pieces ys).map Piece.l).sum ≤ q := by
    intro ys hys
    unfold W works at hys
    rw [List.mem_toFinset] at hys
    obtain ⟨a, ha_br, rfl⟩ := List.mem_map.mp hys
    obtain ⟨ha_run, ha_ne⟩ := List.mem_filter.mp ha_br
    have hfin : some a.work ∈ SC.Phi.finals g a₀.work := by
      have hm : a.work ∈ (run L₀ x v (rounds L₀ p x P₀) a₀).map Replay.work :=
        List.mem_map_of_mem ha_run
      rw [SourceCount.work_done L₀ x v hg a₀ ha₀ (initial_bound L₀ p x P₀ hrV.mem)] at hm
      obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hm
      change o = some a.work at he
      subst o
      exact ho
    have hreach : SC.Phi.Reach g a₀.work a.work :=
      SC.Phi.reach_exec _ a₀.work a.work SC.Phi.Reach.refl hfin
    have hinv := SC.Phi.final_facts ha₀ hg hfin
    have hobs := obsOK_reach ha₀ hg hreach
    have hsrc : a.src = r.src := SourceCount.fixed L₀ x v _ ha_run
    have ha_viable : a ∈ Menu.viable L₀ p x v U q := by
      rw [SourceCount.all_starts]
      exact List.mem_flatMap.mpr ⟨r, Recipe.mem_all.mpr hrV, ha_br⟩
    have ha_layer : a ∈ layer L₀ p x v (rounds L₀ p x P₀) := (List.mem_filter.mp ha_viable).1
    obtain ⟨fs, hfs⟩ := List.exists_mem_of_ne_nil _
      (show activeReplay L₀ p x v (test L₀ p x v U q) a ≠ [] from by intro e; simp [e] at ha_ne)
    obtain ⟨bs, hbs, hfs⟩ := List.mem_flatMap.mp hfs
    obtain ⟨hfs_prod, hfs_any⟩ := List.mem_filter.mp hfs
    obtain ⟨c, hc_w, hc_test⟩ := List.any_eq_true.mp hfs_any
    simp only [test, Bool.and_eq_true_iff, decide_eq_true_eq] at hc_test
    obtain ⟨gs, hgs, hce⟩ := List.mem_filterMap.mp hc_w
    dsimp only at hce
    split at hce
    swap
    · contradiction
    cases hce
    have hgrade : D8.zGrade (gs.map (D4.emit L₀ x v (D4.matrix gs))) ≤ q := hc_test.1.1.2.1
    have hreq : D11.required L₀ p x v (gs.map (D4.emit L₀ x v (D4.matrix gs))) ∅ ⊆ U := hc_test.1.1.2.2
    have hinv_a := (layer_valid p x L₀ v hr hg ha_layer).1
    have hp_a := all_gaps hinv_a.gap hinv_a.lohi
    have hht_a : ∀ y ∈ a.work, y.hi ≤ x.t := by
      obtain ⟨z₀, hz₀, -, hze₀⟩ := (layer_protected p x L₀ v hr hg ha_layer).last
      obtain ⟨lst, hlst⟩ := List.getLast?_eq_some_iff.mp hz₀
      have hzl := hinv_a.lohi z₀ (by rw [hlst]; simp)
      intro y hy
      rw [hlst] at hy hp_a
      rcases List.mem_append.mp hy with hy | hy
      · have := (List.pairwise_append.mp hp_a).2.2 y hy z₀ List.mem_cons_self
        omega
      · rw [List.mem_singleton.mp hy, hze₀]
    have hacc := P4.accounts hd p x L₀ v hr hg ha_layer
    obtain ⟨hcut, hclosed⟩ := P4.grouped_slices (by omega : 1 ≤ g) hinv_a hht_a hacc
      (ws := []) (xs := a.work) (by simp) (by simp) hp_a hbs
    obtain ⟨hall, hpiece⟩ := P4.piece_degree (by omega : 1 ≤ g) (hsrc ▸ hrV.mem) hacc hcut
    have hc_dec : gs.map (D4.emit L₀ x v (D4.matrix gs)) ∈
        D4.decorate L₀ p x v (bs.map (D4.restrictTo g p.R a)) := by
      unfold D4.decorate
      refine List.mem_flatMap.mpr ⟨fs, hfs_prod, ?_⟩
      refine List.mem_filterMap.mpr ⟨gs, hgs, ?_⟩
      dsimp only
      rw [if_pos (by assumption)]
    obtain ⟨hmap_udeg, -⟩ := P4.decorate_data hc_dec (by
      intro r' hr'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hr'
      exact P4.from_block (hclosed B hB) (hpiece B hB).2)
    have hudeg_sum : ((gs.map (D4.emit L₀ x v (D4.matrix gs))).map fun I => I.recd.base.udeg).sum =
        a.src.degree p.R := by
      rw [hmap_udeg, List.map_map, ← hall, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun B hB => (hpiece B hB).1)
    have hdeg_src_le : (a.src.degree p.R).1 + (a.src.degree p.R).2.1 + (a.src.degree p.R).2.2 ≤ q := by
      rw [← hudeg_sum]
      refine le_trans ?_ hgrade
      have haux : ∀ (gs' : List (D4.Frame d x.t)) (ms : List (D4.Inc d)),
          ((gs'.map (D4.emit L₀ x v ms)).map fun I : Part d x.t => I.recd.base.udeg).sum.1 +
          ((gs'.map (D4.emit L₀ x v ms)).map fun I : Part d x.t => I.recd.base.udeg).sum.2.1 +
          ((gs'.map (D4.emit L₀ x v ms)).map fun I : Part d x.t => I.recd.base.udeg).sum.2.2 ≤
          D8.zGrade (gs'.map (D4.emit L₀ x v ms)) := by
        intro gs' ms
        induction gs' with
        | nil => simp [D8.zGrade]
        | cons G gs' ih =>
          simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, D8.zGrade] at ih ⊢
          have h1 : (D4.emit L₀ x v ms G).recd.base.udeg.1 +
              (D4.emit L₀ x v ms G).recd.base.udeg.2.1 +
              (D4.emit L₀ x v ms G).recd.base.udeg.2.2 ≤ (D4.emit L₀ x v ms G).cost := by
            change _ ≤ (D4.emit L₀ x v ms G).recd.base.cost L₀.block.toV1
            unfold IRec.cost
            omega
          omega
      exact haux gs (D4.matrix gs)
    have hdeg_le : ((pieces a.work).map Piece.deg).sum ≤ q := by
      change totalDeg a.work ≤ q
      rw [totalDeg_reach hreach]
      have h0 : totalDeg a₀.work ≤ (r.src.degree p.R).1 + (r.src.degree p.R).2.1 + (r.src.degree p.R).2.2 :=
        start_totalDeg_le (g := g) (R := p.R) hrV.mem hr (by omega) hP₀
          (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
      rw [← hsrc] at h0
      exact h0.trans hdeg_src_le
    -- 5. Localization & `l` sum bound via `group_words_and_att_l`
    obtain ⟨-, hgw, hga, hgl⟩ := group_words_and_att_l hd hr hg ha_layer
      (fun lo hi att hm => (hobs.2 lo hi att hm).1) (List.Subset.refl a.work) hp_a (by simp) hbs
    simp only [List.map_nil, List.sum_nil, zero_add] at hgl
    have hl_le : ((pieces a.work).map Piece.l).sum ≤ q := by
      refine hgl.trans (le_trans ?_ hgrade)
      have h1 : (bs.map fun B => (B.stretch.map (·.l)).sum +
            match B.terminal with | .wd u => u.l | .ob _ _ att' => (att'.map (·.l)).sum).sum ≤
          (fs.map fun F => F.recd.base.lCont).sum := by
        rw [List.map_map] at hfs_prod
        exact product_sum_le _ _ hfs_prod fun B _ F hF => by
          obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hF
          obtain ⟨front, -, hs⟩ := List.mem_flatMap.mp hs
          obtain ⟨back, -, rfl⟩ := List.mem_map.mp hs
          have hstr : (D4.stretch (D4.restrictTo g p.R a B)) = B.stretch := by
            change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
            rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
          have hterm : (D4.terminal (D4.restrictTo g p.R a B)) = B.terminal := by
            change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _
            simp
          change _ ≤ (D4.skeleton p.R (D4.restrictTo g p.R a B) s).lCont
          unfold IRec.lCont D4.skeleton
          rw [hstr, hterm, List.map_map]
          cases B.terminal <;> simp [D4.termRec, D4.wallRec, Function.comp_def]
      have h2 : (fs.map fun F => F.recd.base.lCont).sum ≤
          (gs.map fun G => G.recd.base.lCont).sum :=
        product_sum_le _ _ hgs fun F _ G hG => by
          obtain ⟨us, -, rfl⟩ := List.mem_map.mp hG
          exact le_rfl
      have h3 : (gs.map fun G => G.recd.base.lCont).sum ≤
          D8.zGrade (gs.map (D4.emit L₀ x v (D4.matrix gs))) := by
        have haux : ∀ (gs' : List (D4.Frame d x.t)) (ms : List (D4.Inc d)),
            (gs'.map fun G => G.recd.base.lCont).sum ≤ D8.zGrade (gs'.map (D4.emit L₀ x v ms)) := by
          intro gs' ms
          induction gs' with
          | nil => simp [D8.zGrade]
          | cons G gs' ih =>
            simp only [List.map_cons, List.sum_cons, D8.zGrade] at ih ⊢
            have hI : G.recd.base.lCont ≤ (D4.emit L₀ x v ms G).cost := by
              change (D4.emit L₀ x v ms G).recd.base.lCont ≤ (D4.emit L₀ x v ms G).recd.base.cost L₀.block.toV1
              unfold IRec.cost
              omega
            omega
        exact haux gs (D4.matrix gs)
      exact h1.trans (h2.trans h3)
    have hpos_in_S : ∀ {B : D4.Block d}, B ∈ bs → ∀ j ≤ x.t, j ∈ Icc B.span.1 B.span.2 → j ∈ S_pos := by
      intro B hB j hjle hjB
      by_cases hjlt : j < x.t
      · refine mem_union_left _ (mem_image.mpr ⟨⟨j, hjlt⟩, ?_, rfl⟩)
        obtain ⟨F, hF, hFB⟩ := SourceCount.prod_at hfs_prod (List.mem_map_of_mem hB)
        obtain ⟨G, hG, hGF⟩ := SourceCount.prod_at hgs hF
        obtain ⟨us, -, rfl⟩ := List.mem_map.mp hGF
        have hsh := P5.shape_of_frame p x L₀ v a B us (D4.matrix gs) hFB
        refine mem_filter.mpr ⟨mem_univ _, hreq
          (SourceCount.required_at L₀ p x v hg _ (List.mem_map_of_mem hG) ⟨j, hjlt⟩ ?_)⟩
        rwa [P5.Shape.first hsh, P5.Shape.last hsh]
      · have hjeq : j = x.t := by omega
        subst hjeq
        exact mem_union_right _ (mem_singleton_self _)
    have hpc_props : ∀ pc ∈ pieces a.work, pc.start ∈ S_pos ∧ 1 ≤ pc.deg := by
      intro pc hpc
      have hC := SC.Phi.lemmaC ha₀ hg hfin
      cases pc with
      | wd w =>
        have hw : w ∈ words a.work := by
          rw [words_of_pieces]; exact List.mem_filterMap.mpr ⟨.wd w, hpc, rfl⟩
        have hC' := hC.1 w hw
        obtain ⟨B, hB, hBw⟩ := hgw w hw
        have hBw_bounds := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hcut) hB)
          (fun y hy => P4.Slices.ord hcut y (List.mem_flatMap.mpr ⟨B, hB, hy⟩)) hBw
        have hle_t : w.s ≤ x.t :=
          (hinv_a.lohi (.wd w) (SC.Phi.N.lemmaN_mem_words.mp hw)).trans
            (hht_a (.wd w) (SC.Phi.N.lemmaN_mem_words.mp hw))
        refine ⟨hpos_in_S hB w.s hle_t ?_, hC'.2.2.1.trans hC'.2.2.2.1⟩
        exact mem_Icc.mpr ⟨hBw_bounds.1,
          (hinv_a.lohi (.wd w) (SC.Phi.N.lemmaN_mem_words.mp hw)).trans hBw_bounds.2⟩
      | att r' =>
        have hr' : r' ∈ attached a.work := by
          rw [attached_of_pieces]; exact List.mem_filterMap.mpr ⟨.att r', hpc, rfl⟩
        have hC' := hC.2 r' hr'
        obtain ⟨B, hB, hrB⟩ := hga r' hr'
        obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr'
        cases it with
        | wd _ => simp at hrit
        | ob lo hi att =>
          have hle_t : r'.s ≤ x.t := by
            have h1 := (hobs.2 lo hi att hit).1 r' hrit
            have h2 := hht_a (.ob lo hi att) hit
            simp only [Item.hi] at h2
            omega
          exact ⟨hpos_in_S hB r'.s hle_t hrB, hC'.2.2.1.trans hC'.2.2.2.1⟩
    exact ⟨hfin, pieces_starts_strict hinv hobs, hpc_props, hdeg_le, hl_le⟩
  -- Now count `W` by fibering over metadata `mkey ys = (startsFinset, specs)`!
  let mkey : List (Item d) → Finset ℕ × List (Bool × ℕ × ℕ) := fun ys =>
    (((pieces ys).map Piece.start).toFinset, (pieces ys).map fun pc => (pc.isWd, pc.deg, pc.l))
  have hfib_bound : ∀ μ ∈ W.image mkey,
      ((W.filter fun ys => mkey ys = μ).card : ℝ) ≤
        (D0.words hd ε).choose ^ (2 * q) * Real.exp q := by
    intro μ hμ
    obtain ⟨ys₀, hys₀, rfl⟩ := mem_image.mp hμ
    obtain ⟨-, hpw₀, hpc₀, hdeg₀, hl₀⟩ := hwork_props ys₀ hys₀
    let K_W := (D0.words hd ε).choose
    have hKW1 : 1 ≤ K_W := (D0.words hd ε).choose_spec.1
    have hKW0 : 0 ≤ K_W := zero_le_one.trans hKW1
    have hW3 := (D0.words hd ε).choose_spec.2.1 1 one_pos le_rfl
    let F_ys := W.filter fun ys => mkey ys = mkey ys₀
    let enc : List (Item d) → List (WWord d ⊕ SC.Phi.Rec d) :=
      fun ys => (pieces ys).map fun pc => (encodePiece pc).2
    have hinj : Set.InjOn enc (F_ys : Set (List (Item d))) := by
      intro ys₁ hys₁ ys₂ hys₂ henc
      rw [mem_coe, mem_filter] at hys₁ hys₂
      obtain ⟨hfin₁, hpw₁, -, -, -⟩ := hwork_props ys₁ hys₁.1
      obtain ⟨hfin₂, hpw₂, -, -, -⟩ := hwork_props ys₂ hys₂.1
      have hst_set : ((pieces ys₁).map Piece.start).toFinset = ((pieces ys₂).map Piece.start).toFinset :=
        congrArg Prod.fst (hys₁.2.trans hys₂.2.symm)
      have hst_eq : (pieces ys₁).map Piece.start = (pieces ys₂).map Piece.start :=
        sorted_list_eq_of_toFinset_eq hpw₁ hpw₂ hst_set
      have henc_full : (pieces ys₁).map encodePiece = (pieces ys₂).map encodePiece := by
        have hlen : (pieces ys₁).length = (pieces ys₂).length := by
          have := congrArg List.length hst_eq
          simp only [List.length_map] at this
          exact this
        apply List.ext_getElem (by simp [hlen])
        intro i hi₁ hi₂
        have hi₁' : i < (pieces ys₁).length := by simpa using hi₁
        have hi₂' : i < (pieces ys₂).length := by simpa using hi₂
        have h1 : (pieces ys₁)[i].start = (pieces ys₂)[i].start := by
          have := congrArg (fun l => l[i]?) hst_eq
          simp [hi₁', hi₂'] at this
          exact this
        have h2 : (encodePiece (pieces ys₁)[i]).2 = (encodePiece (pieces ys₂)[i]).2 := by
          have := congrArg (fun l => l[i]?) henc
          simp [enc, hi₁', hi₂'] at this
          exact this
        have hfst : ∀ pc : Piece d, (encodePiece pc).1 = pc.start := fun pc => by
          cases pc <;> rfl
        simp only [List.getElem_map]
        exact Prod.ext (by rw [hfst, hfst, h1]) h2
      have hpc_eq : pieces ys₁ = pieces ys₂ := by
        let dec : ℕ × (WWord d ⊕ SC.Phi.Rec d) → Piece d
          | (s, .inl D) => Piece.wd (D.shift (s : ℤ))
          | (s, .inr D) => Piece.att (recShift (s : ℤ) D)
        have h1 : (pieces ys₁).map (dec ∘ encodePiece) = pieces ys₁ := by
          calc (pieces ys₁).map (dec ∘ encodePiece)
              = (pieces ys₁).map id := List.map_congr_left fun pc hpc => encodePiece_recover ha₀ hg hfin₁ hpc
            _ = pieces ys₁ := List.map_id _
        have h2 : (pieces ys₂).map (dec ∘ encodePiece) = pieces ys₂ := by
          calc (pieces ys₂).map (dec ∘ encodePiece)
              = (pieces ys₂).map id := List.map_congr_left fun pc hpc => encodePiece_recover ha₀ hg hfin₂ hpc
            _ = pieces ys₂ := List.map_id _
        rw [← h1, ← h2, ← List.map_map, ← List.map_map, henc_full]
      exact reconstruct_inj ha₀ hg hfin₁ hfin₂ hpc_eq
    let specs := (pieces ys₀).map fun pc => (pc.isWd, pc.deg, pc.l)
    let setOfSpec : Bool × ℕ × ℕ → Set (WWord d ⊕ SC.Phi.Rec d)
      | (true, k, l) => Sum.inl '' SC.Words.descSet (d := d) g c₁ k l
      | (false, k, l) => Sum.inr '' SC.Words.attSet (d := d) g c₁ k l
    let setList : List (Set (WWord d ⊕ SC.Phi.Rec d)) := specs.map setOfSpec
    have hfin_sets : ∀ A ∈ setList, A.Finite := by
      intro A hA
      obtain ⟨⟨b, k, l⟩, -, rfl⟩ := List.mem_map.mp hA
      cases b with
      | true => exact (hW3 k l).1.1.image _
      | false => exact (hW3 k l).2.1.image _
    have himg_in : ∀ xs ∈ F_ys.image enc, ∃ hlen : xs.length = setList.length,
        ∀ (i : ℕ) (hi : i < setList.length), xs[i]'(hlen ▸ hi) ∈ setList[i] := by
      intro xs hxs
      obtain ⟨ys, hys, rfl⟩ := mem_image.mp hxs
      rw [mem_filter] at hys
      obtain ⟨hfin, -, -, -, -⟩ := hwork_props ys hys.1
      have hsp_eq : (pieces ys).map (fun pc => (pc.isWd, pc.deg, pc.l)) = specs :=
        congrArg Prod.snd hys.2
      have hlen : (pieces ys).length = specs.length := by
        have := congrArg List.length hsp_eq
        simp only [List.length_map] at this
        exact this
      refine ⟨by simp [enc, setList, hlen], fun i hi => ?_⟩
      have hi_sp : i < specs.length := by simpa [setList] using hi
      have hi_ys : i < (pieces ys).length := by omega
      have hspec_i : ((pieces ys)[i].isWd, (pieces ys)[i].deg, (pieces ys)[i].l) = specs[i] := by
        have := congrArg (fun l => l[i]?) hsp_eq
        simp [hi_ys, hi_sp] at this
        exact this
      simp only [enc, setList, List.getElem_map, ← hspec_i]
      have hmem_pc : (pieces ys)[i] ∈ pieces ys := List.getElem_mem hi_ys
      cases hpc_i : (pieces ys)[i] with
      | wd w =>
        simp only [Piece.isWd, Piece.deg, Piece.l, setOfSpec, encodePiece, Set.mem_image]
        refine ⟨descOf w, ?_, rfl⟩
        have hw : w ∈ words ys := by
          rw [words_of_pieces]; exact List.mem_filterMap.mpr ⟨.wd w, hpc_i ▸ hmem_pc, rfl⟩
        exact ⟨a₀.work, ys, w, ha₀, hfin, hw, rfl, rfl, rfl⟩
      | att r' =>
        simp only [Piece.isWd, Piece.deg, Piece.l, setOfSpec, encodePiece, Set.mem_image]
        refine ⟨attDescOf r', ?_, rfl⟩
        have hr' : r' ∈ attached ys := by
          rw [attached_of_pieces]; exact List.mem_filterMap.mpr ⟨.att r', hpc_i ▸ hmem_pc, rfl⟩
        exact ⟨a₀.work, ys, r', ha₀, hfin, hr', rfl, rfl, rfl⟩
    have hcard_le : (F_ys.card : ℝ) ≤ (setList.map fun A => (A.ncard : ℝ)).prod := by
      have heq : F_ys.card = (F_ys.image enc).card := (card_image_of_injOn hinj).symm
      rw [heq]
      exact card_list_in_sets setList hfin_sets (F_ys.image enc) himg_in
    have hprod_le : (setList.map fun A => (A.ncard : ℝ)).prod ≤
        ((pieces ys₀).map fun pc => K_W ^ (1 + pc.deg) * Real.exp (pc.l : ℝ)).prod := by
      simp only [setList, specs, List.map_map, Function.comp_def]
      have hstep : ∀ (pcs : List (Piece d)),
          (pcs.map fun pc => ((setOfSpec (pc.isWd, pc.deg, pc.l)).ncard : ℝ)).prod ≤
            (pcs.map fun pc => K_W ^ (1 + pc.deg) * Real.exp (pc.l : ℝ)).prod := by
        intro pcs
        induction pcs with
        | nil => simp
        | cons pc pcs ih =>
          simp only [List.map_cons, List.prod_cons]
          have h1 : ((setOfSpec (pc.isWd, pc.deg, pc.l)).ncard : ℝ) ≤
              K_W ^ (1 + pc.deg) * Real.exp (pc.l : ℝ) := by
            cases pc with
            | wd w =>
              simp only [Piece.isWd, Piece.deg, Piece.l, setOfSpec]
              have hinj_inl : Function.Injective (Sum.inl : WWord d → WWord d ⊕ SC.Phi.Rec d) :=
                fun _ _ h => Sum.inl.inj h
              rw [Set.ncard_image_of_injective _ hinj_inl]
              simpa [K_W, g, c₁, L₀, plan, D0.layout] using (hW3 w.deg w.l).1.2
            | att r' =>
              simp only [Piece.isWd, Piece.deg, Piece.l, setOfSpec]
              have hinj_inr : Function.Injective (Sum.inr : SC.Phi.Rec d → WWord d ⊕ SC.Phi.Rec d) :=
                fun _ _ h => Sum.inr.inj h
              rw [Set.ncard_image_of_injective _ hinj_inr]
              simpa [K_W, g, c₁, L₀, plan, D0.layout] using (hW3 r'.deg r'.l).2.2
          refine mul_le_mul h1 ih (List.prod_nonneg fun z hz => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; positivity) (by positivity)
      exact hstep (pieces ys₀)
    have hprod_eq : ((pieces ys₀).map fun pc => K_W ^ (1 + pc.deg) * Real.exp (pc.l : ℝ)).prod =
        K_W ^ ((pieces ys₀).length + ((pieces ys₀).map Piece.deg).sum) *
          Real.exp (((pieces ys₀).map Piece.l).sum : ℝ) := by
      generalize pieces ys₀ = pcs
      induction pcs with
      | nil => simp
      | cons pc pcs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
        push_cast
        rw [Real.exp_add, show pcs.length + 1 + (pc.deg + (pcs.map Piece.deg).sum) =
          (1 + pc.deg) + (pcs.length + (pcs.map Piece.deg).sum) by omega, pow_add]
        ring
    have hm_le : (pieces ys₀).length ≤ q := by
      have h1 : (pieces ys₀).length ≤ ((pieces ys₀).map Piece.deg).sum := by
        have haux : ∀ (pcs : List (Piece d)), (∀ pc ∈ pcs, 1 ≤ pc.deg) →
            pcs.length ≤ (pcs.map Piece.deg).sum := by
          intro pcs h; induction pcs with
          | nil => simp
          | cons pc pcs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := h pc List.mem_cons_self
            have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
            omega
        exact haux _ fun pc hpc => (hpc₀ pc hpc).2
      exact h1.trans hdeg₀
    calc (F_ys.card : ℝ)
        ≤ (setList.map fun A => (A.ncard : ℝ)).prod := hcard_le
      _ ≤ ((pieces ys₀).map fun pc => K_W ^ (1 + pc.deg) * Real.exp (pc.l : ℝ)).prod := hprod_le
      _ = K_W ^ ((pieces ys₀).length + ((pieces ys₀).map Piece.deg).sum) *
            Real.exp (((pieces ys₀).map Piece.l).sum : ℝ) := hprod_eq
      _ ≤ K_W ^ (2 * q) * Real.exp q :=
          mul_le_mul (pow_le_pow_right₀ hKW1 (by omega))
            (Real.exp_le_exp.mpr (by exact_mod_cast hl₀))
            (Real.exp_pos _).le (pow_nonneg hKW0 _)
  -- Next bound `(W.image mkey).card ≤ 1024 ^ q`
  have hmeta_card : (W.image mkey).card ≤ 1024 ^ q := by
    let M := W.image mkey
    have hT_sub : M.image Prod.fst ⊆ S_pos.powerset := by
      intro T hT
      obtain ⟨μ, hμ, rfl⟩ := mem_image.mp hT
      obtain ⟨ys, hys, rfl⟩ := mem_image.mp hμ
      rw [mem_powerset]
      intro s hs
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact ((hwork_props ys hys).2.2.1 pc hpc).1
    have hT_card : ∀ T ∈ M.image Prod.fst, T.card ≤ q := by
      intro T hT
      obtain ⟨μ, hμ, rfl⟩ := mem_image.mp hT
      obtain ⟨ys, hys, rfl⟩ := mem_image.mp hμ
      obtain ⟨-, -, hpc, hdeg, -⟩ := hwork_props ys hys
      have hlen : (pieces ys).length ≤ q := by
        have haux : ∀ (pcs : List (Piece d)), (∀ pc ∈ pcs, 1 ≤ pc.deg) →
            pcs.length ≤ (pcs.map Piece.deg).sum := by
          intro pcs h; induction pcs with
          | nil => simp
          | cons pc pcs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := h pc List.mem_cons_self
            have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
            omega
        exact (haux _ fun pc hpc' => (hpc pc hpc').2).trans hdeg
      exact (List.toFinset_card_le _).trans (by simp [hlen])
    have hfib_T : ∀ T ∈ M.image Prod.fst, (M.filter fun μ => μ.1 = T).card ≤ 2 ^ (5 * q + 2) := by
      intro T hT
      let m := T.card
      have hm : m ≤ q := hT_card T hT
      let Comp := univ.filter fun f : Fin m → Fin (q + 1) => ∑ j, (f j).val ≤ q
      let Box := (univ : Finset (Fin m → Bool)) ×ˢ (Comp ×ˢ Comp)
      have hspec_props : ∀ μ ∈ M.filter (fun μ => μ.1 = T),
          μ.2.length = m ∧ (μ.2.map fun s => s.2.1).sum ≤ q ∧ (μ.2.map fun s => s.2.2).sum ≤ q := by
        intro μ hμ
        rw [mem_filter] at hμ
        obtain ⟨ys, hys, rfl⟩ := mem_image.mp hμ.1
        obtain ⟨-, hpw, -, hdeg, hl⟩ := hwork_props ys hys
        have hnd : ((pieces ys).map Piece.start).Nodup := hpw.imp ne_of_lt
        have hcard_eq : ((pieces ys).map Piece.start).toFinset.card = (pieces ys).length := by
          rw [List.toFinset_card_of_nodup hnd, List.length_map]
        have hmeq : m = (pieces ys).length := by
          show T.card = (pieces ys).length
          rw [← hμ.2, hcard_eq]
        refine ⟨by simp [mkey, hmeq], ?_, ?_⟩
        · simpa [mkey, List.map_map, Function.comp_def] using hdeg
        · simpa [mkey, List.map_map, Function.comp_def] using hl
      let encM : (Finset ℕ × List (Bool × ℕ × ℕ)) →
          (Fin m → Bool) × (Fin m → Fin (q + 1)) × (Fin m → Fin (q + 1)) := fun μ =>
        (fun j => (μ.2.getD j.val (false, 0, 0)).1,
         fun j => if h : (μ.2.getD j.val (false, 0, 0)).2.1 < q + 1 then
           ⟨(μ.2.getD j.val (false, 0, 0)).2.1, h⟩ else ⟨0, Nat.succ_pos _⟩,
         fun j => if h : (μ.2.getD j.val (false, 0, 0)).2.2 < q + 1 then
           ⟨(μ.2.getD j.val (false, 0, 0)).2.2, h⟩ else ⟨0, Nat.succ_pos _⟩)
      have hmap : Set.MapsTo encM (M.filter fun μ => μ.1 = T) Box := by
        intro μ hμ
        obtain ⟨hlen, hdeg, hl⟩ := hspec_props μ hμ
        have hget : ∀ j : Fin m, μ.2.getD j.val (false, 0, 0) = μ.2[j.val]'(by omega) := fun j => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hle_deg : ∀ j : Fin m, (μ.2[j.val]'(by omega)).2.1 ≤ q := fun j =>
          (List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)).trans hdeg
        have hle_l : ∀ j : Fin m, (μ.2[j.val]'(by omega)).2.2 ≤ q := fun j =>
          (List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)).trans hl
        have hsum_fin : ∀ (f : Bool × ℕ × ℕ → ℕ),
            ∑ j : Fin m, f (μ.2[j.val]'(by omega)) = (μ.2.map f).sum := by
          intro f
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro i hi₁ hi₂
          simp
        simp only [mem_coe, Box, Comp, mem_product, mem_univ, true_and, mem_filter, encM]
        refine ⟨?_, ?_⟩
        · have : ∑ j : Fin m, (if h : (μ.2.getD j.val (false, 0, 0)).2.1 < q + 1 then
              ⟨(μ.2.getD j.val (false, 0, 0)).2.1, h⟩ else (⟨0, Nat.succ_pos _⟩ : Fin (q + 1))).val =
              ∑ j : Fin m, (μ.2[j.val]'(by omega)).2.1 := by
            refine sum_congr rfl fun j _ => ?_
            rw [hget j, dif_pos (Nat.lt_succ_of_le (hle_deg j))]
          rw [this, hsum_fin (fun s => s.2.1)]
          exact hdeg
        · have : ∑ j : Fin m, (if h : (μ.2.getD j.val (false, 0, 0)).2.2 < q + 1 then
              ⟨(μ.2.getD j.val (false, 0, 0)).2.2, h⟩ else (⟨0, Nat.succ_pos _⟩ : Fin (q + 1))).val =
              ∑ j : Fin m, (μ.2[j.val]'(by omega)).2.2 := by
            refine sum_congr rfl fun j _ => ?_
            rw [hget j, dif_pos (Nat.lt_succ_of_le (hle_l j))]
          rw [this, hsum_fin (fun s => s.2.2)]
          exact hl
      have hinjM : Set.InjOn encM (M.filter fun μ => μ.1 = T) := by
        intro μ₁ hμ₁ μ₂ hμ₂ heq
        obtain ⟨hlen₁, hdeg₁, hl₁⟩ := hspec_props μ₁ hμ₁
        obtain ⟨hlen₂, hdeg₂, hl₂⟩ := hspec_props μ₂ hμ₂
        have hf1 : μ₁.1 = μ₂.1 := (mem_filter.mp hμ₁).2.trans (mem_filter.mp hμ₂).2.symm
        apply Prod.ext hf1
        apply List.ext_getElem (by omega)
        intro i hi₁ hi₂
        let j : Fin m := ⟨i, by omega⟩
        have hget1 : μ₁.2.getD i (false, 0, 0) = μ₁.2[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
        have hget2 : μ₂.2.getD i (false, 0, 0) = μ₂.2[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
        have hd1 : μ₁.2[i].2.1 < q + 1 := Nat.lt_succ_of_le
          ((List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi₁, rfl⟩)).trans hdeg₁)
        have hd2 : μ₂.2[i].2.1 < q + 1 := Nat.lt_succ_of_le
          ((List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi₂, rfl⟩)).trans hdeg₂)
        have hl1' : μ₁.2[i].2.2 < q + 1 := Nat.lt_succ_of_le
          ((List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi₁, rfl⟩)).trans hl₁)
        have hl2' : μ₂.2[i].2.2 < q + 1 := Nat.lt_succ_of_le
          ((List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi₂, rfl⟩)).trans hl₂)
        have he1 := congrFun (congrArg Prod.fst heq) j
        have he2 := congrArg Fin.val (congrFun (congrArg (fun p => p.2.1) heq) j)
        have he3 := congrArg Fin.val (congrFun (congrArg (fun p => p.2.2) heq) j)
        simp only [encM, j, hget1, hget2, hd1, hd2, hl1', hl2', dite_true] at he1 he2 he3
        exact Prod.ext he1 (Prod.ext he2 he3)
      calc (M.filter fun μ => μ.1 = T).card
          ≤ Box.card := card_le_card_of_injOn encM hmap hinjM
        _ = 2 ^ m * (Comp.card * Comp.card) := by simp [Box, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ 2 ^ m * (2 ^ (m + q + 1) * 2 ^ (m + q + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_compositions_le m q) (card_compositions_le m q))
        _ = 2 ^ (3 * m + 2 * q + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (5 * q + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc M.card
        = ∑ T ∈ M.image Prod.fst, (M.filter fun μ => μ.1 = T).card := by
            rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := M.image Prod.fst)
              (fun μ hμ => mem_image_of_mem _ hμ)]
      _ ≤ ∑ _T ∈ M.image Prod.fst, 2 ^ (5 * q + 2) := sum_le_sum hfib_T
      _ = (M.image Prod.fst).card * 2 ^ (5 * q + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ S_pos.powerset.card * 2 ^ (5 * q + 2) := Nat.mul_le_mul_right _ (card_le_card hT_sub)
      _ = 2 ^ S_pos.card * 2 ^ (5 * q + 2) := by rw [card_powerset]
      _ ≤ 2 ^ (q + 2) * 2 ^ (5 * q + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hS_card)
      _ = 2 ^ (6 * q + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (10 * q) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ = 1024 ^ q := by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_mul]
  -- Combine fiber bound and metadata count, then compare to `balance hd ε h ^ q`!
  have hW_card : (W.card : ℝ) ≤ (1024 * Real.exp 1 * (D0.words hd ε).choose ^ 2) ^ q := by
    have hsum : (W.card : ℝ) = ∑ μ ∈ W.image mkey, ((W.filter fun ys => mkey ys = μ).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (f := mkey) (t := W.image mkey)
        (fun ys hys => mem_image_of_mem _ hys)
    rw [hsum]
    calc ∑ μ ∈ W.image mkey, ((W.filter fun ys => mkey ys = μ).card : ℝ)
        ≤ ∑ _μ ∈ W.image mkey, ((D0.words hd ε).choose ^ (2 * q) * Real.exp q) := sum_le_sum hfib_bound
      _ = ((W.image mkey).card : ℝ) * ((D0.words hd ε).choose ^ (2 * q) * Real.exp q) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((1024 ^ q : ℕ) : ℝ) * ((D0.words hd ε).choose ^ (2 * q) * Real.exp q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmeta_card)
            (mul_nonneg (pow_nonneg (zero_le_one.trans (D0.words hd ε).choose_spec.1) _) (Real.exp_pos _).le)
      _ = (1024 * Real.exp 1 * (D0.words hd ε).choose ^ 2) ^ q := by
          push_cast
          rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_one]
          ring
  refine hW_card.trans (pow_le_pow_left₀ (by have := (D0.words hd ε).choose_spec.1; positivity) ?_ q)
  have hA18 : 18 ≤ Budget.base hd ε h := Budget.eighteen hd ε h
  have hA1 : 1 ≤ Budget.base hd ε h := Budget.base_one hd ε h
  have hKW : (D0.words hd ε).choose ≤ Budget.base hd ε h := kw_le_base hd ε h
  have hKW0 : 0 ≤ (D0.words hd ε).choose := zero_le_one.trans (D0.words hd ε).choose_spec.1
  have hce : (1024 : ℝ) * Real.exp 1 ≤ Budget.base hd ε h ^ 3 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h18 : (1024 : ℝ) * 3 ≤ (18 : ℝ) ^ 3 := by norm_num
    calc (1024 : ℝ) * Real.exp 1 ≤ 1024 * 3 := by linarith
      _ ≤ 18 ^ 3 := h18
      _ ≤ Budget.base hd ε h ^ 3 := pow_le_pow_left₀ (by norm_num) hA18 3
  calc (1024 : ℝ) * Real.exp 1 * (D0.words hd ε).choose ^ 2
      ≤ Budget.base hd ε h ^ 3 * Budget.base hd ε h ^ 2 :=
        mul_le_mul hce (pow_le_pow_left₀ hKW0 hKW 2) (by positivity) (by positivity)
    _ = Budget.base hd ε h ^ 5 := by rw [← pow_add]
    _ ≤ P25.SourceCount.balance hd ε h := by
        unfold P25.SourceCount.balance
        exact pow_le_pow_right₀ hA1 (contour_room hd ε)

end Cardinality

end Configs
end CritFPTAS.CA1V2J.P25.altAgy
end
