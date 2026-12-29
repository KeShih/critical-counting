import CritFPTAS.CA1V2_P16_alt_agy_OptPolicy
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand
import CritFPTAS.CA1V2_P12_alt_codex_Layer
import CritFPTAS.CA1V2_P12_alt_codex_Pay

/-!
# CA-1 v2, P16 (`altAgy`). Cutoff-Free Profile Counting and Convergent Optional Series

Lifts `P12.altCodex`'s fixed-work route counting (`count_routes`), replay bound (`good_move`,
`initial_norm`), and skeleton price (`pay`, `mass_le`, `skelSum_le`) to arbitrary free
single-part `.D` placements `(idx, I)` from `P21.Occurrence.isolated L₀ p x`, with NO
`I.cost ≤ H p x` truncation cutoff and indexed directly by issuing time `tmark = j`:

1. **`FreeIso` extraction & profile (`free_one_part`, `free_has_profile`, `free_bounds`)**:
   Extracts the unique block, clean replay, `P12.FitsProfile I z`, `Interior`, `degTotal I.intrinsic = k`,
   and `(I.recd.base.pad).card ≤ G + (D0.span + 2g + 4) * k + l + g + 1`.
2. **Fixed-`tmark` route counting (`free_work_eq_of_tmark_profile`, `free_count_routes_tmark`)**:
   Fixing `tmark = j` and `z ∈ P12.profiles hd ε h k l G` uniquely determines `words a.work`,
   so at most `P12.altCodex.routeCount hd Q ε h k z` indices `idx ∈ indices L₀ p x ∅` realize `(j, z)`.
3. **Cutoff-free directional replay bound (`free_replay_cap`)**:
   `‖D9.replay L₀ p x w η true I‖ ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l`.
4. **Unconditional rate inequalities & convergent triple series (`tube_le_deltaW_half`,
   `tube_le_kappa''_half`, `optLRate_lt_one`, `optGRate_lt_one`, `profile_weighted_sum_le`,
   `triple_geom_sum_le`)**:
   Proves convergence of the full `(k ≥ 1, l ≥ 0, G ≥ 0)` profile sum at all `d ≥ 2, ε > 0`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Cutoff-free `FreeIso` extraction, degree identity, and replay bound -/

section FreeIsoCount
variable {d m : ℕ}

/-- A single-part non-wall placement from the empty-permanent isolated replays `indices L p x ∅`,
with NO `I.cost ≤ H p x` cutoff. -/
def FreeIso (L : Plan d) (p : Par) (x : Instc d)
    (idx : P21.Path.Index d x.t) (I : Part d x.t) : Prop :=
  idx ∈ P21.Path.indices L p x ∅ ∧
    [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx) ∧
    I.recd.base.tkind ≠ .wall

private def RecPosOK' {d : ℕ} (r : SC.Phi.Rec d) : Prop :=
  r.s ≤ r.e ∧ ∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e

private def WordPosOK' {d : ℕ} (w : WWord d) : Prop :=
  RecPosOK' w.toRec ∧ w.StPos

private lemma wordPosOK'_of_inv_wi {g : ℕ} {c : List (Item d)} {w : WWord d}
    (hI : Inv g c) (hW : ∀ u ∈ SC.Phi.words c, SC.Phi.N.lemmaN_WI u)
    (hw : w ∈ SC.Phi.words c) : WordPosOK' w := by
  have hmem : Item.wd w ∈ c := SC.Phi.N.lemmaN_mem_words.mp hw
  exact ⟨⟨hI.lohi (Item.wd w) hmem, (hW w hw).1.2.1⟩, (hI.pos w hw).2⟩

private lemma toNat_add_shift' {a : ℕ} {δ₁ δ₂ : ℤ} (h1 : 0 ≤ (a : ℤ) + δ₁) :
    (((a : ℤ) + δ₁).toNat + δ₂).toNat = ((a : ℤ) + (δ₁ + δ₂)).toNat := by
  rw [Int.toNat_of_nonneg h1, add_assoc]

private lemma recShift_add' (δ₁ δ₂ : ℤ) {r : SC.Phi.Rec d} (hr : RecPosOK' r)
    (h1 : 0 ≤ (r.s : ℤ) + δ₁) :
    recShift δ₂ (recShift δ₁ r) = recShift (δ₁ + δ₂) r := by
  cases r with
  | mk s e N osp deg l jn sc stg rn hist wint =>
      rcases hr with ⟨hse, hwi⟩
      dsimp only at h1 hse hwi
      simp only [recShift, List.map_map, SC.Phi.Rec.mk.injEq, true_and]
      refine ⟨toNat_add_shift' h1, toNat_add_shift' (by omega), ?_⟩
      refine List.map_congr_left fun I hI => ?_
      obtain ⟨hI1, hI2, -⟩ := hwi I hI
      exact Prod.ext (toNat_add_shift' (by omega)) (toNat_add_shift' (by omega))

private lemma side_shift_add' (δ₁ δ₂ : ℤ) {s : Side d} (h1 : 0 ≤ (s.piv : ℤ) + δ₁) :
    (s.shift δ₁).shift δ₂ = s.shift (δ₁ + δ₂) := by
  cases s
  simp only [Side.shift, Side.mk.injEq, and_true]
  exact toNat_add_shift' h1

private lemma wword_shift_add' (δ₁ δ₂ : ℤ) {w : WWord d} (hw : WordPosOK' w)
    (h1 : 0 ≤ (w.s : ℤ) + δ₁) :
    (w.shift δ₁).shift δ₂ = w.shift (δ₁ + δ₂) := by
  rcases w with ⟨r, st, mk⟩
  change 0 ≤ (r.s : ℤ) + δ₁ at h1
  obtain ⟨hr, hsp⟩ := hw
  show WWord.mk (recShift δ₂ (recShift δ₁ r)) ((st.shift δ₁).shift δ₂) mk =
    WWord.mk (recShift (δ₁ + δ₂) r) (st.shift (δ₁ + δ₂)) mk
  congr 1
  · exact recShift_add' δ₁ δ₂ hr h1
  · unfold WWord.StPos at hsp
    cases st with
    | U1 x => dsimp only at hsp; simp only [WSt.shift, side_shift_add' δ₁ δ₂ (s := x) (by omega)]
    | U2 i Lf => dsimp only at hsp; simp only [WSt.shift, toNat_add_shift' (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | U3 x i =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add' δ₁ δ₂ (s := x) (by omega),
          toNat_add_shift' (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | CO x y =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add' δ₁ δ₂ (s := x) (by omega),
          side_shift_add' δ₁ δ₂ (s := y) (by omega)]
    | CP x => dsimp only at hsp; simp only [WSt.shift, side_shift_add' δ₁ δ₂ (s := x) (by omega)]
    | CD i => dsimp only at hsp; simp only [WSt.shift, toNat_add_shift' (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]

private lemma restore' {w : WWord d} (hw : WordPosOK' w) : (descOf w).shift w.s = w := by
  unfold descOf
  rw [wword_shift_add' _ _ hw (by omega), neg_add_cancel]
  rcases w with ⟨⟨s, e, N, b, c, l, j, m, f, a, r, z⟩, st, mk⟩
  have side (x : Side d) : x.shift 0 = x := by cases x; simp [Side.shift]
  have st0 : st.shift 0 = st := by cases st <;> simp [WSt.shift, side]
  simp [WWord.shift, st0]

private lemma desc_pivot' {v : WWord d} (hv : WordPosOK' v) :
    P12.pivot (descOf v) + v.s = P12.pivot v := by
  have hp := hv.2
  unfold WWord.StPos at hp
  cases hs : v.st <;> simp [P12.pivot, descOf, WWord.shift, hs, WSt.shift, WSt.cdPiv] at hp ⊢
  omega

private lemma restore_pivot' {v u : WWord d} (hv : WordPosOK' v) (hu : WordPosOK' u)
    (hp : P12.pivot v = P12.pivot u) (hdsc : descOf v = descOf u) : v = u := by
  have h1 := desc_pivot' hv
  have h2 := desc_pivot' hu
  rw [hp, hdsc] at h1
  have hs : v.s = u.s := Nat.add_left_cancel (h1.trans h2.symm)
  exact (restore' hv).symm.trans (by rw [hdsc, hs]; exact restore' hu)

private lemma restore_list' {vs us : List (WWord d)}
    (hv : ∀ w ∈ vs, WordPosOK' w) (hu : ∀ w ∈ us, WordPosOK' w)
    (he : vs.map P12.pivot = us.map P12.pivot) (hdsc : vs.map descOf = us.map descOf) :
    vs = us := by
  induction vs generalizing us with
  | nil => simpa using he.symm
  | cons v vs ih =>
    cases us with
    | nil => simp at he
    | cons u us =>
      simp only [List.map_cons, List.cons.injEq] at he hdsc
      exact congrArg₂ List.cons
        (restore_pivot' (hv v List.mem_cons_self) (hu u List.mem_cons_self) he.1 hdsc.1)
        (ih (fun _ h => hv _ (List.mem_cons_of_mem _ h))
          (fun _ h => hu _ (List.mem_cons_of_mem _ h)) he.2 hdsc.2)

private lemma gaps_injective' {j : ℕ} {s t : List ℕ}
    (hs : (s ++ [j]).Pairwise (· < ·)) (ht : (t ++ [j]).Pairwise (· < ·))
    (hgap : P12.gaps j s = P12.gaps j t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [P12.gaps]
  | cons a s ih =>
    cases t with
    | nil => simp [P12.gaps] at hgap
    | cons b t =>
      have he := (P12.gaps_spec j _ hs).2.2
      have he' := (P12.gaps_spec j _ ht).2.2
      simp only [List.cons_append, List.pairwise_cons] at hs ht
      have ha := hs.1 j (by simp)
      have hb := ht.1 j (by simp)
      rw [hgap, he'] at he
      simp only [List.head?_cons, Option.getD_some] at he
      exact congrArg₂ List.cons (by omega) (ih hs.2 ht.2 (List.cons.inj hgap).2)

private lemma final_pos' {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ finals L p x ∅) :
    ∀ v ∈ SC.Phi.words a.work, WordPosOK' v := by
  have hi := (P23.sentinel_valid L p x (n := rounds L p x ∅) hr hg ha).1
  obtain ⟨hs, he⟩ := P23.sentinel_reach L p x (n := rounds L p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hok := P3.initial_ok hs hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  exact fun _ hv => wordPosOK'_of_inv_wi hi
    (SC.Phi.N.lemmaN_reach SC.Phi.N.lemmaI hok hg he) hv

private lemma split_block_free {L : Plan d} {p : Par} {x : Instc d} {a : Replay d x.t}
    {I : Part d x.t} (hc : [I] ∈ split L p x a) :
    ∃ B, [B] ∈ D4.group L.block.g a a.work [] ∧ I.hist = D4.restrictTo L.block.g p.R a B := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc
  obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hc
  have he := P12.menu_hist L p x (mem_toList.mp (List.mem_filter.mp hm).1)
  have hl := congrArg List.length he
  simp only [List.length_map, List.length_singleton] at hl
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp hl.symm
  exact ⟨B, hbs, (List.cons.inj he).1⟩

/-- Structural decomposition of any cutoff-free `FreeIso` placement. -/
theorem free_one_part {L : Plan d} {p : Par} {x : Instc d}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} {I : Part d x.t} (hF : FreeIso L p x idx I) :
    let a := P21.Path.replayAt L p x ∅ idx
    ∃ (B : D4.Block d) (v : WWord d),
      a ∈ finals L p x ∅ ∧
      [B] ∈ D4.group L.block.g a a.work [] ∧
      B.terminal = .wd v ∧
      I.hist = D4.restrictTo L.block.g p.R a B ∧
      D4.terminal I.hist = .wd v ∧
      D4.stretch I.hist = B.stretch ∧
      SC.Phi.words a.work = B.stretch ++ [v] ∧
      I.recd.base.term = v.toRec ∧
      I.recd.base.str = B.stretch.map WWord.toRec ∧
      I.recd.base.strPiv = B.stretch.map P12.pivot ∧
      I.recd.base.tmark = P12.pivot v ∧
      (∀ u ∈ B.stretch, u.st.cdPiv.isSome) ∧
      P23.Clean a ∧
      (∀ i ∈ D2.support p.R a.src, ∃ u ∈ SC.Phi.words a.work, i ∈ Icc u.s u.e) ∧
      ((B.stretch.map P12.pivot) ++ [P12.pivot v]).Pairwise (· < ·) := by
  dsimp only
  let a := P21.Path.replayAt L p x ∅ idx
  have ha : a ∈ finals L p x ∅ := P12.altCodex.final_at hF.1
  obtain ⟨B, hB, hhist⟩ := split_block_free hF.2.1
  obtain ⟨v, hv, he, hstr₀, hterm₀, hpiv, hmark⟩ := P12.split_marks hF.2.1 List.mem_cons_self hF.2.2
  have htermB : B.terminal = .wd v := by
    rw [hhist] at hv
    change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _ at hv
    simpa using hv
  have hstr : D4.stretch I.hist = B.stretch := by
    rw [hhist]
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [SC.Phi.words, List.filterMap_map]
  obtain ⟨hw, hcd, hclean, hcov⟩ := P23.single_free hd L p x hr hg ha hB htermB
  obtain ⟨_, l, r, hseg⟩ := P21.split_segment hF.2.1 List.mem_cons_self hF.2.2
  rw [he] at hseg
  have ha' := (P23.sentinel_valid L p x (n := rounds L p x ∅) hr hg ha).1
  have hord := P12.pivot_order ha' hseg
  rw [hstr, List.map_append, List.map_singleton] at hord
  rw [hstr] at hstr₀ hpiv
  exact ⟨B, v, ha, hB, htermB, hhist, hv, hstr, hw, hterm₀, hstr₀, hpiv, hmark, hcd, hclean, hcov, hord⟩

private lemma support_window' {g t : ℕ} {ys : List (Item d)}
    (hi : Inv g ys) (ht : ∀ y ∈ ys, y.hi ≤ t) {i : ℕ}
    (hm : ∃ w ∈ SC.Phi.words ys, i ∈ Icc w.s w.e) : g < i ∧ i + g < t := by
  obtain ⟨w, hw, h⟩ := hm
  have hv := SC.Phi.N.lemmaN_mem_words.mp hw
  obtain ⟨l, r⟩ := mem_Icc.mp h
  have hh := P3.separated hi.gap hi.lohi
  constructor
  · obtain ⟨a, b, c, he⟩ := hi.head
    obtain ⟨u, hu⟩ := List.head?_eq_some_iff.mp he
    rw [hu] at hh hv
    have h₁ : b + g < w.s := (List.pairwise_cons.mp hh).1 (.wd w) (by simpa using hv)
    omega
  · obtain ⟨a, b, c, he⟩ := hi.last
    obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp he
    have hb : b ≤ t := ht (.ob a b c) (by rw [hu]; simp)
    have hab : a ≤ b := hi.lohi (.ob a b c) (by rw [hu]; simp)
    rw [hu] at hh hv
    have h₁ : w.e + g < a := (List.pairwise_append.mp hh).2.2
      (.wd w) (by simpa using hv) (.ob a b c) List.mem_cons_self
    omega

private lemma obstacles_old' {L : Plan d} {p : Par} {x : Instc d}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {f : ℕ} {a : Replay d x.t}
    (ha : a ∈ P23.sentinel L p x f) (hc : P23.Clean a)
    {l r : ℕ} {att : List (SC.Phi.Rec d)} (hm : Item.ob l r att ∈ a.work) :
    Item.ob l r att ∈ (start L p x ∅ a.src).work := by
  induction f generalizing a with
  | zero =>
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    exact hm
  | succ f ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨m, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hmove : m ∈ D3.moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc', v, hv⟩ := P23.clean_advance hg hi hmove hn ht hc
      let layer : D3.Layer d := ⟨b.work, fun _ _ => 0, []⟩
      apply ih hb hc'
      rcases P3.Cut.old_or_result (l := layer) hmove hm with h | h
      · exact h
      · rw [hv] at h; contradiction
    · rw [List.mem_singleton.mp h] at hc hm ⊢
      exact ih hb hc hm

private lemma only_words' {ys : List (Item d)}
    (h : ∀ l r att, Item.ob l r att ∉ ys) : ys = (SC.Phi.words ys).map Item.wd := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob l r att => exact (h l r att List.mem_cons_self).elim
    | wd w =>
      exact congrArg (List.cons (.wd w)) (ih fun _ _ _ hp => h _ _ _ (List.mem_cons_of_mem _ hp))

private lemma sentinel_form' {g t : ℕ} {ys : List (Item d)} (hi : Inv g ys)
    (hw : SC.Phi.words ys ≠ [])
    (ho : ∀ l r att, Item.ob l r att ∈ ys →
      (l = 0 ∧ r = 0 ∧ att = []) ∨ (l = t ∧ r = t ∧ att = [])) :
    ys = .ob 0 0 [] :: ((SC.Phi.words ys).map Item.wd ++ [.ob t t []]) := by
  obtain ⟨a, b, c, hh⟩ := hi.head
  obtain ⟨u, hu⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨a', b', c', hl⟩ := hi.last
  have hsep := P3.separated hi.gap hi.lohi
  rw [hu] at hw hl hsep ho ⊢
  have hne : u ≠ [] := by rintro rfl; exact hw rfl
  rw [List.getLast?_cons_of_ne_nil hne] at hl
  obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp hl
  rw [hv] at hsep ho ⊢
  have h₁ := ho a b c List.mem_cons_self
  have h₂ := ho a' b' c' (by simp)
  obtain ⟨ha, hv'⟩ := List.pairwise_cons.mp hsep
  have hab : b + g < a' := ha (.ob a' b' c') (by simp)
  obtain ⟨rfl, rfl, rfl⟩ := h₁.resolve_right (by omega)
  obtain ⟨ea, eb, ec⟩ := h₂.resolve_left (by omega)
  subst a' b' c'
  have he := only_words' (ys := v) (by
    intro l r att hm
    have hy := ho l r att (by simp [hm])
    have hy₁ : 0 + g < l := ha (.ob l r att) (by simp [hm])
    have hy₂ : r + g < t :=
      (List.pairwise_append.mp hv').2.2 _ hm (.ob t t []) List.mem_cons_self
    omega)
  simp only [SC.Phi.words, List.filterMap_cons, List.filterMap_append, List.filterMap_nil,
    List.append_nil]
  exact congrArg (fun w => Item.ob 0 0 [] :: (w ++ [.ob t t []])) he

/-- Every cutoff-free `FreeIso` placement has a normalized `P12.Profile` at `(kDeg, lCont, Gst)`
with `1 ≤ kDeg`. -/
theorem free_has_profile (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} {I : Part d x.t}
    (hF : FreeIso (plan hd Q ε h) p x idx I) :
    1 ≤ I.recd.base.kDeg ∧
      ∃ z ∈ P12.profiles hd ε h I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst,
        P12.FitsProfile I z := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  have ha : a ∈ finals L₀ p x ∅ := P12.altCodex.final_at hF.1
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨hm, hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : L₀.block.g + 2 ≤ L₀.block.c1WL := by
    change L₀.block.g + 2 ≤ 4 * (d + 1) + L₀.block.g; omega
  have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  obtain ⟨he, l, r, hseg⟩ := P21.split_segment hF.2.1 List.mem_cons_self hF.2.2
  have hdesc : ∀ u ∈ SC.Phi.words I.hist.work, descOf u ∈ P12.descriptions hd ε h u.deg u.l := by
    intro u hu
    apply (P12.describes hd ε h).mpr
    refine ⟨_, a.work, u, hinit, P21.final_of_reach hinit hg hreach he, ?_, rfl, rfl, rfl⟩
    rw [hseg]
    simp only [SC.Phi.words, List.filterMap_append, List.mem_append]
    exact Or.inl (Or.inr hu)
  obtain ⟨z, hz, hfit⟩ := P12.fibre_profile hin hF.2.1 hF.2.2 hd ε h hdesc
  have hk1 : 1 ≤ I.recd.base.kDeg := by
    obtain ⟨B, v, _, _, _, _, hti, _, _, hterm, _, _, _, _, _, _, _⟩ :=
      free_one_part hd hr hg hF
    have hv_mem : v ∈ SC.Phi.words I.hist.work := by
      obtain ⟨u, hu, hwk, _, _, _, _⟩ := P12.split_marks hF.2.1 List.mem_cons_self hF.2.2
      rw [hwk]
      have : u = v := Item.wd.inj (hu.symm.trans hti)
      subst this
      simp [SC.Phi.words, List.filterMap_map]
    obtain ⟨c, f, w0, hinit0, hfin0, hw0, hdeg0, _, _⟩ :=
      (P12.describes hd ε h).mp (hdesc v hv_mem)
    have hv1 : 1 ≤ v.deg := hdeg0 ▸ ((lemmaC_bound hinit0 hg hfin0).1 w0 hw0).2
    unfold IRec.kDeg
    rw [hterm]
    omega
  exact ⟨hk1, z, hz, hfit⟩

/-- Exact degree conservation on `FreeIso`: `degTotal (a.src.degree p.R) = grades (start ...).work`. -/
private lemma degTotal_eq_grades_of_interior {g R t : ℕ} (hg : 1 ≤ g) (ht : g + 1 < t)
    {r : P3.Cut.Recipe d t} (hv : r.Valid) (hint : P12.altCodex.Interior g R r) :
    degTotal (r.src.degree R) = grades (D2.beginReplay g R ∅ r.src).work := by
  classical
  have hcov := P12.altCodex.cells_cover hg ht hv hint
  have hwk := P12.altCodex.cells_work hg ht hv hint
  have hsp_pw : (cells g R r).Pairwise fun a b => a.2 < b.1 := by
    have hsep : (D2.spans g t (D2.support R r.src ∪ P12.altCodex.guards t)).Pairwise
        fun a b => a.2 + g < b.1 := by
      have hU : ∀ i ∈ D2.support R r.src ∪ P12.altCodex.guards t, i ≤ t := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact P3.support_bound hv.mem i hi
        · simp [P12.altCodex.guards] at hi; rcases hi with rfl | rfl <;> omega
      exact P3.spans_separated hU g
    have hsub : (cells g R r).Sublist (D2.spans g t (D2.support R r.src ∪ P12.altCodex.guards t)) := by
      unfold cells
      exact (List.dropLast_sublist _).trans (List.tail_sublist _)
    exact (hsep.sublist hsub).imp fun h => by omega
  have hdisj : ∀ (zs : List D2.Span), zs.Pairwise (fun a b => a.2 < b.1) →
      ∀ (S : Finset ℕ) (f : ℕ → ℕ),
        (∀ i ∈ S, ∃ z ∈ zs, i ∈ Icc z.1 z.2) →
        (zs.map fun z => ∑ i ∈ S.filter (fun i => i ∈ Icc z.1 z.2), f i).sum =
          ∑ i ∈ S, f i := by
    intro zs hpw S f hc
    induction zs generalizing S with
    | nil =>
      have hSe : S = ∅ := eq_empty_of_forall_notMem fun i hi => by
        obtain ⟨_, hm, _⟩ := hc i hi; cases hm
      simp [hSe]
    | cons z zs ih =>
      obtain ⟨hz_lt, hpw'⟩ := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ Icc z.1 z.2) f).symm
      rw [hsplit]
      congr 1
      have hfilt_eq : ∀ z' ∈ zs,
          (S.filter (fun i => i ∉ Icc z.1 z.2)).filter (fun i => i ∈ Icc z'.1 z'.2) =
            S.filter (fun i => i ∈ Icc z'.1 z'.2) := by
        intro z' hz'
        ext i
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hiS, _⟩, hiz'⟩; exact ⟨hiS, hiz'⟩
        · rintro ⟨hiS, hiz'⟩
          have hlt := hz_lt z' hz'
          exact ⟨⟨hiS, fun hiz => by omega⟩, hiz'⟩
      have hmap : zs.map (fun z' => ∑ i ∈ S.filter (fun i => i ∈ Icc z'.1 z'.2), f i) =
          zs.map (fun z' => ∑ i ∈ (S.filter (fun i => i ∉ Icc z.1 z.2)).filter
            (fun i => i ∈ Icc z'.1 z'.2), f i) :=
        List.map_congr_left fun z' hz' => by rw [hfilt_eq z' hz']
      rw [hmap]
      refine ih hpw' (S.filter fun i => i ∉ Icc z.1 z.2) fun i hi => ?_
      obtain ⟨hiS, hni⟩ := mem_filter.mp hi
      obtain ⟨z', hz', hiz'⟩ := hc i hiS
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact (hni hiz').elim
      · exact ⟨z', hz', hiz'⟩
  have hraw : ((cells g R r).map fun z => ((D2.raw R r.src).filter fun q => q - R ∈ Icc z.1 z.2).card).sum =
      (D2.raw R r.src).card := by
    have hdisj_raw : ∀ (zs : List D2.Span), zs.Pairwise (fun a b => a.2 < b.1) →
        ∀ (S : Finset ℕ), (∀ q ∈ S, ∃ z ∈ zs, q - R ∈ Icc z.1 z.2) →
          (zs.map fun z => (S.filter fun q => q - R ∈ Icc z.1 z.2).card).sum = S.card := by
      intro zs hpw S hc
      induction zs generalizing S with
      | nil =>
        have hSe : S = ∅ := eq_empty_of_forall_notMem fun q hq => by
          obtain ⟨_, hm, _⟩ := hc q hq; cases hm
        simp [hSe]
      | cons z zs ih =>
        obtain ⟨hz_lt, hpw'⟩ := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.sum_cons]
        rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun q => q - R ∈ Icc z.1 z.2)]
        congr 1
        have hfeq : ∀ z' ∈ zs,
            (S.filter fun q => ¬ q - R ∈ Icc z.1 z.2).filter (fun q => q - R ∈ Icc z'.1 z'.2) =
              S.filter fun q => q - R ∈ Icc z'.1 z'.2 := by
          intro z' hz'; ext q; simp only [mem_filter, mem_Icc]
          have hlt := hz_lt z' hz'
          constructor
          · rintro ⟨⟨hq, _⟩, hqz'⟩; exact ⟨hq, hqz'⟩
          · rintro ⟨hq, hqz'⟩; exact ⟨⟨hq, fun hqz => by omega⟩, hqz'⟩
        have hmap : zs.map (fun z' => (S.filter fun q => q - R ∈ Icc z'.1 z'.2).card) =
            zs.map (fun z' => ((S.filter fun q => ¬ q - R ∈ Icc z.1 z.2).filter
              fun q => q - R ∈ Icc z'.1 z'.2).card) :=
          List.map_congr_left fun z' hz' => by rw [hfeq z' hz']
        rw [hmap]
        refine ih hpw' _ fun q hq => ?_
        obtain ⟨hqS, hnq⟩ := mem_filter.mp hq
        obtain ⟨z', hz', hqz'⟩ := hc q hqS
        rcases List.mem_cons.mp hz' with rfl | hz'
        · exact (hnq hqz').elim
        · exact ⟨z', hz', hqz'⟩
    refine hdisj_raw (cells g R r) hsp_pw (D2.raw R r.src) fun q hq => hcov (q - R) ?_
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hq)))
  have hax (b : Bool) :
      ((cells g R r).map fun z =>
          ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row r.src k) b).card).sum =
      ∑ k : Fin t, (D2.axisLabels (D2.row r.src k) b).card := by
    let S : Finset ℕ := ((univ : Finset (Fin t)).filter fun k =>
      (D2.axisLabels (D2.row r.src k) b).Nonempty).image Fin.val
    let f : ℕ → ℕ := fun i =>
      if hi : i < t then (D2.axisLabels (D2.row r.src ⟨i, hi⟩) b).card else 0
    have hcovS : ∀ i ∈ S, ∃ z ∈ cells g R r, i ∈ Icc z.1 z.2 := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      have hne := (mem_filter.mp hk).2
      have hlab : (D2.labels (D2.row r.src k)).Nonempty := by
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hj).2
          unfold D2.selected; cases h2 : (D2.row r.src k j).2 <;> simp_all⟩⟩
      refine hcov k.val ?_
      rw [P3.Cut.Recipe.row_src r k] at hlab
      exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, by simp [hlab]⟩)
    have hsum_eq := hdisj (cells g R r) hsp_pw S f hcovS
    have hRHS : ∑ i ∈ S, f i = ∑ k : Fin t, (D2.axisLabels (D2.row r.src k) b).card := by
      rw [sum_image (fun _ _ _ _ h => Fin.ext h)]
      rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin t))
        (fun k => (D2.axisLabels (D2.row r.src k) b).Nonempty)]
      have hzero : ∑ k ∈ univ.filter (fun k : Fin t => ¬ (D2.axisLabels (D2.row r.src k) b).Nonempty),
          (D2.axisLabels (D2.row r.src k) b).card = 0 :=
        sum_eq_zero fun k hk => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hk).2)
      rw [hzero, add_zero]
      exact sum_congr rfl fun k _ => by simp [f, k.isLt]
    have hLHS : ∀ z : D2.Span,
        ∑ i ∈ S.filter (fun i => i ∈ Icc z.1 z.2), f i =
          ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row r.src k) b).card := by
      intro z
      have hfilt : S.filter (fun i => i ∈ Icc z.1 z.2) =
          ((univ : Finset (Fin t)).filter fun k =>
            (D2.axisLabels (D2.row r.src k) b).Nonempty ∧ k.val ∈ Icc z.1 z.2).image Fin.val := by
        ext i; simp only [S, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hz⟩; exact ⟨k, ⟨hk, hz⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hz⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hz⟩
      rw [hfilt, sum_image (fun _ _ _ _ h => Fin.ext h)]
      rw [← sum_filter_add_sum_filter_not
        ((univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2))
        (fun k => (D2.axisLabels (D2.row r.src k) b).Nonempty)]
      have hzero : ∑ k ∈ ((univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2)).filter
          (fun k => ¬ (D2.axisLabels (D2.row r.src k) b).Nonempty),
          (D2.axisLabels (D2.row r.src k) b).card = 0 :=
        sum_eq_zero fun k hk => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hk).2)
      rw [hzero, add_zero, filter_filter]
      refine sum_congr (by ext k; simp [and_comm]) fun k _ => by simp [f, k.isLt]
    rw [← hRHS, ← hsum_eq]
    exact congrArg List.sum (List.map_congr_left fun z _ => (hLHS z).symm)
  have hgrades : grades (D2.beginReplay g R ∅ r.src).work =
      ((cells g R r).map fun z => (D2.freeWord R r.src z).deg).sum := by
    rw [hwk]
    simp [grades, SC.Phi.words, List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [hgrades]
  have hdeg_add : ∀ zs : List D2.Span,
      (zs.map fun z => (D2.freeWord R r.src z).deg).sum =
        (zs.map fun z => ((D2.raw R r.src).filter fun q => q - R ∈ Icc z.1 z.2).card).sum +
        (zs.map fun z => ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row r.src k) false).card).sum +
        (zs.map fun z => ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => k.val ∈ Icc z.1 z.2),
            (D2.axisLabels (D2.row r.src k) true).card).sum := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [D2.freeWord, D2.degreeAt]
      omega
  rw [hdeg_add, hraw, hax false, hax true]
  unfold degTotal Source.degree D2.raw
  simp only [P3.Cut.Recipe.row_src]
  rfl

/-- Cutoff-free counterpart of `P12.altCodex.Hit.bounds`, including exact `degTotal I.intrinsic = k`
and `I.hist.src = a.src`. -/
theorem free_bounds (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    {idx : P21.Path.Index d x.t} {I : Part d x.t} {k : ℕ} {z : Profile d}
    (hF : FreeIso (plan hd Q ε h) p x idx I)
    (hfit : P12.FitsProfile I z)
    (hIdeg : I.recd.base.kDeg = k)
    (hIint : I.intrinsic = I.hist.src.degree p.R) :
    let L₀ := plan hd Q ε h
    P12.altCodex.Interior L₀.block.g p.R idx.1 ∧
      grades (start L₀ p x ∅ idx.1.src).work = k ∧
      z.1 + 1 ≤ (SC.Phi.words (start L₀ p x ∅ idx.1.src).work).length ∧
      (P21.Path.replayAt L₀ p x ∅ idx).work = .ob 0 0 [] ::
        ((SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx).work).map Item.wd ++ [.ob x.t x.t []]) ∧
      I.hist.src = (P21.Path.replayAt L₀ p x ∅ idx).src ∧
      degTotal I.intrinsic = k := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  obtain ⟨B, v, ha, hB, htermB, hhist, hv, hstr, hw, hterm₀, hstr₀, _, _, _, hclean, hcov, _⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  have hb := P23.time_bound L₀ p x (n := rounds L₀ p x ∅) hr hg ha
  have hint : P12.altCodex.Interior L₀.block.g p.R idx.1 := by
    intro q hq
    rw [← P12.altCodex.src_at L₀ p x idx] at hq
    exact support_window' hin hb (hcov q hq)
  obtain ⟨hdeg, hnum⟩ := P12.altCodex.clean_size hr hg ha hclean
  rw [P12.altCodex.src_at] at hdeg hnum
  have hgrades_k : grades (start L₀ p x ∅ idx.1.src).work = k := by
    refine hdeg.trans ?_
    unfold grades
    rw [hw, ← hIdeg, IRec.kDeg, hstr₀, hterm₀]
    simp [Function.comp_def]
  have hz_len : z.1 + 1 ≤ (SC.Phi.words (start L₀ p x ∅ idx.1.src).work).length := by
    obtain ⟨u, hu, he⟩ := hfit.1
    cases Item.wd.inj (hv.symm.trans hu)
    have hn := congrArg List.length he
    simp only [List.length_ofFn, List.length_cons, List.length_map, hstr] at hn
    refine le_trans ?_ hnum
    rw [hw]; simp [hn]
  have hwork_form : a.work = .ob 0 0 [] :: ((SC.Phi.words a.work).map Item.wd ++ [.ob x.t x.t []]) := by
    refine sentinel_form' hin (by rw [hw]; simp) fun lo hi att hm => ?_
    have hold := obstacles_old' hr hg ha hclean hm
    rw [P12.altCodex.src_at] at hold
    unfold start at hold
    rw [P12.altCodex.cells_work (by omega : 1 ≤ L₀.block.g) ht
      (P12.path_of_index L₀ p x hF.1).1 hint] at hold
    simpa using hold
  have hsrc_eq : I.hist.src = a.src := by
    have hgap := P3.Barrier.all_gaps hin.gap hin.lohi
    have hspan : ∀ u ∈ SC.Phi.words a.work, B.span.1 ≤ u.s ∧ u.e ≤ B.span.2 := by
      have hpw : (SC.Phi.words a.work).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
        have hgp : ∀ ys : List (Item d), ys.Pairwise (fun x₁ x₂ => x₁.hi + L₀.block.g < x₂.lo) →
            (SC.Phi.words ys).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
          intro ys hp
          induction ys with
          | nil => simp [SC.Phi.words]
          | cons y ys ih =>
            obtain ⟨hf, htl⟩ := List.pairwise_cons.mp hp
            cases y with
            | ob => exact ih htl
            | wd u =>
              refine List.pairwise_cons.mpr ⟨fun v' hv' => ?_, ih htl⟩
              obtain ⟨z', hz', hzu⟩ := List.mem_filterMap.mp hv'
              cases z' <;> simp at hzu
              subst hzu
              exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz')
        exact hgp a.work hgap
      have ho : ∀ u ∈ B.stretch ++ [v], u.s ≤ u.e := by
        intro u hu
        rw [← hw] at hu
        exact hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hu)
      have hl : ∀ u ∈ B.stretch ++ [v], B.span.1 ≤ u.s := by
        unfold D4.Block.span
        rw [htermB]
        cases hx : B.stretch with
        | nil => simp [Item.lo]
        | cons z0 zs =>
          rw [hw, hx, List.cons_append] at hpw
          rw [hx, List.cons_append] at ho
          intro u hu
          change z0.s ≤ u.s
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact le_rfl
          · exact (ho z0 List.mem_cons_self).trans ((List.pairwise_cons.mp hpw).1 u hmem).le
      have hr' : ∀ u ∈ B.stretch ++ [v], u.e ≤ B.span.2 := by
        rw [hw] at hpw
        have hs := ho v (by simp)
        intro u hu
        rw [D4.Block.span, htermB]
        change u.e ≤ v.e
        rcases List.mem_append.mp hu with hmem | hmem
        · exact ((List.pairwise_append.mp hpw).2.2 _ hmem _ List.mem_cons_self).le.trans hs
        · rw [List.mem_singleton.mp hmem]
      rw [hw]
      exact fun u hu => ⟨hl u hu, hr' u hu⟩
    have hinside : ∀ i ∈ D2.support p.R a.src, D4.inside B.span i = true := by
      intro i hi
      obtain ⟨u, hu, hiu⟩ := hcov i hi
      obtain ⟨hl, hr'⟩ := hspan u hu
      exact decide_eq_true ⟨hl.trans (mem_Icc.mp hiu).1, (mem_Icc.mp hiu).2.trans hr'⟩
    rw [hhist]
    exact P23.restrict_all (P23.sentinel_reach L₀ p x ha).1 hinside
  have hdeg_tot : degTotal I.intrinsic = k := by
    rw [hIint, hsrc_eq, P12.altCodex.src_at]
    exact (degTotal_eq_grades_of_interior (by omega : 1 ≤ L₀.block.g) ht
      (P12.path_of_index L₀ p x hF.1).1 hint).trans hgrades_k
  exact ⟨hint, hgrades_k, hz_len, hwork_form, hsrc_eq, hdeg_tot⟩

/-- **Fixed-`tmark` unique work list**: knowing `tmark = j` and `P12.FitsProfile I z` uniquely
determines `(replayAt L₀ p x ∅ idx).work`. -/
theorem free_work_eq_of_tmark_profile (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    {idx₁ idx₂ : P21.Path.Index d x.t} {I₁ I₂ : Part d x.t} {z : Profile d}
    (hF₁ : FreeIso (plan hd Q ε h) p x idx₁ I₁) (hF₂ : FreeIso (plan hd Q ε h) p x idx₂ I₂)
    (hfit₁ : P12.FitsProfile I₁ z) (hfit₂ : P12.FitsProfile I₂ z)
    (htm : I₁.recd.base.tmark = I₂.recd.base.tmark) :
    (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx₁).work =
      (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx₂).work := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨B₁, v₁, ha₁, _, _, _, hv₁, hstr₁, hw₁, _, _, hpiv₁, hmark₁, _, _, _, hord₁⟩ :=
    free_one_part hd hr hg hF₁
  obtain ⟨B₂, v₂, ha₂, _, _, _, hv₂, hstr₂, hw₂, _, _, hpiv₂, hmark₂, _, _, _, hord₂⟩ :=
    free_one_part hd hr hg hF₂
  obtain ⟨⟨u₁, hu₁, hdsc₁⟩, hgap₁⟩ := hfit₁
  obtain ⟨⟨u₂, hu₂, hdsc₂⟩, hgap₂⟩ := hfit₂
  cases Item.wd.inj (hv₁.symm.trans hu₁)
  cases Item.wd.inj (hv₂.symm.trans hu₂)
  rw [hstr₁] at hdsc₁
  rw [hstr₂] at hdsc₂
  have hwords_eq : SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx₁).work =
      SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx₂).work := by
    have hv_ok := final_pos' hr hg ha₁
    have hu_ok := final_pos' hr hg ha₂
    rw [hw₁] at hv_ok
    rw [hw₂] at hu_ok
    obtain ⟨heq_v, hdsc_s⟩ := List.cons.inj (hdsc₁.symm.trans hdsc₂)
    have hpv_eq : P12.pivot v₁ = P12.pivot v₂ := hmark₁.symm.trans (htm.trans hmark₂)
    have hv_eq : v₁ = v₂ := restore_pivot' (hv_ok v₁ (by simp)) (hu_ok v₂ (by simp)) hpv_eq heq_v
    subst hv_eq
    rw [hmark₁, hpiv₁] at hgap₁
    rw [hmark₂, hpiv₂] at hgap₂
    have hps_eq := gaps_injective' hord₁ hord₂ (hgap₁.symm.trans hgap₂)
    rw [hw₁, hw₂, restore_list' (fun w h => hv_ok w (List.mem_append_left _ h))
      (fun w h => hu_ok w (List.mem_append_left _ h)) hps_eq hdsc_s]
  have hf1 : (P21.Path.replayAt L₀ p x ∅ idx₁).work = .ob 0 0 [] ::
      ((SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx₁).work).map Item.wd ++ [.ob x.t x.t []]) := by
    have hin₁ := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha₁).1
    have hb₁ := P23.time_bound L₀ p x (n := rounds L₀ p x ∅) hr hg ha₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcl₁, hcov₁, _⟩ := free_one_part hd hr hg hF₁
    have hint₁ : P12.altCodex.Interior L₀.block.g p.R idx₁.1 := fun q hq =>
      support_window' hin₁ hb₁ (hcov₁ q ((P12.altCodex.src_at L₀ p x idx₁).symm ▸ hq))
    refine sentinel_form' hin₁ (by rw [hw₁]; simp) fun lo hi att hm => ?_
    have hold := obstacles_old' hr hg ha₁ hcl₁ hm
    rw [P12.altCodex.src_at] at hold
    unfold start at hold
    rw [P12.altCodex.cells_work (by omega : 1 ≤ L₀.block.g) ht
      (P12.path_of_index L₀ p x hF₁.1).1 hint₁] at hold
    simpa using hold
  have hf2 : (P21.Path.replayAt L₀ p x ∅ idx₂).work = .ob 0 0 [] ::
      ((SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx₂).work).map Item.wd ++ [.ob x.t x.t []]) := by
    have hin₂ := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha₂).1
    have hb₂ := P23.time_bound L₀ p x (n := rounds L₀ p x ∅) hr hg ha₂
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcl₂, hcov₂, _⟩ := free_one_part hd hr hg hF₂
    have hint₂ : P12.altCodex.Interior L₀.block.g p.R idx₂.1 := fun q hq =>
      support_window' hin₂ hb₂ (hcov₂ q ((P12.altCodex.src_at L₀ p x idx₂).symm ▸ hq))
    refine sentinel_form' hin₂ (by rw [hw₂]; simp) fun lo hi att hm => ?_
    have hold := obstacles_old' hr hg ha₂ hcl₂ hm
    rw [P12.altCodex.src_at] at hold
    unfold start at hold
    rw [P12.altCodex.cells_work (by omega : 1 ≤ L₀.block.g) ht
      (P12.path_of_index L₀ p x hF₂.1).1 hint₂] at hold
    simpa using hold
  rw [hf1, hf2, hwords_eq]

/-- **Cutoff-free route count at fixed `tmark = j` and profile `z`**: at most
`P12.altCodex.routeCount hd Q ε h k z` indices in `indices L₀ p x ∅` realize `(j, z)`. -/
theorem free_count_routes_tmark (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    {j k : ℕ} {z : Profile d} (A : Finset (P21.Path.Index d x.t))
    (hA : ∀ idx ∈ A, ∃ I : Part d x.t,
      FreeIso (plan hd Q ε h) p x idx I ∧
      I.recd.base.tmark = j ∧ I.recd.base.kDeg = k ∧ P12.FitsProfile I z) :
    (A.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hmem : ∀ idx ∈ A, idx ∈ P21.Path.indices L₀ p x ∅ := fun idx hidx => (hA idx hidx).choose_spec.1.1
  have haux : ∀ idx ∈ A,
      P12.altCodex.Interior L₀.block.g p.R idx.1 ∧
      grades (start L₀ p x ∅ idx.1.src).work = k ∧
      z.1 + 1 ≤ (SC.Phi.words (start L₀ p x ∅ idx.1.src).work).length := by
    intro idx hidx
    obtain ⟨I, hF, _, hk, hfit⟩ := hA idx hidx
    let a := P21.Path.replayAt L₀ p x ∅ idx
    obtain ⟨B, v, ha, _, _, _, hv, hstr, hw, hterm₀, hstr₀, _, _, _, hcl, hcov, _⟩ :=
      free_one_part hd hr hg hF
    have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
    have hb := P23.time_bound L₀ p x (n := rounds L₀ p x ∅) hr hg ha
    have hint : P12.altCodex.Interior L₀.block.g p.R idx.1 := fun q hq =>
      support_window' hin hb (hcov q ((P12.altCodex.src_at L₀ p x idx).symm ▸ hq))
    obtain ⟨hdeg, hnum⟩ := P12.altCodex.clean_size hr hg ha hcl
    rw [P12.altCodex.src_at] at hdeg hnum
    refine ⟨hint, hdeg.trans ?_, ?_⟩
    · unfold grades; rw [hw, ← hk, IRec.kDeg, hstr₀, hterm₀]; simp [Function.comp_def]
    · obtain ⟨u, hu, he⟩ := hfit.1
      cases Item.wd.inj (hv.symm.trans hu)
      have hn := congrArg List.length he
      simp only [List.length_ofFn, List.length_cons, List.length_map, hstr] at hn
      exact le_trans (by rw [hw]; simp [hn]) hnum
  exact P12.altCodex.count_routes L₀ p x hd hr hg ht A hmem
    (fun idx hidx => (haux idx hidx).1)
    (fun idx hidx => (haux idx hidx).2.1)
    (fun idx hidx => (haux idx hidx).2.2)
    (fun i₁ hi₁ i₂ hi₂ => by
      obtain ⟨I₁, hF₁, htm₁, _, hfit₁⟩ := hA i₁ hi₁
      obtain ⟨I₂, hF₂, htm₂, _, hfit₂⟩ := hA i₂ hi₂
      exact free_work_eq_of_tmark_profile hd Q ε h p x hr ht hF₁ hF₂ hfit₁ hfit₂
        (htm₁.trans htm₂.symm))

/-! ## 2. Cutoff-free directional replay bound and pad length bound -/

private lemma local_bound_free {L : Plan d} {p : Par} {x : Instc d}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ P23.sentinel L p x n) (hc : P23.Clean a) :
    D4.blockers a = insert 0 (insert x.t ∅) ∧
    ∃ l, D9.layer L p { a with fixed := [] } = some l ∧ l.work = a.work ∧ l.frozen = [] ∧
      P12.altCodex.Good l := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    let b := start L p x ∅ s
    let l : D3.Layer d := ⟨b.work, fun u => D9.spinTable s (u.s, u.e) (D3.keptSides u.st)
      (D3.keptForward u.st), []⟩
    have hb : D4.blockers b = insert 0 (insert x.t ∅) := P23.blockers_start _ _ _ _
    refine ⟨hb, l, ?_, rfl, rfl, ?_⟩
    · unfold D9.layer
      have hbb : D4.blockers { b with fixed := [] } = insert 0 (insert x.t ∅) := hb
      rw [hbb]; simp [b, start, D2.beginReplay, l]
    · intro v hv
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hv
      unfold D2.item at he
      split at he
      · cases Item.wd.inj he
        rename_i hdis
        let P := insert 0 (insert x.t (∅ : Finset ℕ))
        have hi : P3.Interval L.block.g x.t (D2.support p.R s ∪ P) z := P3.mem_spans.mp hz
        have hp : ∀ i ∈ P, i ≤ x.t := by simp [P]
        have hn := P3.free_degree hs hr (by omega) hp (mem_insert_self ..) hi hdis
        have h0 : z.1 ≠ 0 := fun he =>
          disjoint_left.mp hdis (mem_insert_self ..) (mem_Icc.mpr ⟨he.le, Nat.zero_le _⟩)
        refine ⟨hn, fun σ hσ => (P12.altCodex.initial_norm hd hr hs z h0 σ hσ).trans ?_⟩
        change (3 : ℝ) ^ (D2.freeWord p.R s z).deg ≤
          3 ^ (D2.freeWord p.R s z).deg * stagePrice d ^ stages (D2.freeWord p.R s z) * thetaW d ^ 0
        rw [pow_zero, mul_one]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (P12.altCodex.stagePrice_one d))
      · contradiction
  | succ n ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hm : r ∈ D3.moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc', v, hv⟩ := P23.clean_advance hg hi hm hn ht hc
      obtain ⟨hbl, l, hl, hw, hf, hval⟩ := ih hb hc'
      refine ⟨hbl, l.applyMove r, ?_, ?_, ?_, ?_⟩
      · have h := P23.local_move_self hd L.block.g j (insert 0 (insert x.t ∅)) hm
        unfold D9.layer at hl ⊢
        simp only [D3.advance, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
        unfold D4.blockers at hl ⊢
        rw [hl]
        simp [hw]
        exact ⟨r, h, rfl⟩
      · simp only [D3.Layer.applyMove, hv, D3.advance]
      · simp only [D3.Layer.applyMove, hv, hf]
      · rw [← hw] at hm
        exact P12.altCodex.good_move hd hval hm hv
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hb hc

/-- **Cutoff-free directional replay bound**: for EVERY `FreeIso` placement `(idx, I)` with
`P12.FitsProfile I z`, `‖D9.replay L₀ p x w η true I‖ ≤ scale d k (2*(k-(z.1+1))+1) l`. -/
theorem free_replay_cap (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t) (η : Ω (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} {I : Part d x.t} {z : Profile d}
    (hF : FreeIso (plan hd Q ε h) p x idx I) (hfit : P12.FitsProfile I z) :
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    ‖D9.replay (plan hd Q ε h) p x w η true I‖ ≤
      P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  obtain ⟨B, v, ha, _, htermB, hhist, hv, hstr, hw, hterm₀, hstr₀, _, _, hcd, hcl, hcov, _⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨u, hu, hdsc⟩ := hfit.1
  cases Item.wd.inj (hv.symm.trans hu)
  rw [hstr] at hdsc
  have hlen_z : z.1 = B.stretch.length := by
    have := congrArg List.length hdsc
    simp only [List.length_ofFn, List.length_cons, List.length_map] at this
    omega
  have hspan : ∀ u ∈ SC.Phi.words a.work, B.span.1 ≤ u.s ∧ u.e ≤ B.span.2 := by
    have hgap := P3.Barrier.all_gaps hin.gap hin.lohi
    have hgp : ∀ ys : List (Item d), ys.Pairwise (fun x₁ x₂ => x₁.hi + L₀.block.g < x₂.lo) →
        (SC.Phi.words ys).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
      intro ys hp
      induction ys with
      | nil => simp [SC.Phi.words]
      | cons y ys ih =>
        obtain ⟨hf, htl⟩ := List.pairwise_cons.mp hp
        cases y with
        | ob => exact ih htl
        | wd u0 =>
          refine List.pairwise_cons.mpr ⟨fun v' hv' => ?_, ih htl⟩
          obtain ⟨z', hz', hzu⟩ := List.mem_filterMap.mp hv'
          cases z' <;> simp at hzu
          subst hzu
          exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz')
    have hpw := hgp a.work hgap
    have ho : ∀ u ∈ B.stretch ++ [v], u.s ≤ u.e := fun u hu =>
      hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    have hl : ∀ u ∈ B.stretch ++ [v], B.span.1 ≤ u.s := by
      unfold D4.Block.span; rw [htermB]
      cases hx : B.stretch with
      | nil => simp [Item.lo]
      | cons z0 zs =>
        rw [hw, hx, List.cons_append] at hpw; rw [hx, List.cons_append] at ho
        intro u hu; change z0.s ≤ u.s
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact le_rfl
        · exact (ho z0 List.mem_cons_self).trans ((List.pairwise_cons.mp hpw).1 u hmem).le
    rw [hw] at hpw ⊢
    intro u hu
    refine ⟨hl u hu, ?_⟩
    rw [D4.Block.span, htermB]; change u.e ≤ v.e
    rcases List.mem_append.mp hu with hmem | hmem
    · exact ((List.pairwise_append.mp hpw).2.2 _ hmem _ List.mem_cons_self).le.trans (ho v (by simp))
    · rw [List.mem_singleton.mp hmem]
  have hsite : ∀ i ∈ D2.support p.R a.src, D4.inside B.span i = true := fun i hi => by
    obtain ⟨u0, hu0, hiu⟩ := hcov i hi
    obtain ⟨hl, hr'⟩ := hspan u0 hu0
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp hiu).1, (mem_Icc.mp hiu).2.trans hr'⟩
  have hs := P23.restrict_all (P23.sentinel_reach L₀ p x ha).1 hsite
  obtain ⟨hstep, hfix⟩ := P23.clean_steps hd L₀ p x hr hg ha hcl
  obtain ⟨hbl, layer, hl, hlw, hfr, hval⟩ := local_bound_free hd hr hg ha hcl
  have hlayer : D9.layer L₀ p I.hist = some layer := by
    let r := D4.restrictTo L₀.block.g p.R a B
    have hP : insert 0 (insert x.t (D4.blockers r)) =
        insert 0 (insert x.t (D4.blockers { a with fixed := [] })) := by
      change insert 0 (insert x.t (D4.blockers (D4.restrictTo _ _ _ _))) =
        insert 0 (insert x.t (D4.blockers a))
      rw [P7.Shuffle.blockers_restrict, hbl]
      ext i; simp; tauto
    have hstep' : r.steps = a.steps := List.filter_eq_self.mpr fun e he => by
      obtain ⟨u0, hu0, heu⟩ := hstep e he
      obtain ⟨hl0, hr0⟩ := hspan u0 hu0
      exact decide_eq_true ⟨hl0.trans (mem_Icc.mp heu).1, (mem_Icc.mp heu).2.trans hr0⟩
    have hfix' : r.fixed = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z0 hz0
      obtain ⟨hz0, hz0'⟩ := List.mem_filter.mp hz0
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz0'
      exact hz0'.2 (hs.symm ▸ hfix _ hz0)
    have hsrc_r : r.src = a.src := hs
    rw [hhist]
    change D9.layer L₀ p r = some layer
    unfold D9.layer D2.beginReplay at hl ⊢
    simp only [hsrc_r, hfix', hstep', hP]
    exact hl
  have hval_words : ∀ u0 ∈ B.stretch ++ [v], 1 ≤ u0.deg ∧ P12.Bounded (layer.free u0) (capWord u0) := by
    intro u0 hu0
    apply hval
    rw [hlw]
    exact SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu0)
  have heval_list : ∀ us : List (WWord d),
      (∀ u0 ∈ us, P12.Bounded (layer.free u0) (capWord u0)) →
      ∀ σ, P12.UnitSpins σ →
        |(us.map fun u0 => layer.free u0 σ).prod| ≤
          P12.altCodex.scale d (us.map (·.deg)).sum (us.map stages).sum (us.map (·.l)).sum := by
    intro us hus σ hσ
    induction us with
    | nil => simp [P12.altCodex.scale]
    | cons u0 us ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      have hcap_nn : 0 ≤ capWord u0 := by
        unfold capWord
        exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
          (pow_nonneg (zero_le_one.trans (stagePrice_one d)) _))
          (pow_nonneg (thetaW_pos hd).le _)
      refine (mul_le_mul (hus _ List.mem_cons_self _ hσ)
        (ih fun v' hv' => hus v' (List.mem_cons_of_mem _ hv')) (abs_nonneg _) hcap_nn).trans ?_
      simp only [List.sum_cons]
      unfold capWord P12.altCodex.scale; simp only [pow_add]; exact le_of_eq (by ring)
  have hstr_st : ∀ us : List (WWord d),
      (∀ u0 ∈ us, u0.st.cdPiv.isSome) → (∀ u0 ∈ us, 1 ≤ u0.deg) →
      (us.map stages).sum + 2 * us.length = 2 * (us.map (·.deg)).sum := by
    intro us hs' hn'
    induction us with
    | nil => simp
    | cons u0 us ih =>
      have h0 := ih (fun v' hv' => hs' _ (List.mem_cons_of_mem _ hv'))
        (fun v' hv' => hn' _ (List.mem_cons_of_mem _ hv'))
      have hc : stages u0 = 2 * (u0.deg - 1) := by simp [stages, hs' _ List.mem_cons_self]
      have h1 := hn' _ List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, hc]
      omega
  have hscale_nn : 0 ≤ P12.altCodex.scale d I.recd.base.kDeg (2 * (I.recd.base.kDeg - (z.1 + 1)) + 1) I.recd.base.lCont := by
    unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
  refine (P12.replay_le L₀ p x w η true I hscale_nn fun c hc => ?_).trans
    (by simp [P12.slotFraction])
  cases Option.some.inj (hc.symm.trans hlayer)
  intro σ hσ
  have heq : SC.Phi.words I.hist.work = B.stretch ++ [v] := by
    rw [hhist]
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]) = _
    simp [htermB, SC.Phi.words, List.filterMap_map]
  rw [D9.evaluate, heq, hfr, List.map_nil, List.prod_nil, mul_one]
  refine (heval_list _ (fun u0 hu0 => (hval_words u0 hu0).2) σ hσ).trans ?_
  have hk_eq : (B.stretch.map (·.deg)).sum + v.deg = I.recd.base.kDeg := by
    rw [IRec.kDeg, hstr₀, hterm₀]; simp [Function.comp_def]
  have hl_eq : (B.stretch.map (·.l)).sum + v.l = I.recd.base.lCont := by
    rw [IRec.lCont, hstr₀, hterm₀]; simp [Function.comp_def]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hk_eq, hl_eq]
  have hst := hstr_st B.stretch hcd (fun u0 hu0 => (hval_words u0 (List.mem_append_left _ hu0)).1)
  have hlast : stages v ≤ 2 * (v.deg - 1) + 1 := by unfold stages; split <;> omega
  have hv1 := (hval_words v (by simp)).1
  have hsum_st : (B.stretch.map stages).sum + stages v ≤ 2 * (I.recd.base.kDeg - (z.1 + 1)) + 1 := by
    omega
  unfold P12.altCodex.scale
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (stagePrice_one d) hsum_st) (by positivity))
    (pow_nonneg (thetaW_pos hd).le _)

/-- Pad cardinality bound for any `FreeIso` placement in terms of `(kDeg, lCont, Gst)`. -/
theorem free_pad_card_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} {I : Part d x.t}
    (hF : FreeIso (plan hd Q ε h) p x idx I) :
    let L₀ := plan hd Q ε h
    (I.recd.base.pad L₀.block.toV1).card ≤
      I.recd.base.Gst +
        (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * I.recd.base.kDeg +
        I.recd.base.lCont + (L₀.block.g + 1) := by
  dsimp only
  set L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  obtain ⟨B, v, ha, _, _, _, _, _, hw, hterm₀, hstr₀, hpiv, hmark, _, _, _, hord⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨hm, hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : L₀.block.g + 2 ≤ L₀.block.c1WL := by
    change L₀.block.g + 2 ≤ 4 * (d + 1) + L₀.block.g; omega
  have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  obtain ⟨he, _, _, _⟩ := P21.split_segment hF.2.1 List.mem_cons_self hF.2.2
  have hsp_all := SC.Words.span_free hinit hg (P21.final_of_reach hinit hg hreach he)
  have hsp_word : ∀ u ∈ B.stretch ++ [v],
      u.e - u.s ≤ (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * u.deg + u.l := by
    intro u hu
    have h1 := hsp_all u (hw.symm ▸ hu)
    have hle : u.s ≤ u.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    have hc1 : L₀.block.c1WL = D0.span d (D0.small hd ε) := rfl
    change u.e + 1 - u.s ≤ (L₀.block.c1WL + 2 * L₀.block.g + 4) * u.deg + u.l at h1
    rw [hc1] at h1
    omega
  have hpiv_in : ∀ u ∈ B.stretch ++ [v], u.s ≤ P12.pivot u ∧ P12.pivot u ≤ u.e := by
    intro u hu
    have hmem := SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu)
    have hle : u.s ≤ u.e := hin.lohi _ hmem
    have hpos := (hin.pos u (hw.symm ▸ hu)).2
    unfold WWord.StPos at hpos
    unfold P12.pivot
    cases hst : u.st <;> simp_all [WSt.cdPiv]
  have hlast_sub_first : I.recd.base.last - I.recd.base.first ≤
      I.recd.base.Gst +
        (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * I.recd.base.kDeg +
        I.recd.base.lCont := by
    have hk_eq : I.recd.base.kDeg = (B.stretch.map (·.deg)).sum + v.deg := by
      rw [IRec.kDeg, hstr₀, hterm₀]; simp [Function.comp_def]
    have hl_eq : I.recd.base.lCont = (B.stretch.map (·.l)).sum + v.l := by
      rw [IRec.lCont, hstr₀, hterm₀]; simp [Function.comp_def]
    have hlast_eq : I.recd.base.last = v.e := by rw [IRec.last, hterm₀]
    cases hB : B.stretch with
    | nil =>
      have hfirst_eq : I.recd.base.first = v.s := by rw [IRec.first, hstr₀, hB, hterm₀]; rfl
      have hv_sp := hsp_word v (by simp)
      rw [hlast_eq, hfirst_eq, hk_eq, hl_eq, hB]
      simp only [List.map_nil, List.sum_nil, zero_add]
      omega
    | cons w0 ws =>
      have hfirst_eq : I.recd.base.first = w0.s := by
        rw [IRec.first, hstr₀, hB]; rfl
      have hG_eq : I.recd.base.Gst = P12.pivot v - P12.pivot w0 := by
        rw [IRec.Gst, hpiv, hB, hmark]; rfl
      have hw0_piv := hpiv_in w0 (by rw [hB]; simp)
      have hv_piv := hpiv_in v (by simp)
      have hw0_sp := hsp_word w0 (by rw [hB]; simp)
      have hv_sp := hsp_word v (by simp)
      have hsum_k : w0.deg + v.deg ≤ I.recd.base.kDeg := by
        rw [hk_eq, hB]; simp only [List.map_cons, List.sum_cons]; omega
      have hsum_l : w0.l + v.l ≤ I.recd.base.lCont := by
        rw [hl_eq, hB]; simp only [List.map_cons, List.sum_cons]; omega
      have hmul_le : (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * (w0.deg + v.deg) ≤
          (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * I.recd.base.kDeg :=
        Nat.mul_le_mul_left _ hsum_k
      rw [hlast_eq, hfirst_eq, hG_eq]
      have hmul_add : (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * w0.deg +
          (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * v.deg =
          (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * (w0.deg + v.deg) := by ring
      omega
  have hpad_eq : (I.recd.base.pad L₀.block.toV1).card =
      I.recd.base.last + L₀.block.g - 1 + 1 - (I.recd.base.first - 1) := by
    simp only [IRec.pad, padIv, ell0, Nat.card_Icc]; rfl
  have hle_fl : I.recd.base.first ≤ I.recd.base.last := by
    have hlast_eq : I.recd.base.last = v.e := by rw [IRec.last, hterm₀]
    have hv_le : v.s ≤ v.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ (by simp : v ∈ B.stretch ++ [v])))
    cases hB : B.stretch with
    | nil =>
      rw [IRec.first, hstr₀, hB, hterm₀, hlast_eq]; exact hv_le
    | cons w0 ws =>
      rw [IRec.first, hstr₀, hB, hlast_eq]
      change w0.s ≤ v.e
      have hw0_piv := hpiv_in w0 (by rw [hB]; simp)
      have hv_piv := hpiv_in v (by simp)
      rw [hB] at hord
      have hlt : P12.pivot w0 < P12.pivot v :=
        (List.pairwise_cons.mp hord).1 (P12.pivot v) (by simp)
      omega
  change (I.recd.base.pad L₀.block.toV1).card ≤ _
  rw [hpad_eq]
  omega

end FreeIsoCount

/-! ## 3. Unconditional rate inequalities and convergent triple profile series -/

section OptRates
variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- `D0.tube ≤ D0.small / 16` unconditionally at installed `CA1V2_D0`. -/
theorem tube_le_small_div_16 : D0.tube hd ε h ≤ D0.small hd ε / 16 := by
  have ha := altAgy.activity_le_small_div_envelope hd ε h
  have he := altOpusPI.envelope_ge_two hd ε h
  have hs := D0.small_pos hd h
  have haux : (0 : ℝ) ≤ (D0.auxPrice d (D0.small hd ε) : ℝ) := Nat.cast_nonneg _
  have hb : 4 ≤ Copies.divisor hd ε h := by
    unfold Copies.divisor; linarith
  have hdiv := altOpusPI.tube_le_act_now hd ε h
  refine hdiv.trans ?_
  rw [div_le_iff₀ (Copies.divisor_pos hd ε h)]
  have ha' : (D0.activity hd ε h).choose ≤ D0.small hd ε / 4 := by
    refine ha.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

/-- Unconditional domination `D0.tube ≤ (D0.stops).δW / 2` (so `.n16A r` decays geometrically!). -/
theorem tube_le_deltaW_half : D0.tube hd ε h ≤ (D0.stops hd ε h).δW / 2 := by
  have h1 := tube_le_small_div_16 hd ε h
  have h2 := D0.small_le_early hd h
  have h3 : D0.early hd ε ≤ D0.levelRate hd / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := D0.levelRate_pos hd
  change D0.tube hd ε h ≤ (D0.levelRate hd / 16) / 2
  linarith

/-- Unconditional domination `D0.tube ≤ (D0.stops).κ'' / 2` (so `.n16E r` is paid by `n17score`). -/
theorem tube_le_kappa''_half : D0.tube hd ε h ≤ (D0.stops hd ε h).κ'' / 2 := by
  have h1 := tube_le_deltaW_half hd ε h
  have h2 := D0.levelRate_pos hd
  change D0.tube hd ε h ≤ (D0.levelRate hd / 4) / 2
  change D0.tube hd ε h ≤ (D0.levelRate hd / 16) / 2 at h1
  linarith

/-- Continuation rate `optLRate := thetaW d * exp (2 * D0.small) < 1` for ALL `d ≥ 2, ε > 0`. -/
def optLRate : ℝ := thetaW d * Real.exp (2 * D0.small hd ε)

theorem optLRate_pos : 0 < optLRate hd ε :=
  mul_pos (thetaW_pos hd) (Real.exp_pos _)

include h in
theorem optLRate_lt_one : optLRate hd ε < 1 := by
  have hs := D0.small_pos hd h
  have hθ := thetaW_pos hd
  -- `D0.small ≤ (1 - thetaW d * √d) / 64`
  have hsm : D0.small hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 := by
    refine (D0.small_le_early hd h).trans ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : Real.sqrt 2 ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hsq1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hθ_lt : thetaW d * Real.sqrt d < 1 := SC.Words.w3_rate hd
  have hθ_ub : thetaW d ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2s : 2 * D0.small hd ε ≤ 1 / 32 := by
    have : 0 ≤ thetaW d * Real.sqrt d := mul_nonneg hθ.le (Real.sqrt_nonneg _)
    linarith
  have hexp : Real.exp (2 * D0.small hd ε) ≤ 1 + 2 * (2 * D0.small hd ε) := by
    have hneg : 1 - 2 * D0.small hd ε ≤ Real.exp (-(2 * D0.small hd ε)) := by
      have := Real.add_one_le_exp (-(2 * D0.small hd ε))
      linarith
    have hpos_lhs : 0 < 1 - 2 * D0.small hd ε := by linarith
    have hinv : Real.exp (2 * D0.small hd ε) ≤ (1 - 2 * D0.small hd ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpos_lhs]
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (2 * D0.small hd ε)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀' hpos_lhs]
    nlinarith
  have hexp' : Real.exp (2 * D0.small hd ε) ≤ 17 / 16 := by linarith
  have hprod : (1 / Real.sqrt 2) * (17 / 16) < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (by linarith)]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold optLRate
  exact (mul_le_mul hθ_ub hexp' (Real.exp_pos _).le (by positivity)).trans_lt hprod

/-- Gap rate `optGRate := d⁻¹ * exp (2 * D0.early) < 1` for ALL `d ≥ 2, ε > 0`. -/
def optGRate : ℝ := (d : ℝ)⁻¹ * Real.exp (2 * D0.early hd ε)

theorem optGRate_pos : 0 < optGRate hd ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold optGRate; positivity

theorem optGRate_lt_one : optGRate hd ε < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have he : D0.early hd ε ≤ Real.log d / 64 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hexp : Real.exp (2 * D0.early hd ε) < d := by
    calc Real.exp (2 * D0.early hd ε)
        ≤ Real.exp (Real.log d / 32) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp (Real.log d) := Real.exp_lt_exp.mpr (by linarith)
      _ = d := Real.exp_log hd0
  unfold optGRate
  rw [inv_mul_eq_div, div_lt_one hd0]
  exact hexp

/-- Unified optional decay rate `max optLRate optGRate < 1`. -/
def optDecayRate : ℝ := max (optLRate hd ε) (optGRate hd ε)

theorem optDecayRate_pos : 0 < optDecayRate hd ε :=
  lt_of_lt_of_le (optLRate_pos hd ε) (le_max_left _ _)

include h in
theorem optDecayRate_lt_one : optDecayRate hd ε < 1 :=
  max_lt (optLRate_lt_one hd ε h) (optGRate_lt_one hd ε)

/-- Explicit tilt `s = exp(-small / 4) ∈ (0, 1)` used in `skelSum_le`. -/
def optTilt : ℝ := Real.exp (-(D0.small hd ε / 4))

theorem optTilt_pos : 0 < optTilt hd ε := Real.exp_pos _

include h in
theorem optTilt_lt_one : optTilt hd ε < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [D0.small_pos hd h])

/-- Explicit per-degree base `optDegBase` covering word prices, link tilt, cover volume, and
`z ^ cost_stat` for every `FreeIso` profile `(k, l, G)`. -/
def optDegBase : ℝ :=
  let s := optTilt hd ε
  let A := (2 : ℝ) ^ d * D0.fibrePrice hd ε ^ 2
  let B := ((d : ℝ) - 1) * |D0.proj5 hd ε|
  let spanK : ℝ := (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4 : ℕ)
  (4 * A * (1 + B * s / (1 - s) ^ 2)) *
    Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * spanK + 2 * D0.tube hd ε h)

theorem optDegBase_nonneg : 0 ≤ optDegBase hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs := optTilt_pos hd ε
  have hs1 := optTilt_lt_one hd ε h
  unfold optDegBase
  dsimp only
  have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| := mul_nonneg (by linarith) (abs_nonneg _)
  have h1s : 0 < 1 - optTilt hd ε := by linarith
  positivity

/-- Explicit prefactor `optPref` absorbing `(1 - s)⁻¹`, the `4 d (1 + g)^3` slot/pay factor, and
the additive `(g + 1)` pad constant. -/
def optPref : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  (1 - optTilt hd ε)⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * ((g + 1 : ℕ) : ℝ))

theorem optPref_pos : 0 < optPref hd ε h := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1s : 0 < 1 - optTilt hd ε := by linarith [optTilt_lt_one hd ε h]
  unfold optPref
  dsimp only
  positivity

def linkBase (B : ℝ) : ℝ :=
  let s := optTilt hd ε
  let A := (2 : ℝ) ^ d * D0.fibrePrice hd ε ^ 2
  let spanK : ℝ := (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4 : ℕ)
  (4 * A * (1 + B * s / (1 - s) ^ 2)) *
    Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * spanK + 2 * D0.tube hd ε h)

theorem linkBase_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ linkBase hd ε h B := by
  have hs := optTilt_pos hd ε
  have hs1 := optTilt_lt_one hd ε h
  unfold linkBase
  dsimp only
  have h1s : 0 < 1 - optTilt hd ε := by linarith
  positivity

/-- **Exact profile-weighted sum bound** at fixed `(k ≥ 1, l, G)`:
combines `P12.altCodex.pay`, `P12.mass_le`, and `Probe2A6A4.skelSum_le` at `s = exp(-small / 4)`
together with the `exp((small/2 + tube) * padBound + tube * (2k + l))` cost/cover factor. -/
theorem profile_by_link (Q : Quadrature d m)
    {B Y R : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (hR : Y * Real.exp (D0.small hd ε) ≤ R) {k l G : ℕ} (hk : 1 ≤ k) :
    let g := (plan hd Q ε h).block.g
    let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
    let padB : ℕ := G + spanK * k + l + (g + 1)
    (∑ z ∈ P12.profiles hd ε h k l G,
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1,
          B *
            Y ^ (z.2.2.2.1 i))) *
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) ≤
    optPref hd ε h * (linkBase hd ε h B) ^ k * (optLRate hd ε) ^ l * (R) ^ G := by
  dsimp only
  set g := (plan hd Q ε h).block.g
  set spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  set padB : ℕ := G + spanK * k + l + (g + 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  -- Step 1: Bound each profile term via `P12.altCodex.pay` at `a = g`
  have hpay_each : ∀ z ∈ P12.profiles hd ε h k l G,
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l ≤
      4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3 * P12.altCodex.priceTable hd ε z := by
    intro z hz
    have hp := P12.altCodex.pay hd ε h Q hz (le_refl g)
    have hnn_rc : 0 ≤ P12.altCodex.routeCount hd Q ε h k z := by
      unfold routeCount recipeBase gapPrice; positivity
    have hnn_sc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
      unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
    have hstep1 : P12.altCodex.routeCount hd Q ε h k z *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l ≤
        (d : ℝ) ^ 3 * P12.altCodex.routeCount hd Q ε h k z *
          (2 ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l) := by
      calc _ = 1 * (P12.altCodex.routeCount hd Q ε h k z *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l) := (one_mul _).symm
        _ ≤ ((d : ℝ) ^ 3 * 2 ^ k) * (P12.altCodex.routeCount hd Q ε h k z *
              P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l) :=
            mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hd3 h2k)
              (mul_nonneg hnn_rc hnn_sc)
        _ = _ := by ring
    exact hstep1.trans hp
  -- Step 2: Sum over `profiles` to get `4 * d * (1 + g)^3 * skelSum`
  let P0 : ℕ → ℕ → ℝ := P12.descPrice hd ε h
  let P1 : ℕ → ℕ → ℕ → ℝ := fun k' l' g' =>
    P12.descPrice hd ε h k' l' *
      (B * Y ^ g')
  have hsum_skel :
      ∑ z ∈ P12.profiles hd ε h k l G,
        P12.altCodex.routeCount hd Q ε h k z *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1,
            B *
              Y ^ (z.2.2.2.1 i)) ≤
      4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3 * Probe2A6A4.skelSum P0 P1 k l G := by
    have h1 :
        ∑ z ∈ P12.profiles hd ε h k l G,
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1,
              B *
                Y ^ (z.2.2.2.1 i)) ≤
        ∑ z ∈ P12.profiles hd ε h k l G,
          4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3 *
            (P12.altCodex.priceTable hd ε z *
              ∏ i : Fin z.1,
                B *
                  Y ^ (z.2.2.2.1 i)) := by
      refine sum_le_sum fun z hz => ?_
      have hprod_nn : 0 ≤ ∏ i : Fin z.1,
          B *
            Y ^ (z.2.2.2.1 i) :=
        prod_nonneg fun _ _ => mul_nonneg hB (pow_nonneg hY _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpay_each z hz) hprod_nn
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    unfold P12.profiles Probe2A6A4.skelSum
    rw [sum_sigma]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_sigma]
    refine sum_congr rfl fun kk _ => ?_
    rw [sum_sigma]
    refine sum_congr rfl fun ll _ => ?_
    rw [sum_sigma]
    refine sum_congr rfl fun gg _ => ?_
    split
    · simp only [P12.altCodex.priceTable]
      calc ∑ x ∈ Fintype.piFinset fun i => descriptions hd ε h (kk i) (ll i),
            (∏ i, ((2 : ℝ) ^ d) ^ kk i * |P12.weight hd ε (x i)|) *
              ∏ i, B * Y ^ gg i
          = (∑ x ∈ Fintype.piFinset fun i => descriptions hd ε h (kk i) (ll i),
              ∏ i, ((2 : ℝ) ^ d) ^ kk i * |P12.weight hd ε (x i)|) *
              ∏ i, B * Y ^ gg i :=
            (Finset.sum_mul ..).symm
        _ = (∏ i : Fin (r + 1), ∑ z ∈ descriptions hd ε h (kk i) (ll i),
              ((2 : ℝ) ^ d) ^ kk i * |P12.weight hd ε z|) *
              ∏ i, B * Y ^ gg i :=
            congrArg (· * _) (Finset.prod_univ_sum (fun i => descriptions hd ε h (kk i) (ll i))
              (fun i z => ((2 : ℝ) ^ d) ^ kk i * |P12.weight hd ε z|)).symm
        _ = P0 (kk 0) (ll 0) * ∏ b : Fin r, P1 (kk b.succ) (ll b.succ) (gg b) := by
            rw [Fin.prod_univ_succ]
            simp only [P0, P1, P12.descPrice, P12.mass, ← mul_sum, prod_mul_distrib]
            ring
    · simp
  -- Step 3: Apply `skelSum_le` at `s = optTilt hd ε`
  let A : ℝ := (2 : ℝ) ^ d * D0.fibrePrice hd ε ^ 2
  let X : ℝ := thetaW d * Real.exp (D0.small hd ε)
  let s : ℝ := optTilt hd ε
  have hA : 0 ≤ A := by unfold A; positivity
  have hX : 0 ≤ X := mul_nonneg (thetaW_pos hd).le (Real.exp_pos _).le
  have hs0 : 0 < s := optTilt_pos hd ε
  have hs1 : s < 1 := optTilt_lt_one hd ε h
  have hP0_bd : ∀ k' l', 1 ≤ k' → 0 ≤ P0 k' l' ∧ P0 k' l' ≤ A ^ k' * X ^ l' := fun k' l' hk' => by
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    exact P12.mass_le hd ε h k' l' hk'
  have hP1_bd : ∀ k' l' g', 1 ≤ k' → 1 ≤ g' →
      0 ≤ P1 k' l' g' ∧ P1 k' l' g' ≤ A ^ k' * X ^ l' * (B * Y ^ g') := fun k' l' g' hk' _ => by
    have h0 := hP0_bd k' l' hk'
    have hBY : 0 ≤ B * Y ^ g' := mul_nonneg hB (pow_nonneg hY _)
    exact ⟨mul_nonneg h0.1 hBY, mul_le_mul_of_nonneg_right h0.2 hBY⟩
  have hskel := Probe2A6A4.skelSum_le hA hX hB hY hs0 hs1 P0 P1 hP0_bd hP1_bd k l G
  -- Step 4: Absorb `exp((small/2) * padB + tube * (2k + l + padB))` into `(optPref, optDegBase, optLRate, optGRate)`
  have htube := tube_le_small_div_16 hd ε h
  have hsm_pos := D0.small_pos hd h
  have hexp_split :
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) =
      Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * ((g + 1 : ℕ) : ℝ)) *
        (Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (spanK : ℝ) + 2 * D0.tube hd ε h)) ^ k *
        (Real.exp (D0.small hd ε / 2 + 2 * D0.tube hd ε h)) ^ l *
        (Real.exp (D0.small hd ε / 2 + D0.tube hd ε h)) ^ G := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [padB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hL_fac : (X / s) * Real.exp (D0.small hd ε / 2 + 2 * D0.tube hd ε h) ≤ optLRate hd ε := by
    unfold X s optTilt optLRate
    rw [mul_div_assoc, ← Real.exp_sub, sub_neg_eq_add, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (thetaW_pos hd).le
    linarith
  have hG_fac : (Y / s) * Real.exp (D0.small hd ε / 2 + D0.tube hd ε h) ≤ R := by
    unfold s optTilt
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hY).trans hR
  have hL_pow : (X / s) ^ l * (Real.exp (D0.small hd ε / 2 + 2 * D0.tube hd ε h)) ^ l ≤
      optLRate hd ε ^ l := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hL_fac l
  have hG_pow : (Y / s) ^ G * (Real.exp (D0.small hd ε / 2 + D0.tube hd ε h)) ^ G ≤
      R ^ G := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hG_fac G
  have hcomb := mul_le_mul_of_nonneg_right
    (hsum_skel.trans (mul_le_mul_of_nonneg_left hskel (by positivity)))
    (Real.exp_pos ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ))).le
  rw [hexp_split] at hcomb ⊢
  refine hcomb.trans ?_
  have hrew :
      4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3 *
          ((1 - s)⁻¹ * (4 * A * (1 + B * s / (1 - s) ^ 2)) ^ k * (X / s) ^ l * (Y / s) ^ G) *
          (Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * ((g + 1 : ℕ) : ℝ)) *
            Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (spanK : ℝ) + 2 * D0.tube hd ε h) ^ k *
            Real.exp (D0.small hd ε / 2 + 2 * D0.tube hd ε h) ^ l *
            Real.exp (D0.small hd ε / 2 + D0.tube hd ε h) ^ G) =
      (optPref hd ε h * (linkBase hd ε h B) ^ k) *
        ((X / s) ^ l * Real.exp (D0.small hd ε / 2 + 2 * D0.tube hd ε h) ^ l) *
        ((Y / s) ^ G * Real.exp (D0.small hd ε / 2 + D0.tube hd ε h) ^ G) := by
    have hdeg_pow :
        (4 * A * (1 + B * s / (1 - s) ^ 2)) ^ k *
          Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (spanK : ℝ) + 2 * D0.tube hd ε h) ^ k =
        (linkBase hd ε h B) ^ k := by
      rw [← mul_pow]
      rfl
    have hpref_eq :
        4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3 * (1 - s)⁻¹ *
          Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * ((g + 1 : ℕ) : ℝ)) =
        optPref hd ε h := by
      have hg_eq : g = D0.gap d (D0.small hd ε) := rfl
      unfold optPref
      dsimp only [s]
      rw [hg_eq]
      ring
    rw [← hdeg_pow, ← hpref_eq]
    ring
  rw [hrew]
  have hpk_nn : 0 ≤ optPref hd ε h * (linkBase hd ε h B) ^ k :=
    mul_nonneg (optPref_pos hd ε h).le (pow_nonneg (linkBase_nonneg hd ε h hB) _)
  rw [mul_assoc (optPref hd ε h * (linkBase hd ε h B) ^ k)]
  rw [mul_assoc (optPref hd ε h * (linkBase hd ε h B) ^ k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hL_pow hG_pow (by positivity) (pow_nonneg (optLRate_pos hd ε).le _)) hpk_nn

/-- **Exact profile-weighted sum bound** at fixed `(k ≥ 1, l, G)`:
combines `P12.altCodex.pay`, `P12.mass_le`, and `Probe2A6A4.skelSum_le` at `s = exp(-small / 4)`
together with the `exp((small/2 + tube) * padBound + tube * (2k + l))` cost/cover factor. -/
theorem profile_weighted_sum_le (Q : Quadrature d m) {k l G : ℕ} (hk : 1 ≤ k) :
    let g := (plan hd Q ε h).block.g
    let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
    let padB : ℕ := G + spanK * k + l + (g + 1)
    (∑ z ∈ P12.profiles hd ε h k l G,
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1,
          ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) ≤
    optPref hd ε h * (optDegBase hd ε h) ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| := mul_nonneg (by linarith) (abs_nonneg _)
  have hY : 0 ≤ (d : ℝ)⁻¹ * Real.exp (D0.early hd ε) := by positivity
  have hR : ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) * Real.exp (D0.small hd ε) ≤ optGRate hd ε := by
    unfold optGRate
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [D0.small_le_early hd h])) (by positivity)
  exact profile_by_link hd ε h Q hB hY hR hk

/-- Elementary finite geometric sum bound: `∑ n ∈ range N, q^n ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
theorem geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ range N, q ^ n ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  have h1 : 1 - q ^ N ≤ 1 := by linarith [pow_nonneg hq0 N]
  simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h1q.le)

/-- Elementary `k ≥ 1` geometric sum bound: `∑ k ∈ range K, (if 1 ≤ k then r^k else 0) ≤ 2 * r`
for `0 ≤ r ≤ 1/2`. -/
theorem geom_sum_pos_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ range K, (if 1 ≤ k then r ^ k else 0) ≤ 2 * r := by
  cases K with
  | zero => simp; linarith
  | succ K =>
    rw [Finset.sum_range_succ']
    have h0 : ¬ (1 ≤ 0) := by omega
    have hs : ∀ k : ℕ, 1 ≤ k + 1 := fun _ => Nat.succ_le_succ (Nat.zero_le _)
    simp only [h0, hs, ↓reduceIte, add_zero, pow_succ', ← Finset.mul_sum]
    have hgeo := geom_sum_le_inv hr0 (by linarith : r < 1) K
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - r)]
      linarith
    calc r * ∑ x ∈ range K, r ^ x ≤ r * 2 := mul_le_mul_of_nonneg_left (hgeo.trans hinv) hr0
      _ = 2 * r := mul_comm r 2

/-- Convergent triple geometric series over `(k ≥ 1, l ≥ 0, G ≥ 0)`. -/
theorem triple_geom_sum_le {r qL qG : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hL0 : 0 ≤ qL) (hL1 : qL < 1) (hG0 : 0 ≤ qG) (hG1 : qG < 1) (K L G : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range L, ∑ g ∈ range G,
      (if 1 ≤ k then r ^ k * qL ^ l * qG ^ g else 0) ≤
    2 * r * (1 - qL)⁻¹ * (1 - qG)⁻¹ := by
  have hinner (k : ℕ) :
      ∑ l ∈ range L, ∑ g ∈ range G, (if 1 ≤ k then r ^ k * qL ^ l * qG ^ g else 0) =
      (if 1 ≤ k then r ^ k else 0) * ((∑ l ∈ range L, qL ^ l) * ∑ g ∈ range G, qG ^ g) := by
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
    · simp [hk]
  simp_rw [hinner, ← Finset.sum_mul]
  have h1 := geom_sum_pos_le hr0 hr1 K
  have h2 := geom_sum_le_inv hL0 hL1 L
  have h3 := geom_sum_le_inv hG0 hG1 G
  have hprod : (∑ l ∈ range L, qL ^ l) * (∑ g ∈ range G, qG ^ g) ≤ (1 - qL)⁻¹ * (1 - qG)⁻¹ :=
    mul_le_mul h2 h3 (sum_nonneg fun _ _ => pow_nonneg hG0 _) (inv_nonneg.mpr (by linarith))
  refine (mul_le_mul h1 hprod (mul_nonneg (sum_nonneg fun _ _ => pow_nonneg hL0 _)
    (sum_nonneg fun _ _ => pow_nonneg hG0 _)) (by linarith)).trans (le_of_eq (by ring))

end OptRates

end CritFPTAS.CA1V2J.P16.altAgy
end
