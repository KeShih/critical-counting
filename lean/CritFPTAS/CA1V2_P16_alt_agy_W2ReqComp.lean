import CritFPTAS.CA1V2_P16_alt_agy_W2Factor
import CritFPTAS.CA1V2_P16_core
import CritFPTAS.CA1V2_P16_core_Coarse
import CritFPTAS.CA1V2_P7_Matching
import CritFPTAS.CA1V2_P7_Shuffle

/-!
# CA-1 v2, P16 (`altAgy`). Global Path Recovery and Emission-Graph `core.Fine` Builder

Builds directly on `W2Factor` (`cost_restrict_le_placedReq`) and `core` (`altCore.FineSys`) to
establish the exact combinatorial bridge from purely-required placements `PlacedReq` to a
component-level `altCore.Fine` system (handling `.wall` blocks and cross-component `.z4`
emissions uniformly):

1. **Global Path Recovery (`CanonPart`, `canonPart`, `placed_canon_injective`)**:
   Every placed configuration `z : Placed` is uniquely recovered from the unordered finset
   `(z.1.2.map (canonPart L₀ p)).toFinset` of its canonical parts (retaining `stripHist I`,
   `I.hist.src`, `I.hist.work`, internal step keys `(s.origin, D4.events s)`, and
   `ReplayScale.spans`), with no global index or external-step data.
2. **Disjoint time supports of `ReplayScale.collect` (`part_collect_subset_span`,
   `part_keep_disjoint`)**:
   Every part `I ∈ z.1.2` has `ReplayScale.collect` supported inside `Icc I.recd.base.first
   I.recd.base.last`, which are pairwise disjoint across `z.1.2`.
3. **Emission-graph component builder (`CanonNode`, `CanonComp`, `mkComp`, `mkFineSys`)**:
   Given any nonnegative per-part weight `partW` and reader-emitter edge weight `edgeW` dominating
   each `r : PlacedReq` after expanding active `.z4` readers into choices of emitter parts in `r`,
   decomposes `(r, f)` into connected components of the `{sites overlap} ∪ {chosen edges}` graph,
   proves injectivity `(r, f) ↦ mkComp r f`, and constructs a complete `altCore.Fine` system.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Path P21.Slice P21.Transport P21.Occurrence P21.SourceCut
open CritFPTAS.CA1V2J.P16.altAgy CritFPTAS.CA1V2J.P16.altCore
open private P4.Has P4.region P4.Account P4.accounts P4.Account.cover
  P4.Slices P4.Slices.cover P4.grouped_slices
  from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `CanonPart` and the Global Path Recovery Theorem (`placed_canon_injective`) -/

section PathRecovery
variable {d m t : ℕ}

/-- Fixed dummy replay used to erase `Part.hist` while keeping all 10 remaining `Part` fields. -/
def dummyHist (d t : ℕ) : Replay d t where
  src := D2.source false (fun _ => none) (fun _ => (false, false)) (fun _ _ => (false, none)) ∅
  work := []
  steps := []
  walls := []
  fixed := []
  boundary := []

/-- Erase `Part.hist` while retaining all 10 non-history fields of `Part`. -/
def stripHist (I : Part d t) : Part d t :=
  { I with hist := dummyHist d t }

lemma stripHist_recd (I : Part d t) : (stripHist I).recd = I.recd := rfl
lemma stripHist_intrinsic (I : Part d t) : (stripHist I).intrinsic = I.intrinsic := rfl
lemma stripHist_cost (I : Part d t) : (stripHist I).cost = I.cost := rfl

lemma part_eq_of_stripHist_and_hist {I J : Part d t}
    (hs : stripHist I = stripHist J) (hh : I.hist = J.hist) : I = J := by
  cases I
  cases J
  simp_all [stripHist]

/-- Canonical local part record: all non-history fields of `Part`, the local source, block work,
internal `(origin, events)` step keys, and replay spans (no global index or external steps). -/
structure CanonPart (d t : ℕ) where
  core : Part d t
  src : Source d t
  work : List (Item d)
  stepKeys : List (ℕ × Tape)
  spans : List D4.Span

/-- Extract the canonical local record of a part `I`. -/
def canonPart (L : Plan d) (p : Par) (I : Part d t) : CanonPart d t where
  core := stripHist I
  src := I.hist.src
  work := I.hist.work
  stepKeys := I.hist.steps.map fun s => (s.origin, D4.events s)
  spans := ReplayScale.spans L p I.hist

/-- Recover a `D4.Block` from its restricted replay's `work` list. -/
def blockOfWork' (work : List (Item d)) : D4.Block d :=
  ⟨SC.Phi.words work.dropLast, work.getLastD (Item.ob 0 0 [])⟩

private lemma words_map_wd' (xs : List (WWord d)) : SC.Phi.words (xs.map Item.wd) = xs := by
  induction xs with
  | nil => rfl
  | cons u xs _ => simp [SC.Phi.words]

private lemma getLastD_append_singleton {α : Type*} (xs : List α) (a d0 : α) :
    (xs ++ [a]).getLastD d0 = a := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.getLastD]

lemma blockOfWork'_block_work (B : D4.Block d) : blockOfWork' B.work = B := by
  rcases B with ⟨st, tm⟩
  unfold blockOfWork' D4.Block.work
  dsimp only
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    words_map_wd', getLastD_append_singleton]

lemma blockOfWork'_restrictTo (g R : ℕ) (a : Replay d t) (B : D4.Block d) :
    blockOfWork' (D4.restrictTo g R a B).work = B :=
  blockOfWork'_block_work B

lemma blocks_eq_of_layout {L : Plan d} {p : Par} {a : Replay d t}
    {bs : List (D4.Block d)} {c : List (Part d t)}
    (hl : Layout L p a bs c) :
    c.map (fun I => blockOfWork' I.hist.work) = bs := by
  have h1 := congrArg (List.map fun h : Replay d t => blockOfWork' h.work) hl
  simp only [List.map_map, Function.comp_def, blockOfWork'_restrictTo] at h1
  simpa using h1

private lemma read_ends' (e : D2.Ends) (v : D2.Row d) :
    (decide ((D2.branch e v)[0]? = some 1), decide ((D2.branch e v)[1]? = some 1)) = e := by
  rcases e with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- `P3.Cut.Recipe.src` is injective: all 5 fields of a `Recipe` are recovered from `.src`. -/
lemma recipe_src_injective : Function.Injective (P3.Cut.Recipe.src (d := d) (t := t)) := by
  intro r₁ r₂ he
  have hpin : r₁.pin = r₂.pin := congrArg Source.initial he
  have harm : r₁.arm = r₂.arm := congrArg Source.transition he
  have hends : r₁.ends = r₂.ends := by
    funext k
    have hb : r₁.src.branch k = r₂.src.branch k := congrFun (congrArg Source.branch he) k
    rw [← read_ends' (r₁.ends k) (r₁.side k), ← read_ends' (r₂.ends k) (r₂.side k)]
    exact congrArg (fun l => (decide (l[0]? = some 1), decide (l[1]? = some 1))) hb
  have hside : r₁.side = r₂.side := by
    funext k
    rw [← P3.Cut.Recipe.row_src r₁ k, ← P3.Cut.Recipe.row_src r₂ k, he]
  have hcen : r₁.cen = r₂.cen := congrArg Source.centered he
  cases r₁; cases r₂
  simp only [P3.Cut.Recipe.mk.injEq]
  exact ⟨hpin, harm, hends, hside, hcen⟩

lemma mask_eq_of_restrictSource_eq {r₁ r₂ : P3.Cut.Recipe d t} {z : D2.Span}
    (h : D4.restrictSource r₁.src z = D4.restrictSource r₂.src z) :
    SourceCut.mask (D4.inside z) r₁ = SourceCut.mask (D4.inside z) r₂ := by
  apply recipe_src_injective
  rw [SourceCut.mask_src, SourceCut.mask_src, h]

/-- Two strictly sorted lists with equal element sets are identical. -/
lemma list_eq_of_pairwise_lt_toFinset_eq {α : Type*} [DecidableEq α] (key : α → ℕ)
    {l₁ l₂ : List α}
    (h1 : l₁.Pairwise fun a b => key a < key b)
    (h2 : l₂.Pairwise fun a b => key a < key b)
    (hset : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      have hm : b ∈ ([] : List α).toFinset := hset ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at hm
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      have hm : a ∈ ([] : List α).toFinset := hset.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at hm
    | cons b l₂ =>
      obtain ⟨ha1, hp1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb2, hp2⟩ := List.pairwise_cons.mp h2
      have ha_in : a ∈ b :: l₂ := List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr List.mem_cons_self)
      have hb_in : b ∈ a :: l₁ := List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb'
          · rfl
          · exfalso
            have hlt1 : key a < key b := ha1 b hb'
            have hlt2 : key b < key a := hb2 a ha'
            omega
      subst hab
      congr 1
      apply ih hp1 hp2
      ext x
      simp only [List.mem_toFinset]
      have hx : x ∈ a :: l₁ ↔ x ∈ a :: l₂ := by
        simpa only [List.mem_toFinset] using iff_of_eq (congrArg (fun S => x ∈ S) hset)
      have hna1 : a ∉ l₁ := fun h => Nat.lt_irrefl (key a) (ha1 a h)
      have hna2 : a ∉ l₂ := fun h => Nat.lt_irrefl (key a) (hb2 a h)
      by_cases hxa : x = a
      · subst hxa; simp [hna1, hna2]
      · simpa [List.mem_cons, hxa] using hx

private lemma choice_mem_moves {g : ℕ} {xs : List (Item d)} {c : Path.Choice d}
    (hm : c ∈ (D3.moves g xs).zipIdx) : c.1 ∈ D3.moves g xs :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm)

/-- Every prefix of a `Path.Route` starting in `P3.layer L p x w n` stays in `P3.layer`. -/
lemma perform_mem_layer {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} :
    ∀ {q : List (Path.Choice d)} {n : ℕ} {a : Replay d x.t} {ys : List (Item d)},
      a ∈ P3.layer L p x w n →
      Path.Route L.block.g a.work q ys →
      Path.perform L.block.g (permanents x.P w) a q ∈ P3.layer L p x w (n + q.length)
  | [], n, a, ys, ha, _ => by simpa [Path.perform] using ha
  | c :: q, n, a, ys, ha, .cons hm hr => by
    have hstep : D3.advance L.block.g (permanents x.P w) a c.1 c.2 ∈ P3.layer L p x w (n + 1) := by
      rw [P3.layer_succ]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      have hne : SC.Phi.unfinishedAny a.work = true := by
        have hmem := choice_mem_moves hm
        unfold D3.moves at hmem
        cases hf : SC.Phi.focus a.work with
        | none => simp [hf] at hmem
        | some v =>
          by_contra hfalse
          have hfalse' : SC.Phi.unfinishedAny a.work = false := Bool.eq_false_iff.mpr hfalse
          have hnone : a.work.reverse.findIdx? Item.isUnf = none := by
            rw [List.findIdx?_eq_none_iff]
            intro it hit
            have hit' : it ∈ a.work := List.mem_reverse.mp hit
            have hnot : it.isUnf ≠ true := by
              intro ht
              have : SC.Phi.unfinishedAny a.work = true :=
                List.any_eq_true.mpr ⟨it, hit', ht⟩
              rw [this] at hfalse'
              exact Bool.noConfusion hfalse'
            exact Bool.eq_false_iff.mpr hnot
          unfold SC.Phi.focus at hf
          rw [hnone] at hf
          simp at hf
      unfold CA1V2J.reduce
      rw [if_pos hne]
      exact List.mem_map.mpr ⟨c, hm, rfl⟩
    have hnext := perform_mem_layer (q := q) (n := n + 1)
      (a := D3.advance L.block.g (permanents x.P w) a c.1 c.2) hstep hr
    have hlen : n + 1 + q.length = n + (c :: q).length := by simp; omega
    simpa [Path.perform, hlen] using hnext

private lemma route_append_iff {g : ℕ} :
    ∀ {q₁ q₂ : List (Path.Choice d)} {xs zs : List (Item d)},
      Path.Route g xs (q₁ ++ q₂) zs ↔
        ∃ ys, Path.Route g xs q₁ ys ∧ Path.Route g ys q₂ zs
  | [], q₂, xs, zs => ⟨fun h => ⟨xs, .nil xs, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | c :: q₁, q₂, xs, zs => by
    constructor
    · intro h
      cases h with
      | cons hm hrest =>
        obtain ⟨ys, h1, h2⟩ := (route_append_iff (q₁ := q₁) (q₂ := q₂)).mp hrest
        exact ⟨ys, .cons hm h1, h2⟩
    · rintro ⟨ys, h1, h2⟩
      cases h1 with
      | cons hm hrest =>
        exact .cons hm ((route_append_iff (q₁ := q₁) (q₂ := q₂)).mpr ⟨ys, hrest, h2⟩)

/-- Every choice `c ∈ q` along a `Path.Route` whose final replay is covered by `bs` has its
origin `c.1.word.s` inside some block span `B.span` (`B ∈ bs`). -/
lemma route_steps_covered {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {bs : List (D4.Block d)} :
    ∀ {q : List (Path.Choice d)} {n : ℕ} {a : Replay d x.t} {ys : List (Item d)},
      a ∈ P3.layer L p x w n →
      Path.Route L.block.g a.work q ys →
      P7.Shuffle.Covers bs (Path.perform L.block.g (permanents x.P w) a q) →
      ∀ c ∈ q, ∃ B ∈ bs, D4.inside B.span c.1.word.s = true := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _ _ _ _ _ _ c hc; cases hc
  | append_singleton q' c ih =>
    intro n a ys ha hrt hcov
    obtain ⟨mid, hrt1, hrt2⟩ := (route_append_iff (q₁ := q') (q₂ := [c])).mp hrt
    cases hrt2 with
    | cons hm hnil =>
      cases hnil
      let a' := Path.perform L.block.g (permanents x.P w) a q'
      have ha' : a' ∈ P3.layer L p x w (n + q'.length) := perform_mem_layer ha hrt1
      have hwork' : a'.work = mid := hrt1.work (permanents x.P w)
      have hm' : c.1 ∈ D3.moves L.block.g a'.work := by
        rw [hwork']; exact choice_mem_moves hm
      have hperf : Path.perform L.block.g (permanents x.P w) a (q' ++ [c]) =
          D3.advance L.block.g (permanents x.P w) a' c.1 c.2 := by
        simp [Path.perform, a']
      have ha_next : D3.advance L.block.g (permanents x.P w) a' c.1 c.2 ∈
          P3.layer L p x w (n + (q' ++ [c]).length) := by
        rw [← hperf]; exact perform_mem_layer ha hrt
      rw [hperf] at hcov
      have hinv := (P3.layer_valid p x L w hr hg ha').1
      have hacc := P4.accounts hd p x L w hr hg ha'
      have hbt1 := P7.Stretch.bounds_layer hr hg ha'
      have hbt2 := P7.Stretch.bounds_layer hr hg ha_next
      have hsw := P7.Shuffle.swept_span (a := a') hd hg hinv hm'
      obtain ⟨hcov', hreg⟩ := P7.Shuffle.Covers.preimage hd hg hinv hacc hbt1 hbt2 hm' hcov
      have hc_cov : ∃ B ∈ bs, D4.inside B.span c.1.word.s = true := by
        obtain ⟨z, hz, hmem⟩ := hreg c.1.word.s (mem_Icc.mpr hsw.hit)
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz
        have hIcc := mem_Icc.mp hmem
        exact ⟨B, hB, by simp [D4.inside, hIcc.1, hIcc.2]⟩
      intro c₀ hc₀
      rcases List.mem_append.mp hc₀ with hq' | hlast
      · exact ih ha hrt1 hcov' c₀ hq'
      · rw [List.mem_singleton.mp hlast]; exact hc_cov

/-- All moves in `D3.moves g work` act on the same focused word. -/
lemma moves_word_eq {g : ℕ} {work : List (Item d)} {m₁ m₂ : D3.Move d}
    (h1 : m₁ ∈ D3.moves g work) (h2 : m₂ ∈ D3.moves g work) :
    m₁.word = m₂.word := by
  unfold D3.moves at h1 h2
  cases hf : SC.Phi.focus work with
  | none => simp [hf] at h1
  | some v =>
    rcases v with ⟨pre, l, wd, r, post⟩
    simp only [hf, List.mem_filterMap, Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, rfl⟩ := h2
    rfl

/-- Forward step-by-step route recovery from per-block filtered `(origin, events)` lists. -/
lemma route_eq_of_block_filters {g : ℕ} {bs : List (D4.Block d)}
    (hpw : bs.Pairwise fun b₁ b₂ => b₁.span.2 + g < b₂.span.1)
    (_hord : ∀ B ∈ bs, B.span.1 ≤ B.span.2) :
    ∀ {xs : List (Item d)} {q₁ q₂ : List (Path.Choice d)} {ys₁ ys₂ : List (Item d)},
      Path.Route g xs q₁ ys₁ → Path.Route g xs q₂ ys₂ →
      (∀ c ∈ q₁, ∃ B ∈ bs, D4.inside B.span c.1.word.s = true) →
      (∀ c ∈ q₂, ∃ B ∈ bs, D4.inside B.span c.1.word.s = true) →
      (∀ B ∈ bs,
        (q₁.filter fun c => D4.inside B.span c.1.word.s).map (fun c => (c.1.word.s, c.1.events)) =
        (q₂.filter fun c => D4.inside B.span c.1.word.s).map (fun c => (c.1.word.s, c.1.events))) →
      q₁ = q₂ := by
  have huniqB : ∀ {B₁ B₂ : D4.Block d} {s : ℕ}, B₁ ∈ bs → B₂ ∈ bs →
      D4.inside B₁.span s = true → D4.inside B₂.span s = true → B₁ = B₂ := by
    intro B₁ B₂ s h1 h2 hs1 hs2
    have h1' : B₁.span.1 ≤ s ∧ s ≤ B₁.span.2 := by simpa [D4.inside] using hs1
    have h2' : B₂.span.1 ≤ s ∧ s ≤ B₂.span.2 := by simpa [D4.inside] using hs2
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h1
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h2
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hgap := hpw.rel_get_of_lt hij; omega
    · rfl
    · have hgap := hpw.rel_get_of_lt hji; omega
  intro xs q₁
  induction q₁ generalizing xs with
  | nil =>
    intro q₂ ys₁ ys₂ _ _ _ hcov₂ hfilt
    cases q₂ with
    | nil => rfl
    | cons c₂ q₂ =>
      obtain ⟨B, hB, hinside⟩ := hcov₂ c₂ List.mem_cons_self
      have h := hfilt B hB
      simp [hinside] at h
  | cons c₁ q₁ ih =>
    intro q₂ ys₁ ys₂ hr₁ hr₂ hcov₁ hcov₂ hfilt
    cases q₂ with
    | nil =>
      obtain ⟨B, hB, hinside⟩ := hcov₁ c₁ List.mem_cons_self
      have h := hfilt B hB
      simp [hinside] at h
    | cons c₂ q₂ =>
      cases hr₁ with
      | cons hm₁ hr₁' =>
        cases hr₂ with
        | cons hm₂ hr₂' =>
          have hword : c₁.1.word = c₂.1.word :=
            moves_word_eq (choice_mem_moves hm₁) (choice_mem_moves hm₂)
          have hs_eq : c₁.1.word.s = c₂.1.word.s := congrArg (fun wd => wd.s) hword
          obtain ⟨B₀, hB₀, hin₁⟩ := hcov₁ c₁ List.mem_cons_self
          have hin₂ : D4.inside B₀.span c₂.1.word.s = true := hs_eq ▸ hin₁
          have hhead := hfilt B₀ hB₀
          simp only [List.filter_cons, hin₁, hin₂, ↓reduceIte, List.map_cons, List.cons.injEq,
            Prod.mk.injEq] at hhead
          have hev : c₁.1.events = c₂.1.events := hhead.1.2
          have hc_eq : c₁ = c₂ := List.inj_on_of_nodup_map (Path.event_nd g xs) hm₁ hm₂ hev
          subst hc_eq
          congr 1
          refine ih hr₁' hr₂'
            (fun c hc => hcov₁ c (List.mem_cons_of_mem _ hc))
            (fun c hc => hcov₂ c (List.mem_cons_of_mem _ hc))
            fun B hB => ?_
          by_cases hBB : B = B₀
          · subst hBB; exact hhead.2
          · have hnot : D4.inside B.span c₁.1.word.s = false := by
              cases hval : D4.inside B.span c₁.1.word.s with
              | false => rfl
              | true => exact (hBB (huniqB hB hB₀ hval hin₁)).elim
            have h := hfilt B hB
            simpa [List.filter_cons, hnot] using h

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)

private lemma quad_pos' (Q : Quadrature d m) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have h0 := Q.exact 0 (Nat.zero_le _)
  simp at h0

/-- Canonical dummy quadrature sample `Fin x.t → Fin m` for `P7.Shuffle.allocate`. -/
private def defaultRho' (Q : Quadrature d m) (x : Instc d) : Fin x.t → Fin m :=
  fun _ => ⟨0, quad_pos' Q⟩

/-- Pairwise strict span ordering and `first ≤ last` for every placed configuration `z : Placed`. -/
lemma placed_parts_sorted (hx : OK (L₀).K ε p x) (z : Placed hd Q ε h p x w) :
    z.1.2.Pairwise (fun I J => I.recd.base.last + (L₀).block.g < J.recd.base.first) ∧
    (∀ I ∈ z.1.2, I.recd.base.first ≤ I.recd.base.last) := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨bs, gz, hgz, hlay⟩ := placed_layout hd Q ε h p x w z
  obtain ⟨hpw, hord⟩ := pairwise_of_grouped hd L₀ p x hr hg w gz
  have hcomp : compatible L₀ p x w z.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z.2).2
  have hfa := forall2_shape_of_layout (hgz ▸ hlay) hcomp
  have hpw' : z.1.2.Pairwise (fun I J => I.recd.base.last + (L₀).block.g < J.recd.base.first) := by
    refine List.pairwise_iff_get.mpr fun i j hij => ?_
    have hlen : z.1.2.length = bs.length := hfa.length_eq
    have hi := List.forall₂_iff_get.mp hfa
    have hbi := hi.2 i.val i.isLt (hlen ▸ i.isLt)
    have hbj := hi.2 j.val j.isLt (hlen ▸ j.isLt)
    have hgap := (List.pairwise_iff_get.mp hpw) ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩ hij
    simp only [List.get_eq_getElem] at hbi hbj hgap ⊢
    rw [hbi.2.1, hbj.1]
    exact hgap
  have hord' : ∀ I ∈ z.1.2, I.recd.base.first ≤ I.recd.base.last := by
    intro I hI
    obtain ⟨B, hB, hsh⟩ := forall2_mem_left hfa hI
    rw [hsh.1, hsh.2.1]
    exact hord B hB
  exact ⟨hpw', hord'⟩

/-- Every placed configuration's canonical part list is strictly ordered by `.core.recd.base.first`. -/
lemma placed_canon_pairwise_lt (hx : OK (L₀).K ε p x) (z : Placed hd Q ε h p x w) :
    (z.1.2.map (canonPart L₀ p)).Pairwise
      (fun a b => a.core.recd.base.first < b.core.recd.base.first) := by
  obtain ⟨hpw, hord⟩ := placed_parts_sorted hd Q ε h p x w hx z
  rw [List.pairwise_map]
  refine List.pairwise_iff_get.mpr fun i j hij => ?_
  have hgap := (List.pairwise_iff_get.mp hpw) i j hij
  have hle := hord (z.1.2.get i) (List.get_mem _ i)
  simp only [canonPart, stripHist_recd]
  omega

/-- The map `i ↦ canonPart L₀ p (z.1.2.get i)` is injective on `Fin z.1.2.length`. -/
lemma placed_canon_get_injective (hx : OK (L₀).K ε p x) (z : Placed hd Q ε h p x w) :
    Function.Injective (fun i : Fin z.1.2.length => canonPart L₀ p (z.1.2.get i)) := by
  have hpw := placed_canon_pairwise_lt hd Q ε h p x w hx z
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hlt := (List.pairwise_iff_get.mp hpw) ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ hij
    simp only [List.get_eq_getElem, List.getElem_map] at hlt
    have he' : (canonPart L₀ p z.1.2[i.val]).core.recd.base.first =
        (canonPart L₀ p z.1.2[j.val]).core.recd.base.first := congrArg (fun u => u.core.recd.base.first) he
    omega
  · rfl
  · have hlt := (List.pairwise_iff_get.mp hpw) ⟨j.val, by simp⟩ ⟨i.val, by simp⟩ hji
    simp only [List.get_eq_getElem, List.getElem_map] at hlt
    have he' : (canonPart L₀ p z.1.2[j.val]).core.recd.base.first =
        (canonPart L₀ p z.1.2[i.val]).core.recd.base.first := congrArg (fun u => u.core.recd.base.first) he.symm
    omega

/-- **Global Path Recovery Theorem**: a placed configuration `z : Placed` is uniquely determined
by the list `z.1.2.map (canonPart L₀ p)` of its canonical local parts. -/
theorem placed_canon_injective (hx : OK (L₀).K ε p x)
    {z₁ z₂ : Placed hd Q ε h p x w}
    (heq : z₁.1.2.map (canonPart L₀ p) = z₂.1.2.map (canonPart L₀ p)) :
    z₁ = z₂ := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨bs₁, g₁, hg₁, hlay₁⟩ := placed_layout hd Q ε h p x w z₁
  obtain ⟨bs₂, g₂, hg₂, hlay₂⟩ := placed_layout hd Q ε h p x w z₂
  -- Step 1: recover `bs₁ = bs₂`.
  have hwork_eq : z₁.1.2.map (fun I => I.hist.work) = z₂.1.2.map (fun I => I.hist.work) := by
    have := congrArg (List.map CanonPart.work) heq
    simpa [List.map_map, Function.comp_def, canonPart] using this
  have hbs_eq : bs₁ = bs₂ := by
    rw [← blocks_eq_of_layout hlay₁, ← blocks_eq_of_layout hlay₂]
    have := congrArg (List.map blockOfWork') hwork_eq
    simpa [List.map_map, Function.comp_def] using this
  subst hbs_eq
  obtain ⟨hpw, hord⟩ := pairwise_of_grouped hd L₀ p x hr hg w g₁
  -- Step 2: recover the global `Recipe` `z₁.1.1.1 = z₂.1.1.1`.
  let a₁ := Path.replayAt L₀ p x P₀ z₁.1.1
  let a₂ := Path.replayAt L₀ p x P₀ z₂.1.1
  have hsrc_list : bs₁.map (fun B => D4.restrictSource z₁.1.1.1.src B.span) =
      bs₁.map (fun B => D4.restrictSource z₂.1.1.1.src B.span) := by
    have hsrc_c : z₁.1.2.map (fun I => I.hist.src) = z₂.1.2.map (fun I => I.hist.src) := by
      have := congrArg (List.map CanonPart.src) heq
      simpa [List.map_map, Function.comp_def, canonPart] using this
    have h1 := congrArg (List.map Replay.src) hlay₁
    have h2 := congrArg (List.map Replay.src) hlay₂
    simp only [List.map_map, Function.comp_def, D4.restrictTo] at h1 h2
    rw [Slice.source_eq] at h1 h2
    rw [← h1, ← h2, hsrc_c]
  have hsrc_B : ∀ B ∈ bs₁, D4.restrictSource z₁.1.1.1.src B.span =
      D4.restrictSource z₂.1.1.1.src B.span := by
    intro B hB
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hB
    have hk := congrArg (fun l => l[k.val]?) hsrc_list
    simp only [List.getElem?_map, List.getElem?_eq_getElem k.isLt, Option.map_some,
      Option.some.injEq] at hk
    exact hk
  let f : ℕ → Bool := fun k => decide (∃ B ∈ bs₁, D4.inside B.span k = true)
  have hconf : ∀ (z : Placed hd Q ε h p x w) (g : Slice.Grouped L₀ p x P₀ bs₁),
      g.val = z.1.1 → SourceCut.Confined p.R f z.1.1.1 := by
    intro z g hgv n hn
    have ha : Path.replayAt L₀ p x P₀ g.val ∈ P3.layer L₀ p x w (CA1V2J.rounds L₀ p x P₀) :=
      Slice.final_mem g.property.1
    obtain ⟨l, hl, _⟩ := P3.layer_replay Q L₀ p x w (defaultRho' Q x) (CA1V2J.rounds L₀ p x P₀) ha
    have halloc := P7.Shuffle.allocate hd hr hg Q (defaultRho' Q x) ha hl g.property.2
    have hinv := (P3.layer_valid p x L₀ w hr hg ha).1
    have hacc := P4.accounts hd p x L₀ w hr hg ha
    obtain ⟨hs, _⟩ := P4.grouped_slices (by omega : 1 ≤ (L₀).block.g) hinv
      (P21.Gap.bounded hr hg ha) hacc (ws := []) (xs := (Path.replayAt L₀ p x P₀ g.val).work)
      (by simp) (by simp) (P3.separated hinv.gap hinv.lohi) g.property.2
    rw [← hgv, ← Slice.source_eq L₀ p x P₀ g.val] at hn
    obtain ⟨u, hu, hnu⟩ := P4.Slices.cover hs n hn (P4.Account.cover hacc n hn)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    obtain ⟨B, hB, hyB⟩ := List.mem_flatMap.mp hy
    obtain ⟨hlo, hhi⟩ := halloc.inside B hB y hyB
    have hIcc := mem_Icc.mp hnu
    exact decide_eq_true ⟨B, hB, by simp only [D4.inside, decide_eq_true_eq]; exact ⟨hlo.trans hIcc.1, hIcc.2.trans hhi⟩⟩
  have hv₁ : z₁.1.1.1.Valid := ((Path.mem_indices L₀ p x P₀).mp (hg₁ ▸ g₁.property.1)).1
  have hv₂ : z₂.1.1.1.Valid := ((Path.mem_indices L₀ p x P₀).mp (hg₂ ▸ g₂.property.1)).1
  have hm₁ := SourceCut.mask_self hv₁ (hconf z₁ g₁ hg₁)
  have hm₂ := SourceCut.mask_self hv₂ (hconf z₂ g₂ hg₂)
  have hrec_eq : z₁.1.1.1 = z₂.1.1.1 := by
    rw [← hm₁, ← hm₂]
    have hmask_B : ∀ B ∈ bs₁, SourceCut.mask (D4.inside B.span) z₁.1.1.1 =
        SourceCut.mask (D4.inside B.span) z₂.1.1.1 :=
      fun B hB => mask_eq_of_restrictSource_eq (hsrc_B B hB)
    cases hr1 : z₁.1.1.1 with
    | mk pin₁ arm₁ ends₁ side₁ cen₁ =>
      cases hr2 : z₂.1.1.1 with
      | mk pin₂ arm₂ ends₂ side₂ cen₂ =>
        rw [hr1, hr2] at hmask_B
        simp only [SourceCut.mask, P3.Cut.Recipe.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_cases hf0 : f 0 = true
          · obtain ⟨B, hB, hin⟩ := of_decide_eq_true hf0
            have h0 := congrArg P3.Cut.Recipe.pin (hmask_B B hB)
            simp [SourceCut.mask, hin, hf0] at h0 ⊢
            exact h0
          · simp [hf0]
        · funext k
          by_cases hfk : f k.val = true
          · obtain ⟨B, hB, hin⟩ := of_decide_eq_true hfk
            have hk := congrFun (congrArg P3.Cut.Recipe.arm (hmask_B B hB)) k
            simp [SourceCut.mask, hin, hfk] at hk ⊢
            exact hk
          · simp [hfk]
        · funext k
          by_cases hfk : f k.val = true
          · obtain ⟨B, hB, hin⟩ := of_decide_eq_true hfk
            have hk := congrFun (congrArg P3.Cut.Recipe.ends (hmask_B B hB)) k
            simp [SourceCut.mask, hin, hfk] at hk ⊢
            exact hk
          · simp [hfk]
        · funext k
          by_cases hfk : f k.val = true
          · obtain ⟨B, hB, hin⟩ := of_decide_eq_true hfk
            have hk := congrFun (congrArg P3.Cut.Recipe.side (hmask_B B hB)) k
            simp [SourceCut.mask, hin, hfk] at hk ⊢
            exact hk
          · simp [hfk]
        · ext k
          simp only [mem_filter]
          by_cases hfk : f k.val = true
          · obtain ⟨B, hB, hin⟩ := of_decide_eq_true hfk
            have hk := congrArg (fun r => k ∈ r.cen) (hmask_B B hB)
            simp [SourceCut.mask, hin, hfk] at hk ⊢
            exact hk
          · simp [hfk]
  -- Step 3: recover the global route `z₁.1.1.2 = z₂.1.1.2`.
  have hsteps_B : ∀ B ∈ bs₁,
      ((D4.restrictTo (L₀).block.g p.R a₁ B).steps.map fun s => (s.origin, D4.events s)) =
      ((D4.restrictTo (L₀).block.g p.R a₂ B).steps.map fun s => (s.origin, D4.events s)) := by
    have hsk_c : z₁.1.2.map (fun I => I.hist.steps.map fun s => (s.origin, D4.events s)) =
        z₂.1.2.map (fun I => I.hist.steps.map fun s => (s.origin, D4.events s)) := by
      have := congrArg (List.map CanonPart.stepKeys) heq
      simpa [List.map_map, Function.comp_def, canonPart] using this
    have h1 := congrArg (List.map fun h : Replay d x.t => h.steps.map fun s => (s.origin, D4.events s)) hlay₁
    have h2 := congrArg (List.map fun h : Replay d x.t => h.steps.map fun s => (s.origin, D4.events s)) hlay₂
    simp only [List.map_map, Function.comp_def] at h1 h2
    have hlist : bs₁.map (fun B => (D4.restrictTo (L₀).block.g p.R a₁ B).steps.map fun s => (s.origin, D4.events s)) =
        bs₁.map (fun B => (D4.restrictTo (L₀).block.g p.R a₂ B).steps.map fun s => (s.origin, D4.events s)) := by
      change _ = _ at h1 h2
      rw [← h1, ← h2, hsk_c]
    intro B hB
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hB
    have hk := congrArg (fun l => l[k.val]?) hlist
    simp only [List.getElem?_map, List.getElem?_eq_getElem k.isLt, Option.map_some,
      Option.some.injEq] at hk
    exact hk
  obtain ⟨_, ys₁, hrt₁, _⟩ := (Path.mem_indices L₀ p x P₀).mp (hg₁ ▸ g₁.property.1)
  obtain ⟨_, ys₂, hrt₂, _⟩ := (Path.mem_indices L₀ p x P₀).mp (hg₂ ▸ g₂.property.1)
  have hcov_of : ∀ (z : Placed hd Q ε h p x w) (g : Slice.Grouped L₀ p x P₀ bs₁),
      g.val = z.1.1 →
      ∀ {ys : List (Item d)}, Path.Route (L₀).block.g (CA1V2J.start L₀ p x P₀ z.1.1.1.src).work z.1.1.2 ys →
      ∀ c ∈ z.1.1.2, ∃ B ∈ bs₁, D4.inside B.span c.1.word.s = true := by
    intro z g hgv ys hrt
    have ha_fin : Path.replayAt L₀ p x P₀ g.val ∈ CA1V2J.finals L₀ p x P₀ := Slice.final_mem g.property.1
    obtain ⟨l, hl, _⟩ := P3.layer_replay Q L₀ p x w (defaultRho' Q x) (CA1V2J.rounds L₀ p x P₀) ha_fin
    have halloc := P7.Shuffle.allocate hd hr hg Q (defaultRho' Q x) ha_fin hl g.property.2
    have hcov : P7.Shuffle.Covers bs₁ (Path.replayAt L₀ p x P₀ z.1.1) := by
      rw [← hgv]
      exact P7.Shuffle.Allocation.covers_work halloc hd hr hg ha_fin g.property.2
    have h0 : CA1V2J.start L₀ p x P₀ z.1.1.1.src ∈ P3.layer L₀ p x w 0 := by
      simp only [P3.layer, Function.iterate_zero_apply]
      exact List.mem_map.mpr ⟨z.1.1.1.src,
        ((Path.mem_indices L₀ p x P₀).mp (hgv ▸ g.property.1)).1.mem, rfl⟩
    exact route_steps_covered hd hr hg h0 hrt hcov
  have hcov₁ := hcov_of z₁ g₁ hg₁ hrt₁
  have hcov₂ := hcov_of z₂ g₂ hg₂ hrt₂
  have hfilt : ∀ B ∈ bs₁,
      (z₁.1.1.2.filter fun c => D4.inside B.span c.1.word.s).map (fun c => (c.1.word.s, c.1.events)) =
      (z₂.1.1.2.filter fun c => D4.inside B.span c.1.word.s).map (fun c => (c.1.word.s, c.1.events)) := by
    intro B hB
    have hB_steps := hsteps_B B hB
    have hrewrite : ∀ (idx : Path.Index d x.t),
        ((D4.restrictTo (L₀).block.g p.R (Path.replayAt L₀ p x P₀ idx) B).steps.map
          fun s => (s.origin, D4.events s)) =
        ((idx.2.filter fun c => D4.inside B.span c.1.word.s).map fun c =>
          (c.1.word.s, c.1.events.flatMap D3.eventTape)) := by
      intro idx
      simp only [D4.restrictTo, Path.replayAt, Path.perform_steps]
      have hstart_nil : (CA1V2J.start L₀ p x P₀ idx.1.src).steps = [] := rfl
      rw [hstart_nil, List.nil_append, List.filter_map, List.map_map]
      simp only [Function.comp_def]
      have hpred : (fun c : Path.Choice d =>
          D4.inside B.span (c.1.record (L₀).block.g (insert 0 (insert x.t P₀)) c.2).origin) =
          (fun c : Path.Choice d => D4.inside B.span c.1.word.s) := rfl
      rw [hpred]
      refine List.map_congr_left fun c _ => ?_
      rw [P7.record_events]
      rfl
    rw [hrewrite z₁.1.1, hrewrite z₂.1.1] at hB_steps
    have hinj : Function.Injective (fun pr : ℕ × List (Ev d) => (pr.1, pr.2.flatMap D3.eventTape)) := by
      rintro ⟨n₁, es₁⟩ ⟨n₂, es₂⟩ hpr
      simp only [Prod.mk.injEq] at hpr
      exact Prod.ext hpr.1 (P7.events_injective hd hpr.2)
    have hmap : ((z₁.1.1.2.filter fun c => D4.inside B.span c.1.word.s).map
          (fun c => (c.1.word.s, c.1.events))).map
          (fun pr : ℕ × List (Ev d) => (pr.1, pr.2.flatMap D3.eventTape)) =
        ((z₂.1.1.2.filter fun c => D4.inside B.span c.1.word.s).map
          (fun c => (c.1.word.s, c.1.events))).map
          (fun pr : ℕ × List (Ev d) => (pr.1, pr.2.flatMap D3.eventTape)) := by
      simpa only [List.map_map, Function.comp_def] using hB_steps
    exact List.map_injective_iff.mpr hinj hmap
  have hq_eq : z₁.1.1.2 = z₂.1.1.2 :=
    route_eq_of_block_filters hpw hord hrt₁ (hrec_eq ▸ hrt₂) hcov₁ hcov₂ hfilt
  have hidx_eq : z₁.1.1 = z₂.1.1 := Prod.ext hrec_eq hq_eq
  -- Step 4: recover `z₁.1.2 = z₂.1.2`.
  have hhist_eq : z₁.1.2.map Part.hist = z₂.1.2.map Part.hist := by
    rw [hlay₁, hlay₂, hidx_eq]
  have hstrip_eq : z₁.1.2.map stripHist = z₂.1.2.map stripHist := by
    have := congrArg (List.map CanonPart.core) heq
    simpa [List.map_map, Function.comp_def, canonPart] using this
  have hlen : z₁.1.2.length = z₂.1.2.length := by
    have := congrArg List.length hstrip_eq; simpa using this
  have hc_eq : z₁.1.2 = z₂.1.2 := by
    refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
    have hs := congrArg (fun l => l[k]?) hstrip_eq
    have hh := congrArg (fun l => l[k]?) hhist_eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.map_some, Option.some.injEq] at hs hh
    exact part_eq_of_stripHist_and_hist hs hh
  exact Subtype.ext (Prod.ext hidx_eq hc_eq)

open Classical in
/-- Unordered-finset form of the Global Path Recovery Theorem. -/
theorem placed_canon_toFinset_injective (hx : OK (L₀).K ε p x)
    {z₁ z₂ : Placed hd Q ε h p x w}
    (heq : (z₁.1.2.map (canonPart L₀ p)).toFinset = (z₂.1.2.map (canonPart L₀ p)).toFinset) :
    z₁ = z₂ := by
  refine placed_canon_injective hd Q ε h p x w hx ?_
  exact list_eq_of_pairwise_lt_toFinset_eq (fun u => u.core.recd.base.first)
    (placed_canon_pairwise_lt hd Q ε h p x w hx z₁)
    (placed_canon_pairwise_lt hd Q ε h p x w hx z₂) heq

/-! ### Time-support disjointness of `ReplayScale.collect` across parts of a placed configuration -/

lemma entry_restrictSource_eq_nil {s : Source d t} {z : D2.Span} {k : Fin t}
    (hk : D4.inside z k.val = false) :
    ReplayScale.entry (D4.restrictSource s z) k = [] := by
  have hnc : k ∉ (D4.restrictSource s z).centered := by
    simp [D4.restrictSource, D2.source, hk]
  have hrow : D2.row (D4.restrictSource s z) k = fun _ => (false, none) := by
    unfold D4.restrictSource
    rw [D2.row_source]
    simp [hk]
  have hnl : ¬ (D2.labels (D2.row (D4.restrictSource s z) k)).Nonempty := by
    rw [hrow]
    rintro ⟨j, hj⟩
    simp [D2.labels, D2.selected] at hj
  simp [ReplayScale.entry, hnc, hnl]

lemma collect_eq_nil_of_entry_nil {s : Source d t} {zs : List D4.Span} {k : Fin t}
    (he : ReplayScale.entry s k = []) :
    ReplayScale.collect s zs k = [] := by
  unfold ReplayScale.collect
  refine List.flatMap_eq_nil_iff.mpr fun z _ => ?_
  split_ifs <;> simp [he]

/-- Every part `I ∈ z.1.2` (`z : Placed`) has `ReplayScale.collect` supported inside
`Icc I.recd.base.first I.recd.base.last`. -/
lemma part_collect_subset_span {z : Placed hd Q ε h p x w} {I : Part d x.t} (hI : I ∈ z.1.2)
    {k : Fin x.t} (hne : ReplayScale.collect I.hist.src (ReplayScale.spans L₀ p I.hist) k ≠ []) :
    k.val ∈ Icc I.recd.base.first I.recd.base.last := by
  obtain ⟨bs, gz, hgz, hlay⟩ := placed_layout hd Q ε h p x w z
  have hcomp : compatible L₀ p x w z.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z.2).2
  have hfa := forall2_shape_of_layout (hgz ▸ hlay) hcomp
  obtain ⟨B, _, hf, hl, _, hhist⟩ := forall2_mem_left hfa hI
  rw [hf, hl]
  by_contra hnot
  have hins : D4.inside B.span k.val = false := by
    have : ¬ (B.span.1 ≤ k.val ∧ k.val ≤ B.span.2) := fun hc => hnot (mem_Icc.mpr hc)
    simp [D4.inside, this]
  have hsrc : I.hist.src = D4.restrictSource (Path.replayAt L₀ p x P₀ gz.val).src B.span := by
    rw [hhist]; rfl
  have hnil : ReplayScale.collect I.hist.src (ReplayScale.spans L₀ p I.hist) k = [] := by
    rw [hsrc]
    exact collect_eq_nil_of_entry_nil (entry_restrictSource_eq_nil hins)
  exact hne hnil

/-- Distinct parts in a placed configuration `z : Placed` have disjoint `Copies.keep (collect ...)`
time supports (no two parts can contribute to `ReplayScale.owners` at the same `k : Fin x.t`). -/
lemma part_keep_disjoint (hx : OK (L₀).K ε p x) (z : Placed hd Q ε h p x w)
    {i j : Fin z.1.2.length} (hne : i ≠ j) (k : Fin x.t) :
    Copies.keep (ReplayScale.collect (z.1.2.get i).hist.src
        (ReplayScale.spans L₀ p (z.1.2.get i).hist) k) = [] ∨
    Copies.keep (ReplayScale.collect (z.1.2.get j).hist.src
        (ReplayScale.spans L₀ p (z.1.2.get j).hist) k) = [] := by
  by_contra hboth
  push Not at hboth
  have hc1 : ReplayScale.collect (z.1.2.get i).hist.src
      (ReplayScale.spans L₀ p (z.1.2.get i).hist) k ≠ [] := by
    intro he; rw [he] at hboth; exact hboth.1 rfl
  have hc2 : ReplayScale.collect (z.1.2.get j).hist.src
      (ReplayScale.spans L₀ p (z.1.2.get j).hist) k ≠ [] := by
    intro he; rw [he] at hboth; exact hboth.2 rfl
  have hk1 := mem_Icc.mp (part_collect_subset_span hd Q ε h p x w (List.get_mem _ i) hc1)
  have hk2 := mem_Icc.mp (part_collect_subset_span hd Q ε h p x w (List.get_mem _ j) hc2)
  obtain ⟨hpw, _⟩ := placed_parts_sorted hd Q ε h p x w hx z
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hgap := (List.pairwise_iff_get.mp hpw) i j hij; omega
  · exact hne rfl
  · have hgap := (List.pairwise_iff_get.mp hpw) j i hji; omega

end PathRecovery

/-! ## 2. Emission-graph connected component decomposition and `altCore.Fine` builder -/

section FineBuilder
variable {d m t : ℕ}

/-- Canonical `Copies.keep` list of a `CanonPart` at time `k : Fin t`. -/
def partKeep (u : CanonPart d t) (k : Fin t) : List (D2.Row d) :=
  Copies.keep (ReplayScale.collect u.src u.spans k)

/-- Decorated canonical part node: a `CanonPart` paired with one `Option (CanonPart)` per row of
`D4.rows u.core.recd` (`some tgt` for an active `.z4` reader choosing emitter `tgt`, `none` for
every non-active row). -/
abbrev CanonNode (d t : ℕ) := CanonPart d t × List (Option (CanonPart d t))

/-- A connected component of decorated canonical part nodes. -/
abbrev CanonComp (d t : ℕ) := Finset (CanonNode d t)

/-- Weight of a single decorated node `u` given per-part weight `partW` and edge weight `edgeW`. -/
def nodeWeight (partW : CanonPart d t → ℝ) (edgeW : P7.Entry d → CanonPart d t → ℝ)
    (u : CanonNode d t) : ℝ :=
  partW u.1 *
    (List.zipWith (fun q opt =>
      match opt with
      | none => (1 : ℝ)
      | some tgt => edgeW (u.1.core.recd, q) tgt) (D4.rows u.1.core.recd) u.2).prod

private lemma list_prod_zipWith_nonneg {α β : Type*} (f : α → β → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) : ∀ (l₁ : List α) (l₂ : List β), 0 ≤ (List.zipWith f l₁ l₂).prod
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact mul_nonneg (hf a b) (list_prod_zipWith_nonneg f hf l₁ l₂)

lemma nodeWeight_nonneg {partW : CanonPart d t → ℝ} {edgeW : P7.Entry d → CanonPart d t → ℝ}
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ e tgt, 0 ≤ edgeW e tgt) (u : CanonNode d t) :
    0 ≤ nodeWeight partW edgeW u := by
  refine mul_nonneg (hpW u.1) (list_prod_zipWith_nonneg _ (fun q opt => ?_) _ _)
  cases opt with
  | none => exact zero_le_one
  | some tgt => exact heW _ tgt

/-- Weight of a canonical component `γ`: the product of `nodeWeight` over all nodes `u ∈ γ`. -/
def compWeight (partW : CanonPart d t → ℝ) (edgeW : P7.Entry d → CanonPart d t → ℝ)
    (γ : CanonComp d t) : ℝ :=
  ∏ u ∈ γ, nodeWeight partW edgeW u

lemma compWeight_nonneg {partW : CanonPart d t → ℝ} {edgeW : P7.Entry d → CanonPart d t → ℝ}
    (hpW : ∀ u, 0 ≤ partW u) (heW : ∀ e tgt, 0 ≤ edgeW e tgt) (γ : CanonComp d t) :
    0 ≤ compWeight partW edgeW γ :=
  prod_nonneg fun u _ => nodeWeight_nonneg hpW heW u

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

lemma partKeep_canonPart (I : Part d x.t) (k : Fin x.t) :
    partKeep (canonPart L₀ p I) k =
      Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L₀ p I.hist) k) := rfl

open Classical in
/-- Free marked sites of a canonical component `γ`. -/
def compMarks (γ : CanonComp d x.t) : Finset (Fin x.t) :=
  univ.filter fun j => (Fin.rev j).val ∉ permBare x.P w ∧ ∃ u ∈ γ, partKeep u.1 (Fin.rev j) ≠ []

open Classical in
/-- Singleton free marked sites of a canonical component `γ`. -/
def compSingles (γ : CanonComp d x.t) : Finset (Fin x.t) :=
  univ.filter fun j =>
    (Fin.rev j).val ∉ permBare x.P w ∧ ∃ u ∈ γ, (partKeep u.1 (Fin.rev j)).length = 1

open Classical in
/-- Permanent signature of a canonical component `γ`. -/
def compSig (γ : CanonComp d x.t) : Finset ℕ :=
  (permBare x.P w).filter fun n =>
    if hn : n < x.t then ∃ u ∈ γ, partKeep u.1 ⟨n, hn⟩ ≠ [] else False

lemma compSingles_sub (γ : CanonComp d x.t) : compSingles x w γ ⊆ compMarks x w γ := by
  classical
  intro j hj
  obtain ⟨_, hnp, u, hu, hlen⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_univ _, hnp, u, hu, fun he => ?_⟩
  rw [he] at hlen; simp at hlen

/-- Row-wise choice map for a purely-required placed configuration `r : PlacedReq`:
for each part index `i : Fin c.length` and row index `q : Fin (D4.rows (c.get i).recd).length`,
assigns an optional target emitter part index in `Fin c.length`. -/
abbrev ChoiceMap (r : PlacedReq hd Q ε h p x w) :=
  ∀ i : Fin r.1.1.2.length,
    Fin (D4.rows (r.1.1.2.get i).recd).length → Option (Fin r.1.1.2.length)

/-- Predicate that a `ChoiceMap` assigns `some j` iff `(i, q)` is an active `.z4` reader at `η`. -/
def ValidChoice (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) : Prop :=
  ∀ (i : Fin r.1.1.2.length) (q : Fin (D4.rows (r.1.1.2.get i).recd).length),
    (f i q).isSome ↔
      P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
        ((r.1.1.2.get i).recd, (D4.rows (r.1.1.2.get i).recd).get q)

open Classical in
/-- Finite set of all valid `ChoiceMap`s for `r : PlacedReq` at sample `η`. -/
def validChoices (r : PlacedReq hd Q ε h p x w) :
    Finset (ChoiceMap hd Q ε h p x w r) :=
  univ.filter (ValidChoice hd Q ε h p x w η r)

/-- Decorated `CanonNode` attached to part index `i` of `r` under choice map `f`. -/
def mkNode (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    (i : Fin r.1.1.2.length) : CanonNode d x.t :=
  (canonPart L₀ p (r.1.1.2.get i),
    (List.finRange (D4.rows (r.1.1.2.get i).recd).length).map fun q =>
      (f i q).map fun j => canonPart L₀ p (r.1.1.2.get j))

/-- Symmetric adjacency on part indices of `r` induced by `Fibre.sites` overlap and `f`-edges. -/
def partAdj (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    (i j : Fin r.1.1.2.length) : Prop :=
  ¬ Disjoint (Fibre.sites L₀ (r.1.1.2.get i)) (Fibre.sites L₀ (r.1.1.2.get j)) ∨
  (∃ q, f i q = some j) ∨ (∃ q, f j q = some i)

lemma partAdj_symm (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    {i j : Fin r.1.1.2.length} (hadj : partAdj hd Q ε h p x w r f i j) :
    partAdj hd Q ε h p x w r f j i := by
  rcases hadj with hd' | h1 | h2
  · exact Or.inl fun hdj => hd' hdj.symm
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- Connected-component equivalence relation on `Fin r.1.1.2.length`. -/
def partReach (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    Fin r.1.1.2.length → Fin r.1.1.2.length → Prop :=
  Relation.ReflTransGen (partAdj hd Q ε h p x w r f)

lemma partReach_refl (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    (i : Fin r.1.1.2.length) : partReach hd Q ε h p x w r f i i :=
  Relation.ReflTransGen.refl

lemma partReach_symm (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    {i j : Fin r.1.1.2.length} (hreach : partReach hd Q ε h p x w r f i j) :
    partReach hd Q ε h p x w r f j i := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (partAdj_symm hd Q ε h p x w r f hstep)) ih

lemma partReach_trans (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    {i j k : Fin r.1.1.2.length}
    (h1 : partReach hd Q ε h p x w r f i j) (h2 : partReach hd Q ε h p x w r f j k) :
    partReach hd Q ε h p x w r f i k :=
  Relation.ReflTransGen.trans h1 h2

open Classical in
/-- Connected-component equivalence class of index `i` in `Fin r.1.1.2.length`. -/
def eqClass (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    (i : Fin r.1.1.2.length) : Finset (Fin r.1.1.2.length) :=
  univ.filter fun j => partReach hd Q ε h p x w r f i j

open Classical in
/-- Canonical component configuration `ρ : Finset (CanonComp d x.t)` associated to `(r, f)`. -/
def mkComp (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    Finset (CanonComp d x.t) :=
  univ.image fun i => (eqClass hd Q ε h p x w r f i).image (mkNode hd Q ε h p x w r f)

lemma mkNode_injective (hx : OK (L₀).K ε p x)
    (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    Function.Injective (mkNode hd Q ε h p x w r f) := by
  intro i j he
  exact placed_canon_get_injective hd Q ε h p x w hx r.1 (congrArg Prod.fst he)

lemma eqClass_eq_or_disjoint (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    (i j : Fin r.1.1.2.length) :
    eqClass hd Q ε h p x w r f i = eqClass hd Q ε h p x w r f j ∨
    Disjoint (eqClass hd Q ε h p x w r f i) (eqClass hd Q ε h p x w r f j) := by
  classical
  by_cases hreach : partReach hd Q ε h p x w r f i j
  · left
    ext k
    simp only [eqClass, mem_filter, mem_univ, true_and]
    exact ⟨fun hik => partReach_trans hd Q ε h p x w r f (partReach_symm hd Q ε h p x w r f hreach) hik,
      fun hjk => partReach_trans hd Q ε h p x w r f hreach hjk⟩
  · right
    refine disjoint_left.mpr fun k hki hkj => hreach ?_
    exact partReach_trans hd Q ε h p x w r f (mem_filter.mp hki).2
      (partReach_symm hd Q ε h p x w r f (mem_filter.mp hkj).2)

open Classical in
lemma mkComp_biUnion_eq (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    (mkComp hd Q ε h p x w r f).biUnion id = univ.image (mkNode hd Q ε h p x w r f) := by
  ext u
  simp only [mkComp, mem_biUnion, mem_image, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨γ, ⟨i, rfl⟩, hu⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    exact ⟨j, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(eqClass hd Q ε h p x w r f i).image (mkNode hd Q ε h p x w r f), ⟨i, rfl⟩,
      mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, partReach_refl hd Q ε h p x w r f i⟩, rfl⟩⟩

open Classical in
lemma mkComp_parts_toFinset (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    ((mkComp hd Q ε h p x w r f).biUnion id).image Prod.fst =
      (r.1.1.2.map (canonPart L₀ p)).toFinset := by
  rw [mkComp_biUnion_eq, image_image]
  ext cp
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_map, Function.comp_def,
    mkNode]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r.1.1.2.get i, List.get_mem _ i, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨i, rfl⟩

/-- **Exact product factorization of `compWeight` across `mkComp r f`**. -/
theorem mkComp_prod (hx : OK (L₀).K ε p x)
    (partW : CanonPart d x.t → ℝ) (edgeW : P7.Entry d → CanonPart d x.t → ℝ)
    (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    ∏ γ ∈ mkComp hd Q ε h p x w r f, compWeight partW edgeW γ =
      ∏ i : Fin r.1.1.2.length, nodeWeight partW edgeW (mkNode hd Q ε h p x w r f i) := by
  classical
  have hinj := mkNode_injective hd Q ε h p x w hx r f
  have hdisj : Set.PairwiseDisjoint (mkComp hd Q ε h p x w r f : Set (CanonComp d x.t)) id := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hγ₁
    obtain ⟨i₂, _, rfl⟩ := mem_image.mp hγ₂
    rcases eqClass_eq_or_disjoint hd Q ε h p x w r f i₁ i₂ with he | hdj
    · exact (hne (by rw [he])).elim
    · refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
      obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp hu₁
      obtain ⟨k₂, hk₂, hek⟩ := mem_image.mp hu₂
      exact disjoint_left.mp hdj hk₁ (hinj hek ▸ hk₂)
  unfold compWeight
  have hbi := Finset.prod_biUnion (s := mkComp hd Q ε h p x w r f) (t := id)
    (f := fun u => nodeWeight partW edgeW u) hdisj
  rw [mkComp_biUnion_eq, Finset.prod_image (fun i _ j _ he => hinj he)] at hbi
  exact hbi.symm

open Classical in
/-- **Global injectivity of `(r, f) ↦ mkComp r f`** on all pairs `(r : PlacedReq, f : ChoiceMap r)`. -/
theorem mkComp_injective (hx : OK (L₀).K ε p x)
    {r₁ r₂ : PlacedReq hd Q ε h p x w}
    {f₁ : ChoiceMap hd Q ε h p x w r₁} {f₂ : ChoiceMap hd Q ε h p x w r₂}
    (heq : mkComp hd Q ε h p x w r₁ f₁ = mkComp hd Q ε h p x w r₂ f₂) :
    (⟨r₁, f₁⟩ : Σ r : PlacedReq hd Q ε h p x w, ChoiceMap hd Q ε h p x w r) = ⟨r₂, f₂⟩ := by
  have hparts : (r₁.1.1.2.map (canonPart L₀ p)).toFinset =
      (r₂.1.1.2.map (canonPart L₀ p)).toFinset := by
    rw [← mkComp_parts_toFinset hd Q ε h p x w r₁ f₁,
        ← mkComp_parts_toFinset hd Q ε h p x w r₂ f₂, heq]
  have hr_eq : r₁ = r₂ := Subtype.ext (placed_canon_toFinset_injective hd Q ε h p x w hx hparts)
  subst hr_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hnodes : univ.image (mkNode hd Q ε h p x w r₁ f₁) =
      univ.image (mkNode hd Q ε h p x w r₁ f₂) := by
    rw [← mkComp_biUnion_eq hd Q ε h p x w r₁ f₁, ← mkComp_biUnion_eq hd Q ε h p x w r₁ f₂, heq]
  have hcan_inj := placed_canon_get_injective hd Q ε h p x w hx r₁.1
  funext i q
  have hmem : mkNode hd Q ε h p x w r₁ f₁ i ∈ univ.image (mkNode hd Q ε h p x w r₁ f₂) := by
    rw [← hnodes]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, _, hj⟩ := mem_image.mp hmem
  have hji : j = i := hcan_inj (congrArg Prod.fst hj)
  rw [hji] at hj
  have hlist := congrArg Prod.snd hj
  simp only [mkNode] at hlist
  have hq := congrArg (fun l => l[q.val]?) hlist
  have hlt : q.val < (List.finRange (D4.rows (r₁.1.1.2.get i).recd).length).length := by simp
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange] at hq
  simp only [Option.map_some, Option.some.injEq, Fin.cast_mk, Fin.eta] at hq
  change f₁ i q = f₂ i q
  cases h1 : f₁ i q with
  | none =>
    cases h2 : f₂ i q with
    | none => rfl
    | some k₂ => rw [h1, h2] at hq; simp at hq
  | some k₁ =>
    cases h2 : f₂ i q with
    | none => rw [h1, h2] at hq; simp at hq
    | some k₂ =>
      rw [h1, h2] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      exact congrArg some (hcan_inj hq.symm)

/-! ### Disjointness, signature, and `Allows` laws for `mkComp r f` -/

lemma owners_keep_eq_of_unique_part (hx : OK (L₀).K ε p x) (z : Placed hd Q ε h p x w)
    (k : Fin x.t) :
    (∀ i : Fin z.1.2.length, partKeep (canonPart L₀ p (z.1.2.get i)) k = []) ∧
      Copies.keep (ReplayScale.owners L₀ p z.1.2 k) = [] ∨
    ∃ i : Fin z.1.2.length,
      partKeep (canonPart L₀ p (z.1.2.get i)) k ≠ [] ∧
      Copies.keep (ReplayScale.owners L₀ p z.1.2 k) = partKeep (canonPart L₀ p (z.1.2.get i)) k ∧
      ∀ j : Fin z.1.2.length, j ≠ i → partKeep (canonPart L₀ p (z.1.2.get j)) k = [] := by
  have hflat : Copies.keep (ReplayScale.owners L₀ p z.1.2 k) =
      (List.finRange z.1.2.length).flatMap fun i => partKeep (canonPart L₀ p (z.1.2.get i)) k := by
    have hown : ∀ l : List (Part d x.t),
        Copies.keep (ReplayScale.owners L₀ p l k) =
          l.flatMap fun I => partKeep (canonPart L₀ p I) k := by
      intro l
      induction l with
      | nil => rfl
      | cons I l ih =>
        rw [keep_owners_cons, ih, List.flatMap_cons]
        rfl
    rw [hown]
    conv_lhs => rw [← List.ofFn_get z.1.2]
    rw [List.ofFn_eq_map, List.flatMap_map]
  by_cases hex : ∃ i : Fin z.1.2.length, partKeep (canonPart L₀ p (z.1.2.get i)) k ≠ []
  · right
    obtain ⟨i, hi⟩ := hex
    have hother : ∀ j : Fin z.1.2.length, j ≠ i → partKeep (canonPart L₀ p (z.1.2.get j)) k = [] := by
      intro j hji
      rcases part_keep_disjoint hd Q ε h p x w hx z hji k with h | h
      · exact h
      · exact (hi h).elim
    refine ⟨i, hi, ?_, hother⟩
    rw [hflat]
    have hsum : ∀ (l : List (Fin z.1.2.length)), l.Nodup → i ∈ l →
        (l.flatMap fun j => partKeep (canonPart L₀ p (z.1.2.get j)) k) =
          partKeep (canonPart L₀ p (z.1.2.get i)) k := by
      intro l hnd him
      induction l with
      | nil => cases him
      | cons a l ih =>
        obtain ⟨hnal, hndl⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp him with rfl | him'
        · have hrest : (l.flatMap fun j => partKeep (canonPart L₀ p (z.1.2.get j)) k) = [] :=
            List.flatMap_eq_nil_iff.mpr fun j hj => hother j (fun h => hnal (h ▸ hj))
          rw [hrest, List.append_nil]
        · have hne : a ≠ i := fun h => hnal (h ▸ him')
          rw [hother a hne, List.nil_append]
          exact ih hndl him'
    exact hsum (List.finRange z.1.2.length) (List.nodup_finRange _) (List.mem_finRange i)
  · left
    push Not at hex
    refine ⟨hex, ?_⟩
    rw [hflat]
    exact List.flatMap_eq_nil_iff.mpr fun i _ => hex i

lemma mkComp_sep (hx : OK (L₀).K ε p x)
    (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r)
    {γ γ' : CanonComp d x.t} (hγ : γ ∈ mkComp hd Q ε h p x w r f)
    (hγ' : γ' ∈ mkComp hd Q ε h p x w r f) (hne : γ ≠ γ') :
    Disjoint (compMarks x w γ) (compMarks x w γ') ∧
    Disjoint (compSig x w γ) (compSig x w γ') := by
  classical
  have hinj := mkNode_injective hd Q ε h p x w hx r f
  obtain ⟨i₁, _, rfl⟩ := mem_image.mp hγ
  obtain ⟨i₂, _, rfl⟩ := mem_image.mp hγ'
  have hdj_cls : Disjoint (eqClass hd Q ε h p x w r f i₁) (eqClass hd Q ε h p x w r f i₂) := by
    rcases eqClass_eq_or_disjoint hd Q ε h p x w r f i₁ i₂ with he | hdj
    · exact (hne (by rw [he])).elim
    · exact hdj
  constructor
  · refine disjoint_left.mpr fun j hj₁ hj₂ => ?_
    obtain ⟨_, _, u₁, hu₁, hne₁⟩ := mem_filter.mp hj₁
    obtain ⟨_, _, u₂, hu₂, hne₂⟩ := mem_filter.mp hj₂
    obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp hu₁
    obtain ⟨k₂, hk₂, rfl⟩ := mem_image.mp hu₂
    have hk_ne : k₁ ≠ k₂ := fun h => disjoint_left.mp hdj_cls hk₁ (h ▸ hk₂)
    rcases part_keep_disjoint hd Q ε h p x w hx r.1 hk_ne (Fin.rev j) with h | h
    · exact hne₁ h
    · exact hne₂ h
  · refine disjoint_left.mpr fun n hn₁ hn₂ => ?_
    have h1 := (mem_filter.mp hn₁).2
    have h2 := (mem_filter.mp hn₂).2
    by_cases hnt : n < x.t
    · simp only [dif_pos hnt] at h1 h2
      obtain ⟨u₁, hu₁, hne₁⟩ := h1
      obtain ⟨u₂, hu₂, hne₂⟩ := h2
      obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp hu₁
      obtain ⟨k₂, hk₂, rfl⟩ := mem_image.mp hu₂
      have hk_ne : k₁ ≠ k₂ := fun h => disjoint_left.mp hdj_cls hk₁ (h ▸ hk₂)
      rcases part_keep_disjoint hd Q ε h p x w hx r.1 hk_ne ⟨n, hnt⟩ with h | h
      · exact hne₁ h
      · exact hne₂ h
    · simp only [dif_neg hnt] at h1

lemma mkComp_sig (hx : OK (L₀).K ε p x)
    (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) :
    (sigOf L₀ p x w r.1.1.2).val = (mkComp hd Q ε h p x w r f).biUnion (compSig x w) := by
  classical
  ext n
  simp only [sigOf, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hperm, hcond⟩
    by_cases hnt : n < x.t
    · rw [dif_pos hnt] at hcond
      rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 ⟨n, hnt⟩ with ⟨_, hnil⟩ | ⟨i, hne, _, _⟩
      · exact (hcond hnil).elim
      · refine ⟨(eqClass hd Q ε h p x w r f i).image (mkNode hd Q ε h p x w r f),
          mem_image_of_mem _ (mem_univ i), mem_filter.mpr ⟨hperm, ?_⟩⟩
        rw [dif_pos hnt]
        exact ⟨mkNode hd Q ε h p x w r f i,
          mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, partReach_refl hd Q ε h p x w r f i⟩), hne⟩
    · rw [dif_neg hnt] at hcond; exact hcond.elim
  · rintro ⟨γ, hγ, hnγ⟩
    obtain ⟨hperm, hcond⟩ := mem_filter.mp hnγ
    refine ⟨hperm, ?_⟩
    by_cases hnt : n < x.t
    · rw [dif_pos hnt] at hcond ⊢
      obtain ⟨u, hu, hne⟩ := hcond
      have hu_mem : u ∈ (mkComp hd Q ε h p x w r f).biUnion id :=
        mem_biUnion.mpr ⟨γ, hγ, hu⟩
      rw [mkComp_biUnion_eq] at hu_mem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu_mem
      rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 ⟨n, hnt⟩ with ⟨hall, _⟩ | ⟨j, _, heq, hoth⟩
      · exact (hne (hall i)).elim
      · by_cases hij : i = j
        · subst hij; rw [heq]; exact hne
        · exact (hne (hoth i hij)).elim
    · rw [dif_neg hnt] at hcond; exact hcond.elim

lemma mkComp_allows (hx : OK (L₀).K ε p x)
    (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r) (J : Finset (Fin x.t)) :
    Copies.Allows x.P w (Copies.key L₀ p x.P w r.1.1.2) J ↔
      ((mkComp hd Q ε h p x w r f).biUnion (compSingles x w) ⊆ J ∧
        J ⊆ (mkComp hd Q ε h p x w r f).biUnion (compMarks x w)) := by
  classical
  rw [altCore.allows_iff]
  have hsupp : Copies.support (Copies.key L₀ p x.P w r.1.1.2) =
      (mkComp hd Q ε h p x w r f).biUnion (compMarks x w) := by
    ext j
    simp only [Copies.support, mem_filter, mem_univ, true_and, mem_biUnion]
    unfold Copies.key
    constructor
    · intro hne
      by_cases hp : (Fin.rev j).val ∈ permBare x.P w
      · rw [if_pos hp] at hne; exact (hne rfl).elim
      · rw [if_neg hp] at hne
        rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 (Fin.rev j) with
          ⟨_, hnil⟩ | ⟨i, hnei, _, _⟩
        · exact (hne hnil).elim
        · exact ⟨(eqClass hd Q ε h p x w r f i).image (mkNode hd Q ε h p x w r f),
            mem_image_of_mem _ (mem_univ i),
            mem_filter.mpr ⟨mem_univ _, hp, mkNode hd Q ε h p x w r f i,
              mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, partReach_refl hd Q ε h p x w r f i⟩),
              hnei⟩⟩
    · rintro ⟨γ, hγ, hjγ⟩
      obtain ⟨_, hp, u, hu, hne⟩ := mem_filter.mp hjγ
      rw [if_neg hp]
      have hu_mem : u ∈ (mkComp hd Q ε h p x w r f).biUnion id :=
        mem_biUnion.mpr ⟨γ, hγ, hu⟩
      rw [mkComp_biUnion_eq] at hu_mem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu_mem
      rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 (Fin.rev j) with
        ⟨hall, _⟩ | ⟨i₀, _, heq, hoth⟩
      · exact (hne (hall i)).elim
      · by_cases hij : i = i₀
        · subst hij; rw [heq]; exact hne
        · exact (hne (hoth i hij)).elim
  have hsing : altCore.keySingles x w (Copies.key L₀ p x.P w r.1.1.2) =
      (mkComp hd Q ε h p x w r f).biUnion (compSingles x w) := by
    ext j
    simp only [altCore.keySingles, mem_filter, mem_univ, true_and, mem_biUnion]
    unfold Copies.key
    constructor
    · rintro ⟨hp, hlen⟩
      rw [if_neg hp] at hlen
      rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 (Fin.rev j) with
        ⟨_, hnil⟩ | ⟨i, _, heq, _⟩
      · rw [hnil] at hlen; simp at hlen
      · rw [heq] at hlen
        exact ⟨(eqClass hd Q ε h p x w r f i).image (mkNode hd Q ε h p x w r f),
          mem_image_of_mem _ (mem_univ i),
          mem_filter.mpr ⟨mem_univ _, hp, mkNode hd Q ε h p x w r f i,
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, partReach_refl hd Q ε h p x w r f i⟩),
            hlen⟩⟩
    · rintro ⟨γ, hγ, hjγ⟩
      obtain ⟨_, hp, u, hu, hlen⟩ := mem_filter.mp hjγ
      refine ⟨hp, ?_⟩
      rw [if_neg hp]
      have hu_mem : u ∈ (mkComp hd Q ε h p x w r f).biUnion id :=
        mem_biUnion.mpr ⟨γ, hγ, hu⟩
      rw [mkComp_biUnion_eq] at hu_mem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu_mem
      rcases owners_keep_eq_of_unique_part hd Q ε h p x w hx r.1 (Fin.rev j) with
        ⟨hall, _⟩ | ⟨i₀, _, heq, hoth⟩
      · dsimp only [mkNode] at hlen; rw [hall i] at hlen; simp at hlen
      · by_cases hij : i = i₀
        · subst hij; dsimp only [mkNode] at hlen; rw [heq]; exact hlen
        · dsimp only [mkNode] at hlen; rw [hoth i hij] at hlen; simp at hlen
  rw [hsupp, hsing]

open Classical in
/-- Finite set of all connected canonical components arising from all purely-required placements
and their valid active-reader emitter choices at sample `η`. -/
def allReqComps : Finset (CanonComp d x.t) :=
  (univ : Finset (PlacedReq hd Q ε h p x w)).biUnion fun r =>
    (validChoices hd Q ε h p x w η r).biUnion fun f =>
      mkComp hd Q ε h p x w r f

/-- Predicate characterizing canonical required components realized at `(w, η)` (avoids `Finset`
membership in `structure ReqCompSub` so `whnf` never unfolds `allReqComps`). -/
def IsReqComp (γ : CanonComp d x.t) : Prop :=
  ∃ (r : PlacedReq hd Q ε h p x w) (f : ChoiceMap hd Q ε h p x w r),
    ValidChoice hd Q ε h p x w η r f ∧ γ ∈ mkComp hd Q ε h p x w r f

/-- Every component `γ ∈ allReqComps` comes from an actual `(r, f)` with `r : PlacedReq` and
`f ∈ validChoices η r`, and is nonempty. -/
lemma mem_allReqComps_iff (γ : CanonComp d x.t) :
    γ ∈ allReqComps hd Q ε h p x w η ↔ IsReqComp hd Q ε h p x w η γ := by
  classical
  simp only [allReqComps, validChoices, IsReqComp, mem_biUnion, mem_filter, mem_univ, true_and]

end FineBuilder

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
