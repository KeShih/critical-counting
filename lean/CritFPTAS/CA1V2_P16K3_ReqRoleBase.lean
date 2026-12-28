import CritFPTAS.CA1V2_P16K3_ReqSelf
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! The first atom retains the local history and stopped stretch. A second
atom retains only the terminal mark, span, and its own row. Scalar witnesses
and the history in tied names are suppressed in both terminal roles. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d t : ℕ}

structure Header (d t : ℕ) where
  src : CA2.Source d t
  work : List (Item d)
  stepKeys : List (ℕ × Tape)
  spans : List D4.Span
  slot : Fin d
  first : ℕ
  last : ℕ
  kind : OKind
  front : List (D4.Inc d)

structure Atom (d t : ℕ) where
  mark : ℕ
  span : ℕ
  row : Option (D4.Inc d)
  hdr : Option (Header d t)

def clip (q : D4.Inc d) : D4.Inc d :=
  ({q.1 with wit := if D4.demand q.1 then none else q.1.wit},
   {q.2 with nm := q.2.nm.map fun n => {n with desc := []}})

def header (u : CanonPart d t) : Header d t :=
  ⟨u.src,u.work,u.stepKeys,u.spans,u.core.recd.base.tslot,u.core.recd.base.first,
   u.core.recd.base.last,u.core.recd.base.tkind,
   (D4.rows u.core.recd).take (SC.Phi.words u.work.dropLast).length⟩

def back (u : CanonPart d t) : List (D4.Inc d) :=
  (D4.rows u.core.recd).drop (SC.Phi.words u.work.dropLast).length

def primary (u : CanonPart d t) : Atom d t :=
  ⟨u.core.recd.base.tmark,u.core.recd.base.term.span,(back u).head?.map clip,some (header u)⟩

def secondary (u : CanonPart d t) (q : D4.Inc d) : Atom d t :=
  ⟨u.core.recd.base.tmark,u.core.recd.base.term.span,some (clip q),none⟩

def atoms (u : CanonPart d t) : Finset (Atom d t) :=
  insert (primary u) ((back u)[1]?.toFinset.image (secondary u))

def encode (γ : CanonComp d t) : Finset (Atom d t) := (γ.image Prod.fst).biUnion atoms

def sends (u v : Atom d t) : Prop :=
  ∃ q, u.row = some q ∧ q.1.tgt = some v.mark ∧ ∀ y, v.row = some y → q.2.rcv = some y.2.rid

def adj (u v : Atom d t) : Prop := sends u v ∨ sends v u

def g (L : Plan d) (a : Atom d t) : Finset (Fin (t+1)) :=
  univ.filter fun i => i.val ∈
    (a.hdr.map (fun k => padIv L.block.g k.first k.last)).getD {a.mark} ∪
      (a.row.map fun q => q.1.suppWin).getD ∅

def f (L : Plan d) (a : Atom d t) : Finset (Fin (t+1)) :=
  g L a ∪ univ.filter fun i => a.row.bind (fun q => q.1.tgt) = some i.val

theorem mem_atoms {u : CanonPart d t} {a : Atom d t} :
    a ∈ atoms u ↔ a = primary u ∨ ∃ q, (back u)[1]? = some q ∧ secondary u q = a := by
  simp [atoms]

theorem card_atoms (u : CanonPart d t) : (atoms u).card ≤ 2 := by
  unfold atoms
  cases (back u)[1]? with
  | none => simp
  | some q =>
    refine (card_insert_le ..).trans ?_
    simp

theorem mark_eq {u : CanonPart d t} {a : Atom d t} (ha : a ∈ atoms u) :
    a.mark = u.core.recd.base.tmark := by
  rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩ <;> rfl

theorem row_of_atom {u : CanonPart d t} {a : Atom d t} (ha : a ∈ atoms u)
    {r : D4.Inc d} (hr : a.row = some r) : ∃ q ∈ back u, clip q = r := by
  rcases mem_atoms.mp ha with rfl | ⟨q,hq,rfl⟩
  · obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp hr
    exact ⟨q,List.mem_of_head? hq,he⟩
  · exact ⟨q,List.mem_of_getElem? hq,Option.some.inj hr⟩

theorem primary_mem (u : CanonPart d t) : primary u ∈ atoms u :=
  mem_atoms.mpr (.inl rfl)

theorem symm (u v : Atom d t) (h : adj u v) : adj v u :=
  Classical.byContradiction fun hn => hn h.symm

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end

/-! The global recovery argument of W2.placed_canon_injective only needs
the source, work and step keys retained by a header until its final step. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open altAgy.W2
open private P16.altAgy.W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Path P21.Slice P21.Transport P21.Occurrence P21.SourceCut
open CritFPTAS.CA1V2J.P16.altAgy CritFPTAS.CA1V2J.P16.altCore
open private P4.Has P4.region P4.Account P4.accounts P4.Account.cover
  P4.Slices P4.Slices.cover P4.grouped_slices
  from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d m t : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
theorem header_recovery (hx : OK (L₀).K ε p x)
    {z₁ z₂ : Placed hd Q ε h p x w}
    (heq : z₁.1.2.map (header ∘ canonPart L₀ p) = z₂.1.2.map (header ∘ canonPart L₀ p)) :
    z₁.1.1 = z₂.1.1 ∧ z₁.1.2.map Part.hist = z₂.1.2.map Part.hist := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨bs₁, g₁, hg₁, hlay₁⟩ := placed_layout hd Q ε h p x w z₁
  obtain ⟨bs₂, g₂, hg₂, hlay₂⟩ := placed_layout hd Q ε h p x w z₂
  -- Step 1: recover `bs₁ = bs₂`.
  have hwork_eq : z₁.1.2.map (fun I => I.hist.work) = z₂.1.2.map (fun I => I.hist.work) := by
    have := congrArg (List.map Header.work) heq
    simpa [List.map_map, Function.comp_def,header,canonPart] using this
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
      have := congrArg (List.map Header.src) heq
      simpa [List.map_map, Function.comp_def,header,canonPart] using this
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
    obtain ⟨l, hl, _⟩ := P3.layer_replay Q L₀ p x w (P16.altAgy.W2.defaultRho' Q x) (CA1V2J.rounds L₀ p x P₀) ha
    have halloc := P7.Shuffle.allocate hd hr hg Q (P16.altAgy.W2.defaultRho' Q x) ha hl g.property.2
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
      have := congrArg (List.map Header.stepKeys) heq
      simpa [List.map_map, Function.comp_def,header,canonPart] using this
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
    obtain ⟨l, hl, _⟩ := P3.layer_replay Q L₀ p x w (P16.altAgy.W2.defaultRho' Q x) (CA1V2J.rounds L₀ p x P₀) ha_fin
    have halloc := P7.Shuffle.allocate hd hr hg Q (P16.altAgy.W2.defaultRho' Q x) ha_fin hl g.property.2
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
  exact ⟨hidx_eq,by rw [hlay₁,hlay₂,hidx_eq]⟩
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
