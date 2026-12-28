import CritFPTAS.CA1V2_P16K3_Inward
import CritFPTAS.CA1V2_P16K3_Arrow

/-! The unordered canonical records of an empty-environment placement
determine the ordered block list and every original path index. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21
open Classical
open private P21.Gap.single_region from CritFPTAS.CA1V2_P21_Gap
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d t m : ℕ}

section Recover
variable {L : Plan d} {p : Par} {x : Instc d} {B : D4.Block d} {w : Word d x.t}

def tapeView (a : Replay d t) := (a.src, a.steps.map D4.events)

theorem tapes_determine (hd : 2 ≤ d) {g : ℕ}
    {q r : List (Path.Choice d)} {xs ys zs : List (Item d)}
    (hq : Path.Route g xs q ys) (hr : Path.Route g xs r zs)
    (he : q.map (fun c => c.1.events.flatMap D3.eventTape) =
      r.map (fun c => c.1.events.flatMap D3.eventTape)) : q = r := by
  induction q generalizing xs r with
  | nil => simpa using he
  | cons c q ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      cases hq with
      | cons hc hq =>
        cases hr with
        | cons hb hr =>
          obtain ⟨h,h'⟩ := List.cons.inj he
          have hcb : c = b :=
            List.inj_on_of_nodup_map (Path.event_nd g xs) hc hb (P7.events_injective hd h)
          subst b
          exact congrArg (c :: ·) (ih hq hr h')

theorem grouped_view (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (g : Slice.Grouped L p x ∅ [B]) :
    tapeView (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ g.val) B) =
      (g.val.1.src, g.val.2.map fun c => c.1.events.flatMap D3.eventTape) := by
  let a := Path.replayAt L p x ∅ g.val
  have ha : a ∈ finals L p x ∅ := Slice.final_mem g.property.1
  obtain ⟨u,he⟩ : ∃ u, B.terminal = .wd u := by
    cases e : B.terminal with
    | ob => exact (hk (by rw [e]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  obtain ⟨hw,_,hc,hs⟩ := P23.single_free hd L p x hr hg ha g.property.2 he
  change a ∈ P23.sentinel L p x (rounds L p x ∅) at ha
  have hz := P21.Gap.single_region hd hr hg hk g
  have site (i : ℕ) (hi : ∃ v ∈ words a.work, i ∈ Icc v.s v.e) :
      D4.inside B.span i = true := by
    obtain ⟨v,hv,hi⟩ := hi
    rw [hw] at hv
    have hmem : Item.wd v ∈ B.work := by
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [List.mem_singleton.mp hv,D4.Block.work,he]
      simp
    exact decide_eq_true ⟨(hz.mid _ hmem).1.trans (mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans (hz.mid _ hmem).2⟩
  apply Prod.ext
  · change D4.restrictSource a.src B.span = g.val.1.src
    exact (P23.restrict_all (P23.sentinel_reach L p x ha).1 (R := p.R)
      (fun i hi => site _ (hs i hi))).trans (Slice.source_eq L p x ∅ g.val)
  · have hst := (P23.clean_steps hd L p x hr hg ha hc).1
    have heq : (D4.restrictTo L.block.g p.R a B).steps = a.steps :=
      List.filter_eq_self.mpr fun e he => site _ (hst e he)
    change (D4.restrictTo L.block.g p.R a B).steps.map D4.events = _
    rw [heq]
    simp only [a, Path.replayAt, Path.perform_steps]
    have hstart : (CA1V2J.start L p x ∅ g.val.1.src).steps = [] := rfl
    rw [hstart, List.nil_append, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    exact P7.record_events _ _ _ _

theorem grouped_inj (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (g g' : Slice.Grouped L p x ∅ [B])
    (he : tapeView (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ g.val) B) =
      tapeView (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ g'.val) B)) :
    g = g' := by
  rw [grouped_view hd hr hg hk g, grouped_view hd hr hg hk g'] at he
  obtain ⟨hs,ht⟩ := Prod.mk.inj he
  obtain ⟨_,_,hq,_⟩ := (Path.mem_indices L p x ∅).mp g.property.1
  obtain ⟨_,_,hr',_⟩ := (Path.mem_indices L p x ∅).mp g'.property.1
  rw [← hs] at hr'
  exact Subtype.ext (Prod.ext (recipe_src_injective hs) (tapes_determine hd hq hr' ht))

def canonBlock (u : CanonPart d t) := blockOfWork' u.work

theorem recover_blocks {z : Tag d x.t} (ha : Auth L p x z) :
    (z.2.map (canonPart L p)).map canonBlock = z.1.1 := by
  obtain ⟨gis,_,hh⟩ := ha
  have hs : (z.2.map (canonPart L p)).map canonBlock =
      (z.2.map Part.hist).map (fun a => blockOfWork' a.work) := by
    rw [List.map_map, List.map_map]
    rfl
  rw [hs, hh, List.map_ofFn]
  simp only [Function.comp_def, blockOfWork'_restrictTo]
  exact List.ofFn_get _

theorem records_sorted (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {z : Tag d x.t} (hz : z ∈ universeW L p x w) :
    (z.2.map (canonPart L p)).Pairwise fun u v =>
      (canonBlock u).span.1 < (canonBlock v).span.1 := by
  obtain ⟨ha,hp,hk,_⟩ := (mem_universe L p x w z).mp hz
  have he := recover_blocks ha
  have hs : z.1.1.Pairwise fun a b => a.span.1 < b.span.1 := by
    obtain ⟨gis,_,_⟩ := ha
    refine hp.imp_of_mem fun {a b} ha hb hlt => ?_
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
    have hm := (P21.Gap.single_region hd hr hg (hk _ (List.get_mem _ k)) (gis k)).zone.middle
    exact lt_of_le_of_lt (hm.trans (Nat.le_add_right ..)) hlt
  rw [← he] at hs
  rw [List.pairwise_map] at hs
  exact hs

theorem canonical_inj (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {z z' : Tag d x.t} (hz : z ∈ universeW L p x w) (hz' : z' ∈ universeW L p x w)
    (hrec : Arrow.records L p z.2 = Arrow.records L p z'.2) : z = z' := by
  have heq := list_eq_of_pairwise_lt_toFinset_eq (fun u => (canonBlock u).span.1)
    (records_sorted hd hr hg hz) (records_sorted hd hr hg hz') hrec
  obtain ⟨ha,_,hk,_⟩ := (mem_universe L p x w z).mp hz
  have ha' := ((mem_universe L p x w z').mp hz').1
  have hb : z.1.1 = z'.1.1 := (recover_blocks ha).symm.trans
    ((congrArg (List.map canonBlock) heq).trans (recover_blocks ha'))
  rcases z with ⟨⟨bs,ids⟩,c⟩
  rcases z' with ⟨⟨bs',ids'⟩,c'⟩
  change bs = bs' at hb
  subst bs'
  obtain ⟨gis,hi,hh⟩ := ha
  obtain ⟨gis',hi',hh'⟩ := ha'
  change c.map (canonPart L p) = c'.map (canonPart L p) at heq
  change c.map Part.hist = _ at hh
  change c'.map Part.hist = _ at hh'
  have hv : (c.map Part.hist).map tapeView = (c'.map Part.hist).map tapeView := by
    have hu := congrArg (List.map (fun u => (u.src, u.stepKeys.map Prod.snd))) heq
    simp only [List.map_map, Function.comp_def, canonPart, tapeView] at hu ⊢
    exact hu
  rw [hh, hh', List.map_ofFn, List.map_ofFn] at hv
  have hes : gis = gis' := by
    funext k
    exact grouped_inj hd hr hg (hk _ (List.get_mem _ k)) _ _
      (congrFun (List.ofFn_injective hv) k)
  subst gis'
  have hhist : c.map Part.hist = c'.map Part.hist := hh.trans hh'.symm
  have hstrip : c.map stripHist = c'.map stripHist := by
    have := congrArg (List.map CanonPart.core) heq
    simpa only [List.map_map, Function.comp_def, canonPart] using this
  have hlen : c.length = c'.length := by
    simpa using congrArg List.length hstrip
  refine Prod.ext (Prod.ext rfl (hi.trans hi'.symm)) ?_
  refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
  have hs := congrArg (fun l => l[k]?) hstrip
  have hh := congrArg (fun l => l[k]?) hhist
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
    Option.map_some, Option.some.injEq] at hs hh
  exact part_eq_of_stripHist_and_hist hs hh

end Recover

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

theorem records_inj (hx : OK (L₀).K ε p x) :
    Set.InjOn (fun z : Tag d x.t => Arrow.records L₀ p z.2) ↑(universeW L₀ p x w) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  intro z hz z' hz' he
  exact canonical_inj hd hx.1 hg (z := z) (z' := z') (w := w) hz hz' he

theorem records_nodup (hx : OK (L₀).K ε p x) (z : Tag d x.t)
    (hz : z ∈ universeW L₀ p x w) : (z.2.map (canonPart L₀ p)).Nodup := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact (records_sorted hd hx.1 hg hz).imp fun {_ _} h e => ne_of_lt h (congrArg (fun u => (canonBlock u).span.1) e)

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
