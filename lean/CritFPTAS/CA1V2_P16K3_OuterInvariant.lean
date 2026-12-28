import CritFPTAS.CA1V2_P22K_A2_2b1_cx
import CritFPTAS.CA1V2_P22K_A1_3t_Local
import CritFPTAS.CA1V2_P16K_P1_Peel

/-! Canonical records determine the replay and cover factors. The frozen
entries present before the first move remain a suffix of the output.
Cancelling the trace started with empty frozen entries recovers this suffix
even if the exterior steps have changed the neighbour tapes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.OuterInvariant
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open scoped Classical
open altAgy.W2 P21.Path P21.Slice
open P21.altAgy
open private P21.altAgy.foldRun_of_perform from CritFPTAS.CA1V2_P21_Replay
open private P16.altAgy.W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
open private P22.K.A22.CX.event_pairs P22.K.A22.CX.trace_sim
  from CritFPTAS.CA1V2_P22K_A2_2b1_cx

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Trace
open ReplayScale

def extend (r : Trace d) (zs : List D4.Span) := {r with frozen := r.frozen ++ zs}

theorem extend_move (r : Trace d) (zs : List D4.Span) (b : D3.Move d) :
    (extend r zs).move b = extend (r.move b) zs := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  have ht (j : Bool) (i : Item d) : (extend r zs).nextTo j i = r.nextTo j i := by
    cases j <;> cases i <;> rfl
  have hm : (extend r zs).merge b = r.merge b := by
    simp only [Trace.merge,ht] <;> rfl
  cases hb : b.result <;> simp only [Trace.move,hb,hm] <;> simp only [extend,List.append_assoc] <;> rfl

theorem extend_run (g : ℕ) (ss : List Step) (zs : List D4.Span)
    (r : Trace d) (work : List (Item d)) :
    Trace.run g (extend r zs) work ss = extend (Trace.run g r work ss) zs := by
  induction ss generalizing r work with
  | nil => rfl
  | cons s ss ih =>
    simp only [Trace.run]
    split
    · rfl
    · rw [extend_move,ih]

theorem unfrozen (L : Plan d) (p : Par) (a : CA2.Replay d t) :
    let b := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
    spans L p a = (Trace.run L.block.g ⟨fun v => [(v.s,v.e)],[]⟩ b.work a.steps).output a ++
      a.fixed := by
  intro b
  let r : Trace d := ⟨fun v => [(v.s,v.e)],[]⟩
  change (Trace.run L.block.g (extend r a.fixed) b.work a.steps).output a = _
  rw [extend_run]
  simp only [Trace.output,extend,List.append_assoc,r]

end Trace

variable {L : Plan d} {p : Par}

theorem history_eq (hd : 2 ≤ d) {a b : CA2.Replay d t}
    {l₁ l₂ u₁ u₂ : D3.Layer d} {ms ns : List (D3.Move d)}
    (hs : a.src = b.src) (hw : a.work = b.work)
    (hbl : D4.blockers a = D4.blockers b)
    (hsp : ReplayScale.spans L p a = ReplayScale.spans L p b)
    (he : (a.steps.map fun s => (s.origin,D4.events s)) =
      (b.steps.map fun s => (s.origin,D4.events s)))
    (hw₁ : l₁.work = (D2.beginReplay L.block.g p.R (D4.blockers a) a.src).work)
    (hw₂ : l₂.work = (D2.beginReplay L.block.g p.R (D4.blockers b) b.src).work)
    (hf₁ : FoldRun L.block.g l₁ a.steps ms u₁)
    (hf₂ : FoldRun L.block.g l₂ b.steps ns u₂) :
    HistEquiv L p a b := by
  let c := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
  let l₀ : D3.Layer d :=
    { work := c.work
      free := fun u => D9.spinTable a.src (u.s,u.e) (D3.keptSides u.st) (D3.keptForward u.st)
      frozen := a.fixed.map fun z => (z,D9.spinTable a.src z [] []) }
  have hw₂' : l₀.work = l₂.work := by
    change (D2.beginReplay L.block.g p.R (D4.blockers a) a.src).work = _
    rw [hw₂,hs,hbl]
  obtain ⟨k₁,hk₁,_⟩ := foldRun_reseed hf₁ l₀ hw₁.symm
  obtain ⟨k₂,hk₂,_⟩ := foldRun_reseed hf₂ l₀ hw₂'
  obtain ⟨hl,htr⟩ := P22.K.A22.CX.trace_sim hd _
    (P22.K.A22.CX.event_pairs he) rfl (LayerEq.refl _) hk₁.foldlM hk₂.foldlM
      ⟨fun v => [(v.s,v.e)],[]⟩
  have hfixed : a.fixed = b.fixed := by
    have hx := (unfrozen L p a).symm.trans (hsp.trans (unfrozen L p b))
    rw [← hbl,← hs] at hx
    let r : ReplayScale.Trace d := ⟨fun v => [(v.s,v.e)],[]⟩
    change (r.run L.block.g l₀.work a.steps).output a ++ a.fixed =
        (r.run L.block.g l₀.work b.steps).output b ++ b.fixed at hx
    rw [htr, ReplayScale.Trace.output, ReplayScale.Trace.output, hw] at hx
    exact List.append_cancel_left hx
  have hla : D9.layer L p a = some k₁ := hk₁.foldlM
  have hlb : D9.layer L p b = some k₂ := by
    unfold D9.layer
    dsimp only
    rw [← hbl, ← hs, ← hfixed]
    exact hk₂.foldlM
  refine ⟨hs, hw, hfixed, ?_, hsp⟩
  rw [hla,hlb]
  exact hl

section Real
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
    {c u : List (Part d x.t)} {I J : Part d x.t}
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permanents x.P w)
include hx

theorem part_fold (hc : c ∈ C₀) (hI : I ∈ c) :
    ∃ (l k : D3.Layer d) (ms : List (D3.Move d)),
      l.work = (D2.beginReplay (L₀).block.g p.R (D4.blockers I.hist) I.hist.src).work ∧
      FoldRun (L₀).block.g l I.hist.steps ms k := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,_⟩ := (P21.Occurrence.placed_mem L₀ p x w).mp hz
  obtain ⟨bs,hbs,hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  let a := P21.Path.replayAt L₀ p x P₀ z.1
  have hImem : I.hist ∈ bs.map (D4.restrictTo (L₀).block.g p.R a) := by
    rw [← hlay]
    exact List.mem_map_of_mem hI
  obtain ⟨B,hB,hBI⟩ := List.mem_map.mp hImem
  let ρ := P16.altAgy.W2.defaultRho' Q x
  have ha : a ∈ CA1V2J.finals L₀ p x P₀ := P21.Slice.final_mem hidx
  have hg := P1.g_two hd Q ε h
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L₀ p x w ρ (CA1V2J.rounds L₀ p x P₀) ha
  have halloc := P7.Shuffle.allocate hd hx.1 hg Q ρ ha hl hbs
  obtain ⟨hsi,_,hri,_⟩ := (P21.Path.mem_indices L₀ p x P₀).mp hidx
  obtain ⟨ms,k,hf,_,_⟩ := P21.altAgy.foldRun_of_perform hd Q L₀ p x hx.1 hg w ρ
    halloc.sorted hB hsi hri (halloc.covers_work hd hx.1 hg ha hbs)
  rw [← hBI]
  refine ⟨_,k,ms,?_,hf⟩
  rfl

theorem part_equiv (hc : c ∈ C₀) (hu : u ∈ C₀) (hI : I ∈ c) (hJ : J ∈ u)
    (heq : canonPart L₀ p I = canonPart L₀ p J) :
    P16.altAgy.W2.PartEquiv L₀ p I J := by
  have he := congrArg CanonPart.core heq
  have hr := congrArg Part.recd he
  change I.recd = J.recd at hr
  have hcost := congrArg Part.cost he
  have hint := congrArg Part.intrinsic he
  have hbl : D4.blockers I.hist = D4.blockers J.hist := by
    rw [P22.K.A1.P2.T3.blockers_of_part L₀ p x hc hI,
      P22.K.A1.P2.T3.blockers_of_part L₀ p x hu hJ,hr]
  obtain ⟨l₁,k₁,ms,hw₁,hf₁⟩ := part_fold hd Q ε h p x w hx hc hI
  obtain ⟨l₂,k₂,ns,hw₂,hf₂⟩ := part_fold hd Q ε h p x w hx hu hJ
  exact ⟨hr,hcost,hint,
    history_eq hd (congrArg CanonPart.src heq) (congrArg CanonPart.work heq) hbl
      (congrArg CanonPart.spans heq) (congrArg CanonPart.stepKeys heq)
      hw₁ hw₂ hf₁ hf₂⟩

theorem outer_eq (y : Ω L₀ p x) (hc : c ∈ C₀) (hu : u ∈ C₀) (hI : I ∈ c) (hJ : J ∈ u)
    (heq : canonPart L₀ p I = canonPart L₀ p J) :
    D9.replay L₀ p x w y false I = D9.replay L₀ p x w y false J ∧
    D8.coverFactor L₀ p x w y I = D8.coverFactor L₀ p x w y J := by
  have he := part_equiv hd Q ε h p x w hx hc hu hI hJ heq
  exact ⟨he.replay_eq y false,he.coverFactor_eq y⟩
end Real

end CritFPTAS.CA1V2J.P16.P16K3.OuterInvariant
end
