import CritFPTAS.CA1V2_P16K3_ArrowTimePrice
import CritFPTAS.CA1V2_P16K3_MultiMove
import CritFPTAS.CA1V2_P16K3_InwardArrow
import CritFPTAS.CA1V2_P16K3_InwardArchive

/-!
# Canonical records have simultaneous sources at empty obstacles

Project an optional placement separately at each block. The internal
stamp identity preserves the canonical step keys. The tapes can then be
changed together, preserving the entire wiring and the canonical records.
No liveness condition on the word is used here.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX Inward P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

def stepKeys (a : Replay d t) := a.steps.map fun z => (z.origin,D4.events z)

theorem stepKeys_restrict (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (B : D4.Block d) (i : Path.Index d x.t) :
    stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x P i) B) =
      ((i.2.map Path.stamp).filter (Path.internal B.span.1 B.span.2)).map
        (fun z => (z.1.s,z.2.1.flatMap D3.eventTape)) := by
  simp only [stepKeys,D4.restrictTo,Path.replayAt,Path.perform_steps]
  have h0 : (CA1V2J.start L p x P i.1.src).steps = [] := rfl
  rw [h0,List.nil_append,List.filter_map,List.filter_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,P7.record_events]
  rfl

theorem stepKeys_internal {P : Finset ℕ} {B : D4.Block d} {i j k : Path.Index d x.t}
    (hcut : Slice.Cut L p x P B i j k) :
    stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x P i) B) =
      stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ k) B) := by
  have hk := hcut.project.internal_eq
  unfold SourceCut.code at hk
  rw [stepKeys_restrict,stepKeys_restrict,← hk,List.filter_filter]
  simp

theorem source_one (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {bs : List (D4.Block d)} (gi : Slice.Grouped L p x (permanents x.P w) bs)
    (hc : ClearList L (permanents x.P w) bs) (B : D4.Block d) (hB : B ∈ bs) :
    ∃ idx : Slice.Grouped L p x ∅ [B],
      let a := Path.replayAt L p x (permanents x.P w) gi.val
      let u := Path.replayAt L p x ∅ idx.val
      let H := D4.restrictTo L.block.g p.R a B
      let K := D4.restrictTo L.block.g p.R u B
      (Transport.changeTape u H = K ∧ HistEquiv L p H K) ∧ stepKeys H = stepKeys K := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hB
  obtain ⟨hn,hclear⟩ := hc.2 B hB
  have hu := List.pairwise_append.mp hc.1
  have hv := List.pairwise_cons.mp hu.2.1
  have hf : Gap.Fits L.block.g (permanents x.P w) U B V :=
    ⟨hclear,fun b hb => hu.2.2 b hb B List.mem_cons_self,hv.1⟩
  obtain ⟨e,he⟩ := Gap.factor_fits hd hr hg hn hf
  exact ⟨(e gi).2,histEquiv_of_cut_internal hd Q L p x hr hg w (firstOrder Q x.t)
    hn hf gi (e gi).1 (e gi).2 (he gi),stepKeys_internal (he gi)⟩

theorem source_lift (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (w : Word d x.t) {bs : List (D4.Block d)}
    (gi : Slice.Grouped L p x (permanents x.P w) bs)
    (hc : ClearList L (permanents x.P w) bs) (hn : bs.Nodup)
    (c : List (Part d x.t))
    (hl : Occurrence.Layout L p (Path.replayAt L p x (permanents x.P w) gi.val) bs c)
    (hcompat : compatible L p x w c) (ho : isOpt L p x c) :
    ∃ v, Context L p x w v ∧ isOpt L p x v ∧ records L p v = records L p c ∧
      ∀ I ∈ v, EmptySource L p x I := by
  have hsingle (i : Fin bs.length) := source_one hd Q hr hg w gi hc (bs.get i) (List.get_mem _ i)
  choose gs hgs using hsingle
  let a := Path.replayAt L p x (permanents x.P w) gi.val
  have ha : Aligned a gs := fun i => (hgs i).1
  obtain ⟨v,hv,hh,he⟩ := ha.lift hn hl hcompat
  refine ⟨v,?_,?_,?_,?_⟩
  · exact ⟨fun h => (hv.resolve_left h).1,
      fun _ hI => ((hv.resolve_left (List.ne_nil_of_mem hI)).2.1 _ hI).1,
      fun h => (hv.resolve_left h).2.2.1,fun h => (hv.resolve_left h).2.2.2⟩
  · rw [← he] at ho
    exact (isOpt_of_forall2_sites (ha.restore (w := w) hh).2).mp ho
  · unfold records
    rw [← he,List.map_map]
    apply congrArg List.toFinset
    apply List.map_congr_left
    intro I hI
    have hhI : I.hist ∈ histList gs := hh ▸ List.mem_map_of_mem (f := Part.hist) hI
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hhI
    let H := D4.restrictTo L.block.g p.R a (bs.get i)
    let K := D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ (gs i).val) (bs.get i)
    have hct : Transport.changeTape a K = H := by
      unfold K H
      rw [← (ha i).1,Transport.twice,Transport.change_restrict]
    have hpe := W2.PartEquiv.of_changeTape hi.symm hct (ha i).2.symm
    have hk : stepKeys (Transport.part a I).hist = stepKeys I.hist := by
      change stepKeys (Transport.changeTape a I.hist) = _
      rw [← hi,hct]
      exact (hgs i).2
    change canonPart L p I = canonPart L p (Transport.part a I)
    unfold stepKeys at hk
    unfold canonPart
    rw [← hk,hpe.hist.spans]
    rfl
  · intro I hI
    have hhI : I.hist ∈ histList gs := hh ▸ List.mem_map_of_mem (f := Part.hist) hI
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hhI
    exact ⟨_,gs i,hi.symm⟩

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ₀" => (CutOptComp hd Q ε h p x w)

theorem source_cut (hr : 1 ≤ p.R) (c : Γ₀) :
    ∃ v, Context L₀ p x w v ∧ isOpt L₀ p x v ∧ records L₀ p v = records L₀ p c.1.1.2 ∧
      ∀ I ∈ v, EmptySource L₀ p x I := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hcompat := ((Occurrence.placed_mem L₀ p x w).mp c.1.2).2
  obtain ⟨bs,gi,hi,hl⟩ := W2.placed_layout hd Q ε h p x w c.1
  obtain ⟨hpw,hord⟩ := W2.pairwise_of_grouped hd L₀ p x hr hg w gi
  have hc : ClearList L₀ (permanents x.P w) bs := by
    refine clear_of_restrictions hg c.2.1 hcompat c.2.2.1 hpw ?_
    intro B hB
    rw [show c.1.1.2.map Part.hist = _ from hl]
    exact ⟨Path.replayAt L₀ p x (permanents x.P w) c.1.1.1,List.mem_map_of_mem hB⟩
  rw [← hi] at hl
  exact source_lift hd Q hr hg w gi hc (W2.nodup_of_pairwise_lt hpw hord) _ hl hcompat c.2.1

theorem source_blocks (hr : 1 ≤ p.R) (B : Finset Γ₀)
    (T : Finset (CanonPart d x.t))
    (hT : T ∈ Cluster.blocks adj (families hd Q ε h p x w B) ∪ archived L₀ p x w) :
    ∃ v, Context L₀ p x w v ∧ isOpt L₀ p x v ∧
      Cluster.Closed adj (records L₀ p v) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ v, EmptySource L₀ p x I := by
  rcases mem_union.mp hT with hT|hT
  · obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hT
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    obtain ⟨v,hv,ho,he,hs⟩ := source_cut hd Q ε h p x w hr c
    exact ⟨v,hv,ho,he.symm ▸ (mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2,hs⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hT
  obtain ⟨hu,hw⟩ := mem_filter.mp hz
  have hc := Inward.context hu
  have ha := (mem_universe L₀ p x w z).mp hu
  refine ⟨z.2,hc,ha.2.2.2.2.2.2.1,Cluster.Closed.refl _,
    linked_of_wired L₀ p z.2 (fun {_} hi {_} hj he => hc.node_inj hi hj (congrArg Prod.fst he)) hw,?_⟩
  intro I hI
  obtain ⟨gs,-,he⟩ := ha.1
  have hi : I.hist ∈ z.2.map Part.hist := List.mem_map_of_mem hI
  rw [he] at hi
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hi
  exact ⟨_,gs i,hi.symm⟩

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
