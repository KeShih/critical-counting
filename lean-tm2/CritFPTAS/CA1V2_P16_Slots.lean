import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_Law
import CritFPTAS.CA1V2_P16_Replay

/-!
# CA-1 v2, P16. Slot dependence of the stripped D8 terms

Follow the placement menus before identifying the two signed sums.
Slot transport preserves the order of the list, hence every occurrence.
For the D6 rows we use the argument of P14.baseline_slots, keeping the
intermediate equalities needed for D8's deformed rows.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Slots
open Finset AH AH.N.RD8S ReadoutAsm CA2 SC.Phi SC.Words SCB25
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) {w w' : Word d x.t}
    (hs : ∀ i, slotL (w i) = slotL (w' i))
include hs

lemma hv : bareVtx x.P w = bareVtx x.P w' := by
  funext j
  unfold bareVtx
  split
  · rename_i hj
    rw [bareRun_slots x.P (wordPref w j hj) (wordPref w' j hj) (fun i => hs _)]
  · rfl

lemma ht : trace x w = trace x w' := by
  funext j
  unfold trace
  split
  · rename_i hj
    rw [bareRun_slots x.P (wordPref w j hj) (wordPref w' j hj) (fun i => hs _)]
  · rfl

lemma hl (k : Fin x.t) : slotL (letterAt w k) = slotL (letterAt w' k) := hs _

lemma hr : D4.slotRoot x w = D4.slotRoot x w' := by
  funext i j
  simp only [D4.slotRoot,hv x hs]

section Menus
open D4

lemma frames_eq : frames L p x w = frames L p x w' := by
  have htm : terms L x w = terms L x w' := by
    funext s b i r
    simp only [terms,D4.depth,hr x hs,hv x hs]
  have hat : atSlot L x w = atSlot L x w' := by
    funext k i r s
    simp only [atSlot,outputs,inputs,arms,hr x hs,hv x hs,htm]
  have hst : stopped L x w = stopped L x w' := by
    funext z
    simp only [stopped,hl x hs,htm]
  funext a
  simp only [frames,stopMenus,hst,terminalRows,sideMenu,hat,hl x hs]

lemma declarations_eq : declarations L x w = declarations L x w' := by
  funext a I
  have hrow : rowFaces L x w = rowFaces L x w' := by
    funext q
    simp only [rowFaces,hv x hs]
  simp only [declarations,terminalFaces,stretchFaces,stars,hrow,hv x hs]

lemma decorate_eq : decorate L p x w = decorate L p x w' := by
  have hw : wire x w = wire x w' := by
    have ha : arrows x w = arrows x w' := by
      have hb : baseAt x w = baseAt x w' := by
        funext k f
        simp only [baseAt,hv x hs]
      have hl' : land x w = land x w' := by
        funext q a D
        simp only [land,hb]
      funext ds rs q
      simp only [arrows,hl']
    funext ds rs F
    simp only [wire,ha]
  have hem : emit L x w = emit L x w' := by
    funext rs F
    simp only [emit,declarations_eq L x hs]
  funext as
  simp only [decorate,frames_eq L p x hs,declarations_eq L x hs,hw,hem]

lemma valid_eq : valid L x w = valid L x w' := by
  have hp : permanents x.P w = permanents x.P w' := perm_eq x.P hs
  have hpair : filterPair L x w = filterPair L x w' := by
    have hrow : rowFaces L x w = rowFaces L x w' := by
      funext q
      simp only [rowFaces,hv x hs]
    funext I J
    simp only [filterPair,scalarTest,shifted,unshifted,earlier,natural,terminalFaces,
      stars,hrow,hv x hs]
  funext c
  simp only [valid,hp,hpair]

lemma placements : D8.placements L p x w = D8.placements L p x w' := by
  have hp : permanents x.P w = permanents x.P w' := perm_eq x.P hs
  have hc : compatible L p x w = compatible L p x w' := by
    funext c
    simp only [compatible,decorate_eq L p x hs,valid_eq L x hs]
  classical
  simp only [D8.placements,hp]
  exact congrArg (fun C : List (Part d x.t) → Prop =>
    ((finals L p x (permanents x.P w')).flatMap (split L p x)).filter
      (fun c => decide (C c))) hc

end Menus

section Rows
open SCLevels ConcreteD

structure Data (x : Instc d) (w w' : Word d x.t) : Prop where
  phy : D6.physical x w = D6.physical x w'
  cut : D6.cut x w = D6.cut x w'
  prom : D6.promote x w = D6.promote x w'
  actual : D6.actual x w = D6.actual x w'

lemma data : Data x w w' := by
  have hv : D6.vertex x w = D6.vertex x w' := hv x hs
  have hr := hr x hs
  have ht := ht x hs
  have hs := (slotChron_eq_iff w w').mpr hs
  have hp : D6.promote x w = D6.promote x w' := by
    funext s l
    cases l <;> simp only [D6.promote, D6.previous, hv]
  have hside : D6.sides x w = D6.sides x w' := by
    have he : D6.realSide x w = D6.realSide x w' := by
      funext j k
      simp only [D6.realSide, D6.departure, D6.previous, hr, hv, ht, hs]
    funext j
    ext k
    simp only [D6.sides, mem_filter, he]
  have hphy : D6.physical x w = D6.physical x w' := by
    funext i
    cases i <;> simp only [D6.physical, D6.request, hside]
  have hcmp : D6.comparisons x w = D6.comparisons x w' := by
    funext i a b
    have he : D6.tree x w = D6.tree x w' := by
      funext c
      simp only [D6.tree, hr, hv]
    have hcp : D6.counterparts x w i a = D6.counterparts x w' i a := by
      ext c
      simp only [D6.counterparts, mem_erase, mem_filter, hside]
    simp only [D6.comparisons, D6.protect, he, hv, hcp]
    rfl
  have hw : D6.weight x w = D6.weight x w' := by
    funext i l
    simp only [D6.weight, D6.markSum, D6.tree, hr, hv, hcmp]
  have hc : D6.cut x w = D6.cut x w' := by
    funext i l
    simp only [D6.cut, D6.tree, D6.marked, hr, hv, hw, hcmp]
  have hfr : D6.frame x w = D6.frame x w' := by
    funext l s
    simp only [D6.frame, hc, hw, hp]
  have hf : D6.first x w = D6.first x w' := by
    have he : D6.testAt x w = D6.testAt x w' := by
      funext hd l s i σ r
      cases hl : l i <;> simp only [D6.testAt, hl, D6.site, D6.previous, hv, hfr]
      rfl
    funext hd l s i σ
    simp only [D6.first, he, hfr]
  have hsh : D6.short x w = D6.short x w' := by
    funext L' i l
    cases i <;> cases l <;> simp only [D6.short, D4.depth, hr]
    rfl
  refine ⟨hphy,hc,hp,?_⟩
  funext L s
  simp only [D6.actual,D6.represent,hsh,hw,hf,hfr,hphy]

lemma slot : D8.slot x w = D8.slot x w' := by
  obtain ⟨hphy,hc,_,_⟩ := data x hs
  have hv : D6.vertex x w = D6.vertex x w' := hv x hs
  funext i n
  simp only [D8.slot,hphy,hc,hv]

variable (η : Ω L p x)

lemma atDepth : D8.atDepth L p x w η = D8.atDepth L p x w' η := by
  obtain ⟨hphy,_,hp,hact⟩ := data x hs
  have hv : D6.vertex x w = D6.vertex x w' := hv x hs
  have hch := (slotChron_eq_iff w w').mpr hs
  have hdep : D6.atDepth x w = D6.atDepth x w' := by
    funext l y i n
    simp only [D6.atDepth,hphy,hact,D6.direct,hr x hs,hv]
  have hstat : D8.status L p x w η = D8.status L p x w' η := by
    funext i
    simp only [D8.status,hp,hphy]
  funext I r i n s
  simp only [D8.atDepth,slot x hs,hstat,hact,hdep,D8.vacancy,hv,
    D8.endpoint,D8.successor,hch]
  try rfl

lemma first : D8.first L p x w η = D8.first L p x w' η := by
  obtain ⟨hphy,_,_,hact⟩ := data x hs
  have hv : D6.vertex x w = D6.vertex x w' := hv x hs
  have he : D8.retained L p x w η = D8.retained L p x w' η := by
    funext hd i g r
    have hsite : D6.site x w = D6.site x w' := by
      funext a
      simp only [D6.site,D6.previous,hv]
    unfold D8.retained
    rw [hact,hphy,hsite,hv]
  funext i g R reach
  simp only [D8.first,he]

lemma before : D8.before L p x w η = D8.before L p x w' η := by
  obtain ⟨hphy,_,_,hact⟩ := data x hs
  have hv : D6.vertex x w = D6.vertex x w' := hv x hs
  funext I r i
  simp only [D8.before,first L p x hs η,atDepth L p x hs η,D8.vacancy,D6.baseline,
    D6.shortJ,D6.incrementA,D6.incrementE,D6.forecast,D6.cap,D6.atDepth,D6.direct,
    hr x hs,hv,hact,hphy]

end Rows
section Deform
variable (η : Ω L p x)

lemma em : D5.emEnc x w = D5.emEnc x w' := by
  funext a
  simp only [D5.emEnc,hv x hs]

lemma deformation (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) :
    D8.deformation L p x η ⟨w,I,q,i⟩ = D8.deformation L p x η ⟨w',I,q,i⟩ := by
  let a : D8.Request x := ⟨w,I,q,i⟩
  let b : D8.Request x := ⟨w',I,q,i⟩
  have hvertex : D6.vertex x w = D6.vertex x w' := hv x hs
  have ha : D8.address L x a = D8.address L x b := by
    funext y
    simp only [D8.address,D5.window,D5.rdEnc,a,b,hv x hs]
  have hb : D8.lowBits x a = D8.lowBits x b := rfl
  have htree : D8.tree x a = D8.tree x b := by
    simp only [D8.tree,a,b,slot x hs]
  have hc : D8.change L p x η a = D8.change L p x η b := by
    have hst : D8.stopped L x a = D8.stopped L x b := by
      funext B
      simp only [D8.stopped,htree]
    funext B y
    simp only [D8.change,hst]
    simp only [a,b,atDepth L p x hs η]
  have hwit : D8.witness L x a = D8.witness L x b := by
    funext z j
    simp only [D8.witness,htree]
    simp only [a,b,D8.nonnatural,hvertex]
  have hposs : D8.possible L x a = D8.possible L x b := by
    simp only [D8.possible,htree,hwit,show a.path = w from rfl,show b.path = w' from rfl,
      hvertex]
  have hex : D8.exempt x a = D8.exempt x b := by
    simp only [D8.exempt,a,b,em x hs]
  have hlo : D8.low L p x η a = D8.low L p x η b := by
    funext z
    simp only [D8.low,D8.difference,D8.testProduct,hb,ha,hc,D8.roots,htree]
  have hhi : D8.high L p x η a = D8.high L p x η b := by
    funext z
    simp only [D8.high,D8.response,D8.stoppedProb,D8.massAt,hex,hwit,D8.roots,htree,
      D8.remainder,hc,ha]
  change D8.deformation L p x η a = D8.deformation L p x η b
  funext z
  simp only [D8.deformation,hlo,hhi]
  split <;> split
  all_goals first | rfl | (rename_i h₁ h₂)
  all_goals simp only [hposs,D6.cap,show a.path = w from rfl,
    show b.path = w' from rfl,(data x hs).actual,hvertex] at h₁ h₂
  · exact (h₂ h₁).elim
  · exact (h₁ h₂).elim

lemma row : D8.row L p x w η = D8.row L p x w' η := by
  funext I q v
  have hch := (slotChron_eq_iff w w').mpr hs
  simp only [D8.row,D8.multiplier,D8.successor,hch,deformation L p x hs η,before L p x hs η]
  rfl

lemma replay : D9.replay L p x w η = D9.replay L p x w' η := by
  have hch : SCStatic.Y3.chosenSeq w = SCStatic.Y3.chosenSeq w' := funext hs
  have hi : D8.imageSlot x w = D8.imageSlot x w' := by
    funext s β a
    simp only [D8.imageSlot,hl x hs]
  have hp : D3.physical x w = D3.physical x w' := by
    funext s β σ
    simp only [D3.physical,SCStatic.Y3.pivAt_congr x.P hch,SCStatic.Y3.slotAt_congr x.P hch,hl x hs]
  funext b I
  simp only [D9.replay,hi,hp]

lemma stripped : ReplayScale.stripped L p x w η = ReplayScale.stripped L p x w' η := by
  funext I u z v
  simp only [ReplayScale.stripped,replay L p x hs η,D8.coverFactor,tags,D4.tagSets,
    declarations_eq L x hs,D8.emit,em x hs,row L p x hs η]

end Deform
end CritFPTAS.CA1V2J.P16.Slots
end
