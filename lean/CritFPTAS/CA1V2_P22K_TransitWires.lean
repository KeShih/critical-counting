import CritFPTAS.CA1V2_P22K_TransitBaseAt
import CritFPTAS.CA1V2_P22K_TransitCycles
import CritFPTAS.CA1V2_P22K_TransitFaces
import CritFPTAS.CA1V2_P22K_TransitFrameMenus
import CritFPTAS.CA1V2_P22K_TransitSkel
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S1_Rows
import CritFPTAS.CA1V2_P7K_S2w_Decl
import CritFPTAS.CA1V2_P7K_S3w_Base
import Mathlib.Data.List.Perm.Basic

/-! # P22K. Retiming a landing keeps the first attaining face (cover.md:54–60). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t}

theorem Pass.land_map (P : Pass L p x v w q σ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    {D D' : D4.Declaration x.V} (hD : D ∈ D4.declarations L x v I.hist I.recd)
    (he : Wire.trim D' = Wire.decl d σ D) (r : D4.Inc d) (a : Key x.V) :
    D4.land x w (inc σ r) a D' = (D4.land x v r a D).map (inc σ) := by
  have ho : D'.owner = σ D.owner := congrArg D4.Declaration.owner he
  have hs : D'.str = D.str := by
    have h := congrArg D4.Declaration.str he
    exact h
  have hwall : D'.wall = D.wall := by
    have h := congrArg D4.Declaration.wall he
    exact h
  have hid : D'.id = paired σ D.id := congrArg D4.Declaration.id he
  have hf : D'.faces = D.faces.map (Wire.face d σ) := congrArg D4.Declaration.faces he
  have eg : ((inc σ r).2.wd ≠ D'.owner ∨ D'.str = true) ↔
      (r.2.wd ≠ D.owner ∨ D.str = true) := by
    change (σ r.2.wd ≠ D'.owner ∨ D'.str = true) ↔ _
    simp [ho,hs]
  by_cases hguard : r.2.wd ≠ D.owner ∨ D.str = true
  swap
  · have hguard' := mt eg.mp hguard
    simp [D4.land,guard,hguard,hguard']
  have hguard' := eg.mpr hguard
  have hface : D'.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) =
      (D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags))).map
        (Prod.map (Wire.face d σ) id) := by
    rw [hf,List.zipIdx_map,List.find?_map] <;> rfl
  cases hz : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) with
  | none =>
    have hn : D'.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = none := by
      rw [hface,hz] <;> rfl
    simp [D4.land,guard,hguard,hguard',hz,hn]
  | some z =>
    obtain ⟨f,n⟩ := z
    have hfound : D'.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) =
        some (Wire.face d σ f,n) := by
      rw [hface,hz] <;> rfl
    have hm : f ∈ D.faces := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hz)
    have hb := P.baseAt (by omega) hI (f := f) (f' := Wire.face d σ f) rfl rfl
      (P.star_bounds hr hg hI hD hm) a
    rw [P7K.S3w.land_some (w := w) hguard' hfound,
      P7K.S3w.land_some (w := v) hguard hz,Option.map_some]
    simp only [P7K.S3w.landInc,hb,ho,hs,hwall,hid]
    cases D.wall <;> cases D.str <;>
      simp [inc,row,rx,paired,Wire.face,outTime]

#print axioms Pass.land_map
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end


/-! # P22K. Transport of a frame's wiring (cover.md:50–53)

Transport one witness for each selected row. A matrix row follows its input
incidence, whereas a scalar row follows its declaration and landing face.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {rs rs' : List (D4.Inc d)} {ds ds' : List (D4.Declaration x.V)}
  {F W : D4.Frame d x.t}

private theorem matchInput_map (σ : Equiv.Perm ℕ) {r y z : D4.Inc d}
    (h : D4.matchInput r y = some z) :
    D4.matchInput (inc σ r) (inc σ y) = some (inc σ z) := by
  refine Classical.byContradiction fun hf => hf ?_
  obtain ⟨a,e,c,b,hm,hn,hne,he,rfl⟩ := P7K.S1.matchInput_some.mp h
  exact P7K.S1.matchInput_some.mpr ⟨a,e,c,b,hm,hn,σ.injective.ne hne,he,rfl⟩

private theorem arrows_map (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hD : ∀ D ∈ ds, ∃ I ∈ q.parts, D ∈ D4.declarations L x v I.hist I.recd)
    (hd : (ds'.map trim).Perm (ds.map (decl d σ))) (he : rs'.Perm (rs.map (inc σ)))
    (r z : D4.Inc d) (hz : z ∈ D4.arrows x v ds rs r) :
    inc σ z ∈ D4.arrows x w ds' rs' (inc σ r) := by
  have hch : (inc σ r).1.ch = r.1.ch := rfl
  have hdem : D4.demand (inc σ r).1 = D4.demand r.1 := rfl
  have htag : D4.tagOf x (inc σ r).1 = D4.tagOf x r.1 := rfl
  unfold D4.arrows at hz ⊢
  rw [hch, hdem, htag]
  by_cases hm : r.1.ch = .mat
  · rw [if_pos hm] at hz ⊢
    obtain ⟨y,hy,ee⟩ := List.mem_filterMap.mp hz
    refine List.mem_filterMap.mpr ⟨inc σ y, he.mem_iff.mpr (List.mem_map_of_mem hy), ?_⟩
    exact matchInput_map σ ee
  rw [if_neg hm] at hz ⊢
  by_cases hs : D4.demand r.1 = true
  · rw [if_pos hs] at hz ⊢
    cases ht : D4.tagOf x r.1 with
    | none => simp [ht] at hz
    | some a =>
      rw [ht] at hz
      obtain ⟨D,hD',eq⟩ := List.mem_filterMap.mp hz
      obtain ⟨I,hI,hdec⟩ := hD D hD'
      obtain ⟨D',hm',ht'⟩ := List.mem_map.mp (hd.mem_iff.mpr (List.mem_map_of_mem hD'))
      refine List.mem_filterMap.mpr ⟨D',hm',?_⟩
      rw [P.land_map hr hg hI hdec ht' r a, eq, Option.map_some]
  · rw [if_neg hs, List.mem_singleton] at hz ⊢
    rw [hz]

theorem wire_map (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hD : ∀ D ∈ ds, ∃ I ∈ q.parts, D ∈ D4.declarations L x v I.hist I.recd)
    (hd : (ds'.map trim).Perm (ds.map (decl d σ))) (he : rs'.Perm (rs.map (inc σ)))
    (hW : W ∈ D4.wire x v ds rs F) (b : CA2.Replay d x.t) :
    (⟨b, recd σ W.recd⟩ : D4.Frame d x.t) ∈ D4.wire x w ds' rs' ⟨b,recd σ F.recd⟩ := by
  have product_map (l qs : List (D4.Inc d))
      (hq : qs ∈ D4.product (l.map (D4.arrows x v ds rs))) :
      qs.map (inc σ) ∈ D4.product ((l.map (inc σ)).map (D4.arrows x w ds' rs')) := by
    induction l generalizing qs with
    | nil =>
      simp only [List.map_nil, D4.product, List.mem_singleton] at hq ⊢
      rw [hq, List.map_nil]
    | cons r l ih =>
      simp only [List.map_cons, D4.product, List.mem_flatMap, List.mem_map] at hq ⊢
      obtain ⟨z,hz,ys,hy,rfl⟩ := hq
      exact ⟨_,arrows_map P hr hg hD hd he r z hz,_,ih ys hy,rfl⟩
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hW
  unfold D4.wire
  dsimp only
  rw [rows_map, List.mem_map]
  refine ⟨ys.map (inc σ), product_map _ _ hy, ?_⟩
  rw [project_recd]
  rfl

#print axioms matchInput_map
#print axioms arrows_map
#print axioms wire_map
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end


/-! # P22K. Transport of the frame of a part on a supported report -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem frame_mem (hx : OK (L₀).K ε p x) {v w : Word d x.t} {σ : Equiv.Perm ℕ}
    {q : D11.Record L₀ p x} (P : Pass L₀ p x v w q σ) {I : Part d x.t}
    {b : CA2.Replay d x.t} {F W : D4.Frame d x.t} {ms rs : List (D4.Inc d)}
    {ds : List (D4.Declaration x.V)} (hI : I ∈ q.parts)
    (hF : F ∈ D4.frames L₀ p x v I.hist) (hW : W ∈ D4.wire x v ds rs F)
    (he : I = D4.emit L₀ x v ms W) (hH : Hist σ I b)
    {z : Deck d x.t} (hz : grouped L₀ p x w z) (hb : b ∈ z.2) :
    (⟨b,recd σ F.recd⟩ : D4.Frame d x.t) ∈ D4.frames L₀ p x w b := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact frame_mem_of_skeleton P hx.1 hg hI hF hW he hH (work_ne hz hb)
    (skeleton_eq hd Q ε h p x hx P hI hH hz hb)

#print axioms frame_mem
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end



/-! # P22K. Retiming the two frame positions together (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Pair an unwired frame, its wiring and its new history occurrence
before permuting the positions. The witnesses are retained with multiplicity. -/
theorem bundle {d t : ℕ} {σ : Equiv.Perm ℕ} {fs ws : List (D4.Frame d t)}
    {hs bs : List (CA2.Replay d t)} {emit : D4.Frame d t → Part d t}
    {ok : CA2.Replay d t → D4.Frame d t → Prop} {wire : D4.Frame d t → D4.Frame d t → Prop}
    (hf : List.Forall₂ ok hs fs) (hw : List.Forall₂ wire fs ws)
    (hh : List.Forall₂ (Hist σ) (ws.map emit) bs) {zs : List (CA2.Replay d t)}
    (hp : bs.Perm zs) :
    ∃ l l' : List (D4.Frame d t × D4.Frame d t × CA2.Replay d t),
      l.map Prod.fst = fs ∧ l.map (fun u => u.2.1) = ws ∧ l'.Perm l ∧
      l'.map (fun u => u.2.2) = zs ∧ ∀ u ∈ l,
        (∃ h, ok h u.1) ∧ wire u.1 u.2.1 ∧ Hist σ (emit u.2.1) u.2.2 := by
  have paired : ∃ l : List (D4.Frame d t × D4.Frame d t × CA2.Replay d t),
      l.map Prod.fst = fs ∧ l.map (fun u => u.2.1) = ws ∧
      l.map (fun u => u.2.2) = bs ∧ ∀ u ∈ l,
        (∃ h, ok h u.1) ∧ wire u.1 u.2.1 ∧ Hist σ (emit u.2.1) u.2.2 := by
    clear hp
    induction ws generalizing fs hs bs with
    | nil =>
      have ef := List.forall₂_nil_right_iff.mp hw
      have eb := List.forall₂_nil_left_iff.mp hh
      exact ⟨[],ef.symm,rfl,eb.symm,by simp⟩
    | cons y ys ih =>
      obtain ⟨x,xs,hxy,hw',rfl⟩ := List.forall₂_cons_right_iff.mp hw
      obtain ⟨a,as,hax,hf',rfl⟩ := List.forall₂_cons_right_iff.mp hf
      obtain ⟨b,bs',hyb,hh',rfl⟩ := List.forall₂_cons_left_iff.mp hh
      obtain ⟨l,hx,hy,hb,hl⟩ := ih hf' hw' hh'
      refine ⟨(x,y,b) :: l,by simp only [List.map_cons,hx],by simp only [List.map_cons,hy],
        by simp only [List.map_cons,hb],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨⟨a,hax⟩,hxy,hyb⟩
      · exact hl u hu
  obtain ⟨l,hx,hy,hb,hl⟩ := paired
  let f : D4.Frame d t × D4.Frame d t × CA2.Replay d t → CA2.Replay d t := fun u => u.2.2
  have hr : Relation.Comp (fun a b => a = List.map f b) List.Perm zs l := by
    rw [List.eq_map_comp_perm f]
    change zs.Perm (l.map fun u => u.2.2)
    rw [hb]
    exact hp.symm
  obtain ⟨l',he,hp'⟩ := hr
  exact ⟨l,l',hx,hy,hp',he.symm,hl⟩

#print axioms bundle
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end

/-! # P22K. Retiming an entire decoration and its cycle signs (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {b : CA2.Replay d x.t}

namespace Wire
open P7K.S2w

private theorem clear_arrows {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {ys zs : List (D4.Inc d)} (ha : zs ∈ D4.product (ys.map (D4.arrows x v ds rs))) :
    ys.map unw = zs.map unw := by
  refine Classical.byContradiction fun h => h ?_
  rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  have hm := List.forall₂_map_left_iff.mp (P7K.S1.mem_product.mp ha)
  exact hm.imp fun _ _ h => (unw_arrow h).symm

private theorem unwired {ds : List (D4.Declaration x.V)} {rs ms : List (D4.Inc d)}
    {F W : D4.Frame d x.t} {a : CA2.Replay d x.t} (hF : F ∈ D4.frames L p x v a)
    (hW : W ∈ D4.wire x v ds rs F) (he : I = D4.emit L x v ms W)
    (w : Word d x.t) (b : CA2.Replay d x.t) (σ : Equiv.Perm ℕ) :
    F ∈ D4.frames L p x v I.hist ∧
    D4.declarations L x v F.hist F.recd = D4.declarations L x v I.hist I.recd ∧
    D4.declarations L x w b (recd σ F.recd) = D4.declarations L x w b (recd σ I.recd) := by
  have hl : F.recd.rx.length = F.recd.base.rows.length := by
    obtain ⟨s,_,front,_,back,_,h⟩ := P7K.S1.mem_frames.mp hF
    rw [h]
    simp [D4.project]
  have hf : F.hist = a := by
    obtain ⟨s,_,front,_,back,_,h⟩ := P7K.S1.mem_frames.mp hF
    rw [h]
  obtain ⟨ys,hy,rfl⟩ := P7K.S1.mem_wire.mp hW
  subst I
  have hj : (D4.project F.recd.base ys).rx.length =
      (D4.project F.recd.base ys).base.rows.length := by simp [D4.project]
  have hu : (D4.rows F.recd).map unw = (D4.rows (D4.project F.recd.base ys)).map unw := by
    rw [P7K.S1.rows_project]
    exact clear_arrows hy

  refine ⟨show F ∈ D4.frames L p x v F.hist by rw [hf]; exact hF,?_,?_⟩
  · exact decls_congr L x v (h := F.hist) hl hj rfl rfl rfl rfl hu
  · have hl' : (recd σ F.recd).rx.length = (recd σ F.recd).base.rows.length := by
      simp only [recd,base,List.length_map,hl]
    have hj' : (recd σ (D4.project F.recd.base ys)).rx.length =
        (recd σ (D4.project F.recd.base ys)).base.rows.length := by
      simp only [recd,base,List.length_map,hj]
    refine decls_congr L x w (h := b) hl' hj' rfl rfl rfl rfl ?_
    rw [rows_map,rows_map]
    have heq := congrArg (List.map (inc σ)) hu
    simp only [List.map_map] at heq ⊢
    exact heq

abbrev Entry (d t : ℕ) := D4.Frame d t × D4.Frame d t × CA2.Replay d t

def newFrame (σ : Equiv.Perm ℕ) (u : Entry d t) : D4.Frame d t :=
  ⟨u.2.2, recd σ u.1.recd⟩

def newWired (σ : Equiv.Perm ℕ) (u : Entry d t) : D4.Frame d t :=
  ⟨u.2.2, recd σ u.2.1.recd⟩

private theorem rows_perm (σ : Equiv.Perm ℕ) {l l' : List (Entry d t)} (hp : l'.Perm l)
    (F : Entry d t → D4.Frame d t) :
    ((l'.map fun u => (⟨u.2.2,recd σ (F u).recd⟩ : D4.Frame d t)).flatMap
      fun f => D4.rows f.recd).Perm
      (((l.map F).flatMap fun f => D4.rows f.recd).map (inc σ)) := by
  refine Classical.byContradiction fun h => h ?_
  rw [List.map_flatMap,List.flatMap_map,List.flatMap_map]
  apply hp.flatMap
  intro u _
  dsimp only [Function.comp]
  rw [rows_map]

private theorem matrix_perm (σ : Equiv.Perm ℕ) {l l' : List (Entry d t)} (hp : l'.Perm l)
    {ws : List (D4.Frame d t)} (h : l.map (fun u => u.2.1) = ws) :
    (D4.matrix (l'.map (newWired σ))).Perm ((D4.matrix ws).map (inc σ)) := by
  refine Classical.byContradiction fun hn => hn ?_
  subst ws
  have he := (rows_perm σ hp fun u => u.2.1).filter (fun r => r.1.ch == .mat)
  rw [List.filter_map] at he
  exact he

private theorem matrix_mem {ws : List (D4.Frame d t)} {W : D4.Frame d t} (hW : W ∈ ws) :
    ∀ r ∈ D4.rows W.recd, r.1.ch = .mat → r ∈ D4.matrix ws := by
  refine Classical.byContradiction fun hn => hn ?_
  intro r h hr
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨W,hW,h⟩,by simp [hr]⟩


private theorem decoration (P : Pass L p x v w q σ) :
    q.parts ∈ D4.decorate L p x v (q.parts.map Part.hist) := by
  classical
  have hc := placement_of_records L p x P.record
  have hc' := of_decide_eq_true (List.mem_filter.mp hc).2
  rcases hc' with he | ⟨hd,_⟩
  · rw [he]
    exact P7K.S1.mem_decorate.mpr ⟨[],[],.nil,.nil,by simp [D4.cyclesOK,D4.matrix],rfl⟩
  · exact hd

private theorem emit_rel (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {ws : List (D4.Frame d x.t)} {W : D4.Frame d x.t} (hW : W ∈ ws)
    {rs' : List (D4.Inc d)} (he : rs'.Perm ((D4.matrix ws).map (inc σ)))
    (hc : D4.cyclesOK (D4.matrix ws))
    (hI : I ∈ q.parts) (heq : I = D4.emit L x v (D4.matrix ws) W) (hH : Hist σ I b) :
    Rel σ I (D4.emit L x w rs' ⟨b,recd σ W.recd⟩) := by
  subst I
  have hs := signed he hc W.recd (matrix_mem hW)
  refine ⟨hH,hs,?_⟩
  change D4.roles b (D4.signed rs' (recd σ W.recd)) rs' = _
  rw [hs]
  exact roles P hr hg hI hH he hc (matrix_mem hW)

private theorem pairwise_map {α β γ : Type} {s : List α} {R : β → γ → Prop}
    {f : α → β} {g : α → γ} (h : ∀ z ∈ s, R (f z) (g z)) :
    List.Forall₂ R (s.map f) (s.map g) := by
  refine Classical.byContradiction fun hn => hn ?_
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact h


#print axioms clear_arrows
#print axioms unwired
#print axioms rows_perm
#print axioms matrix_perm
#print axioms matrix_mem
#print axioms decoration
#print axioms emit_rel
#print axioms pairwise_map
end Wire
open Wire

theorem wires_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Wires hd Q ε h p x := by
  let L := plan hd Q ε h
  intro hx v w σ q P z hz hmatch
  have hg : 2 ≤ L.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨bs,hbs,hh⟩ := hmatch
  obtain ⟨fs,ws,hf,hw,hc,he⟩ := P7K.S1.mem_decorate.mp (decoration P)
  rw [he] at hh
  obtain ⟨l,l',hf₀,hw₀,hperm,hz₀,hl⟩ := bundle hf hw hh hbs
  let old (u : Entry d x.t) := D4.emit L x v (D4.matrix ws) u.2.1
  let newF := l'.map (newFrame σ)
  let newW := l'.map (newWired σ)
  let send (u : Entry d x.t) := D4.emit L x w (D4.matrix newW) (newWired σ u)
  have hm : (D4.matrix newW).Perm ((D4.matrix ws).map (inc σ)) := matrix_perm σ hperm hw₀
  have hws : ∀ u ∈ l, u.2.1 ∈ ws := by
    intro u hu
    rw [← hw₀]
    exact List.mem_map_of_mem hu
  have ho : ∀ u ∈ l, old u ∈ q.parts := by
    intro u hu
    rw [he]
    exact List.mem_map_of_mem (hws u hu)

  have hu (u) (h : u ∈ l) :
      u.1 ∈ D4.frames L p x v (old u).hist ∧
      D4.declarations L x v u.1.hist u.1.recd =
        D4.declarations L x v (old u).hist (old u).recd ∧
      D4.declarations L x w u.2.2 (recd σ u.1.recd) =
        D4.declarations L x w u.2.2 (recd σ (old u).recd) := by
    obtain ⟨⟨a,ha⟩,hW,_⟩ := hl u h
    exact unwired ha hW (I := old u) (ms := D4.matrix ws) rfl w u.2.2 σ
  let Ds (u : D4.Frame d x.t) := D4.declarations L x v u.hist u.recd
  let Dt (u : D4.Frame d x.t) := D4.declarations L x w u.hist u.recd
  have hdecl : ((newF.flatMap Dt).map trim).Perm ((fs.flatMap Ds).map (decl d σ)) := by
    dsimp only [newF]
    rw [← hf₀,List.map_flatMap,List.map_flatMap,List.flatMap_map,List.flatMap_map]
    apply hperm.flatMap
    intro u h
    have h' := hperm.mem_iff.mp h
    dsimp only [Function.comp,newFrame,Ds,Dt]
    rw [(hu u h').2.1,(hu u h').2.2,P.decl_map hx.1 hg (ho u h') (hl u h').2.2]

  have hD : ∀ D ∈ fs.flatMap Ds, ∃ I ∈ q.parts, D ∈ D4.declarations L x v I.hist I.recd := by
    intro D h
    rw [← hf₀,List.flatMap_map] at h
    obtain ⟨u,h,hD⟩ := List.mem_flatMap.mp h
    refine ⟨old u,ho u h,?_⟩
    rw [← (hu u h).2.1]
    exact hD
  have hrs : (newF.flatMap fun f => D4.rows f.recd).Perm
      ((fs.flatMap fun f => D4.rows f.recd).map (inc σ)) := by
    rw [← hf₀]
    exact rows_perm σ hperm Prod.fst
  refine ⟨l'.map send,?_,?_,l.map send,hperm.symm.map send,?_⟩
  · rw [List.map_map]
    exact hz₀
  · refine P7K.S1.mem_decorate.mpr ⟨newF,newW,?_,?_,(cycles hm hc).1,?_⟩
    · rw [← hz₀]
      apply pairwise_map
      intro u h
      have h' := hperm.mem_iff.mp h
      have hb : u.2.2 ∈ z.2 := hz₀ ▸ List.mem_map_of_mem h
      exact frame_mem hd Q ε ‹0 < ε› p x hx P (ho u h') (hu u h').1 (hl u h').2.1
        (ms := D4.matrix ws) rfl (hl u h').2.2 hz hb
    · apply pairwise_map
      intro u h
      have h' := hperm.mem_iff.mp h
      exact wire_map P hx.1 hg hD hdecl hrs (hl u h').2.1 u.2.2
    · dsimp only [newW]
      rw [List.map_map]
      rfl

  · have he₀ : q.parts = l.map old := by
      refine he.trans ?_
      have e := congrArg (List.map (D4.emit L x v (D4.matrix ws))) hw₀
      rw [List.map_map] at e
      exact e.symm
    rw [he₀]
    apply pairwise_map
    intro u h
    exact emit_rel P hx.1 hg (hws u h) hm hc (ho u h) rfl (hl u h).2.2

#print axioms wires_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
