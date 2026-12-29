import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P16_alt_agy_W2Split

/-! Transport between a simultaneous grouping at the permanent sites and an
indexed family of one-block groupings with only the two sentinels. The tapes
are changed independently, while all frames are decorated together. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open altAgy altAgy.W2
open scoped Classical
open private P12.restrict_inj from CritFPTAS.CA1V2_P12_Group
open private P21.Transport.prod_map P21.Transport.good from CritFPTAS.CA1V2_P21_Transport
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d t m : ℕ}

def move (U : Replay d t → Replay d t) (I : Part d t) :=
  Transport.part (U I.hist) I

private def moveFrame (U : Replay d t → Replay d t) (F : D4.Frame d t) :=
  Transport.frame (U F.hist) F

private def moveHist (U : Replay d t → Replay d t) (r : Replay d t) :=
  Transport.changeTape (U r) r

theorem compatible_move {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} (U : Replay d x.t → Replay d x.t)
    (hc : compatible L p x w c) : compatible L p x w (c.map (move U)) := by
  rcases hc with rfl | ⟨h,hv⟩
  · exact Or.inl rfl
  refine Or.inr ⟨?_,?_⟩
  · have hf' (r : Replay d x.t) :
        D4.frames L p x w (moveHist U r) = (D4.frames L p x w r).map (moveFrame U) := by
      simp only [D4.frames, List.map_flatMap, List.map_map]
      rfl
    have hw' (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) (f : D4.Frame d x.t) :
        D4.wire x w ds rs (moveFrame U f) = (D4.wire x w ds rs f).map (moveFrame U) := by
      rw [D4.wire, D4.wire, List.map_map]
      rfl
    have hd : c.map (move U) ∈ D4.decorate L p x w ((c.map Part.hist).map (moveHist U)) := by
      obtain ⟨fs,hf,h⟩ := List.mem_flatMap.mp h
      obtain ⟨gs,hg,h⟩ := List.mem_filterMap.mp h
      dsimp only at h
      split at h
      · rename_i hcy
        cases h
        refine List.mem_flatMap.mpr ⟨_,P21.Transport.prod_map _ _ _ hf' hf,?_⟩
        have hm : D4.matrix (gs.map (moveFrame U)) = D4.matrix gs := by
          rw [D4.matrix, D4.matrix, List.flatMap_map]
          rfl
        refine List.mem_filterMap.mpr ⟨gs.map (moveFrame U),?_,?_⟩
        · simp only [List.flatMap_map]
          exact P21.Transport.prod_map _ _ _ (hw' _ _) hg
        · dsimp only
          rw [hm,if_pos hcy,List.map_map,List.map_map]
          rfl
      · contradiction
    rw [List.map_map] at hd ⊢
    exact hd
  · rw [P21.Transport.good] at hv ⊢
    rw [List.map_map]
    exact hv

abbrev Bundle (L : Plan d) (p : Par) (x : Instc d) (bs : List (D4.Block d)) :=
  ∀ k : Fin bs.length, Slice.Grouped L p x ∅ [bs.get k]

def paths {L : Plan d} {p : Par} {x : Instc d} {bs : List (D4.Block d)}
    (gs : Bundle L p x bs) := List.ofFn fun k => (gs k).val

def histList {L : Plan d} {p : Par} {x : Instc d} {bs : List (D4.Block d)}
    (gs : Bundle L p x bs) :=
  List.ofFn fun k => D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ (gs k).val) (bs.get k)

theorem paths_inj {L : Plan d} {p : Par} {x : Instc d} {bs : List (D4.Block d)}
    {gs gs' : Bundle L p x bs} (h : paths gs = paths gs') : gs = gs' := by
  funext k
  exact Subtype.ext (congrFun (List.ofFn_injective h) k)

def Aligned {L : Plan d} {p : Par} {x : Instc d} {bs : List (D4.Block d)}
    (a : Replay d x.t) (gs : Bundle L p x bs) : Prop :=
  ∀ k : Fin bs.length,
    let B := bs.get k
    let u := Path.replayAt L p x ∅ (gs k).val
    Transport.changeTape u (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R u B ∧
    HistEquiv L p (D4.restrictTo L.block.g p.R a B) (D4.restrictTo L.block.g p.R u B)

def ClearList (L : Plan d) (P : Finset ℕ) (bs : List (D4.Block d)) : Prop :=
  bs.Pairwise (fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1) ∧
  ∀ B ∈ bs, D4.kind B.terminal ≠ .wall ∧
    ∀ n ∈ P, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n

theorem peel (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (θ : Fin x.t → Fin m) (bs : List (D4.Block d))
    (hb : ClearList (plan hd Q ε h) (permanents x.P w) bs) :
    let L := plan hd Q ε h
    let P := permanents x.P w
    ∃ e : Slice.Grouped L p x P bs ≃ Bundle L p x bs,
      ∀ gi, Aligned (Path.replayAt L p x P gi.val) (e gi) := by
  let L := plan hd Q ε h
  let P := permanents x.P w
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp := peel_free_blocks hd Q L p x hx.1 hg w θ bs (fun _ => false) hb.1
    (fun B hB _ => hb.2 B hB)
  dsimp only at hp
  have hnil : bs.filter (fun _ => false) = [] := by simp
  have hall : bs.filter (fun _ => !(false : Bool)) = bs := by simp
  rw [hnil, hall] at hp
  obtain ⟨e, he⟩ := hp
  obtain ⟨u⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  let e' : Slice.Grouped L p x P [] × Bundle L p x bs ≃ Bundle L p x bs :=
    ⟨Prod.snd, fun gs => (u.default, gs), fun pr => Prod.ext (u.uniq pr.1).symm rfl, fun _ => rfl⟩
  exact ⟨e.trans e', fun gi => (he gi).2⟩


section Transfer
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {bs : List (D4.Block d)}
  {a : Replay d x.t} {gs : Bundle L p x bs} {c : List (Part d x.t)}

theorem Aligned.restore (h : Aligned a gs) (hh : c.map Part.hist = histList gs) :
    Occurrence.Layout L p a bs (c.map (Transport.part a)) ∧
      List.Forall₂ (altAgy.PartEquiv L p x w) (c.map (Transport.part a)) c := by
  have hb (k : Fin bs.length) :
      let B := bs.get k
      let u := Path.replayAt L p x ∅ (gs k).val
      Transport.changeTape a (D4.restrictTo L.block.g p.R u B) =
        D4.restrictTo L.block.g p.R a B := by
    dsimp only
    rw [← (h k).1, Transport.twice, Transport.change_restrict]
  constructor
  · unfold Occurrence.Layout
    have he : (c.map (Transport.part a)).map Part.hist =
        (c.map Part.hist).map (Transport.changeTape a) := by rw [List.map_map,List.map_map]; rfl
    rw [he,hh,histList,List.map_ofFn,← List.ofFn_getElem_eq_map]
    exact congrArg List.ofFn (funext hb)
  · have hc (I : Part d x.t) (hI : I ∈ c) :
        altAgy.PartEquiv L p x w (Transport.part a I) I := by
      have hmem : I.hist ∈ histList gs := hh ▸ List.mem_map_of_mem (f := Part.hist) hI
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp hmem
      exact (W2.PartEquiv.of_changeTape hk.symm (hb k) (h k).2.symm).toSites.symm
    clear hh
    induction c with
    | nil => exact .nil
    | cons I c ih =>
      exact .cons (hc I List.mem_cons_self) (ih fun J hJ => hc J (List.mem_cons_of_mem _ hJ))

theorem Aligned.lift (h : Aligned a gs) (hn : bs.Nodup)
    (hl : Occurrence.Layout L p a bs c) (hc : compatible L p x w c) :
    ∃ v, compatible L p x w v ∧ v.map Part.hist = histList gs ∧
      v.map (Transport.part a) = c := by
  let f := fun k : Fin bs.length => D4.restrictTo L.block.g p.R a (bs.get k)
  let g := fun k : Fin bs.length => Path.replayAt L p x ∅ (gs k).val
  let U := Function.extend f g id
  have hi : Function.Injective f :=
    (P12.restrict_inj L.block.g p.R a).comp hn.injective_get
  refine ⟨c.map (move U), compatible_move U hc, ?_, ?_⟩
  · have he : (c.map (move U)).map Part.hist = (c.map Part.hist).map (moveHist U) := by
      rw [List.map_map,List.map_map]; rfl
    have he' : c.map Part.hist = List.ofFn f := by
      rw [show c.map Part.hist = _ from hl,← List.ofFn_getElem_eq_map]
      rfl
    rw [he,he',List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    change Transport.changeTape (U (f k)) (f k) = _
    rw [show U (f k) = g k from hi.extend_apply g id k]
    exact (h k).1
  · rw [List.map_map]
    exact W2.map_part_eq_self hl

theorem clear_of_restrictions (hg : 2 ≤ L.block.g) (hopt : isOpt L p x c)
    (hc : compatible L p x w c) (hne : c ≠ [])
    (hp : bs.Pairwise (fun b₁ b₂ => b₁.span.2 + L.block.g < b₂.span.1))
    (hr : ∀ B ∈ bs, ∃ a : Replay d x.t, D4.restrictTo L.block.g p.R a B ∈ c.map Part.hist) :
    ClearList L (permanents x.P w) bs := by
  obtain ⟨hdec,hval⟩ := hc.resolve_left hne
  refine ⟨hp, fun B hB => ?_⟩
  obtain ⟨a,ha⟩ := hr B hB
  obtain ⟨I,hI,hist⟩ := List.mem_map.mp ha
  obtain ⟨hf,hl,htk,_⟩ := P21.Extraction.shape hdec hI hist
  have hn : I.recd.base.tkind ≠ .wall := by rw [(hopt I hI).1]; decide
  exact ⟨htk ▸ hn, W2.clear_of_ne_wall hg hf hl hn (hval.1 I hI).1 (hval.1 I hI).2⟩

theorem of_histList (hh : c.map Part.hist = histList gs) (B : D4.Block d) (hB : B ∈ bs) :
    ∃ a : Replay d x.t, D4.restrictTo L.block.g p.R a B ∈ c.map Part.hist := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hB
  rw [hh]
  exact ⟨Path.replayAt L p x ∅ (gs k).val, List.mem_ofFn.mpr ⟨k,rfl⟩⟩

end Transfer

end CritFPTAS.CA1V2J.P16.P16K3.Inward
