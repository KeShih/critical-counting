import CritFPTAS.CA1V2_P16K3_ReqRoleBase
import CritFPTAS.CA1V2_P16K3_ReqScalar

/-! Terminal row roles, including the wall case. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open D4 P7K.S1
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d t : ℕ}

def core (q : Inc d) : Inc d := (P7K.S3w.coreRow q.1,P7K.S3w.coreX q.2)

def names : Item d → List (Option (TieName d))
  | .ob .. => []
  | .wd u =>
    match u.st with
    | .CD _ => [none]
    | .CP _ => [some ⟨u.hist,u.s,.p,false⟩]
    | .CO .. => [some ⟨u.hist,u.s,.oA,false⟩,some ⟨u.hist,u.s,.oB,false⟩]
    | _ => []

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)} {I : Part d x.t}

theorem back_orig (hc : c ∈ decorate L p x w hs) (hI : I ∈ c) :
    ∃ b ∈ terminalRows L x w I.hist I.recd.base.tslot,
      (ReqLayout.back I).map core = b.map core := by
  obtain ⟨fs,ws,hf,hw,_,rfl⟩ := mem_decorate.mp hc
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hW⟩ := P7K.S3w.forall₂_mem hw hW
  obtain ⟨r,_,hF⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨s,hs,fr,hfr,b,hb,rfl⟩ := mem_frames.mp hF
  obtain ⟨qs,hq,rfl⟩ := mem_wire.mp hW
  dsimp only at hq
  rw [rows_project] at hq
  have hmap : qs.map core = (fr ++ b).map core :=
    P7K.S3w.forall₂_map_eq (fun _ _ hy => Prod.ext (P7K.S3w.arrows_same hy).1 (P7K.S3w.arrows_same hy).2)
      (List.forall₂_map_left_iff.mp (mem_product.mp hq))
  have hf' : List.Forall₂ (fun ij q => q ∈ stopped L x w ij) (ReqLayout.links r) fr :=
    List.forall₂_map_left_iff.mp (mem_product.mp hfr)
  have hlen : (stretch r).length = (fr.map core).length :=
    (ReqLayout.links_length r).symm.trans (hf'.length_eq.trans (List.length_map ..).symm)
  refine ⟨b,hb,?_⟩
  change ((D4.rows (D4.project (skeleton p.R r s) qs)).drop (stretch r).length).map core = _
  rw [rows_project,List.map_drop,hmap,List.map_append,hlen,List.drop_left]

theorem orig_names {r : Replay d x.t} {s : Fin d} {b : List (Inc d)}
    (hb : b ∈ terminalRows L x w r s) :
    b.map (fun q => q.2.nm) = names (terminal r) := by
  unfold terminalRows at hb
  split at hb
  · rename_i _ _ _ ht
    rw [List.mem_singleton.mp hb,ht]
    rfl
  · rename_i u ht
    rw [ht,names]
    split at hb
    · rename_i i hst
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      rw [hst]
      exact congrArg (fun y => [y]) (P7K.S3w.atSlot_facts hq).2.1
    · rename_i a hst
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      rw [hst]
      exact congrArg (fun y => [y]) (P7K.S3w.sideMenu_facts hq).2.1
    · rename_i a b hst
      obtain ⟨q,hq,hs⟩ := List.mem_flatMap.mp hb
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hs
      split at he
      · cases he
        rw [hst]
        exact congrArg₂ (fun y z => [y,z]) (P7K.S3w.sideMenu_facts hq).2.1
          (P7K.S3w.sideMenu_facts hz).2.1
      · contradiction
    · contradiction

theorem back_names (hc : c ∈ decorate L p x w hs) (hI : I ∈ c) :
    (ReqLayout.back I).map (fun q => q.2.nm) = names (terminal I.hist) := by
  obtain ⟨b,hb,hq⟩ := back_orig hc hI
  have he := congrArg (List.map (fun q : Inc d => q.2.nm)) hq
  rw [List.map_map,List.map_map] at he
  exact he.trans (orig_names hb)

theorem back_len (hc : c ∈ decorate L p x w hs) (hI : I ∈ c) :
    (ReqLayout.back I).length ≤ 2 := by
  have h := (ReqLayout.front_spec hc hI).2.2.2.2.2
  cases he : terminal I.hist <;> rw [he] at h <;> simp only [Item.free] at h <;> omega

theorem back_empty (hc : c ∈ decorate L p x w hs) (hI : I ∈ c) :
    ReqLayout.back I = [] ↔ I.recd.base.tkind = .wall := by
  obtain ⟨b,hb,hq⟩ := back_orig hc hI
  have he : ReqLayout.back I = [] ↔ b = [] := by
    have h := congrArg List.length hq
    simp only [List.length_map] at h
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,h]
  rw [he,(ReqScalar.row_parts hc hI).2.1]
  exact ⟨fun h => Classical.byContradiction fun hn => (P7K.S3w.back_facts hb).free hn h,
    (P7K.S3w.back_facts hb).wall⟩

theorem back_fields (hc : c ∈ decorate L p x w hs) (hI : I ∈ c)
    {q : Inc d} (hq : q ∈ ReqLayout.back I) :
    q.1.ch ≠ .stop ∧ q.2.wd = I.recd.base.tmark := by
  obtain ⟨b,hb,hbq⟩ := back_orig hc hI
  have he : core q ∈ b.map core := hbq ▸ List.mem_map_of_mem hq
  obtain ⟨z,hz,he⟩ := List.mem_map.mp he
  have hs : P7K.S3w.Same z q := ⟨congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩
  obtain ⟨hch,hm,_⟩ := (P7K.S3w.back_facts hb).row _ hz
  rw [hs.ch,hs.wd,(ReqLayout.front_spec hc hI).2.2.1]
  exact ⟨hch,hm⟩

theorem front_fields (hc : c ∈ decorate L p x w hs) (hI : I ∈ c)
    {q : Inc d} (hq : q ∈ ReqLayout.front I) :
    q.1.ch = .stop ∧ q.1.alt = none ∧ q.1.tgt = none := by
  obtain ⟨_,_,hz⟩ := P7K.S3w.forall₂_mem (ReqLayout.front_spec hc hI).1 hq
  obtain ⟨_,_,_,hch,hA,hF⟩ := P7K.S3w.stopped_facts hz
  exact ⟨hch,hA,hF.tgt⟩

theorem row_empty (hc : c ∈ decorate L p x w hs) (hI : I ∈ c)
    {a : Atom d x.t} (ha : a ∈ atoms (canonPart L p I)) :
    a.row = none ↔ I.recd.base.tkind = .wall := by
  rw [← back_empty hc hI]
  rcases mem_atoms.mp ha with rfl | ⟨q,hq,rfl⟩
  · change (ReqLayout.back I).head?.map clip = none ↔ _
    cases ReqLayout.back I <;> simp
  · change (ReqLayout.back I)[1]? = some q at hq
    exact ⟨fun he => by contradiction,fun he => by rw [he] at hq; contradiction⟩

theorem atom_of_row {u : CanonPart d t} (hlen : (back u).length ≤ 2)
    {q : Inc d} (hq : q ∈ back u) :
    ∃ a ∈ atoms u, a.row = some (clip q) := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hq
  have hl : (back u)[i.val]? = some q := (List.getElem?_eq_getElem i.isLt).trans (congrArg some hi)
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · refine ⟨primary u,primary_mem u,?_⟩
    rw [h] at hl
    change (back u).head?.map clip = _
    rw [List.head?_eq_getElem?,hl]
    rfl
  · rw [h] at hl
    exact ⟨secondary u q,mem_atoms.mpr (.inr ⟨q,hl,rfl⟩),rfl⟩

def refill (q : Inc d) (n : Option (TieName d)) : Inc d :=
  (eraseRow q.1,eraseOut {q.2 with nm := n})

theorem refill_clip (q : Inc d) : refill (clip q) q.2.nm = ReqLayout.scal q := by
  refine Classical.byContradiction fun hn => hn ?_
  unfold refill clip ReqLayout.scal eraseRow
  dsimp only
  cases h : demand q.1 <;> simp only [h,show demand {q.1 with wit := none} = demand q.1 from rfl,
    ↓reduceIte,Bool.false_eq_true]

theorem scal_eq {a b : List (Inc d)} (he : a.map clip = b.map clip)
    (hn : a.map (fun q => q.2.nm) = b.map (fun q => q.2.nm)) :
    a.map ReqLayout.scal = b.map ReqLayout.scal := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons q a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      obtain ⟨he,he'⟩ := List.cons.inj he
      obtain ⟨hn,hn'⟩ := List.cons.inj hn
      exact congrArg₂ List.cons (show ReqLayout.scal q = ReqLayout.scal y by
        rw [← refill_clip, ← refill_clip y,he,show q.2.nm = y.2.nm from hn]) (ih he' hn')

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
