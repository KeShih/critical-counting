import CritFPTAS.CA1V2_P7_alt_agy_R_Pure
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Choice

/-! Named emissions and resolved slots in the incidence order. Source projection.md:134–169. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d g : ℕ} (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {r : Replay d x.t} {bs : List (D4.Block d)} {f a : Rows d}
    (H : Layout g r bs) (hv : ∀ b ∈ bs, valid x w r f b) (ha : linked bs f a)

include H hv in
theorem side_fields {z : WWord d × Role × Side d} (hz : z ∈ sideIncs (words r.work)) :
    (f (.inl z)).1.pos = z.2.2.piv ∧
    (f (.inl z)).2.nm = some ⟨z.1.hist,z.1.s,z.2.1,false⟩ ∧
    ∃ j, (f (.inl z)).1.slot = some j := by
  have hs := side_ok x w H hv hz
  unfold sideMenuL at hs
  split at hs
  · obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨hp,hsl,hn,_⟩ := P7.R.altAgy.atSlotL_fields x hm
    exact ⟨hp,hn,_,hsl⟩
  · contradiction

include H hv in
theorem dir_fields {v : WWord d} (hm : v ∈ dirIncs (words r.work)) :
    (f (.inr v)).1.pos = pivOf v ∧ (f (.inr v)).2.nm = none := by
  rcases List.mem_append.mp (dir_ok x w H hv v hm).1 with h|h
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨hp,_,hn,_⟩ := P7.R.altAgy.atSlotL_fields x hs
    exact ⟨hp,hn⟩
  · unfold stops stoppedL at h
    split at h
    · rw [List.mem_singleton.mp h]; exact ⟨rfl,rfl⟩
    · contradiction

def em (z : WWord d × Role × Side d) : ℕ × Tape :=
  (z.2.2.piv, [if z.2.1 = .oB then 1 else 0])

include H hv ha in
theorem emissions_eq {ts : List (Tag d)} (ht : ∀ z ∈ ts, z ∈ bs.flatMap tags) :
    (ts.map a).filterMap D5.emission = (ts.filterMap Sum.getLeft?).map em := by
  rw [List.filterMap_map,List.map_filterMap]
  refine List.filterMap_congr rfl fun z hz => ?_
  obtain ⟨i,o,j,hw⟩ := MP.arrowsPre_wire (ha z (ht z hz))
  obtain ⟨k,rfl⟩ := H.mem_iff.mp (ht z hz)
  change D5.emission (a (tag r k)) = _
  rw [hw]
  change D5.emission (f (tag r k)) = _
  cases k with
  | inl k =>
    obtain ⟨hp,hn,_⟩ := side_fields x w H hv (List.get_mem _ k)
    simp only [D5.emission,tag,hn,hp,em]; rfl
  | inr k =>
    obtain ⟨_,hn⟩ := dir_fields x w H hv (List.get_mem _ k)
    simp only [D5.emission,tag,hn]; rfl

include H hv ha in
theorem slots_eq :
    slotsOf x (MP.place L x w (batch hd g p r bs f a)) = slots x r f := by
  let W := batch hd g p r bs f a
  have hh : slotsOf x (MP.place L x w W) =
      ((MP.rsOf W).filterMap fun q => if q.2.nm.isSome then q.1.slot else none).map some := by
    rw [slotsOf,MP.place,MP.rsOf,List.flatMap_map,List.filterMap_flatMap,List.map_flatMap]
    rfl
  rw [hh,rows_batch,List.filterMap_map,List.map_filterMap,slots,← filterMap_left_wordTags,
    ← H.whole,List.map_filterMap]
  refine List.filterMap_congr rfl fun z hz => ?_
  obtain ⟨i,o,j,hw⟩ := MP.arrowsPre_wire (ha z hz)
  obtain ⟨k,rfl⟩ := H.mem_iff.mp hz
  simp only [Function.comp_apply,hw]
  cases k with
  | inl k =>
    obtain ⟨_,hn,l,hl⟩ := side_fields x w H hv (List.get_mem _ k)
    simp only [Function.comp_apply,hw,MP.wire,tag,hn,hl,Sum.getLeft?,Option.map_some]; rfl
  | inr k =>
    obtain ⟨_,hn⟩ := dir_fields x w H hv (List.get_mem _ k)
    simp only [Function.comp_apply,hw,MP.wire,tag,hn]; rfl

include H hv ha in
theorem deliveries :
    P7.deliveries x w (MP.place L x w (batch hd g p r bs f a)) = D0 x w r := by
  let W := batch hd g p r bs f a
  let e := MP.place L x w W
  have hh : e.flatMap (emissions x) = (sideIncs (words r.work)).map em := by
    have he : e.flatMap (emissions x) = (MP.rsOf W).filterMap D5.emission := by
      rw [MP.rsOf,List.filterMap_flatMap]
      unfold e MP.place
      rw [List.flatMap_map]; rfl
    rw [he,rows_batch,emissions_eq x w H hv ha (fun _ h => h),H.whole,filterMap_left_wordTags]
  have hsent : P7.sent x w e = ((e.flatMap (emissions x)).map (D5.emEnc x w)).toFinset := by
    ext z
    rw [S1.sent_eq]
    simp only [List.mem_map,List.mem_toFinset,List.mem_flatMap]
    constructor
    · rintro ⟨_,⟨P,hP,rfl⟩,hz⟩
      obtain ⟨y,hy,hy'⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact ⟨y,⟨P,hP,hy⟩,hy'⟩
    · rintro ⟨y,⟨P,hP,hy⟩,hy'⟩
      exact ⟨_,⟨P,hP,rfl⟩,List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,hy'⟩)⟩
  rw [P7.deliveries,hsent,hh,List.map_map]; rfl

theorem rows_canon (s : Fin d) (v : WWord d) :
    D4.rows (canonRec s v.toRec [] 0 (namedRows s v)) = namedRows s v := by
  exact S1.rows_project (canonRec s v.toRec [] 0 []).base (namedRows s v)

include H hv ha in
theorem named_emissions {b : D4.Block d} (hb : b ∈ bs) {v : WWord d}
    (ht : b.terminal = .wd v) :
    ((tags b).map a).filterMap D5.emission =
      (namedRows (P7.slot0 hd) v).filterMap D5.emission := by
  rw [emissions_eq x w H hv ha (fun z hz => List.mem_flatMap.mpr ⟨b,hb,hz⟩),
    tags_eq (H.ok b hb),ht,List.filterMap_append,List.filterMap_map]
  have hnone (vs : List (WWord d)) :
      vs.filterMap ((Sum.getLeft? : Tag d → _) ∘ Sum.inr) = [] := by
    induction vs <;> simp [*]
  rw [hnone,List.nil_append]
  cases hs : v.st <;> simp [termTags,wordTags,hs,namedRows] <;> rfl

end CritFPTAS.CA1V2J.P7K.S6.G.CX
