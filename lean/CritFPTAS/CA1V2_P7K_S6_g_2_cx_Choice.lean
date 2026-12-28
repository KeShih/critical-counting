import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Bundle
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Wiring

/-! The slot condition, stretch roles and O pairs of the frame menus. Source projection.md:134–169. -/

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


variable {d g : ℕ} (x : Instc d) (w : Word d x.t) {r : Replay d x.t}
  {bs : List (D4.Block d)} {js : List (Option ℕ)} {f : Rows d} (H : Layout g r bs)
  (hv : ∀ b ∈ bs, valid x w r f b)

def slots (r : Replay d x.t) (f : Rows d) :=
  (sideIncs (words r.work)).map fun z => (f (.inl z)).1.slot

theorem stop_ch {v : WWord d} {q : D4.Inc d} (h : q ∈ stops x w r v) : q.1.ch = .stop := by
  unfold stops stoppedL at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · contradiction

include H hv in
theorem back_of_word {v : WWord d} (hm : v ∈ words r.work)
    (hn : v ∉ bs.flatMap D4.Block.stretch) : backOK x w r f (.wd v) := by
  obtain ⟨b,hb,he⟩ := (H.splitWord hm).resolve_left hn
  rw [← he]; exact (hv b hb).2

include H hv in
theorem side_ok {z : WWord d × Role × Side d} (hz : z ∈ sideIncs (words r.work)) :
    f (.inl z) ∈ sideMenuL x w r z.1 z.2.1 z.2.2 := by
  rcases z with ⟨v,ro,a⟩
  obtain ⟨v',hm,he,h⟩ := mem_sideIncs hz
  dsimp only at he h ⊢
  subst v'
  have hn : v ∉ bs.flatMap D4.Block.stretch := by
    intro h'
    obtain ⟨i,hi⟩ := H.isCD h'
    simp [hi] at h
  have hb := back_of_word x w H hv hm hn
  rcases h with ⟨a,b,hst,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ | ⟨a,hst,rfl,rfl⟩ <;>
    simp only [backOK,hst] at hb
  · exact hb.1
  · exact hb.2.1
  · exact hb

include H hv in
theorem dir_ok (v : WWord d) (hm : v ∈ dirIncs (words r.work)) :
    (f (.inr v) ∈ (List.finRange d).flatMap (atSlotL x w (pivOf v) (pivOf v) none) ++
      stops x w r v) ∧
    ((f (.inr v)).1.ch = .stop ↔ v ∈ bs.flatMap D4.Block.stretch) := by
  by_cases hn : v ∈ bs.flatMap D4.Block.stretch
  · obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hn
    have hs := (hv b hb).1 v h
    exact ⟨List.mem_append_right _ hs,iff_of_true (stop_ch x w hs) hn⟩
  · obtain ⟨hm,hc⟩ := List.mem_filter.mp hm
    have hb := back_of_word x w H hv hm hn
    cases he : v.st <;> simp [he,WSt.cdPiv] at hc
    case CD i =>
      simp only [backOK,he] at hb
      obtain ⟨s,hs⟩ := hb
      refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,by simp,?_⟩),
        iff_of_false (atSlotL_ch_ne_stop x w hs) hn⟩
      simpa [pivOf,he,WSt.cdPiv] using hs

include H hv in
theorem get_choice (hs : slots x r f = js) :
    ∃ c : Choice x w r js, (∀ k, rowAt x w c k = f (tag r k)) ∧
      roleOK x w bs c ∧ pairOKc x w c := by
  have hm (k : Inc r) : f (tag r k) ∈ optList x w r js k := by
    cases k with
    | inl k =>
      refine List.mem_filter.mpr ⟨side_ok x w H hv (List.get_mem _ k),decide_eq_true ?_⟩
      rw [← hs]; simp [slots,tag,List.getD,List.getElem?_map]
    | inr k => exact (dir_ok x w H hv _ (List.get_mem _ k)).1
  choose c hc using fun k => List.mem_iff_get.mp (hm k)
  have he (k) : rowAt x w c k = f (tag r k) := hc k
  refine ⟨c,he,?_,?_⟩
  · intro k
    rw [he]; exact (dir_ok x w H hv _ (List.get_mem _ k)).2
  · intro k hk hro
    obtain ⟨b,hst,hnext⟩ := sideIncs_pair _ k.val k.isLt hk hro
    let z := (sideIncs (words r.work)).get k
    have hm : z.1 ∈ words r.work := by
      obtain ⟨v,hv',he',_⟩ := mem_sideIncs (List.get_mem (sideIncs (words r.work)) k)
      exact he'.symm ▸ hv'
    change z.1.st = .CO z.2.2 b at hst
    have hb := back_of_word x w H hv hm (fun hs => by
      obtain ⟨i,hi⟩ := H.isCD hs; rw [hst] at hi; contradiction)
    simp only [backOK,hst] at hb
    have ha : z = (z.1,.oA,z.2.2) := Prod.ext rfl (Prod.ext hro rfl)
    rw [he,he,tag,tag]
    change D4.pairOK x z.2.2 ((sideIncs (words r.work))[k.val+1]).2.2
      (f (.inl z)).1 (f (.inl ((sideIncs (words r.work))[k.val+1]))).1
    rw [hnext]
    exact (show (f (.inl z)).1 = (f (.inl (z.1,.oA,z.2.2))).1 from
      congrArg (fun t => (f (.inl t)).1) ha).symm ▸ hb.2.2

theorem adjacent {α : Type} {x y : α} {l : List α} (a b : List α)
    (hl : l = a ++ x :: y :: b) :
    ∃ (k : Fin l.length) (hk : k.val + 1 < l.length),
      l.get k = x ∧ l.get ⟨k.val + 1,hk⟩ = y := by
  subst l
  refine ⟨⟨a.length,by simp⟩,by simp,?_,?_⟩ <;>
    simp [List.get_eq_getElem,List.getElem_append_right]

include H in
theorem of_choice (c : Choice x w r js) (hr : roleOK x w bs c) (hp : pairOKc x w c)
    (hjs : js ∈ P7.images x w r.src (words r.work))
    (he : ∀ k, f (tag r k) = rowAt x w c k) :
    (∀ b ∈ bs, valid x w r f b) ∧ slots x r f = js := by
  have hs (k : Fin (sideIncs (words r.work)).length) :
      let z := (sideIncs (words r.work)).get k
      f (.inl z) ∈ sideMenuL x w r z.1 z.2.1 z.2.2 ∧ (f (.inl z)).1.slot = js.getD k.val none := by
    have e := he (.inl k)
    rw [tag] at e
    dsimp only
    rw [e]
    have hm := List.mem_filter.mp (row_mem x c (.inl k))
    exact ⟨hm.1,of_decide_eq_true hm.2⟩
  have hside (z) (hz : z ∈ sideIncs (words r.work)) :
      f (.inl z) ∈ sideMenuL x w r z.1 z.2.1 z.2.2 := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hz
    exact (hs k).1
  have hd (v) (hv : v ∈ words r.work) (hi : v.st.cdPiv.isSome = true) :
      (f (.inr v) ∈ (List.finRange d).flatMap (atSlotL x w (pivOf v) (pivOf v) none) ++
        stops x w r v) ∧ ((f (.inr v)).1.ch = .stop ↔ v ∈ bs.flatMap D4.Block.stretch) := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp
      (show v ∈ dirIncs (words r.work) from List.mem_filter.mpr ⟨hv,hi⟩)
    have e := he (.inr k)
    rw [tag] at e
    rw [e]; exact ⟨row_mem x c (.inr k), hr k⟩
  constructor
  · intro b hb
    constructor
    · intro v hv
      obtain ⟨i,hi⟩ := (H.ok b hb).stretchCD v hv
      obtain ⟨hm,hc⟩ := hd v (H.wmem hb (List.mem_append_left _ hv)) (by simp [hi,WSt.cdPiv])
      rcases List.mem_append.mp hm with hm|hm
      · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hm
        exact (atSlotL_ch_ne_stop x w h (hc.mpr (List.mem_flatMap.mpr ⟨b,hb,hv⟩))).elim
      · exact hm
    · cases ht : b.terminal with
      | ob => trivial
      | wd v =>
        obtain ⟨hm,hn⟩ := H.terminal hb ht
        have hdone := H.done v hm
        cases hst : v.st <;> simp [hst,WSt.unfinished] at hdone <;> simp only [backOK,hst]
        case CD i =>
          obtain ⟨hmem,hc⟩ := hd v hm (by simp [hst,WSt.cdPiv])
          rcases List.mem_append.mp hmem with hh|hh
          · obtain ⟨s,_,hs'⟩ := List.mem_flatMap.mp hh
            exact ⟨s,by simpa [pivOf,hst,WSt.cdPiv] using hs'⟩
          · exact (hn (hc.mp (stop_ch x w hh))).elim
        case CP a =>
          exact hside (v,.p,a) (List.mem_flatMap.mpr ⟨v,hm,by simp [hst]⟩)
        case CO a b =>
          refine ⟨hside (v,.oA,a) (List.mem_flatMap.mpr ⟨v,hm,by simp [hst]⟩),
            hside (v,.oB,b) (List.mem_flatMap.mpr ⟨v,hm,by simp [hst]⟩),?_⟩
          obtain ⟨l,u,hl⟩ := List.append_of_mem hm
          obtain ⟨k,hk,h₁,h₂⟩ := adjacent (x := (v,Role.oA,a)) (y := (v,Role.oB,b))
            (l := sideIncs (words r.work)) (sideIncs l) (sideIncs u)
            (by simp [hl,sideIncs,hst])
          have hpair := hp k hk (by rw [h₁])
          rw [← he,← he,tag,tag,h₁,h₂] at hpair
          exact hpair
  · obtain ⟨β,_,hβ⟩ := Finset.mem_image.mp hjs
    have hl : js.length = (sideIncs (words r.work)).length := by
      rw [← hβ, P7.joint, List.length_map, leaves_eq _ H.done, List.length_map]
    apply List.ext_getElem (by rw [slots,List.length_map,hl])
    intro i hi hj
    have heq := (hs ⟨i,by omega⟩).2
    simpa [slots,List.get_eq_getElem,List.getD,hj] using heq

end CritFPTAS.CA1V2J.P7K.S6.G.CX
