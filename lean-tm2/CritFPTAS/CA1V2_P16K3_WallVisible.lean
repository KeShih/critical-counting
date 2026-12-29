import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P7_Shuffle
import CritFPTAS.CA1V2_P7_Matching

/-! # Recovering the visible stretch at an obstacle

Packing only contracts runs of obstacles. The grouped replay preserves
the ordered list of free words, and separation identifies the sublist
whose starting positions are in the selected block.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open AH ReadoutAsm CA2 SC.Phi SC.Words D3 P7.Shuffle
open private P4.accounts P4.piece_bounds from CritFPTAS.CA1V2_P4
open private P7.Shuffle.grouped_transfer from CritFPTAS.CA1V2_P7_Shuffle
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem get_stretch (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g a a.work [])
    {b : D4.Block d} (hb : b ∈ bs) {j e : ℕ} {z : List (SC.Phi.Rec d)}
    (ht : b.terminal = .ob j e z) {ys : List (Item d)}
    (hy : P7.Shuffle.Tracks b a.work ys) :
    (ys.map P7.Shuffle.face).filterMap id = b.stretch := by
  have hp (xs : List (Option (WWord d))) :
      (Sequence.pack xs).filterMap id = xs.filterMap id := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Sequence.pack_cons]
      cases x with
      | some v => exact congrArg (List.cons v) ih
      | none =>
        change (Sequence.push none (Sequence.pack xs)).filterMap id = xs.filterMap id
        rw [← ih]
        generalize Sequence.pack xs = us
        rcases us with _|⟨_|v,us⟩ <;> rfl
  let see := fun v : WWord d => D4.inside b.span v.s
  have hw (xs : List (Item d)) :
      (xs.map (visible b)).filterMap id = (words xs).filter see := by
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      cases y with
      | ob lo hi att =>
        have hz : visible b (.ob lo hi att) = none := by unfold visible; split <;> rfl
        rw [List.map_cons,hz]
        exact ih
      | wd v =>
        have hv : visible b (.wd v) = if see v then some v else none := rfl
        rw [List.map_cons,hv]
        change _ = (v :: words xs).filter see
        by_cases h : see v = true
        · rw [if_pos h,List.filter_cons_of_pos h]
          exact congrArg (List.cons v) ih
        rw [if_neg h,List.filter_cons_of_neg h]
        exact ih
  unfold Tracks at hy
  rw [← hp,← hy,hp,hw]
  obtain ⟨hok,hsep⟩ := ReqLayout.final_blocks hd hr hg ha hbs
  have hwg : words (bs.flatMap D4.Block.work) = words a.work := by
    change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
    have hi := (P3.layer_valid p x L w hr hg ha).1
    have hc := P4.accounts hd p x L w hr hg ha
    have htr : Transfer a a.work (bs.flatMap D4.Block.work) :=
      P7.Shuffle.grouped_transfer (by omega : 1 ≤ L.block.g) hi hc (P7.Stretch.bounds_layer hr hg ha)
        (List.Subset.refl _) hbs
    exact htr.free
  rw [← hwg]
  have within (B : D4.Block d) (hB : B ∈ bs) (v : WWord d)
      (hv : Item.wd v ∈ B.work) : B.span.1 ≤ v.s ∧ v.s ≤ B.span.2 := by
    have h := hok B hB
    have hz := P4.piece_bounds h.gap h.ord hv
    exact ⟨hz.1,(h.ord _ hv).trans hz.2⟩
  have mid : (words b.work).filter see = b.stretch := by
    have he : (words b.work).filter see = words b.work :=
      List.filter_eq_self.mpr fun v hv => decide_eq_true (within b hb v (mem_of_mem_words hv))
    have hmap (vs : List (WWord d)) : words (vs.map Item.wd) = vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => exact congrArg (List.cons v) ih
    rw [he,D4.Block.work,ht,words,List.filterMap_append]
    change words (b.stretch.map Item.wd) ++ [] = b.stretch
    rw [hmap,List.append_nil]
  obtain ⟨l,r,hbs'⟩ := List.append_of_mem hb
  rw [hbs',List.map_append,List.map_cons] at hsep
  have left : (words (l.flatMap D4.Block.work)).filter see = [] := by
    refine List.filter_eq_nil_iff.mpr fun v hv hs => ?_
    obtain ⟨B,hB,hv'⟩ := List.mem_flatMap.mp (mem_of_mem_words hv)
    have h₁ := within B (by rw [hbs']; exact List.mem_append_left _ hB) v hv'
    have h₂ : B.span.2 + L.block.g < b.span.1 :=
      (List.pairwise_append.mp hsep).2.2 _ (List.mem_map_of_mem hB) _ List.mem_cons_self
    have h₃ : b.span.1 ≤ v.s ∧ v.s ≤ b.span.2 := of_decide_eq_true hs
    omega
  have right : (words (r.flatMap D4.Block.work)).filter see = [] := by
    refine List.filter_eq_nil_iff.mpr fun v hv hs => ?_
    obtain ⟨B,hB,hv'⟩ := List.mem_flatMap.mp (mem_of_mem_words hv)
    have h₁ := within B (by rw [hbs']; exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)) v hv'
    have h₂ : b.span.2 + L.block.g < B.span.1 :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hsep).2.1).1 _ (List.mem_map_of_mem hB)
    have h₃ : b.span.1 ≤ v.s ∧ v.s ≤ b.span.2 := of_decide_eq_true hs
    omega
  have app (xs ys : List (Item d)) : words (xs ++ ys) = words xs ++ words ys :=
    List.filterMap_append
  rw [hbs',List.flatMap_append,List.flatMap_cons,app,app,List.filter_append,
    List.filter_append,left,mid,right,List.nil_append,List.append_nil]


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
