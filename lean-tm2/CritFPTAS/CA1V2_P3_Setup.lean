import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Intervals
import CritFPTAS.CA1V2_P3_Recipes
import CritFPTAS.CA1V2_P3_Transport

/-! # P3. Transport of initial work lists, including permanent obstacles -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3
variable {d t g a b i j n R : ℕ} {C : Cut} {r : Recipe d t} {P Pi : Finset ℕ} {z : D2.Span}

abbrev blockers (t : ℕ) (Pi : Finset ℕ) := insert 0 (insert t Pi)
abbrev seed (g R : ℕ) (Pi : Finset ℕ) (r : Recipe d t) := beginReplay g R Pi r.src

theorem span_fit (h : C.accepts g a (seed g R Pi r))
    (hz : z ∈ spans g t (support R r.src ∪ blockers t Pi)) :
    C.away g z.1 z.2 ∨ C.i+a ≤ z.1 ∧ z.2 ≤ C.j+a ∧ Disjoint (blockers t Pi) (Icc z.1 z.2) := by
  have hf := h.1 _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  change C.fits g a (item R r.src (blockers t Pi) z) at hf
  rw [item] at hf
  split at hf
  · rename_i hd
    exact hf.imp_right fun he => ⟨he.1,he.2.1,hd⟩
  · exact Or.inl (hf.resolve_right (fun he => Bool.noConfusion he.2.2))

theorem containing_span {U : Finset ℕ} (hi : i ∈ U) (ht : i ≤ t) (g : ℕ) :
    ∃ z ∈ spans g t U, i ∈ Icc z.1 z.2 :=
  exists_interval (mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi,i,hi,le_rfl,le_rfl,by omega⟩)

theorem blocked (h : C.accepts g a (seed g R Pi r)) (hp : ∀ i ∈ Pi, i ≤ t) :
    ∀ i ∈ blockers t Pi, C.away g i i := by
  intro i hi
  have ht : i ≤ t := by
    rcases mem_insert.mp hi with h|h
    · omega
    rcases mem_insert.mp h with h|h
    · omega
    exact hp _ h
  obtain ⟨z,hz,hm⟩ := containing_span (mem_union_right (support R r.src) hi) ht g
  have he := (span_fit h hz).resolve_right (fun hh => disjoint_left.mp hh.2.2 hi hm)
  rw [mem_Icc] at hm
  unfold away at *
  omega

theorem ready_of_accepts (h : C.accepts g a (seed g R Pi r)) (hr : r.Valid) :
    Recipe.Ready C g R a r := by
  refine ⟨hr,?_,h.2⟩
  intro i hi
  obtain ⟨z,hz,hm⟩ := containing_span (mem_union_left (blockers t Pi) hi) (support_bound hr.mem i hi) g
  rw [mem_Icc] at hm
  have he := span_fit h hz
  unfold away at he
  unfold site
  omega

theorem full_safe (h : Recipe.Ready C g R a r) (hp : ∀ i ∈ P, C.away g i i) :
    ∀ i ∈ support R r.src ∪ P, C.site g a i := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h.safe _ hi
  · have := hp i hi
    unfold away at this
    unfold site
    omega

namespace Motion
variable (M : Motion C g t a b)

include M in
theorem accepts_of_ready (h : Recipe.Ready C g R a r) (hp : ∀ i ∈ blockers t Pi, C.away g i i) :
    C.accepts g a (seed g R Pi r) := by
  refine ⟨?_,h.cen⟩
  intro x hx
  change x ∈ (spans g t (support R r.src ∪ blockers t Pi)).map (item R r.src (blockers t Pi)) at hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have hh : C.away g z.1 z.2 ∨ C.i+a ≤ z.1 ∧ z.2 ≤ C.j+a := by
    have := M.span_band (full_safe h hp) hz
    unfold band at this
    unfold away
    tauto
  rcases hh with hh|hh
  · left; unfold item; split <;> exact hh
  · have hd : Disjoint (blockers t Pi) (Icc z.1 z.2) := by
      refine disjoint_left.mpr ?_
      intro i hi he
      have := hp _ hi
      have := M.src
      rw [mem_Icc] at he
      unfold away at *
      omega
    rw [item,if_pos hd]
    exact Or.inr ⟨hh.1,hh.2,rfl⟩

theorem full_image (h : Recipe.Ready C g R a r) (hR : 1 ≤ R) (hp : ∀ i ∈ P, C.away g i i) :
    support R (M.change r).src ∪ P = (support R r.src ∪ P).image M.pos := by
  have he : P.image M.pos = P := by
    have h₁ : P.image M.pos = P.image id := image_congr (fun i hi => M.fixed (hp _ hi))
    simpa using h₁
  rw [image_union,he,M.support_image h hR]

theorem degree_span (h : Recipe.Ready C g R a r) (hR : 1 ≤ R) (hb : C.band g a z.1 z.2)
    (ho : z.1 ≤ z.2) : degreeAt R (M.change r).src (M.span z) = degreeAt R r.src z := by
  have he (c : Bool) :
      (∑ k : Fin t with k.val ∈ Icc (M.pos z.1) (M.pos z.2),
        (axisLabels (row (M.change r).src k) c).card) =
      ∑ k : Fin t with k.val ∈ Icc z.1 z.2, (axisLabels (row r.src k) c).card := by
    rw [sum_filter,sum_filter,← Equiv.sum_comp M.owner]
    simp only [Recipe.row_src,owner_val,M.interval hb ho,side]
  simp only [degreeAt,span,M.raw_image h hR,filter_image,M.bit_pivot,M.interval hb ho,
    card_image_of_injective _ (M.bit_inj R)]
  exact Prod.ext rfl (Prod.ext (he false) (he true))

theorem center (h : Recipe.Ready C g R a r) (i : Fin t) :
    M.owner i ∈ r.cen ↔ i ∈ r.cen := by
  constructor
  · intro hi
    have he := M.owner.injective (M.fix_owner (h.cen _ hi))
    rwa [he] at hi
  · intro hi; rwa [M.fix_owner (h.cen _ hi)]

theorem disjoint_span (hb : C.band g a z.1 z.2) (ho : z.1 ≤ z.2) (hp : ∀ i ∈ P, C.away g i i) :
    Disjoint P (Icc (M.pos z.1) (M.pos z.2)) ↔ Disjoint P (Icc z.1 z.2) := by
  simp only [disjoint_left]
  exact forall_congr' fun i => forall_congr' fun hi => not_congr (by
    have := M.interval hb ho i
    rwa [M.fixed (hp _ hi)] at this)

end Motion


namespace Motion
variable (M : Motion C g t 0 1)

theorem offset_pos (hs : C.site g 0 i) : M.pos i = i+C.offset i := by
  have := M.shape hs
  unfold offset
  split <;> omega

theorem offset_segment (hb : C.band g 0 i j) (hl : i ≤ n) (hr : n ≤ j) :
    M.pos n = n+C.offset i := by
  have := M.offset_pos (M.segment hb le_rfl (hl.trans hr)).1
  have := (M.segment hb hl hr).2
  omega

theorem last_state (r : Recipe d t) (hb : C.band g 0 i j) (ho : i ≤ j) (ht : j ≤ t) :
    lastState (M.change r).src (M.pos j) = shSt (C.offset i) (lastState r.src j) := by
  have he := M.offset_segment hb ho le_rfl
  rcases Nat.eq_or_lt_of_le ht with rfl|hj
  · simp [lastState,shSt,M.last] at he ⊢
    omega
  · have hr : row (M.change r).src ⟨M.pos j,M.lt hj⟩ = row r.src ⟨j,hj⟩ := by
      change row (M.change r).src (M.owner ⟨j,hj⟩) = _
      simp
    simp only [lastState,dif_pos (M.lt hj),dif_pos hj,hr]
    split <;> simp only [shSt,shS,he]

theorem free_word (h : Recipe.Ready C g R 0 r) (hR : 1 ≤ R) (hb : C.band g 0 z.1 z.2)
    (ho : z.1 ≤ z.2) (ht : z.2 ≤ t) :
    freeWord R (M.change r).src (M.span z) = shW (C.offset z.1) (freeWord R r.src z) := by
  have hm : (∃ k ∈ (M.change r).src.centered, k.val ∈ Icc (M.pos z.1) (M.pos z.2)) ↔
      ∃ k ∈ r.src.centered, k.val ∈ Icc z.1 z.2 := by
    rw [M.owner.surjective.exists]
    simp only [show (M.change r).src.centered = r.cen from rfl,show r.src.centered = r.cen from rfl,
      M.center h,owner_val,M.interval hb ho]
  simp only [freeWord,M.degree_span h hR hb ho,shW,shR,List.map_nil]
  simp only [span,M.last_state r hb ho ht,hm]
  simp only [M.offset_segment hb le_rfl ho,
    M.offset_segment hb ho le_rfl,show z.2+C.offset z.1+1-(z.1+C.offset z.1) = z.2+1-z.1 by omega]

theorem work_list (h : Recipe.Ready C g R 0 r) (hR : 1 ≤ R)
    (hp : ∀ i ∈ blockers t Pi, C.away g i i) :
    (seed g R Pi (M.change r)).work = (seed g R Pi r).work.map C.move := by
  let P := blockers t Pi
  change (spans g t (support R (M.change r).src ∪ P)).map (item R (M.change r).src P) =
    ((spans g t (support R r.src ∪ P)).map (item R r.src P)).map C.move
  rw [M.full_image h hR hp,M.spans_image (full_safe h hp),List.map_map,List.map_map]
  apply List.map_congr_left
  intro z hz
  have hb := M.span_band (full_safe h hp) hz
  have ho := (mem_spans.mp hz).ord
  have hd : Disjoint P (Icc (M.span z).1 (M.span z).2) ↔ Disjoint P (Icc z.1 z.2) :=
    M.disjoint_span hb ho hp
  simp only [Function.comp_apply,item,hd]
  split
  · exact congrArg Item.wd (M.free_word h hR hb ho (mem_spans.mp hz).le)
  · change Item.ob (d := d) (M.pos z.1) (M.pos z.2) [] =
      Item.ob (z.1+C.offset z.1) (z.2+C.offset z.1) []
    rw [M.offset_segment hb le_rfl ho,M.offset_segment hb ho le_rfl]

end Motion
end CritFPTAS.CA1V2J.P3.Cut
end
