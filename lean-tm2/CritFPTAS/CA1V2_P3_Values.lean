import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Setup

/-! # P3. Transport of the initial free and frozen tables -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut.Motion
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3 AH.N.RD8S
variable {d m t g i j n R k : ℕ} {C : Cut} {r : Recipe d t} {P Pi : Finset ℕ} {z : D2.Span}
  (M : Motion C g t 0 1) (Q : Quadrature d m) (e : Draw d m t)

theorem row_weight (h : Recipe.Ready C g R 0 r) (l : Fin t) (hl : M.pos l.val = l.val+k)
    (xs : List (Side d)) (σ : Spins d) :
    rowWeight Q (M.change r).src e (xs.map (shS k)) σ (M.owner l) =
    rowWeight Q r.src e xs (pull k σ) l := by
  have hs : Function.Injective (shS (d := d) k) := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    simp [shS]
  have he (j : Fin (d-1)) :
      (⟨M.pos l.val,j⟩ : Side d) ∈ xs.map (shS k) ↔ (⟨l.val,j⟩ : Side d) ∈ xs := by
    rw [hl]
    exact List.mem_map_of_injective (a := ⟨l.val,j⟩) (l := xs) hs
  have hw := mean_slot Q (r.side l) (slotL (e l).1) (slotL (e (M.owner l)).1)
  simp only [rowWeight,Recipe.row_src,owner_val,side,show (M.change r).src.centered = r.cen from rfl,
    show r.src.centered = r.cen from rfl,M.center h,he,hw]
  by_cases hc : l ∈ r.cen
  · have hf := M.fix_owner (h.cen _ hc)
    simp only [hf,hl,pull]
  · simp only [if_neg hc,hl,pull]

theorem arm_weight (h : Recipe.Ready C g R 0 r) (l : Fin t) (hl : M.pos l.val = l.val+k)
    (ys : List (ℕ × FM)) (σ : Spins d) :
    armWeight (M.change r).src (ys.map (shF k)) σ (M.owner l) =
    armWeight r.src ys (pull k σ) l := by
  have hf : Function.Injective (shF k) := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    simp [shF]
  have he : (M.pos l.val, FM.F) ∈ ys.map (shF k) ↔ (l.val, FM.F) ∈ ys := by
    rw [hl]
    exact List.mem_map_of_injective (a := (l.val, FM.F)) (l := ys) hf
  have ht : M.pos l.val + 1 < t ↔ l.val + 1 < t := by
    by_cases h₁ : l.val < C.i ∨ C.j+1 < l.val
    · rw [M.outside _ h₁]
    · have h₂ := M.rev.outside (M.pos l.val)
      rw [rev_pos,Equiv.symm_apply_apply] at h₂
      have := M.ok.2.2
      have := M.gap
      omega
  have ha (v : ℕ) (hv : r.arm l = some v) :
      ∃ u, M.changeArm (some v) = some u ∧
        armVal d σ.a (M.pos l.val) u = armVal d (pull k σ).a l.val v := by
    rcases v with _|_|v
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · obtain ⟨hv',hb⟩ := h.arm_span M hv
      have hh := (M.segment hb hv'.le le_rfl).2
      refine ⟨M.pos v+2,rfl,?_⟩
      rw [armVal,armVal,if_pos (by omega),if_pos hv',show M.pos l.val-M.pos v = l.val-v by omega,
        show M.pos v = v+k by omega]
      rfl
  simp only [armWeight,show (M.change r).src.transition = (M.change r).arm from rfl,
    show r.src.transition = r.arm from rfl,arm,owner_val,he]
  rcases hv : r.arm l with _|v
  · simp [changeArm,transitionVal]
  · obtain ⟨u,hu,he⟩ := ha v hv
    simp only [hu,transitionVal,owner_val,ht,he]
    simp only [hl,pull,show l.val+k+1 = l.val+1+k by omega]

theorem table (h : Recipe.Ready C g R 0 r) (hb : C.band g 0 z.1 z.2)
    (ho : z.1 ≤ z.2) (xs : List (Side d)) (ys : List (ℕ × FM)) (σ : Spins d) :
    initialTable Q (M.change r).src e (M.span z) (xs.map (shS (C.offset z.1)))
        (ys.map (shF (C.offset z.1))) σ =
      initialTable Q r.src e z xs ys (pull (C.offset z.1) σ) := by
  have prod_eq (f f' : Fin t → ℝ) (he : ∀ l : Fin t, M.pos l.val = l.val+C.offset z.1 →
      f' (M.owner l) = f l) :
      (∏ l : Fin t with l.val ∈ Icc (M.pos z.1) (M.pos z.2), f' l) =
        ∏ l : Fin t with l.val ∈ Icc z.1 z.2, f l := by
    rw [prod_filter,prod_filter,← Equiv.prod_comp M.owner]
    refine prod_congr rfl fun l _ => ?_
    simp only [owner_val,M.interval hb ho]
    split
    · rename_i hl
      exact he _ (M.offset_segment hb (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
    · rfl
  have hi : (if M.pos z.1 = 0 then initialVal d (σ.a 0) (M.change r).src.initial else 1) =
      if z.1 = 0 then initialVal d ((pull (C.offset z.1) σ).a 0) r.src.initial else 1 := by
    by_cases hz : z.1 = 0
    · have he := M.offset_segment hb le_rfl ho
      have hp : M.pos z.1 = 0 := by rw [hz,M.zero]
      rw [if_pos hp,if_pos hz,show C.offset z.1 = 0 by omega]
      rfl
    · have hp : M.pos z.1 ≠ 0 := fun hh => hz (M.pos.injective (hh.trans M.zero.symm))
      rw [if_neg hp,if_neg hz]
  simp only [initialTable,span]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) hi (prod_eq _ _ fun l hl => M.arm_weight h l hl ys σ))
    (prod_eq _ _ fun l hl => M.row_weight Q e h l hl xs σ)


private theorem no_witness (hp : ∀ i ∈ P, C.away g i i)
    (hl : C.i ≤ z.1) (hr : z.2 ≤ C.j+1) : witOf g P z = none := by
  rw [witOf,dif_neg]
  rintro ⟨i,hi⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have ha := hp _ hi
  unfold away at ha
  unfold InEnl at he
  omega

theorem witness (hp : ∀ i ∈ P, C.away g i i) (hb : C.band g 0 z.1 z.2) (ho : z.1 ≤ z.2) :
    witOf g P (M.span z) = witOf g P z ∧ ((witOf g P z).isSome → C.offset z.1 = 0) := by
  have hs : M.span z = (z.1+C.offset z.1,z.2+C.offset z.1) := by
    rw [span,M.offset_segment hb le_rfl ho,M.offset_segment hb ho le_rfl]
  by_cases he : C.offset z.1 = 0
  · simp [hs,he]
  · have h₁ := he
    unfold offset at h₁
    split at h₁
    · unfold band at hb
      have := no_witness (z := z) hp (by omega) (by omega)
      have h₂ := no_witness (z := M.span z) hp (by rw [hs]; dsimp; unfold offset; split <;> omega)
        (by rw [hs]; dsimp; unfold offset; split <;> omega)
      simp [this,h₂]
    · contradiction

theorem frozen (h : Recipe.Ready C g R 0 r) (hR : 1 ≤ R)
    (hp : ∀ i ∈ blockers t Pi, C.away g i i) :
    (initial Q e (seed g R Pi (M.change r))).frozen = (initial Q e (seed g R Pi r)).frozen := by
  let U := insert 0 (insert t (support R r.src))
  let P := blockers t Pi
  have hu : ∀ i ∈ U, C.site g 0 i := by
    intro i hi
    apply full_safe h hp
    simp only [U,mem_insert] at hi
    simp only [blockers,mem_insert,mem_union]
    tauto
  have hm : insert 0 (insert t (support R (M.change r).src)) = U.image M.pos := by
    simp [U,M.support_image h hR]
  have hf : fixedSpans g t P (support R (M.change r).src) =
      (fixedSpans g t P (support R r.src)).map M.span := by
    rw [fixedSpans,hm,M.spans_image hu,List.filter_map,fixedSpans]
    congr 1
    apply List.filter_congr
    intro z hz
    exact congrArg Option.isSome (M.witness hp (M.span_band hu hz) (mem_spans.mp hz).ord).1
  let f (s : Source d t) (z : D2.Span) := (z,initialTable Q s e z [] [])
  change (fixedSpans g t P (support R (M.change r).src)).map (f (M.change r).src) =
    (fixedSpans g t P (support R r.src)).map (f r.src)
  rw [hf,List.map_map]
  apply List.map_congr_left
  intro z hz
  obtain ⟨hz,hw⟩ := List.mem_filter.mp hz
  have ho := (mem_spans.mp hz).ord
  have hb := M.span_band hu hz
  have he := (M.witness hp hb ho).2 hw
  refine Prod.ext ?_ ?_
  · change M.span z = z
    rw [span,M.offset_segment hb le_rfl ho,M.offset_segment hb ho le_rfl,he]
    rfl
  · funext σ
    have := M.table Q e h hb ho [] [] σ
    rw [he] at this
    exact this

theorem related (h : Recipe.Ready C g R 0 r) (hR : 1 ≤ R)
    (hp : ∀ i ∈ blockers t Pi, C.away g i i) :
    C.Related (initial Q e (seed g R Pi r)) (initial Q e (seed g R Pi (M.change r))) := by
  refine ⟨M.work_list h hR hp,M.frozen Q e h hR hp,?_⟩
  intro v hv σ
  let P := blockers t Pi
  change Item.wd v ∈ (spans g t (support R r.src ∪ P)).map (item R r.src P) at hv
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
  have hb := M.span_band (full_safe h hp) hz
  have ho := (mem_spans.mp hz).ord
  unfold item at he
  split at he
  · have hh := Item.wd.inj he
    subst v
    let st := (freeWord R r.src z).st
    change initialTable Q (M.change r).src e (z.1+C.offset z.1,z.2+C.offset z.1)
      (keptSides (shSt (C.offset z.1) st)) (keptForward (shSt (C.offset z.1) st)) σ = _
    rw [keptS,keptF,← M.offset_segment hb le_rfl ho,← M.offset_segment hb ho le_rfl]
    exact M.table Q e h hb ho (keptSides st) (keptForward st) σ
  · contradiction

end CritFPTAS.CA1V2J.P3.Cut.Motion
end
