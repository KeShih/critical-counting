import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Motion

/-! # P3. The canonical initial intervals under a cut permutation -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut.Motion
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3
variable {t g a b i j n : ℕ} {C : Cut} (M : Motion C g t a b)
  {U P : Finset ℕ} {z : D2.Span}

def span (z : D2.Span) : D2.Span := (M.pos z.1,M.pos z.2)

theorem covered (hu : ∀ i ∈ U, C.site g a i) (hn : n ∈ closeSet g t U) :
    C.site g a n ∧ M.pos n ∈ closeSet g t (U.image M.pos) := by
  obtain ⟨ht,i,hi,j,hj,h₁,h₂,h₃⟩ := mem_filter.mp hn
  have hi' := hu _ hi
  have hj' := hu _ hj
  have ha := M.src
  have hh := M.ok.1
  have hs : C.site g a n := by unfold site at *; omega
  have hnt : M.pos n ≤ t := by
    rw [mem_range] at ht
    rcases Nat.eq_or_lt_of_le (show n ≤ t by omega) with rfl|hlt
    · exact M.last.le
    · exact (M.lt hlt).le
  exact ⟨hs,mem_filter.mpr ⟨mem_range.mpr (by omega),_,mem_image_of_mem M.pos hi,
    _,mem_image_of_mem M.pos hj,(M.order hi' hs).1.mpr h₁,(M.order hs hj').1.mpr h₂,
    (M.order hj' hi').2.mpr h₃⟩⟩

theorem range_ok (hu : ∀ i ∈ U, C.site g a i) :
    ∀ i ∈ U.image M.pos, C.site g b i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact M.maps (hu _ hj)

include M in
theorem span_band (hu : ∀ i ∈ U, C.site g a i) (hz : z ∈ spans g t U) : C.band g a z.1 z.2 :=
  M.connected (mem_spans.mp hz).ord fun _ hn => (M.covered hu ((mem_spans.mp hz).fill hn)).1

theorem undo_image : (U.image M.pos).image M.rev.pos = U := by
  simp [image_image]

theorem map_span (hu : ∀ i ∈ U, C.site g a i) (hz : z ∈ spans g t U) :
    M.span z ∈ spans g t (U.image M.pos) := by
  have hb := M.span_band hu hz
  have h := mem_spans.mp hz
  have ho := h.ord
  have hi := (M.segment hb le_rfl ho).1
  have hj := (M.segment hb ho le_rfl).1
  have hg := M.gap
  rw [mem_spans]
  refine ⟨(M.order hi hj).1.mpr ho,?_,?_,?_⟩
  · intro n hn
    obtain ⟨n,rfl⟩ := M.pos.surjective n
    exact (M.covered hu (h.fill ((M.interval hb ho n).mp hn))).2
  · change M.pos z.1 = 0 ∨ M.pos z.1 - 1 ∉ _
    by_cases h₀ : z.1 = 0
    · left
      rw [h₀,M.zero]
    · right
      intro hn
      have hp : M.pos z.1 ≠ 0 := fun he => h₀ (M.pos.injective (he.trans M.zero.symm))
      obtain ⟨hs,hc⟩ := M.rev.covered (M.range_ok hu) hn
      have ht := M.rev.close hs (M.maps hi) (by omega) (by omega)
      rw [rev_pos,Equiv.symm_apply_apply] at ht
      rw [undo_image,rev_pos,show M.pos.symm (M.pos z.1 - 1) = z.1-1 by omega] at hc
      exact h.pred.resolve_left h₀ hc
  · change M.pos z.2+1 ∉ _
    intro hn
    obtain ⟨hs,hc⟩ := M.rev.covered (M.range_ok hu) hn
    have ht := M.rev.close hs (M.maps hj) (by omega) (by omega)
    rw [rev_pos,Equiv.symm_apply_apply] at ht
    rw [undo_image,rev_pos,show M.pos.symm (M.pos z.2+1) = z.2+1 by omega] at hc
    exact h.succ hc

theorem spans_image (hu : ∀ i ∈ U, C.site g a i) :
    spans g t (U.image M.pos) = (spans g t U).map M.span := by
  have hnd : ((spans g t U).map M.span).Nodup := (nodup_spans ..).map (by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [span] using h)
  have hp : (spans g t (U.image M.pos)).Perm ((spans g t U).map M.span) := by
    apply List.perm_ext_iff_of_nodup (nodup_spans ..) hnd |>.mpr
    intro z
    rw [List.mem_map]
    constructor
    · intro hz
      have hm := M.rev.map_span (M.range_ok hu) hz
      rw [undo_image] at hm
      exact ⟨_,hm,by simp [span]⟩
    · rintro ⟨z,hz,rfl⟩
      exact M.map_span hu hz
  have sorted (U) : (spans g t U).Pairwise (fun z y => z.1 < y.1) := by
    unfold spans
    rw [List.pairwise_map]
    exact (runStarts _).sortedLT_sort.pairwise
  refine hp.eq_of_pairwise (le := fun x y => x.1 < y.1) (fun x y _ _ h₁ h₂ => False.elim (Nat.lt_asymm h₁ h₂))
    (sorted _) ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (sorted U)
  intro x y hx hy h
  have hf (z) (hz : z ∈ spans g t U) := (M.segment (M.span_band hu hz) le_rfl (mem_spans.mp hz).ord).1
  exact lt_of_not_ge (fun hn => Nat.not_le_of_lt h ((M.order (hf y hy) (hf x hx)).1.mp hn))
