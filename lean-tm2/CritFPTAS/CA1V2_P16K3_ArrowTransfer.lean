import CritFPTAS.CA1V2_P16K3_ArrowFibres

/-! # Profile sums over records with shared histories -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

private theorem sum_lift {α : Type} [DecidableEq α] (S U : Finset α) (r : α → α) (W : α → ℝ) :
    ∑ e ∈ U, ∑ y ∈ S.filter (fun y => r y = e), W y =
      ∑ y ∈ S.filter (fun y => r y ∈ U), W y := by
  rw [← sum_fiberwise_of_maps_to (s := S.filter (fun y => r y ∈ U))
    (t := U) (g := r) (f := W) (fun _ hy => (mem_filter.mp hy).2)]
  refine sum_congr rfl fun e he => sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter]
  exact ⟨fun ⟨hy,hh⟩ => ⟨⟨hy,hh.symm ▸ he⟩,hh⟩,fun h => ⟨h.1.1,h.2⟩⟩

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => plan hd Q ε h
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
variable (p : Par) (x : Instc d)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)

theorem profile_transfer (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset X₀) (W : X₀ → ℝ) (hw : ∀ e ∈ S, 0 ≤ W e)
    (hS : ∀ y ∈ S, ∃ J, FreeIso L₀ p x y.1 J ∧ J.recd.base.tmark = j.val ∧
      J.recd.base.kDeg = y.2.recd.base.kDeg ∧ J.recd.base.lCont = y.2.recd.base.lCont ∧
      J.recd.base.Gst = y.2.recd.base.Gst ∧ ∀ z, P12.FitsProfile J z → P12.FitsProfile y.2 z)
    {K F : ℝ} (hK : 0 < K) (hF : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ fibrePrice hd ε h K F k l G)
    (hTube : ν₀ * profileDegree hd ε h K ≤ 1 / 2) :
    ∑ y ∈ S, W y ≤ profilePrice hd ε h K * ν₀ * F := by
  let r (y : X₀) : X₀ := (y.1, if hy : y ∈ S then (hS y hy).choose else y.2)
  have hr' (y : X₀) (hy : y ∈ S) :
      FreeIso L₀ p x (r y).1 (r y).2 ∧ (r y).2.recd.base.tmark = j.val ∧
      (r y).2.recd.base.kDeg = y.2.recd.base.kDeg ∧
      (r y).2.recd.base.lCont = y.2.recd.base.lCont ∧
      (r y).2.recd.base.Gst = y.2.recd.base.Gst ∧
      ∀ z, P12.FitsProfile (r y).2 z → P12.FitsProfile y.2 z := by
    simp only [r,dif_pos hy]
    exact (hS y hy).choose_spec
  let A (e : X₀) := inflation hd ε K e.2.recd.base.kDeg e.2.recd.base.lCont e.2.recd.base.Gst
  let V (e : X₀) := (∑ y ∈ S.filter (fun y => r y = e), W y) / A e
  have hV (e : X₀) : 0 ≤ V e :=
    div_nonneg (sum_nonneg fun y hy => hw y (mem_filter.mp hy).1)
      (inflation_pos hd ε hK _ _ _).le
  have hs' : ∀ e ∈ S.image r, FreeIso L₀ p x e.1 e.2 ∧ e.2.recd.base.tmark = j.val := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact ⟨(hr' y hy).1,(hr' y hy).2.1⟩
  refine le_trans ?_ (profile_series hd Q ε h p x hr ht j (S.image r) V hV hs'
    hK.le hF ?_ hTube)
  · rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image r) (g := r) (f := W)
      (fun _ hy => mem_image_of_mem _ hy)]
    refine le_of_eq (sum_congr rfl fun e _ => ?_)
    rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (inflation_pos hd ε hK e.2.recd.base.kDeg
      e.2.recd.base.lCont e.2.recd.base.Gst).ne').symm
  · intro k l G z hz idx T _ ht'
    have ha : ∑ e ∈ T, V e =
        (∑ y ∈ S.filter (fun y => r y ∈ T), W y) / inflation hd ε K k l G := by
      rw [← sum_lift S T r W,sum_div]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨_,hk,hl,hg,_⟩ := ht' e he
      unfold V A
      rw [hk,hl,hg]
    rw [ha, div_le_iff₀ (inflation_pos hd ε hK k l G)]
    refine le_trans (hroute k l G z hz idx _ (filter_subset _ _) ?_) (fibrePrice_le hd Q ε h hK.le hF hz)
    intro y hy
    obtain ⟨hys,hyt⟩ := mem_filter.mp hy
    obtain ⟨_,_,hk',hl',hg',hfit⟩ := hr' y hys
    obtain ⟨hidx,hk,hl,hg,hz'⟩ := ht' (r y) hyt
    exact ⟨hidx,hk'.symm.trans hk,hl'.symm.trans hl,hg'.symm.trans hg,hfit z hz'⟩

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
