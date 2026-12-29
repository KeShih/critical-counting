import CritFPTAS.CA1V2_P16K3_ArrowTerminal

/-! # Optional profiles at fixed degree, continuation and gap

All three counts are preserved under the passage to a free history.
This makes the cost of the time radius explicit on each fibre. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open private Arrow.sum_lift from CritFPTAS.CA1V2_P16K3_ArrowTransfer
open private Arrow.source_witness Arrow.sign_sum Arrow.bound_single from CritFPTAS.CA1V2_P16K3_ArrowPay
namespace Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K P21
open CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => plan hd Q ε h
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
local notation "R₀" => (Real.exp (-4 * s₀) * Real.exp s₀)
local notation "A₀" => SCAn.A20.a20C (PhiConst2.ε0 (D0.layout hd ε))


def sliceBase : ℝ := 2 * A₀ * pref hd ε h

theorem sliceBase_pos : 0 < sliceBase hd ε h :=
  mul_pos (mul_pos (by norm_num) (a20_pos hd ε h)) (pref_pos hd ε h)

def slicePrice (K F : ℝ) (k l G : ℕ) : ℝ :=
  if 1 ≤ k then sliceBase hd ε h * (ν₀ * profileDegree hd ε h K) ^ k *
    (cont hd ε)^l * (Real.exp (-s₀))^G * F else 0

theorem slicePrice_nonneg {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (k l G : ℕ) :
    0 ≤ slicePrice hd ε h K F k l G := by
  have hn : 0 ≤ cont hd ε := (mul_pos (optLRate_pos hd ε) (Real.exp_pos _)).le
  have hν := D0.tube_pos hd ε h
  have hP := profileDegree_nn hd ε h hK
  have hB := sliceBase_pos hd ε h
  unfold slicePrice
  split <;> positivity

private theorem profile_fixed (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (W : P21.Path.Index d x.t × Part d x.t → ℝ)
    (hw : ∀ e, 0 ≤ W e)
    (hS : ∀ e ∈ S, FreeIso L₀ p x e.1 e.2 ∧ e.2.recd.base.tmark = j.val)
    {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ routePrice hd Q ε h 1 (Real.exp (-4 * s₀)) (2 * A₀ * F) k l G z)
    (k₀ l₀ G₀ : ℕ) (hfix : ∀ y ∈ S, y.2.recd.base.kDeg = k₀ ∧
      y.2.recd.base.lCont = l₀ ∧ y.2.recd.base.Gst = G₀) :
    ∑ e ∈ S, (K * replayUnit d) ^ e.2.recd.base.kDeg *
      (Real.exp (2 * s₀ * (pad hd ε e.2.recd.base : ℝ)) * W e) ≤
      slicePrice hd ε h K F k₀ l₀ G₀ := by
  have hF0 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (a20_pos hd ε h).le) hF
  have hslice' := route_slice hd Q ε h p x hr ht j S W hw hS zero_le_one
    (Real.exp_pos (-4 * s₀)).le (le_refl R₀) hF0 hroute
  have hslice (k l G : ℕ) :
      ∑ e ∈ S.filter (fun e =>
          e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧ e.2.recd.base.Gst = G),
        (K * replayUnit d) ^ e.2.recd.base.kDeg *
          (Real.exp (2 * s₀ * (pad hd ε e.2.recd.base : ℝ)) * W e) ≤
        (if 1 ≤ k then
          pref hd ε h * (ν₀ * profileDegree hd ε h K) ^ k *
            (cont hd ε) ^ l * (gapPrice hd ε R₀) ^ G * (2 * A₀ * F)
        else 0) := by
    have hc := pow_nonneg (mul_nonneg hK (replayUnit_pos d).le) k
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hslice' k l G) hc).trans_eq ?_)
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun e he => ?_)
      rw [(mem_filter.mp he).2.1]
    · unfold profileDegree
      split
      · simp only [mul_pow]; ring
      · rw [mul_zero]
  have hs := hslice k₀ l₀ G₀
  rw [filter_true_of_mem hfix] at hs
  have hgap : gapPrice hd ε R₀ = Real.exp (-s₀) := by
    unfold gapPrice
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hgap] at hs
  refine hs.trans_eq ?_
  unfold slicePrice sliceBase
  split <;> ring

variable (p : Par) (x : Instc d)
local notation "X₀" => (Path.Index d x.t × Part d x.t)

private theorem transfer_fixed (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (j : Fin x.t) (S : Finset X₀) (W : X₀ → ℝ) (hw : ∀ e ∈ S, 0 ≤ W e)
    (hS : ∀ y ∈ S, ∃ J, FreeIso L₀ p x y.1 J ∧ J.recd.base.tmark = j.val ∧
      J.recd.base.kDeg = y.2.recd.base.kDeg ∧ J.recd.base.lCont = y.2.recd.base.lCont ∧
      J.recd.base.Gst = y.2.recd.base.Gst ∧ ∀ z, P12.FitsProfile J z → P12.FitsProfile y.2 z)
    {K F : ℝ} (hK : 0 < K) (hF : 0 ≤ F)
    (hroute : ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G, ∀ idx, ∀ T ⊆ S,
      (∀ e ∈ T, e.1 = idx ∧ e.2.recd.base.kDeg = k ∧ e.2.recd.base.lCont = l ∧
        e.2.recd.base.Gst = G ∧ P12.FitsProfile e.2 z) →
      ∑ e ∈ T, W e ≤ fibrePrice hd ε h K F k l G)
    (k₀ l₀ G₀ : ℕ) (hfix : ∀ y ∈ S, y.2.recd.base.kDeg = k₀ ∧
      y.2.recd.base.lCont = l₀ ∧ y.2.recd.base.Gst = G₀) :
    ∑ y ∈ S, W y ≤ slicePrice hd ε h K F k₀ l₀ G₀ := by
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
  refine le_trans ?_ (profile_fixed hd Q ε h p x hr ht j (S.image r) V hV hs'
    hK.le hF ?_ k₀ l₀ G₀ ?_)
  · rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image r) (g := r) (f := W)
      (fun _ hy => mem_image_of_mem _ hy)]
    refine le_of_eq (sum_congr rfl fun e _ => ?_)
    rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (inflation_pos hd ε hK e.2.recd.base.kDeg
      e.2.recd.base.lCont e.2.recd.base.Gst).ne').symm
  · intro k l G z hz idx T _ ht'
    have ha : ∑ e ∈ T, V e =
        (∑ y ∈ S.filter (fun y => r y ∈ T), W y) / inflation hd ε K k l G := by
      rw [← Arrow.sum_lift S T r W,sum_div]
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

  · intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨_,_,hk,hl,hg,_⟩ := hr' y hy
    obtain ⟨hk',hl',hg'⟩ := hfix y hy
    exact ⟨hk.trans hk',hl.trans hl',hg.trans hg'⟩

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)

section
variable (M : Fin (x.t+1) → ℝ)
local notation "V₀" => (dartWeight hd Q ε h p x w η M)
local notation "J₀" => (frontMajor hd Q ε h p x w η M)

theorem source_slice (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hm : ∀ i, 0 < M i) (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀)
    (hq₁ : q₀ ≤ Real.exp (s₀ / 128)) {K F : ℝ} (hK : 0 < K) (hF : 0 ≤ F)
    (hfront : ∀ j : Fin x.t, ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G,
      ∀ S : Finset X₀, (∀ y ∈ S, Source L₀ p x w y ∧ P12.FitsProfile y.2 z ∧
        y.2.recd.base.tmark = j.val) →
      Set.InjOn (fun y : X₀ => (D4.rows y.2.recd).dropLast) ↑S →
      ∑ y ∈ S, J₀ y.2.recd ≤ K ^ k * Real.exp (-4 * s₀ * G))
    (q : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd q)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h q.1) *
      rowMajor hd Q ε h p x w η M (y.2.recd,q) ≤ F)
    (k₀ l₀ G₀ : ℕ) (hfix : ∀ y ∈ S, y.2.recd.base.kDeg = k₀ ∧
      y.2.recd.base.lCont = l₀ ∧ y.2.recd.base.Gst = G₀) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ slicePrice hd ε h K F k₀ l₀ G₀ := by
  rcases S.eq_empty_or_nonempty with he | ⟨e,he⟩
  · rw [he,sum_empty]
    exact slicePrice_nonneg hd ε h hK.le hF _ _ _
  have hp (y) (hy : y ∈ S) := source_pivot hd Q ε h p x w hr (hS y hy).1 (hS y hy).2
  let j : Fin x.t := ⟨q.1.pos,(hp e he).2⟩
  refine transfer_fixed hd Q ε h p x hr ht j S (fun y => V₀ q₀ a (canonPart L₀ p y.2))
    (fun _ _ => dartWeight_nonneg hd Q ε h p x w η M q₀ a hm hq₀ _) ?_ hK hF ?_ k₀ l₀ G₀ hfix
  · intro y hy
    obtain ⟨J,hJ,hj,hJ'⟩ := Arrow.source_witness hd Q ε h p x w (hS y hy).1
    exact ⟨J,hJ,hj.trans (hp y hy).1,hJ'⟩
  intro k l G z hz idx T hT hu
  have hmenu := Arrow.sign_sum hd Q ε h p x w η M hr hfront j hz q idx T
    (fun y hy => hS y (hT hy)) hu (fun y hy => (hp y (hT hy)).1)
  have hb := backbone_nonneg hd ε h k l G
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmenu (mul_nonneg hb hF))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have hmj := Arrow.bound_single hd Q ε h p x w η M hr ht hm q₀ a hq₀ hq₁ q y
    (hS y (hT hy)) (ha y (hT hy)) (hf y (hT hy))
  obtain ⟨-,hk,hl,hg,-⟩ := hu y hy
  rw [hk,hl,hg] at hmj
  exact hmj

end

local notation "α₀" => (Multi.scale hd ε h / 4)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "K₀" => (frontMass hd ε h)

theorem sources_slice_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    {F : ℝ} (hF : 0 ≤ F) (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h e.1) *
      rowMajor hd Q ε h p x w η M₀ (y.2.recd,e) ≤ F)
    (k₀ l₀ G₀ : ℕ) (hfix : ∀ y ∈ S, y.2.recd.base.kDeg = k₀ ∧
      y.2.recd.base.lCont = l₀ ∧ y.2.recd.base.Gst = G₀) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ slicePrice hd ε h K₀ F k₀ l₀ G₀ := by
  have hα : 0 < α₀ := div_pos (Multi.scale_pos hd ε h) (by norm_num)
  refine source_slice hd Q ε h p x w η M₀ hr ht (Multi.Signal.divisor_pos hd Q ε h p x w η)
    q₀ a hq₀ hq₁ (frontMass_pos hd ε h) hF ?_ e S hS ha hf k₀ l₀ G₀ hfix
  intro j k l G z hz T hT hi
  refine frontMajor_sum hd Q ε h p x w η M₀ α₀ hα hr hw
    hs (marker_divisor hd Q ε h p x w η) j hz T Prod.snd ?_ hi
  intro y hy
  obtain ⟨⟨_,_,c,hc,ho,hI,hsrc⟩,hf',hj⟩ := hT y hy
  exact ⟨c,hc,ho,hI,hsrc _ hI,hf',hj⟩

theorem sources_slice (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    {F : ℝ} (hF : 0 ≤ F) (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h e.1) *
      rowMajor hd Q ε h p x w η M₀ (y.2.recd,e) ≤ F)
    (k₀ l₀ G₀ : ℕ) (hfix : ∀ y ∈ S, y.2.recd.base.kDeg = k₀ ∧
      y.2.recd.base.lCont = l₀ ∧ y.2.recd.base.Gst = G₀) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ slicePrice hd ε h K₀ F k₀ l₀ G₀ := by
  exact sources_slice_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw) hs
    q₀ a hq₀ hq₁ hF e S hS ha hf k₀ l₀ G₀ hfix

local notation "g₀" => (D0.gap d s₀)
def sliceConst (ω : ℝ) : ℝ :=
  3 * sliceBase hd ε h * profileDegree hd ε h K₀ *
    Real.exp (ω * ((g₀ + 2:ℕ) : ℝ)) / 2

theorem sliceConst_nn (ω : ℝ) : 0 ≤ sliceConst hd ε h ω :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sliceBase_pos hd ε h).le)
    (profileDegree_nn hd ε h (frontMass_pos hd ε h).le)) (Real.exp_pos _).le) zero_le_two

#print axioms sliceBase_pos
#print axioms slicePrice_nonneg
#print axioms profile_fixed
#print axioms transfer_fixed
#print axioms source_slice
#print axioms sources_slice_bare
#print axioms sources_slice
#print axioms sliceConst_nn

end Arrow
end CritFPTAS.CA1V2J.P16.P16K3
end
