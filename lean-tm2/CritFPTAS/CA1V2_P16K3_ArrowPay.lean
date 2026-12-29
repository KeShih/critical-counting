import CritFPTAS.CA1V2_P16K3_ArrowTransfer
import CritFPTAS.CA1V2_P16K3_ArrowCopy
import CritFPTAS.CA1V2_P16K3_ArrowBackbone
import CritFPTAS.CA1V2_P16K3_ArrowSourceInj
import CritFPTAS.CA1V2_P16K3_ArrowFront

/-! # Optional rows at one fixed terminal incidence

Only the front rows and the determinant sign can vary at fixed
source and terminal. Both signs are counted before the profile sum.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t + 1) → ℝ)
local notation "L₀" => plan hd Q ε h
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
local notation "X₀" => (Path.Index d x.t × Part d x.t)
local notation "V₀" => (dartWeight hd Q ε h p x w η M)
local notation "J₀" => (frontMajor hd Q ε h p x w η M)

theorem source_pivot (hr : 1 ≤ p.R) {y : X₀} {q : D4.Inc d}
    (hy : Source L₀ p x w y) (hq : Terminal y.2.recd q) :
    y.2.recd.base.tmark = q.1.pos ∧ q.1.pos < x.t := by
  obtain ⟨hi,⟨B,hB,he⟩,c,hc,ho,hI,-⟩ := hy
  have hp := (hc.terminal_shape ho hI hq).1
  obtain ⟨v,ht,hv,-⟩ := hc.profile_data ho hI
  rw [he,S3w.restrict_terminal] at ht
  exact ⟨hp.symm,hp.symm ▸
    (empty_single_cd_pivots hd L₀ p x hr (two_le_plan_g hd Q ε h) hi hB ht hv).2.1⟩

private theorem source_witness {y : X₀} (hy : Source L₀ p x w y) :
    ∃ J, FreeIso L₀ p x y.1 J ∧ J.recd.base.tmark = y.2.recd.base.tmark ∧
      J.recd.base.kDeg = y.2.recd.base.kDeg ∧ J.recd.base.lCont = y.2.recd.base.lCont ∧
      J.recd.base.Gst = y.2.recd.base.Gst ∧ ∀ z, P12.FitsProfile J z → P12.FitsProfile y.2 z := by
  obtain ⟨hi,⟨B,hB,he⟩,c,hc,ho,hI,-⟩ := hy
  obtain ⟨J,hJ,hh,ht,hs,hp,hm⟩ :=
    free_copy (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1 B ⟨y.1,hi,hB⟩ he
  refine ⟨J,hJ,hm,?_,?_,?_,?_⟩
  · rw [IRec.kDeg,IRec.kDeg,hs,ht]
  · rw [IRec.lCont,IRec.lCont,hs,ht]
  · rw [IRec.Gst,IRec.Gst,hp,hm]
  · intro z
    simp only [P12.FitsProfile,hh,hp,hm,imp_self]

private theorem sign_sum (hr : 1 ≤ p.R) {K : ℝ}
    (hfront : ∀ j : Fin x.t, ∀ k l G, ∀ z ∈ P12.profiles hd ε h k l G,
      ∀ S : Finset X₀, (∀ y ∈ S, Source L₀ p x w y ∧ P12.FitsProfile y.2 z ∧
        y.2.recd.base.tmark = j.val) →
      Set.InjOn (fun y : X₀ => (D4.rows y.2.recd).dropLast) ↑S →
      ∑ y ∈ S, J₀ y.2.recd ≤ K ^ k * Real.exp (-4 * s₀ * G))
    (j : Fin x.t)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (q : D4.Inc d) (idx : Path.Index d x.t) (T : Finset X₀)
    (hT : ∀ y ∈ T, Source L₀ p x w y ∧ Terminal y.2.recd q)
    (hu : ∀ y ∈ T, y.1 = idx ∧ y.2.recd.base.kDeg = k ∧ y.2.recd.base.lCont = l ∧
      y.2.recd.base.Gst = G ∧ P12.FitsProfile y.2 z)
    (hp : ∀ y ∈ T, y.2.recd.base.tmark = j.val) :
    ∑ y ∈ T, J₀ y.2.recd ≤ 2 * (K ^ k * Real.exp (-4 * s₀ * G)) := by
    let f (y : X₀) := y.2.recd.base.sgn
    rw [← sum_fiberwise_of_maps_to (s := T) (t := univ) (g := f)
      (f := fun y => J₀ y.2.recd) (fun _ _ => mem_univ _)]
    refine le_trans (b := ∑ _b : Bool, K ^ k * Real.exp (-4 * s₀ * G)) ?_ (by simp)
    apply sum_le_sum
    intro b _
    refine hfront j k l G z hz _ ?_ ?_
    · intro y hy
      have ht' := (mem_filter.mp hy).1
      exact ⟨(hT y ht').1,(hu y ht').2.2.2.2,hp y ht'⟩
    · intro y hy y' hy' heq
      obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
      obtain ⟨hy₀',hy₁'⟩ := mem_filter.mp hy'
      obtain ⟨h₀,hq⟩ := hT y hy₀
      obtain ⟨h₀',hq'⟩ := hT y' hy₀'
      exact Source.unique hd hr (two_le_plan_g hd Q ε h) h₀ h₀'
        ((hu y hy₀).1.trans (hu y' hy₀').1.symm) hq hq' heq (hy₁.trans hy₁'.symm)

private theorem bound_single (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hm : ∀ i, 0 < M i) (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀)
    (hq₁ : q₀ ≤ Real.exp (s₀ / 128)) {F : ℝ}
    (q : D4.Inc d) (y : X₀)
    (hy : Source L₀ p x w y ∧ Terminal y.2.recd q)
    (ha : a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1))
    (hf : Real.exp (MatJoint.charge hd ε h q.1) *
      rowMajor hd Q ε h p x w η M (y.2.recd,q) ≤ F) :
    V₀ q₀ a (canonPart L₀ p y.2) ≤
      backbone hd ε h y.2.recd.base.kDeg y.2.recd.base.lCont y.2.recd.base.Gst *
        F * J₀ y.2.recd := by
  obtain ⟨⟨hi,⟨B,hB,he⟩,c,hc,ho,hI,-⟩,hq⟩ := hy
  obtain ⟨J,hJ,hh,he',hs,hpv,hmk⟩ :=
    free_copy (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1 B ⟨y.1,hi,hB⟩ he
  have hmj := dartWeight_backbone hd Q ε h p x w η M hr ht hm hc ho hI hq
    hJ hh he' hs hpv hmk q₀ a hq₀ hq₁ ha
  exact hmj.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (backbone_nonneg hd ε h _ _ _))
    (frontMajor_nonneg hd Q ε h p x w η M hm _))

theorem source_bound (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hm : ∀ i, 0 < M i) (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀)
    (hq₁ : q₀ ≤ Real.exp (s₀ / 128)) {K F : ℝ} (hK : 0 < K) (hF : 0 ≤ F)
    (hTube : ν₀ * profileDegree hd ε h K ≤ 1 / 2)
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
      rowMajor hd Q ε h p x w η M (y.2.recd,q) ≤ F) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ profilePrice hd ε h K * ν₀ * F := by
  rcases S.eq_empty_or_nonempty with he | ⟨e,he⟩
  · rw [he,sum_empty]
    exact mul_nonneg (mul_nonneg (profilePrice_nn hd ε h hK.le) (D0.tube_pos hd ε h).le) hF
  have hp (y) (hy : y ∈ S) := source_pivot hd Q ε h p x w hr (hS y hy).1 (hS y hy).2
  let j : Fin x.t := ⟨q.1.pos,(hp e he).2⟩
  refine profile_transfer hd Q ε h p x hr ht j S (fun y => V₀ q₀ a (canonPart L₀ p y.2))
    (fun _ _ => dartWeight_nonneg hd Q ε h p x w η M q₀ a hm hq₀ _) ?_ hK hF ?_ hTube
  · intro y hy
    obtain ⟨J,hJ,hj,hJ'⟩ := source_witness hd Q ε h p x w (hS y hy).1
    exact ⟨J,hJ,hj.trans (hp y hy).1,hJ'⟩
  intro k l G z hz idx T hT hu
  have hmenu := sign_sum hd Q ε h p x w η M hr hfront j hz q idx T
    (fun y hy => hS y (hT hy)) hu (fun y hy => (hp y (hT hy)).1)
  have hb := backbone_nonneg hd ε h k l G
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmenu (mul_nonneg hb hF))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have hmj := bound_single hd Q ε h p x w η M hr ht hm q₀ a hq₀ hq₁ q y
    (hS y (hT hy)) (ha y (hT hy)) (hf y (hT hy))
  obtain ⟨-,hk,hl,hg,-⟩ := hu y hy
  rw [hk,hl,hg] at hmj
  exact hmj

open CritFPTAS.SCGen

theorem sources_price_bare (α : ℝ) (hα : 0 < α)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hm : ∀ i, 0 < M i)
    (hM : ∀ i, Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α i ≤ M i)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀)
    (hq₁ : q₀ ≤ Real.exp (s₀ / 128)) {F : ℝ} (hF : 0 ≤ F)
    (hTube : ν₀ * profileDegree hd ε h (frontBound hd ε h α) ≤ 1 / 2)
    (q : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd q)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h q.1) *
      rowMajor hd Q ε h p x w η M (y.2.recd,q) ≤ F) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ profilePrice hd ε h (frontBound hd ε h α) * ν₀ * F := by
  have hK : 0 < frontBound hd ε h α := zero_lt_one.trans_le (le_max_left _ _)
  refine source_bound hd Q ε h p x w η M hr ht hm q₀ a hq₀ hq₁ hK hF hTube ?_ q S hS ha hf
  intro j k l G z hz T hT hi
  refine frontMajor_sum hd Q ε h p x w η M α hα hr hw
    hs hM j hz T Prod.snd ?_ hi
  intro y hy
  obtain ⟨⟨_,_,c,hc,ho,hI,hsrc⟩,hf',hj⟩ := hT y hy
  exact ⟨c,hc,ho,hI,hsrc _ hI,hf',hj⟩

theorem sources_price (α : ℝ) (hα : 0 < α)
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hm : ∀ i, 0 < M i)
    (hM : ∀ i, Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α i ≤ M i)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀)
    (hq₁ : q₀ ≤ Real.exp (s₀ / 128)) {F : ℝ} (hF : 0 ≤ F)
    (hTube : ν₀ * profileDegree hd ε h (frontBound hd ε h α) ≤ 1 / 2)
    (q : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd q)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h q.1) *
      rowMajor hd Q ε h p x w η M (y.2.recd,q) ≤ F) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ profilePrice hd ε h (frontBound hd ε h α) * ν₀ * F :=
  sources_price_bare hd Q ε h p x w η M α hα hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hm hM q₀ a hq₀ hq₁ hF hTube q S hS ha hf

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
