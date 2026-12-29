import CritFPTAS.CA1V2_P16K3_WallCoding
import CritFPTAS.CA1V2_P16K3_ReqPrefixActual

/-! Summing all stop prefixes of wall atoms at a fixed profile. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "B₀" => (ReqStop.prefixRate hd ε h α)
local notation "P₀" => (ReqStop.prefixPrice hd Q ε h p x w η α)

variable {X : Type*} {k G T : ℕ}

theorem prefix_fibre (hr : 1 ≤ p.R) (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (A : Finset X) (a : X → Atom d x.t)
    (F : X → Part d x.t) (ha : Set.InjOn a (A : Set X))
    (hf : ∀ y ∈ A, OfPart L₀ p x w (a y) (F y))
    (hk : ∀ y ∈ A, degTotal (F y).intrinsic = k) (hG : ∀ y ∈ A, gap (F y) = G)
    (z : Atom d x.t) (hz : ∀ y ∈ A, frame (a y) = z) :
    (∑ y ∈ A, P₀ (F y)) ≤ B₀ ^ (2*k) * Real.exp (-4 * s₀ * G) := by
  have hg := P16K.P1.g_two hd Q ε h
  have hB : 1 ≤ B₀ := ReqStop.prefixRate_one ..
  rcases A.eq_empty_or_nonempty with he | ⟨y₀,hy₀⟩
  · rw [he,sum_empty]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (Real.exp_pos _).le
  have hp (y : X) (hy : y ∈ A) :
      ReqStop.prefixOK hd Q ε h x w (F y) ∧ (F y).recd.base.tmark = z.mark ∧
      (F y).recd.base.strPiv = pivots z := by
    obtain ⟨c,hc,hi⟩ := (hf y hy).1
    refine ⟨ReqStop.prefixOK_of_placed hd Q ε h p x w hr hc hi,?_⟩
    obtain ⟨_,hm,_,_,_,hv,_⟩ := (hf y hy).data hd hr hg
    rw [← hz y hy,← hm,← hv]
    exact ⟨rfl,by cases a y with | mk i j r u => cases u <;> rfl⟩
  have hj : Set.InjOn (fun y => ReqLayout.front (F y)) (A : Set X) := by
    intro y hy u hu he
    apply ha hy hu
    apply eq_of_frame ((hz _ hy).trans (hz _ hu).symm)
    rw [(hf y hy).data hd hr hg |>.2.2.2.2.1,(hf u hu).data hd hr hg |>.2.2.2.2.1]
    exact he
  refine le_trans (ReqStop.prefixSum hd Q ε h p x w η α hα hw hs A F hj z.mark (pivots z) hp) ?_
  obtain ⟨ho,hm,hv⟩ := hp y₀ hy₀
  have hlen := (hf y₀ hy₀).data hd hr hg |>.2.2.2.2.2.2.2.1
  rw [hk y₀ hy₀] at hlen
  rw [← hm,← hv,(P12.gaps_spec _ _ ho.2.1).2.2,← hG y₀ hy₀]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hlen) (Real.exp_pos _).le

theorem prefix_bound (hr : 1 ≤ p.R) (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {s : ℝ} (hs' : 0 < s) (A : Finset X)
    (a : X → Atom d x.t) (F : X → Part d x.t) (ha : Set.InjOn a (A : Set X))
    (hf : ∀ y ∈ A, OfPart L₀ p x w (a y) (F y))
    (hk : ∀ y ∈ A, degTotal (F y).intrinsic = k)
    (hT : ∀ y ∈ A, WallRun.time (F y).hist = T)
    (hG : ∀ y ∈ A, gap (F y) = G) :
    (∑ y ∈ A, P₀ (F y)) ≤
      ((permanents x.P w).card * (base d (L₀).block.g s ^ k * Real.exp (s * (T+G) / 4))) *
        (B₀ ^ (2*k) * Real.exp (-4 * s₀ * G)) := by
  let U := A.image a
  let S := U.image frame
  have hu (b : Atom d x.t) (hb : b ∈ U) : AtProfile L₀ p x w k T G b := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨F y,hf y hy,hk y hy,hT y hy,hG y hy⟩
  have hcard := frames_bound hd hr (P16K.P1.g_two hd Q ε h) hs' U hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (pow_nonneg (zero_le_one.trans (ReqStop.prefixRate_one ..)) _) (Real.exp_pos _).le))
  have hmem (y : X) (hy : y ∈ A) : frame (a y) ∈ S :=
    mem_image_of_mem _ (mem_image_of_mem _ hy)
  rw [← sum_fiberwise_of_maps_to (g := fun y => frame (a y)) hmem,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  exact prefix_fibre hd Q ε h p x w η α hr hα hw hs _ a F
    (fun _ hu _ hv he => ha (mem_filter.mp hu).1 (mem_filter.mp hv).1 he)
    (fun _ hu => hf _ (mem_filter.mp hu).1)
    (fun _ hu => hk _ (mem_filter.mp hu).1)
    (fun _ hu => hG _ (mem_filter.mp hu).1) z (fun _ hu => (mem_filter.mp hu).2)

open SCProb
theorem permanents_energy (hw : x.P.live w) (u : D7.Cover L₀ p x)
    (f : Predict.Units hd Q ε h p x) (hf : Predict.Nonneg hd Q ε h p x f) :
    ((permanents x.P w).card : ℝ) ≤ cPiB25 d * scoreEOf hd Q ε h p x f w η u := by
  have he := scoreB26_ge (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
    (Predict.pay hd Q ε h p x f)
    (fun b _ _ a => hf b a _) (P16.obstacle_ge hd ε) w η u
  exact (target_pi_count_rObs (by omega) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _ he

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
