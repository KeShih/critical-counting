import CritFPTAS.CA1V2_P16K3_ArrowSlice
import CritFPTAS.CA1V2_P16K3_ArrowProfile
import CritFPTAS.CA1V2_P16K3_ArrowSlotSource
import CritFPTAS.CA1V2_P16K3_ArrowReceiveMass

/-! # A time-weighted slice of one projected slot

The distinguished slot carries its actual radius tilt. The remaining
slots obey the same bound with tilt one. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

set_option maxHeartbeats 1000000 in
private theorem tilt_slice (k l G H g a : ℕ) (ω s ν P C r F : ℝ)
    (hs : ω ≤ s / 2) (hh : Real.exp (ω * (H:ℝ)) ≤ 3/2)
    (hν : 0 ≤ ν) (hP : 0 ≤ P) (hC : 0 ≤ C) (hr : 0 ≤ r) (hF : 0 ≤ F)
    (hTube : ν * P ≤ 1/2) :
    Real.exp (ω * ((G + H*k + l + (g+2) + a : ℕ) : ℝ)) *
      (if 1 ≤ k then C * (ν*P)^k * r^l * (Real.exp (-s))^G * F else 0) ≤
    ν * (3*C*P*Real.exp (ω*((g+2:ℕ):ℝ))/2) * (3/4:ℝ)^(k-1) *
      (r*Real.exp ω)^l * Real.exp (-(s/2)*(G:ℝ)) * Real.exp (ω*(a:ℝ)) * F := by
  cases k with
  | zero =>
    simp only [if_neg (show ¬ 1 ≤ (0 : ℕ) by decide), mul_zero]
    positivity
  | succ k =>
    rw [if_pos (show 1 ≤ k.succ by omega), Nat.succ_sub_one]
    have hp := mul_nonneg (mul_nonneg hν hP) (Real.exp_pos (ω * (H:ℝ))).le
    have hv : ν * P * Real.exp (ω * (H:ℝ)) ≤ 3/4 := by
      refine (mul_le_mul hTube hh (Real.exp_pos _).le (by norm_num)).trans_eq ?_
      norm_num
    have hk := mul_le_mul hh (pow_le_pow_left₀ hp hv k) (pow_nonneg hp k) (by norm_num)
    have hg : Real.exp (ω * (G:ℝ)) * Real.exp (-s) ^ G ≤
        Real.exp (-(s / 2) * (G:ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
      linarith only [mul_le_mul_of_nonneg_right hs hG]
    have hkg := mul_le_mul hk hg
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)) (by positivity)
    let T := ν * C * P * Real.exp (ω * ((g+2:ℕ):ℝ)) *
      (r * Real.exp ω)^l * Real.exp (ω * (a:ℝ)) * F
    have ht : 0 ≤ T := by unfold T; positivity
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hkg ht).trans_eq ?_)
    · have he : Real.exp (ω * ((G + H*k.succ + l + (g+2) + a : ℕ) : ℝ)) =
          Real.exp (ω * (G:ℝ)) * Real.exp (ω * (H:ℝ)) ^ k.succ * Real.exp ω ^ l *
          Real.exp (ω * ((g+2:ℕ):ℝ)) * Real.exp (ω * (a:ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        apply congrArg Real.exp
        push_cast
        ring
      rw [he]
      unfold T
      simp only [pow_succ, mul_pow]
      ring
    · unfold T
      ring

#print axioms tilt_slice

variable {d m n : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "a₀" => (inflationAt hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "K₀" => (frontMass hd ε h)
local notation "P₀" => (profileDegree hd ε h K₀)
local notation "g₀" => (D0.gap d s₀)
local notation "H₀" => (D0.span d s₀ + 2 * g₀ + 4 : ℕ)
local notation "X₀" => (Path.Index d x.t × Part d x.t)

theorem slot_slice_bare {β : Type*} [DecidableEq β] {r : Fin (n+1)}
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * P₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (ω : ℝ) (hω : 0 ≤ ω) (hωs : ω ≤ s₀ / 2)
    (hH : Real.exp (ω * (H₀ : ℝ)) ≤ 3/2)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    {S : Finset (Fin (n+1) → CanonPart d x.t)} (hS : ∀ u ∈ S, Spine G n r u)
    (lab : (Fin (n+1) → CanonPart d x.t) → β) (ℓ : β) (i : Fin (n+1))
    (k l g : ℕ)
    (hfix : ∀ u ∈ S, lab u = ℓ → (u i).core.recd.base.kDeg = k ∧
      (u i).core.recd.base.lCont = l ∧ (u i).core.recd.base.Gst = g)
    (e : D4.Inc d) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ {c : List (Part d x.t)}, Context L₀ p x w c → isOpt L₀ p x c →
      ∀ {I : Part d x.t}, I ∈ c → Terminal I.recd e →
      (∃ u ∈ S, lab u = ℓ ∧ u i = canonPart L₀ p I) →
      Real.exp (MatJoint.charge hd ε h e.1) * rowMajor hd Q ε h p x w η M₀ (I.recd,e) ≤ F) :
    ∑ u ∈ (slot S lab ℓ i).filter (fun u => Terminal u.core.recd e),
      timeMarked hd ε ω (V₀ q₀ a₀) i u ≤
      ν₀ * sliceConst hd ε h ω * (3/4:ℝ)^(k-1) * (ETilt.cont hd ε * Real.exp ω)^l *
        Real.exp (-(s₀/2)*(g:ℝ)) * Real.exp (ω * (((e.1.alt.map Prod.fst).getD 0:ℕ) : ℝ)) * F := by

  obtain ⟨U,hU,he⟩ := slot_to_sources G hG hS lab ℓ i e
  rw [he]
  have hfix' (y : X₀) (hy : y ∈ U) : y.2.recd.base.kDeg = k ∧
      y.2.recd.base.lCont = l ∧ y.2.recd.base.Gst = g := by
    obtain ⟨u,hu,hh,he'⟩ := (hU y hy).2.2
    have hc := hfix u hu hh
    rw [he'] at hc
    exact hc
  have hA (y : X₀) (hy : y ∈ U) :
      a₀ (canonPart L₀ p y.2) ≤ s₀ / 128 *
        (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1) := by
    obtain ⟨⟨_,_,c,hc,ho,hI,hsrc⟩,hq,-⟩ := hU y hy
    refine (hc.inflationAt_eq hd Q ε h ho hsrc ?_ hq).le
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y.2,hI,rfl⟩)
  have hprice := sources_slice_bare hd Q ε h p x w η hr ht hw hs q₀ a₀ hq₀ hq₁ hF e U
    (fun y hy => ⟨(hU y hy).1,(hU y hy).2.1⟩) hA (fun y hy => by
      obtain ⟨⟨_,_,c,hc,ho,hI,_⟩,hq,hocc⟩ := hU y hy
      exact hf hc ho hI hq hocc) k l g hfix'
  let a := (e.1.alt.map Prod.fst).getD 0
  let N := g + H₀*k + l + (g₀+2) + a
  have hradius (y : X₀) (hy : y ∈ U) : timeRadius hd ε (canonPart L₀ p y.2) ≤ N := by
    obtain ⟨⟨_,_,c,hc,ho,hI,_⟩,hq,-⟩ := hU y hy
    obtain ⟨hk,hl,hg⟩ := hfix' y hy
    rw [hc.radius_eq hd ε ho hI hq]
    dsimp only [ETilt.pad]
    rw [hk,hl,hg]
    unfold N a
    omega
  have hcont : 0 ≤ ETilt.cont hd ε := (mul_pos (optLRate_pos hd ε) (Real.exp_pos _)).le
  have hp := tilt_slice k l g H₀ g₀ a ω s₀ ν₀ P₀ (sliceBase hd ε h) (ETilt.cont hd ε) F
    hωs hH (D0.tube_pos hd ε h).le (profileDegree_nn hd ε h (frontMass_pos hd ε h).le)
    (sliceBase_pos hd ε h).le hcont hF hTube
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hprice (Real.exp_pos (ω * (N:ℝ))).le).trans hp)
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  unfold timeMarked
  apply mul_le_mul_of_nonneg_right _ (dartWeight_nonneg hd Q ε h p x w η M₀ q₀ a₀
    (Multi.Signal.divisor_pos hd Q ε h p x w η) hq₀ _)
  split
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hradius y hy)) hω)
  · exact Real.one_le_exp (mul_nonneg hω (Nat.cast_nonneg _))

theorem slot_slice {β : Type*} [DecidableEq β] {r : Fin (n+1)}
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * P₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (ω : ℝ) (hω : 0 ≤ ω) (hωs : ω ≤ s₀ / 2)
    (hH : Real.exp (ω * (H₀ : ℝ)) ≤ 3/2)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    {S : Finset (Fin (n+1) → CanonPart d x.t)} (hS : ∀ u ∈ S, Spine G n r u)
    (lab : (Fin (n+1) → CanonPart d x.t) → β) (ℓ : β) (i : Fin (n+1))
    (k l g : ℕ)
    (hfix : ∀ u ∈ S, lab u = ℓ → (u i).core.recd.base.kDeg = k ∧
      (u i).core.recd.base.lCont = l ∧ (u i).core.recd.base.Gst = g)
    (e : D4.Inc d) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ {c : List (Part d x.t)}, Context L₀ p x w c → isOpt L₀ p x c →
      ∀ {I : Part d x.t}, I ∈ c → Terminal I.recd e →
      (∃ u ∈ S, lab u = ℓ ∧ u i = canonPart L₀ p I) →
      Real.exp (MatJoint.charge hd ε h e.1) * rowMajor hd Q ε h p x w η M₀ (I.recd,e) ≤ F) :
    ∑ u ∈ (slot S lab ℓ i).filter (fun u => Terminal u.core.recd e),
      timeMarked hd ε ω (V₀ q₀ a₀) i u ≤
      ν₀ * sliceConst hd ε h ω * (3/4:ℝ)^(k-1) * (ETilt.cont hd ε * Real.exp ω)^l *
        Real.exp (-(s₀/2)*(g:ℝ)) * Real.exp (ω * (((e.1.alt.map Prod.fst).getD 0:ℕ) : ℝ)) * F := by
  exact slot_slice_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw) hs
    hTube q₀ hq₀ hq₁ ω hω hωs hH G hG hS lab ℓ i k l g hfix e hF hf

#print axioms slot_slice_bare
#print axioms slot_slice

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
