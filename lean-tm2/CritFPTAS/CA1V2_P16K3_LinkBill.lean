import CritFPTAS.CA1V2_P16K3_LinkRoute
import CritFPTAS.CA1V2_P16K3_LinkTransfer

/-! The discounted U4E gas estimate, before specializing the paid score. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open NormCX LinkSum
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open altAgy altAgy.W2 P16K P16K.P3acx
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

variable {d m : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)

local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "C₀" => (u4EOptComps hd Q ε h p x w)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "u₀" => (PredSq.uRad hd ε h)

theorem log_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hbr : (x.P.bareRun w).isSome) (ht : (L₀).block.g + 1 < x.t)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    {E B₀ B₁ Y R : ℝ} (hE : 0 ≤ E) (hstatic : scoreE hd Q ε h p x w η a ≤ 2 * E)
    (hm : ∑ i, M i ^ 2 ≤ χ₀ * E / 64)
    (hsq : ∑ j, spread x s₀ M j ^ 2 ≤ χ₀ * E / 64)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hR : Y * Real.exp s₀ ≤ R) (hgap : gapPrice hd ε R < 1)
    (hTube : t₀ * degreePrice hd ε h (B₀+B₁) ≤ 1/2)
    (hbudget : ((d : ℝ)-1) * totalPrice hd ε h (B₀+B₁) R * t₀ *
        terminalPrice hd ε h ≤ χ₀ / 64)
    (hprice : ∀ (y : X₀), y.1 ∈ P21.Path.indices L₀ p x ∅ →
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) →
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] →
      isOptPart L₀ p x y.2 → NoShort y.2 → ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      ∀ j : Fin x.t, y.2.recd.base.tmark = j.val →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    ∃ U : Site' x → ℝ, (∀ i, 0 ≤ U i) ∧
      (∑ i, U i) + (∑ c ∈ C₀, Real.log (1 + Split.discounted F₀
        (atRadius hd Q ε h p x w η a) δ₀ U c)) ≤ χ₀ * E / 32 := by
  let U := fun i => charge (byTime x M i)
  have hU (i) : 0 ≤ U i := charge_nn _
  have hsum : ∑ i, U i ≤ χ₀ * E / 64 := (charge_by_time x M).trans hm
  let T (j : Fin x.t) (s : Fin d) := ∑ t ∈ menu x w j s,
    terminalF hd Q ε h p x w η j s t * terminalA (spread x s₀ M) j t
  let P := totalPrice hd ε h (B₀+B₁) R * t₀
  have hδ : δ₀ ≤ s₀ :=
    le_trans (min_le_right _ _) (by linarith only [D0.small_pos hd h])
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcomp : (∑ c ∈ C₀, Split.discounted F₀ (atRadius hd Q ε h p x w η a) δ₀ U c)
      ≤ ((d : ℝ) - 1) * ∑ j, ∑ s, P * T j s := by
    refine u4EOptComps_sum_of_slot hd Q ε h p x w hx hw η a U (fun j s => P * T j s) ?_
    intro j s S hS
    let G (y : X₀) := Real.exp (-(∑ i ∈ footprint' L₀ x [y.2], U i)) *
      Real.exp (δ₀ * (footprint' L₀ x [y.2]).card) *
      ‖rawExactNoMul hd Q ε h p x w η a u₀ (Real.exp (L₀).K.ν : ℂ) y.2‖
    have hG (y : X₀) : 0 ≤ G y := mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
    refine (sum_by_menu (L := L₀) (p := p) x w j s S G hG ?_).trans ?_
    · intro y hy
      obtain ⟨_,_,hd',ho,hns,_,htm,hts⟩ := hS y hy
      exact ⟨rows_of_decorate hd' ho hns,htm,hts⟩
    · unfold T
      rw [mul_sum]
      refine sum_le_sum fun tb _ => ?_
      refine fixed_terminal hd Q ε h p x w η a hx.1 ht (PredSq.uRad_le hd ε h) hz
        M hM j s tb hB₀ hB₁ hY (terminalA_eq (spread x s₀ M) j tb)
        hR hgap hTube hδ _ ?_ ?_
      · intro y hy
        obtain ⟨hys,htb⟩ := mem_filter.mp hy
        obtain ⟨hi,hsp,hd',ho,hns,hm',htm,hts⟩ := hS y hys
        exact ⟨hi,hsp,hd',ho,hns,hm',htm,hts,htb⟩
      · intro y hy z hfit
        obtain ⟨hi,hsp,hd',ho,hns,_,htm,_⟩ := hS y (mem_filter.mp hy).1
        exact hprice y hi hsp hd' ho hns z hfit j htm
  have hprice0 : 0 ≤ P := by
    have hb : 0 ≤ degreePrice hd ε h (B₀+B₁) :=
      mul_nonneg (linkBase_nonneg hd ε h (add_nonneg hB₀ hB₁)) (Real.exp_pos _).le
    have hp := ETilt.pref_pos hd ε h
    have hc := sub_pos.mpr (ETilt.rates hd ε h).1.1
    have hg := sub_pos.mpr hgap
    have hu := D0.tube_pos hd ε h
    unfold P totalPrice
    positivity
  have hterm : (∑ j, ∑ s, T j s) ≤ terminalPrice hd ε h * E :=
    terminal_total hd Q ε h p x w η a (spread x s₀ M) E (by omega) hbr
      (fun j => (spread_pos x s₀ M (D0.small_pos hd h).le hM j).le) hsq hstatic
  have hfinal : (∑ c ∈ C₀, Split.discounted F₀ (atRadius hd Q ε h p x w η a) δ₀ U c)
      ≤ χ₀ * E / 64 := by
    refine hcomp.trans ?_
    simp_rw [← Finset.mul_sum]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm hprice0)
      (by linarith only [hd'] : 0 ≤ (d : ℝ) - 1)).trans ?_
    calc
      _ = (((d : ℝ)-1) * totalPrice hd ε h (B₀+B₁) R * t₀ * terminalPrice hd ε h) * E := by
        unfold P
        ring
      _ ≤ χ₀ * E / 64 := (mul_le_mul_of_nonneg_right hbudget hE).trans_eq (by ring)
  refine ⟨U,hU,le_trans (add_le_add hsum (le_trans ?_ hfinal)) (le_of_eq (by ring))⟩
  refine sum_le_sum fun c _ => ?_
  have hn : ∀ c, 0 ≤ atRadius hd Q ε h p x w η a c := by
    intro c
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  have hp := Split.discounted_nn F₀ _ δ₀ hn U c
  exact (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hp)).trans_eq
    (by ring)

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
