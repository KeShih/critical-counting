import CritFPTAS.CA1V2_P16K3_LinkSites
import CritFPTAS.CA1V2_P16K3_LinkUnmarked
import CritFPTAS.CA1V2_P16K3_LinkRaw
import CritFPTAS.CA1V2_P16K3_StopPaid

/-! Stopped link prices at one issue position. A static row costs one projection.
The other menu entries are the positive correction levels charged by the stop marker. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open altAgy altAgy.ShiftedN15 altAgy.W2 altAgyR2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

include hd in
private theorem link_mult_le (w : Word d x.t) (q : D4.Inc d) :
    ‖D8.multiplier x w q‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold D8.multiplier
  split_ifs
  · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · simp; linarith

section Single
variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (J : IRec2 d) (z : Profile d) (j : Fin x.t) (i : Fin z.1)
local notation "l₀" => (issue z j i)
local notation "q₀" => (stopRow x w l₀ CTerm.static)
local notation "θ₀" => (P16K3.Stop.price hd ε)

theorem linkPrice_nonneg (c : CTerm) :
    0 ≤ linkPrice hd Q ε h p x w η J z j i c :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- A static stopped row has only one depth evaluation. -/
theorem link_static_le (hgap : D5.stopGap J.base (l₀).val = (z.2.2.2.1 i)) :
    linkPrice hd Q ε h p x w η J z j i .static ≤
      ((d : ℝ) - 1) * |D0.proj5 hd ε| * θ₀ ^ (z.2.2.2.1 i) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hch : (q₀).1.ch = .stop := rfl
  have ht : (q₀).1.term = .static := rfl
  have hz : (q₀).1.term ≠ .z4 := by rw [ht]; decide
  have hg : D5.stopGap J.base (q₀).1.pos = (z.2.2.2.1 i) := hgap
  simp only [linkPrice, linkKappa, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
  rw [mul_assoc]
  unfold unitFixedRow
  dsimp only
  cases hi : D6.index x J q₀ with
  | none =>
    rw [norm_zero]
    exact mul_nonneg hd1
      (mul_nonneg (abs_nonneg _) (pow_nonneg (P16K3.Stop.price_pos hd ε).le _))
  | some a =>
    simp only [hz, if_false, norm_mul]
    refine mul_le_mul (link_mult_le hd x w q₀) ?_ (norm_nonneg _) hd1
    have hA (n : ℕ) : ‖unitAtDepth L₀ p x w η J (q₀).1 a n none‖ ≤
        |D0.proj5 hd ε| * θ₀ ^ (z.2.2.2.1 i) := by
      unfold unitAtDepth
      simp only [hch, hg]
      exact (link_norm_early hd Q ε h p x _ _ _ (z.2.2.2.1 i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          ((stopBase_le_thetaR2 hd ε).trans (le_max_right _ _)) (z.2.2.2.1 i)) (abs_nonneg _))
    unfold unitBefore
    simp only [hch, ht, SC.KID.RowSplitKind.termVal]
    exact hA _

/-- Charge the initial correction level once, then use the uniform level tilt. -/
theorem link_menu_shift (hgap : D5.stopGap J.base (l₀).val = (z.2.2.2.1 i)) :
    (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η J z j i c) ≤
      Real.exp (D0.tube hd ε h) *
        ∑ r ∈ range (D4.depth x w (l₀).val (slotL (letterAt w l₀))),
          Real.exp (P16K3.Stop.tilt hd ε * r) *
          ‖unitFixedRow L₀ p x w hd η
            (J, P16K3.Stop.atLevel q₀ (D5.stopGap J.base (q₀).1.pos) r)‖ := by
  have hg : D5.stopGap J.base (q₀).1.pos = (z.2.2.2.1 i) := hgap
  have hinj : Function.Injective (CTerm.u4E (z.2.2.2.1 i)) :=
    fun _ _ he => (CTerm.u4E.inj he).2
  simp only [extra]
  rw [Finset.sum_image hinj.injOn, Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hrow : stopRow x w l₀ (.u4E (z.2.2.2.1 i) r) = P16K3.Stop.atLevel q₀ (z.2.2.2.1 i) r := rfl
  rw [hg, ← mul_assoc, ← Real.exp_add, linkPrice, hrow]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [linkKappa, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith only [P16K3.Stop.two_tube_le hd ε h, D0.tube_pos hd ε h]

end Single

/-- Positivity and range of an issued gap for any realizing decorated part. -/
theorem link_gap_bounds (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L₀ p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L₀ p x w [I.hist])
    (hopt : isOptPart L₀ p x I) (hns : NoShort I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val) (i : Fin z.1) :
    1 ≤ z.2.2.2.1 i ∧ z.2.2.2.1 i ≤ x.t + 1 := by
  obtain ⟨_, _, _, hpw, _, front, qb, hrw⟩ :=
    part_structure hd L₀ p x hr (two_le_plan_g hd Q ε h) w hidx hsp hdec hopt hns
  have hv := hrw.issue_spec hfit hpw htm idx i
  dsimp only at hv
  exact ⟨hv.2.1, by have := hv.2.2.1; have := j.isLt; omega⟩

section Paid
variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
  (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "θ₀" => (P16K3.Stop.price hd ε)
local notation "K₀" => (P16K3.Stop.prefactor hd ε h hδ hM)
local notation "M₀" => (P16K3.Stop.marker hd Q ε h p x hδ hM w η α)

/-- The whole correction menu is charged to the marker at the issue time.
In particular, the marker is independent of the choice of level. -/
theorem link_extra_le (J : IRec2 d) (z : Profile d) (j : Fin x.t) (i : Fin z.1)
    (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η)
    (hgap : D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i)
    (hg : 1 ≤ z.2.2.2.1 i) (hgt : z.2.2.2.1 i ≤ x.t + 1) :
    (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η J z j i c) ≤
      M₀ (issue z j i).castSucc *
        (((d : ℝ) - 1) * Real.exp (D0.tube hd ε h) * K₀ / α * θ₀ ^ (z.2.2.2.1 i)) := by
  let l := issue z j i
  let k := slotL (letterAt w l)
  let q := stopRow x w l .static
  let S := range (D4.depth x w l.val k)
  have ht : 1 ≤ x.t := by have := j.isLt; omega
  have hq : D5.stopGap J.base q.1.pos = z.2.2.2.1 i := hgap
  have hsum := P16K3.Stop.fixed_menu hd Q ε h p x hδ hM w η α J q l.castSucc k
    hα ht hw hs rfl rfl rfl rfl (by rw [hq]; exact hg) (by rw [hq]; exact hgt) S
  have hnn : 0 ≤ K₀ * θ₀ ^ (D5.stopGap J.base q.1.pos) * M₀ l.castSucc :=
    mul_nonneg (mul_nonneg (P16K3.Stop.prefactor_nn hd ε h hδ hM)
      (pow_nonneg (P16K3.Stop.price_pos hd ε).le _))
      (P16K3.Stop.marker_pos hd Q ε h p x hδ hM w η α hα _).le
  have hm := hsum.trans (mul_le_mul_of_nonneg_right (link_mult_le hd x w q) hnn)
  rw [mul_comm α] at hm
  refine (link_menu_shift hd Q ε h p x w η J z j i hgap).trans
    ((mul_le_mul_of_nonneg_left ((le_div_iff₀ hα).mpr hm) (Real.exp_pos _).le).trans
      (le_of_eq ?_))
  rw [hq]
  dsimp only [l]
  ring

/-- The two prices used by the profile sum, from any realization of the profile.
The designated record needs only to agree with the gaps. -/
theorem link_menu_le (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L₀ p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L₀ p x w [I.hist])
    (hopt : isOptPart L₀ p x I) (hns : NoShort I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i)
    (i : Fin z.1) :
    linkPrice hd Q ε h p x w η J z j i .static ≤
      ((d : ℝ) - 1) * |D0.proj5 hd ε| * θ₀ ^ (z.2.2.2.1 i) ∧
    (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η J z j i c) ≤
      M₀ (issue z j i).castSucc *
        (((d : ℝ) - 1) * Real.exp (D0.tube hd ε h) * K₀ / α * θ₀ ^ (z.2.2.2.1 i)) := by
  obtain ⟨hg, hgt⟩ :=
    link_gap_bounds hd Q ε h p x hr w hidx hsp hdec hopt hns hfit htm i
  exact ⟨link_static_le hd Q ε h p x w η J z j i (hgap i),
    link_extra_le hd Q ε h p x hδ hM w η α J z j i hα hw hs (hgap i) hg hgt⟩

/-- Discount every issued position in the footprint of an actual isolated part,
including a possible all-static front. -/
theorem link_discount_le (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hr : 1 ≤ p.R)
    (z : Profile d) (j : Fin x.t) (idx : P21.Path.Index d x.t) (s : Fin d) (tb : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ y ∈ S, FreeIso L₀ p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      isOptPart L₀ p x y.2 ∧ NoShort y.2 ∧ P12.FitsProfile y.2 z ∧
      y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      (tags y.2).getLast? = some tb)
    (J : IRec2 d) (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    (∑ y ∈ S, Real.exp (-(∑ k ∈ Fibre.footprint L₀ [y.2], LinkSum.charge (M₀ k))) *
      ∏ i : Fin z.1, linkPrice hd Q ε h p x w η J z j i (code z y i)) ≤
    ∏ i : Fin z.1, (((d : ℝ) - 1) * |D0.proj5 hd ε| +
      ((d : ℝ) - 1) * Real.exp (D0.tube hd ε h) * K₀ / α) * θ₀ ^ (z.2.2.2.1 i) := by
  classical
  let B₀ := ((d : ℝ) - 1) * |D0.proj5 hd ε|
  let B₁ := ((d : ℝ) - 1) * Real.exp (D0.tube hd ε h) * K₀ / α
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hB₀ : 0 ≤ B₀ := mul_nonneg hd1 (abs_nonneg _)
  have hB₁ : 0 ≤ B₁ := div_nonneg
    (mul_nonneg (mul_nonneg hd1 (Real.exp_pos _).le)
      (P16K3.Stop.prefactor_nn hd ε h hδ hM)) hα.le
  have hθ : 0 ≤ θ₀ := (P16K3.Stop.price_pos hd ε).le
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, sum_empty]
    exact prod_nonneg fun _ _ => mul_nonneg (add_nonneg hB₀ hB₁) (pow_nonneg hθ _)
  obtain ⟨hi, hm⟩ := code_all hd L₀ p x hr (two_le_plan_g hd Q ε h) w z j idx s tb S hS
  obtain ⟨hf, hc⟩ := issue_sites hd L₀ p x hr (two_le_plan_g hd Q ε h) w z j S
    (fun y hy => by
      obtain ⟨hF, hdec, ho, hn, hfit, _, htm, _⟩ := hS y hy
      exact ⟨hF, hdec, ho, hn, hfit, htm⟩) hne
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hF, hdec, ho, hn, hfit, _, htm, _⟩ := hS y hy
  have hmenu := link_menu_le hd Q ε h p x hδ hM w η α hα hw hs hr
    hF.1 hF.2.1 hdec ho hn hfit htm J hgap
  have he (i : Fin z.1) : CTerm.static ∉ extra x w z j i := by
    simp [extra]
  have hwgt := linkPrice_nonneg hd Q ε h p x w η J z j
  have hsum := LinkSum.discount_unmarked S (code z) CTerm.static (extra x w z j)
    (linkPrice hd Q ε h p x w η J z j) (fun i => B₁ * θ₀ ^ (z.2.2.2.1 i))
    (fun i => (issue z j i).castSucc) hf M₀ (fun e => Fibre.footprint L₀ [e.2]) hc
    hwgt (fun _ => mul_nonneg hB₁ (pow_nonneg hθ _)) he (fun i => (hmenu i).2) hi hm
  refine hsum.trans (prod_le_prod₀
    (fun i _ => add_nonneg (hwgt i _) (mul_nonneg hB₁ (pow_nonneg hθ _))) ?_)
  intro i _
  rw [add_mul]
  exact add_le_add (hmenu i).1 le_rfl

end Paid

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
