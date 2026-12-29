import CritFPTAS.CA1V2_P16K3_MatOpt
import CritFPTAS.CA1V2_P16K3_ArrowScalarSum

/-! # Optional scalar rows

An actual nonzero terminal determines both an admissible pivot and a
single arm. The marker pays its U2 screen. After the trajectory and
window charges, the arm and the two integer labels remain summable.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 P16K altAgy altAgy.ShiftedN15 altAgyR2 SCStops
open P7K SCShort altAgy.W2
open scoped Classical
open private ReqRead.UTerm ReqRead.slot_uTerm ReqRead.u_trivial ReqRead.u_static
  ReqRead.u_corr from CritFPTAS.CA1V2_P16K3_ReqArm
open private ReqRead.demand_before_cap from CritFPTAS.CA1V2_P16K3_ReqCap
open private MatJoint.signal_screen from CritFPTAS.CA1V2_P16K3_MatOpt

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "s₀" => (D0.small hd ε)
local notation "τ₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "B₀" => (1 + 4 / Multi.scale hd ε h)
local notation "P₀" => (Terminal.price hd ε h)
local notation "N₀" => (ShortForm.menuBase hd ε h)
local notation "C₀" => (Real.exp (τ₀ + δ₀ + 20 * s₀))
local notation "R₀" => (ReqRead.armIndex)
local notation "A₀" => (ReqRead.altIndex)
local notation "J₀" => (ReqRead.depth)

def scalarBase : ℝ := (d : ℝ) * B₀ * C₀ * N₀

private theorem scalar_factor : 1 ≤ B₀ :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (Multi.scale_pos hd ε h).le)

theorem scalarBase_nn : 0 ≤ scalarBase hd ε h :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (scalar_factor hd ε h))) (Real.exp_pos _).le) (ShortForm.menuBase_nn ..)

include h in
private theorem scalar_arm (R : ℕ) :
    ShortForm.armRate d R * Real.exp (4 * s₀ * (R : ℝ)) ≤ ReqRead.armDecay d R := by
  rw [ShortForm.armRate,ReqRead.armDecay,mul_assoc,← Real.exp_add,← add_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) (by positivity)
  have hh := small_le_c1G7_log hd ε h
  norm_num [SCGeom.c1G7,ConcreteCA1.L.gammaT,ConcreteCA1.L.CmT] at hh ⊢
  linarith only [hh,ConcreteCA1.L.log_pos_of_two_le hd]

include h in
private theorem scalar_alt (a : ℕ) :
    ShortForm.altRate d a * Real.exp (5 * s₀ * (a : ℝ)) ≤ Real.exp (-(s₀ * (a : ℝ))) := by
  rw [ShortForm.altRate,← Real.exp_add,Real.exp_le_exp]
  have hh : 6 * s₀ ≤ cAlt d / 4 := by
    unfold cAlt etaAlt
    linarith only [small_le_c1G7_log hd ε h,D0.small_pos hd h]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) a)]

private theorem scalar_charge (r : RowD) (hu : ReqRead.UTerm L₀ r) :
    Real.exp (MatJoint.charge hd ε h r) ≤ C₀ *
      ShortForm.queryPrice hd ε h r.traj (A₀ r) *
      Real.exp (4 * s₀ * (r.traj : ℝ)) * Real.exp (5 * s₀ * (A₀ r : ℝ)) *
      Real.exp (-(s₀ * (J₀ r : ℝ))) * Real.exp (κ_sh_in hd * (J₀ r : ℝ)) := by
  have hk : r.kappa ≤ Terminal.size r + 2 + D4.lowRange L₀ r + J₀ r := by
    rcases hu with ht|⟨ht,hq⟩|⟨j,ht⟩ <;>
      cases ha : r.alt <;> simp [RowD.kappa,ht,ha,ReqRead.depth,Terminal.size] <;> omega
  have hsw : r.suppWin.card = A₀ r := by
    cases ha : r.alt <;> simp [RowD.suppWin,ReqRead.altIndex,ha,Nat.card_Icc]
  have hp : ShortForm.queryPrice hd ε h r.traj (A₀ r) =
      Real.exp (τ₀ * ((Terminal.size r + 2 + D4.lowRange L₀ r : ℕ) : ℝ)) := by
    rw [Terminal.lowRange_eq hd Q ε h]
    rfl
  have hδ : δ₀ ≤ s₀ := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  have hκ : τ₀ + s₀ ≤ κ_sh_in hd := by
    refine le_trans ?_ (Stop.tilt_le hd ε h (shifted_mark hd) (shifted_slope hd))
    unfold Stop.tilt
    linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk) (D0.tube_pos hd ε h).le
  have hv := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) (A₀ r))
  simp only [hp,← Real.exp_add,Real.exp_le_exp,MatJoint.charge,hsw]
  unfold Terminal.size at hn ⊢
  unfold ReqRead.altIndex at hv ⊢
  push_cast at hn ⊢
  linarith only [hn,hv,mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α:=ℝ) (J₀ r))]

private theorem scalar_price (r : RowD) (hdm : D4.demand r)
    (ht : r.traj = R₀ r) (hR : 1 ≤ R₀ r) :
    ShortForm.queryPrice hd ε h r.traj (A₀ r) * P₀ r *
        Real.exp (4 * s₀ * (r.traj : ℝ)) * Real.exp (5 * s₀ * (A₀ r : ℝ)) ≤
      N₀ * ReqRead.armDecay d (R₀ r) * Real.exp (-(s₀ * (A₀ r : ℝ))) := by
  have hch : r.ch = .phys ∨ r.ch = .aux := of_decide_eq_true hdm
  have hm : matScale r = 1 := if_neg (by rcases hch with hc|hc <;> simp [hc])
  have hprice : P₀ r ≤ ShortForm.rowPrice hd ε h r.traj (A₀ r) := by
    have hv : (D4.mainLeg r).length - 2 = r.traj - 1 := by rw [ht,ReqRead.armIndex,Nat.sub_sub]
    have hc := Terminal.price_le hd ε h r
    rw [hm,norm_one,one_mul,hv] at hc
    exact hc
  have hq := (ShortForm.queryPrice_pos hd ε h r.traj (A₀ r)).le
  have hp := ShortForm.rowPrice_nn hd ε h r.traj (A₀ r)
  have hs := (D0.small_pos hd h).le
  have h₁ := Real.one_le_exp (mul_nonneg (half_pos (D0.small_pos hd h)).le
    (Nat.cast_nonneg (α:=ℝ) (r.traj+2)))
  have h₂ := Real.one_le_exp (mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) (A₀ r)))
  have hm' := (mul_le_mul_of_nonneg_left hprice hq).trans
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq h₁) hp).trans
      ((le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.exp_pos _).le hq) hp) h₂).trans
        (ShortForm.menu_decay hd ε h (hR.trans_eq ht.symm) (A₀ r))))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm'
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [ht]
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_left (scalar_arm hd ε h (R₀ r)) (ShortForm.menuBase_nn hd ε h))
    (scalar_alt hd ε h (A₀ r)) (mul_nonneg (ShortForm.altRate_pos ..).le (Real.exp_pos _).le)
    (mul_nonneg (ShortForm.menuBase_nn ..) (ReqRead.armDecay_nn ..)))
  ring

private theorem scalar_row (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d) (q : D4.Inc d)
    (hdm : D4.demand q.1) (hu : ReqRead.UTerm L₀ q.1)
    (hlegs : ∀ leg ∈ q.1.legs, leg.length ≤ Terminal.size q.1 + 6)
    (hsz : Terminal.size q.1 ≤ x.t + 2 * Fintype.card x.V + 4)
    (i : D6.Index d x.t) (hi : D6.index x I q = some i)
    (hv : i ∈ rowsV d x.t 1 (D0.roles d)) (hl : i.len = 0) (hp : q.1.pos = posOf x i)
    (hne : unitBefore L₀ p x w η I q.1 i ≠ 0) :
    Real.exp (κ_sh_in hd * (J₀ q.1 : ℝ)) * ‖unitBefore L₀ p x w η I q.1 i‖ *
        rebate x M₀ (I,q) ≤ P₀ q.1 * B₀ := by
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hdm
  have hn := Terminal.price_nonneg hd ε h q.1
  by_cases hst : q.1.term = .static
  · have hr : rebate x M₀ (I,q) = 1 := by simp [rebate,marked,hst]
    simp only [hr,mul_one,ReqRead.depth,hst,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    exact (ReqRead.u_static hd Q ε h p x w η ht hw hs I q.1 hch i hst).trans
      (le_mul_of_one_le_right hn (scalar_factor hd ε h))
  have hsite : issuing x (I,q) = Stop.issuerTime i := by
    simp only [issuing,hi,Option.map_some,Option.getD_some]
    cases i <;> rfl
  have hr : rebate x M₀ (I,q) = (M₀ (Stop.issuerTime i))⁻¹ := by
    rw [rebate,hsite,if_pos]
    refine .inr (.inr ⟨?_,?_⟩)
    · rcases hch with hc|hc <;> simp [D4.short,hc]
    · rcases hu with he|⟨he,_⟩|⟨n,he⟩
      · contradiction
      · exact .inl he
      · exact .inr ⟨n,he⟩
  obtain ⟨u,ha⟩ : ∃ u, D6.physical x w i = some u := by
    cases ha : D6.physical x w i with
    | none => exact (hne (ReqRead.u_trivial hd Q ε h p x w η I q.1 i hch (.inl ha))).elim
    | some u => exact ⟨u,rfl⟩
  have hnv : D6.weight x w i (D6.book x w i) ≠ 1 := by
    rw [D6.book_weight,D6.physical_placed x w i u ha]
    exact fun he => hne (ReqRead.u_trivial hd Q ε h p x w η I q.1 i hch (.inr ⟨u.1,u.2,ha,he⟩))
  let a : ι₀ := ⟨i,mem_filter.mpr ⟨hv,decide_eq_false hnv⟩⟩
  have hpos := hp.trans (d6_physical_pos_eq_posOf x w i (j:=u.1) (s:=u.2) ha).1
  have hcorr := (ReqRead.u_corr hd Q ε h p x w η I q.1 i hdm hu hst).trans
    (Terminal.corrections_le hd Q ε h p x w η (shifted_mark hd) (shifted_slope hd)
      ht hw hs I q.1 (hch.imp_right Or.inl) a u ha hpos hlegs hsz)
  rw [hr]
  refine (mul_le_mul_of_nonneg_right hcorr
    (inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((MatJoint.signal_screen hd Q ε h p x w η a hl).trans
    (le_add_of_nonneg_left zero_le_one)) hn

variable {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

private theorem scalar_geometry (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hdm : D4.demand q.1) :
    ReqRead.UTerm L₀ q.1 ∧ q.1.traj = R₀ q.1 ∧ 1 ≤ R₀ q.1 ∧ q.2.nm = none ∧
    (∀ leg ∈ q.1.legs, leg.length ≤ Terminal.size q.1 + 6) ∧
    Terminal.size q.1 ≤ x.t + 2 * Fintype.card x.V + 4 := by
  have hz := (ho _ hI).2.2.2 q hq
  obtain ⟨front,hf,y,hr,t,ht',he⟩ := split_rows (hc.decorate (List.ne_nil_of_mem hI))
    hI (ho _ hI).1
  have hy : q = y := by
    rw [hr] at hq
    rcases List.mem_append.mp hq with hq|hq
    · simp [D4.demand,S1.stop_of_front hf q hq] at hdm
    exact List.mem_singleton.mp hq
  subst y
  have hm : D4.demand t.1 := by simpa only [D4.demand,he.ch] using hdm
  rw [he.term] at hz
  obtain ⟨A,hA,hlegs,_⟩ := S1.C1c.atSlot_demand ht' hm
  obtain ⟨_,_,_,ha,_⟩ := S1.C1c.arms_spec x w hA
  obtain ⟨_,hl,hsize⟩ := Terminal.atSlot_caps L₀ x w _ _ _ _ ht'
  refine ⟨?_,?_,?_,he.nm.trans (S1.D1.atSlot_legs ht').2.2.1,?_⟩
  · rw [he.row (ReqRead.UTerm L₀) (fun _ => rfl)]
    exact ReqRead.slot_uTerm ht' hm hz
  · rw [he.traj,he.row ReqRead.armIndex (fun _ => rfl)]
    exact ReqRead.slot_traj L₀ x w _ _ _ _ _ ht' hm
  · simp [ReqRead.armIndex,D4.mainLeg,he.legs,hlegs,ha]
  · rw [he.legs,he.row Terminal.size (fun _ => rfl)]
    exact ⟨hl,hsize⟩

private theorem scalar_cap (hdm : D4.demand q.1) (htr : q.1.traj = R₀ q.1)
    (i : D6.Index d x.t) (hp : q.1.pos = posOf x i) (hk : q.1.pos < x.t + 1)
    (hne : unitBefore L₀ p x w η I.recd q.1 i ≠ 0) :
    q.1.pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1 (R₀ q.1) := by
  have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
  have ht : (D4.mainLeg q.1).length - 2 ≤ D4.lowRange L₀ q.1 := by
    unfold D4.lowRange SCStops.Ng
    let N := 1 + SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
    have hn : (D4.mainLeg q.1).length - 2 ≤ N := by
      unfold ReqRead.armIndex at htr
      unfold N SCStops.gOf
      omega
    exact hn.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _))
  refine mem_filter.mpr ⟨mem_range.mpr hk,?_⟩
  change (((D4.mainLeg q.1).length - 1 - 1 : ℕ) : ℕ∞) ≤
    Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm q.1.pos
  rw [Nat.sub_sub]
  exact ReqRead.demand_before_cap (w:=w) η I.recd q (of_decide_eq_true hdm) i hp ht hne

/-- An individual physical or auxiliary terminal is paid by its unwired arm. -/
theorem scalar_major (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hdm : D4.demand q.1) :
    Real.exp (MatJoint.charge hd ε h q.1) * rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≤
      scalarPrice hd ε x w (scalarBase hd ε h) (P7K.S2w.unw q) := by
  change _ ≤ scalarPrice hd ε x w (scalarBase hd ε h) q
  have hn := scalarPrice_nn hd ε x w (scalarBase_nn hd ε h) q
  have hz := (ho _ hI).2.2.2 q hq
  obtain ⟨hu,htr,hR,hnm,hl,hsz⟩ := scalar_geometry hd Q ε h p x w hc ho hI hq hdm
  rw [rowMajor]
  cases hi : D6.index x I.recd q with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,zero_mul,mul_zero]
    exact hn
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    by_cases hne : unitBefore L₀ p x w η I.recd q.1 i = 0
    · simp only [hne,norm_zero,mul_zero,zero_mul]
      exact hn
    let b : D8.Request x := ⟨w,I.recd,q,i⟩
    obtain ⟨k,l,hk,hp,_⟩ := P7.directional_index x b hi hnm
    change i = .inr (k,l) at hk
    have hv : i ∈ rowsV d x.t 1 (D0.roles d) := by
      rw [hk]
      exact mem_filter.mpr ⟨mem_univ _,trivial⟩
    have hpos : q.1.pos = posOf x i := by rw [hk]; exact hp.symm
    have hlen : i.len = 0 := by rw [hk]; rfl
    have hlt : q.1.pos < x.t + 1 := lt_of_eq_of_lt hp.symm k.isLt
    have hcap := scalar_cap hd Q ε h p x w η (I:=I) (q:=q) hdm htr i hpos hlt hne
    have hr : 0 ≤ rebate x M₀ (I.recd,q) := by
      unfold rebate
      split
      · exact (inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)).le
      · exact zero_le_one
    have hb := scalar_row hd Q ε h p x w η ht hw hs I.recd q hdm hu hl hsz i hi hv hlen hpos hne
    have hq' := (ShortForm.queryPrice_pos hd ε h q.1.traj (A₀ q.1)).le
    have hrow := mul_le_mul (altAgy.multiplier_norm_le hd x w q) hb
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hr) (Nat.cast_nonneg _)
    let X := C₀ * ShortForm.queryPrice hd ε h q.1.traj (A₀ q.1) *
      Real.exp (4*s₀*(q.1.traj:ℝ)) * Real.exp (5*s₀*(A₀ q.1:ℝ)) *
      Real.exp (-(s₀*(J₀ q.1:ℝ)))
    have hX : 0 ≤ X := by unfold X; positivity
    rw [scalarPrice,if_pos hcap]
    refine (mul_le_mul_of_nonneg_right (scalar_charge hd Q ε h q.1 hu)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hrow hX).trans ?_)
    · unfold X
      ring
    have hB := zero_le_one.trans (scalar_factor hd ε h)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (scalar_price hd ε h q.1 hdm htr hR)
      (show 0 ≤ (d:ℝ)*B₀*C₀*Real.exp (-(s₀*(J₀ q.1:ℝ))) by positivity)).trans_eq ?_)
    · unfold X
      ring
    · unfold scalarBase
      ring

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
