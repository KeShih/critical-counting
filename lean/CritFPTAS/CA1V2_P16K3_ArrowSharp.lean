import CritFPTAS.CA1V2_P16K3_ArrowScalar

/-! A single physical or auxiliary arm occupies one trajectory.
We keep the full depth discount of its high corrections. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open private MatJoint.base MatJoint.base_nn MatJoint.high_nn MatJoint.full
  from CritFPTAS.CA1V2_P16K3_MatU
open private MatJoint.opt_loss MatJoint.signal_paid from CritFPTAS.CA1V2_P16K3_MatOpt
open private ReqRead.z_label ReqRead.UTerm ReqRead.slot_uTerm ReqRead.u_trivial
  from CritFPTAS.CA1V2_P16K3_ReqArm
open private Arrow.scalar_geometry Arrow.scalar_cap from CritFPTAS.CA1V2_P16K3_ArrowScalar
namespace Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 P16K altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal MatJoint
open P7K SCShort altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)
local notation "E₀" => (screen hd Q ε h p x w η)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "κ₀" => (Multi.scale hd ε h)
local notation "s₀" => (D0.small hd ε)
local notation "B₀" => (1 + 4 / κ₀)

local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D₀))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))

set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D₀))

def scalarSharpBase : ℝ := optCoef hd ε h

theorem scalarSharpBase_nn : 0 ≤ scalarSharpBase hd ε h := optCoef_nn hd ε h

theorem scalar_length {r : RowD} (hn : r.legs[1]? = none) :
    MatJoint.length r = ReqRead.armIndex r := by
  have ht : D4.testLeg r = D4.mainLeg r := by simp [D4.testLeg,hn]
  have hm : (D4.mainLeg r).length - 1 ≤ common r := by
    unfold common
    rw [ht,min_self]
    exact Nat.le_findGreatest le_rfl rfl
  have hs : common r ≤ (D4.mainLeg r).length - 1 :=
    (Nat.findGreatest_le _).trans (min_le_left _ _)
  unfold MatJoint.length ReqRead.armIndex
  rw [ht]
  omega

variable {wd j : ℕ} {s : Fin d} {t q : D4.Inc d}

private theorem sharp_length (hq : t ∈ D4.atSlot L₀ x w wd j none s)
    (hm : D4.demand t.1) :
    t.1.traj = ReqRead.armIndex t.1 ∧ MatJoint.length t.1 = ReqRead.armIndex t.1 := by
  obtain ⟨_,_,hl,_⟩ := S1.C1c.atSlot_demand hq hm
  exact ⟨ReqRead.slot_traj L₀ x w _ _ _ _ _ hq hm, scalar_length (by simp [hl])⟩

private theorem sharp_static (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j none s) (hm : D4.demand q.1) (hs : q.1.term = .static)
    (I : IRec2 d) (i : D6.Index d x.t) :
    ‖unitBefore L₀ p x w η I q.1 i‖ * Real.exp (MatJoint.charge hd ε h q.1) ≤ MatJoint.fixed hd ε h q.1 := by
  by_cases hn : unitBefore L₀ p x w η I q.1 i = 0
  · rw [hn,norm_zero,zero_mul]
    exact paid_nonneg hd ε h _ _
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
  obtain ⟨n,z,_,ha,_,hb⟩ := static_weight hd Q ε h p x w η I q.1 i ht hw hη q.2
    (hch.imp_right Or.inl) hs hn
  obtain ⟨htr,hl⟩ := sharp_length hd Q ε h x w hq hm
  have he := (ReqRead.z_label hd Q ε h p x q.1 _ hm ha).1
  rw [MatJoint.fixed,hl,he]
  refine le_trans ?_ (MatJoint.pay hd ε h Q q.1 _ (.inl hs) (htr.trans he).le)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine hb.trans (le_mul_of_one_le_right (weight_nonneg hd ε h _ _) ?_)
  exact Real.one_le_exp (mul_nonneg (D0.beta_pos hd h).le (Nat.cast_nonneg _))

private theorem sharp_low (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j none s) (hm : D4.demand q.1) (hs : q.1.term = .u2lo) (hqy : q.1.qry = D4.lowRange L₀ q.1)
    (I : IRec2 d) (i : (α₀).ι) {s' : Fin d} (ha : D6.physical x w i.1 = some (j,s')) :
    ‖unitBefore L₀ p x w η I q.1 i.1‖ * Real.exp (MatJoint.charge hd ε h q.1) ≤ MatJoint.fixed hd ε h q.1 *
      (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  have hdlo : 0 ≤ (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  by_cases hn : unitBefore L₀ p x w η I q.1 i.1 = 0
  · rw [hn,norm_zero,zero_mul]
    exact mul_nonneg (paid_nonneg hd ε h _ _) hdlo
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
  obtain ⟨hpos,_,hsz⟩ := atSlot_caps L₀ x w wd j none s hq
  obtain ⟨n,z,_,ha',_,hb⟩ := low_weight hd Q ε h p x w η ht hw hη I q.1
    (hch.imp_right Or.inl) hs q.2 i (j,s') ha hpos hsz hn
  obtain ⟨htr,hl⟩ := sharp_length hd Q ε h x w hq hm
  have he := (ReqRead.z_label hd Q ε h p x q.1 _ hm ha').1
  rw [MatJoint.fixed,hl,he]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (MatJoint.pay hd ε h Q q.1 _ (.inr ⟨hs,hqy⟩) (htr.trans he).le) hdlo

private theorem sharp_high (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hm : D4.demand r) (j : ℕ) (hj : r.term = .u2hi j) :
    Real.exp (MatJoint.full hd ε h r) * ‖unitBefore L₀ p x w η I r i‖ ≤
      ArmGate.total hd Q ε h p x w η I r i := by
  have he : {r with term := .u2hi j} = r := by rw [← hj]
  have hc : MatJoint.full hd ε h r = ArmGate.charge hd ε h r j := by
    unfold MatJoint.full MatJoint.charge ArmGate.charge
    rw [he, hj]
    simp only [uDepth, Nat.cast_add]
    ring
  by_cases hg : D4.lowRange L₀ r ≤ j ∧ j < (A₀).F.R i
  · have hh := single_le_sum (s := Ico (D4.lowRange L₀ r) ((A₀).F.R i))
      (f := fun k : ℕ => Real.exp (ArmGate.charge hd ε h r k) *
        ‖D8.before L₀ p x w Y₀ I {r with term := .u2hi k} i‖)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mem_Ico.mpr hg)
    have hch : r.ch = .phys ∨ r.ch = .aux := of_decide_eq_true hm
    have hne : r.ch ≠ .mat := by rcases hch with h|h <;> simp [h]
    rw [he, before_initial, matScale, if_neg hne, one_mul] at hh
    rwa [hc]
  have hz : unitBefore L₀ p x w η I r i = 0 := by
    have hch : r.ch = .phys ∨ r.ch = .aux := of_decide_eq_true hm
    rcases hch with hc|hc <;>
      simp only [unitBefore, hc, hj, reduceCtorEq, ↓reduceIte, if_neg hg, ite_self]
  rw [hz, norm_zero, mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private theorem sharp_high_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : q ∈ D4.atSlot L₀ x w wd j none s) (hm : D4.demand q.1)
    (i : ι₀) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    ArmGate.total hd Q ε h p x w η I q.1 i.1 ≤ MatJoint.base hd ε h q.1 * E₀ i := by
  have hn := screen_nonneg hd Q ε h p x w η i
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
  have hl : MatJoint.length q.1 ≤ ArmGate.span q.1 := by
    rw [(sharp_length hd Q ε h x w hq hm).2]
    unfold ReqRead.armIndex ArmGate.span ArmGate.outArm
    omega
  refine (ArmGate.paid_atSlot hd Q ε h p x w η (shifted_mark hd) (shifted_slope hd)
    ht hw hη I wd j none s hq (hch.imp_right Or.inl) i a ha _ hl).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (paid_nonneg hd ε h _ _)) hn

private theorem sharp_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : t ∈ D4.atSlot L₀ x w wd j none s)
    (hm : D4.demand t.1) (hz : t.1.term ≠ .z4)
    (i : ι₀) (hl : i.1.len = 0) (s' : Fin d) (ha : D6.physical x w i.1 = some (j,s')) :
    Real.exp (MatJoint.full hd ε h t.1) * ‖unitBefore L₀ p x w η I t.1 i.1‖ *
      (if t.1.term = .static then 1 else (M₀ (Stop.issuerTime i.1))⁻¹) ≤
      MatJoint.base hd ε h t.1 * B₀ := by
  have hn := screen_nonneg hd Q ε h p x w η i
  have hM := inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η (Stop.issuerTime i.1))
  have hf : MatJoint.fixed hd ε h t.1 ≤ MatJoint.base hd ε h t.1 := le_add_of_nonneg_right (MatJoint.high_nn hd ε h _)
  rcases ReqRead.slot_uTerm hq hm hz with he|⟨he,hqy⟩|⟨n,he⟩
  · rw [if_pos he, mul_one]
    simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm]
    exact (sharp_static hd Q ε h p x w η ht hw hs.1 hq hm he I i.1).trans
      (hf.trans (le_mul_of_one_le_right (MatJoint.base_nn hd ε h _)
        (le_add_of_nonneg_right (MatJoint.opt_loss hd ε h))))
  · rw [if_neg (show t.1.term ≠ .static by rw [he]; decide)]
    simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm (Real.exp _)]
    have hb := (sharp_low hd Q ε h p x w η ht hw hs.1 hq hm he hqy I i ha).trans
      ((mul_le_mul_of_nonneg_left (screen_lo hd Q ε h p x w η i)
        (paid_nonneg hd ε h _ _)).trans (mul_le_mul_of_nonneg_right hf hn))
    exact (mul_le_mul_of_nonneg_right hb hM.le).trans (MatJoint.signal_paid hd Q ε h p x w η i hl _)
  · rw [if_neg (show t.1.term ≠ .static by rw [he]; simp)]
    have hb := (sharp_high hd Q ε h p x w η I t.1 i.1 hm n he).trans
      (sharp_high_slot hd Q ε h p x w η ht hw hs I hq hm i _ ha)
    exact (mul_le_mul_of_nonneg_right hb hM.le).trans (MatJoint.signal_paid hd Q ε h p x w η i hl _)

private theorem sharp_unit (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (ht' : t ∈ D4.atSlot L₀ x w wd j none s) (he : S3w.Same t q)
    (hm : D4.demand q.1) (hz : q.1.term ≠ .z4)
    (i : D6.Index d x.t) (hi : D6.index x I q = some i) :
    Real.exp (MatJoint.full hd ε h q.1) * ‖unitBefore L₀ p x w η I q.1 i‖ *
      Arrow.rebate x M₀ (I,q) ≤ MatJoint.base hd ε h q.1 * B₀ := by
  have hch : D4.demand t.1 := by simpa only [D4.demand, he.ch] using hm
  have hne : t.1.term ≠ .z4 := fun h => hz (he.term.trans h)
  have hn : 0 ≤ MatJoint.base hd ε h q.1 * B₀ :=
    mul_nonneg (MatJoint.base_nn hd ε h _) (add_nonneg zero_le_one (MatJoint.opt_loss hd ε h))
  have hnm : q.2.nm = none := he.nm.trans (S1.D1.atSlot_legs ht').2.2.1
  let b : D8.Request x := ⟨w,I,q,i⟩
  obtain ⟨k,l,hk,hp,_⟩ := P7.directional_index x b hi hnm
  change i = .inr (k,l) at hk
  have hv : i ∈ rowsV d x.t 1 (D0.roles d) := by
    rw [hk]
    exact mem_filter.mpr ⟨mem_univ _,trivial⟩
  have hpos : q.1.pos = posOf x i := by rw [hk]; exact hp.symm
  have hlen : i.len = 0 := by rw [hk]; rfl
  cases ha : D6.physical x w i with
  | none =>
    rw [ReqRead.u_trivial hd Q ε h p x w η _ _ i (of_decide_eq_true hm) (.inl ha),norm_zero,mul_zero,zero_mul]
    exact hn
  | some u =>
    by_cases hu : D6.weight x w i (some u) = 1
    · rw [ReqRead.u_trivial hd Q ε h p x w η _ _ i (of_decide_eq_true hm) (.inr ⟨u.1,u.2,ha,hu⟩),
        norm_zero,mul_zero,zero_mul]
      exact hn
    have hnv : D6.weight x w i (D6.book x w i) ≠ 1 := by
      rwa [D6.book_weight,D6.physical_placed x w i u ha]
    let a : ι₀ := ⟨i,mem_filter.mpr ⟨hv,decide_eq_false hnv⟩⟩
    have hpu := hpos.trans (d6_physical_pos_eq_posOf x w i (j:=u.1) (s:=u.2) ha).1
    have hj : j = u.1 := (atSlot_caps L₀ x w wd j none s ht').1.symm.trans (he.pos.symm.trans hpu)
    have ha' : D6.physical x w a.1 = some (j,u.2) := by rw [hj]; exact ha
    have hsite : Arrow.issuing x (I,q) = Stop.issuerTime i := by
      simp only [Arrow.issuing,hi,Option.map_some,Option.getD_some]
      rw [hk]
      rfl
    have hr : Arrow.rebate x M₀ (I,q) =
        (if t.1.term = .static then 1 else (M₀ (Stop.issuerTime i))⁻¹) := by
      rw [Arrow.rebate,hsite]
      have hc : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
      rcases ReqRead.slot_uTerm ht' hch hne with hh|⟨hh,_⟩|⟨n,hh⟩ <;>
        rcases hc with hq|hq <;> simp [Arrow.marked,hq,D4.short,he.term,hh]
    rw [hr,he.row (MatJoint.full hd ε h) (fun _ => rfl),
      he.row (fun r => unitBefore L₀ p x w η I r i) (fun _ => rfl),
      he.row (MatJoint.base hd ε h) (fun _ => rfl)]
    exact sharp_slot hd Q ε h p x w η ht hw hs I ht' hch hne a hlen u.2 ha'

private theorem sharp_full (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (ht' : t ∈ D4.atSlot L₀ x w wd j none s) (he : S3w.Same t q)
    (hm : D4.demand q.1) (hz : q.1.term ≠ .z4) :
    Real.exp (MatJoint.full hd ε h q.1) * Arrow.rowMajor hd Q ε h p x w η M₀ (I,q) ≤
      (d:ℝ) * (MatJoint.base hd ε h q.1 * B₀) := by
  rw [Arrow.rowMajor]
  cases hi : D6.index x I q with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,zero_mul,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (MatJoint.base_nn hd ε h _)
      (add_nonneg zero_le_one (MatJoint.opt_loss hd ε h)))
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    have hr : 0 ≤ Arrow.rebate x M₀ (I,q) := by
      unfold Arrow.rebate
      split
      · exact (inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)).le
      · exact zero_le_one
    have hb := sharp_unit hd Q ε h p x w η ht hw hs I ht' he hm hz i hi
    refine le_trans (le_of_eq ?_) (mul_le_mul (altAgy.multiplier_norm_le hd x w q) hb
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hr) (Nat.cast_nonneg _))
    ring

/-- Optional scalar rows pay the full tilt at the single-arm length.
The constant is independent of the quadrature, data and sample. -/
theorem scalar_sharp (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {c : List (Part d x.t)}
    (hc : Arrow.Context L₀ p x w c) (ho : isOpt L₀ p x c)
    {I : Part d x.t} (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hm : D4.demand q.1) :
    Real.exp (MatJoint.charge hd ε h q.1) * Arrow.rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≤
      uValue hd ε (scalarSharpBase hd ε h) (P7K.S2w.unw q).1 := by
  change _ ≤ uValue hd ε (scalarSharpBase hd ε h) q.1
  have hz := (ho _ hI).2.2.2 q hq
  obtain ⟨front,hf,y,hr,t,ht',he⟩ := Arrow.split_rows (hc.decorate (List.ne_nil_of_mem hI))
    hI (ho _ hI).1
  have hy : q = y := by
    rw [hr] at hq
    rcases List.mem_append.mp hq with hq|hq
    · simp [D4.demand,S1.stop_of_front hf q hq] at hm
    exact List.mem_singleton.mp hq
  subst y
  let z := 4 * s₀ * (uDepth q.1.term : ℝ)
  have hh := mul_le_mul_of_nonneg_right
    (sharp_full hd Q ε h p x w η ht hw hs I.recd ht' he hm hz) (Real.exp_pos (-z)).le
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [mul_right_comm _ (Arrow.rowMajor hd Q ε h p x w η M₀ (I.recd,q)),← Real.exp_add]
    unfold MatJoint.full
    dsimp [z]
    rw [add_neg_cancel_right]
  · unfold uValue scalarSharpBase optCoef MatJoint.base MatJoint.fixed MatJoint.paid ArmGate.paid ArmGate.extra
    dsimp [z]
    ring


theorem scalar_gate {c : List (Part d x.t)}
    (hc : Arrow.Context L₀ p x w c) (ho : isOpt L₀ p x c)
    {I : Part d x.t} (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hdm : D4.demand q.1)
    (hne : rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≠ 0) :
    q.1.pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1 (ReqRead.armIndex q.1) := by
  obtain ⟨_,htr,_,hnm,_⟩ := Arrow.scalar_geometry hd Q ε h p x w hc ho hI hq hdm
  have hz := (ho _ hI).2.2.2 q hq
  rw [rowMajor] at hne
  cases hi : D6.index x I.recd q with
  | none => simp [unitFixedRow,hi] at hne
  | some i =>
    have hu : unitBefore L₀ p x w η I.recd q.1 i ≠ 0 := by
      intro hh
      apply hne
      simp only [unitFixedRow,hi,if_neg hz,hh,mul_zero,norm_zero,zero_mul]
    let b : D8.Request x := ⟨w,I.recd,q,i⟩
    obtain ⟨k,l,hk,hp,_⟩ := P7.directional_index x b hi hnm
    change i = .inr (k,l) at hk
    have hpos : q.1.pos = posOf x i := by rw [hk]; exact hp.symm
    have hlt : q.1.pos < x.t + 1 := lt_of_eq_of_lt hp.symm k.isLt
    exact Arrow.scalar_cap hd Q ε h p x w η (I:=I) (q:=q) hdm htr i hpos hlt hu

#print axioms scalarSharpBase_nn
#print axioms scalar_length
#print axioms sharp_length
#print axioms sharp_static
#print axioms sharp_low
#print axioms sharp_high
#print axioms sharp_high_slot
#print axioms sharp_slot
#print axioms sharp_unit
#print axioms sharp_full
#print axioms scalar_sharp
#print axioms scalar_gate

end Arrow
end CritFPTAS.CA1V2J.P16.P16K3
end
