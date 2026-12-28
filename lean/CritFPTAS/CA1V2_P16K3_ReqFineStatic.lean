import CritFPTAS.CA1V2_P16K3_ArrowSharp
import CritFPTAS.CA1V2_P16K3_ReqParts

/-! # Scalar and matrix row prices after the issuer discount

The named and directional menus have the same arm geometry.  The discount
pays for the screen at the actual issuer, leaving half the name span and
a geometric factor in the high correction depth. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open private MatJoint.base MatJoint.base_nn MatJoint.high_nn MatJoint.full
  MatJoint.unit_slot MatJoint.discount MatJoint.trivial_unit from CritFPTAS.CA1V2_P16K3_MatU
open private ReqRead.z_label ReqRead.UTerm ReqRead.slot_uTerm ReqRead.u_trivial
  from CritFPTAS.CA1V2_P16K3_ReqArm
open private Arrow.sharp_high from CritFPTAS.CA1V2_P16K3_ArrowSharp

namespace ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 P16K altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal MatJoint
open P7K SCShort altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D₀))
local notation "ι₀" => (StopsSrc.ι α₀)
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D₀))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "E₀" => (screen hd Q ε h p x w η)
local notation "M₀" => (ReqRead.terminalCharge hd Q ε h p x w η)
local notation "r₂" => (ReqRead.terminalRate hd ε h)
local notation "s₀" => (D0.small hd ε)
local notation "τ₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)

set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D₀))

variable {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {t q : D4.Inc d}

private theorem sharp_length (hq : t ∈ D4.atSlot L₀ x w wd j name s)
    (hm : D4.demand t.1) :
    t.1.traj = ReqRead.armIndex t.1 ∧ MatJoint.length t.1 = ReqRead.armIndex t.1 := by
  obtain ⟨_,_,hl,_⟩ := S1.C1c.atSlot_demand hq hm
  exact ⟨ReqRead.slot_traj L₀ x w _ _ _ _ _ hq hm, Arrow.scalar_length (by simp [hl])⟩

private theorem sharp_static (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : D4.demand q.1) (hs : q.1.term = .static)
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
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : D4.demand q.1) (hs : q.1.term = .u2lo) (hqy : q.1.qry = D4.lowRange L₀ q.1)
    (I : IRec2 d) (i : (α₀).ι) {s' : Fin d} (ha : D6.physical x w i.1 = some (j,s')) :
    ‖unitBefore L₀ p x w η I q.1 i.1‖ * Real.exp (MatJoint.charge hd ε h q.1) ≤ MatJoint.fixed hd ε h q.1 *
      (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  have hdlo : 0 ≤ (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  by_cases hn : unitBefore L₀ p x w η I q.1 i.1 = 0
  · rw [hn,norm_zero,zero_mul]
    exact mul_nonneg (paid_nonneg hd ε h _ _) hdlo
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
  obtain ⟨hpos,_,hsz⟩ := atSlot_caps L₀ x w wd j name s hq
  obtain ⟨n,z,_,ha',_,hb⟩ := low_weight hd Q ε h p x w η ht hw hη I q.1
    (hch.imp_right Or.inl) hs q.2 i (j,s') ha hpos hsz hn
  obtain ⟨htr,hl⟩ := sharp_length hd Q ε h x w hq hm
  have he := (ReqRead.z_label hd Q ε h p x q.1 _ hm ha').1
  rw [MatJoint.fixed,hl,he]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (MatJoint.pay hd ε h Q q.1 _ (.inr ⟨hs,hqy⟩) (htr.trans he).le) hdlo

private theorem sharp_high_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : D4.demand q.1)
    (i : ι₀) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    ArmGate.total hd Q ε h p x w η I q.1 i.1 ≤ MatJoint.base hd ε h q.1 * E₀ i := by
  have hn := screen_nonneg hd Q ε h p x w η i
  have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hm
  have hl : MatJoint.length q.1 ≤ ArmGate.span q.1 := by
    rw [(sharp_length hd Q ε h x w hq hm).2]
    unfold ReqRead.armIndex ArmGate.span ArmGate.outArm
    omega
  refine (ArmGate.paid_atSlot hd Q ε h p x w η (shifted_mark hd) (shifted_slope hd)
    ht hw hη I wd j name s hq (hch.imp_right Or.inl) i a ha _ hl).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (paid_nonneg hd ε h _ _)) hn

private theorem role_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s)
    (hm : D4.demand q.1 ∨ q.1.ch = .mat) (hz : q.1.term ≠ .z4)
    (i : ι₀) (s' : Fin d) (ha : D6.physical x w i.1 = some (j,s')) :
    Real.exp (MatJoint.full hd ε h q.1) * ‖unitBefore L₀ p x w η I q.1 i.1‖ ≤
      MatJoint.base hd ε h q.1 * (1 + E₀ i) := by
  rcases hm with hm | hm
  case inr => exact MatJoint.unit_slot hd Q ε h p x w η ht hw hη I hq hm hz i s' ha
  have hn := screen_nonneg hd Q ε h p x w η i
  have hf : MatJoint.fixed hd ε h q.1 ≤ MatJoint.base hd ε h q.1 :=
    le_add_of_nonneg_right (MatJoint.high_nn hd ε h _)
  have hE : MatJoint.base hd ε h q.1 * E₀ i ≤ MatJoint.base hd ε h q.1 * (1 + E₀ i) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (MatJoint.base_nn hd ε h _)
  rcases ReqRead.slot_uTerm hq hm hz with he | ⟨he,hqy⟩ | ⟨n,he⟩
  · simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm]
    exact (sharp_static hd Q ε h p x w η ht hw hη.1 hq hm he I i.1).trans
      (hf.trans (le_mul_of_one_le_right (MatJoint.base_nn hd ε h _) (le_add_of_nonneg_right hn)))
  · simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm]
    exact (sharp_low hd Q ε h p x w η ht hw hη.1 hq hm he hqy I i ha).trans
      ((mul_le_mul_of_nonneg_left (screen_lo hd Q ε h p x w η i)
        (paid_nonneg hd ε h _ _)).trans ((mul_le_mul_of_nonneg_right hf hn).trans hE))
  · exact (Arrow.sharp_high hd Q ε h p x w η I q.1 i.1 hm n he).trans
      ((sharp_high_slot hd Q ε h p x w η ht hw hη I hq hm i _ ha).trans hE)

variable (H : Fin (x.t+1) → ℝ) {c : List (Part d x.t)} {e : P7.Entry d}
local notation "q₀" => (Prod.snd e)
local notation "r₀" => (Prod.fst q₀)
local notation "I₀" => (Prod.fst e)
local notation "J₀" => (ReqStop.issuer x e)
local notation "f₀" => (Real.exp (s₀ / 2 * (ReqRead.foreLen I₀ q₀ : ℝ)))
local notation "K₀" => (ReqRead.offPrice hd Q ε h p x w η H e)

private theorem role_wire (hc : c ∈ D8.placements L₀ p x w) (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) :
    ∃ wd j nm s q, q ∈ D4.atSlot L₀ x w wd j nm s ∧ S3w.Same q q₀ := by
  obtain ⟨I,hI,q,hq,heq⟩ := S4c.mem_ordered x he
  rw [heq] at hm ⊢
  have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hI)
  obtain ⟨fs,wired,hf,hw,_,hc'⟩ := S1.mem_decorate.mp hdv.1
  rw [hc'] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hg⟩ := S3w.forall₂_mem hw hG
  obtain ⟨_,_,hfr⟩ := S3w.forall₂_mem hf hF
  change q ∈ D4.rows G.recd at hq
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hg
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [S3w.rows_project] at hq
  obtain ⟨u,hu,ha⟩ := S3w.forall₂_mem hqs hq
  have hs := S3w.arrows_same ha
  rcases S1.Geo.frame_row_shape x w hfr hu with hstop | ⟨wd,nm,s,hslot,_⟩
  · change D4.demand q.1 ∨ q.1.ch = .mat at hm
    simp [D4.demand,hs.ch,hstop.1] at hm
  exact ⟨wd,_,nm,s,u,hslot,hs⟩

private theorem trivial_role (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hm : D4.demand r ∨ r.ch = .mat)
    (htriv : D6.physical x w i = none ∨
      ∃ j s, D6.physical x w i = some (j,s) ∧ D6.weight x w i (some (j,s)) = 1) :
    unitBefore L₀ p x w η I r i = 0 := by
  rcases hm with hm | hm
  · exact ReqRead.u_trivial hd Q ε h p x w η I r i (of_decide_eq_true hm) htriv
  · exact MatJoint.trivial_unit hd Q ε h p x w η I r i hm htriv

private theorem unit_discount (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) (hz : (r₀).term ≠ .z4)
    (i : D6.Index d x.t) (hi : D6.index x I₀ q₀ = some i) :
    Real.exp (-(M₀ J₀)) * (Real.exp (MatJoint.full hd ε h r₀) * ‖unitBefore L₀ p x w η I₀ r₀ i‖) ≤
      MatJoint.base hd ε h r₀ * ((1 + r₂⁻¹) * f₀) := by
  have hf : ReqRead.foreLen I₀ q₀ = i.len := by
    let b : D8.Request x := ⟨w,I₀,q₀,i⟩
    by_cases hn : (q₀).2.nm.isSome
    · obtain ⟨j,hj,_,hl,_⟩ := P7.ordinary_index x b hi hn
      change i = .inl j at hj
      rw [ReqRead.foreLen,if_pos hn,hj]
      exact hl.symm
    · obtain ⟨j,k,hj,_⟩ := P7.directional_index x b hi (Option.not_isSome_iff_eq_none.mp hn)
      change i = .inr (j,k) at hj
      rw [ReqRead.foreLen,if_neg hn,hj]
      rfl
  have hn : 0 ≤ MatJoint.base hd ε h r₀ * ((1 + r₂⁻¹) * f₀) :=
    mul_nonneg (MatJoint.base_nn hd ε h _) (mul_nonneg (add_nonneg zero_le_one
      (inv_nonneg.mpr (ReqRead.terminalRate_pos hd ε h).le)) (Real.exp_pos _).le)
  obtain ⟨hv,hp⟩ := ReqRead.valid_index hd Q ε h p x w c hr hc he hi
  cases ha : D6.physical x w i with
  | none =>
    rw [trivial_role hd Q ε h p x w η _ _ i hm (.inl ha),norm_zero,mul_zero,mul_zero]
    exact hn
  | some u =>
    by_cases ht' : D6.weight x w i (some u) = 1
    · rw [trivial_role hd Q ε h p x w η _ _ i hm (.inr ⟨u.1,u.2,ha,ht'⟩),norm_zero,mul_zero,mul_zero]
      exact hn
    have hne : D6.weight x w i (D6.book x w i) ≠ 1 := by
      rwa [D6.book_weight,D6.physical_placed x w i u ha]
    let a : ι₀ := ⟨i,mem_filter.mpr ⟨hv,decide_eq_false hne⟩⟩
    have hpos : (r₀).pos = u.1 := hp.trans (d6_physical_pos_eq_posOf x w i (j:=u.1) (s:=u.2) ha).1
    obtain ⟨wd,j,nm,s,q,hq,hs⟩ := role_wire hd Q ε h p x w hc he hm
    have hj : j = u.1 := (atSlot_caps L₀ x w wd j nm s hq).1.symm.trans (hs.pos.symm.trans hpos)
    have ha' : D6.physical x w a.1 = some (j,u.2) := by rw [hj]; exact ha
    have hb := role_slot hd Q ε h p x w η ht hw hη I₀ hq
      (by simpa only [D4.demand,hs.ch] using hm)
      (fun he => hz (hs.term.trans he)) a u.2 ha'
    rw [← hs.row (MatJoint.full hd ε h) (fun _ => rfl),
      ← hs.row (fun r => unitBefore L₀ p x w η I₀ r a.1) (fun _ => rfl),
      ← hs.row (MatJoint.base hd ε h) (fun _ => rfl)] at hb
    rw [ReqRead.terminal_site hd Q ε h p x w η hr hc he a hi,hf]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (MatJoint.discount hd Q ε h p x w η a) (MatJoint.base_nn hd ε h _)

private theorem capped_full (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (MatJoint.full hd ε h r₀) * K₀ ≤ (d:ℝ) * (MatJoint.base hd ε h r₀ * ((1 + r₂⁻¹) * f₀)) := by
  have hst : (r₀).ch ≠ .stop := by intro hs; simp [D4.demand,hs] at hm
  have hfo : (r₀).ch ≠ .fore := by intro hs; simp [D4.demand,hs] at hm
  have hplain : K₀ ≤ Real.exp (-(M₀ J₀)) * ‖unitFixedRow L₀ p x w hd η e‖ := by
    simp only [ReqRead.offPrice,if_neg hz,if_neg hst,if_neg hfo]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hplain (Real.exp_pos _).le).trans ?_
  cases hi : D6.index x I₀ q₀ with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (MatJoint.base_nn hd ε h _)
      (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (ReqRead.terminalRate_pos hd ε h).le))
        (Real.exp_pos _).le))
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul (altAgy.multiplier_norm_le hd x w q₀)
      (unit_discount hd Q ε h p x w η hr ht hw hη hc he hm hz i hi)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
      (Nat.cast_nonneg _))
    ring

/-- This sharper estimate keeps all the high-depth and alternative decay. -/
theorem static_charge (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w) (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (MatJoint.charge hd ε h r₀) * K₀ ≤
      uValue hd ε (uCoef hd ε h) r₀ * f₀ := by
  let t := 4 * s₀ * (uDepth (r₀).term : ℝ)
  have hh := mul_le_mul_of_nonneg_right
    (capped_full hd Q ε h p x w η H hr ht hw hη hc he hm hz) (Real.exp_pos (-t)).le
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [mul_right_comm _ K₀,← Real.exp_add]
    unfold MatJoint.full
    dsimp [t]
    rw [add_neg_cancel_right]
  · unfold uValue uCoef MatJoint.base MatJoint.fixed MatJoint.paid ArmGate.paid ArmGate.extra
    dsimp [t]
    ring

local notation "σ₀" => (s₀ / 65536)

def tilt (r : RowD) : ℝ :=
  τ₀ * ((r.kappa : ℝ) + 1) + 8 * σ₀ * ((r.suppWin.card : ℝ) + 2) +
    s₀ * (2 + (r.traj : ℝ))

private theorem margin (r : RowD) :
    tilt hd ε h r + 8 * σ₀ * (r.suppWin.card : ℝ) ≤ MatJoint.charge hd ε h r := by
  have hw : r.suppWin.card ≤ (r.alt.map Prod.fst).getD 0 := by
    cases ha : r.alt <;> simp [RowD.suppWin,ha,Nat.card_Icc]
  have hsw := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hw) (D0.small_pos hd h).le
  have hst := mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg (α:=ℝ) r.traj)
  have hsa := mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg (α:=ℝ) ((r.alt.map Prod.fst).getD 0))
  have hδ := mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg (α:=ℝ) (r.suppWin.card+1))
  unfold tilt MatJoint.charge Terminal.size
  push_cast at hδ ⊢
  linarith only [D0.small_pos hd h,hsw,hst,hsa,hδ]

theorem tilt_le (r : RowD) : tilt hd ε h r ≤ MatJoint.charge hd ε h r := by
  have hs := D0.small_pos hd h
  exact (le_add_of_nonneg_right (by positivity)).trans (margin hd ε h r)

theorem static_row (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w) (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (tilt hd ε h r₀) * K₀ ≤ uValue hd ε (uCoef hd ε h) r₀ * f₀ :=
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (tilt_le hd ε h _))
    (ReqRead.offPrice_nn hd Q ε h p x w η H e)).trans
      (static_charge hd Q ε h p x w η H hr ht hw hη hc he hm hz)

local notation "β₀" => (D0.beta hd ε)
local notation "ℓ₀" => (MatJoint.length r₀)

/-- The shape bound can retain a geometric penalty in both the window
cardinality and the correction depth without a new row coefficient. -/
theorem static_decay (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w) (he : e ∈ P7.ordered x c)
    (hm : D4.demand r₀ ∨ (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (tilt hd ε h r₀) * K₀ ≤
      uCoef hd ε h * f₀ * ((d:ℝ)⁻¹)^ℓ₀ *
        Real.exp (19 * β₀ * (ℓ₀ : ℝ) - 8 * σ₀ *
          (((r₀).suppWin.card : ℝ) + (uDepth (r₀).term : ℝ))) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (static_charge hd Q ε h p x w η H hr ht hw hη hc he hm hz)
    (Real.exp_pos (tilt hd ε h r₀ - MatJoint.charge hd ε h r₀)).le
  rw [← mul_assoc, ← Real.exp_add, sub_add_cancel] at h₁
  refine h₁.trans ?_
  have hd' : dpow (d-1) (ℓ₀ : ℝ) = ((d:ℝ)⁻¹)^ℓ₀ := by
    rw [dpow, Nat.sub_add_cancel (by omega : 1 ≤ d), Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast, inv_pow]
  rw [uValue,hd']
  calc
    _ = uCoef hd ε h * f₀ * ((d:ℝ)⁻¹)^ℓ₀ *
        Real.exp ((tilt hd ε h r₀ - MatJoint.charge hd ε h r₀) +
          (19 * β₀ * (ℓ₀ : ℝ) - 2 * β₀ * (((r₀).alt.map Prod.fst).getD 0 : ℕ)) +
          -(4 * s₀ * (uDepth (r₀).term : ℝ))) := by
            simp only [Real.exp_add]
            ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (uCoef_nn hd ε h)
        (Real.exp_pos _).le) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _))
      apply Real.exp_le_exp.mpr
      have hb := mul_nonneg (D0.beta_pos hd h).le
        (Nat.cast_nonneg (α:=ℝ) (((r₀).alt.map Prod.fst).getD 0))
      have hs := mul_nonneg (D0.small_pos hd h).le
        (Nat.cast_nonneg (α:=ℝ) (uDepth (r₀).term))
      linarith only [margin hd ε h r₀,hb,hs]

end ReqFine
end CritFPTAS.CA1V2J.P16.P16K3
end
