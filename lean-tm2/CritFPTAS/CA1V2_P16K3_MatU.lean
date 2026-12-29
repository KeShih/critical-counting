import CritFPTAS.CA1V2_P16K3_ArmHigh
import CritFPTAS.CA1V2_P16K3_MatUSum
import CritFPTAS.CA1V2_P16K3_ReqPrices

/-! # Prices of non-Z4 matrix rows

After the charge at the physical slot, all high corrections of a given
shape fit a single geometric series. The time discount leaves half of
the name length for the terminal word. The bounds hold on the original
slot and on the corresponding wired incidence.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 P16K altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal
open P7K P7K.S1 SCShort altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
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
local notation "C₀" => (total hd ε h + ArmGate.constant hd ε h)

def uCoef : ℝ := (d : ℝ) * (C₀ * (1 + r₂⁻¹))

private theorem uBase_nn : 0 ≤ C₀ :=
  add_nonneg (mul_nonneg (mul_nonneg (price_nonneg hd ε h) (Nat.cast_nonneg _))
    (Real.exp_pos _).le) (ArmGate.constant_nn hd ε h)

theorem uCoef_nn : 0 ≤ uCoef hd ε h :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (uBase_nn hd ε h)
    (add_nonneg zero_le_one (inv_nonneg.mpr (ReqRead.terminalRate_pos hd ε h).le)))

/-- The coefficient before paying for the terminal screen. -/
private def base (r : RowD) : ℝ :=
  fixed hd ε h r + ArmGate.paid hd ε h (length r) (ArmGate.extra r)

private theorem high_nn (r : RowD) :
    0 ≤ ArmGate.paid hd ε h (length r) (ArmGate.extra r) :=
  mul_nonneg (mul_nonneg (ArmGate.constant_nn hd ε h) (dpow_nonneg _ _)) (Real.exp_pos _).le

private theorem base_nn (r : RowD) : 0 ≤ base hd ε h r :=
  add_nonneg (paid_nonneg hd ε h _ _) (high_nn hd ε h r)

/-- The full tilt for one row, leaving the depth gate in the high case. -/
private def full (r : RowD) : ℝ :=
  charge hd ε h r + 4 * s₀ * (uDepth r.term : ℝ)

private theorem high_one (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (hm : r.ch = .mat) (j : ℕ) (hj : r.term = .u2hi j) :
    Real.exp (full hd ε h r) * ‖unitBefore L₀ p x w η I r i‖ ≤
      ArmGate.total hd Q ε h p x w η I r i := by
  have he : {r with term := .u2hi j} = r := by rw [← hj]
  have hc : full hd ε h r = ArmGate.charge hd ε h r j := by
    unfold full charge ArmGate.charge
    rw [he, hj]
    simp only [uDepth, Nat.cast_add]
    ring
  by_cases hg : D4.lowRange L₀ r ≤ j ∧ j < (A₀).F.R i
  · have hh := single_le_sum (s := Ico (D4.lowRange L₀ r) ((A₀).F.R i))
      (f := fun k : ℕ => Real.exp (ArmGate.charge hd ε h r k) *
        ‖D8.before L₀ p x w Y₀ I {r with term := .u2hi k} i‖)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mem_Ico.mpr hg)
    rw [he, before_initial, norm_mul, matScale, if_pos hm] at hh
    rw [hc]
    refine le_trans ?_ hh
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
      (Real.exp_pos _).le
  have hz : unitBefore L₀ p x w η I r i = 0 := by
    simp only [unitBefore, hm, hj, reduceCtorEq, ↓reduceIte, if_neg hg, ite_self]
  rw [hz, norm_zero, mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

variable {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}

private theorem high_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat)
    (i : ι₀) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    ArmGate.total hd Q ε h p x w η I q.1 i.1 ≤ base hd ε h q.1 * E₀ i := by
  have hn := screen_nonneg hd Q ε h p x w η i
  cases hb : q.1.legs[1]? with
  | some b =>
    rw [ArmGate.remote_total_zero hd Q ε h p x w η ht hw I wd j name s hq hb i a ha]
    exact mul_nonneg (base_nn hd ε h _) hn
  | none =>
    have hl : length q.1 ≤ ArmGate.span q.1 := by
      have htest : D4.testLeg q.1 = D4.mainLeg q.1 := by simp [D4.testLeg,hb]
      have hs : (D4.mainLeg q.1).length - 1 ≤ common q.1 := by
        unfold common
        rw [htest,min_self]
        exact Nat.le_findGreatest le_rfl rfl
      unfold length ArmGate.span ArmGate.outArm ArmGate.inArm
      rw [htest,hb]
      omega
    refine (ArmGate.paid_atSlot hd Q ε h p x w η (shifted_mark hd) (shifted_slope hd)
      ht hw hη I wd j name s hq (.inr (.inr hm)) i a ha _ hl).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (paid_nonneg hd ε h _ _)) hn

private theorem unit_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat) (hz : q.1.term ≠ .z4)
    (i : ι₀) (s' : Fin d) (ha : D6.physical x w i.1 = some (j,s')) :
    Real.exp (full hd ε h q.1) * ‖unitBefore L₀ p x w η I q.1 i.1‖ ≤
      base hd ε h q.1 * (1 + E₀ i) := by
  have hn := screen_nonneg hd Q ε h p x w η i
  have hf : fixed hd ε h q.1 ≤ base hd ε h q.1 := le_add_of_nonneg_right (high_nn hd ε h _)
  have hE : base hd ε h q.1 * E₀ i ≤ base hd ε h q.1 * (1 + E₀ i) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (base_nn hd ε h _)
  rcases (atSlot_U hq hm hz).2 with hs|hs|⟨n,hs⟩
  · simp only [full, hs, uDepth, Nat.cast_zero, mul_zero, add_zero]
    rw [mul_comm]
    exact (static_fixed hd Q ε h p x w η ht hw hη.1 hq hm hs I i.1).trans
      (hf.trans (le_mul_of_one_le_right (base_nn hd ε h _) (le_add_of_nonneg_right hn)))
  · simp only [full, hs, uDepth, Nat.cast_zero, mul_zero, add_zero]
    rw [mul_comm]
    exact (low_fixed hd Q ε h p x w η ht hw hη.1 hq hm hs I i ha).trans
      ((mul_le_mul_of_nonneg_left (screen_lo hd Q ε h p x w η i)
        (paid_nonneg hd ε h _ _)).trans ((mul_le_mul_of_nonneg_right hf hn).trans hE))
  · exact (high_one hd Q ε h p x w η I q.1 i.1 hm n hs).trans
      ((high_slot hd Q ε h p x w η ht hw hη I hq hm i _ ha).trans hE)

variable (H : Fin (x.t+1) → ℝ) (c : List (Part d x.t)) (o : P7.Occ x c)
local notation "e₀" => (List.get (P7.ordered x c) o)
local notation "q₀" => (Prod.snd e₀)
local notation "r₀" => (Prod.fst q₀)
local notation "I₀" => (Prod.fst e₀)
local notation "J₀" => (ReqStop.issuer x e₀)
local notation "f₀" => (Real.exp (s₀ / 2 * (ReqRead.foreLen I₀ q₀ : ℝ)))

theorem wired_slot (hc : c ∈ D8.placements L₀ p x w) (hm : (r₀).ch = .mat) :
    ∃ wd j nm s q, q ∈ D4.atSlot L₀ x w wd j nm s ∧ S3w.Same q q₀ := by
  obtain ⟨I,hI,q,hq,heq⟩ := S4c.mem_ordered x (List.get_mem (P7.ordered x c) o)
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
  · change q.1.ch = .mat at hm
    rw [hs.ch,hstop.1] at hm
    cases hm
  exact ⟨wd,_,nm,s,u,hslot,hs⟩

private theorem trivial_unit (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) (hm : r.ch = .mat)
    (htriv : D6.physical x w i = none ∨
      ∃ j s, D6.physical x w i = some (j,s) ∧ D6.weight x w i (some (j,s)) = 1) :
    unitBefore L₀ p x w η I r i = 0 := by
  have hA (n : ℕ) : unitAtDepth L₀ p x w η I r i n none = 0 := by
    have hem := slot_nodes_empty_of_trivial hd x w i n
      (Or.inr (htriv.imp_right fun ⟨j,s,he,h⟩ => ⟨j,s,he,Or.inr h⟩))
    simp [unitAtDepth,hm,D8.layout,hem]
  cases ht : r.term <;> simp [unitBefore,hm,ht,SC.KID.RowSplitKind.termVal,hA]

private theorem discount (i : ι₀) :
    Real.exp (-(M₀ (ReqRead.atPos hd Q ε h p x w η i))) * (1 + E₀ i) ≤
      (1 + r₂⁻¹) * Real.exp (s₀ / 2 * (i.1.len : ℝ)) := by
  let atTime := ReqRead.atPos hd Q ε h p x w η
  have hb := joint_screen hd Q ε h p x w η atTime
    (ReqRead.terminalRate_pos hd ε h) i {atTime i} (mem_singleton_self _)
  rw [sum_singleton, div_eq_mul_inv, mul_comm (Real.exp (s₀ * (i.1.len : ℝ) / 2)),
    show s₀ * (i.1.len : ℝ) / 2 = s₀ / 2 * (i.1.len : ℝ) by ring] at hb
  rw [mul_add, mul_one, add_mul, one_mul]
  apply add_le_add _ hb
  have hs := D0.small_pos hd h
  exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ReqRead.terminalCharge_nn ..))).trans
    (Real.one_le_exp (by positivity))

private theorem unit_discount (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hm : (r₀).ch = .mat) (hz : (r₀).term ≠ .z4)
    (i : D6.Index d x.t) (hi : D6.index x I₀ q₀ = some i) :
    Real.exp (-(M₀ J₀)) * (Real.exp (full hd ε h r₀) * ‖unitBefore L₀ p x w η I₀ r₀ i‖) ≤
      base hd ε h r₀ * ((1 + r₂⁻¹) * f₀) := by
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
  have hn : 0 ≤ base hd ε h r₀ * ((1 + r₂⁻¹) * f₀) :=
    mul_nonneg (base_nn hd ε h _) (mul_nonneg (add_nonneg zero_le_one
      (inv_nonneg.mpr (ReqRead.terminalRate_pos hd ε h).le)) (Real.exp_pos _).le)
  obtain ⟨hv,hp⟩ := ReqRead.valid_index hd Q ε h p x w c hr hc (List.get_mem _ o) hi
  cases ha : D6.physical x w i with
  | none =>
    rw [trivial_unit hd Q ε h p x w η _ _ i hm (.inl ha),norm_zero,mul_zero,mul_zero]
    exact hn
  | some u =>
    by_cases ht' : D6.weight x w i (some u) = 1
    · rw [trivial_unit hd Q ε h p x w η _ _ i hm (.inr ⟨u.1,u.2,ha,ht'⟩),norm_zero,mul_zero,mul_zero]
      exact hn
    have hne : D6.weight x w i (D6.book x w i) ≠ 1 := by
      rwa [D6.book_weight,D6.physical_placed x w i u ha]
    let a : ι₀ := ⟨i,mem_filter.mpr ⟨hv,decide_eq_false hne⟩⟩
    have hpos : (r₀).pos = u.1 := hp.trans (d6_physical_pos_eq_posOf x w i (j:=u.1) (s:=u.2) ha).1
    obtain ⟨wd,j,nm,s,q,hq,hs⟩ := wired_slot hd Q ε h p x w c o hc hm
    have hj : j = u.1 := (atSlot_caps L₀ x w wd j nm s hq).1.symm.trans (hs.pos.symm.trans hpos)
    have ha' : D6.physical x w a.1 = some (j,u.2) := by rw [hj]; exact ha
    have hb := unit_slot hd Q ε h p x w η ht hw hη I₀ hq (hs.ch.symm.trans hm)
      (fun he => hz (hs.term.trans he)) a u.2 ha'
    rw [← hs.row (full hd ε h) (fun _ => rfl),
      ← hs.row (fun r => unitBefore L₀ p x w η I₀ r a.1) (fun _ => rfl),
      ← hs.row (base hd ε h) (fun _ => rfl)] at hb
    rw [ReqRead.terminal_site hd Q ε h p x w η hr hc (List.get_mem _ o) a hi,hf]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (discount hd Q ε h p x w η a) (base_nn hd ε h _)

local notation "K₀" => (ReqRead.capped hd Q ε h p x w η H c o)

private theorem capped_full (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hm : (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (full hd ε h r₀) * K₀ ≤ (d:ℝ) * (base hd ε h r₀ * ((1 + r₂⁻¹) * f₀)) := by
  have hst : (r₀).ch ≠ .stop := by rw [hm]; decide
  have hfo : (r₀).ch ≠ .fore := by rw [hm]; decide
  have hplain : K₀ ≤ Real.exp (-(M₀ J₀)) * ‖unitFixedRow L₀ p x w hd η e₀‖ := by
    simp only [ReqRead.capped,if_neg hz,if_neg hst,if_neg hfo]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hplain (Real.exp_pos _).le).trans ?_
  cases hi : D6.index x I₀ q₀ with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (base_nn hd ε h _)
      (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (ReqRead.terminalRate_pos hd ε h).le))
        (Real.exp_pos _).le))
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul (altAgy.multiplier_norm_le hd x w q₀)
      (unit_discount hd Q ε h p x w η c o hr ht hw hη hc hm hz i hi)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
      (Nat.cast_nonneg _))
    ring

private theorem cost_le (r : RowD) :
    τ₀ * (r.kappa : ℝ) + (δ₀ * ((r.suppWin.card + 1 : ℕ) : ℝ) +
      s₀ * (2 + (r.traj : ℝ)) + s₀ * (r.suppWin.card : ℝ)) ≤ charge hd ε h r := by
  have hw : r.suppWin.card ≤ (r.alt.map Prod.fst).getD 0 := by
    cases ha : r.alt <;> simp [RowD.suppWin,ha,Nat.card_Icc]
  have hsw := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hw) (D0.small_pos hd h).le
  have hst := mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg (α:=ℝ) r.traj)
  have hsa := mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg (α:=ℝ) ((r.alt.map Prod.fst).getD 0))
  unfold charge Terminal.size
  push_cast
  linarith only [D0.tube_pos hd ε h,D0.small_pos hd h,hsw,hst,hsa]

/-- The matrix row price retains the high depth gate after the window and
singleton volume fees. The residual length factor is charged to the owner. -/
theorem u_capped (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η) (hc : c ∈ D8.placements L₀ p x w)
    (hm : (r₀).ch = .mat) (hz : (r₀).term ≠ .z4) :
    Real.exp (τ₀ * ((r₀).kappa : ℝ)) * K₀ *
      Real.exp (δ₀ * (((r₀).suppWin.card + 1 : ℕ) : ℝ) +
        s₀ * (2 + ((r₀).traj : ℝ)) + s₀ * ((r₀).suppWin.card : ℝ)) ≤
      uValue hd ε (uCoef hd ε h) r₀ * f₀ := by
  let t := 4 * s₀ * (uDepth (r₀).term : ℝ)
  have hh := mul_le_mul_of_nonneg_right
    (capped_full hd Q ε h p x w η H c o hr ht hw hη hc hm hz) (Real.exp_pos (-t)).le
  rw [mul_right_comm _ K₀, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cost_le hd ε h r₀))
    (ReqRead.capped_nn hd Q ε h p x w η H c o)).trans ?_
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [mul_right_comm _ K₀,← Real.exp_add]
    unfold full
    dsimp [t]
    rw [add_neg_cancel_right]
  · unfold uValue uCoef base fixed paid ArmGate.paid ArmGate.extra
    dsimp [t]
    ring


end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
