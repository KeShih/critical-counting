import CritFPTAS.CA1V2_P16K3_MatU
import CritFPTAS.CA1V2_P16K3_ArrowRows
import CritFPTAS.CA1V2_P16K3_ArrowLoad
import CritFPTAS.CA1V2_P16K3_MultiSignal

/-! # Optional matrix prices with the signal divisor

The terminal in an optional part has a directional index. At length zero
the full screen is paid at its issuing time, with no residual name cost.
The static row has no rebate and the correction rows retain their depth gate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open private MatJoint.base MatJoint.full MatJoint.high_nn MatJoint.base_nn MatJoint.high_one
  MatJoint.high_slot MatJoint.trivial_unit MatJoint.uBase_nn from CritFPTAS.CA1V2_P16K3_MatU
open private ShortForm.slot_screen_le from CritFPTAS.CA1V2_P16K3_ShortMenu
namespace MatJoint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 P16K altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal
open P7K SCShort altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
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
local notation "C₀" => (total hd ε h + ArmGate.constant hd ε h)
local notation "B₀" => (1 + 4 / κ₀)

def optCoef : ℝ := (d : ℝ) * (C₀ * B₀)

private theorem opt_loss : (0:ℝ) ≤ 4 / κ₀ :=
  div_nonneg (by norm_num) (Multi.scale_pos hd ε h).le

theorem optCoef_nn : 0 ≤ optCoef hd ε h :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (MatJoint.uBase_nn hd ε h)
    (add_nonneg zero_le_one (opt_loss hd ε h)))

private theorem signal_screen (i : ι₀) (hl : i.1.len = 0) :
    E₀ i * (M₀ (Stop.issuerTime i.1))⁻¹ ≤ 4 / κ₀ := by
  let j := Stop.issuerTime i.1
  have hα := Multi.scale_pos hd ε h
  have hM := Multi.Signal.divisor_pos hd Q ε h p x w η j
  have hu : κ₀ * E₀ i ≤ Multi.issued hd Q ε h p x w η j :=
    (mul_le_mul_of_nonneg_left (ShortForm.slot_screen_le hd Q ε h p x w η i hl) hα.le).trans
      (le_add_of_nonneg_left (Stop.marker_pos hd Q ε h p x (shifted_mark hd)
        (shifted_slope hd) w η κ₀ hα j).le)
  rw [← div_eq_mul_inv, div_le_div_iff₀ hM hα, mul_comm (E₀ i)]
  exact hu.trans (Multi.Signal.issued_le hd Q ε h p x w η j)

private theorem signal_paid (i : ι₀) (hl : i.1.len = 0) (r : RowD) :
    MatJoint.base hd ε h r * E₀ i * (M₀ (Stop.issuerTime i.1))⁻¹ ≤ MatJoint.base hd ε h r * B₀ := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((signal_screen hd Q ε h p x w η i hl).trans
    (le_add_of_nonneg_left zero_le_one)) (MatJoint.base_nn hd ε h _)

variable {wd j : ℕ} {s : Fin d} {t q : D4.Inc d}

private theorem opt_slot (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (hq : t ∈ D4.atSlot L₀ x w wd j none s)
    (hm : t.1.ch = .mat) (hz : t.1.term ≠ .z4)
    (i : ι₀) (hl : i.1.len = 0) (s' : Fin d) (ha : D6.physical x w i.1 = some (j,s')) :
    Real.exp (MatJoint.full hd ε h t.1) * ‖unitBefore L₀ p x w η I t.1 i.1‖ *
      (if t.1.term = .static then 1 else (M₀ (Stop.issuerTime i.1))⁻¹) ≤
      MatJoint.base hd ε h t.1 * B₀ := by
  have hn := screen_nonneg hd Q ε h p x w η i
  have hM := inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η (Stop.issuerTime i.1))
  have hf : fixed hd ε h t.1 ≤ MatJoint.base hd ε h t.1 := le_add_of_nonneg_right (MatJoint.high_nn hd ε h _)
  rcases (atSlot_U hq hm hz).2 with he|he|⟨n,he⟩
  · rw [if_pos he, mul_one]
    simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm]
    exact (static_fixed hd Q ε h p x w η ht hw hs.1 hq hm he I i.1).trans
      (hf.trans (le_mul_of_one_le_right (MatJoint.base_nn hd ε h _)
        (le_add_of_nonneg_right (opt_loss hd ε h))))
  · rw [if_neg (show t.1.term ≠ .static by rw [he]; decide)]
    simp only [MatJoint.full,he,uDepth,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_comm (Real.exp _)]
    have hb := (low_fixed hd Q ε h p x w η ht hw hs.1 hq hm he I i ha).trans
      ((mul_le_mul_of_nonneg_left (screen_lo hd Q ε h p x w η i)
        (paid_nonneg hd ε h _ _)).trans (mul_le_mul_of_nonneg_right hf hn))
    exact (mul_le_mul_of_nonneg_right hb hM.le).trans (signal_paid hd Q ε h p x w η i hl _)
  · rw [if_neg (show t.1.term ≠ .static by rw [he]; simp)]
    have hb := (MatJoint.high_one hd Q ε h p x w η I t.1 i.1 hm n he).trans
      (MatJoint.high_slot hd Q ε h p x w η ht hw hs I hq hm i _ ha)
    exact (mul_le_mul_of_nonneg_right hb hM.le).trans (signal_paid hd Q ε h p x w η i hl _)

private theorem opt_unit (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (ht' : t ∈ D4.atSlot L₀ x w wd j none s) (he : S3w.Same t q)
    (hm : q.1.ch = .mat) (hz : q.1.term ≠ .z4)
    (i : D6.Index d x.t) (hi : D6.index x I q = some i) :
    Real.exp (MatJoint.full hd ε h q.1) * ‖unitBefore L₀ p x w η I q.1 i‖ *
      Arrow.rebate x M₀ (I,q) ≤ MatJoint.base hd ε h q.1 * B₀ := by
  have hch := he.ch.symm.trans hm
  have hne : t.1.term ≠ .z4 := fun h => hz (he.term.trans h)
  have hn : 0 ≤ MatJoint.base hd ε h q.1 * B₀ :=
    mul_nonneg (MatJoint.base_nn hd ε h _) (add_nonneg zero_le_one (opt_loss hd ε h))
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
    rw [MatJoint.trivial_unit hd Q ε h p x w η _ _ i hm (.inl ha),norm_zero,mul_zero,zero_mul]
    exact hn
  | some u =>
    by_cases hu : D6.weight x w i (some u) = 1
    · rw [MatJoint.trivial_unit hd Q ε h p x w η _ _ i hm (.inr ⟨u.1,u.2,ha,hu⟩),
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
      rcases (atSlot_U ht' hch hne).2 with hh|hh|⟨n,hh⟩ <;>
        simp [Arrow.marked,hm,D4.short,he.term,hh]
    rw [hr,he.row (MatJoint.full hd ε h) (fun _ => rfl),
      he.row (fun r => unitBefore L₀ p x w η I r i) (fun _ => rfl),
      he.row (MatJoint.base hd ε h) (fun _ => rfl)]
    exact opt_slot hd Q ε h p x w η ht hw hs I ht' hch hne a hlen u.2 ha'

private theorem opt_full (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (I : IRec2 d)
    (ht' : t ∈ D4.atSlot L₀ x w wd j none s) (he : S3w.Same t q)
    (hm : q.1.ch = .mat) (hz : q.1.term ≠ .z4) :
    Real.exp (MatJoint.full hd ε h q.1) * Arrow.rowMajor hd Q ε h p x w η M₀ (I,q) ≤
      (d:ℝ) * (MatJoint.base hd ε h q.1 * B₀) := by
  rw [Arrow.rowMajor]
  cases hi : D6.index x I q with
  | none =>
    simp only [unitFixedRow,hi,norm_zero,zero_mul,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (MatJoint.base_nn hd ε h _)
      (add_nonneg zero_le_one (opt_loss hd ε h)))
  | some i =>
    simp only [unitFixedRow,hi,if_neg hz,norm_mul]
    have hr : 0 ≤ Arrow.rebate x M₀ (I,q) := by
      unfold Arrow.rebate
      split
      · exact (inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)).le
      · exact zero_le_one
    have hb := opt_unit hd Q ε h p x w η ht hw hs I ht' he hm hz i hi
    refine le_trans (le_of_eq ?_) (mul_le_mul (altAgy.multiplier_norm_le hd x w q) hb
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hr) (Nat.cast_nonneg _))
    ring

/-- Optional matrix rows pay the same tilt as a pair of fixed arms.
The constant is independent of the quadrature, data and sample. -/
theorem opt_major (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {c : List (Part d x.t)}
    (hc : Arrow.Context L₀ p x w c) (ho : isOpt L₀ p x c)
    {I : Part d x.t} (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat) :
    Real.exp (charge hd ε h q.1) * Arrow.rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≤
      uValue hd ε (optCoef hd ε h) q.1 := by
  have hz := (ho _ hI).2.2.2 q hq
  obtain ⟨front,hf,y,hr,t,ht',he⟩ := Arrow.split_rows (hc.decorate (List.ne_nil_of_mem hI))
    hI (ho _ hI).1
  have hy : q = y := by
    rw [hr] at hq
    rcases List.mem_append.mp hq with hq|hq
    · rw [S1.stop_of_front hf q hq] at hm
      cases hm
    exact List.mem_singleton.mp hq
  subst y
  let z := 4 * s₀ * (uDepth q.1.term : ℝ)
  have hh := mul_le_mul_of_nonneg_right
    (opt_full hd Q ε h p x w η ht hw hs I.recd ht' he hm hz) (Real.exp_pos (-z)).le
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [mul_right_comm _ (Arrow.rowMajor hd Q ε h p x w η M₀ (I.recd,q)),← Real.exp_add]
    unfold MatJoint.full
    dsimp [z]
    rw [add_neg_cancel_right]
  · unfold uValue optCoef MatJoint.base fixed paid ArmGate.paid ArmGate.extra
    dsimp [z]
    ring


end MatJoint
end CritFPTAS.CA1V2J.P16.P16K3
end
