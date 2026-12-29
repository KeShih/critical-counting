import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom

/-!
# Summation of the shifted loop test up to a prescribed length

The first bound of (G3) prices all translations at each length. A loop
landing in its own preceding stretch has a length bound in terms of the
stretch gap. We keep that bound until after summing the translations.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P16
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

def shFirst : ℝ := SC.Hrel.g3C d ((D0.layout hd ε).Dc - 1) 2 1

lemma shFirst_nonneg : 0 ≤ shFirst hd ε :=
  SC.Hrel.g3C_nonneg _ _ (by norm_num) zero_le_one

/-- The test is allowed to hit any earlier pivot. No loss in the
backbone length or the number of translations occurs. -/
theorem shLoopMass_sum_le (hw : (x.P.bareRun w).isSome) (r : ℕ) :
    ∑ j : Fin x.t, shLoopMass hd ε x w r j.val ≤
      shFirst hd ε * (1 + (r : ℝ)) ^ 4 * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t := by
  classical
  let A := { a // a ∈ cappedArms x w r }
  let X := fgeomOf x w
  letI : DecidableRel X.G.Adj := x.P.instDecidableRelAdjGS
  let D := (D0.layout hd ε).Dc - 1
  let M (a : A) := ∑ k : Fin x.t,
    ((d : ℝ)⁻¹) ^ r * 1 * SC.Hrel.relShInd X D a.1.1.val a.1.2 k.val
  have hpiv : SC.Hrel.HPiv 1 (fun y : Fin x.t => y.val) (fun _ => 1) := by
    intro k
    have hle : ((univ : Finset (Fin x.t)).filter fun y => y.val = k).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hle
  have hM : ∀ a : A, 0 ≤ M a := by
    intro a
    exact sum_nonneg fun k _ => mul_nonneg (by positivity) (SC.Hrel.relShInd_nonneg _ _ _ _ _)
  have hcount : ∑ a : A, M a ≤ shFirst hd ε * (1 + (r : ℝ)) ^ 4 *
      SCPathCount.pcN1a d x.V x.P.GS (SC.Hrel.bb X) :=
    SC.Hrel.g3sh_count hd D (by norm_num : (0 : ℝ) ≤ 2) zero_le_one X r
      (fun a : A => a.1.1.val) (fun a => a.1.2) (fun _ => ((d : ℝ)⁻¹) ^ r)
      (fun k : Fin x.t => k.val) (fun _ => 1) (fun _ => by positivity) (fun _ => zero_le_one)
      (fun a => ((SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r a.1).mp a.2).2).2)
      (cappedArms_HExt hd x w hw r) hpiv
  have hZ := GeomG37.pcN1a_le_zG hd X x.P.GS_degree_le
  refine le_trans ?_ (hcount.trans (mul_le_mul_of_nonneg_left hZ
    (mul_nonneg (shFirst_nonneg hd ε) (by positivity))))
  rw [Fin.sum_univ_eq_sum_range (fun j => shLoopMass hd ε x w r j)]
  let S := (univ : Finset A).filter (fun a => a.1.1.val < x.t)
  have hsub : ∑ a ∈ S, M a ≤ ∑ a : A, M a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hM a
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range x.t) (g := fun a : A => a.1.1.val)
    (fun a ha => mem_range.mpr (mem_filter.mp ha).2) M] at hsub
  refine le_trans (sum_le_sum fun j hj => ?_) hsub
  unfold shLoopMass
  have hbij : ∑ a ∈ (cappedArms x w r).filter (fun a => a.1.val = j),
      ((d : ℝ)⁻¹) ^ r * (((range j).filter fun k => SC.Hrel.G3Sh X D j k a.2).card : ℝ) =
      ∑ a ∈ S.filter (fun a => a.1.1.val = j),
      ((d : ℝ)⁻¹) ^ r * (((range j).filter fun k => SC.Hrel.G3Sh X D j k a.1.2).card : ℝ) := by
    refine sum_bij (fun a ha => (⟨a, (mem_filter.mp ha).1⟩ : A))
      (fun a ha => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun a ha => ⟨a.1, mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩, rfl⟩)
      (fun _ _ => rfl)
    exact (mem_filter.mp ha).2.trans_lt (mem_range.mp hj)
  refine hbij.le.trans (sum_le_sum fun a ha => ?_)
  have haj : a.1.1.val = j := (mem_filter.mp ha).2
  unfold M
  rw [mul_one, haj, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k => SC.Hrel.relShInd X D j a.1.2 k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlim := sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
    (f := fun k => SC.Hrel.relShInd X D j a.1.2 k)
    (fun k _ _ => SC.Hrel.relShInd_nonneg _ _ _ _ _)
  refine le_trans (le_of_eq ?_) hlim
  unfold SC.Hrel.relShInd
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

def shLoss (d : ℕ) : ℝ := Real.log d / 64

include hd in
lemma shLoss_pos : 0 < shLoss d := by
  have := ConcreteCA1.L.log_pos_of_two_le hd
  unfold shLoss
  positivity

def shTilt (d : ℕ) : ℝ := ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d

include hd in
lemma shTilt_le : shTilt d ≤ shLoss d := by
  have hγ := gammaT_pos_le
  have hq : ConcreteCA1.L.gammaT ^ 2 / 256 ≤ 1 / 64 := by nlinarith [hγ.1, hγ.2]
  exact (mul_le_mul_of_nonneg_right hq (ConcreteCA1.L.log_pos_of_two_le hd).le).trans
    (le_of_eq (by unfold shLoss; ring))

def shPoly (d : ℕ) : ℝ := (Real.exp (shLoss d) / shLoss d) ^ 4

lemma shPoly_nonneg (d : ℕ) : 0 ≤ shPoly d := by unfold shPoly; positivity

include hd in
lemma shPoly_bound (r : ℕ) :
    (1 + (r : ℝ)) ^ 4 ≤ shPoly d * Real.exp (4 * shLoss d * (r : ℝ)) := by
  have hb := shLoss_pos hd
  have h1 : 1 + (r : ℝ) ≤ (Real.exp (shLoss d) / shLoss d) * Real.exp (shLoss d * (r : ℝ)) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, le_div_iff₀ hb]
    linarith only [Real.add_one_le_exp (shLoss d + shLoss d * (r : ℝ))]
  refine (pow_le_pow_left₀ (by positivity) h1 4).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  unfold shPoly
  push_cast
  rw [mul_assoc (4 : ℝ)]

/-- A finite cutoff in the arm length costs at most six small losses
per gap step. This leaves a strictly subcritical gap ratio. -/
def shGapConst : ℝ :=
  shFirst hd ε * shPoly d * (Real.exp (shLoss d) / shLoss d) *
    Real.exp (6 * shLoss d * (((D0.layout hd ε).Dc : ℝ) + 2))

lemma shGapConst_nonneg : 0 ≤ shGapConst hd ε := by
  have := shFirst_nonneg hd ε
  have := shPoly_nonneg d
  have := shLoss_pos hd
  unfold shGapConst
  positivity

theorem shLoop_trunc_sum_le (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (G N : ℕ) (hN : N ≤ G + (D0.layout hd ε).Dc + 2) :
    ∑ j : Fin x.t, ∑ r ∈ Icc 1 N,
      Real.exp (shTilt d * (r : ℝ)) * shLoopMass hd ε x w r j.val ≤
    shGapConst hd ε * Real.exp (6 * shLoss d) ^ G * P16K.scoreE hd Q ε h p x w η a := by
  let Z := GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t
  let b := shLoss d
  let c := shFirst hd ε * shPoly d
  have hb : 0 < b := shLoss_pos hd
  have hZ : 0 ≤ Z := GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le _ _
  have hc : 0 ≤ c := mul_nonneg (shFirst_nonneg hd ε) (shPoly_nonneg d)
  have hcZ : Z ≤ P16K.scoreE hd Q ε h p x w η a := zN5_le_scoreB26 hd Q ε h p x w hw η a
  have hcard : ((Icc 1 N).card : ℝ) ≤ Real.exp b / b * Real.exp (b * (N : ℝ)) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, div_mul_eq_mul_div, ← Real.exp_add, le_div_iff₀ hb]
    linarith only [Real.add_one_le_exp (b + b * (N : ℝ)), hb]
  rw [sum_comm]
  calc ∑ r ∈ Icc 1 N, ∑ j : Fin x.t,
        Real.exp (shTilt d * (r : ℝ)) * shLoopMass hd ε x w r j.val
      ≤ ∑ _r ∈ Icc 1 N, c * Z * Real.exp (5 * b * (N : ℝ)) := by
        refine sum_le_sum fun r hr => ?_
        rw [← Finset.mul_sum]
        have hrN : (r : ℝ) ≤ N := Nat.cast_le.mpr (mem_Icc.mp hr).2
        have htr : shTilt d * (r : ℝ) ≤ b * (N : ℝ) :=
          (mul_le_mul_of_nonneg_right (shTilt_le hd) (Nat.cast_nonneg r)).trans
            (mul_le_mul_of_nonneg_left hrN hb.le)
        have hbr : 4 * shLoss d * (r : ℝ) ≤ 4 * b * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hrN (by positivity)
        refine (mul_le_mul_of_nonneg_left (shLoopMass_sum_le hd ε x w hw r) (Real.exp_pos _).le).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shPoly_bound hd r) (shFirst_nonneg hd ε)) hZ)
          (Real.exp_pos _).le).trans ?_
        have hex : Real.exp (shTilt d * (r : ℝ)) * Real.exp (4 * shLoss d * (r : ℝ)) ≤
            Real.exp (5 * b * (N : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [htr, hbr])
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hex (mul_nonneg hc hZ))
        unfold c Z
        ring
    _ = ((Icc 1 N).card : ℝ) * (c * Z * Real.exp (5 * b * (N : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp b / b * Real.exp (b * (N : ℝ))) *
        (c * Z * Real.exp (5 * b * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = c * (Real.exp b / b) * Real.exp (6 * b * (N : ℝ)) * Z := by
        rw [show 6 * b * (N : ℝ) = b * (N : ℝ) + 5 * b * (N : ℝ) by ring, Real.exp_add]
        ring
    _ ≤ c * (Real.exp b / b) * Real.exp (6 * b * ((G : ℝ) + (D0.layout hd ε).Dc + 2)) *
          P16K.scoreE hd Q ε h p x w η a := by
        have he : (N : ℝ) ≤ (G : ℝ) + (D0.layout hd ε).Dc + 2 := by exact_mod_cast hN
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity))
          hcZ hZ (by positivity)
    _ = _ := by
        rw [show 6 * b * ((G : ℝ) + (D0.layout hd ε).Dc + 2) =
          6 * b * (((D0.layout hd ε).Dc : ℝ) + 2) + (G : ℝ) * (6 * b) by ring,
          Real.exp_add, Real.exp_nat_mul]
        unfold shGapConst c b
        ring

end CritFPTAS.CA1V2J.P16.altAgy
