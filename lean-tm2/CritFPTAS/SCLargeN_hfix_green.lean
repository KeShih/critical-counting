import CritFPTAS.SCTransportBDefs
import CritFPTAS.sngreenFinal
import CritFPTAS.SCPos0

/-!
# TRANSPORT-B node [HFIX]: Green potential bound for the fixed charge (proof/transport.md:112)
-/

noncomputable section

namespace CritFPTAS.SCTransportB

open Finset Walks

private lemma sum_greenLen_range_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ) (x y : V) :
    ∑ j ∈ range (m + 1), greenLen G d j x y = SCGreen.greenLe G d m x y := by
  unfold greenLen SCGreen.greenLe
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq (range (m + 1)) p.1.length]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- **[HFIX]** Fixed charge Green potential bound (proof/transport.md:112). -/
theorem hfix_green_proof {d : ℕ} (hd : 2 ≤ d) : TrBHFixStmt d := by
  intro Ch c₀ Cj _ _
  obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
  obtain ⟨Ce, hCe, Hpos0⟩ := SCPos0.pos0_bundle hd
  set B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨((Cj : ℝ) + 1) * B * Ce, by positivity, ?_⟩
  intro V _ _ G _ hdeg h _ _ x
  have hB : ∀ u : V, ∑ v, greenFn G d u v ^ 2 ≤ B := fun u =>
    (hB₀ V G hdeg u).trans (le_max_left _ _)
  obtain ⟨-, -, hGe, -, -⟩ := Hpos0 V G hdeg
  have e1 : ∑ y, greenFn G d x y * hFix G d c₀ Cj h y =
      ∑ z, (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
        ∑ y, greenFn G d x y *
          SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z := by
    calc ∑ y, greenFn G d x y * hFix G d c₀ Cj h y
        = ∑ y, ∑ z, (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
            (greenFn G d x y *
              SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold hFix
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [sum_greenLen_range_succ]
          ring
      _ = ∑ z, ∑ y, (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
            (greenFn G d x y *
              SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z) := Finset.sum_comm
      _ = ∑ z, (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
            ∑ y, greenFn G d x y *
              SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
  have hterm : ∀ z : V,
      (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
        ∑ y, greenFn G d x y * SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z ≤
      ((Cj : ℝ) + 1) * B * (greenFn G d x z * SCPos0.posE G d z) := by
    intro z
    set r := r0Idx G d c₀ h z
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have he0 : 0 ≤ SCPos0.posE G d z := SCPos0.posE_nonneg G d z
    have hG0 : 0 ≤ greenFn G d x z := greenFn_nonneg G d x z
    have hsp := SCGreen.splice_green_le hB (Cj * 2 ^ r) x z
    have hcoef : (((Cj * 2 ^ r : ℕ) : ℝ) + 1) ≤ ((Cj : ℝ) + 1) * (2 : ℝ) ^ r := by
      push_cast
      nlinarith
    calc (SCPos0.posE G d z / (2 : ℝ) ^ r) *
          ∑ y, greenFn G d x y * SCGreen.greenLe G d (Cj * 2 ^ r) y z
        ≤ (SCPos0.posE G d z / (2 : ℝ) ^ r) *
            ((((Cj * 2 ^ r : ℕ) : ℝ) + 1) * B * greenFn G d x z) :=
          mul_le_mul_of_nonneg_left hsp (div_nonneg he0 h2pos.le)
      _ ≤ (SCPos0.posE G d z / (2 : ℝ) ^ r) *
            ((((Cj : ℝ) + 1) * (2 : ℝ) ^ r) * B * greenFn G d x z) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg he0 h2pos.le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB0) hG0
      _ = ((Cj : ℝ) + 1) * B * (greenFn G d x z * SCPos0.posE G d z) := by
          field_simp [h2pos.ne']
  rw [e1]
  calc ∑ z, (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z) *
        ∑ y, greenFn G d x y * SCGreen.greenLe G d (Cj * 2 ^ r0Idx G d c₀ h z) y z
      ≤ ∑ z, ((Cj : ℝ) + 1) * B * (greenFn G d x z * SCPos0.posE G d z) :=
        Finset.sum_le_sum fun z _ => hterm z
    _ = ((Cj : ℝ) + 1) * B * ∑ z, greenFn G d x z * SCPos0.posE G d z := by
        rw [Finset.mul_sum]
    _ ≤ ((Cj : ℝ) + 1) * B * Ce :=
        mul_le_mul_of_nonneg_left (hGe x) (by positivity)

end CritFPTAS.SCTransportB
