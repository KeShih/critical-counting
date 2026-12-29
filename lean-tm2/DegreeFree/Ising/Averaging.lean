import DegreeFree.Ising.Perturb
import DegreeFree.Ising.Mixture
import DegreeFree.LocalControl

/-! Convexity of the answer error and the two rational mixing laws. -/
namespace CriticalCounting.Threshold.Spin
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)

variable {D V : Type} {d : ℕ}

namespace Mixture

def pool (m : Fin d → Mix D) : Mix D :=
  (List.finRange d).flatMap fun i => times ((d:ℚ)⁻¹) (m i)

def weightLeft (j : Fin d) : ℚ := ((d:ℚ) - j.val - 1) / ((d:ℚ) - j.val)

def choose (j : Fin d) (l r : Mix D) : Mix D := combine (weightLeft j) l r

theorem weight_bounds (j : Fin d) : 0 ≤ weightLeft j ∧ weightLeft j ≤ 1 := by
  have hj : (j.val:ℚ)+1 ≤ d := by exact_mod_cast j.isLt
  rw [weightLeft]
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem choose_prob (j : Fin d) {l r : Mix D} (hl : IsProb l) (hr : IsProb r) :
    IsProb (choose j l r) :=
  combine_prob hl hr (weight_bounds j).1 (weight_bounds j).2

theorem pool_prob (hd : 0 < d) {m : Fin d → Mix D} (hm : ∀ i, IsProb (m i)) :
    IsProb (pool m) := by
  classical
  constructor
  · intro p hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    exact times_nonneg (by positivity : (0:ℚ) ≤ (d:ℚ)⁻¹) (hm i) _ hi
  · have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [pool,mass_flatMap,← Fin.sum_univ_def]
    simp [times,mass_smul,fun i => (hm i).2,hd']

variable [DecidableEq V] [DecidableEq D] (N : TurnNet V D ℚ)

theorem choose_ans (j : Fin d) (l r : Mix D) (S : Finset V) :
    mans N (choose j l r) S = fun c => blend d j.val (mans N l S c) (mans N r S c) := by
  have h : 0 < (d:ℝ) - j.val := sub_pos.mpr (by exact_mod_cast j.isLt)
  rw [choose,combine_ans]
  funext c
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightLeft,blend]
  push_cast
  field_simp
  ring

theorem pool_ans (m : Fin d → Mix D) (S : Finset V) :
    mans N (pool m) S = fun c => average d (fun i => mans N (m i) S c) := by
  rw [pool,mans_flatMap,← Fin.sum_univ_def]
  funext c
  simp only [times,mans_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_inv,Rat.cast_natCast,
    ← mul_sum,average,div_eq_inv_mul]

end Mixture

variable [Fintype D]

theorem gap_zero (x : D → ℝ) : gap x x = 0 := by simp [gap,l1]

theorem abs_coord (x : D → ℝ) (c : D) : |x c| ≤ l1 x :=
  single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ c)

theorem gap_coord (x y : D → ℝ) (c : D) : |x c - y c| ≤ gap x y * sizeFactor D := by
  rw [gap,div_mul_cancel₀ _ (sizeFactor_pos _).ne']
  exact abs_coord (x-y) c

theorem gap_blend (j : Fin d) (l r l' r' : D → ℝ) :
    gap (fun c => blend d j.val (l c) (r c)) (fun c => blend d j.val (l' c) (r' c)) ≤
      blend d j.val (gap l l') (gap r r') := by
  classical
  have hj : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  have h0 : 0 ≤ (d:ℝ)-j.val-1 := by linarith
  have h1 : 0 ≤ (d:ℝ)-j.val := by linarith
  let a := (d:ℝ)-j.val-1
  let b := (d:ℝ)-j.val
  have he : (fun c => blend d j.val (l c) (r c)) - (fun c => blend d j.val (l' c) (r' c)) =
      b⁻¹ • (a • (l-l') + (r-r')) := by
    funext c
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,blend,a,b]
    ring
  unfold gap
  rw [he,l1_smul,abs_of_nonneg (inv_nonneg.mpr h1)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (l1_add_le (a • (l-l')) (r-r')) (inv_nonneg.mpr h1)) (sizeFactor_pos D).le)
  rw [l1_smul,abs_of_nonneg h0,blend]
  exact le_of_eq (by ring)

theorem gap_average (hd : 0 < d) (x : Fin d → D → ℝ) (y : D → ℝ) :
    gap (fun c => average d (fun i => x i c)) y ≤ average d (fun i => gap (x i) y) := by
  have h (c : D) : |average d (fun i => x i c) - y c| ≤
      (∑ i, |x i c - y c|) / d := by
    have he : average d (fun i => x i c) - y c = (∑ i, (x i c - y c)) / d := by
      rw [sum_sub_distrib,sub_div]
      exact congrArg (_ - ·) (average_const hd (y c)).symm
    rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun c _ => h c)) (sizeFactor_pos D).le).trans_eq ?_
  rw [← sum_div,sum_comm,average]
  simp only [gap,l1,Pi.sub_apply,← sum_div]
  ring

end CriticalCounting.Threshold.Spin
