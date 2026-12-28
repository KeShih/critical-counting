import CritFPTAS.CA1V2_P16_Law
import CritFPTAS.SCInterpN_gen_regroup

/-!
# P16. The mark part of a priority word

SCInterp's generating law, conditioned on the chosen slot, gives a
product on the other slots. Consequently an owner using the third
variable makes no contribution to an uncentered coefficient. On the
remaining rows the pure node power has oscillation at most one.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Priority
open Finset AH AH.N.RD8S SCInterp ReadoutAsm CA2 D2
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (hd : 2 ≤ d)

def bits (ℓ : Letter d) (s : Fin d) := decide (ℓ.1.symm s < ℓ.2)

include hd in
private theorem one_step (F : Fin d → Fin m → (Fin d → Bool) → ℝ) :
    ∑ ℓ : Letter d, ∑ l, genLaw Q ℓ l * F (slotL ℓ) l (bits ℓ) =
      ∑ c, ∑ l, ∑ M, genW Q c l M * F c l M := by
  let G := fun (c : Fin 1 → Fin d) (l : Fin 1 → Fin m) (M : Fin 1 → Fin d → Bool) =>
    F (c 0) (l 0) (M 0)
  have he := SCInterp.N.gen_regroup_proof hd Q 1 G
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Letter d)).symm,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin d)).symm] at he
  simp_rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m)).symm,
           ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin d → Bool)).symm] at he
  simp only [postW,Fintype.prod_unique,Finset.mul_sum,← mul_assoc,← genLaw_eq_post] at he
  exact he

include hd in
theorem conditional (J : Fin d) (F : Fin m → (Fin d → Bool) → ℝ) :
    ∑ e, piS Q (fun _ : Fin 1 => J) 0 e * F e.2 (bits e.1) =
      ∑ l, ∑ M, ((d : ℝ) * genW Q J l M) * F l M := by
  let G := fun c l M => if c = J then (d : ℝ) * F l M else 0
  have he := one_step Q hd G
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun ℓ _ => sum_congr rfl fun l _ => ?_
    by_cases h : slotL ℓ = J <;> simp [piS,G,h]
    ring
  · rw [sum_eq_single J]
    · refine sum_congr rfl fun l _ => sum_congr rfl fun M _ => ?_
      simp only [G,if_true]
      ring
    · intro c _ h
      simp [G,h]
    · simp

def bit (r : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - r

theorem bit_sum (J : Fin d) (l : Fin m) (g : Fin d → Bool → ℝ) :
    ∑ M, ((d : ℝ) * genW Q J l M) * ∏ i ∈ univ.erase J, g i (M i) =
      Q.mass l * ∏ i ∈ univ.erase J,
        (Q.node l * g i true + (1 - Q.node l) * g i false) := by
  let f : Fin d → Bool → ℝ := fun i b =>
    if i = J then (if b then 0 else 1)
    else (if b then Q.node l else 1 - Q.node l) * g i b
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos J).ne'
  have hp (M : Fin d → Bool) :
      ((d : ℝ) * genW Q J l M) * ∏ i ∈ univ.erase J, g i (M i) =
        Q.mass l * ∏ i, f i (M i) := by
    rw [← mul_prod_erase univ (fun i => f i (M i)) (mem_univ J)]
    have hf : (∏ i ∈ univ.erase J, f i (M i)) =
        ∏ i ∈ univ.erase J, (if M i then Q.node l else 1 - Q.node l) * g i (M i) :=
      prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    rw [hf,prod_mul_distrib,genW]
    simp only [f,if_true]
    field_simp
  simp_rw [hp]
  rw [← Finset.mul_sum,← Fintype.prod_sum f,← Finset.mul_prod_erase univ _ (mem_univ J)]
  have hc : ∑ b, f J b = 1 := by simp [f]
  rw [hc,one_mul]
  exact congrArg (Q.mass l * ·) (prod_congr rfl fun i hi => by simp [f,(mem_erase.mp hi).1])

def targets (J : Fin d) (v : Row d) :=
  (axisLabels v true).image (sideSlot J)

theorem target_sub (J : Fin d) (v : Row d) : targets J v ⊆ univ.erase J := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  cases d with
  | zero => exact Fin.elim0 J
  | succ d => exact Fin.succAbove_ne J j

theorem mark_prod (J : Fin d) (v : Row d) (r : ℝ) (M : Fin d → Bool) :
    (∏ j ∈ axisLabels v true, bit r (M (sideSlot J j))) =
      ∏ i ∈ univ.erase J, if i ∈ targets J v then bit r (M i) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr (target_sub J v)]
  unfold targets
  rw [prod_image]
  cases d with
  | zero => exact Fin.elim0 J
  | succ d => exact (Fin.succAbove_right_injective (p := J)).injOn

include hd in
theorem mean_zero (J : Fin d) (v : Row d) (hy : (axisLabels v true).Nonempty) :
    priorityMean Q v J = 0 := by
  let g := fun (l : Fin m) (i : Fin d) (b : Bool) =>
    if i ∈ targets J v then bit (Q.node l) b else 1
  let F := fun l (M : Fin d → Bool) =>
    (Q.node l - p0 d) ^ (axisLabels v false).card * ∏ i ∈ univ.erase J, g l i (M i)
  unfold priorityMean
  refine Eq.trans ?_ ((conditional Q hd J F).trans ?_)
  · refine sum_congr rfl fun e _ => ?_
    by_cases h : slotL e.1 = J
    · unfold priority
      rw [h]
      dsimp only [F,g]
      rw [← mark_prod]
      simp [bit,bits,markOf]
    simp [piS,h]
  refine sum_eq_zero fun l _ => ?_
  simp only [F,mul_left_comm ((d : ℝ) * _ : ℝ) ((Q.node l - p0 d) ^ _),
    ← Finset.mul_sum,bit_sum]
  obtain ⟨j,hj⟩ := hy
  have hi : sideSlot J j ∈ targets J v := mem_image_of_mem _ hj
  rw [prod_eq_zero (target_sub J v hi),mul_zero,mul_zero]
  simp [g,hi,bit]
  ring

include hd in
theorem node_range (l : Fin m) {n : ℕ} (hn : n ≠ 0) :
    (Q.node l - p0 d) ^ n ∈ Set.Icc (-p0 d) (1 - p0 d) := by
  have hp := p0_pos d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : p0 d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl := Q.node_mem l
  have ha : |Q.node l - p0 d| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hb : |(Q.node l - p0 d) ^ n| ≤ |Q.node l - p0 d| := by
    rw [abs_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg _) ha (Nat.one_le_iff_ne_zero.mpr hn)
  rcases le_total (Q.node l) (p0 d) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le] at hb
    exact ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le] at hb
  exact ⟨(neg_nonpos.mpr hp.le).trans (pow_nonneg (sub_nonneg.mpr h) _),by linarith⟩

include hd in
theorem pure (v : Row d) (hy : axisLabels v true = ∅) (e : Pair d m) :
    |D9.residual Q v e| ≤ 1 := by
  let π := piS Q (fun _ : Fin 1 => slotL e.1) 0
  have hs : ∑ a, π a = 1 := piS_sum (by omega) _ _ _
  have hdiff (a : Pair d m) : |priority Q v e - priority Q v a| ≤ 1 := by
    simp only [priority,hy,prod_empty,mul_one]
    by_cases hn : (axisLabels v false).card = 0
    · simp [hn]
    have hb := node_range Q hd e.2 hn
    have ha := node_range Q hd a.2 hn
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hr : D9.residual Q v e = ∑ a, π a * (priority Q v e - priority Q v a) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    rfl
  rw [hr]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans hs.le)
  have hp : 0 ≤ π a := piS_nonneg _ _ _ _
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hdiff a)

end CritFPTAS.CA1V2J.P16.Priority
end
