import DegreeFree.Ising.Program

/-! The law of the unconditioned scan. The space of query sets occurs
in analysis only. The integer avoidance computation is separate. -/

namespace CriticalCounting.Threshold.Spin
open Finset Slot
noncomputable section

variable {E : Type} {d : ℕ}

theorem blend_mul (d j : ℕ) (c x y : ℝ) :
    blend d j (c*x) (c*y) = c * blend d j x y := by unfold blend; ring

theorem average_add (x y : Fin d → ℝ) :
    average d (fun i => x i + y i) = average d x + average d y := by
  rw [average,average,average,sum_add_distrib,add_div]

theorem average_mul (c : ℝ) (x : Fin d → ℝ) :
    average d (fun i => c*x i) = c * average d x := by
  rw [average,average,← mul_sum,mul_div_assoc]

variable [NeZero d] [DecidableEq E]

namespace Layout
variable (L : Layout E d)

def advance (u : Value E d) (k : Key E d) (S : Finset E) :=
  let T := freeze (L.slot k) S
  blend d k.2.2.val (forwardCost u k T) (L.restartCost u k T)

theorem advance_add (u v : Value E d) : L.advance (u+v) = L.advance u + L.advance v := by
  funext k S
  have h (T : Finset E) : forwardCost (u+v) k T = forwardCost u k T + forwardCost v k T := by
    unfold forwardCost forward
    split <;> simp
  simp only [Pi.add_apply,advance,h,restartCost,restart,average_add,blend_add]

theorem advance_scale (c : ℝ) (u : Value E d) : L.advance (c • u) = c • L.advance u := by
  funext k S
  have h (T : Finset E) : forwardCost (c • u) k T = c * forwardCost u k T := by
    unfold forwardCost forward
    split <;> simp
  simp only [Pi.smul_apply,smul_eq_mul,advance,h,restartCost,restart,average_mul,blend_mul]

def shift : Value E d →ₗ[ℝ] Value E d where
  toFun := L.advance
  map_add' := L.advance_add
  map_smul' := L.advance_scale

theorem shift_apply (u : Value E d) (k : Key E d) (S : Finset E) : L.shift u k S =
    blend d k.2.2.val (forwardCost u k (freeze (L.slot k) S))
      (L.restartCost u k (freeze (L.slot k) S)) := rfl

theorem shift_nonneg {u : Value E d} (hu : 0 ≤ u) : 0 ≤ L.shift u := by
  intro k S
  exact blend_nonneg k.2.2.isLt (forward_nonneg hu _ _) (L.restart_nonneg hu _ _)

theorem shift_const (z : ℝ) : L.shift (fun _ _ => z) = fun _ _ => z := by
  funext k S
  rw [shift_apply]
  unfold restartCost restart forwardCost forward
  rw [average_const (NeZero.pos _)]
  split
  · exact blend_self k.2.2.isLt z
  · rename_i hj
    have he : (d:ℝ) - k.2.2.val = 1 := by
      have hn : (d:ℝ) = k.2.2.val + 1 := by exact_mod_cast (show d = k.2.2.val + 1 by omega)
      linarith
    simp [blend,he]

def walk : ℕ → Value E d →ₗ[ℝ] Value E d
  | 0 => LinearMap.id
  | h+1 => L.shift.comp (walk h)

theorem walk_succ (h : ℕ) (u : Value E d) : L.walk (h+1) u = L.shift (L.walk h u) := rfl

theorem walk_push (h : ℕ) (u : Value E d) : L.walk (h+1) u = L.walk h (L.shift u) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [walk_succ,ih]; rfl

theorem walk_nonneg (h : ℕ) {u : Value E d} (hu : 0 ≤ u) : 0 ≤ L.walk h u := by
  induction h with
  | zero => exact hu
  | succ h ih => exact L.shift_nonneg ih

theorem walk_const (h : ℕ) (z : ℝ) : L.walk h (fun _ _ => z) = fun _ _ => z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [walk_succ,ih,shift_const]

theorem walk_mono (h : ℕ) {u v : Value E d} (hvu : u ≤ v) : L.walk h u ≤ L.walk h v := by
  have ht := L.walk_nonneg h (sub_nonneg.mpr hvu)
  rw [map_sub] at ht
  exact sub_nonneg.mp ht

def expect (a : Slot E) (S : Finset E) (h : ℕ) : Value E d →ₗ[ℝ] ℝ where
  toFun u := average d (fun i => L.walk h u (start a i) S)
  map_add' u v := by simp only [map_add,Pi.add_apply,average_add]
  map_smul' c u := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,average_mul,RingHom.id_apply]

variable (a : Slot E) (S : Finset E) (h : ℕ)

theorem expect_apply (u : Value E d) :
    L.expect a S h u = average d (fun i => L.walk h u (start a i) S) := rfl

theorem expect_zero (u : Value E d) :
    L.expect a S 0 u = average d (fun i => u (start a i) S) := rfl

theorem expect_succ (u : Value E d) :
    L.expect a S (h+1) u = L.expect a S h (L.shift u) := by
  rw [expect_apply,walk_push]; rfl

theorem expect_const (z : ℝ) : L.expect a S h (fun _ _ => z) = z := by
  rw [expect_apply,walk_const,average_const (NeZero.pos _)]

theorem expect_nonneg {u : Value E d} (hu : 0 ≤ u) : 0 ≤ L.expect a S h u :=
  div_nonneg (sum_nonneg (fun _ _ => L.walk_nonneg h hu _ _)) (Nat.cast_nonneg _)

theorem expect_mono {u v : Value E d} (hvu : u ≤ v) : L.expect a S h u ≤ L.expect a S h v :=
  average_mono fun _ => L.walk_mono h hvu _ _

def atom (k : Key E d) (T : Finset E) : Value E d :=
  fun l U => if l = k ∧ U = T then 1 else 0

def law (k : Key E d) (T : Finset E) := L.expect a S h (atom k T)

theorem law_nonneg (k : Key E d) (T : Finset E) : 0 ≤ L.law a S h k T :=
  L.expect_nonneg a S h (by intro l U; simp [atom]; split <;> simp)

variable [Fintype E]

theorem expand (u : Value E d) : L.expect a S h u =
    ∑ k, ∑ T, L.law a S h k T * u k T := by
  have hx : u = ∑ k, ∑ T, u k T • atom k T := by
    funext l U
    simp [Finset.sum_apply,atom,ite_and,mul_ite]
  calc
    _ = L.expect a S h (∑ k, ∑ T, u k T • atom k T) := congrArg _ hx
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,law,mul_comm]

theorem law_sum : ∑ k, ∑ T, L.law a S h k T = 1 := by
  simpa only [mul_one,expect_const] using (L.expand a S h (fun _ _ => 1)).symm

theorem law_le (k : Key E d) : ∑ T, L.law a S h k T ≤ 1 := by
  rw [← L.law_sum a S h]
  exact single_le_sum (f := fun l => ∑ T, L.law a S h l T)
    (fun l _ => sum_nonneg fun T _ => L.law_nonneg a S h l T) (mem_univ _)

#print axioms law_sum
end Layout
end
end CriticalCounting.Threshold.Spin
