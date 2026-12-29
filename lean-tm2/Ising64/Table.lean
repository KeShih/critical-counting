import Ising64.Iterate
import Ising64.Condition

/-! Every cell uses the same merge depth. The two branches use the
same integer count table for the normalized raw law at this key. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

def levels (d M : ℕ) := Nat.log 2 (16*d*M) + 1
variable {E : Type} [DecidableEq E] {d : ℕ} [NeZero d] (P : Program E d)

def step (g : Key E d → Gram (Slot E)) (v : Deck E d) (k : Key E d) :=
  Mixture.choose k.2.2 (iterate (levels d P.M) (g k) P.M (P.earlier v k) P.J)
    (iterate (levels d P.M) (g k) P.M (P.across v k) P.J)

def back (G : Oracle E d) : ℕ → ℕ → Deck E d
  | _, 0 => fun _ => blank
  | h, n+1 => step P (G h) (back G (h+1) n)

variable [Fintype E] {P}

theorem good_step (hp : P.Valid) {v : Deck E d} (hv : Good v)
    (g : Key E d → Gram (Slot E)) : Good (step P g v) :=
  fun k => choose_prob _ (iterate_prob _ hp.width (hp.earlier hv k) _)
    (iterate_prob _ hp.width (hp.across hv k) _)

theorem good_back (hp : P.Valid) (G : Oracle E d) (h n : ℕ) : Good (back P G h n) := by
  induction n generalizing h with
  | zero => exact fun _ => blank_prob
  | succ n ih => exact good_step hp (ih _) _

noncomputable section
variable (P)

def charge (g : Key E d → Gram (Slot E)) (v : Deck E d) : Value E d :=
  fun k S => blend d k.2.2.val
    (2 * delta (levels d P.M) (network E) (g k) P.M (P.earlier v k) P.J S ^ 2)
    (2 * delta (levels d P.M) (network E) (g k) P.M (P.across v k) P.J S ^ 2)

def cost (g : Key E d → Gram (Slot E)) (v : Deck E d) (u : Value E d) : Value E d :=
  P.layout.shift u + charge P g v

def budget (G : Oracle E d) : ℕ → ℕ → Value E d
  | _, 0 => 0
  | h, n+1 => cost P (G h) (back P G (h+1) n) (budget G (h+1) n)

theorem budget_nonneg (G : Oracle E d) (h n : ℕ) : 0 ≤ budget P G h n := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget,cost]
    exact add_nonneg (P.layout.shift_nonneg (ih _))
      (fun k _ => blend_nonneg k.2.2.isLt (by positivity) (by positivity))

def localBound := (1/2:ℝ)^P.J +
    4 * ((Fintype.card (Slot E):ℝ) * (((levels d P.M:ℝ)+1)^2 / P.M))

variable {P} {G : Oracle E d} {a : Slot E} {S : Finset E} {v : Deck E d}

theorem Accurate.key (hG : Accurate P G a S) (hp : P.Valid) (hv : Good v) (h : ℕ) (k : Key E d) :
    ∑ T, P.layout.law a S h k T * charge P (G h) v k T ≤
      (∑ T, P.layout.law a S h k T) * (4 * localBound P) := by
  let μ := conditional (P.layout.law a S h k)
  let l := delta (levels d P.M) (network E) (G h k) P.M (P.earlier v k) P.J
  let r := delta (levels d P.M) (network E) (G h k) P.M (P.across v k) P.J
  have h0 := P.layout.law_nonneg a S h k
  apply uncondition h0
  have hl : ∑ T, μ T * l T ^ 2 ≤ localBound P :=
    delta_sq _ (network E) (cond_nonneg h0) (cond_le _) (hG h k) hp.width (hp.earlier hv k) P.J
  have hr : ∑ T, μ T * r T ^ 2 ≤ localBound P :=
    delta_sq _ (network E) (cond_nonneg h0) (cond_le _) (hG h k) hp.width (hp.across hv k) P.J
  calc
    _ ≤ ∑ T, (2 * (μ T * l T ^ 2) + 2 * (μ T * r T ^ 2)) := by
      refine sum_le_sum fun T _ => ?_
      have hx := blend_le_add k.2.2.isLt (show 0 ≤ 2*l T^2 by positivity)
        (show 0 ≤ 2*r T^2 by positivity)
      exact (mul_le_mul_of_nonneg_left hx (cond_nonneg h0 T)).trans_eq (by unfold μ; ring)
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith only [hl,hr]

theorem Accurate.spend (hG : Accurate P G a S) (hp : P.Valid) (hv : Good v) (h : ℕ) :
    P.layout.expect a S h (charge P (G h) v) ≤ 4 * localBound P := by
  rw [Layout.expand]
  refine (sum_le_sum (s := univ) fun k _ => hG.key hp hv h k).trans_eq ?_
  rw [← sum_mul,Layout.law_sum,one_mul]

theorem Accurate.integrated (hG : Accurate P G a S) (hp : P.Valid) (h n : ℕ) :
    P.layout.expect a S h (budget P G h n) ≤ n * (4 * localBound P) := by
  induction n generalizing h with
  | zero => rw [budget,map_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [budget,cost,map_add,← Layout.expect_succ,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (h+1)) (hG.spend hp (good_back hp _ _ _) h)

#print axioms Accurate.integrated
end
end CriticalCounting.Threshold.Spin.Fast
