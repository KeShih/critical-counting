import DegreeFree.Ising.Raw
import DegreeFree.Ising.Depth

/-!
Summing the local compression charges. The metric for a key is computed
using the law of the raw process at that key with no conditioning.
Consequently even a key of negligible mass needs no division by that mass.
-/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem blend_le_add {j : ℕ} (hj : j < d) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    blend d j l r ≤ l+r :=
  (blend_mono hj (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hl)).trans_eq (blend_self hj _)

namespace Program
variable (P : Program E d)

def Accurate (G : Oracle E d) (a : Slot E) (S : Finset E) : Prop :=
  ∀ h k, Represents (network E) (P.layout.law a S h k) (G h k)

def charge (g : Key E d → Gram (Slot E)) (v : Deck E d) : Value E d :=
  fun k S => blend d k.2.2.val
    (2 * delta (network E) (g k) P.M (P.earlier v k) P.J S ^ 2)
    (2 * delta (network E) (g k) P.M (P.across v k) P.J S ^ 2)

theorem split_cost (g : Key E d → Gram (Slot E)) (v : Deck E d) (u : Value E d) :
    P.cost g v u = P.layout.shift u + P.charge g v := by
  funext k S
  exact blend_add _ _ _ _ _ _

def localError := (1/2:ℝ)^P.J + 4 * ((Fintype.card (Slot E):ℝ) / P.M)

def stepError := 4 * (Fintype.card (Key E d):ℝ) * P.localError

variable {P} {G : Oracle E d} {a : Slot E} {S : Finset E} {v : Deck E d}

theorem Accurate.key (hG : P.Accurate G a S) (hp : P.Valid) (hv : Good v) (h : ℕ) (k : Key E d) :
    ∑ T, P.layout.law a S h k T * P.charge (G h) v k T ≤ 4 * P.localError := by
  let μ := P.layout.law a S h k
  let l := delta (network E) (G h k) P.M (P.earlier v k) P.J
  let r := delta (network E) (G h k) P.M (P.across v k) P.J
  have h0 := P.layout.law_nonneg a S h k
  have h1 := P.layout.law_le a S h k
  have hl : ∑ T, μ T * l T ^ 2 ≤ P.localError :=
    delta_sq (network E) h0 h1 (hG h k) hp.width (hp.earlier hv k) P.J
  have hr : ∑ T, μ T * r T ^ 2 ≤ P.localError :=
    delta_sq (network E) h0 h1 (hG h k) hp.width (hp.across hv k) P.J
  calc
    _ ≤ ∑ T, (2 * (μ T * l T ^ 2) + 2 * (μ T * r T ^ 2)) := by
      refine sum_le_sum fun T _ => ?_
      have hx := blend_le_add k.2.2.isLt (show 0 ≤ 2*l T^2 by positivity)
        (show 0 ≤ 2*r T^2 by positivity)
      exact (mul_le_mul_of_nonneg_left hx (h0 T)).trans_eq (by unfold μ; ring)
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith only [hl,hr]

theorem Accurate.charge (hG : P.Accurate G a S) (hp : P.Valid) (hv : Good v) (h : ℕ) :
    P.layout.expect a S h (P.charge (G h) v) ≤ P.stepError := by
  rw [Layout.expand]
  refine (sum_le_sum (s := univ) fun k _ => hG.key hp hv h k).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,stepError]
  ring

theorem Accurate.integrated (hG : P.Accurate G a S) (hp : P.Valid) (h n : ℕ) :
    P.layout.expect a S h (P.budget G h n) ≤ n * P.stepError := by
  induction n generalizing h with
  | zero => rw [budget,map_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [budget,split_cost,map_add,← Layout.expect_succ,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (h+1)) (hG.charge hp (hp.back _ _ _) h)

theorem Accurate.total (hG : P.Accurate G a S) (hp : P.Valid) (n : ℕ) :
    average d (fun i => P.budget G 0 n (start a i) S) ≤ n * P.stepError :=
  hG.integrated hp 0 n

variable {V : Type} [DecidableEq V] [Fintype V] {edge : E → V × V} {A : Finset E}

theorem Accurate.readout (hG : P.Accurate G a Aᶜ) (hp : P.Valid) (h : P.layout.Fits edge)
    (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d) {n : ℕ}
    (hn : d * A.card + d ≤ n) {r : ℝ} (hr : 0 < r) (he : P.stepError ≤ r^3) (c : Slot E) :
    |answer (rootMix (P.back G 0 n) a) Aᶜ c - entry A edge (coupling P.t) a d c| ≤
      67 * n * r * sizeFactor (Slot E) := by
  have ht := root_control h ha hd hf hp G hn
  have hv := (h.order a A ha).graph_degree (0 : Fin d) (Nat.zero_le d)
  rw [Order.graph_start] at hv
  have hb := (reserve_bounds (B_bound hd hf hv)).2
  have hu := (hG.total hp n).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  unfold Entered at ht
  have hx := ht.conclude
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans_eq (mul_comm _ _)) hr hu
  exact (gap_coord _ _ c).trans (mul_le_mul_of_nonneg_right hx (sizeFactor_pos _).le)

#print axioms Accurate.integrated
#print axioms Accurate.readout
end Program
end
end CriticalCounting.Threshold.Spin
