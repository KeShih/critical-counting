import DegreeFree.Ising.Raw
import Ising64.Error
import Ising64.Survival

/-! At a position with n scans left, reserve n+1 times the available
capacity. The last unit pays for a nonzero terminal answer. The third
coordinate of Control includes the remaining survival mass. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {V E : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    {d : ℕ} [NeZero d] {P : Program E d} {edge : E → V × V} {a : Slot E} {A : Finset E}
    {v : Deck E d} {u : Value E d} {n : ℕ}

def Positioned (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (v : Deck E d) (u : Value E d) (n : ℕ) (i j : Fin d) : Prop :=
  Control (err (answer (v (a,i,j)) (h.query ha i j.val)) (h.point ha (coupling P.t) i j.val))
    (((n:ℝ)+1) * ((h.order a A ha).row hd hf i).capacity j.val)
    (u (a,i,j) (h.query ha i j.val) + remainder d n ((h.order a A ha).graph i j.val).card)

def Entered (P : Program E d) (edge : E → V × V) (A : Finset E) (a : Slot E)
    (v : Deck E d) (u : Value E d) (n : ℕ) : Prop :=
  Control (err (answer (rootMix v a) Aᶜ) (entry A edge (coupling P.t) a d))
    (((n:ℝ)+1) * reserve (B A edge d (site edge a) 0))
    (average d (fun i => u (start a i) Aᶜ) + remainder d n A.card)

theorem entered_of_positioned (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d)
    (hf : Feasible A edge d)
    (hz : ∀ i, Positioned h ha hd hf v u n i 0) : Entered P edge A a v u n := by
  let r := remainder d n A.card
  have he : average d (fun i => u (start a i) Aᶜ) + r =
      average d (fun i => u (start a i) Aᶜ + r) := by
    rw [average_add,average_const (NeZero.pos d)]
  rw [Entered,he]
  refine ((h.order a A ha).block hd hf).update hd (by positivity) ?_
    (root_err v a Aᶜ (entry A edge (coupling P.t) a d))
  intro i
  have hi := hz i
  simp only [Positioned,Fin.val_zero,h.query_zero ha,h.point_zero ha,Order.graph_start] at hi
  exact hi

variable (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
  (i j : Fin d) (n : ℕ)

def LeftReady : Prop :=
  Control (err (answer (leftChild v (a,i,j)) (h.query ha i (j.val+1)))
      (h.point ha (coupling P.t) i (j.val+1)))
    (((n:ℝ)+1) * ((h.order a A ha).row hd hf i).capacity (j.val+1))
    (forwardCost u (a,i,j) (h.query ha i (j.val+1)) +
      remainder d n ((h.order a A ha).graph i (j.val+1)).card)

def RightReady : Prop :=
  ∃ y : Slot E → ℝ, h.CorrectRight ha (coupling P.t) i j y ∧ l1 y ≤ 1 ∧
    Control (err (answer (P.layout.rightChild v (a,i,j)) (h.query ha i (j.val+1))) y)
      (((n:ℝ)+1) * reserve ((h.order a A ha).exitMass i j.val))
      (P.layout.restartCost u (a,i,j) (h.query ha i (j.val+1)) + takeTail h ha i j n)

omit [NeZero d] in
theorem left_ready
    (hpass : ∀ hj : j.val+1 < d, Positioned h ha hd hf v u n i ⟨j.val+1,hj⟩) :
    LeftReady (v := v) (u := u) h ha hd hf i j n := by
  unfold LeftReady leftChild forwardCost forward
  by_cases hj : j.val+1 < d
  · rw [dite_eq_left hj,dite_eq_left hj]
    exact hpass hj
  · have he : j.val+1 = d := by omega
    rw [dite_eq_right hj,dite_eq_right hj,answer,Mixture.blank_ans,he,h.point_end ha,err_zero]
    exact Control.zero (mul_nonneg (by positivity) (Row.capacity_nonneg _ hd le_rfl))
      (add_nonneg le_rfl (rem_nonneg hd _ _))

include hd hf in
theorem right_idle (hv : Good v) (hu : 0 ≤ u)
    (he : ¬ liveTake (L := P.layout) (A := A) (a := a) i j) :
    RightReady (v := v) (u := u) h ha i j n := by
  refine ⟨_,fun b hs hmem => (he ⟨b,hs,hmem⟩).elim,
    l1_mans_le_one (network E) (hv.right P.layout (a,i,j)) (h.query ha i (j.val+1)), ?_⟩
  rw [answer,err_zero,takeTail,ite_eq_right he,add_zero]
  exact Control.zero (mul_nonneg (by positivity)
    (zero_le_one.trans (reserve_bounds ((h.order a A ha).restart hd hf i j.val)).1))
    (P.layout.restart_nonneg hu _ _)

include hd hf in
theorem right_active (hp : P.Valid) {b : Slot E} (hs : P.layout.scan a i j = some b)
    (hb : b.1 ∈ A)
    (he : Entered P edge ((h.order a A ha).graph i (j.val+1)) (opp b) v u n) :
    RightReady (v := v) (u := u) h ha i j n := by
  have ha' : (opp b).1 ∉ (h.order a A ha).graph i (j.val+1) := (h.fresh_active ha hs hb).1
  have hy := exact_unit h ha' hd (hf.mono ((h.order a A ha).graph_subset _ _))
    (t := coupling P.t) (fun e _ => hp.bound.real e) 0 0
    (n := d*((h.order a A ha).graph i (j.val+1)).card+d) (by omega)
  rw [Fin.val_zero,h.point_zero ha'] at hy
  refine ⟨_,?_,hy,?_⟩
  · intro c hc _
    rw [hs] at hc
    rw [Option.some.inj hc]
  · have hz : liveTake (L := P.layout) (A := A) (a := a) i j := ⟨b,hs,hb⟩
    rw [takeTail,ite_eq_left hz,h.exit_real ha hs hb]
    have hr : P.layout.nextArrival (a,i,j) = opp b := by
      simp [Layout.nextArrival,Layout.slot,hs]
    unfold Layout.rightChild Layout.restartCost Layout.restart
    rw [hr]
    exact he

#print axioms right_active
end
end CriticalCounting.Threshold.Spin.Fast
