import DegreeFree.Ising.Propagate

/-!
A pass spends one position in the same block. A take which needs a new
answer starts a new block with at least one fewer live edge. The number
of edges at entry to the current block therefore suffices to bound depth.
-/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
noncomputable section
variable {V E : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    {d : ℕ} [NeZero d] {P : Program E d} {edge : E → V × V}
    {A : Finset E} {a : Slot E} {u : Value E d} {v : Deck E d} {m : ℝ}

variable (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (i j : Fin d)

omit [NeZero d] in
theorem left_ready (hm : 0 ≤ m)
    (hpass : ∀ hj : j.val+1 < d, Positioned h ha hd hf v u m i ⟨j.val+1,hj⟩) :
    LeftReady (v := v) (u := u) h ha hd hf i j m := by
  unfold LeftReady leftChild forwardCost forward
  by_cases hj : j.val+1 < d
  · rw [dite_eq_left hj,dite_eq_left hj]
    exact hpass hj
  · have he : j.val+1 = d := by omega
    rw [dite_eq_right hj,dite_eq_right hj,answer,blank_ans,he,h.point_end ha,gap_zero]
    exact Control.zero (mul_nonneg hm (Row.capacity_nonneg _ hd le_rfl)) le_rfl

theorem right_idle (hv : Good v) (hu : ∀ k S, 0 ≤ u k S) (hm : 0 ≤ m)
    (he : ∀ b, P.layout.scan a i j = some b → b.1 ∉ A)
    (hb : 0 ≤ reserve ((h.order a A ha).exitMass i j.val)) :
    RightReady (v := v) (u := u) h ha i j m := by
  refine ⟨_,fun b hs hmem => (he b hs hmem).elim,
    answer_bound (hv.right P.layout (a,i,j)) (h.query ha i (j.val+1)), ?_⟩
  rw [gap_zero]
  exact Control.zero (mul_nonneg hm hb) (P.layout.restart_nonneg hu _ _)

theorem right_active {b : Slot E} (hs : P.layout.scan a i j = some b)
    (hb : b.1 ∈ A)
    (he : Entered P edge ((h.order a A ha).graph i (j.val+1)) (opp b) v u m)
    (ht : ∀ e ∈ A, |coupling P.t e| < 1) :
    RightReady (v := v) (u := u) h ha i j m := by
  refine ⟨entry ((h.order a A ha).graph i (j.val+1)) edge (coupling P.t) (opp b) d, ?_, ?_, ?_⟩
  · intro c hc _
    rw [hs] at hc
    rw [Option.some.inj hc]
  · exact visible_bound (fun e hx => ht e ((h.order a A ha).graph_subset _ _ hx))
      (.inr (by exact_mod_cast NeZero.pos d)) _ _
  · rw [h.exit_real ha hs hb]
    have hr : P.layout.nextArrival (a,i,j) = opp b := by
      simp [Layout.nextArrival,Layout.slot,hs]
    unfold Layout.rightChild Layout.restartCost Layout.restart
    rw [hr]
    exact he

omit [Fintype E] [Fintype V] [NeZero d] in
theorem depth_step {n : ℕ} (hn : d * A.card + d ≤ (n+1) + j.val)
    {b : Slot E} (hs : P.layout.scan a i j = some b) (hb : b.1 ∈ A) :
    d * ((h.order a A ha).graph i (j.val+1)).card + d ≤ n := by
  have hc : ((h.order a A ha).graph i (j.val+1)).card < A.card :=
    card_lt_card ⟨(h.order a A ha).graph_subset _ _,
      fun hu => (h.fresh_active ha hs hb).1 (hu hb)⟩
  have hm := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hc)
  rw [Nat.mul_succ] at hm
  omega

theorem depth (hp : P.Valid) (G : Oracle E d) (r n : ℕ)
    (hn : d * A.card + d ≤ n + j.val) :
    Positioned h ha hd hf (P.back G r n) (P.budget G r n) n i j := by
  induction n generalizing r A a i j with
  | zero => omega
  | succ n ih =>
    have hm : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hv := hp.back G (r+1) n
    have hu := P.budget_nonneg G (r+1) n
    rw [Program.back,Program.budget,Nat.cast_succ]
    refine propagate h ha hd hf i j n hp hv hm _ ?_ ?_
    · exact left_ready h ha hd hf i j hm fun hj => ih ha hf i ⟨j.val+1,hj⟩ (r+1)
        (by change _ ≤ n + (j.val+1); omega)
    · by_cases H : ∃ b, P.layout.scan a i j = some b ∧ b.1 ∈ A
      · obtain ⟨b,hs,hb⟩ := H
        have hn' := depth_step h ha i j hn hs hb
        have ha' : (opp b).1 ∉ (h.order a A ha).graph i (j.val+1) := (h.fresh_active ha hs hb).1
        have hf' := hf.mono ((h.order a A ha).graph_subset i (j.val+1))
        refine right_active h ha i j hs hb ?_ (fun e _ => (hp.bound.real _).trans_lt (crit_lt hd _))
        refine entered_of_positioned h ha' hd hf' hm fun l => ?_
        exact ih ha' hf' l 0 (r+1) (by simpa using hn')
      · exact right_idle h ha i j hv hu hm (fun b hs hb => H ⟨b,hs,hb⟩)
          (zero_le_one.trans (reserve_bounds ((h.order a A ha).restart hd hf i j.val)).1)

def height (E : Type) [Fintype E] (d : ℕ) := d * Fintype.card E + d

include h ha hd hf in
theorem root_control (hp : P.Valid) (G : Oracle E d) {n : ℕ}
    (hn : d * A.card + d ≤ n) :
    Entered P edge A a (P.back G 0 n) (P.budget G 0 n) n := by
  refine entered_of_positioned h ha hd hf (Nat.cast_nonneg _) fun i => ?_
  exact depth h ha hd hf i 0 hp G 0 n (by simpa using hn)

#print axioms depth
#print axioms root_control
end
end CriticalCounting.Threshold.Spin
