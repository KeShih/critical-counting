import Ising64.Propagate

/-! The same table works for arbitrarily short deterministic horizons.
The final bound separates the per-scan charge from the omitted tail. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {V E : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    {d : ℕ} [NeZero d] {P : Program E d} {edge : E → V × V} {a : Slot E} {A : Finset E}
    (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (i j : Fin d)

theorem terminal (hp : P.Valid) (G : Oracle E d) (r : ℕ) :
    Positioned h ha hd hf (back P G r 0) (budget P G r 0) 0 i j := by
  have ht := exact_unit h ha hd hf (t := coupling P.t) (fun e _ => hp.bound.real e) i j
    (n := d*A.card+d) (by omega)
  unfold Positioned
  rw [budget,back,answer,Mixture.blank_ans]
  simp only [Nat.cast_zero,zero_add,one_mul,Pi.zero_apply,remainder,Nat.zero_sub,pow_zero,
    err,zero_sub,l1_neg]
  have hc := ((h.order a A ha).row hd hf i).one_le_capacity hd j.isLt
  intro q hq
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg q),
    mul_le_mul_of_nonneg_left hc (pow_nonneg hq 3),
    mul_nonneg (sq_nonneg (q-1)) (by positivity : 0 ≤ 2*q+1)]

theorem positions (hp : P.Valid) (G : Oracle E d) (r n : ℕ) :
    Positioned h ha hd hf (back P G r n) (budget P G r n) n i j := by
  induction n generalizing r A a i j with
  | zero => exact terminal h ha hd hf i j hp G _
  | succ n ih =>
    have hv := good_back hp G (r+1) n
    rw [back,budget]
    refine propagate h ha hd hf i j n hp hv _ ?_ ?_
    · exact left_ready h ha hd hf i j n fun hj => ih ha hf i ⟨j.val+1,hj⟩ (r+1)
    · by_cases H : liveTake (L := P.layout) (A := A) (a := a) i j
      · obtain ⟨b,hs,hb⟩ := H
        have ha' : (opp b).1 ∉ (h.order a A ha).graph i (j.val+1) := (h.fresh_active ha hs hb).1
        have hf' := hf.mono ((h.order a A ha).graph_subset i (j.val+1))
        refine right_active h ha hd hf i j n hp hs hb ?_
        exact entered_of_positioned h ha' hd hf' fun l => ih ha' hf' l 0 (r+1)
      · exact right_idle h ha hd hf i j n hv (budget_nonneg _ _ _ _) H

include h ha hd hf in
theorem read_error (hp : P.Valid) {G : Oracle E d} (hG : Accurate P G a Aᶜ)
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hl : 4 * localBound P ≤ r^3)
    (ht : remainder d n A.card ≤ r^3) (c : Slot E) :
    |answer (rootMix (back P G 0 n) a) Aᶜ c - entry A edge (coupling P.t) a d c| ≤
      67 * ((n:ℝ)+1) * r := by
  have hz := entered_of_positioned h ha hd hf (fun i => positions h ha hd hf i 0 hp G 0 n)
  have hv := (h.order a A ha).graph_degree (0 : Fin d) (Nat.zero_le d)
  rw [Order.graph_start] at hv
  have hb := (reserve_bounds (B_bound hd hf hv)).2
  have he : average d (fun i => budget P G 0 n (start a i) Aᶜ) ≤ n * (4*localBound P) :=
    hG.integrated hp 0 n
  have hu := he.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  unfold Entered at hz
  refine le_trans (abs_coord
    (answer (rootMix (back P G 0 n) a) Aᶜ - entry A edge (coupling P.t) a d) c)
      (hz.conclude ?_ hr ?_)
  · exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_comm _ _)
  · rw [add_mul,one_mul]
    exact add_le_add hu ht

#print axioms read_error
end
end CriticalCounting.Threshold.Spin.Fast
