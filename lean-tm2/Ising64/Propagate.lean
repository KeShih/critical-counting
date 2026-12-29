import Ising64.Position
import Ising64.Table

/-! Use the nonamplified third coordinate of the dual inequality for
the truncation error as well as the integrated compression loss. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {V E : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    {d : ℕ} [NeZero d] {P : Program E d} {edge : E → V × V} {a : Slot E} {A : Finset E}
    {v : Deck E d} {u : Value E d}
    (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (i j : Fin d) (n : ℕ)

omit [NeZero d] in
theorem merge_tail {l r z w x y m : ℝ} (hs : blend d j.val x y ≤ m) :
    blend d j.val (l+x+z) (r+y+w) ≤ blend d j.val l r + blend d j.val z w + m := by
  rw [blend_add,blend_add]
  linarith only [hs]

include hd hf in
theorem next_unit (hp : P.Valid) : l1 (h.point ha (coupling P.t) i (j.val+1)) ≤ 1 := by
  by_cases hj : j.val+1 < d
  · exact exact_unit h ha hd hf (t := coupling P.t) (fun e _ => hp.bound.real e) i
      ⟨j.val+1,hj⟩ (n := d * A.card + d) (by omega)
  · rw [show j.val+1=d by omega,h.point_end ha]
    simp [l1]

set_option maxHeartbeats 450000 in
theorem propagate (hp : P.Valid) (hv : Good v) (g : Key E d → Gram (Slot E))
    (hl : LeftReady (v := v) (u := u) h ha hd hf i j n)
    (hr : RightReady (v := v) (u := u) h ha i j n) :
    Positioned h ha hd hf (step P g v) (cost P g v u) (n+1) i j := by
  let p := h.order a A ha
  let k : Key E d := (a,i,j)
  let S := h.query ha i j.val
  let T := h.query ha i (j.val+1)
  let X := p.graph i j.val
  let s := p.row hd hf i
  let l := passRule X a (P.layout.scan a i j) (coupling P.t) ((d:ℝ)-j.val)
  let r := takeRule X a (P.layout.marks a i j.val) (P.layout.scan a i j) (coupling P.t) d
  have ht : ∀ e ∈ A, |coupling P.t e| < 1 := fun e _ => (hp.bound.real e).trans_lt (crit_lt hd _)
  have hx : ∀ e ∈ X, |coupling P.t e| ≤ crit d e := fun e _ => hp.bound.real _
  have hd' : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  have vl : l.Valid :=
    pass_valid a _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hx
  have vr : r.Valid := take_valid _ (NeZero.pos _) (P.layout.arrival _ _ _) hx
  have hab : |p.signed (coupling P.t) i j.val| ≤ s.a j.val :=
    p.dominated hd (fun e _ => hp.bound.real _) i j.val
  have hb := hab.trans (s.coeff_bounds hd j.isLt).2
  obtain ⟨y,hy,hy',hr⟩ := hr
  have eq := h.equation ha ht i j hy
  have els (z : Mix (Slot E)) (hz : IsProb z) : answer (P.earlier v k z) S =
      l.step (answer (leftChild v k) T) (answer z S) := by
    have he := pass_eval hp.bound a j (P.layout.scan a i j) (leftChild v k) hz X
    rw [show Xᶜ = h.query ha i j.val from rfl, h.query_next ha i j] at he
    exact he
  have ers (z : Mix (Slot E)) (hz : IsProb z) : answer (P.across v k z) S =
      r.step (answer (P.layout.rightChild v k) T) (answer z S) := by
    have he := take_eval hp.bound (NeZero.pos _) (P.layout.arrival a i j.val)
      (fun c hc => h.frozen_mark ha i _ j.isLt.le hc) (P.layout.scan a i j) (hv.right P.layout k) hz
    rw [← Layout.Fits.query, h.query_next ha i j] at he
    exact he
  obtain ⟨hl1,hr1⟩ := solved_pair h ha hd hf (t := coupling P.t) (fun e _ => hp.bound.real e) i j hy
    (next_unit h ha hd hf i j hp) hy'
  have estL := iterate_err (levels d P.M) (network E) (G := g k) hp.width (hp.earlier hv k) vl els
    hl1 (eq.left.symm ▸ hb) P.J
  have estR := iterate_err (levels d P.M) (network E) (G := g k) hp.width (hp.across hv k) vr ers hr1
    (eq.right.symm ▸ hb) P.J
  rw [show l.price _ = p.signed (coupling P.t) i j.val from eq.left] at estL
  rw [show r.price _ = p.signed (coupling P.t) i j.val from eq.right] at estR
  have hz : err (answer (step P g v k) S) (h.point ha (coupling P.t) i j.val) ≤
      blend d j.val (err (answer (iterate (levels d P.M) (g k) P.M (P.earlier v k) P.J) S)
        (l.solve (h.point ha (coupling P.t) i (j.val+1))))
        (err (answer (iterate (levels d P.M) (g k) P.M (P.across v k) P.J) S) (r.solve y)) := by
    rw [eq.solved hb j.isLt,step,answer,Mixture.choose_ans]
    exact convex j _ _ _ _
  have hstep := s.update hd j.isLt (by positivity : (0:ℝ) ≤ n+1) hab hl hr estL estR
    (delta_range _ _ _ _ _ _ _) (delta_range _ _ _ _ _ _ _) hz
  unfold Positioned
  rw [Nat.cast_succ]
  refine hstep.mono le_rfl le_rfl ?_
  rw [cost,Pi.add_apply,Pi.add_apply,Layout.shift_apply]
  dsimp only [Layout.slot]
  rw [h.query_next ha i j]
  exact merge_tail j (survival_step h ha i j hd n)

#print axioms propagate
end
end CriticalCounting.Threshold.Spin.Fast
