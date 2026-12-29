import DegreeFree.Ising.Program
import DegreeFree.Ising.Exact
import DegreeFree.Pairing

/-! Transport the error from both children of one actual table entry. -/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
noncomputable section

variable {V E : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V] {d : ℕ}
  {L : Layout E d} {edge : E → V × V} {a : Slot E} {A : Finset E}

namespace Layout.Fits

variable (h : L.Fits edge) (ha : a.1 ∉ A)

def query (i : Fin d) (j : ℕ) : Finset E := ((h.order a A ha).graph i j)ᶜ

omit [Fintype V] in
theorem query_zero (i : Fin d) : h.query ha i 0 = Aᶜ := by simp [query,Order.graph_start]

omit [Fintype V] in
theorem query_next (i j : Fin d) :
    freeze (L.scan a i j) (h.query ha i j.val) = h.query ha i (j.val+1) := by
  cases hs : L.scan a i j with
  | none => rw [freeze,query,query,(h.order a A ha).graph_fixed (h.omitted ha hs)]
  | some b =>
    rw [freeze,query,query,h.graph_freeze ha hs]
    ext e
    simp

end Layout.Fits

variable [NeZero d] {P : Program E d} {v : Deck E d} {u : Value E d}

def Positioned (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (v : Deck E d) (u : Value E d) (m : ℝ) (i j : Fin d) : Prop :=
  Control (gap (answer (v (a,i,j)) (h.query ha i j.val)) (h.point ha (coupling P.t) i j.val))
    (m * ((h.order a A ha).row hd hf i).capacity j.val) (u (a,i,j) (h.query ha i j.val))

def Entered (P : Program E d) (edge : E → V × V) (A : Finset E) (a : Slot E)
    (v : Deck E d) (u : Value E d) (m : ℝ) : Prop :=
  Control (gap (answer (rootMix v a) Aᶜ) (entry A edge (coupling P.t) a d))
    (m * reserve (B A edge d (site edge a) 0))
    (average d (fun i => u (start a i) Aᶜ))

theorem entered_of_positioned (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d)
    (hf : Feasible A edge d) {m : ℝ} (hm : 0 ≤ m)
    (hz : ∀ i, Positioned h ha hd hf v u m i 0) : Entered P edge A a v u m := by
  refine ((h.order a A ha).block hd hf).update hd hm ?_
    (rootMix_gap v a Aᶜ (entry A edge (coupling P.t) a d))
  intro i
  have hi := hz i
  simp only [Positioned,Fin.val_zero,h.query_zero ha,h.point_zero ha] at hi
  exact hi

variable (h : P.layout.Fits edge) (ha : a.1 ∉ A) (hd : 2 ≤ d) (hf : Feasible A edge d)
    (i j : Fin d) (m : ℝ)

def LeftReady : Prop :=
  Control
    (gap (answer (leftChild v (a,i,j)) (h.query ha i (j.val+1)))
      (h.point ha (coupling P.t) i (j.val+1)))
    (m * ((h.order a A ha).row hd hf i).capacity (j.val+1))
    (forwardCost u (a,i,j) (h.query ha i (j.val+1)))

def RightReady : Prop :=
  ∃ y : Slot E → ℝ, h.CorrectRight ha (coupling P.t) i j y ∧
    (∀ c, |y c| ≤ 1) ∧
    Control
      (gap (answer (P.layout.rightChild v (a,i,j)) (h.query ha i (j.val+1))) y)
      (m * reserve ((h.order a A ha).exitMass i j.val))
      (P.layout.restartCost u (a,i,j) (h.query ha i (j.val+1)))

theorem propagate (hp : P.Valid) (hv : Good v) (hm : 0 ≤ m) (g : Key E d → Gram (Slot E))
    (hl : LeftReady (v := v) (u := u) h ha hd hf i j m)
    (hr : RightReady (v := v) (u := u) h ha i j m) :
    Positioned h ha hd hf (P.step g v) (P.cost g v u) (m+1) i j := by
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
  have estL := iterate_gap (network E) (G := g k) hp.width (hp.earlier hv k) vl els
    (h.point_bound ha ht i j.isLt) (eq.left.symm ▸ hb) P.J
  have estR := iterate_gap (network E) (G := g k) hp.width (hp.across hv k) vr ers hy'
    (eq.right.symm ▸ hb) P.J
  rw [show l.price _ = p.signed (coupling P.t) i j.val from eq.left] at estL
  rw [show r.price _ = p.signed (coupling P.t) i j.val from eq.right] at estR
  unfold Positioned Program.cost
  dsimp only [Layout.slot]
  rw [h.query_next ha i j]
  refine s.update hd j.isLt hm hab hl hr estL estR
    (delta_range _ _ _ _ _ _) (delta_range _ _ _ _ _ _) ?_
  rw [eq.solved hb j.isLt,Program.step,answer,choose_ans]
  exact gap_blend j _ _ _ _

#print axioms propagate
end
end CriticalCounting.Threshold.Spin
