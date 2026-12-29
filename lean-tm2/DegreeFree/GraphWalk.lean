import DegreeFree.Cyclic
import DegreeFree.Pairing

/-!
The graph state consists of the surviving edges and a vertex with at least
one free port. A non-live take is represented by the empty graph at that
vertex, where every later multiplier is one.
-/

namespace CriticalCounting.Threshold.Spin
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V]

structure State (edge : E → V × V) (t : E → ℝ) (d : ℕ) where
  A : Finset E
  v : V
  feasible : Feasible A edge d
  room : degree A edge v ≤ d
  coupling : ∀ e ∈ A, |t e| ≤ crit d e

namespace State
variable {edge : E → V × V} {t : E → ℝ} {d : ℕ}

def stop (v : V) : State edge t d where
  A := ∅
  v := v
  feasible := ⟨by simp, fun w => by simp [degree,star]⟩
  room := by simp [degree,star]
  coupling := by simp

abbrev Policy (edge : E → V × V) (t : E → ℝ) (d : ℕ) :=
  (s : State edge t d) → Order (star s.A edge s.v) d

def cycle [NeZero d] : Policy edge t d := fun s => Order.standard s.room

variable [DecidableEq E]
variable (O : Policy edge t d) (s : State edge t d)

def move (i j : Fin d) : State edge t d :=
  match h : (O s).read i j.val with
  | none => stop s.v
  | some e =>
    ⟨(O s).graph i (j.val+1),other s.v (edge e),
      s.feasible.mono ((O s).graph_subset _ _),(O s).graph_next s.feasible h,
      fun e he => s.coupling e ((O s).graph_subset _ _ he)⟩

theorem decrease (i j : Fin d) {e : E} (h : (O s).read i j.val = some e) :
    ((O s).graph i (j.val+1)).card < s.A.card := by
  have he : e ∈ s.A := (mem_filter.mp (((O s).find _ _ _).mp h).1).1
  exact card_lt_card ⟨(O s).graph_subset _ _,fun hs => ((O s).graph_removed h).1 (hs he)⟩

variable [Fintype V]

theorem move_mass (hd : 2 ≤ d) (i j : Fin d) :
    B (move O s i j).A edge d (move O s i j).v 0 = (O s).exitMass i j.val := by
  unfold move Order.exitMass
  split
  · rename_i he
    rw [he]
    exact B_conclude (A := ∅) (edge := edge) (v := s.v) hd (by simp [Isolated])
  · rename_i e he
    simp [he]

def asWalk (hd : 2 ≤ d) : Walk (State edge t d) d where
  block := fun x _ => (O x).block hd x.feasible
  mass := fun x => B x.A edge d x.v 0
  common := fun _ _ => rfl
  next := fun x _ => move O x
  restart := fun x _ => move_mass O x hd
  p := fun x _ => (O x).signed t
  dominated := fun x _ i j _ => (O x).dominated hd x.coupling i j

/-- Finite expectation over arbitrary cyclic starts and take positions. -/
def moment : ℕ → State edge t d → ℝ
  | 0, _ => 1
  | n+1, x =>
    (∑ i : Fin d, ∑ j : Fin d, (∏ k ∈ range (j.val+1), factor ((O x).signed t i k)) *
      moment n (move O x i j)) / (d:ℝ)^2

theorem moment_eq (hd : 2 ≤ d) (n : ℕ) (x : State edge t d) :
    moment O n x = (asWalk O hd).moment n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [moment,Walk.moment]
    simp_rw [ih]
    change _ = (_ + _) / (2:ℝ)
    unfold Walk.atOrder
    simp only [asWalk]
    ring

theorem moment_bound (hd : 2 ≤ d) (n : ℕ) (x : State edge t d) :
    moment O n x ≤ 100 := by rw [moment_eq O hd]; exact Walk.moment_le _ hd n _

theorem stop_moment (hd : 2 ≤ d) (n : ℕ) (v : V) :
    moment O n (stop v) = 1 := by
  have hn (i : Fin d) (j : ℕ) : (O (stop v)).read i j = none := by
    cases h : (O (stop v)).read i j with
    | none => rfl
    | some e =>
      have h' := ((O (stop v)).find _ _ _).mp h
      exact (notMem_empty e (mem_filter.mp h'.1).1).elim
  have hm (i j : Fin d) : move O (stop v) i j = stop v := by
    unfold move
    split
    · rfl
    · rename_i e he
      simp [hn] at he
  have hp (i : Fin d) (j : ℕ) : (O (stop v)).signed t i j = 0 := by
    simp [Order.signed,hn]
  have h0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moment]
    simp only [hp,hm,ih,factor,abs_zero,sub_zero,one_pow,Real.sqrt_one,div_one,
      prod_const_one,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

theorem uniform_moment {A : Finset E} (hd : 2 ≤ d) (hf : Feasible A edge d)
    (ht : ∀ e ∈ A, |t e| ≤ crit d e) (v : V) (hv : degree A edge v ≤ d) (n : ℕ) :
    letI : NeZero d := ⟨by omega⟩
    moment cycle n (⟨A,v,hf,hv,ht⟩ : State edge t d) ≤ 100 := by
  let _ : NeZero d := ⟨by omega⟩
  exact moment_bound cycle hd n _

#print axioms uniform_moment
end State
end
end CriticalCounting.Threshold.Spin
