import DegreeFree.Ising.Key
import DegreeFree.Ising.Splice
import DegreeFree.Ising.Iteration
import DegreeFree.Ising.Averaging

/-!
Backward recurrence for a single edge insertion. Each position has one
mixture, obtained by iterating two compressions with the same local Gram
function and mixing the two outputs. Only the proof uses frozen queries.
-/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

abbrev Deck (E : Type) (d : ℕ) := Key E d → Mix (Slot E)
abbrev Oracle (E : Type) (d : ℕ) := ℕ → Key E d → Gram (Slot E)

structure Program (E : Type) (d : ℕ) where
  layout : Layout E d
  t : E → ℚ
  M : ℕ
  J : ℕ

variable {E : Type} {d : ℕ}
def Good (v : Deck E d) : Prop := ∀ k, IsProb (v k)

def leftChild (v : Deck E d) (k : Key E d) := forward blank v k

theorem Good.left {v : Deck E d} (hv : Good v) (k : Key E d) :
    IsProb (leftChild v k) := by
  unfold leftChild forward
  split
  · exact hv _
  · exact blank_prob

variable [NeZero d]

def Layout.rightChild (L : Layout E d) (v : Deck E d) (k : Key E d) :=
  pool (L.restart v k)

theorem Good.right {v : Deck E d} (hv : Good v) (L : Layout E d) (k : Key E d) :
    IsProb (L.rightChild v k) :=
  pool_prob (NeZero.pos d) fun _ => hv _

def rootMix (v : Deck E d) (a : Slot E) := pool (fun i => v (start a i))

theorem Good.root {v : Deck E d} (hv : Good v) (a : Slot E) :
    IsProb (rootMix v a) := pool_prob (NeZero.pos d) fun _ => hv _

namespace Program

variable [DecidableEq E] (P : Program E d)

structure Valid : Prop where
  bound : Bounded P.t d
  width : 1 ≤ P.M

def earlier (v : Deck E d) (k : Key E d) :=
  passUpdate P.t k.2.2 (P.layout.slot k) (leftChild v k)

def across (v : Deck E d) (k : Key E d) :=
  takeUpdate P.t d k.1 (P.layout.marks k.1 k.2.1 k.2.2.val) (P.layout.slot k)
    (P.layout.rightChild v k)

def step (g : Key E d → Gram (Slot E)) (v : Deck E d) (k : Key E d) :=
  Mixture.choose k.2.2 (iterate (g k) P.M (P.earlier v k) P.J)
    (iterate (g k) P.M (P.across v k) P.J)

def back (G : Oracle E d) : ℕ → ℕ → Deck E d
  | _, 0 => fun _ => blank
  | h, n+1 => P.step (G h) (back G (h+1) n)

variable {P} {v : Deck E d}

omit [NeZero d] in
theorem Valid.earlier (hp : P.Valid) (hv : Good v) (k : Key E d) :
    Preserves (P.earlier v k) :=
  fun _ hm => pass_prob hp.bound _ _ (hv.left _) hm

theorem Valid.across (hp : P.Valid) (hv : Good v) (k : Key E d) :
    Preserves (P.across v k) :=
  fun _ hm => take_prob hp.bound (NeZero.pos _) _ _ _ (hv.right _ _) hm

theorem Valid.step [Fintype E] (hp : P.Valid) (hv : Good v) (g : Key E d → Gram (Slot E)) :
    Good (P.step g v) :=
  fun k => choose_prob _ (iterate_prob hp.width (hp.earlier hv k) _)
    (iterate_prob hp.width (hp.across hv k) _)

theorem Valid.back [Fintype E] (hp : P.Valid) (G : Oracle E d) (h n : ℕ) : Good (P.back G h n) := by
  induction n generalizing h with
  | zero => exact fun _ => blank_prob
  | succ n ih => exact hp.step (ih _) _

noncomputable section
variable [Fintype E] (P)

def cost (g : Key E d → Gram (Slot E)) (v : Deck E d) (u : Value E d)
    (k : Key E d) (S : Finset E) : ℝ :=
  let T := freeze (P.layout.slot k) S
  blend d k.2.2.val
    (forwardCost u k T + 2 * delta (network E) (g k) P.M (P.earlier v k) P.J S ^ 2)
    (P.layout.restartCost u k T + 2 * delta (network E) (g k) P.M (P.across v k) P.J S ^ 2)

def budget (G : Oracle E d) : ℕ → ℕ → Value E d
  | _, 0 => 0
  | h, n+1 => P.cost (G h) (P.back G (h+1) n) (budget G (h+1) n)

theorem cost_nonneg (g : Key E d → Gram (Slot E)) (v : Deck E d)
    {u : Value E d} (hu : ∀ k S, 0 ≤ u k S) (k : Key E d) (S : Finset E) :
    0 ≤ P.cost g v u k S :=
  blend_nonneg k.2.2.isLt
    (add_nonneg (forward_nonneg hu _ _) (by positivity))
    (add_nonneg (P.layout.restart_nonneg hu _ _) (by positivity))

theorem budget_nonneg (G : Oracle E d) (h n : ℕ) (k : Key E d) (S : Finset E) :
    0 ≤ P.budget G h n k S := by
  induction n generalizing h k S with
  | zero => exact le_rfl
  | succ n ih => exact P.cost_nonneg _ _ (ih _) _ _

end
end Program

variable [DecidableEq E]

def answer (v : Mix (Slot E)) (S : Finset E) := mans (network E) v S

theorem answer_bound [Fintype E] {m : Mix (Slot E)} (hm : IsProb m) (S : Finset E)
    (c : Slot E) : |answer m S c| ≤ 1 :=
  (abs_coord _ c).trans (l1_mans_le_one (network E) hm S)

theorem rootMix_gap [Fintype E] (v : Deck E d) (a : Slot E) (S : Finset E) (y : Slot E → ℝ) :
    gap (answer (rootMix v a) S) y ≤
      average d (fun i => gap (answer (v (start a i)) S) y) := by
  unfold rootMix answer
  rw [pool_ans]
  exact gap_average (NeZero.pos d) _ _

#print axioms Program.Valid.back
end CriticalCounting.Threshold.Spin
