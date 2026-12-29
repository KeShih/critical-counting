import DegreeFree.Ising.Product
import DegreeFree.Ising.Roster
import FPTASBoth.Ising.Correct

/-!
One algorithm on the existing bit encoding. The degree supplied to the
statement is absent from the algorithm. The machine uses the maximum
of the degrees in the input, with a lower bound of three.
-/
open Finset CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.Uniform

abbrev Ix (x : Input) := Fin x.2.1.length

def band (x : Input) : ℕ :=
  ((List.range x.1).map (degreeAt x.2.1)).foldl max 3

def block (x : Input) : ℕ := band x - 1

theorem max_bound (l : List ℕ) (n k : ℕ) :
    l.foldl max n ≤ k ↔ n ≤ k ∧ ∀ v ∈ l, v ≤ k := by
  induction l generalizing n with
  | nil => simp
  | cons v l ih => simp [ih,max_le_iff,and_assoc]

theorem band_spec (x : Input) (k : ℕ) :
    band x ≤ k ↔ 3 ≤ k ∧ ∀ i < x.1, degreeAt x.2.1 i ≤ k := by
  simp [band,max_bound]

theorem band_ge (x : Input) : 3 ≤ band x := ((band_spec x _).mp le_rfl).1

theorem block_ge (x : Input) : 2 ≤ block x := by
  have := band_ge x
  unfold block
  omega

instance block_ne (x : Input) : NeZero (block x) := ⟨by have := block_ge x; omega⟩

theorem degree_le (x : Input) (i : ℕ) (hi : i < x.1) : degreeAt x.2.1 i ≤ block x + 1 := by
  have h := ((band_spec x _).mp le_rfl).2 i hi
  unfold block
  omega

def loc (x : Input) (a : Slot (Ix x)) : ℕ :=
  if a.2 then x.2.1[a.1.val].1 else x.2.1[a.1.val].2.1

def interaction (x : Input) (e : Ix x) := Paper.coupling x.2.1[e.val].2.2

def layout (x : Input) := rotating (loc x) (block x)

def value (x : Input) : ℚ :=
  CriticalCounting.Threshold.Spin.normalized (layout x) (interaction x) x.2.2

def run (x : Input) : ℚ := factor x * value x

variable {Δ : ℕ}

def endpoints (x : Checked Δ) (i : Ix x.val) := ((graph x).fst i, (graph x).snd i)

theorem loc_eq (x : Checked Δ) (a : Slot (Ix x.val)) :
    loc x.val a = (site (endpoints x) a).val := by
  rcases a with ⟨e,_|_⟩ <;> rfl

theorem admissible (hΔ : 3 ≤ Δ) (x : Checked Δ) :
    Bounded (interaction x.val) (block x.val) := by
  have hb := (band_spec x.val Δ).mpr ⟨hΔ,((accepts_iff _ _).mp x.property).2⟩
  have hle : block x.val ≤ Δ - 1 := Nat.sub_le_sub_right hb _
  have hp := block_ge x.val
  intro i
  exact (coupling_bound hΔ x i).trans (one_div_le_one_div_of_le
    (by exact_mod_cast (show 0 < block x.val by omega))
    (by exact_mod_cast hle))

theorem feasible (x : Checked Δ) (hs : ∀ i, (graph x).fst i ≠ (graph x).snd i) :
    Feasible univ (endpoints x) (block x.val) := by
  refine ⟨fun i _ => hs i, fun v => ?_⟩
  have h := degree_le x.val v.val v.isLt
  rw [← degree_graph x,CriticalCounting.Ising.WeightedMultigraph.degree_eq_sum] at h
  refine le_trans ?_ h
  rw [degree,CriticalCounting.Threshold.Spin.star,card_filter]
  apply sum_le_sum
  intro i _
  simp only [endpoints,QMultigraph.toReal_fst,QMultigraph.toReal_snd]
  split_ifs <;> grind

def valid_layout (x : Checked Δ) (hs : ∀ i, (graph x).fst i ≠ (graph x).snd i) :
    (layout x.val).Fits (endpoints x) :=
  rotating_fits (feasible x hs) (by
    intro a b
    rw [loc_eq x,loc_eq x,Fin.val_inj])

#print axioms admissible
#print axioms valid_layout
end FPTASBoth.Ising.Uniform
