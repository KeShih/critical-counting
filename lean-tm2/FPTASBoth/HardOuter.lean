import FPTASBoth.HardGraph
import FPTASBoth.Ordered
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! The queries in the hard-core reduction can be addressed by two unary vertices.
Their order determines the remaining set, so the machine needs no search over subsets. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime CritFPTAS
open FPTASBoth.Ordered
namespace FPTASBoth.HardInput

abbrev Query := (Data × ℕ) × ℕ
abbrev encQuery : Query ↪ List Bool :=
  encProd (encProd encData Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary

def entry (p : Query → ℚ) (q : Query) : ℚ :=
  if decide (q.1.2 < q.2) then clip01Q (p q) else 1

def line (p : Query → ℚ) (lam : ℚ) (q : Data × ℕ) : ℚ :=
  1 + lam * ((row q.1 q.2).map fun v => entry p (q,v)).prod

def outer (p : Query → ℚ) (lam : ℚ) (x : Data) : ℚ :=
  ((List.range x.1).map fun u => line p lam (x,u)).prod

theorem outerPoly {p : Query → ℚ} (hp : ComputableInPolyTime p encQuery encRat) (lam : ℚ) :
    ComputableInPolyTime (outer p lam) encData encRat := by
  have hq : ComputableInPolyTime (fun q : Query => q) encQuery encQuery :=
    ComputableInPolyTime.id'
  have htest := unary_lt' hq.fst'.snd' hq.snd'
  have hclip := rat_max.comp ((const 0).prod (rat_min.comp ((const 1).prod hp)))
  have he : ComputableInPolyTime (entry p) encQuery encRat :=
    ComputableInPolyTime.ite htest hclip (const 1)
  have hl : ComputableInPolyTime (line p lam)
      (encProd encData Turing.MultiTapeTM.encUnary) encRat :=
    rat_add' (const 1) (rat_mul' (const lam) (rat_prod.comp
      (mapWith he ComputableInPolyTime.id' rowPoly)))
  have hx : ComputableInPolyTime (fun x : Data => x) encData encData :=
    ComputableInPolyTime.id'
  exact rat_prod.comp (mapWith hl hx (unary_range' hx.fst'))

variable (x : FPTASInput)

def nbs (u : Fin x.n) :=
  (List.finRange x.n).filter (fun v => decide (x.graph.Adj u v))

theorem nbs_mem (u v : Fin x.n) : v ∈ nbs x u ↔ x.graph.Adj u v := by
  simp [nbs]

def current (u : Fin x.n) : Finset (Fin x.n) :=
  remaining Finset.univ (List.finRange x.n) u

def alive (u v : Fin x.n) : Finset (Fin x.n) :=
  remaining ((current x u).erase u) (nbs x u) v

theorem current_mem (u v : Fin x.n) : v ∈ current x u ↔ u ≤ v := by
  simp [current,remaining]

theorem alive_mem (u v w : Fin x.n) :
    w ∈ alive x u v ↔ u < w ∧ (v ≤ w ∨ ¬x.graph.Adj u w) := by
  simp only [alive,remaining,Finset.mem_filter,Finset.mem_erase,current_mem,nbs_mem]
  have he : w ≠ u ∧ u ≤ w ↔ u < w := by omega
  rw [he]

theorem alive_self (u v : Fin x.n) : v ∈ alive x u v ↔ u < v := by
  simp [alive_mem]

theorem alive_degree {d : ℕ} (hd : x.Admissible (d+1))
    (u v : Fin x.n) (ha : x.graph.Adj u v) :
    ((alive x u v).filter (x.graph.Adj v)).card ≤ d := by
  have hlt : (alive x u v).filter (x.graph.Adj v) ⊂ Finset.univ.filter (x.graph.Adj v) := by
    constructor
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    · intro h
      have hu := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ u,ha.symm⟩))).1
      exact lt_irrefl u ((alive_mem x u v u).mp hu).1
  exact Nat.le_of_lt_succ ((Finset.card_lt_card hlt).trans_le (hd v))

theorem outer_eq (lam : ℚ) (z : Finset (Fin x.n) → Fin x.n → ℚ) (p : Query → ℚ)
    (hp : ∀ u v : Fin x.n, x.graph.Adj u v → u < v →
      p ((data x,u.val),v.val) = z (alive x u v) v) :
    outer p lam (data x) = zEstQ lam (nbs x) z Finset.univ (List.finRange x.n) := by
  rw [z_eq _ _ _ _ _ (List.pairwise_lt_finRange _), outer, terms]
  change ((List.range x.n).map _).prod = _
  rw [← finRange_eq, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro u _
  change line p lam (data x,u.val) = Ordered.factor z lam (nbs x) (current x u) u
  rw [Ordered.factor, if_pos ((current_mem x u u).mpr le_rfl), line]
  have hrow : row (data x) u.val = (nbs x u).map Fin.val := row_eq x u
  have hsort : (nbs x u).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_finRange _)
  rw [hrow, List.map_map, seq_eq _ _ _ hsort, terms]
  congr 2
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  change entry p ((data x,u.val),v.val) = col z (alive x u v) v
  by_cases h : u < v
  · have h' : u.val < v.val := h
    rw [entry, if_pos (decide_eq_true h'), hp u v ((nbs_mem x u v).mp hv) h,
      col, if_pos ((alive_self x u v).mpr h)]
  · have h' : ¬u.val < v.val := h
    rw [entry, if_neg (fun e => h' (of_decide_eq_true e)), col,
      if_neg (fun e => h ((alive_self x u v).mp e))]

#print axioms alive_degree
#print axioms outer_eq
#print axioms outerPoly
end FPTASBoth.HardInput

