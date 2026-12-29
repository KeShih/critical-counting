import FPTASBoth.HardInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Build the ordered adjacency lists of the simple graph represented by any input.
Scan each possible neighbour only once. Repeated edges and the orientation of an edge
cannot alter the multiplicity of any neighbour. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput

def data (x : CritFPTAS.FPTASInput) : Data := (x.n,x.edges,x.m)
def decode (u : Data) : CritFPTAS.FPTASInput := ⟨u.1,u.2.1,u.2.2⟩

def adjacent (x : Data) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u,v) ∈ x.2.1) || decide ((v,u) ∈ x.2.1))

def row (x : Data) (u : ℕ) := (List.range x.1).filter (adjacent x u)
def rows (x : Data) := (List.range x.1).map (row x)
def good (d : ℕ) (x : Data) :=
  decide (1 ≤ x.2.2) && (List.range x.1).all fun u => decide ((row x u).length ≤ d + 1)

theorem adjacent_iff (x : CritFPTAS.FPTASInput) (u v : Fin x.n) :
    adjacent (data x) u.val v.val = true ↔ x.graph.Adj u v := by
  rw [adjacent, Bool.and_eq_true, Bool.or_eq_true, CritFPTAS.FPTASInput.graph_adj]
  refine and_congr ?_ (or_congr ?_ ?_)
  · rw [decide_eq_true_eq]
    exact not_congr Fin.ext_iff.symm
  · exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  · exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem finRange_eq (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros; simp

theorem row_eq (x : CritFPTAS.FPTASInput) (u : Fin x.n) :
    row (data x) u.val =
      ((List.finRange x.n).filter (fun v => decide (x.graph.Adj u v))).map Fin.val := by
  change (List.range x.n).filter _ = _
  rw [← finRange_eq, List.filter_map]
  have h : adjacent (data x) u.val ∘ Fin.val =
      (fun v : Fin x.n => decide (x.graph.Adj u v)) := by
    funext v
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact adjacent_iff x u v
  rw [h]

theorem good_iff (d : ℕ) (x : CritFPTAS.FPTASInput) :
    good d (data x) = true ↔
    (∀ u : Fin x.n, ((List.finRange x.n).filter (fun v => decide (x.graph.Adj u v))).length ≤ d + 1)
      ∧ 1 ≤ x.m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h u
    simpa only [row_eq, List.length_map] using h u.val u.isLt
  · intro h i hi
    let u : Fin x.n := ⟨i,hi⟩
    change (row (data x) u.val).length ≤ _
    rw [row_eq,List.length_map]
    exact h u

theorem rowPoly :
    ComputableInPolyTime (fun z : Data × ℕ => row z.1 z.2)
      (encProd encData encUnary) (encList encUnary) := by
  have hi := ComputableInPolyTime.fst encData encUnary
  have hv := ComputableInPolyTime.fst (encProd encData encUnary) encUnary
  have hu := (ComputableInPolyTime.snd encData encUnary).comp hv
  have hw := ComputableInPolyTime.snd (encProd encData encUnary) encUnary
  have he := hi.snd'.fst'.comp hv
  have h₁ := unary_to_binary.comp hu
  have h₂ := unary_to_binary.comp hw
  exact filterWithInput (test := fun z : Data × ℕ => adjacent z.1 z.2)
    (unary_range' hi.fst') (bool_and' (decide_ne hu hw)
      (bool_or' (decide_mem he (h₁.prod h₂)) (decide_mem he (h₂.prod h₁))))

theorem rowsPoly :
    ComputableInPolyTime rows encData (encList (encList encUnary)) :=
  mapWithInput (f := row) (unary_range' (ComputableInPolyTime.fst encUnary
    (encProd (encList encEdge) encUnary))) rowPoly

theorem goodPoly (d : ℕ) : ComputableInPolyTime (good d) encData encBool := by
  have hx : ComputableInPolyTime (fun x : Data => x) encData encData := ComputableInPolyTime.id'
  have htest := unary_le' (length_list' rowPoly) (const (d+1))
  exact bool_and' (unary_le' (const 1) hx.snd'.snd')
    (allWithInput (test := fun x v => decide ((row x v).length ≤ d + 1))
      (unary_range' hx.fst') htest)

#print axioms good_iff
#print axioms rowsPoly
#print axioms goodPoly
end FPTASBoth.HardInput

