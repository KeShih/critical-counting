import DegreeFree.Machine.Weight

/-! A single polynomial storage bound for a branch or a stored cell.
The association list overhead is charged separately in tabSize. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Ising.Cost

namespace FPTASBoth.Ising.Uniform

def listCap (m : ℕ) := m * (2 * (4*m + 6) + 1)
def itemCap (x : Input) := 4 * weightCap x + 7 + listCap x.2.1.length
def mixCap (x : Input) := (breadth x + breadth x) * (2 * itemCap x + 1)

theorem list_length {m : ℕ} (l : SList (Slot (Fin m))) (hl : l.length ≤ m) :
    (encSL (packList l)).length ≤ listCap m := by
  refine (length_encList_le encSigned (packList l) (b := 4*m+6) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    have hi := q.1.1.isLt
    simp only [encSigned,encPort,length_encProd,port,encUnary_apply,List.length_replicate,
      encBool_apply,List.length_cons,List.length_nil]
    omega
  · simpa only [packList,List.length_map] using hl

theorem mix_length {x : Input} {u : Measure x}
    (hu : FitsMix x u (breadth x + breadth x) (weightCap x)) :
    (encMix (packMix u)).length ≤ mixCap x := by
  refine (length_encList_le encTerm (packMix u) (b := itemCap x) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hh := list_length q.2 (hu.heads q hq)
    have ht := (sizeQ_encRat q.1).2
    have hs := hu.bits q hq
    simp only [encTerm,length_encProd,itemCap]
    omega
  · simpa only [packMix,List.length_map] using hu.rows

theorem branch_length (x : Input) (G : Gram (Point x)) (k : Cell x) (v : Layer x)
    (b : Bool) (i : ℕ) : (encMix (packMix (branch x G k v b i))).length ≤ mixCap x := by
  have h := branch_fit x G k v b i
  exact mix_length (x := x) (u := branch x G k v b i)
    ⟨h.rows.trans (Nat.le_add_right _ _),
      fun p hp => (h.bits p hp).trans (Nat.le_add_left _ _), h.heads⟩

theorem board_length (x : Input) (G : Oracle (Ix x) (block x)) (h n : ℕ) :
    (encBoard (board x ((program x).back G h n))).length ≤ tabSize x (mixCap x) := by
  apply dump_length
  exact fun k => mix_length (back_fit x G h n k)

theorem mixCap_poly : ComputableInPolyTime mixCap encInput encUnary := by
  have hm := length_list' rows_poly
  have hl := unary_mul' hm (unary_add' (unary_mul' (const 2)
    (unary_add' (unary_mul' (const 4) hm) (const 6))) (const 1))
  have hw := unary_add' (unary_mul' (const 32) (unary_add' block_poly (const 2)))
    (unary_add' breadth_poly (const 2))
  have ht := unary_add' (unary_add' (unary_mul' (const 4) hw) (const 7)) hl
  exact unary_mul' (unary_add' breadth_poly breadth_poly)
    (unary_add' (unary_mul' (const 2) ht) (const 1))

#print axioms branch_length
#print axioms board_length
#print axioms mixCap_poly
end FPTASBoth.Ising.Uniform
