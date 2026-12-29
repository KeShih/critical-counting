import FPTASBoth.CIT.CenterData
import FPTASBoth.CIT.PoolData

/-! One centre pool. The Gram operator can depend on the full input.
The matrix and the final scan use the same index order as the engine pools. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT

variable {n d : ℕ}

namespace CenterPool

def total (l : List Center) : ℚ := (l.map fun a => a.2.2.2).sum

def read (l : List Center) (i : ℕ) : Center := l.getD i (none,[],[],0)

def prepare (g : Center → Center → ℚ) (l : List Center) : Greedy.Input :=
  (l.length, (List.range l.length).map (fun i => (read l i).2.2.2 / total l),
    (List.range l.length).map fun i =>
      (List.range l.length).map fun j => g (read l i) (read l j))

def emit (M : ℕ) (l : List Center) (idx : List ℕ) (i : ℕ) : Center :=
  let a := read l i
  (a.1,a.2.1,a.2.2.1,(idx.count i : ℚ) * total l / M)

def collect (M : ℕ) (l : List Center) (idx : List ℕ) : List Center :=
  ((List.range l.length).filter fun i => decide (i ∈ idx)).map (emit M l idx)

theorem read_eq (l : List (HRec (Fin n) d)) (a : HRec (Fin n) d) (i : Fin l.length) :
    read (l.map center) i.val = center (l.getD i.val a) := by
  simp [read,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]

theorem total_eq (l : List (HRec (Fin n) d)) :
    total (l.map center) = (l.map HRec.m).sum := by
  rw [total,List.map_map] <;> rfl

theorem prepare_eq {g : Center → Center → ℚ} {G : HRec (Fin n) d → HRec (Fin n) d → ℚ}
    (hg : ∀ a b, g (center a) (center b) = G a b)
    (l : List (HRec (Fin n) d)) (a : HRec (Fin n) d) :
    prepare g (l.map center) =
      Greedy.input (fun i : Fin l.length => (l.getD i.val a).m / (l.map HRec.m).sum)
        (Pool.lookup fun i j => G (l.getD i.val a) (l.getD j.val a)) := by
  simp only [prepare,List.length_map,total_eq,Greedy.range_ofFn,read_eq l a,hg,
    Pool.lookup_eq,Greedy.input,Greedy.vector,Greedy.matrix] <;> rfl

theorem collect_eq (M : ℕ) (l : List (HRec (Fin n) d)) (a : HRec (Fin n) d)
    (idx : List (Fin l.length)) :
    collect M (l.map center) (idx.map Fin.val) =
      (((List.finRange l.length).filter fun i => decide (i ∈ idx)).map fun i =>
        let b := l.getD i.val a
        (⟨b.u,b.E,b.D,(idx.count i : ℚ) * (l.map HRec.m).sum / M⟩ : HRec (Fin n) d)).map
          center := by
  rw [collect,List.length_map,Pool.keep_eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,emit,read_eq l a,total_eq,
    List.count_map_of_injective idx Fin.val Fin.val_injective] <;> rfl

end CenterPool

def centerPool (g : Center → Center → ℚ) (M : ℕ) (l : List Center) : List Center :=
  CenterPool.collect M l (Greedy.solve (CenterPool.prepare g l) M)

theorem centerPool_eq {g : Center → Center → ℚ} {G : HRec (Fin n) d → HRec (Fin n) d → ℚ}
    (hg : ∀ a b, g (center a) (center b) = G a b)
    (M : ℕ) (l : List (HRec (Fin n) d)) :
    centerPool g M (l.map center) = (hPool G M l).map center := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [centerPool,CenterPool.prepare_eq (g := g) (G := G) hg (a :: l) a,Greedy.solve_eq]
    exact CenterPool.collect_eq M (a :: l) a _

variable {X : Type} {e : X ↪ List Bool} {g : X → Center → Center → ℚ}
    {l : X → List Center} {M i : X → ℕ} {idx : X → List ℕ}

namespace CenterPool

theorem read_poly (hl : ComputableInPolyTime l e (encList encCenter))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => read (l x) (i x)) e encCenter :=
  listGetDWithInput hl hi (none,[],[],0)

theorem total_poly (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => total (l x)) e encRat :=
  rat_sum.comp (mapWithInput (f := fun _ (a : Center) => a.2.2.2) hl
    (ComputableInPolyTime.snd e encCenter).snd'.snd'.snd')

theorem prepare_poly (hg : ComputableInPolyTime
    (fun z : X × Center × Center => g z.1 z.2.1 z.2.2)
    (encProd e (encProd encCenter encCenter)) encRat)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => prepare (g x) (l x)) e Greedy.encInput := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hn := length_list' hl
  have ha := read_poly (hl.comp hx) hi
  have hw := listTabulate (g := fun x j => (read (l x) j).2.2.2 / total (l x)) hn
    (rat_div' ha.snd'.snd'.snd' ((total_poly hl).comp hx))
  have hp := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hb := read_poly ((hl.comp hx).comp hp) hj
  have hk := hg.comp ((hx.comp hp).prod ((ha.comp hp).prod hb))
  have hrow := listTabulate (g := fun (p : X × ℕ) j =>
    g p.1 (read (l p.1) p.2) (read (l p.1) j)) (hn.comp hx) hk
  exact hn.prod (hw.prod (listTabulate (g := fun x j =>
    (List.range (l x).length).map fun k =>
      g x (read (l x) j) (read (l x) k)) hn hrow))

theorem emit_poly (hM : ComputableInPolyTime M e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter))
    (hidx : ComputableInPolyTime idx e (encList encUnary))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => emit (M x) (l x) (idx x) (i x)) e encCenter := by
  have ha := read_poly hl hi
  have hc := rat_natCast.comp (unary_to_binary.comp (countWithInput hidx hi))
  have hd := rat_natCast.comp (unary_to_binary.comp hM)
  exact ha.fst'.prod (ha.snd'.fst'.prod (ha.snd'.snd'.fst'.prod
    (rat_div' (rat_mul' hc (total_poly hl)) hd)))

theorem collect_poly (hM : ComputableInPolyTime M e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter))
    (hidx : ComputableInPolyTime idx e (encList encUnary)) :
    ComputableInPolyTime (fun x => collect (M x) (l x) (idx x)) e
      (encList encCenter) := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hscan := filterWithInput (test := fun x j => decide (j ∈ idx x))
    (unary_range' (length_list' hl)) (decide_mem (hidx.comp hx) hi)
  exact mapWithInput (f := fun x => emit (M x) (l x) (idx x)) hscan
    (emit_poly (hM.comp hx) (hl.comp hx) (hidx.comp hx) hi)
end CenterPool

theorem centerPool_poly (hg : ComputableInPolyTime
    (fun z : X × Center × Center => g z.1 z.2.1 z.2.2)
    (encProd e (encProd encCenter encCenter)) encRat)
    (hM : ComputableInPolyTime M e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => centerPool (g x) (M x) (l x)) e (encList encCenter) :=
  CenterPool.collect_poly hM hl
    (Greedy.solvePoly.comp ((CenterPool.prepare_poly (g := g) hg hl).prod hM))

#print axioms centerPool_eq
#print axioms centerPool_poly
end FPTASBoth.HardInput.CIT
