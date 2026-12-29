import DegreeFree.Machine.Gram
import FPTASBoth.Ising.DP.Compress

/-! Instantiate the existing greedy machine on signed edge slots. The
fresh weights are all 1/M, independently of the input weights. -/
open CriticalCounting.Threshold.Spin
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table
namespace FPTASBoth.Ising.Uniform

abbrev Selection := (Mix Port × Greedy.Mat) × ℕ
abbrev encSelection := encProd (encProd encMix Greedy.encMat) encUnary

def selectRows (u : Mix Port) (K : Greedy.Mat) (M : ℕ) : Mix Port :=
  let chosen := Greedy.solve (u.length,u.map Prod.fst,K) M
  chosen.map fun i => ((M : ℚ)⁻¹,(u.getD i (0,[])).2)

theorem selectRows_poly :
    ComputableInPolyTime (fun x : Selection => selectRows x.1.1 x.1.2 x.2) encSelection encMix := by
  have hx : ComputableInPolyTime (fun x : Selection => x) encSelection encSelection :=
    ComputableInPolyTime.id'
  have hm := hx.fst'.fst'
  have hw := mapWithInput (f := fun _ (p : Term) => p.1) hm
    (ComputableInPolyTime.snd encSelection encTerm).fst'
  have hi := Greedy.solvePoly.comp
    (((length_list' hm).prod (hw.prod hx.fst'.snd')).prod hx.snd')
  have hM := rat_inv.comp (rat_natCast.comp (unary_to_binary.comp hx.snd'))
  have h := ComputableInPolyTime.fst encSelection encUnary
  have hj := ComputableInPolyTime.snd encSelection encUnary
  exact mapWithInput
    (f := fun x i => ((x.2 : ℚ)⁻¹,(x.1.1.getD i (0,[])).2)) hi
    ((hM.comp h).prod (listGetDWithInput (hm.comp h) hj (0,[])).snd')

theorem selectRows_eq {m : ℕ} (G : Gram (Slot (Fin m))) (M : ℕ)
    (u : Mix (Slot (Fin m))) :
    selectRows (packMix u) (u.map fun p => u.map fun q => G p.2 q.2) M =
      packMix (shrink G M u) := by
  let K := u.map fun p => u.map fun q => G p.2 q.2
  have hw : wOf (s := u.length) (u.map Prod.fst) = fun i => u[i].1 := funext (wOf_map_fst u)
  have hk : KOf (s := u.length) K =
      fun i j => G u[i].2 u[j].2 := by
    funext i j
    exact gramTable_entry u (fun p q => G p.2 q.2) i j
  have hw' : (packMix u).map Prod.fst = u.map Prod.fst := by
    rw [packMix, List.map_map]
    rfl
  have hl : (packMix u).length = u.length := by simp only [packMix, List.length_map]
  have hs : Greedy.solve (u.length,u.map Prod.fst,K) M =
      (herd M (fun i : Fin u.length => u[i].1)
        (fun i j => G u[i].2 u[j].2)).map Fin.val := by
    rw [Greedy.ising_eq,herdM_val,hw,hk]
  change selectRows (packMix u) K M = _
  rw [selectRows,hl,hw',hs,shrink]
  simp only [packMix,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD]


namespace Engine
variable (E : Engine)

def reduce (x : Input) (e h : ℕ) (k : Addr) (m : Mix Port) : Mix Port :=
  selectRows m (m.map fun p => m.map fun q => E.inner x e h k p.2 q.2) (breadth x)

theorem reduce_eq (x : Input) (e : Ix x) (h : ℕ) (k : Cell x) (u : Mix (Point x)) :
    E.reduce x e.val h (addr k) (packMix u) =
      packMix (shrink (oracle x e h k) (breadth x) u) := by
  rw [reduce,← selectRows_eq]
  simp only [packMix,List.map_map,Function.comp_def,E.inner_eq]

theorem reduce_poly {A : Type} {ea : A ↪ List Bool} {x : A → Input} {e h : A → ℕ}
    {k : A → Addr} {u : A → Mix Port} (hx : ComputableInPolyTime x ea encInput)
    (he : ComputableInPolyTime e ea encUnary) (hh : ComputableInPolyTime h ea encUnary)
    (hk : ComputableInPolyTime k ea encAddr) (hu : ComputableInPolyTime u ea encMix) :
    ComputableInPolyTime
      (fun y => E.reduce (x y) (e y) (h y) (k y) (u y)) ea encMix := by
  have hp := ComputableInPolyTime.fst (encProd ea encTerm) encTerm
  have hq := ComputableInPolyTime.snd (encProd ea encTerm) encTerm
  have hm := DP.grid_poly (f := fun y (p q : Term) => E.inner (x y) (e y) (h y) (k y) p.2 q.2)
    hu hu (E.inner_poly (hx.comp hp.fst') (he.comp hp.fst') (hh.comp hp.fst')
      (hk.comp hp.fst') hp.snd'.snd' hq.snd')
  exact selectRows_poly.comp ((hu.prod hm).prod (breadth_poly.comp hx))

#print axioms reduce_eq
#print axioms reduce_poly
end Engine
end FPTASBoth.Ising.Uniform
