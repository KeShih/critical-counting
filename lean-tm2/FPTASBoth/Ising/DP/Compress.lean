import FPTASBoth.Ising.DP.Mixture
import FPTASBoth.GreedyBoth
import CriticalCounting.Walks.Cost.IsingBaseCompress

/-! Compression given a matrix of inner products. The same selection operation
is used by the hard-core computation. The old weights are discarded after
selection and the original signed lists are read by their selected indices. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table
namespace FPTASBoth.Ising.DP

abbrev Selection := (Mix Dart × Greedy.Mat) × ℕ
abbrev encSelection := encProd (encProd encMix Greedy.encMat) encUnary

def selectRows (u : Mix Dart) (K : Greedy.Mat) (M : ℕ) : Mix Dart :=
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

variable {n m Δ : ℕ}

theorem selectRows_eq (N : TurnNet (Fin n × Fin Δ) (D n m Δ) ℚ)
    (ds : List (D n m Δ)) (x : Fin n × Fin Δ) (b₀ : D n m Δ) (h M : ℕ)
    (u : Mix (D n m Δ)) :
    selectRows (packMix u)
      (u.map fun p => u.map fun q => gramDP N ds x b₀ h p.2 q.2) M =
      packMix (compress N ds x b₀ h M u) := by
  let K := u.map fun p => u.map fun q => gramDP N ds x b₀ h p.2 q.2
  have hw : wOf (s := u.length) (u.map Prod.fst) = fun i => u[i].1 := funext (wOf_map_fst u)
  have hk : KOf (s := u.length) K =
      fun i j => gramDP N ds x b₀ h u[i].2 u[j].2 := by
    funext i j
    exact gramTable_entry u (fun p q => gramDP N ds x b₀ h p.2 q.2) i j
  have hw' : (packMix u).map Prod.fst = u.map Prod.fst := by
    rw [packMix, List.map_map]
    rfl
  have hl : (packMix u).length = u.length := by simp only [packMix, List.length_map]
  have hs : Greedy.solve (u.length,u.map Prod.fst,K) M =
      (herd M (fun i : Fin u.length => u[i].1)
        (fun i j => gramDP N ds x b₀ h u[i].2 u[j].2)).map Fin.val := by
    rw [Greedy.ising_eq,herdM_val,hw,hk]
  change selectRows (packMix u) K M = _
  rw [selectRows,hl,hw',hs,compress]
  simp only [packMix,List.map_map,gramAt_gramTab]
  apply List.map_congr_left
  intro i _
  simp [Function.comp_def,List.getD_eq_getElem?_getD]

#print axioms selectRows_eq
#print axioms selectRows_poly
end FPTASBoth.Ising.DP
