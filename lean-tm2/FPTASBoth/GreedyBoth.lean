import FPTASBoth.GreedyPoly
import FPTASBoth.Realize
import CriticalCounting.Walks.Cost.HCHerd
import CriticalCounting.Walks.Cost.IsingBaseHerd

/-! The same program implements both costed versions of the greedy. The Ising
case allows lists of any shape, since the source uses default-zero reads. -/

open CriticalCounting.Walks CriticalCounting.Walks.Cost
open Turing.MultiTapeTM
namespace FPTASBoth.Greedy

theorem net_raw (n : ℕ) (v : Vec) (k : Mat) :
    net (n,v,k) = (n,matrix (s := n) (cgram (wOf v) (KOf k))) := by
  have he (i j : Fin n) :
      centered (n,v,k) i.val j.val = cgram (s := n) (wOf v) (KOf k) i j := by
    simp only [centered,total_eq,cgram,wOf,KOf,at2]
  change (n,(List.range n).map fun i => (List.range n).map (centered (n,v,k) i)) = _
  simp only [range_ofFn,he,matrix,vector]

theorem ising_eq (n m : ℕ) (v : Vec) (k : Mat) :
    solve (n,v,k) m = (herdM n m v k).val.map Fin.val := by
  rw [herdM_val,solve,net_raw,herd]
  split
  · rename_i h
    exact run_eq _ h m
  · rename_i h
    simp [run,h]

theorem hard_eq {n : ℕ} (m : ℕ) (v : Fin n → ℚ) (k : Fin n → Fin n → ℚ) :
    solve (input v k) m = (hc_herdM m v k).val.map Fin.val := by
  rw [hc_herdM_val,solve_eq]

theorem ising :
    ComputableInPolyTime (fun p : Input × ℕ =>
      (herdM p.1.1 p.2 p.1.2.1 p.1.2.2).val.map Fin.val)
      (encProd encInput encUnary) encHistory :=
  solvePoly.of_enc_eq fun p => congrArg encHistory (ising_eq p.1.1 p.2 p.1.2.1 p.1.2.2).symm

theorem hard {E A : Type} {eA : A ↪ List Bool} {ρ : E → A}
    {s m : E → ℕ} {v : ∀ x, Fin (s x) → ℚ} {k : ∀ x, Fin (s x) → Fin (s x) → ℚ}
    (hs : Realize eA ρ encUnary s)
    (hv : Realize eA ρ encVec (fun x => vector (v x)))
    (hk : Realize eA ρ encMat (fun x => matrix (k x)))
    (hm : Realize eA ρ encUnary m) :
    Realize eA ρ encHistory (fun x => (hc_herdM (m x) (v x) (k x)).val.map Fin.val) := by
  obtain ⟨p,hp,he⟩ := ((hs.pair (hv.pair hk)).pair hm).post solvePoly
  exact ⟨p,hp,fun x => (he x).trans (hard_eq (m x) (v x) (k x))⟩

#print axioms hard
#print axioms ising
end FPTASBoth.Greedy
