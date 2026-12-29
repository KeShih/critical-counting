import Batteries.Tactic.OpenPrivate
import FPTASBoth.Comp.KeysPaths
import FPTASBoth.HardLocalReport
import FPTASBoth.HardTurn
import FPTASBoth.Amounts

/-! The public-table callback uses exactly the path machine from the
effective-key enumerator. Pass its size bound at each requested depth. -/
open Turing.MultiTapeTM
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab
namespace FPTASBoth.HardInput.TabLaw
open Problem

abbrev Rows := List (List ℕ)
abbrev encRows := encList encVertices

def report {n : ℕ} (l : List (Fin n)) := l.map Fin.val

theorem report_inj {n : ℕ} : Function.Injective (report (n := n)) :=
  List.map_injective_iff.mpr Fin.val_injective

variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A} {N k B : E → ℕ} {d : ℕ}
  {P : ∀ a, DirectedProblem (Fin (N a)) d} {x : ∀ a, Context (N a)}

theorem readPaths (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k)
    (hb : Realize e ρ encUnary B) (hbk : ∀ a, (d+2)^(k a) ≤ B a) :
    Realize e ρ encRows (fun a =>
      (simplePathsC (P a) (x a).1 (x a).2 (k a)).map report) :=
  Store.CompAlg.MixRow.EKeys.simplePaths_realize (n := N) (P := P) (x := x)
    hg hx hk (hb.unaryAmount.mono hbk)

#print axioms readPaths
end FPTASBoth.HardInput.TabLaw
