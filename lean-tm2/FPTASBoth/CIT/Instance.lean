import FPTASBoth.CIT.Gamma
import FPTASBoth.CIT.ParamsNorm

/-! The graph, index and key are ordinary finite data. Table access is
only needed for keys in the actual support enumeration. -/
open Turing.MultiTapeTM CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT

structure Call (d : ℕ) where
  n : ℕ
  P : DirectedProblem (Fin n) d
  T : PublicTable (Fin n) d
  S : KEnum.SuppEnum T
  h : ℕ
  η : ℚ

namespace Call
variable {E A : Type} {d : ℕ}

def keys (y : Call d) (j : ℕ) := citKs y.P y.S j
def answer (p : Prec) (y : Call d) := Store.obj (citN p (Fin y.n) y.P y.T y.S y.h y.η)

abbrev Layer (y : E → Call d) := {z : E × ℕ // z.2 < (y z.1).h}
abbrev Entry (y : E → Call d) := Σ z : Layer y, {a // a ∈ (y z.1.1).keys z.1.2}

def atLayer (σ : E → A) (y : E → Call d) (z : Layer y) := (σ z.1.1,z.1.2)
def atEntry (σ : E → A) (y : E → Call d) (w : Entry y) :=
  (atLayer σ y w.1,Keys.packKey w.2.1)

structure Programs (e : A ↪ List Bool) (σ : E → A) (y : E → Call d) : Prop where
  graph : Realize e σ Problem.encRaw (fun x => Problem.pack (y x).P)
  horizon : Realize e σ encUnary (fun x => (y x).h)
  magnitude : Realize e σ encUnary (fun x => Xb (y x).n (y x).h (y x).η)
  support : Realize (encProd e encUnary) (atLayer σ y) (encList Keys.encKey)
    (fun z => ((y z.1.1).keys z.1.2).map Keys.packKey)
  law : Realize (encProd (encProd e encUnary) Keys.encKey) (atEntry σ y) encRat
    (fun w => lawProd (y w.1.1.1).T w.1.1.2 w.2.1)

end Call
end FPTASBoth.HardInput.CIT
