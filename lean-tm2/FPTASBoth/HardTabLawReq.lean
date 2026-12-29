import FPTASBoth.HardTabLawPaths
import FPTASBoth.Comp.KeysRequest

/-! Ordered decoded groups. The empty word is treated separately by the
shared decoder. It is important to keep all repeated nonempty reports. -/
open Turing.MultiTapeTM
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab
namespace FPTASBoth.HardInput.TabLaw
open Problem

def words (d q : ℕ) :=
  (funsL (List.finRange (d+2)) q).map List.ofFn

def reqRows {n d : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n) (q : ℕ) :=
  (words d q).map fun w => if q = 0 then [] else decodeC P x.1 x.2 w

variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {N k B : E → ℕ} {d : ℕ}
  {P : ∀ a, DirectedProblem (Fin (N a)) d} {x : ∀ a, Context (N a)}

theorem readReqRows (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k)
    (hb : Realize e ρ encUnary B) (hbk : ∀ a, (d+2)^k a ≤ B a) :
    Realize e ρ encRows (fun a => (reqRows (P a) (x a) (k a)).map report) := by
  simpa only [reqRows,words,List.map_map,Function.comp_def,report] using
    Store.CompAlg.MixRow.EKeys.decoded_realize (n := N) (P := P) (x := x)
      hg hx hk (hb.unaryAmount.mono hbk)

#print axioms readReqRows
end FPTASBoth.HardInput.TabLaw
