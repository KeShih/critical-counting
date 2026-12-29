import CritFPTAS.CA1V2_P16K3_ArrowLabel
import CritFPTAS.CA1V2_P16K3_MatUSum
import CritFPTAS.CA1V2_P16K3_MatCount

/-! Each receiver stores at most two incoming positions, one for the preceding
vertex and one for the return from the final vertex. A forecast keeps its term
in the wire label, so all its terms share one profile. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

inductive Port
| none
| main (p : ℕ)
| test (p : ℕ)
| shift (b : ℕ)
deriving DecidableEq

def Port.Valid (G m : ℕ) : Port → Prop
| .none => True
| .main p | .test p => p ≤ m
| .shift b => b ≤ G

def Port.depth : Port → ℕ
| .main p | .test p => p
| _ => 0

structure Mode where
  k : ℕ
  l : ℕ
  G : ℕ
  R : ℕ
  T : ℕ
  a : ℕ
  ch : RowCh
  alt : Option (ℕ × Bool)
  term : CTerm
  first : Port
  last : Port
deriving DecidableEq

def Mode.m (b : Mode) := b.R + b.T - b.a
def Mode.altIndex (b : Mode) := (b.alt.map Prod.fst).getD 0
def Mode.code (b : Mode) := (b.k-1,b.l,b.G,b.m,b.altIndex,MatJoint.uDepth b.term)

structure Mode.Valid (b : Mode) : Prop where
  pos : 1 ≤ b.k
  chan : b.ch ≠ .stop
  left : b.a ≤ b.R
  right : b.a ≤ b.T
  terms : b.term = .static ∨ b.term = .u2lo ∨ ∃ n, b.term = .u2hi n
  fst : b.first.Valid b.G b.m
  snd : b.last.Valid b.G b.m

variable {d t n : ℕ}

def Mode.incoming (b : Mode) (i : Fin (n+1)) : Port :=
  if i = Fin.last n then b.last else b.first

def Mode.sendLen (b : Mode) := if b.ch = .mat then b.T - 1 else b.R
def Mode.outLen (b : Mode) := if b.ch = .mat then b.R else 0

def Port.Legal (b : Mode) : Port → Prop
| .none => False
| .main p => p ≤ b.R
| .test p => b.ch = .mat ∧ p ≤ b.T - 1
| .shift j => j ≤ b.G

structure Matches (b : Mode) (u : CanonPart d t) (l : WireLabel d t) : Prop where
  labels : Labels u l
  degree : u.core.recd.base.kDeg = b.k
  cont : u.core.recd.base.lCont = b.l
  gap : u.core.recd.base.Gst = b.G
  chan : l.2.2.1.ch = b.ch
  alt : l.2.2.1.alt = b.alt
  term : b.ch ≠ .fore → l.2.2.1.term = b.term
  main : (D4.mainLeg l.2.2.1).length - 1 = b.R
  test : (D4.testLeg l.2.2.1).length - 1 = b.T
  common : MatJoint.common l.2.2.1 = b.a

variable (x : Instc d) (w : Word d x.t)

def sendArm (l : WireLabel d x.t) :=
  if l.2.2.1.ch = .mat then (MatJoint.arm x false l.2.2).dropLast
  else MatJoint.arm x true l.2.2

def Port.arm (l : WireLabel d x.t) (z : Port) :=
  if l.2.2.1.ch = .fore then [bareVtx x.P w l.1.val]
  else (MatJoint.arm x (match z with | .test _ => false | _ => true) l.2.2).take (z.depth+1)

def Port.Contact (D j : ℕ) (A : List x.V) (l : WireLabel d x.t) (z : Port) : Prop :=
  match z with
  | .shift b => b ≤ l.1.val ∧ SC.Hrel.G3Sh (P2cx.backbone x w) D j (l.1.val-b) A
  | _ => SC.Hrel.RelUn (P2cx.backbone x w) D j A l.1.val (z.arm x w l)

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
