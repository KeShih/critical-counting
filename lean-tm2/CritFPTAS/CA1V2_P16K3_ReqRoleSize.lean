import CritFPTAS.CA1V2_P16K3_ReqRoleMode

/-! The receiving size only uses data stored on the role. In particular
its value is fixed before choosing any sender or incoming socket. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open AH ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open scoped Classical
set_option autoImplicit false

variable {d t : ℕ}

def receiverSize (z : Atom d t) : ℕ :=
  1 + z.span + ReqLand.stretchWidth z +
    (z.row.map (fun y => MatJoint.length y.1 + y.1.suppWin.card +
      (if y.1.ch = .fore then 0 else ReqRead.depth y.1))).getD 0

theorem receiverSize_pos (z : Atom d t) : 1 ≤ receiverSize z := by
  unfold receiverSize
  omega

theorem receiverSize_bounds {z : Atom d t} {y : D4.Inc d} (hy : z.row = some y) :
    MatJoint.length y.1 ≤ receiverSize z ∧
      z.span + ReqLand.stretchWidth z + 1 ≤ receiverSize z := by
  simp only [receiverSize,hy,Option.map_some,Option.getD_some]
  omega

theorem Mode.Shape.receiverSize_le {M : Mode} {x : Instc d} {L : Plan d}
    {w : Word d x.t} {z : Atom d x.t} {q : D4.Inc d}
    (hs : M.Shape L x w q) (P : ReqSeries.Rates) (hz : z.row = some q)
    (hp : z.span + ReqLand.stretchWidth z ≤ M.pad P) :
    receiverSize z ≤ ReqSeries.X P M.code := by
  have hw := hs.win
  have hd : (if q.1.ch = .fore then 0 else ReqRead.depth q.1) ≤ M.slotCode.2.2 := by
    split
    · exact Nat.zero_le _
    · next hf => rw [← hs.slotCode hf]; exact le_rfl
  simp only [receiverSize,hz,Option.map_some,Option.getD_some,hs.length,Mode.size_eq]
  omega

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
