import CritFPTAS.CA1V2_P16K3_ReqWordCut
import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P16K3_ReqSeries

/-! The indices used by a non-wall role have the width of its actual
representative. These are the input bounds for recording the two ports. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

theorem dimensions (hr : 1 ≤ p.R) (P : ReqSeries.Rates)
    (hK : P.K = ReqWord.width hd ε) (hg : P.g₀ = D0.gap d (D0.small hd ε))
    (f : Atom d x.t → Part d x.t) (u : Fin (k+1) → Atom d x.t)
    (hf : ∀ i, ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ atoms (canonPart L₀ p (f (u i)))) :
    ∀ i, (u i).span ≤ P.K * (f (u i)).recd.base.kDeg + (f (u i)).recd.base.lCont ∧
      ((f (u i)).recd.base.pad (L₀).block.toV1).card ≤ ReqSeries.pad P
        (f (u i)).recd.base.kDeg (f (u i)).recd.base.lCont (f (u i)).recd.base.Gst := by
  intro i
  obtain ⟨c,hc,hi,hn,ha⟩ := hf i
  obtain ⟨_,_,hcopy⟩ := ReqWord.copy_of_actual hd Q hr (P16K.P1.g_two hd Q ε h) hc hi hn
  have he : (u i).span = (f (u i)).recd.base.term.span := by
    generalize f (u i) = I at ha ⊢
    rcases mem_atoms.mp ha with hz|⟨q,_,hz⟩
    · exact congrArg Atom.span hz
    · exact congrArg Atom.span hz.symm
  rw [he,hK]
  refine ⟨(hcopy.span hd Q ε h p x hr).2,?_⟩
  rw [ReqSeries.pad,hK,hg,Nat.add_assoc _ _ 1]
  exact hcopy.pad hd Q ε h p x hr

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
