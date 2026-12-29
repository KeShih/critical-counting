import CritFPTAS.CA1V2_P16K3_ReqRoleDimensions
import CritFPTAS.CA1V2_P16K3_ReqArmSelect

/-! Keep the actual D part at the selected scalar root. The representative
of every other role may still be chosen independently. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m k : ℕ}

structure ReadyRoot (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (P : ReqSeries.Rates) (f : Atom d x.t → Part d x.t)
    (u : Fin (k+1) → Atom d x.t) (I : Part d x.t) (q : D4.Inc d) (B : ℕ) : Prop where
  row : (u 0).row = some (clip q)
  header : (u 0).hdr.isSome
  positive : 1 ≤ I.recd.base.kDeg
  change : q.1.term = .z4
  demand : D4.demand q.1
  window : q.1.suppWin.card ≤ B + 2 * q.1.rho
  actual : let F := Function.update f (u 0) I;
           ∀ i, ∃ c ∈ D8.placements L p x w, F (u i) ∈ c ∧
             (F (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ ReqRole.atoms (canonPart L p (F (u i)))
  sizes : let F := Function.update f (u 0) I;
          ∀ i, (u i).span ≤ P.K * (F (u i)).recd.base.kDeg + (F (u i)).recd.base.lCont ∧
            ((F (u i)).recd.base.pad L.block.toV1).card ≤ ReqSeries.pad P
              (F (u i)).recd.base.kDeg (F (u i)).recd.base.lCont (F (u i)).recd.base.Gst

open altAgyR2
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
local notation "L₀" => (plan hd Q ε h)

theorem PlacedRoot.prepare {γ : CanonComp d x.t} {b : Pick d x.t}
    (hr : 1 ≤ p.R) (hz : PlacedRoot hd Q ε h p x w η a v α G γ b)
    (hj : b.stop = none) (hdm : D4.demand b.row.1)
    (P : ReqSeries.Rates) (hK : P.K = ReqWord.width hd ε)
    (hg : P.g₀ = D0.gap d (D0.small hd ε)) (f : Atom d x.t → Part d x.t)
    {u : Fin (k+1) → Atom d x.t} (h0 : u 0 = primary b.owner)
    (hf : ∀ i, i ≠ 0 → ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ ReqRole.atoms (canonPart L₀ p (f (u i)))) :
    ReadyRoot L₀ p x w P f u b.home b.row (CgZ4 hd ε) := by
  let F := Function.update f (u 0) b.home
  obtain ⟨c,hc,hplaced⟩ := hz.placed
  have hi : b.home ∈ c := hplaced _ hz.mem
  have ha : canonPart L₀ p b.home = b.owner := hz.canon _ hz.mem
  have hn : b.home.recd.base.tkind ≠ .wall := by
    rw [show b.home.recd.base.tkind = .D from hz.kind _ hz.mem]
    intro he
    contradiction
  have hrow := (single_role L₀ p (hz.terminal hj).1).2
  rw [ha,← h0] at hrow
  obtain ⟨_,_,hcopy⟩ := ReqWord.copy_of_actual hd Q hr (P16K.P1.g_two hd Q ε h) hc hi hn
  have hF (i) : ∃ c ∈ D8.placements L₀ p x w, F (u i) ∈ c ∧
      (F (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ ReqRole.atoms (canonPart L₀ p (F (u i))) := by
    by_cases he : u i = u 0
    · rw [he,show F (u 0) = b.home from Function.update_self _ _ _]
      exact ⟨c,hc,hi,hn,by rw [ha,h0]; exact primary_mem _⟩
    · rw [show F (u i) = f (u i) from Function.update_of_ne he _ _]
      exact hf i (fun hi => he (congrArg u hi))
  exact ⟨hrow,by rw [h0]; rfl,(hcopy.profile hd Q ε h p x hr).1,hz.change,hdm,
    selected_window hd Q ε h p x w η a v α G hz hj hdm,hF,
    Fibre.dimensions hd Q ε h p x w hr P hK hg F u hF⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
