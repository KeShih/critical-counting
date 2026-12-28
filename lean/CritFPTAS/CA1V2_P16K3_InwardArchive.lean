import CritFPTAS.CA1V2_P16K3_InwardSchur
import CritFPTAS.CA1V2_P16K3_InwardProduct
import CritFPTAS.CA1V2_P16K3_InwardCanon
import CritFPTAS.CA1V2_P16K3_ArrowLoad

/-! The square load of all clean empty placements uses just their
connected canonical records. The word need not be live. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Classical P16K P16K.P3acx P16K2Skeptic.DartCX
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 4096
variable {d m : ℕ}

def archived (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) :
    Finset (Finset (CanonPart d x.t)) :=
  ((universeW L p x w).filter (fun z => Arrow.wired z.2)).image
    (fun z => Arrow.records L p z.2)

theorem Allowed.unmarked {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {z : Tag d x.t} (hz : Allowed L p x w z) : ¬ Arrow.hasMark x z.2 := by
  have hc : Clean z.2 := hz.2.2.2.2.2.2.2.2.1
  rintro ⟨e,he,h⟩
  obtain ⟨I,hI,q,hq,rfl⟩ := P7K.S4c.mem_ordered x he
  rcases h with h|h
  · exact hc (Or.inr ⟨I,hI,q,hq,h⟩)
  · exact hc (Or.inl ⟨I,hI,q,hq,h⟩)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

theorem timeSquare_le_psi (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (M : Fin (x.t+1) → ℝ) (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (hx : OK (L₀).K ε p x) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : archived L₀ p x w ⊆ G) :
    timeSquare hd Q ε h p x Arrow.wired w η a ≤
      Arrow.psi hd Q ε h x G (Arrow.major hd Q ε h p x w η M) q := by
  refine Arrow.archive_sq hd Q ε h p x w η a M G q (universeW L₀ p x w)
    (fun z => z.2) hm hq ?_ (records_inj hd Q ε h p x w hx)
    (records_nodup hd Q ε h p x w hx) ?_ ?_ ?_
  · exact fun z hz hw => hG (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hw⟩,rfl⟩)
  · exact fun z hz => ((mem_universe L₀ p x w z).mp hz).terminal
  · exact fun z hz => ((mem_universe L₀ p x w z).mp hz).unmarked
  · exact fun z hz => raw_le hd Q ε h p x w η a hx.1 ((mem_universe L₀ p x w z).mp hz)

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
