import CritFPTAS.CA1V2_P16K3_ArrowSpineBlock
import CritFPTAS.CA1V2_P16K3_ArrowProjection
import CritFPTAS.CA1V2_P16K3_ArrowReceiver

/-! Coordinates of a projected spine retain the address of the next label. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
  (mark : CanonPart d x.t → Prop) (r : Fin (k+1))
  {β : Type*} [DecidableEq β] (label : (Fin (k+1) → CanonPart d x.t) → β)
  (piv : β → Fin (k+1) → ℕ)

local notation "T₀" => (menu D mark (Spine G) k r)

theorem slot_address
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hpiv : ∀ u ∈ T₀, ∀ i, (node (u i)).1 = piv (label u) i)
    {b : β} {i : Fin (k+1)} {v : CanonPart d x.t}
    (hv : v ∈ slot T₀ label b i) :
    v ∈ D ∧ (node v).1 = piv b i ∧
    (∃ y ∈ slot T₀ label b (ArrowForest.step r i),
      Parent v y ∧ (node y).1 = piv b (ArrowForest.step r i) ∧
        ∃ B ∈ G, v ∈ B ∧ y ∈ B) ∧
    ∀ q, Terminal v.core.recd q →
      let j := if q.1.ch = .fore then none else some (piv b (ArrowForest.step r i))
      q.1.tgt = j ∧ q.2.rcv = j.map (fun a => a * (d+5)) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨hut,hb⟩ := mem_filter.mp hu
  have hsp : Spine G k r u := (mem_filter.mp hut).2.2.2
  have hpos (j : Fin (k+1)) : (node (u j)).1 = piv b j := by rw [hpiv u hut j,hb]
  obtain ⟨B,hB,hm⟩ := hsp.block
  obtain ⟨c,hc,ho,hcB,-⟩ := hG B hB
  refine ⟨Fintype.mem_piFinset.mp (mem_filter.mp hut).1 i,hpos i,
    ⟨u (ArrowForest.step r i),mem_image.mpr ⟨u,hu,rfl⟩,hsp.edge i,hpos _,B,hB,hm i,hm _⟩,?_⟩
  intro q hq
  rw [← hpos]
  exact hc.address ho (hcB.1 (hm i)) (hsp.edge i) hq

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
