import CritFPTAS.CA1V2_P22K_TransitI
import CritFPTAS.CA1V2_P7_Init
import CritFPTAS.CA1V2_P7_Restriction
import CritFPTAS.CA1V2_P21_Source

/-! # Local replay succeeds on every part of a placement (words.md:110–116). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P3 P7.Shuffle
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The restricted replay follows the same moves as the global final layer on this block. -/
theorem success_proof : Success hd Q ε h p x := by
  intro hx v c hc I hi ρ
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨i,u⟩,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hj,hs⟩,_⟩ := (P21.Occurrence.placed_mem L₀ p x v).mp hz
  obtain ⟨bs,hbs,hL⟩ := P21.Occurrence.layout_of_split (perm_bound x v) hj hs
  have hm : I.hist ∈ u.map CA2.Part.hist := List.mem_map_of_mem hi
  rw [show u.map CA2.Part.hist = _ from hL] at hm
  obtain ⟨B,hB,he⟩ := List.mem_map.mp hm
  have ha := P21.Slice.final_mem hj
  obtain ⟨l,_,hrep,_,_⟩ := P7.local_replay Q hd L₀ p x _ (D3.draw v ρ) _ ha
  have hal := allocate hd hr hg Q ρ ha hrep hbs
  have hw := hal.covers_work hd hr hg ha hbs
  have ha' : _ ∈ P3.layer L₀ p x v (rounds L₀ p x (permanents x.P v)) := ha
  obtain ⟨_,hy,_⟩ := follows_induction hd hr hg hal.sorted hB
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hB hs hcs) ha' hw
  obtain ⟨_,hl,_⟩ := tables_of_follows Q x v L₀ p ρ hy hrep (hal.inside B hB)
  rw [← he,hl]
  rfl

#print axioms success_proof

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
