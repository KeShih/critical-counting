import CritFPTAS.RD4LDefs
import CritFPTAS.d6phi2N_valid_z12_disjoint

/-!
# Proof of node `wrec_union` (`RD4LN_wrec_union`, sorry-free)

Source: `packets.md:46`, W-D §2.3 (`SCPhi3Valid.lean:382`, `SCPhi2Place.lean:396`,
`d6phi2N_valid_z12_disjoint.lean:31`).
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A3 (L1): the record weight factorizes over support-disjoint parts (`packets.md:46`). -/
theorem wrec_union_proof : NWrecUnion K P X Gn Vl := by
  intro w ρ η R₁ R₂ hdisj
  have hd : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxU : x.1.1 ∈ univ2 K Gn t := by
      have hxR := x.2
      unfold PhiIn2.pieceSetR at hxR
      rw [Finset.mem_product, Finset.mem_filter] at hxR
      have hxP := hxR.1.1
      unfold PhiIn2.pieceSet at hxP
      exact (Finset.mem_filter.mp hxP).1
    obtain ⟨i, hi⟩ := CritFPTAS.SC.Phi.N2.pad_nonempty (mem_univ2 hxU).2
    have hsi : toSite t i ∈ (pd4 P t K X Gn Vl w ρ η).supp x :=
      Finset.mem_image_of_mem (toSite t)
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    exact Finset.disjoint_left.mp (hdisj x hx1 x hx2) hsi hsi
  exact Finset.prod_union hd

end Inst

end CritFPTAS.RD4L
