import CritFPTAS.RD4LDefs
import CritFPTAS.d6phi2N_valid_z12_disjoint

/-!
# Proof of node `supp_ne` (`RD4LN_supp_ne`, sorry-free)

Source: `SCPhiPlace.lean:286`; `SCPhi2Place.lean:396`; `d6phi2N_valid_z12_disjoint.lean:31`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A1 (`SCPhiPlace.lean:286`, `SCPhi2Place.lean:396`). -/
theorem supp_ne_proof : NSuppNe K P X Gn Vl := by
  intro x
  have hxR : x.1.1 ∈ (In4 K P X Gn Vl).toIn2.pieceSet K t :=
    (Finset.mem_filter.mp (Finset.mem_product.mp x.2).1).1
  have hxU : x.1.1 ∈ univ2 K Gn t := (Finset.mem_filter.mp hxR).1
  obtain ⟨i, hi⟩ := N2.pad_nonempty (mem_univ2 hxU).2
  have hsupp : i ∈ x.1.1.base.supp K.toV1 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  exact ⟨toSite t i, Finset.mem_image.mpr ⟨i, hsupp, rfl⟩⟩

end Inst

end CritFPTAS.RD4L
