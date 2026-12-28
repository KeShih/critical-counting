import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b22_stretch_invar` (`SCPlaceN_b22_stretch_invar`)

Proves `SCPlace.N.b22_stretch_invar` verbatim (`placement.md:59`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

/-- Preceding-stretch stopped scalar uses its internal gap, independent of external marks (`placement.md:59`). -/
theorem b22_stretch_invar_proof {R : Type*} [CommRing R] (pos hor gInt : ℕ)
    (origSuppSelf marksSelf Mext : Finset ℕ) (Kf : ℕ → R) (Kinf : R)
    (hg1 : 1 ≤ gInt) (hgn : gInt ≤ hor) (hmem : pos + gInt ∈ marksSelf)
    (hsub : Icc (pos + 1) (pos + gInt - 1) ⊆ origSuppSelf)
    (hdisSelf : Disjoint (Icc (pos + 1) (pos + gInt - 1)) marksSelf)
    (hdisExt : Disjoint origSuppSelf Mext) :
    firstGap pos hor (marksSelf ∪ Mext) = gInt ∧
    kAtFirstMark pos hor (marksSelf ∪ Mext) Kf Kinf = Kf gInt := by
  set S := (Icc 1 hor).filter fun g => pos + g ∈ marksSelf ∪ Mext
  have hgS : gInt ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgn⟩, mem_union_left _ hmem⟩
  have hne : S.Nonempty := ⟨gInt, hgS⟩
  have hfg : firstGap pos hor (marksSelf ∪ Mext) = gInt := by
    unfold firstGap
    rw [dif_pos hne]
    apply le_antisymm
    · exact Finset.min'_le S gInt hgS
    · refine Finset.le_min' S hne gInt fun g hg => ?_
      have hgI := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
      have hgM := (Finset.mem_filter.mp hg).2
      by_contra hlt
      have hglt : g < gInt := Nat.lt_of_not_ge hlt
      have hposI : pos + g ∈ Icc (pos + 1) (pos + gInt - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases mem_union.mp hgM with hm | hm
      · exact Finset.disjoint_left.mp hdisSelf hposI hm
      · exact Finset.disjoint_left.mp hdisExt (hsub hposI) hm
  refine ⟨hfg, ?_⟩
  unfold kAtFirstMark
  rw [hfg, if_pos hgn]

end CritFPTAS.SCPlace.N
