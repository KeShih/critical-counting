import CritFPTAS.KID4Defs

/-!
# Node proof `valid4_z12_disjoint_bare` (`KID4N_valid4_z12_disjoint_bare`)

Proves `KID4Nodes.valid4_z12_disjoint_bare` verbatim (`shortening.md:145`).  Re-proof of the root
`KIDN_valid3_z12_disjoint` for v4, following D6 v4's `d6phi4N_valid4_z12_disjoint`: every record of
`R ∪ D` lies in `univ4` (so `first ≤ last`); `R ∩ D = ∅` and the padded spans of `R ∪ D` are pairwise
disjoint (`pvalid4_pads`); a common code of two distinct records has issuers `i ∈ pad I`, `j ∈ pad J`
with `i, j ≤ t` (`Z12CodeAtBare4`) at the same bare-path vertex, so `i = j` (`BarePathSimple`),
against padded-disjointness.  Unlike v3, no bound `pad ⊆ [0, t]` is used (v4 wall pads overhang `t`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

/-- Valid v4 placements on a simple bare path with the clipped coding have disjoint (Z12) reads and labels (`KIDNodes.lean:71`; `shortening.md:145`; `SCPHI4-design.md` §3.2). -/
theorem valid4_z12_disjoint_bare_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (_hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t)
    (hD : D ⊆ (mkIn4Pi K P X Gn Vl Pi).nameSet4 K t)
    (hv : PValidR4 K id id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D)
    (hsimp : BarePathSimple P p.1)
    (hcode : Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) p (univ4 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        ((Vl.toVals2 P.G).emCode p) := by
  classical
  have hU : ∀ I ∈ R ∪ D, I ∈ univ4 K Gn t := by
    intro I hI
    have hp : I ∈ (mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t := by
      rcases Finset.mem_union.mp hI with h | h
      · exact hR h
      · have := hD h
        unfold PhiIn4.nameSet4 at this
        exact (Finset.mem_filter.mp this).1
    unfold PhiIn4.pieceSet4 at hp
    exact (Finset.mem_filter.mp hp).1
  have hWF : ∀ I ∈ R ∪ D, WF4 K t I := fun I hI => (mem_univ4 (hU I hI)).2
  obtain ⟨hdisj, hpads⟩ := pvalid4_pads (fun I hI => (hWF I hI).2.2.1) hv
  have hpd : ∀ I ∈ R ∪ D, ∀ J ∈ R ∪ D, I ≠ J →
      Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := fun I hI J hJ hIJ =>
    hpads (Finset.mem_coe.mpr hI) (Finset.mem_coe.mpr hJ) hIJ
  refine ⟨hdisj, ?_, ?_⟩
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro a haI haJ
    unfold Vals2.readsA at haI haJ
    obtain ⟨i, hi, hit, hvi⟩ := (hcode I (hU I hI)).2.1 a.1 (Finset.mem_filter.mp haI).2
    obtain ⟨j, hj, hjt, hvj⟩ := (hcode J (hU J hJ)).2.1 a.1 (Finset.mem_filter.mp haJ).2
    have hij : i = j := hsimp i j hit hjt (hvi.symm.trans hvj)
    subst hij
    exact Finset.disjoint_left.mp (hpd I hI J hJ hIJ) hi hj
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro c hcI hcJ
    obtain ⟨i, hi, hit, hvi⟩ := (hcode I (hU I hI)).2.2 c hcI
    obtain ⟨j, hj, hjt, hvj⟩ := (hcode J (hU J hJ)).2.2 c hcJ
    have hij : i = j := hsimp i j hit hjt (hvi.symm.trans hvj)
    subst hij
    exact Finset.disjoint_left.mp (hpd I hI J hJ hIJ) hi hj

end CritFPTAS.SC.KID
