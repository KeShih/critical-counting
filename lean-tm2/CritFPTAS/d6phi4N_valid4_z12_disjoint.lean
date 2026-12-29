import CritFPTAS.d6phi4Defs

/-!
# Node proof `valid4_z12_disjoint` (d6phi4; frozen statement in `d6phi4Nodes`)

Proves the frozen node verbatim as `CritFPTAS.SC.Phi.N4.valid4_z12_disjoint`; imports the sorry-free
`d6phi4Defs` only.  Port of the root node proof `d6phi2N_valid_z12_disjoint`: every record of
`R ∪ D` lies in `univ4 K Gn t` (so `first ≤ last`); padded spans of `R ∪ D` are pairwise disjoint and
`R ∩ D = ∅` (`pvalid4_pads`); a common code of two distinct records has issuers at path positions
`i ∈ pad I`, `j ∈ pad J`, `i, j ≤ t` (`Z12CodeAt4`), with the same path vertex, so `i = j`
(`PathSimple`), contradicting padded-disjointness.  Unlike v2, no bound `pad ⊆ [0, t]` is needed (v4
wall pads overhang `t`): the coding itself places issuers on the path.
-/

namespace CritFPTAS.SC.Phi.N4

open Finset

/-- **Node D6-UNIV-CODE v4** (frozen statement, verbatim; **proved**). -/
theorem valid4_z12_disjoint {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn4 K P X Gn Vl).pieceSet4 K tt) (hD : D ⊆ (mkIn4 K P X Gn Vl).nameSet4 K tt)
    (hv : PValidR4 K id id ((mkIn4 K P X Gn Vl).toIn2.filt p η) ((mkIn4 K P X Gn Vl).perm p) R D)
    (hsimp : Vals2.PathSimple P p.1) (hcode : Z12CodeAt4 K P X Vl p (univ4 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X (Vl.rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p) := by
  classical
  have hU : ∀ I ∈ R ∪ D, I ∈ univ4 K Gn t := by
    intro I hI
    have hp : I ∈ (mkIn4 K P X Gn Vl).pieceSet4 K tt := by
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

end CritFPTAS.SC.Phi.N4
