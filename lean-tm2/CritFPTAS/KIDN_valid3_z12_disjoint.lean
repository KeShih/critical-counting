import CritFPTAS.KIDDefs

/-!
# Node proof `valid3_z12_disjoint` (`KIDN_valid3_z12_disjoint`)

Proves `KIDNodes.valid3_z12_disjoint` verbatim (`shortening.md:145`, `d6phi2Final.lean:77`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

private lemma pad_nonempty_kid {d : ℕ} {K : PhiConst2} {tt : ℕ} {I : IRec2 d} (h : WF2 K tt I) :
    (I.base.pad K.toV1).Nonempty := by
  obtain ⟨-, -, hfl, -⟩ := h
  refine ⟨I.base.first - ell0, ?_⟩
  unfold IRec.pad padIv
  simp only [mem_Icc]
  omega

private lemma pad_le_kid {d : ℕ} {K : PhiConst2} {t : ℕ} {I : IRec2 d} (h : WF2 K t I) {i : ℕ}
    (hi : i ∈ I.base.pad K.toV1) : i ≤ t := by
  obtain ⟨-, -, -, -, -, -, -, hsupp, -⟩ := h
  have hs : i ∈ I.base.supp K.toV1 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have := Finset.mem_range.mp (hsupp hs)
  omega

private lemma issuer_disjoint_bare {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hsimp : BarePathSimple P w)
    {K : PhiConst2} {I J : IRec2 d} (hI : WF2 K t I) (hJ : WF2 K t J)
    (hd : Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1)) {v : V}
    (h1 : ∃ i ∈ I.base.pad K.toV1, v = bareVtx P w i)
    (h2 : ∃ j ∈ J.base.pad K.toV1, v = bareVtx P w j) : False := by
  obtain ⟨i, hi, hvi⟩ := h1
  obtain ⟨j, hj, hvj⟩ := h2
  have hij : i = j := hsimp i j (pad_le_kid hI hi) (pad_le_kid hJ hj) (hvi.symm.trans hvj)
  subst hij
  exact Finset.disjoint_left.mp hd hi hj

/-- Valid v3 placements on a simple bare path have disjoint (Z12) reads and labels (`shortening.md:145`, `d6phi2Final.lean:82`). -/
theorem valid3_z12_disjoint_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (_hK : K.Ok) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) {R D : Finset (IRec2 d)}
    (hR : R ⊆ (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t)
    (hD : D ⊆ (mkIn3Pi K P X Gn Vl Pi).toIn2.nameSet K t)
    (hv : PValidR3 K id id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D)
    (hsimp : BarePathSimple P p.1)
    (hcode : Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) p (univ2 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        ((Vl.toVals2 P.G).emCode p) := by
  classical
  obtain ⟨hV3, hDpair, hDforb⟩ := hv
  have hV := hV3.toV2
  have hU : ∀ I ∈ R ∪ D, I ∈ univ2 K Gn t := by
    intro I hI
    have hp : I ∈ (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t := by
      rcases Finset.mem_union.mp hI with h | h
      · exact hR h
      · have := hD h
        unfold PhiIn2.nameSet at this
        exact (Finset.mem_filter.mp this).1
    unfold PhiIn2.pieceSet at hp
    exact (Finset.mem_filter.mp hp).1
  have hWF : ∀ I ∈ R ∪ D, WF2 K t I := fun I hI => (mem_univ2 (hU I hI)).2
  have hRD : ∀ I ∈ R, ∀ J ∈ D, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
    intro I hI J hJ
    have h := hDforb J hJ
    have : ¬ ForbidsR K.toV1 I.base J.base := fun hf => h (Or.inr ⟨I, hI, hf⟩)
    unfold ForbidsR at this
    exact (not_not.mp (not_or.mp this).1).symm
  have hpads : ∀ I ∈ R ∪ D, ∀ J ∈ R ∪ D, I ≠ J →
      Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
    intro I hI J hJ hIJ
    rcases Finset.mem_union.mp hI with hI | hI <;> rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact hV.1 I hI J hJ hIJ
    · exact hRD I hI J hJ
    · exact (hRD J hJ I hI).symm
    · exact hDpair hI hJ hIJ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro I hIR hID
    have hd := hRD I hIR I hID
    obtain ⟨x, hx⟩ := pad_nonempty_kid (hWF I (Finset.mem_union_left _ hIR))
    exact Finset.disjoint_left.mp hd hx hx
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro a haI haJ
    have haI' : a.1 ∈ (Vl.toVals2 P.G).rdCode p I := by
      unfold Vals2.readsA at haI; exact (Finset.mem_filter.mp haI).2
    have haJ' : a.1 ∈ (Vl.toVals2 P.G).rdCode p J := by
      unfold Vals2.readsA at haJ; exact (Finset.mem_filter.mp haJ).2
    exact issuer_disjoint_bare P p.1 hsimp (hWF I hI) (hWF J hJ) (hpads I hI J hJ hIJ)
      ((hcode I (hU I hI)).2.1 a.1 haI') ((hcode J (hU J hJ)).2.1 a.1 haJ')
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro j hjI hjJ
    exact issuer_disjoint_bare P p.1 hsimp (hWF I hI) (hWF J hJ) (hpads I hI J hJ hIJ)
      ((hcode I (hU I hI)).2.2 j hjI) ((hcode J (hU J hJ)).2.2 j hjJ)

end CritFPTAS.SC.KID
