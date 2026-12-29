import CritFPTAS.d6phi2Defs

/-!
# Node proof `valid_z12_disjoint` (d6phi2; frozen statement in `d6phi2Nodes`) — **PROVED** (round 1 of
the proving rounds after the statement review of 2026-12-23)

The statement was **restated** in the statement review (HIGH-2: the (Z12) codes are physical and
path-dependent; `CodeLocal` is removed).  The v0 proof (which used `CodeLocal`) is archived in
`frozen/d6phi2-v0/live-before-review/d6phi2N_valid_z12_disjoint.lean`;
its padded-span part is reused here verbatim in substance.
The frozen statement is proved verbatim as `CritFPTAS.SC.Phi.N2.valid_z12_disjoint` (alias
`valid_z12_disjoint_proof`); imports: the sorry-free `d6phi2Defs` only, never the skeleton.

Proof.  Every record of `R ∪ D` lies in the universe `univ2 K Gn t` (`pieceSet`/`nameSet` filter
`In.U = univ2 K Gn t`), so it is `WF2 K t` and its padded span lies in the path positions `[0, t]`
(`WF2` clause 8 with `IRec.supp = pad ∪ wins ∪ tgts`).  Distinct records of the placement have
disjoint padded spans ((V1) = `hV.1`, the (L2) forbiddance and padded-disjointness of `D`); padded
spans are nonempty (`pad_nonempty`), whence `Disjoint R D`.  A common physical read code `a` of two
distinct records `I ≠ J` has, by `Z12CodeAt`, issuer `X.rdIss a = pathVtx P p.1 i = pathVtx P p.1 j`
with `i ∈ pad I`, `j ∈ pad J`; `PathSimple` gives `i = j`, contradicting padded-disjointness.  Labels
are the same with `X.emIss`.
-/

namespace CritFPTAS.SC.Phi.N2

open Finset

variable {d : ℕ}

/-- Records of the universe have nonempty padded spans. -/
theorem pad_nonempty {K : PhiConst2} {tt : ℕ} {I : IRec2 d} (h : WF2 K tt I) :
    (I.base.pad K.toV1).Nonempty := by
  obtain ⟨-, -, hfl, -⟩ := h
  refine ⟨I.base.first - ell0, ?_⟩
  unfold IRec.pad padIv
  simp only [mem_Icc]
  omega

/-- The padded positions of a well-formed record at horizon `t` are path positions `≤ t`
(`WF2` clause 8, `IRec.supp = pad ∪ wins ∪ tgts`). -/
theorem pad_le {K : PhiConst2} {t : ℕ} {I : IRec2 d} (h : WF2 K t I) {i : ℕ}
    (hi : i ∈ I.base.pad K.toV1) : i ≤ t := by
  obtain ⟨-, -, -, -, -, -, -, hsupp, -⟩ := h
  have hs : i ∈ I.base.supp K.toV1 := by
    unfold IRec.supp
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have := Finset.mem_range.mp (hsupp hs)
  omega

/-- On a simple path, two records with disjoint padded spans (both well-formed at horizon `t`) cannot
share a physical issuer at padded positions. -/
theorem issuer_disjoint {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (P : DirectedProblem V d)
    (w : Word d t) (hsimp : Vals2.PathSimple P w) {K : PhiConst2} {I J : IRec2 d}
    (hI : WF2 K t I) (hJ : WF2 K t J)
    (hd : Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1)) {v : V}
    (h1 : ∃ i ∈ I.base.pad K.toV1, v = Vals2.pathVtx P w i)
    (h2 : ∃ j ∈ J.base.pad K.toV1, v = Vals2.pathVtx P w j) : False := by
  obtain ⟨i, hi, hvi⟩ := h1
  obtain ⟨j, hj, hvj⟩ := h2
  have hij : i = j := hsimp i j (pad_le hI hi) (pad_le hJ hj) (hvi.symm.trans hvj)
  subst hij
  exact Finset.disjoint_left.mp hd hi hj

variable {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **Node D6-UNIV-CODE** (proved; frozen statement `CritFPTAS.SC.Phi.valid_z12_disjoint` in
`d6phi2Nodes`, restated in the statement review, HIGH-2).  W-D §2.1 (V1): "the padded spans are
pairwise disjoint"; W-D (L2): "`D(𝔭)` is padded-disjoint; no member of `D(𝔭)` is forbidden by the
recorded part"; A6/A4 derivation B: "On a simple path a physical issuer determines its time, so a
physical index suffices". -/
theorem valid_z12_disjoint (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag)
    (obs : Word d t × (Fin t → Fin m) → Finset ℕ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X) {R D : Finset (IRec2 d)} (hR : R ⊆ (In2 K P X Gn Vl obs).pieceSet K tt)
    (hD : D ⊆ (In2 K P X Gn Vl obs).nameSet K tt)
    (hv : PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D)
    (hsimp : Vals2.PathSimple P p.1) (hcode : Vals2.Z12CodeAt K P X Vl p (univ2 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X (Vl.rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p) := by
  classical
  obtain ⟨hV, hDpair, hDforb⟩ := hv
  -- every record of the placement lies in the universe `univ2 K Gn t`
  have hU : ∀ I ∈ R ∪ D, I ∈ univ2 K Gn t := by
    intro I hI
    have hp : I ∈ (In2 K P X Gn Vl obs).pieceSet K tt := by
      rcases Finset.mem_union.mp hI with h | h
      · exact hR h
      · have := hD h
        unfold PhiIn2.nameSet at this
        exact (Finset.mem_filter.mp this).1
    unfold PhiIn2.pieceSet at hp
    exact (Finset.mem_filter.mp hp).1
  have hWF : ∀ I ∈ R ∪ D, WF2 K t I := fun I hI => (mem_univ2 (hU I hI)).2
  -- recorded and implicit records have disjoint padded spans ((L2): not forbidden)
  have hRD : ∀ I ∈ R, ∀ J ∈ D, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) := by
    intro I hI J hJ
    have h := hDforb J hJ
    have : ¬ ForbidsR K.toV1 I.base J.base := fun hf => h (Or.inr ⟨I, hI, hf⟩)
    unfold ForbidsR at this
    exact (not_not.mp (not_or.mp this).1).symm
  -- distinct records of the placement have disjoint padded spans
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
    obtain ⟨x, hx⟩ := pad_nonempty (hWF I (Finset.mem_union_left _ hIR))
    exact Finset.disjoint_left.mp hd hx hx
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro a haI haJ
    unfold Vals2.readsA at haI haJ
    have h1 := (hcode I (hU I hI)).2.1 a.1 (Finset.mem_filter.mp haI).2
    have h2 := (hcode J (hU J hJ)).2.1 a.1 (Finset.mem_filter.mp haJ).2
    exact issuer_disjoint P p.1 hsimp (hWF I hI) (hWF J hJ) (hpads I hI J hJ hIJ) h1 h2
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro j hjI hjJ
    have h1 := (hcode I (hU I hI)).2.2 j hjI
    have h2 := (hcode J (hU J hJ)).2.2 j hjJ
    exact issuer_disjoint P p.1 hsimp (hWF I hI) (hWF J hJ) (hpads I hI J hJ hIJ) h1 h2

/-- The frozen statement, verbatim (alias of `valid_z12_disjoint`). -/
theorem valid_z12_disjoint_proof (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag)
    (obs : Word d t × (Fin t → Fin m) → Finset ℕ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X) {R D : Finset (IRec2 d)} (hR : R ⊆ (In2 K P X Gn Vl obs).pieceSet K tt)
    (hD : D ⊆ (In2 K P X Gn Vl obs).nameSet K tt)
    (hv : PValidR2 K id id ((In2 K P X Gn Vl obs).filt p η) ((In2 K P X Gn Vl obs).obs p) R D)
    (hsimp : Vals2.PathSimple P p.1) (hcode : Vals2.Z12CodeAt K P X Vl p (univ2 K Gn t)) :
    Disjoint R D ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint
        (fun I => Vals2.readsA X (Vl.rdCode p I)) ∧
      ((R ∪ D : Finset (IRec2 d)) : Set (IRec2 d)).PairwiseDisjoint (Vl.emCode p) :=
  valid_z12_disjoint K P X Gn Vl obs tt p η hR hD hv hsimp hcode

end CritFPTAS.SC.Phi.N2
