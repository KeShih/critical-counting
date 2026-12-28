import CritFPTAS.RD4V4Defs

/-!
# RD4 on D6 v4: shared helper lemmas (`RD4V4Lib`, sorry-free, all proved)

Obligation `rd44`; design log `formalization/reports/RD4V4-design.md` §5.  One library module for the
cluster (LOCAL_WORKFLOW §4e.4), imported by every node proof `RD4V4N_<node>.lean`.

* the v4 bundle's universe and permanent set (`In4_U`, `In4_perm`, by `rfl`);
* membership chains `nameRecR4 ⊆ nameSet4 ⊆ pieceSet4 ⊆ univ4` and `WF4` of every piece;
* **names are v3 records**: a record of `nameSet4` is not a wall, hence `WF2`, in `univ2`, with
  `supp ⊆ [0, t]` (`wf4_iff_wf2_of_ne_wall`, `mem_univ4_iff_of_ne_wall`, `suppOK4_iff_of_ne_wall`,
  `PhiIn4.nameSet4_not_wall`, `SCPhi4Valid.lean:81–172, 423`);
* the hidden law is the v3 one (`muH4_eq_v3`, by `rfl`).
-/

namespace CritFPTAS.RD4V4

open Finset CritFPTAS.SC.Phi

/-! ### Site clipping (COMP-T14 §8 risk 3) -/

section Clip

variable {d : ℕ} {K : PhiConst2} {t : ℕ}

/-- **An overhanging v4 support contains the terminal** (**proved**; port of the key step of
`overhang_unique4`, `d6phi4Defs.lean:548`): if the support of a `WF4` record leaves `[0, t]`, the
record is a wall whose padded span runs from `first − 1 ≤ t` past `t`. -/
theorem supp_overhang4 (hg : 1 ≤ K.g) {L : IRec2 d} (h : WF4 K t L)
    (hL : ¬ L.base.supp K.toV1 ⊆ range (t + 1)) : t ∈ L.base.supp K.toV1 := by
  have h8 := h.2.2.2.2.2.2.2.1
  unfold SuppOK4 at h8
  split_ifs at h8 with hw
  · obtain ⟨-, hwt⟩ := h8
    have hpo : ¬ L.base.pad K.toV1 ⊆ range (t + 1) := by
      intro hp
      apply hL
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact hp hx
        · exact hwt (mem_union_left _ hx)
      · exact hwt (mem_union_right _ hx)
    have hle := h.last_le hg
    have hfl := h.2.2.1
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp hpo
    have hxt' : t < x := by rw [mem_range] at hxt; omega
    apply mem_union_left
    apply mem_union_left
    unfold IRec.pad padIv at hx ⊢
    rw [mem_Icc] at hx ⊢
    unfold ell0 at hx ⊢
    omega
  · exact absurd h8 hL

/-- The clamped site of a support position of a `WF4` record is itself a support position (**proved**). -/
theorem toSite_mem_supp4 (hg : 1 ≤ K.g) {L : IRec2 d} (h : WF4 K t L) {a : ℕ}
    (ha : a ∈ L.base.supp K.toV1) : ((toSite t a : Fin (t + 1)) : ℕ) ∈ L.base.supp K.toV1 := by
  by_cases hat : a ≤ t
  · simp only [toSite, min_eq_left hat]
    exact ha
  · have hno : ¬ L.base.supp K.toV1 ⊆ range (t + 1) := fun hs =>
      hat (Nat.lt_succ_iff.mp (mem_range.mp (hs ha)))
    simp only [toSite, min_eq_right (by omega : t ≤ a)]
    exact supp_overhang4 hg h hno

/-- **Site clipping** (**proved**; COMP-T14 §8 risk 3): for `WF4` records (`g ≥ 1`), the clamped site
supports are disjoint iff the supports are.  (Two overhanging supports both contain `t`.) -/
theorem siteSet_supp_disjoint_iff4 (hg : 1 ≤ K.g) {I J : IRec2 d} (hI : WF4 K t I)
    (hJ : WF4 K t J) :
    Disjoint (siteSet t (I.base.supp K.toV1)) (siteSet t (J.base.supp K.toV1)) ↔
      Disjoint (I.base.supp K.toV1) (J.base.supp K.toV1) := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun x hxI hxJ =>
      Finset.disjoint_left.mp h (mem_image_of_mem _ hxI) (mem_image_of_mem _ hxJ)
  · intro h
    rw [Finset.disjoint_left]
    intro s hsI hsJ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsI
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hsJ
    have h1 := toSite_mem_supp4 hg hI ha
    have h2 := toSite_mem_supp4 hg hJ hb
    rw [hba] at h2
    exact Finset.disjoint_left.mp h h1 h2

end Clip

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- The universe of the v4 bundle is `univ4` (**proved**, `rfl`). -/
theorem In4_U : (In4 K P X Gn Vl).toIn2.U = univ4 K Gn t := rfl

/-- The permanent set of the v4 bundle is `SCB25.permBare` (**proved**, `rfl`). -/
theorem In4_perm (p : Word d t × (Fin t → Fin m)) :
    (In4 K P X Gn Vl).perm p = SCB25.permBare P p.1 := rfl

/-- The hidden law of the v4 model is the v3 one (**proved**, `rfl`). -/
theorem muH4_eq_v3 : muH4 K P X Gn Vl = RD4L.muH4 K P X Gn Vl := rfl

variable {K P X Gn Vl}

/-- `pieceSet4 ⊆ univ4` (**proved**). -/
theorem mem_univ4_of_pieceSet4 {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).pieceSet4 K t) :
    I ∈ univ4 K Gn t := by
  classical exact (Finset.mem_filter.mp h).1

/-- A record of `pieceSet4` passes `SuppOK4` (**proved**). -/
theorem suppOK4_of_pieceSet4 {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).pieceSet4 K t) :
    SuppOK4 K t I := by
  classical exact (Finset.mem_filter.mp h).2

/-- A record of `pieceSet4` is `WF4` (**proved**). -/
theorem wf4_of_pieceSet4 {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).pieceSet4 K t) : WF4 K t I :=
  (mem_univ4 (mem_univ4_of_pieceSet4 h)).2

/-- `nameSet4 ⊆ pieceSet4` (**proved**). -/
theorem pieceSet4_of_nameSet4 {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).nameSet4 K t) :
    I ∈ (In4 K P X Gn Vl).pieceSet4 K t := by
  classical exact (Finset.mem_filter.mp h).1

/-- `nameRecR4 ⊆ nameSet4` (**proved**). -/
theorem nameSet4_of_nameRecR4 {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).nameRecR4 K t) :
    I ∈ (In4 K P X Gn Vl).nameSet4 K t := by
  classical exact (Finset.mem_filter.mp h).1

/-- **Names are v3 records** (**proved**): a record of `nameSet4` is in `univ4` and `univ2`, is not a
wall, is `WF2`, and has its support in the path positions `[0, t]`. -/
theorem name_facts {I : IRec2 d} (h : I ∈ (In4 K P X Gn Vl).nameSet4 K t) :
    I ∈ univ4 K Gn t ∧ I ∈ univ2 K Gn t ∧ I.base.tkind ≠ OKind.wall ∧ WF2 K t I ∧
      I.base.supp K.toV1 ⊆ range (t + 1) := by
  have hnw : I.base.tkind ≠ OKind.wall := PhiIn4.nameSet4_not_wall K (In4 K P X Gn Vl) h
  have hP := pieceSet4_of_nameSet4 h
  have hU := mem_univ4_of_pieceSet4 hP
  exact ⟨hU, (mem_univ4_iff_of_ne_wall hnw).mp hU, hnw,
    (wf4_iff_wf2_of_ne_wall hnw).mp (mem_univ4 hU).2,
    (suppOK4_iff_of_ne_wall hnw).mp (suppOK4_of_pieceSet4 hP)⟩

/-- The record of a retained piece lies in `pieceSet4` (**proved**). -/
theorem piece_mem (x : PcT K P X Gn Vl) : x.1.1 ∈ (In4 K P X Gn Vl).pieceSet4 K t := by
  classical exact (Finset.mem_filter.mp (Finset.mem_product.mp x.2).1).1

/-- The record of a retained piece is `WF4` and in `univ4` (**proved**). -/
theorem piece_wf4 (x : PcT K P X Gn Vl) : WF4 K t x.1.1 ∧ x.1.1 ∈ univ4 K Gn t :=
  ⟨wf4_of_pieceSet4 (piece_mem x), mem_univ4_of_pieceSet4 (piece_mem x)⟩

/-- A retained name is the key of a retained implicit record (**proved**). -/
theorem name_rec (n : NmT K P X Gn Vl) :
    ∃ I ∈ (In4 K P X Gn Vl).nameRecR4 K t, I.key K = n.1 := by
  classical exact Finset.mem_image.mp n.2

end Inst

end CritFPTAS.RD4V4
