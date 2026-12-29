import CritFPTAS.RD4V4Lib

/-!
# Proof of node `forbids_meets`, v4 (`RD4V4N_forbids_meets`; port of the v3 proof `RD4LN_forbids_meets`, sorry-free)

Source: `packets.md:121`; W-D §3.2 (L4); `SCPhi2Read.lean:46, 55`.
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

private theorem forbWin_subset_suppWin (r : RowD) : r.forbWin ⊆ r.suppWin := by
  cases h : r.alt with
  | none => simp [RowD.forbWin, RowD.suppWin, h]
  | some p =>
    rcases p with ⟨h', b⟩
    cases b <;> intro x hx
    · simpa [RowD.forbWin, RowD.suppWin, h] using hx
    · simp only [RowD.forbWin, RowD.suppWin, h, mem_Icc] at hx ⊢
      omega

private theorem forb_subset_wins {d : ℕ} (I : IRec d) : I.forb ⊆ I.wins := by
  unfold IRec.forb IRec.wins
  induction I.rows with
  | nil => exact Subset.rfl
  | cons r rs ih =>
    simpa only [List.map_cons, List.foldr_cons] using
      union_subset_union (forbWin_subset_suppWin r) ih

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A7 (L4): an exclusion meets its cause (`packets.md:121`). -/
theorem forbids_meets_proof (hK : K.Ok) (hU : UnivLocal K Gn t) : NForbidsMeets K P X Gn Vl := by
  classical
  intro w ρ η x n hf
  suffices h : ∃ p, p ∈ n.1.padPos ∧ p ∈ x.1.1.base.supp K.toV1 by
    obtain ⟨p, hp1, hp2⟩ := h
    exact Finset.not_disjoint_iff.mpr
      ⟨toSite t p, Finset.mem_image_of_mem _ hp1, Finset.mem_image_of_mem _ hp2⟩
  have hmark : n.1.markSet ⊆ n.1.padPos := by
    obtain ⟨J, hJrec, hJkey⟩ := Finset.mem_image.mp n.2
    have hJU : J ∈ univ4 K Gn t :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hJrec).1).1).1
    have hWF : WF2 K t J := (name_facts (nameSet4_of_nameRecR4 hJrec)).2.2.2.1
    have hf1 : 1 ≤ J.base.first := hWF.2.1
    have hg : 6 ≤ K.g := hK.1.1
    rw [← hJkey, ← IRec2.pad_eq_key K J hf1]
    intro z hz
    have hzb := hU.1 J hJU z hz
    show z ∈ padIv K.toV1.g J.base.first J.base.last
    unfold padIv ell0 at hzb ⊢
    simp only [mem_Icc]
    exact ⟨hzb.1, by change z ≤ J.base.last + K.g - 1; omega⟩
  rcases hf with hpad | hforb | htgt
  · obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp hpad
    exact ⟨p, hp1, Finset.mem_union_left _ (Finset.mem_union_left _ hp2)⟩
  · obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp hforb
    exact ⟨p, hmark hp1,
      Finset.mem_union_left _ (Finset.mem_union_right _ (forb_subset_wins x.1.1.base hp2))⟩
  · exact ⟨n.1.site, hmark (Finset.mem_insert_self _ _), Finset.mem_union_right _ htgt⟩

end Inst

end CritFPTAS.RD4V4
