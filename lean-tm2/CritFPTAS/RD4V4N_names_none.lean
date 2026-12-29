import CritFPTAS.RD4V4Lib

/-!
# Proof of node `names_none`, v4 (`RD4V4N_names_none`; port of the v3 proof `RD4LN_names_none`, sorry-free)

Source: `readout.md:7`; `SCPhi2Place.lean:539, 545`; `SCPhi2Read.lean:45` (`IRec2.pad_eq_key`).
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- B2 (`readout.md:7`; false at `g = 0`, review 2026-12-25). -/
theorem names_none_proof (H : ℕ) (hK : K.Ok) (hU : UnivLocal K Gn t) :
    NNamesNone K P X Gn Vl H := by
  classical
  intro n hn
  obtain ⟨I, hIrec, hIkey⟩ := Finset.mem_image.mp n.2
  have hName : I ∈ (In4 K P X Gn Vl).nameSet4 K t := (Finset.mem_filter.mp hIrec).1
  have hPc : I ∈ (In4 K P X Gn Vl).pieceSet4 K t := (Finset.mem_filter.mp hName).1
  have hUmem : I ∈ univ4 K Gn t := (Finset.mem_filter.mp hPc).1
  have hsupp : I.base.supp K.toV1 ⊆ range (t + 1) := (name_facts hName).2.2.2.2
  have hWF : WF2 K t I := (name_facts hName).2.2.2.1
  have hg : 6 ≤ K.g := hK.1.1
  have hfirst : 1 ≤ I.base.first := hWF.2.1
  have hfl : I.base.first ≤ I.base.last := hWF.2.2.1
  have hpad_sub : n.1.padPos ⊆ range (t + 1) := by
    rw [← hIkey, ← IRec2.pad_eq_key K I hfirst]
    exact Subset.trans (Subset.trans subset_union_left subset_union_left) hsupp
  have htmark : I.base.tmark ≤ I.base.last :=
    (hU.1 I hUmem I.base.tmark (Finset.mem_insert_self _ _)).2
  have hst : n.1.st = I.base.first - 1 := by rw [← hIkey]; rfl
  have hlen : n.1.len = I.base.last + K.g - 1 + 1 - (I.base.first - 1) := by rw [← hIkey]; rfl
  have hoff : n.1.off =
      if I.base.tkind = .D then I.base.tmark - (I.base.first - 1) else n.1.len - 1 := by
    rw [← hIkey]; rfl
  have hlen1 : 1 ≤ n.1.len := by omega
  have hend_mem : n.1.st + n.1.len - 1 ∈ n.1.padPos := by
    simp only [NameKey.padPos, mem_Ico]
    omega
  have hend_lt : n.1.st + n.1.len - 1 < t + 1 := Finset.mem_range.mp (hpad_sub hend_mem)
  have hbound : n.1.st + n.1.len ≤ t + 1 := by omega
  have hst_lt : n.1.st < t + 1 := by omega
  have hoff_lt : n.1.off < n.1.len := by
    rw [hoff]
    split_ifs <;> omega
  have hH : H < n.1.len := by
    unfold NameKey.schedIv at hn
    by_contra hle
    have hle' : n.1.len ≤ H := Nat.le_of_not_lt hle
    have hcond : n.1.st < t + 1 ∧ 1 ≤ n.1.len ∧ n.1.len ≤ H ∧ n.1.off < n.1.len ∧
        n.1.st + n.1.len ≤ t + 1 :=
      ⟨hst_lt, hlen1, hle', hoff_lt, hbound⟩
    simp [hcond] at hn
  have hinj : Set.InjOn (toSite t) (n.1.padPos : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < t + 1 := Finset.mem_range.mp (hpad_sub hx)
    have hy' : y < t + 1 := Finset.mem_range.mp (hpad_sub hy)
    have hval : min x t = min y t := congrArg Fin.val hxy
    omega
  have hcard : (siteSet t n.1.padPos).card = n.1.len := by
    unfold siteSet
    rw [Finset.card_image_of_injOn hinj]
    simp [NameKey.padPos]
  omega

end Inst

end CritFPTAS.RD4V4
