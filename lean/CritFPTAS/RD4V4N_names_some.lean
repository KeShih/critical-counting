import CritFPTAS.RD4V4Lib

/-!
# Proof of node `names_some`, v4 (`RD4V4N_names_some`; port of the v3 proof `RD4LN_names_some`, sorry-free)

Source: `readout.md:11`; `SCPhi2Place.lean:545` (`NameKey.schedIv`); `SCPhiRead.lean:82` (`IRec.offS`).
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

/-- B1 (`readout.md:11`; `SCPhi2Place.lean:545`). -/
theorem names_some_proof (H : ℕ) (hK : K.Ok) (hU : UnivLocal K Gn t) :
    NNamesSome K P X Gn Vl H := by
  classical
  intro n a ha
  unfold NameKey.schedIv at ha
  split_ifs at ha with h
  have hst : (a.start : ℕ) = n.1.st := by cases ha; rfl
  have hlen : a.len = n.1.len := by cases ha; rfl
  have hoff : a.off = n.1.off := by cases ha; rfl
  have hcls : a.cls = decide (∃ x, n.1.kind = NK.D x) := by cases ha; rfl
  have hn := n.2
  unfold PhiIn4.nameSetR4 at hn
  obtain ⟨I, hIrec, hkey⟩ := Finset.mem_image.mp hn
  have hName : I ∈ (In4 K P X Gn Vl).nameSet4 K t := (Finset.mem_filter.mp hIrec).1
  have hPiece : I ∈ (In4 K P X Gn Vl).pieceSet4 K t := (Finset.mem_filter.mp hName).1
  have hU_I : I ∈ univ4 K Gn t := (Finset.mem_filter.mp hPiece).1
  have hWF : WF2 K t I := (name_facts hName).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext τ
    simp only [siteSet, NameKey.padPos, SchedInterval.times, hst, hlen, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have hpt : p ≤ t := by omega
      simp only [toSite, min_eq_left hpt]
      exact ⟨hp1, hp2⟩
    · intro ⟨h1, h2⟩
      refine ⟨(τ : ℕ), ⟨h1, h2⟩, ?_⟩
      ext
      simp only [toSite, min_eq_left (Nat.lt_succ_iff.mp τ.2)]
  · intro hc
    have hnoD : I.base.tkind ≠ OKind.D := by
      intro hD
      have hkind : n.1.kind = NK.D I.base.tslot := by
        rw [← hkey]; simp [IRec2.key, IRec.nk, hD]
      rw [hcls] at hc
      simp [hkind] at hc
    have hoff_eq : n.1.off = n.1.len - 1 := by
      rw [← hkey]
      simp [IRec2.key, IRec.offS, hnoD]
    rw [hoff, hlen]
    omega
  · rw [hcls, decide_eq_true_eq]
    cases n.1.kind <;> simp [toNKind]
  · intro hc
    have hpt : ((procTime a : Fin (t + 1)) : ℕ) = n.1.st + n.1.off := by
      show (if a.cls then (a.start : ℕ) + a.off else a.start + a.len - 1) = _
      rw [hc, if_pos rfl, hst, hoff]
    rw [hpt]
    have hex : ∃ x, n.1.kind = NK.D x := by
      rw [hcls] at hc
      exact of_decide_eq_true hc
    have hD : I.base.tkind = OKind.D := by
      obtain ⟨x, hx⟩ := hex
      rw [← hkey] at hx
      simp only [IRec2.key, IRec.nk] at hx
      cases htk : I.base.tkind <;> simp [htk] at hx ⊢
    have hmark : I.base.first - ell0 ≤ I.base.tmark ∧ I.base.tmark ≤ I.base.last :=
      hU.1 I hU_I I.base.tmark (Finset.mem_insert_self _ _)
    have hg : 6 ≤ K.g := hK.1.1
    have hf1 : ell0 ≤ I.base.first := hWF.2.1
    have hfl : I.base.first ≤ I.base.last := hWF.2.2.1
    have hfits : n.1.st + n.1.len ≤ t + 1 := h.2.2.2.2
    rw [← hkey] at hfits ⊢
    simp only [IRec2.key, IRec.padStart, IRec.padLen, IRec.offS, hD, if_true, PhiConst2.toV1,
      ell0] at hfits hmark hf1 ⊢
    omega

end Inst

end CritFPTAS.RD4V4
