import CritFPTAS.RD4V4Lib

/-!
# Proof of node `pvalid_iff`, v4 (`RD4V4N_pvalid_iff`; port of the v3 proof `RD4LN_pvalid_iff`, sorry-free)

Source: `packets.md:110`; `SCPhi4Valid.lean:372` (`PhiIn4.pdMk`); `SCPhi2Read.lean:46`
(`IRec2.pad_eq_key`); `RD4V4Lib` (`name_facts`).
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

private theorem siteSet_disjoint_iff {t : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ range (t + 1)) (hB : B ⊆ range (t + 1)) :
    Disjoint (siteSet t A) (siteSet t B) ↔ Disjoint A B := by
  constructor
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro x hxA hxB
    exact h (Finset.mem_image_of_mem (toSite t) hxA) (Finset.mem_image_of_mem (toSite t) hxB)
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro s hsA hsB
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hsA
    obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp hsB
    have ha : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA haA))
    have hb : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hB hbB))
    have hval : min b t = min a t := congrArg Fin.val hba
    rw [min_eq_left hb, min_eq_left ha] at hval
    exact h haA (hval ▸ hbB)

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

private theorem name_padPos_subset_range (n : NmT K P X Gn Vl) :
    n.1.padPos ⊆ range (t + 1) := by
  classical
  have hn := n.2
  unfold PhiIn4.nameSetR4 at hn
  obtain ⟨I, hIrec, hkey⟩ := Finset.mem_image.mp hn
  have hIname : I ∈ (In4 K P X Gn Vl).nameSet4 K t := (Finset.mem_filter.mp hIrec).1
  have hIpiece : I ∈ (In4 K P X Gn Vl).pieceSet4 K t := (Finset.mem_filter.mp hIname).1
  have hIU : I ∈ univ4 K Gn t := (Finset.mem_filter.mp hIpiece).1
  have hWF : WF2 K t I := (name_facts hIname).2.2.2.1
  have hsupp : I.base.supp K.toV1 ⊆ range (t + 1) := (name_facts hIname).2.2.2.2
  rw [← hkey, ← IRec2.pad_eq_key K I hWF.2.1]
  exact fun x hx => hsupp (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

/-- A6 (L2) placement validity (`packets.md:110`). -/
theorem pvalid_iff_proof : NPValidIff K P X Gn Vl := by
  intro w ρ η 𝔭
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  show ((𝔭.2 : Set (NmT K P X Gn Vl)).Pairwise fun n n' => Disjoint n.1.padPos n'.1.padPos) ↔
    ((𝔭.2 : Set (NmT K P X Gn Vl)).Pairwise fun n n' =>
      Disjoint (siteSet t n.1.padPos) (siteSet t n'.1.padPos))
  constructor <;> intro h a ha b hb hab
  · exact (siteSet_disjoint_iff (name_padPos_subset_range K P X Gn Vl a)
      (name_padPos_subset_range K P X Gn Vl b)).mpr (h ha hb hab)
  · exact (siteSet_disjoint_iff (name_padPos_subset_range K P X Gn Vl a)
      (name_padPos_subset_range K P X Gn Vl b)).mp (h ha hb hab)

end Inst

end CritFPTAS.RD4V4
