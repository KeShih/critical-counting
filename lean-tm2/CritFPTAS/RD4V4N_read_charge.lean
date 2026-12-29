import CritFPTAS.RD4V4Lib

/-!
# Proof of node `read_charge`, v4 (`RD4V4N_read_charge`; port of the v3 proof `RD4LN_read_charge`, sorry-free)

Source: `packets.md:98`; `shortening.md:145`; FIX-1 (`SCPhi2Vals.lean:338` `ReadCharge2`).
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

/-- F3: the per-record budget over descriptors bounds the sum over distinct physical reads (`packets.md:98`). -/
theorem read_charge_proof (C0 : ℝ) (hC0 : 0 ≤ C0) (hR : ReadChargeCode K P X Gn Vl C0) :
    Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ4 K Gn t) := by
  classical
  intro p I hI
  refine le_trans ?_ (hR p I hI)
  have hsub : (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)).map
      (Function.Embedding.subtype _) ⊆ (Vl.toVals2 P.G).rdCode p I := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
    unfold Vals2.readsA at ha
    exact (Finset.mem_filter.mp ha).2
  calc (∑ a ∈ Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I), (Hid2.ℓA X.toV2 a : ℝ))
      = ∑ c ∈ (Vals2.readsA X.toV2 ((Vl.toVals2 P.G).rdCode p I)).map
          (Function.Embedding.subtype _), (X.ℓZ c : ℝ) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ c ∈ (Vl.toVals2 P.G).rdCode p I, (X.ℓZ c : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ ∑ δ ∈ I.reads, (X.ℓZ ((Vl.toVals2 P.G).rdEnc p I δ) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.cast_nonneg _

end Inst

end CritFPTAS.RD4V4
