import CritFPTAS.MSAN_live_in_of
import CritFPTAS.CA1V2I_Selected

noncomputable section
namespace CritFPTAS.CA1V2J
open AH ShortShared4 MSATab MSA MilestoneAAsm
set_option maxHeartbeats 3200000
variable {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m}

theorem consumers (Y : Data hd Q) (h : Stage Y) :
    V6ReadoutHyp2OnqPos d hd Q admCard ∧ LiveInPos d hd ∧ MSA.LiveIn d hd ∧
    ApproxReadNat d hd ∧ ∃ R₀, ∀ R ≥ R₀,
      CoefReadOn d hd Q R admCard ∧ CoefReadNat d hd Q R := by
  have hr := exportRead Y h
  have hs := SCClkSib.sibRest_uncond hd
  have hm := MSA.N.liveIn_of_sibRest_read hd Q hs hr
  refine ⟨v6RPos_of_chain hd Q (Comp2.chainR4R5_of_c3 hd Q (Comp2.c3_of_sibRest hd hs)) hr,
    liveInPos_of_sibRest_readPos hd Q hs hr,hm,approxReadNat_of_live hd hm,?_⟩
  obtain ⟨R₀,r⟩ := hr
  exact ⟨R₀,fun R hR => ⟨ShortShared4.N.coefReadT0_proof d hd Q R admCard
    (ShortShared4.N.coefReadPos_proof d hd Q R admCard (r R hR)),
    coefReadNat_of_readout d hd Q R (r R hR)⟩⟩

theorem packetNat (br : CA1B.NatBridge) (R : ℕ) (h : CA1B.ReadP d hd Q R admCard) :
    CoefReadNat d hd Q R := by
  fail_if_success exact coefReadNat_of_readout d hd Q R h
  exact br d hd Q R h

theorem selectedJoin (F : Design) (s : Stage2 F) : MilestoneAHeadline κA pureFixed mirrorFixed :=
  headline F s

theorem packetJoin (U : CA1B.DesignGoal) (b : CA1B.NatBridge) :
    MilestoneAHeadline κA pureFixed mirrorFixed := viaB U b

#print axioms consumers
#print axioms packetNat
#print axioms selectedJoin
#print axioms packetJoin
#print axioms CA2.toLive
#print axioms CA1B.accuracy
#print axioms MSATab.tab_uadat_tabQ
#print axioms Comp2.live_of_concrete41pos
end CritFPTAS.CA1V2J
end
