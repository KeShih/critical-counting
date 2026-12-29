import CritFPTAS.CA1V2_P22K_TransitI

/-! # P22K. Transport of correction pads on a supported report -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
variable (P : Pass L p x v w q σ)
include P

/-- A realized sign has exactly the transported pad, even if its numerical
representative on the target word is different. -/
theorem Pass.sign_pad (a : D7.SignAddr L p x) (ha : a ∈ q.neg) :
    D11.pad x w a.val = (D11.pad x v a.val).image σ := by
  obtain ⟨he,hv,hw⟩ := Dictionary.aligned_pad L p x w v P.liveW P.liveV q P.record P.agree P.sign a ha
  unfold Dictionary.Aligned at he
  have step {i j : ℕ} (hi : i ∈ D11.pad x v a.val) (hj : j ∈ D11.pad x w a.val)
      (e : Reports.raw x v i = Reports.raw x w j) : σ i = j := by
    have ht := Nat.le_of_lt_succ (mem_range.mp (hv hi))
    obtain ⟨hσ,hraw⟩ := P.clock i ht (Contour.core_mem p x L v _ _ i ht
      (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hi⟩)))
    exact Reports.simple x w P.liveW _ _ hσ (Nat.le_of_lt_succ (mem_range.mp (hw hj)))
      (congrArg Prod.fst (hraw.symm.trans e))
  ext j
  constructor
  · intro hj
    have hm := mem_image_of_mem (Reports.raw x w) hj
    rw [← he] at hm
    obtain ⟨i,hi,e⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,hi,step hi hj e⟩
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hm := mem_image_of_mem (Reports.raw x v) hi
    rw [he] at hm
    obtain ⟨j,hj,e⟩ := mem_image.mp hm
    rwa [step hi hj e.symm]

#print axioms Pass.sign_pad
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
