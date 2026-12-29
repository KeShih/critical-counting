import FPTASBoth.HardBridge
import CritFPTAS.CA1V2_Asm_Done

/-! Retain the resource information on the constants selected by the proof of accuracy. -/
open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open CritFPTAS.CA1V2J CritFPTAS.CA1V2J.Asm
open Turing.MultiTapeTM

namespace FPTASBoth.HardInput

theorem readout {d : ℕ} (hd : 2 ≤ d) : ShortShared4.LiveInPos d hd := by
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  have hs : Stage2 ca1 := stage2_of
    (fun hd Q ε h p x hx => p7_agreement hd Q ε h p x hx)
    P16.P16K3.kbd_done
    P22.K.registers_done
    (fun hd Q ε h p x hx => P25.altAgy.out.normQ_proof hd Q ε h p x hx)
  exact ShortShared4.liveInPos_of_sibRest_readPos hd Q (SCClkSib.sibRest_uncond hd)
    (exportRead (ca1 hd Q) (hs hd Q))

theorem selected (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ K : κA Δ, BoundsK MSATab.tabQ K ∧
      ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
        |((pureFixed Δ K x : ℚ) : ℝ) / Z x.graph (lamc (Δ-1)) Finset.univ - 1|
          ≤ 1 / (x.m : ℝ) := by
  have hd : 2 ≤ Δ - 1 := by omega
  obtain ⟨K,hb,ha⟩ := fixed_accuracy hd (readout hd)
  refine ⟨K,hb,fun x hx hm => ha x ?_ hm⟩
  rwa [show Δ - 1 + 1 = Δ by omega]

theorem target_of_valid
    (h : ∀ Δ : ℕ, 3 ≤ Δ → ∀ K : κA Δ, BoundsK MSATab.tabQ K →
      Realize encData
        (fun x : {x : FPTASInput // good (Δ-1) (data x) = true} => data x.val)
        encRat (fun x => pureFixed Δ K x.val)) :
    CritFPTAS.UltimateTarget := by
  intro Δ hΔ
  obtain ⟨K,hb,ha⟩ := selected Δ hΔ
  have hr : Realize encData data encRat (pureFixed Δ K) := by
    refine checked (d := Δ-1) (h Δ hΔ K hb) ?_
    intro x hx
    have hn : ¬(DegOK (Δ-1) x ∧ 1 ≤ x.m) := fun he => hx ((good_iff _ _).mpr he)
    unfold pureFixed coreOf
    rw [dif_neg hn]
  obtain ⟨M,_⟩ := toMachine hr
  exact ⟨_,⟨M⟩,ha⟩

#print axioms selected
#print axioms target_of_valid
end FPTASBoth.HardInput
