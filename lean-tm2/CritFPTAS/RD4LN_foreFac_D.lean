import CritFPTAS.RD4LDefs

/-!
# Proof of node `foreFac_D` (`RD4LN_foreFac_D`, sorry-free)

Source: `readout.md:100`; `AHRDModel.lean:149` (`procTime`); `SCPhi2Place.lean:545` (`schedIv`).
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- C2 (`readout.md:100`; `AHRDModel.lean:149`). -/
theorem foreFac_D_proof (H : ℕ) : NForeFacD P X Vl H := by
  intro w η0 n x a hk ha
  unfold NameKey.schedIv at ha
  split_ifs at ha with h
  have hst : (a.start : ℕ) = n.st := by cases ha; rfl
  have hoff : a.off = n.off := by cases ha; rfl
  have hcls : a.cls = true := by
    cases ha
    exact decide_eq_true ⟨x, hk⟩
  have hpt : ((procTime a : Fin (t + 1)) : ℕ) = n.st + n.off := by
    show (if a.cls then (a.start : ℕ) + a.off else a.start + a.len - 1) = _
    rw [hcls, if_pos rfl, hst, hoff]
  simp only [foreFac, hk, hpt]

end Inst

end CritFPTAS.RD4L
