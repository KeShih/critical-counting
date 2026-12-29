import CritFPTAS.RD4V4Lib

/-!
# Proof of node `vals_witness`, v4 (`RD4V4N_vals_witness`; port of the v3 proof `RD4LN_vals_witness`, sorry-free)

Source: `readout.md:33`; `SCPhi3Vals.lean:137` (`Vals3.Vals`); `SCPhi2Vals.lean:279, 338` (`val0`, `ValsMeas`).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- H3 (`readout.md:33`; `SCPhi3Vals.lean:137`). -/
theorem vals_witness_proof (hd : 2 ≤ d) : NValsWitness (m := m) (t := t) (Tag := Tag) K P X Gn := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let fFac : Word d t → NameKey d → ℂ := fun w n =>
    match n.kind with
    | .D x => 1 - (d : ℂ) * (if slotChron w (n.st + n.off) = some x then 1 else 0)
    | _ => 1
  let Vl' : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V :=
    { base :=
        { Beta := Unit
          βLaw := fun _ => 1
          wordVal := fun _ _ _ _ _ => 1
          rowVal := fun _ _ _ _ _ _ => 1
          uZ := fun _ _ _ _ => 0
          rdEnc := fun _ _ _ => 0
          emEnc := fun _ _ _ => 0
          dem := fun _ _ _ _ => 0
          oth := fun _ _ _ _ => 0
          filt := fun _ _ _ _ => True
          foreP := fun _ _ _ => 1
          WenvP := fun _ _ _ _ => 0
          BslP := fun _ _ _ => 1
          lP := fun _ _ _ => 0
          coefDP := fun _ _ _ => 0
          coefSP := fun _ _ _ _ => 0 }
      coefW := fun _ p I _ => fFac p.1 (I.key K)
      multW := fun _ _ _ _ _ => 1
      runs := fun _ _ => []
      spin := fun _ => ∅ }
  let Ci : ImpCoef d m (Hid2.Hid0 X.toV2) :=
    { cS := fun _ _ _ _ => 1
      cD := fun _ _ _ => 1 }
  have hval0 : ∀ p I η0 v, Vals2.val0 X.toV2 (Vl'.toVals2 P.G) p I η0 v = fFac p.1 (I.key K) := by
    intro p I η0 v
    change ∑ _ : Unit, ((1 : ℝ) : ℂ) * ((fFac p.1 (I.key K) * 1 * Vals3.runPart d P.G [] ∅) *
        ∏ _ ∈ range I.base.rows.length, (1 : ℂ)) = fFac p.1 (I.key K)
    rw [Finset.univ_unique]
    simp [Vals3.runPart]
  have hfore : ∀ (w : Word d t) (η0 : Hid2.Hid0 X.toV2) (n : NameKey d),
      foreFac P X Vl' w η0 n = fFac w n := by
    intro w η0 n
    cases hk : n.kind <;>
      simp [foreFac, Vals2.Vals.Bsl, Vals2.Vals.fore, Vals3.Vals.toVals2, Vl', fFac, hk]
  have hCi : ∀ (w : Word d t) (ρ : Fin t → Fin m) (η0 : Hid2.Hid0 X.toV2) (I : IRec2 d)
      (n : NameKey d), Ci.at w ρ η0 I n = 1 := by
    intro w ρ η0 I n
    cases hk : n.kind <;> simp [ImpCoef.at, Ci, hk]
  have hnorm : ∀ (w : Word d t) (n : NameKey d), ‖fFac w n‖ ≤ (d : ℝ) + 1 := by
    intro w n
    cases hk : n.kind with
    | O =>
      simp only [fFac, hk, norm_one]
      linarith
    | P =>
      simp only [fFac, hk, norm_one]
      linarith
    | D x =>
      simp only [fFac, hk]
      split_ifs
      · calc ‖(1 : ℂ) - (d : ℂ) * 1‖
            = ‖(1 : ℂ) - (d : ℂ)‖ := by rw [mul_one]
          _ ≤ ‖(1 : ℂ)‖ + ‖(d : ℂ)‖ := norm_sub_le _ _
          _ = 1 + (d : ℝ) := by simp
          _ = (d : ℝ) + 1 := by ring
      · simp only [mul_zero, sub_zero, norm_one]
        linarith
  refine ⟨Vl', Ci, (d : ℝ) + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w ρ I _ η0
    rw [hval0, hfore, hCi, mul_one]
  · intro p I _ η0 v
    rw [hval0, hval0]
  · refine ⟨zero_lt_one, fun p I _ η0 => ⟨?_, fun v _ => ?_⟩⟩
    · have hfun : Vals2.val0 X.toV2 (Vl'.toVals2 P.G) p I η0 = fun _ => fFac p.1 (I.key K) :=
        funext (hval0 p I η0)
      rw [hfun]
      exact differentiableOn_const _
    · rw [hval0]
      exact hnorm p.1 (I.key K)
  · refine ⟨fun p η0 a j => ?_, fun p I τ => ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
    simp [Vals3.Vals.toVals2, Vl']
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p I v
      have hfun : (fun η => Vals2.val0 X.toV2 (Vl'.toVals2 P.G) p I η v) =
          fun _ => fFac p.1 (I.key K) := funext fun η => hval0 p I η v
      rw [hfun]
      exact measurable_const
    · intro p a j; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro sl I; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro sl s m'; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro sl x; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro sl x; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro lp I y; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro sl lp I y; dsimp only [Vals3.Vals.toVals2, Vl']; exact measurable_const
    · intro p I τ; dsimp only [Vals3.Vals.toVals2, Vl']; exact ⟨measurable_const, measurable_const⟩
    · intro p I J; dsimp only [Vals3.Vals.toVals2, Vl']; exact MeasurableSet.univ
  · intro I _ p p' _
    refine ⟨rfl, fun η0 => ⟨fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

end Inst

end CritFPTAS.RD4V4
