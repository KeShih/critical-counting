import CritFPTAS.ConcreteADefs

/-! # ConcreteA node N-MEAS (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open Finset MeasureTheory CritFPTAS.SC.Phi

private theorem measurable_gateV {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) (v : ℂ) :
    Measurable fun η => gateV r f η v := by
  unfold gateV
  by_cases h : ValGate r f
  · simp only [if_pos h]; exact h.2.2.1 v
  · simp only [if_neg h]; exact measurable_const

private theorem measurable_wenvN {d m t : ℕ} {Tag Hd : Type} [MeasurableSpace Hd] (Wm : ℝ)
    (B : Vals2.Vals d m t Hd Tag) (sl : List (Option (Fin d))) (s m' : ℕ) :
    Measurable fun η => wenvN Wm B η sl s m' := by
  unfold wenvN
  by_cases h : Measurable fun η' => B.WenvP η' sl s m'
  · simp only [if_pos h]; exact measurable_const.max (measurable_const.min h)
  · simp only [if_neg h]; exact measurable_const

/-- N-MEAS: measurability in the hidden data by the gates (`SCPhi2Vals.lean:338`; `RD4LDefs.lean:373`). -/
theorem nvalsMeas4_proof : NValsMeas4 := by
  intro V _ _ d m t Tag C M20 P X Vl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p I v
    simp only [Vals2.val0, Vals3.Vals.toVals2, nfVl, nfVals2]
    refine Finset.measurable_sum _ fun β _ => measurable_const.mul ?_
    refine ((measurable_const.mul (measurable_gateV _ _ v)).mul ?_).mul ?_
    · exact (measurable_of_finite fun σ : Finset V => Vals3.runPart d P.G (Vl.runs p I) σ).comp
        measurable_fst
    · exact Finset.measurable_prod _ fun i _ => measurable_gateV _ _ v
  · intro p a j
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : Measurable (fun η' => Vl.base.uZ p η' a j) ∧ ∀ η', ‖Vl.base.uZ p η' a j‖ ≤ 1
    · simp only [if_pos h]; exact h.1
    · simp only [if_neg h]; exact measurable_const
  · intro sl k
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : Measurable (fun η' => Vl.base.foreP η' sl k) ∧
        ∀ η', ForeBd (wenvN C.WmaxN Vl.base η' sl k.st k.len) k (Vl.base.foreP η' sl k)
    · simp only [if_pos h]; exact h.1
    · simp only [if_neg h]; exact measurable_const
  · intro sl s m'
    exact measurable_wenvN C.WmaxN Vl.base sl s m'
  · intro sl x
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : Measurable (fun η' => Vl.base.BslP η' sl x) ∧ ∀ η', ‖Vl.base.BslP η' sl x‖ ≤ C.BmaxN
    · simp only [if_pos h]; exact h.1
    · simp only [if_neg h]; exact measurable_const
  · intro sl x
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : Measurable fun η' => Vl.base.lP η' sl x
    · simp only [if_pos h]; exact h
    · simp only [if_neg h]; exact measurable_const
  · intro lp k y
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : ∀ y' : Fin 6 → ℂ, Measurable fun η' => MvPolynomial.aeval y' (Vl.base.coefDP η' lp k)
    · simp only [if_pos h]; exact h y
    · simp only [if_neg h, map_zero]; exact measurable_const
  · intro sl lp k y
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h : ∀ y' : Fin 6 → ℂ, Measurable fun η' => MvPolynomial.aeval y' (Vl.base.coefSP η' sl lp k)
    · simp only [if_pos h]; exact h y
    · simp only [if_neg h, map_zero]; exact measurable_const
  · intro p I τ
    refine ⟨?_, ?_⟩
    · simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
      by_cases h : Measurable fun η' => Vl.base.dem p η' I τ
      · simp only [if_pos h]
        exact (measurable_of_countable fun n : ℕ => min n M20).comp h
      · simp only [if_neg h]; exact measurable_const
    · simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
      by_cases h : Measurable fun η' => Vl.base.oth p η' I τ
      · simp only [if_pos h]
        exact (measurable_of_countable fun n : ℕ => min n M20).comp h
      · simp only [if_neg h]; exact measurable_const
  · intro p I J
    simp only [Vals3.Vals.toVals2, nfVl, nfVals2]
    by_cases h1 : I = J ∧ I.base.implicitShape = true
    · have hall : {η | (I = J ∧ I.base.implicitShape = true) ∨
          (MeasurableSet {η' | Vl.base.filt p η' I J} ∧ Vl.base.filt p η I J)} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ => Or.inl h1
      exact hall.symm ▸ MeasurableSet.univ
    · by_cases h2 : MeasurableSet {η' | Vl.base.filt p η' I J}
      · simp only [h1, false_or, h2, true_and]
        exact h2
      · simp only [h1, false_or, h2, false_and, Set.ofPred_false]
        exact MeasurableSet.empty

end CritFPTAS.ConcreteA
