import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-Z3VAL (proof; design log `reports/CONCRETEA4-design.md`)

The normal form `nfVl` of K-ID v4's sentinel bundle `valsZ3` keeps the constant formal coefficient `c_*⁻¹ − 1`
and the constant spin multiplier `1` (both pass their gates), so the sentinel wall `W₀` (no row, no run, not
implicit) has value `c_*⁻¹ − 1`; its multiplicities are `min 0 M20 = 0`; its self-test passes (`{η | True}` is
measurable).  Pattern of the root `SC.KID.kid4_t0conv_nonvacuous_proof`. -/

noncomputable section

namespace CritFPTAS.ConcreteA4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.ConcreteA

theorem gateC_const (r : ℝ) (c : ℂ) : gateC r (fun _ => c) = fun _ => c := by
  classical
  unfold gateC
  rw [if_pos ⟨differentiableOn_const c, ‖c‖, fun _ _ => le_rfl⟩]

theorem gateV_const {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (c : ℂ) :
    gateV r (fun (_ : Hd) (_ : ℂ) => c) = fun _ _ => c := by
  classical
  unfold gateV
  rw [if_pos ⟨fun _ => differentiableOn_const c, ⟨‖c‖, fun _ _ _ => le_rfl⟩, fun _ => measurable_const,
    fun _ => ⟨‖c‖, fun _ => le_rfl⟩⟩]

theorem pin_wallRun {d : ℕ} (hd0 : 0 < d) (t : ℕ) (δ : ℕ × ℕ × ℕ) (f : ℂ → ℂ) :
    pin (wallRun hd0 t δ) f = f := by
  unfold pin
  rw [wallRun_implicit]
  simp

/-- N4-Z3VAL: the normalized sentinel bundle meets `Z3Val` (`SCPhi4Valid.lean:529`; `pivots.md:111`). -/
theorem nz3Val_proof : NZ3Val := by
  classical
  intro V _ _ d m t Tag _ _ C M20 K hd0 P X Gn Pi p η
  have hz : ∀ (u : ℕ → ℕ → ℂ) (ω : Hid2.Z12Om K (nfX X).toV2),
      Vals2.z12Fac K (nfX X).toV2 u ∅ ∅ ω = 1 := by
    intro u ω
    simp [Vals2.z12Fac, SC.Z12.phaseProd, SC.Z12.emitProd, SC.Z12.readProd, Vals2.readsA]
  refine ⟨fun v => ?_, fun τ => ⟨?_, ?_⟩, ?_⟩
  · show Vals2.val K (nfX X).toV2
        ((nfVl C M20 X (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V)).toVals2 P.G) p (sentW0 hd0) η v = _
    have hval : Vals2.val K (nfX X).toV2
        ((nfVl C M20 X (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V)).toVals2 P.G) p (sentW0 hd0) η v =
        Vals2.val0 (nfX X).toV2
          ((nfVl C M20 X (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V)).toVals2 P.G) p (sentW0 hd0)
            (Hid2.drop K (nfX X).toV2 η) v *
          Vals2.z12Fac K (nfX X).toV2
            (((nfVl C M20 X (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V)).toVals2 P.G).uZ p
              (Hid2.drop K (nfX X).toV2 η)) ∅ ∅ (Hid2.trials K (nfX X).toV2 η) := by
      unfold Vals2.val
      congr 1
    rw [hval, hz, mul_one]
    unfold sentW0
    simp only [Vals2.val0, Vals3.Vals.toVals2, nfVl, SC.KID.valsZ3, valsOne, pin_wallRun, gateC_const,
      gateV_const]
    simp [Vals3.runPart, wallRun, nfVals2]
    change ((1 : ℕ) : ℂ) * _ - ((1 : ℕ) : ℂ) = _
    simp
  · show (nfVals2 C M20 (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V).base).dem p _ (sentW0 hd0) τ = 0
    simp only [nfVals2]
    split_ifs <;> simp [SC.KID.valsZ3, valsOne]
  · show (nfVals2 C M20 (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V).base).oth p _ (sentW0 hd0) τ = 0
    simp only [nfVals2]
    split_ifs <;> simp [SC.KID.valsZ3, valsOne]
  · show (nfVals2 C M20 (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V).base).filt p _ (sentW0 hd0) (sentW0 hd0)
    simp only [nfVals2]
    refine Or.inr ⟨?_, trivial⟩
    simp [SC.KID.valsZ3, valsOne]

end CritFPTAS.ConcreteA4
