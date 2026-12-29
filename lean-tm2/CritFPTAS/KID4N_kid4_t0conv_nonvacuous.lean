import CritFPTAS.KID4Defs

/-!
# Node proof `kid4_t0conv_nonvacuous` (`KID4N_kid4_t0conv_nonvacuous`)

Proves `KID4Nodes.kid4_t0conv_nonvacuous` verbatim (LOCAL_WORKFLOW §2 rule 5).  Witness: D6 v4's run
generator at `t = 0` (`z3Gen_GnRun`), the bundle `valsZ3` (formal coefficient `c_*⁻¹ − 1`, no row, no
run, no (A20) multiplicity, filter `True`) and `Π ≡ {0}`.  The sentinel has no row, so its (Z12) read
and label codes are empty and its (Z12) factor is the empty product.  Teeth: with `valsOne` the value
of the sentinel is `1`, while `c_*⁻¹ − 1 = −d⁻² < 0`.
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Non-vacuity and teeth of the `t = 0` convention (LOCAL_WORKFLOW §2 rule 5): the run generator at `t = 0` with `valsZ3` and `Π ≡ {0}` meets `KID4T0Conv`; the trivial values `valsOne` miss the Z3 value at every path and hidden datum (`d6phi4Nodes.lean:172`; `SCPhi4Valid.lean:529`). -/
theorem kid4_t0conv_nonvacuous_proof {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (hd : 2 ≤ d) (hd0 : 0 < d) {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2)
    (hg : 1 ≤ K.g) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) :
    KID4T0Conv K P X (GnRun hd0 0 (0, 0, 0)) (valsZ3 d m 0 (Hid2.Hid0 X.toV2) Tag V)
      (fun _ => {0}) hd0 1 ∧
    ∀ (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2),
      ¬ ∀ v : ℂ, (mkIn4Pi K P X (GnRun hd0 0 (0, 0, 0)) (valsOne m 0 (Hid2.Hid0 X.toV2) Tag V)
        (fun _ => {0})).toIn2.val p (sentW0 hd0) η v = (((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ) := by
  have hval : ∀ (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V)
      (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2) (v : ℂ),
      Vals2.val K X.toV2 (Vl.toVals2 P.G) p (sentW0 hd0) η v =
        Vals2.val0 X.toV2 (Vl.toVals2 P.G) p (sentW0 hd0) (Hid2.drop K X.toV2 η) v *
          Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η)) ∅ ∅
            (Hid2.trials K X.toV2 η) := by
    intro Vl p η v
    unfold Vals2.val
    congr 1
  have hz : ∀ (u : ℕ → ℕ → ℂ) (ω : Hid2.Z12Om K X.toV2),
      Vals2.z12Fac K X.toV2 u ∅ ∅ ω = 1 := by
    intro u ω
    simp [Vals2.z12Fac, SC.Z12.phaseProd, SC.Z12.emitProd, SC.Z12.readProd, Vals2.readsA]
  have hZ3 : ∀ (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2) (v : ℂ),
      Vals2.val0 X.toV2 ((valsZ3 d m 0 (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G) p (sentW0 hd0)
          (Hid2.drop K X.toV2 η) v =
        ∑ _β : Unit, ((1 : ℝ) : ℂ) * ((((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ) * 1 *
          Vals3.runPart d P.G [] ∅ * ∏ _i ∈ range 0, (1 : ℂ)) := fun _ _ _ => rfl
  have hO : ∀ (p : Word d 0 × (Fin 0 → Fin m)) (η : Hid2.Hid K X.toV2) (v : ℂ),
      Vals2.val0 X.toV2 ((valsOne m 0 (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G) p (sentW0 hd0)
          (Hid2.drop K X.toV2 η) v =
        ∑ _β : Unit, ((1 : ℝ) : ℂ) * ((1 : ℂ) * 1 *
          Vals3.runPart d P.G [] ∅ * ∏ _i ∈ range 0, (1 : ℂ)) := fun _ _ _ => rfl
  refine ⟨⟨z3Gen_GnRun hg, fun p (η : Hid2.Hid K X.toV2) => ⟨fun v => ?_, fun τ => ⟨rfl, rfl⟩, trivial⟩,
    fun _ => rfl, le_rfl⟩, fun p η h => ?_⟩
  · show Vals2.val K X.toV2 ((valsZ3 d m 0 (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G) p (sentW0 hd0) η v =
      _
    rw [hval, hZ3, hz]
    simp [Vals3.runPart]
  · have h0 := h 0
    have hv1 : (mkIn4Pi K P X (GnRun hd0 0 (0, 0, 0)) (valsOne m 0 (Hid2.Hid0 X.toV2) Tag V)
        (fun _ => {0})).toIn2.val p (sentW0 hd0) η 0 = 1 := by
      show Vals2.val K X.toV2 ((valsOne m 0 (Hid2.Hid0 X.toV2) Tag V).toVals2 P.G) p (sentW0 hd0)
        η 0 = 1
      rw [hval, hO, hz]
      simp [Vals3.runPart]
    rw [hv1] at h0
    have h1 : ((AH.cstar d)⁻¹ - 1 : ℝ) = 1 := by exact_mod_cast h0.symm
    unfold AH.cstar at h1
    rw [inv_inv] at h1
    have hpos : (0 : ℝ) < ((d : ℝ) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    linarith

end CritFPTAS.SC.KID
