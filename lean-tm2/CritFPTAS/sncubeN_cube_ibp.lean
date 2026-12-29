import CritFPTAS.SCCubeDefsDet
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SNCUBE node `cube_ibp` (obligation `sncube`, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCCube.cube_ibp` (`SCCubeDet.lean:77`, node CUBE-IBP,
frozen round 1; template `cube_ibp_node` in `frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`).
No `may_assume` hypotheses: `cube_ibp_proof` has verbatim the frozen type; `cube_ibp_node` (the
template name used by the assembly draft) is the same theorem.

Source (`proof/projection.md:167`): "On the face of the first coordinate the displacement component
vanishes. … The integral assertion follows by integration by parts."

Proof (Fubini splitting off the coordinate `q`, then the fundamental theorem of calculus on each
line):
* `∫_{[0,1]^Q} ∂_q G = ∫_{Q → ℝ} 1_{[0,1]^Q} ∂_q G` (`integral_indicator`);
* transport along `e = MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (· ≠ q)`, which is
  measure preserving (`measurePreserving_piEquivPiSubtypeProd`), and apply `integral_prod`;
* the inner integral over the one-point-indexed factor `{i // ¬ i ≠ q} → ℝ` becomes a Lebesgue
  integral over `ℝ` (`measurePreserving_funUnique`); the transported point is `update w q t`
  (`symm_split_point`);
* on a line `t ↦ update w q t`: if some other coordinate of `w` is outside `[0,1]` the integrand
  vanishes; otherwise it is `1_{[0,1]}(t) ∂_q G(update w q t)`, whose integral is
  `G(update w q 1) − G(update w q 0) = 0` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, the line
  derivative being `pderiv G q` at the updated point by `Function.update_idem`; both endpoints lie
  on the faces, `hface`).
Integrability: `pderiv G q` is continuous for `C¹` `G` (`continuous_pderiv_one`, the `n = 1` form
of `continuous_pderiv`), hence integrable on the compact cube (`Continuous.integrableOn_Icc`).

Reused (exact names): `CritFPTAS.SCCube.pderiv`, `CritFPTAS.SCCube.unitCube` (SCCubeCalc),
`CritFPTAS.SCCube.pderiv_eq_fderiv` (SCCubeDefsDet; the proof of `continuous_pderiv` is adapted to
`n = 1`); Mathlib `MeasureTheory.measurePreserving_piEquivPiSubtypeProd`,
`MeasureTheory.measurePreserving_funUnique`, `MeasureTheory.MeasurePreserving.integral_comp'`,
`MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.symm`,
`MeasureTheory.integral_prod`, `MeasureTheory.integral_indicator`,
`MeasureTheory.IntegrableOn.integrable_indicator`, `Continuous.integrableOn_Icc`,
`MeasureTheory.integral_Icc_eq_integral_Ioc`, `intervalIntegral.integral_of_le`,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Continuous.intervalIntegrable`,
`ContDiff.differentiable`, `ContDiff.continuous_fderiv`, `hasDerivAt_update`, `Continuous.update`,
`Function.update_idem`, `Function.update_self`, `Function.update_of_ne`,
`Equiv.piEquivPiSubtypeProd_symm_apply`.
-/

namespace CritFPTAS.SCCube

open Finset MeasureTheory

namespace N_cube_ibp

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Partial derivatives of `C¹` functions are continuous (the `n = 1` form of
`continuous_pderiv`). -/
theorem continuous_pderiv_one {F : (Q → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) (e : Q) :
    Continuous (pderiv F e) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h : pderiv F e = fun u => fderiv ℝ F u (Pi.single e 1) :=
    funext fun u => pderiv_eq_fderiv (hd u) e
  rw [h]
  exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

omit [Fintype Q] in
/-- Membership of an updated point in the unit cube. -/
theorem mem_cube_update (w : Q → ℝ) (q : Q) (t : ℝ) :
    Function.update w q t ∈ unitCube Q ↔
      (∀ i, i ≠ q → 0 ≤ w i ∧ w i ≤ 1) ∧ t ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa [Function.update_of_ne hi] using h0 i
    · simpa [Function.update_of_ne hi] using h1 i
    · simpa using h0 q
    · simpa using h1 q
  · rintro ⟨hw, ht0, ht1⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = q
      · subst hi; simpa using ht0
      · simpa [Function.update_of_ne hi] using (hw i hi).1
    · by_cases hi : i = q
      · subst hi; simpa using ht1
      · simpa [Function.update_of_ne hi] using (hw i hi).2

/-- The line derivative of `G` along the coordinate `q` is `pderiv G q` at the updated point. -/
theorem hasDerivAt_line {G : (Q → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) (q : Q) (w : Q → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G (Function.update w q s)) (pderiv G q (Function.update w q t)) t := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => G (Function.update w q s)) t :=
    ((hG.differentiable (by norm_num)) _).comp t (hasDerivAt_update w q t).differentiableAt
  have hp : pderiv G q (Function.update w q t) =
      deriv (fun s : ℝ => G (Function.update w q s)) t := by
    unfold pderiv
    simp only [Function.update_idem, Function.update_self]
  rw [hp]
  exact hd.hasDerivAt

/-- The integral of `1_{[0,1]^Q} ∂_q G` along any line parallel to the `q`-axis vanishes. -/
theorem line_integral_zero (G : (Q → ℝ) → ℂ) (hG : ContDiff ℝ 1 G) (q : Q)
    (hface : ∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0) (w : Q → ℝ) :
    ∫ t : ℝ, (unitCube Q).indicator (pderiv G q) (Function.update w q t) = 0 := by
  by_cases hw : ∀ i, i ≠ q → 0 ≤ w i ∧ w i ≤ 1
  · have hfun : (fun t : ℝ => (unitCube Q).indicator (pderiv G q) (Function.update w q t)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => pderiv G q (Function.update w q t)) := by
      funext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((mem_cube_update w q t).2 ⟨hw, ht⟩)]
      · rw [Set.indicator_of_notMem ht,
          Set.indicator_of_notMem (fun h => ht ((mem_cube_update w q t).1 h).2)]
    have hcont : Continuous (fun t : ℝ => pderiv G q (Function.update w q t)) :=
      (continuous_pderiv_one hG q).comp (continuous_const.update q continuous_id)
    rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_line hG q w t)
        (hcont.intervalIntegrable 0 1)]
    have h1 : G (Function.update w q 1) = 0 :=
      hface _ ((mem_cube_update w q 1).2 ⟨hw, by norm_num⟩) (Or.inr (by simp))
    have h0 : G (Function.update w q 0) = 0 :=
      hface _ ((mem_cube_update w q 0).2 ⟨hw, by norm_num⟩) (Or.inl (by simp))
    simp only [h1, h0, sub_zero]
  · have hz : ∀ t : ℝ, (unitCube Q).indicator (pderiv G q) (Function.update w q t) = 0 :=
      fun t => Set.indicator_of_notMem (fun h => hw ((mem_cube_update w q t).1 h).1) _
    simp only [hz, integral_zero]

/-- `{i // ¬ i ≠ q}` has exactly one element (scoped: it is used only in this file). -/
scoped instance uniqueFiber (q : Q) : Unique {i : Q // ¬ i ≠ q} where
  default := ⟨q, by simp⟩
  uniq := fun ⟨i, hi⟩ => Subtype.ext (by simpa using hi)

omit [Fintype Q] in
/-- The point reassembled from the rest `x` and the fiber value `t` is `update w q t`. -/
theorem symm_split_point (q : Q) (x : {i : Q // i ≠ q} → ℝ) (t : ℝ) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm
        (x, (MeasurableEquiv.funUnique {i : Q // ¬ i ≠ q} ℝ).symm t) =
      Function.update (fun i => if h : i ≠ q then x ⟨i, h⟩ else 0) q t := by
  funext i
  by_cases hi : i = q
  · subst hi
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hi]

end N_cube_ibp

open N_cube_ibp in
set_option maxHeartbeats 650000 in
/-- **Node CUBE-IBP** (`projection.md:167`: "On the face of the first coordinate the displacement
component vanishes. … The integral assertion follows by integration by parts."): a `C¹` function
that vanishes on the two faces `u_q ∈ {0,1}` of the cube has `∫_{[0,1]^Q} ∂_q G = 0`.
Verbatim the frozen type of `CritFPTAS.SCCube.cube_ibp` (`SCCubeDet.lean:77`). -/
theorem cube_ibp_proof {Q : Type*} [Fintype Q] [DecidableEq Q]
    (G : (Q → ℝ) → ℂ) (hG : ContDiff ℝ 1 G) (q : Q)
    (hface : ∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0) :
    ∫ u in unitCube Q, pderiv G q u = 0 := by
  have hmeas : MeasurableSet (unitCube Q) := measurableSet_Icc
  have hint : Integrable ((unitCube Q).indicator (pderiv G q))
      (Measure.pi fun _ : Q => (volume : Measure ℝ)) :=
    ((continuous_pderiv_one hG q).integrableOn_Icc (a := 0) (b := 1)).integrable_indicator hmeas
  rw [← integral_indicator hmeas]
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Q => (volume : Measure ℝ))
    (fun i : Q => i ≠ q)
  have hmps := MeasurePreserving.symm _ hmp
  have h1 := hmps.integral_comp' ((unitCube Q).indicator (pderiv G q))
  have hint' : Integrable (fun z => (unitCube Q).indicator (pderiv G q)
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm z))
      ((Measure.pi fun _ : {i : Q // i ≠ q} => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {i : Q // ¬ i ≠ q} => (volume : Measure ℝ))) :=
    (hmps.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ)
      (fun i : Q => i ≠ q)).symm.measurableEmbedding).2 hint
  have hinner : ∀ x : {i : Q // i ≠ q} → ℝ,
      ∫ y, (unitCube Q).indicator (pderiv G q)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm
            (x, y)) ∂(Measure.pi fun _ : {i : Q // ¬ i ≠ q} => (volume : Measure ℝ)) = 0 := by
    intro x
    have hfUmp := measurePreserving_funUnique (volume : Measure ℝ) {i : Q // ¬ i ≠ q}
    have hfi : (Unique.fintype : Fintype {i : Q // ¬ i ≠ q}) =
        (inferInstance : Fintype {i : Q // ¬ i ≠ q}) :=
      Subsingleton.elim _ _
    rw [hfi] at hfUmp
    have h2 := hfUmp.integral_comp' (fun t => (unitCube Q).indicator (pderiv G q)
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm
        (x, (MeasurableEquiv.funUnique {i : Q // ¬ i ≠ q} ℝ).symm t)))
    simp only [MeasurableEquiv.symm_apply_apply] at h2
    -- Align the two counting instances before forming the line integral.
    have h3 : (∫ y, (unitCube Q).indicator (pderiv G q)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm
            (x, y)) ∂(Measure.pi fun _ : {i : Q // ¬ i ≠ q} => (volume : Measure ℝ))) =
        ∫ t : ℝ, (unitCube Q).indicator (pderiv G q)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q => ℝ) (fun i : Q => i ≠ q)).symm
            (x, (MeasurableEquiv.funUnique {i : Q // ¬ i ≠ q} ℝ).symm t)) := by
      exact h2
    rw [h3]
    simp only [symm_split_point]
    exact line_integral_zero G hG q hface _
  change ∫ u, (unitCube Q).indicator (pderiv G q) u
    ∂(Measure.pi fun _ : Q => (volume : Measure ℝ)) = 0
  rw [← h1, integral_prod _ hint']
  simp only [hinner, integral_zero]

/-- Template form (`plan/SCCubeNodeTemplates.lean`, consumed by the assembly draft
`sncubeFinalDraft.lean` as `cube_ibp_node G hG q hface`); same type as the frozen `cube_ibp`. -/
theorem cube_ibp_node {Q : Type*} [Fintype Q] [DecidableEq Q]
    (G : (Q → ℝ) → ℂ) (hG : ContDiff ℝ 1 G) (q : Q)
    (hface : ∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0) :
    ∫ u in unitCube Q, pderiv G q u = 0 :=
  cube_ibp_proof G hG q hface

end CritFPTAS.SCCube
