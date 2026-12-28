import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCGenAPI

/-!
# SC-OBS (obligation `scobs`): node `o4_pin` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o4_pin).
Frozen statement: `SCObsSubNodes.lean:56` (`CritFPTAS.SCObs.o4_pin : O4PinStmt`), proposition
`O4PinStmt` in the sorry-free `SCObsDefsPlan.lean:220`. May assume: none.

Source (observations.md §2): "`u_i^z(t,h)` for the change of the tilted spin mean at `i` on
observing an occupation at `z`"; `clocks.md` §2: "The ordered path formula gives each contribution
at length `l>0` as the parent variance times the signed product of the successive child
occupancies."

Proof. Write `p = hcOcc` and `Δ = SCGen.opDelta` (`Δ_T(z,i) = [z=i] + p^{T−N[z]}(i) − p^{T−z}(i)`).
* Key identity (`o4_pin_infl_eq`): for `z ∈ T`, `u_i^z = (1 − p_z) Δ_T(z,i)`, from the total
  probability on `σ_z`, `p^T(i) = p_z p^{T−N[z]}(i) + (1 − p_z) p^{T−z}(i)` (`SCGen.occf_total`,
  `i ≠ z`), and directly for `i = z` (both occupancies off their sets vanish). Valid at `p_z = 0`.
* Pinning identity (`o4_pin_cov`): for `z ∈ T`, `p_z u_i^z = p_z(1−p_z)Δ_T(z,i) = Cov(σ_z,σ_i)`
  (`SCGen.covf_eq_one_step`), and the covariance is symmetric; for `z ∉ T` both sides vanish
  (`u_i^z = 0` by definition, `σ_z ≡ 0` on `T`).
* Ordered-path formula: the key identity and `SCGen.opDelta_eq_paths`, with the nonvanishing
  hypothesis `Zf ≠ 0` discharged by `SCGen.one_le_Zf` (`b ≥ 0`).

Bridges `SCClock.hcOcc = SCGen.occf`, `SCClock.hcCov (occ i) (occ j) = SCGen.covf` are the root
lemmas `SCGen.occf_eq_hcOcc`, `SCGen.covf_eq_hcCov` (`SCGenAPI.lean`).

Main theorem `CritFPTAS.SCObs.N.o4_pin` (§11.2 convention); `N.o4_pin_proof` is the same theorem
under the name requested by the prover task. Both have type `O4PinStmt` (verbatim).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph SCClock

/-- At real activities `b ≥ 0` every partition function of an induced subproblem is nonzero
(the hypothesis `hZ` of ORDERED-PATH). -/
theorem o4_pin_hZ {V : Type} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0 :=
  fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb R)).ne'

/-- **Key identity**: for `z ∈ T`, `u_i^z = (1 − p_z) Δ_T(z, i)` (also when `p_z = 0`). -/
theorem o4_pin_infl_eq {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {z : V} (hz : z ∈ T)
    (i : V) :
    inflObs H b T z i = (1 - hcOcc H b T z) * SCGen.opDelta H b T z i := by
  have hZ := o4_pin_hZ H hb T
  unfold inflObs
  rw [if_pos hz]
  simp only [← SCGen.occf_eq_hcOcc]
  unfold SCGen.opDelta
  by_cases hiz : i = z
  · subst hiz
    simp only [↓reduceIte]
    rw [SCGen.occf_of_notMem b SCGen.notMem_delN_self,
      SCGen.occf_of_notMem b (notMem_erase i T)]
    ring
  · rw [if_neg hiz, if_neg (Ne.symm hiz), SCGen.occf_total b hz hiz hZ]
    ring

/-- **Pinning identity**: `p_z u_i^z = Cov(σ_i, σ_z)` (both sides vanish when `z ∉ T`). -/
theorem o4_pin_cov {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z i : V) :
    hcOcc H b T z * inflObs H b T z i = hcCov H b T (occ i) (occ z) := by
  rw [← SCGen.covf_eq_hcCov]
  by_cases hz : z ∈ T
  · have hZ := o4_pin_hZ H hb T
    rw [o4_pin_infl_eq H hb hz i, ← SCGen.occf_eq_hcOcc]
    have hsym : SCGen.covf H b T i z = SCGen.covf H b T z i := by
      unfold SCGen.covf SCGen.occ2f
      have hf : (indepSets H T).filter (fun J => i ∈ J ∧ z ∈ J) =
          (indepSets H T).filter (fun J => z ∈ J ∧ i ∈ J) :=
        filter_congr fun J _ => and_comm
      rw [hf]
      ring
    rw [hsym, SCGen.covf_eq_one_step b hz i hZ]
    unfold SCGen.varf
    ring
  · unfold inflObs
    rw [if_neg hz, mul_zero]
    unfold SCGen.covf
    rw [SCGen.occf_of_notMem b hz, mul_zero, sub_zero]
    unfold SCGen.occ2f
    rw [filter_false_of_mem, sum_empty, zero_div]
    intro J hJ hJz
    exact hz ((SCGen.op_mem_indepSets.1 hJ).1 hJz.2)

/-- **O4-PIN** (observations.md §2: "`u_i^z(t,h)` for the change of the tilted spin mean at `i`
on observing an occupation at `z`"; `clocks.md` §2: "The ordered path formula gives each
contribution at length `l>0` as the parent variance times the signed product of the successive
child occupancies"). Frozen statement `SCObsSubNodes.lean:56`. May assume: none. -/
theorem o4_pin : O4PinStmt := by
  intro V _ _ H _ b hb T z i
  refine ⟨o4_pin_cov H hb T z i, fun ord hord hz => ?_⟩
  rw [o4_pin_infl_eq H hb hz i, SCGen.opDelta_eq_paths b hord hz i (o4_pin_hZ H hb T)]

/-- `o4_pin` under the name requested by the prover task (same type, `O4PinStmt`). -/
theorem o4_pin_proof : O4PinStmt := o4_pin

end CritFPTAS.SCObs.N
