import CritFPTAS.SCForestForeBase

/-!
# SC-FOREST node [F-FORE] `fore_charged` (obligation `scforest`; round 2: reduced, sorry-free)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:229` (v2), theorem `fore_charged`. Plan
signature (`PlanSigs.lean`): `N.fore_charged hd H_cond_path_mass H_ear_traj H_pref_max`, plus, since
round 2, one more `may_assume` hypothesis `H_fore_det : ForeDetStmt d` (the deterministic half,
proved by the round-2 node [FD-ASM] `N.fore_det`; report `SCFOREST-design.md` §15).

Round 1 left this file partial (1098 lines, sha256
`88de3ad4476428065765820bd5b0ee8f788e8bf6320039b5af9b2a884f6429f5`, one `sorry` in the node
theorem). The round-2 planner moved everything except the node theorem, verbatim, into the sorry-free
module `SCForestForeBase.lean`, and gave the node theorem the hypothesis `H_fore_det`. The body is
the proved reduction `fore_charged_of_det`; this file contains no `sorry`.

At assembly the hypotheses are discharged as `(H_fore_det := N.fore_det hd (H_fore_class :=
N.fore_class hd) (H_fore_f7 := N.fore_f7 hd) (H_fore_paid := N.fore_paid hd) (H_fore_sum :=
N.fore_sum hd) (H_fore_last := N.fore_last hd))` (report §15.5).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

set_option linter.unusedVariables false in
/-- **[F-FORE] The remaining forecasts** (frozen v2, `SCForestNodes.lean:229`, `fore_charged`; plan
signature with the `may_assume` hypotheses). forest.md §2.3: "Call a departure `j` successful if …
(F6) … Only count successful departures with no later successful departure `j'` satisfying
`D=(j'−j)/2>Ah`, where `A` is a large fixed constant. There are at most `2Ah+1` counted successes on
any realized walk. Thus the sum of the conditional probabilities of counted success at each
departure, given its history, is at most `ChZ` … This pays for those ears whose success is counted.
Consider any unpaid ear … (F7) … Thus the total unpaid cost is bounded by
`Σ_{D>Ah} Σ_{0≤a≤(1/2−ε)D+O(h)} C d^{-D+2a+O(h)} W_{⌈3D⌉} ≤ Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}`, where `D`
ranges over positive half-integers and `A` is increased as needed. Combine the two orientations."
With `CORRECTIONS.md` R-P11 (`A` also large enough that `w'` lies beyond `e`).

**Status (round 2): reduced, sorry-free.** The body is `fore_charged_of_det` (the probabilistic half
of §2.3, both orientations, the maximum over scales; `SCForestForeBase.lean`) applied to the
deterministic half `H_fore_det : ForeDetStmt d`, which the round-2 node [FD-ASM] `N.fore_det`
proves from the five frozen sub-statements of `SCForestForeDefs.lean`. `H_ear_traj` is not needed
(`fore_traj` generalizes it); it stays in the plan signature because the frozen generator passes it. -/
theorem fore_charged {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) (H_pref_max : PrefMaxStmt d) (H_fore_det : ForeDetStmt d) :
    ∃ (C₂ : ℝ) (K₁ : ℕ) (ε C' : ℝ) (A₀ : ℕ),
    0 ≤ C₂ ∧ 0 < ε ∧ 0 ≤ C' ∧ ∀ A : ℕ, A₀ ≤ A →
      Charged d (extAdm d) (fun h => (h : ℝ) + 1) (foreRemQ d C₂ K₁ C' ε A) :=
  fore_charged_of_det hd H_cond_path_mass H_pref_max H_fore_det

end N

/-- Task-name alias of the node theorem (`N.fore_charged`, plan signature: the frozen statement with
the `may_assume` hypotheses). -/
theorem fore_charged_proof {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) (H_pref_max : PrefMaxStmt d) (H_fore_det : N.ForeDetStmt d) :
    ∃ (C₂ : ℝ) (K₁ : ℕ) (ε C' : ℝ) (A₀ : ℕ),
    0 ≤ C₂ ∧ 0 < ε ∧ 0 ≤ C' ∧ ∀ A : ℕ, A₀ ≤ A →
      Charged d (extAdm d) (fun h => (h : ℝ) + 1) (foreRemQ d C₂ K₁ C' ε A) :=
  N.fore_charged hd H_cond_path_mass H_ear_traj H_pref_max H_fore_det

end SCForest
end CritFPTAS
