import CritFPTAS.SCArmsFinal
import CritFPTAS.SCForestFinal
import CritFPTAS.SCObsFinal

/-!
# SC-ARMS with its interface hypotheses discharged (coordinator integration glue)

`SCArmsFinal` proves the three SC-ARMS targets from the SC-FOREST bundle (`SCForest.ForestBundleStmt`)
and the SC-OBS exponential moment (`SCArms.ObsO1ExpStmt`, verbatim `SCObs.obs_O1_exp`). Both upstream
lines are in the root, so the hypotheses are discharged here by the proved theorems
`SCForest.forest_bundle` and `SCObs.obs_O1_exp`.
-/

namespace CritFPTAS.SCArms

/-- arms.md (S3), (S9) on an active set Y′ (merge M-10), unconditional. -/
theorem arms_integrated {d : ℕ} (hd : 2 ≤ d) : ArmsStmt d :=
  arms_bundle hd (SCForest.forest_bundle hd) (fun C₀ => SCObs.obs_O1_exp hd C₀)

/-- sparse.md (S3), (S9) verbatim (the case Y′ = Y), unconditional. -/
theorem sparse_integrated {d : ℕ} (hd : 2 ≤ d) : SparseS9Stmt d :=
  sparse_S3_S9 hd (SCForest.forest_bundle hd) (fun C₀ => SCObs.obs_O1_exp hd C₀)

/-- WJ §3.1 Lemma G12 (i) (consumer chain (R8)), unconditional. -/
theorem g12_integrated {d : ℕ} (hd : 2 ≤ d) : ArmsG12Stmt d :=
  arms_G12 hd (SCForest.forest_bundle hd) (fun C₀ => SCObs.obs_O1_exp hd C₀)

end CritFPTAS.SCArms
