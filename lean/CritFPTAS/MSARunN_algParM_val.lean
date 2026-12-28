import CritFPTAS.MSARunDefs
import CritFPTAS.MSAN_coreM_val
import CritFPTAS.LOPercLemmas

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (val_bind' castQ_v addQ_v subQ_v mulQ_v divQ_v pure_v)

/-- RUN-M V12 computes the constants of AlgBridge.lean:94 and AlgTBridge.lean:106. -/
theorem algParM_val_proof (c : AlgConsts) (d n : ℕ) (ε : ℚ) :
    (algParM c d n ε).val =
      (c.s d n ε, c.R d n ε, c.gamma d n ε, c.etaLT d n ε, c.etaCT d n ε, c.steps d n ε) := by
  -- Explicit value rewrites keep the kernel from comparing time fields (HCArith.lean:50).
  simp only [algParM, val_bind', castQ_v, addQ_v, subQ_v, mulQ_v, divQ_v, powQ_val,
    MSA.N.lamcQM_val, LOPerc.minQM_val, ceilQ, val_charge, pure_v]
  simp only [AlgConsts.s, AlgConsts.R, AlgConsts.gamma, AlgConsts.etaLT, AlgConsts.etaCT,
    AlgConsts.steps, AlgConsts.xi, AlgConsts.B, AlgConsts.delta, AlgConsts.eta, AlgConsts.M,
    qdQ, one_div, LOPerc.minQ, min_def_lt]

end CritFPTAS.MSARun
