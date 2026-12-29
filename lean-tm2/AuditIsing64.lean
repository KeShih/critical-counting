import Ising64
import Lean.Util.CollectAxioms

/-! Validate the quantifiers and audit the entire import closure of the bit cost proof. -/
open Lean
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open FPTASBoth.Ising FPTASBoth.Ising.Explicit

example :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let rows := (simpleEdges G).map (row β)
      let z := charged n rows ε
      0 < Paper.partition G β ∧
      |(z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 8*(inputBits n rows ε:ℝ) + C*((n:ℝ)/ε)^64 :=
  FPTASBoth.Ising.Explicit.bit_operations

example :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let l := tape n ((simpleEdges G).map (row β)) ε
      let z := readAndRun l
      0 < Paper.partition G β ∧
      |(z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 36*(l.length:ℝ) + C*((n:ℝ)/ε)^64 :=
  FPTASBoth.Ising.Explicit.binary_bit_operations

example :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (ε : ℚ), 1 ≤ n → 3 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2)) →
      0 < ε → ε ≤ 1 →
      let l := tape n ((simpleEdges G).map (row β)) ε
      let z := binaryEvaluator l
      0 < Paper.partition G β ∧
      z.val = valueField (outputValue z.val) ∧
      |(outputValue z.val:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) ∧
      (z.time:ℝ) ≤ 36*(l.length:ℝ) + C*((n:ℝ)/ε)^64 :=
  FPTASBoth.Ising.Explicit.exponent_64

#check FPTASBoth.Ising.Explicit.exponent_64
#print axioms FPTASBoth.Ising.Explicit.exponent_64
#check FPTASBoth.Ising.Explicit.binary_bit_operations
#check FPTASBoth.Ising.Explicit.bit_operations
#print axioms FPTASBoth.Ising.Explicit.scanM_time
#print axioms FPTASBoth.Ising.Explicit.rounded_error
#print axioms FPTASBoth.Ising.Explicit.accuracy
#print axioms FPTASBoth.Ising.Explicit.innerM_val
#print axioms FPTASBoth.Ising.Explicit.innerM_bound
#print axioms FPTASBoth.Ising.Explicit.charged_val
#print axioms FPTASBoth.Ising.Explicit.graph_time
#print axioms FPTASBoth.Ising.Explicit.work_64
#print axioms FPTASBoth.Ising.Explicit.bit_operations
#print axioms CriticalCounting.Threshold.Spin.Fast.Meter.batchM_time
#print axioms CriticalCounting.Threshold.Spin.Fast.Meter.kernel_bounds
#print axioms CriticalCounting.Threshold.Spin.Fast.Meter.stageM_bound
#print axioms CriticalCounting.Threshold.Spin.Fast.Meter.normalizedM_bound

#print axioms FPTASBoth.Ising.Explicit.binary_bit_operations
#print axioms FPTASBoth.Ising.Explicit.parseM_val
#print axioms FPTASBoth.Ising.Explicit.parseM_time
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``FPTASBoth.Ising.Explicit.exponent_64,
    ``FPTASBoth.Ising.Explicit.parseM_time,
    ``FPTASBoth.Ising.Explicit.parseM_val,
    ``FPTASBoth.Ising.Explicit.binary_bit_operations,
    ``FPTASBoth.Ising.Explicit.scanM_time,
    ``FPTASBoth.Ising.Explicit.rounded_error,
    ``FPTASBoth.Ising.Explicit.accuracy,
    ``FPTASBoth.Ising.Explicit.innerM_val,
    ``FPTASBoth.Ising.Explicit.innerM_bound,
    ``FPTASBoth.Ising.Explicit.charged_val,
    ``FPTASBoth.Ising.Explicit.graph_time,
    ``FPTASBoth.Ising.Explicit.work_64,
    ``FPTASBoth.Ising.Explicit.bit_operations,
    ``CriticalCounting.Threshold.Spin.Fast.Meter.batchM_time,
    ``CriticalCounting.Threshold.Spin.Fast.Meter.kernel_bounds,
    ``CriticalCounting.Threshold.Spin.Fast.Meter.stageM_bound,
    ``CriticalCounting.Threshold.Spin.Fast.Meter.normalizedM_bound]
  for n in targets do
    let ax ← collectAxioms n
    unless ax == allowed do throwError "Unexpected axioms for {n} {ax}"
  let mut total := 0
  let mut added := 0
  let mut proved := 0
  let mut full := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let r := env.header.moduleNames[idx.toNat]!.getRoot
    unless r == `Ising64 || r == `DegreeFree || r == `FPTASBoth || r == `CriticalCounting || r == `CritFPTAS do
      continue
    if let .axiomInfo _ := ci then throwError "Unexpected postulate {n}"
    let ax ← collectAxioms n
    unless ax.all (fun a => allowed.contains a) do throwError "Extra axioms for {n} {ax}"
    total := total + 1
    if r == `Ising64 then
      added := added + 1
      if ci.isTheorem then
        proved := proved + 1
        if ax == allowed then full := full + 1
  unless total > added && proved > 0 do throwError "Incomplete imports"
  IO.println s!"ISING64 declarations={total} ising64={added} theorems={proved} full={full}"
  IO.println s!"AUDIT targets={targets.size} unexpected=0"
