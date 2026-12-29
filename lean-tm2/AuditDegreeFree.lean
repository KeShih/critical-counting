import DegreeFree
import DegreeFree.GraphWalk
import DegreeFree.Threshold.Accuracy
import DegreeFree.Threshold.Cost
import DegreeFree.Threshold.Tail
import Lean.Util.CollectAxioms

/-! Check the public quantifiers explicitly and audit the imported declarations. -/
open Lean Turing Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open FPTASBoth.Ising

example :
    ∃ f : Input → ℚ,
      (∃ M : TM2ComputableInPolyTime encInput encRat f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ Δ : ℕ, 3 ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ) (q : ℕ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        1 ≤ q → 0 < Paper.partition G β ∧
          |(f (ofGraph G β q) : ℝ) / Paper.partition G β - 1| ≤ 1 / (q : ℝ) :=
  FPTASBoth.Ising.Uniform.degree_free

#check FPTASBoth.Ising.Uniform.degree_free
#check FPTASBoth.Ising.Uniform.relative_error
#print axioms FPTASBoth.Ising.Uniform.run_correct
#print axioms FPTASBoth.Ising.Uniform.run_poly
#print axioms FPTASBoth.Ising.Uniform.finite_machine
#print axioms FPTASBoth.Ising.Uniform.degree_free
#print axioms FPTASBoth.Ising.Uniform.graph_time
#print axioms FPTASBoth.Ising.Uniform.relative_error

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[``FPTASBoth.Ising.Uniform.run_correct, ``FPTASBoth.Ising.Uniform.run_poly,
    ``FPTASBoth.Ising.Uniform.finite_machine, ``FPTASBoth.Ising.Uniform.degree_free,
    ``FPTASBoth.Ising.Uniform.graph_time, ``FPTASBoth.Ising.Uniform.relative_error]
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
    unless r == `DegreeFree || r == `FPTASBoth || r == `CriticalCounting || r == `CritFPTAS do
      continue
    if let .axiomInfo _ := ci then throwError "Unexpected postulate {n}"
    let ax ← collectAxioms n
    unless ax.all (fun a => allowed.contains a) do throwError "Extra axioms for {n} {ax}"
    total := total + 1
    if r == `DegreeFree then
      added := added + 1
      if ci.isTheorem then
        proved := proved + 1
        if ax == allowed then full := full + 1
  unless total > added && proved > 0 do throwError "Incomplete imports"
  IO.println s!"ISING declarations={total} degreeFree={added} theorems={proved} full={full}"
  IO.println s!"AUDIT targets={targets.size} unexpected=0"
