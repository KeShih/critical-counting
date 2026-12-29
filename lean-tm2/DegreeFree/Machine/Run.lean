import DegreeFree.Machine.Read
import DegreeFree.Ising.Correct
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-! The executable function evaluates each insertion once. The machine
and its time polynomial are fixed before choosing a degree bound. -/
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.Uniform

theorem value_poly : ComputableInPolyTime value encInput encRat := by
  obtain ⟨E⟩ := engine_exists
  obtain ⟨p,hp,he⟩ := Job.realize_ratio E
  have hl := ComputableInPolyTime.range.comp (length_list' rows_poly)
  have hv := rat_prod.comp (mapWith hp id' hl)
  refine hv.of_enc_eq fun x => congrArg encRat ?_
  change value x = ((List.range x.2.1.length).map fun i => p (x,i)).prod
  rw [value,CriticalCounting.Threshold.Spin.normalized,Fin.prod_univ_def]
  exact congrArg List.prod (map_range_fin _ _ _ (fun i => (he ⟨x,i⟩).symm))

theorem run_poly : ComputableInPolyTime run encInput encRat :=
  rat_mul' factor_poly value_poly

theorem finite_machine :
    ∃ M : TM2ComputableInPolyTime encInput encRat run, ∀ k, Finite (M.tm.Γ k) :=
  run_poly.exists_tm2ComputableInPolyTime

/-- A single deterministic finite-alphabet machine works throughout the
closed critical interval, including for degree bounds growing with n. -/
theorem degree_free :
    ∃ f : Input → ℚ,
      (∃ M : TM2ComputableInPolyTime encInput encRat f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ Δ : ℕ, 3 ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ) (q : ℕ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        1 ≤ q → 0 < Paper.partition G β ∧
          |(f (ofGraph G β q) : ℝ) / Paper.partition G β - 1| ≤ 1 / (q : ℝ) := by
  refine ⟨run,finite_machine,?_⟩
  intro Δ hΔ n G _ β q hd hb hq
  exact run_correct G β q hΔ hd hb hq

#print axioms value_poly
#print axioms run_poly
#print axioms finite_machine
#print axioms degree_free
end FPTASBoth.Ising.Uniform
