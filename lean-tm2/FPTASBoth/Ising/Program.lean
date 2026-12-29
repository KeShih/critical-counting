import FPTASBoth.Ising.DP.SpliceStep
import FPTASBoth.Ising.DP.GramPoly

/-! One raw step for any pair of darts and any current mixture. The stored
next level is read at the second dart. Both loops use the same setup. -/
open Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Table

namespace FPTASBoth.Ising

namespace DP

def advance (Δ : ℕ) (x : IterInput) : Mix Dart :=
  reduceMix Δ (pairSetup x.1) x.1.1.1.2.1 (candidates Δ x)

theorem advance_poly (Δ : ℕ) : ComputableInPolyTime (advance Δ) encIterInput encMix := by
  have hp := ComputableInPolyTime.fst encPair encMix
  exact reduceMix_poly Δ (pairSetup_poly.comp hp) hp.fst'.fst'.snd'.fst' (candidates_poly Δ)

theorem advance_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) (z : Iteration Δ) :
    advance Δ (iterInput hΔ z) = iterResult hΔ z := by
  let p := z.val.1
  let j := p.1.1.val.1
  let h := p.1.1.val.2
  rw [advance,candidates_eq]
  change reduceMix Δ (setup Δ j.val) h (packMix (actualCandidates hΔ z)) =
    packMix (continuation hΔ p (z.val.2+1))
  rw [reduceMix_eq hΔ j,continuation,iterU]
  rfl

theorem iteration {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Realize encIterInput (iterInput hΔ) encMix (iterResult hΔ) :=
  ⟨advance Δ,advance_poly Δ,advance_eq hΔ⟩

end DP

theorem program (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ComputableInPolyTime (algorithm Δ) encInput encRat :=
  algorithm_poly hΔ (rawInsert_poly_of_markedTable hΔ
    (DP.markedTable_of_row hΔ (DP.row_of_pair hΔ
      (DP.pair_of_iteration hΔ (DP.iteration hΔ)))))

#print axioms DP.advance_eq
#print axioms DP.iteration
#print axioms program
end FPTASBoth.Ising
