import CriticalCounting.HardCore.Forecast.CellSites
import CriticalCounting.HardCore.Forecast.PositiveSlots

/-!
# Preserving the true grid dart and every actual move under the tilt

A positive tilted slot word has the same observed dart list as a positive
passing atom, simultaneously on the entire closed span of real steps.
Extra padded slots are not treated as distinct physical paths.

Integration notes (review 2026-12-13, accept with caveats). Darts are nominal (nomDecode, no erasure). `0 < passing` implies the unary screen only when the cell's pass mass is positive: screenLaw falls back to the raw block law at zero screen mass. Support/identification half of Appendix E step 13 for one cell.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-tilted-atom (sha256 7b7c9208...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse.Trail

open Finset Seeds ForecastLayers ForecastLayers.Dyadic Chronology Branch Branch.Physical
  PortNumbering
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (padExp t)) (c : Coarse P s t r)
  (j : Fin (cells r)) (E : Extra P s t r)

omit [DecidableRel G.Adj] in
theorem tilted_atom {v : RawWord.Draw d t r j}
    (hv : 0 < RawWord.tilted P s t r (rep P s t r c) j (passTest P s t r E c) v) :
    ∃ u, 0 < passing P s t r E c j u ∧
      RawWord.observed P s t r (rep P s t r c) j u =
        RawWord.rawView P t r j (RawWord.anchor P s t r (rep P s t r c) j) v ∧
      ∀ i ≤ span t (origin r j) (2^(r.val+1)),
        P.nomPathRec (RawWord.anchor P s t r (rep P s t r c) j) v i =
          cellDarts P s t r c j u i := by
  have hμ : ∀ i u, 0 ≤ passing P s t r E c i u :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  unfold RawWord.tilted at hv
  obtain ⟨u,hu,he⟩ := RawWord.tilt_witness hv
  refine ⟨u,lt_of_le_of_ne (hμ j u) (Ne.symm hu),he,?_⟩
  intro i hi
  have hI := hi.trans (min_le_left _ _)
  have h := congrFun he (⟨i,Nat.lt_succ_of_le hI⟩ : Fin (2^(r.val+1)+1))
  change cellDarts P s t r c j u i =
    P.nomPathRec _ v (min i (span t (origin r j) (2^(r.val+1)))) at h
  rw [min_eq_left hi] at h
  exact h.symm

end CriticalCounting.ForecastSwap.LiftedPulse.Trail
