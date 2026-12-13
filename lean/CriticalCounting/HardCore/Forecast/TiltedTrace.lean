import CriticalCounting.HardCore.Forecast.TiltedAtom

/-!
# One trajectory witness for both geometrical and ordered-emission tests

Integration notes (review 2026-12-13, accept with caveats). Both sides are nominal: `cellSites` is the vertex list of the nominal decoded path, so 'physical vertex words' in the handoff note means nominal ones; no erasure or legality content. The TiltedAtom caveat on zero pass mass carries over.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-tilted-trace (sha256 35aa94c2...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse.Trail

open Finset Seeds ForecastLayers.Dyadic Chronology Branch Branch.Physical
  PortNumbering RawWord Scored.AllStart
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (padExp t)) (c : Coarse P s t r)
  (j : Fin (cells r)) (E : Extra P s t r)

def rawSites (v : Draw d t r j) : List V :=
  if origin r j < t then
    vertices s.x (live t (origin r j) (2^(r.val+1)))
      (P.nomPathRec (anchor P s t r (rep P s t r c) j) v)
  else []

omit [DecidableRel G.Adj] in
theorem tilted_trace {v : Draw d t r j}
    (hv : 0 < tilted P s t r (rep P s t r c) j (passTest P s t r E c) v) :
    ∃ u, 0 < passing P s t r E c j u ∧
      rawSites P s t r c j v = cellSites P s t r c j u ∧
      wordList P t r j (anchor P s t r (rep P s t r c) j) v = ordered P s t r c j u ∧
      (wordList P t r j (anchor P s t r (rep P s t r c) j) v).toFinset =
        Scored.wordsAt P s t r c j u ∧
      (∀ i ≤ span t (origin r j) (2^(r.val+1)),
        P.nomPathRec (anchor P s t r (rep P s t r c) j) v i = cellDarts P s t r c j u i) := by
  obtain ⟨u,hu,he,hi⟩ := tilted_atom P s t r c j E hv
  have hw : wordList P t r j (anchor P s t r (rep P s t r c) j) v =
      ordered P s t r c j u := by
    rw [← observed_list P s t r c j u, he]
    exact (raw_list P t r j _ _).symm
  refine ⟨u,hu,?_,hw,?_,hi⟩
  · unfold rawSites
    split_ifs with h
    · rw [clip_local P s t r c j u h]
      apply List.map_congr_left
      intro i hz
      rw [hi i (Nat.le_of_lt_succ (List.mem_range.mp hz))]
    · simp [cellSites,clip,h]
  · rw [hw]
    exact ordered_set P c j u

end CriticalCounting.ForecastSwap.LiftedPulse.Trail
