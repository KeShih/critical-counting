import CriticalCounting.HardCore.Forecast.BranchMixed

/-!
# Physical vertex lists under coarse assembly

An active cell keeps both boundary vertices and the intervening
positions up to the true horizon. A wholly padded cell contributes
the empty list. Both facts hold on all nominal inputs, not only
passing atoms or global live trajectories.

Integration notes (review). Status: sound, exact deterministic list bookkeeping, no measure, no cost model.
cellSites c j u is the chronological vertex list of positions origin_j..origin_j+W of the decoded path of replaceBlock (rep c) j u. It is truncated at the horizon t, empty for padded cells (origin_j ≥ t, clip_padded), and has span+1 vertices otherwise (clip_local). It is a function of the tag and block j only. cellSites_assembled (from ScreenedCells.assembled_cell) and cellSites_eq (draw_rep) show that it equals the corresponding segment of every assembled draw and of every original seed.
Closes: a tag-and-block-measurable per-word vertex list, which is the input type for the single-word geometric tests (Geometry's lists). This covers the ScreenedCells/Chronology open item 'identification of good with ... single-word geometric tests' in form only.
Not closed: no screen is defined, its discard on live paths is not bounded, and there is no link to emissions (wordsAt, readList), legality or the passing law.
Caveats:
- At cemetery positions vertices uses the default s.x, a real vertex. The theorems cover such inputs, and 'no default on live draws' is not stated.
- The boundary vertex at origin_{j+1} lies in both cell j and cell j+1, so a per-cell charge of cellSites double-counts boundary sites (at most a factor 2).
- span duplicates RawWordTilt.live (min W (t−a)).
- The module is the vertex analogue of PositiveSlots.observed_list.
The only downstream consumer is the TiltedAtom handoff; no SupportReplay packet exists. The omit at clip_eq was added at integration.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-cell-sites (sha256 07b49ad1...; one omit-lint fix); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse.Trail
open Finset ForecastLayers.Dyadic Chronology Branch Seeds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t))

/-- Chronological vertex list. The arbitrary default is used only off
the legal support in the comparison below. -/
def vertices (z : V) (n : ℕ) (p : ℕ → NState V d) : List V :=
  (List.range (n+1)).map fun i => ((p i).map Prod.fst).getD z

def clip (a W : ℕ) (p : ℕ → NState V d) : List V :=
  ((vertices s.x t p).drop a).take (if a < t then W+1 else 0)

omit [Fintype V] [DecidableEq V] in
private lemma clip_eq {a W : ℕ} {p q : ℕ → NState V d}
    (h : ∀ i ≤ W, p (a+i) = q (a+i)) : clip s t a W p = clip s t a W q := by
  apply List.ext_getElem
  · simp [clip, vertices]
  · intro i hi _
    have hi' := hi.trans_le (List.length_take_le _ _)
    have hiW : i ≤ W := by
      change i < (if a < t then W+1 else 0) at hi'
      split at hi' <;> omega
    simp only [clip, vertices, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range, h i hiW]

def cellSites (c : Coarse P s t r) (j : Fin (cells r)) (u : NomBlocks P s t r j) : List V :=
  clip s t (origin r j) (2^(r.val+1))
    (P.Xs s t (replaceBlock (positions r) (rep P s t r c) j u))

theorem cellSites_assembled (c : Coarse P s t r) (x : Words P s t r)
    (j : Fin (cells r)) :
    cellSites P s t r c j (x j) =
      clip s t (origin r j) (2^(r.val+1)) (P.Xs s t (draw P s t r (rep P s t r c) x)) := by
  exact clip_eq s t (fun i hi => (assembled_cell r (rep P s t r c) x j i hi).symm)

theorem cellSites_eq (σ : P.Sd s t) (j : Fin (cells r)) :
    cellSites P s t r (tag (positions r) σ) j (groups (positions r) σ j) =
      clip s t (origin r j) (2^(r.val+1)) (P.Xs s t σ) := by
  simpa only [draw_rep] using cellSites_assembled P s t r
    (tag (positions r) σ) (groups (positions r) σ) j

variable (c : Coarse P s t r) (j : Fin (cells r)) (u : NomBlocks P s t r j)

def span (t a W : ℕ) : ℕ := min W (t-a)

def cellDarts : ℕ → NState V d :=
  fun i => P.Xs s t (replaceBlock (positions r) (rep P s t r c) j u) (origin r j+i)

theorem clip_local (ha : origin r j < t) :
    cellSites P s t r c j u =
      vertices s.x (span t (origin r j) (2^(r.val+1))) (cellDarts P s t r c j u) := by
  apply List.ext_getElem
  · simp only [cellSites, clip, vertices, span, if_pos ha,
      List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · intro i _ _
    simp only [cellSites, clip, vertices, cellDarts, List.getElem_take,
      List.getElem_drop, List.getElem_map, List.getElem_range]

theorem clip_padded (ha : t ≤ origin r j) :
    cellSites P s t r c j u = [] := by
  simp only [cellSites, clip, if_neg (not_lt_of_ge ha), List.take_zero]

end CriticalCounting.ForecastSwap.LiftedPulse.Trail
