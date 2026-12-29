import CritFPTAS.SCB25XDefs

/-!
# SC-B25 addendum node `robs_split` (`interpolation.md:91`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- Proof of node `robs_split` (`interpolation.md:91`). -/
theorem robs_split_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (Robs P w : ℝ) = rObsB P t w + P.bareCloseInd 2 t w := by
  classical
  let g : ∀ {t : ℕ}, Word d t → ℕ → ℝ := fun {t} w s =>
    if h : s ≤ t then P.bareCloseInd 2 s (wordPref w s h) else 0
  have hR : ∀ {t : ℕ} (w : Word d t), (Robs P w : ℝ) = ∑ s ∈ range (t + 1), g w s := by
    intro t w
    unfold Robs
    push_cast
    rw [← Finset.sum_attach (range (t + 1)) (fun s => g w s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : s.1 ≤ t := Nat.lt_succ_iff.mp (mem_range.mp s.2)
    simp only [g, dif_pos hs, DirectedProblem.bareCloseInd]
  have htail : ∀ {t : ℕ} (w : Word d (t + 1)) (s : ℕ) (h : s ≤ t),
      wordPref w s (by omega) = wordPref (Fin.tail w) s h := by
    intro t w s h
    funext i
    simp only [wordPref, Fin.tail]
    congr 1
    ext
    simp
    omega
  have hA : ∀ (t : ℕ) (w : Word d t), (P.bareRun w).isSome = true →
      ∑ s ∈ range t, g w s = rObsB P t w := by
    intro t
    induction t with
    | zero => intro w _; simp [rObsB, cumSum]
    | succ t ih =>
      intro w hw
      have hwt : (P.bareRun (Fin.tail w)).isSome = true := by
        have e : P.bareRun w = (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) := rfl
        rw [e] at hw
        cases h : P.bareRun (Fin.tail w) with
        | none => rw [h] at hw; simp at hw
        | some _ => rfl
      rw [sum_range_succ]
      have h1 : ∑ s ∈ range t, g w s = ∑ s ∈ range t, g (Fin.tail w) s := by
        refine sum_congr rfl fun s hs => ?_
        have hs' : s ≤ t := (mem_range.mp hs).le
        simp only [g, dif_pos hs', dif_pos (show s ≤ t + 1 by omega)]
        rw [htail w s hs']
      have h2 : g w t = P.bareCloseInd 2 t (Fin.tail w) := by
        simp only [g, dif_pos (show t ≤ t + 1 by omega)]
        rw [htail w t le_rfl, wordPref_self]
      rw [h1, ih (Fin.tail w) hwt, h2]
      unfold rObsB
      simp only [cumSum]
      rw [if_pos (show P.bareLiveP t (Fin.tail w) from hwt)]
  rw [hR w, sum_range_succ, hA t w hw]
  simp only [g, dif_pos le_rfl, wordPref_self]

end CritFPTAS.SCB25
