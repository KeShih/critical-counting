import CritFPTAS.SCB25Defs
import CritFPTAS.SCGreenDefs

/-!
# SC-B25 addendum: alignment definitions (`SCB25XDefs`, sorry-free)

Obligation `scb25` (DAG node `SC-B25`), Claude-architect addendum of 2026-12-25 to the agy design
frozen at 06:48 (`SCB25Defs`/`SCB25Nodes`/`SCB25`, sha256 `259720d5…`/`b0eafb2c…`/`fe957400…`, not
edited). Design log: `formalization/reports/SCB25-design.md` §8.

The addendum aligns the frozen SC-B25 objects with three neighbours, without changing any frozen
statement:
* **SC-B26** (frozen 06:47:58): its `R^obs` is `SCB26.rObs P t w = cumSum P.bareLiveP
  (P.bareCloseInd 2) t w` (`SCB26Defs.lean:68`), restated here on root definitions as `rObsB`.
* **D6 v3** (root): `Vals2.pathVtx` is shifted by one (`pathVtx 1 = pathVtx 0`), so
  `Vals2.PathSimple` fails for `t ≥ 1` (proved here: `pathVtx_one_eq_zero`, `not_pathSimple`).
* **The readout consumer** `AH.RDHyps2.kbd` (`AHRDv2Model.lean:156`): its body, verbatim, as
  `KBDBody` (`kbdBody_of_rdHyps2` checks the match by definitional equality).

Reused (exact names): `SCGreen.wpre` (root; equal to `SCB25.wordPref` by `rfl`), `cumSum`,
`DirectedProblem.bareLiveP`, `DirectedProblem.bareCloseInd`, `stepHist`, `AH.pivAt`, `AH.bareAt`,
`SC.Phi.Vals2.pathVtx`, `SC.Phi.Vals2.PathSimple`, `InterpLog.tube`, `AH.liveMass`, `AH.postW`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

section Align

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `wordPref` is the root prefix `SCGreen.wpre` (`SCGreenDefs.lean:191`). -/
theorem wordPref_eq_wpre {t : ℕ} (w : Word d t) (s : ℕ) (hs : s ≤ t) :
    wordPref w s hs = SCGreen.wpre w s hs := rfl

/-- SC-B26's frozen `R^obs` on root definitions, `SCB26.rObs P t w` (`SCB26Defs.lean:68`; `interpolation.md:91`). -/
def rObsB (P : DirectedProblem V d) (t : ℕ) (w : Word d t) : ℝ :=
  cumSum P.bareLiveP (P.bareCloseInd 2) t w

/-- `bareCloseInd` takes values in `[0, 1]` (`ScaleLocal.lean:1171`). -/
theorem bareCloseInd_mem (P : DirectedProblem V d) (r t : ℕ) (w : Word d t) :
    0 ≤ P.bareCloseInd r t w ∧ P.bareCloseInd r t w ≤ 1 := by
  unfold DirectedProblem.bareCloseInd
  split_ifs <;> norm_num

/-- `R^obs` is nonnegative (`interpolation.md:91`). -/
theorem rObsB_nonneg (P : DirectedProblem V d) : ∀ (t : ℕ) (w : Word d t), 0 ≤ rObsB P t w
  | 0, w => by simp [rObsB, cumSum]
  | t + 1, w => by
    have ih := rObsB_nonneg P t (Fin.tail w)
    unfold rObsB at ih ⊢
    simp only [cumSum]
    refine add_nonneg ih ?_
    split_ifs
    · exact (bareCloseInd_mem P 2 t (Fin.tail w)).1
    · exact le_rfl

/-- The bare run of any history of length `0` is the root state (`ScaleLocal.lean:1155`). -/
theorem bareRun_of_fst_eq_zero (P : DirectedProblem V d) (x : Σ t' : ℕ, Word d t') (hx : x.1 = 0) :
    P.bareRun x.2 = some ⟨{P.root}, P.root, none⟩ := by
  obtain ⟨n, w⟩ := x
  simp only at hx
  subst hx
  rfl

/-- D6 v3 path vertices: `pathVtx 1 = pathVtx 0 = root` for `t ≥ 1` (`SCPhi2Vals.lean:248`). -/
theorem pathVtx_one_eq_zero (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (ht : 1 ≤ t) :
    Vals2.pathVtx P w 1 = Vals2.pathVtx P w 0 := by
  have h0 : (0 : ℕ) < t := ht
  have hfst : (stepHist t w (Fin.rev ⟨0, h0⟩)).1 = 0 := by
    rw [stepHist_fst]; simp [Fin.rev]; omega
  have hb : AH.bareAt P w ⟨0, h0⟩ = some ⟨{P.root}, P.root, none⟩ :=
    bareRun_of_fst_eq_zero P _ hfst
  show (if h : 0 < t then AH.pivAt P w ⟨0, h⟩ else P.root) = P.root
  rw [dif_pos h0]
  unfold AH.pivAt
  rw [hb]

/-- D6 v3 `Vals2.PathSimple` is false for every `t ≥ 1` (`SCPhi2Vals.lean:255`). -/
theorem not_pathSimple (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (ht : 1 ≤ t) :
    ¬ Vals2.PathSimple P w := by
  intro h
  have := h 1 0 ht (Nat.zero_le t) (pathVtx_one_eq_zero P w ht)
  omega

/-- `InterpLog.tube` is monotone in the radius (`InterpLog.lean:39`). -/
theorem tube_mono {r r' : ℝ} (h : r ≤ r') : InterpLog.tube r ⊆ InterpLog.tube r' := by
  rintro z ⟨x, hx0, hx1, hz⟩
  exact ⟨x, hx0, hx1, hz.trans h⟩

end Align

/-! ## The readout consumer `RDHyps2.kbd`, verbatim -/

section Consumer

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The body of `AH.RDHyps2.kbd` (`AHRDv2Model.lean:156`; `combination.md:14–17`) for a function `Ψ`. -/
def KBDBody {m t : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
    (Ψ : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ) (ρu ν rv CB : ℝ) (n : ℕ)
    (T : ℝ) : Prop :=
  ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν →
    ∀ v ∈ InterpLog.tube rv,
      ∑ w : Word d t, AH.liveMass (P.toTree hd) w *
          ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Ψ w ρ u z v‖ ^ 2 ≤
        (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2

/-- `KBDBody` at `𝓜.base.phiAt` and `K` is the field `RDHyps2.kbd` (`AHRDv2Model.lean:156`). -/
theorem kbdBody_of_rdHyps2 (hd : 2 ≤ d) {m : ℕ} {P : DirectedProblem V d}
    {Qd : AH.Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    {𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B} {K : AH.RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ}
    {rb bexp n : ℕ} {s T : ℝ} {R : ℕ} (h : AH.RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    KBDBody hd P Qd 𝓜.base.phiAt K.ρu K.ν K.rv K.CB n T :=
  h.kbd

end Consumer

end CritFPTAS.SCB25
