import CritFPTAS.KIDDefs

/-!
# Node proof `pivots_w2_layer` (`KIDN_pivots_w2_layer`)

Proves `KIDNodes.pivots_w2_layer` verbatim by induction on the execution fuel.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Summing over filtered options discards the `none` entries (`SCPhiWords.lean:531`). -/
private lemma sum_filterMap_options {α M : Type*} [AddCommMonoid M] (l : List (Option α))
    (f : α → M) :
    ((l.filterMap id).map f).sum =
      (l.map fun o => match o with | none => 0 | some a => f a).sum := by
  induction l with
  | nil => simp
  | cons o l ih =>
      cases o with
      | none => simpa using ih
      | some a => simpa using congrArg (fun s : M => f a + s) ih

/-- Summation commutes with flattening and filtering lists (`SCPhiWords.lean:531`). -/
private lemma sum_filterMap_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α)
    (F : α → List (Option β)) (f : β → M) :
    (((l.flatMap F).filterMap id).map f).sum =
      (l.map fun a => ((F a).filterMap id).map f |>.sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simpa using congrArg (fun s : M => (((F a).filterMap id).map f).sum + s) ih

/-- Gibbs preservation at every stage gives the same sum over all execution leaves (`words.md:47`). -/
private lemma exec_gibbs_sum {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    {K : PhiConst2} {P : DirectedProblem V d} {w : Word d t} {X : Hid3.HidIdx3 V d}
    (L : LayerData K P w X) (hg : 2 ≤ K.g) (hstage : L.StageGibbsIface) (u : Fin 3 → ℂ) :
    ∀ (n : ℕ) (src c : List (Item d)), InitOK K.g K.c1WL src → Reach K.g src c → pot c ≤ n →
      (∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ c) =
        (((exec K.g n c).filterMap id).map fun f =>
          ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ f).sum := by
  intro n
  induction n with
  | zero =>
      intro src c _ _ _
      simp [exec]
  | succ n ih =>
      intro src c hsrc hr hpn
      by_cases hu : unfinishedAny c = true
      · rw [hstage u c (lemmaI hsrc hg hr) hu]
        simp only [exec, if_pos hu]
        rw [sum_filterMap_flatMap, sum_filterMap_options]
        apply congrArg List.sum
        apply List.map_congr_left
        intro o ho
        cases o with
        | none => simp
        | some c' =>
            simp only
            have hpot : pot c' < pot c := lemmaT_pot hsrc hg hr ho
            have hle : pot c' ≤ n := by omega
            exact ih src c' hsrc (Reach.tail hr ho) hle
      · have hu' : unfinishedAny c = false := Bool.eq_false_of_not_eq_true hu
        simp [exec, hu']

/-- Route 0→1: pivots §4 grouping and one-stage Gibbs preservation give (W2) exactness (`pivots.md:20–27`, `words.md:47`). -/
theorem pivots_w2_layer_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ)
    (ht : 1 ≤ t) (w : Word d t) (hbare : (P.bareRun w).isSome) (ρ : Fin t → Fin m)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (L : LayerData K P w X)
    (hpiv : L.PivotsGroupIface Qd R ρ Gn) (hstage : L.StageGibbsIface) (u : Fin 3 → ℂ) :
    AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) = L.layer1 Gn u := by
  classical
  have hg : 2 ≤ K.g := by
    have hg6 : 6 ≤ K.g := hK.v1.1
    omega
  have hC : AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
      ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * cPolAt P Qd R w ρ u σ := by
    simp [AH.evalC3, AH.Cpoly, Nat.ne_of_gt ht, hbare, cPolAt, map_sum, map_mul,
      Finset.mul_sum]
  rw [hC]
  calc
    (∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * cPolAt P Qd R w ρ u σ) =
        ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) *
          ∑ src ∈ Gn.orig, L.cfgVal u σ src := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [hpiv.2 u σ hσ]
    _ = ∑ σ ∈ indepSets P.G P.S, ∑ src ∈ Gn.orig,
          (AH.gibbsW P σ : ℂ) * L.cfgVal u σ src := by
      simp_rw [Finset.mul_sum]
    _ = ∑ src ∈ Gn.orig, ∑ σ ∈ indepSets P.G P.S,
          (AH.gibbsW P σ : ℂ) * L.cfgVal u σ src := Finset.sum_comm
    _ = ∑ src ∈ Gn.orig, (((finals K.g src).filterMap id).map fun f =>
          ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ f).sum := by
      refine Finset.sum_congr rfl fun src hsrc => ?_
      exact exec_gibbs_sum L hg hstage u (pot src) src src (hpiv.1 src hsrc) Reach.refl le_rfl
    _ = L.layer1 Gn u := rfl

end CritFPTAS.SC.KID
