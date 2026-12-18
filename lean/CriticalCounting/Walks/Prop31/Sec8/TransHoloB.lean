import CriticalCounting.Walks.Prop31.Sec8.TransOff
import CriticalCounting.Walks.Prop31.Sec8.HoloSecant
import CriticalCounting.Walks.Prop31.Sec8.HoloAnalytic

/-!
# Sec8/TransHoloB: the hypothesis `HoloB` (S8.3(g)) discharged from sub-lane Holo

Lane L8, sub-task "transverse". Blueprint B3 S8.3(g): "`b_i` extends holomorphically and boundedly
to a fixed complex tube `𝒰_2` about `Box²`."

Sub-lane Holo (`HoloSecant.lean`) constructs the complex chord slopes
`Holo.bC d y y' i = ∫₀¹ slopeC(y + t(y' − y)) i dt`, proves complex differentiability on
`OS d ×ˢ OS d` (`OS d` the open tube of width `r1 d` about `[0,2]^d`, `HoloSlope.lean`) and real
agreement with `secant` (`bC_ofReal`); `HoloAnalytic.lean` proves holomorphic ⇒ analytic in
several variables. Here we transport these to the pair encoding `Fin (d+d)` of `TransHolo.lean`:

* `bCm d i ζ = Holo.bC d (ζ ∘ castAdd) (ζ ∘ natAdd) i`, width `rB d = r1 d / 2`;
* **`holoB_bCm`**: `HoloB (bCm d) (rB d) (MB d)` for a fixed bound `MB d` (compactness).

Hence `HoloB` is no longer an open hypothesis: every theorem of `TransOff`/`TransSize`/`TransWin`
taking `hb : HoloB bC r M` can be used with `hb := holoB_bCm d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ}

/-- The two blocks of a point of `ℂ^{d+d}`. -/
def splitL (d : ℕ) : (Fin (d + d) → ℂ) →L[ℂ] Holo.PP d :=
  (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (d + d) => ℂ) (Fin.castAdd d k)).prod
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (d + d) => ℂ) (Fin.natAdd d k))

lemma splitL_apply (ζ : Fin (d + d) → ℂ) :
    splitL d ζ = (fun k => ζ (Fin.castAdd d k), fun k => ζ (Fin.natAdd d k)) := rfl

/-- The complex chord slopes in the pair encoding. -/
def bCm (d : ℕ) (i : Fin d) (ζ : Fin (d + d) → ℂ) : ℂ :=
  Holo.bC d (fun k => ζ (Fin.castAdd d k)) (fun k => ζ (Fin.natAdd d k)) i

/-- The tube width `r1/2`. -/
def rB (d : ℕ) : ℝ := Holo.r1 d / 2

lemma rB_pos (d : ℕ) : 0 < rB d := half_pos (Holo.r1_pos d)

/-- The open domain of `bCm`. -/
def UB (d : ℕ) : Set (Fin (d + d) → ℂ) := splitL d ⁻¹' (Holo.OS d ×ˢ Holo.OS d)

lemma isOpen_UB (d : ℕ) : IsOpen (UB d) :=
  ((Holo.isOpen_OS d).prod (Holo.isOpen_OS d)).preimage (splitL d).continuous

lemma polyRect_sub_UB (d : ℕ) : polyRect (lo2 d) (hi2 d) (rB d) ⊆ UB d := by
  intro ζ hζ
  have hlt : rB d < Holo.r1 d := by unfold rB; linarith [Holo.r1_pos d]
  rw [UB, Set.mem_preimage, splitL_apply]
  refine ⟨Holo.polyRect_subset_oTube _ _ hlt fun k => ?_,
    Holo.polyRect_subset_oTube _ _ hlt fun k => ?_⟩
  · have := hζ (Fin.castAdd d k)
    simp only [lo2, hi2] at this
    simpa only [Holo.lo0, Holo.hi2] using this
  · have := hζ (Fin.natAdd d k)
    simp only [lo2, hi2] at this
    simpa only [Holo.lo0, Holo.hi2] using this

lemma differentiableOn_bCm (i : Fin d) : DifferentiableOn ℂ (bCm d i) (UB d) := by
  have h := (Holo.differentiableOn_bC d i).comp (splitL d).differentiableOn
    (fun ζ (hζ : ζ ∈ UB d) => hζ)
  refine h.congr fun ζ _ => ?_
  rw [Function.comp_apply, splitL_apply]
  rfl

lemma analyticOnNhd_bCm (i : Fin d) : AnalyticOnNhd ℂ (bCm d i) (UB d) :=
  Holo.analyticOnNhd_of_differentiableOn (isOpen_UB d) (differentiableOn_bCm i)

lemma exists_MB (d : ℕ) : ∃ M, ∀ i : Fin d, ∀ ζ ∈ polyRect (lo2 d) (hi2 d) (rB d), ‖bCm d i ζ‖ ≤ M := by
  have h : ∀ i : Fin d, ∃ M, ∀ ζ ∈ polyRect (lo2 d) (hi2 d) (rB d), ‖bCm d i ζ‖ ≤ M := fun i =>
    Holo.exists_bound_polyRect _ _ _
      ((differentiableOn_bCm i).continuousOn.mono (polyRect_sub_UB d))
  choose M hM using h
  exact ⟨∑ i, |M i|, fun i ζ hζ => (hM i ζ hζ).trans ((le_abs_self _).trans
    (single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_univ i)))⟩

/-- The fixed bound of the complex chord slopes on the tube. -/
def MB (d : ℕ) : ℝ := Classical.choose (exists_MB d)

lemma bCm_pr2 (i : Fin d) (y y' : Fin d → ℝ) :
    bCm d i (pr2 y y') = (AngularLoss.RealPair.secant y y' i : ℂ) := by
  have e1 : (fun k => pr2 y y' (Fin.castAdd d k)) = Holo.ofRealV y := by
    funext k; rw [pr2_left]; rfl
  have e2 : (fun k => pr2 y y' (Fin.natAdd d k)) = Holo.ofRealV y' := by
    funext k; rw [pr2_right]; rfl
  unfold bCm
  rw [e1, e2, Holo.bC_ofReal]

/-- **S8.3(g) in the form `HoloB`** (from sub-lane Holo). -/
theorem holoB_bCm (d : ℕ) : HoloB (bCm d) (rB d) (MB d) where
  r_pos := rB_pos d
  holo := ⟨UB d, isOpen_UB d, polyRect_sub_UB d, fun i => analyticOnNhd_bCm i⟩
  bound := Classical.choose_spec (exists_MB d)
  real i y y' _ _ := bCm_pr2 i y y'

end CriticalCounting.Walks.Prop31.Sec8
