import CritFPTAS.SCProjDefs

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj

variable {n : ℕ}

private theorem condExp_ofReal {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (v : V)
    (g : Ω → ℝ) (ω : Ω) :
    condExp (𝕜 := ℂ) μ s v (fun ω => (g ω : ℂ)) ω =
      (condExp (𝕜 := ℝ) μ s v g ω : ℂ) := by
  simp [condExp_apply]

private theorem meanProj_ofReal {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (g : Ω → ℝ) (ω : Ω) :
    meanProj (𝕜 := ℂ) μ (fun ω => (g ω : ℂ)) ω = (meanProj (𝕜 := ℝ) μ g ω : ℂ) := by
  simp [meanProj_apply]

private theorem poissonOp_ofReal {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (g : Ω → ℝ) (ω : Ω) :
    poissonOp (𝕜 := ℂ) μ s sites (fun ω => (g ω : ℂ)) ω =
      (poissonOp (𝕜 := ℝ) μ s sites g ω : ℂ) := by
  simp [poissonOp_apply, condExp_ofReal]

private theorem poissonTotal_complex_apply {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (g : Ω → ℂ) (ω : Ω) :
    (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ) g ω =
      (((poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
        (fun ω => (g ω).re) ω : ℝ) : ℂ) +
      Complex.I * (((poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
        (fun ω => (g ω).im) ω : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [poissonOp_apply, meanProj_apply, condExp_apply, Finset.mul_sum]

private theorem isUnit_poissonTotal_complex_of_real {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (h : IsUnit (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)) :
    IsUnit (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot'] at h ⊢
  intro g hg
  have hre : (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
      (fun ω => (g ω).re) = 0 := by
    funext ω
    have ha := congrArg Complex.re (congrFun hg ω)
    rw [poissonTotal_complex_apply] at ha
    simpa using ha
  have him : (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
      (fun ω => (g ω).im) = 0 := by
    funext ω
    have ha := congrArg Complex.im (congrFun hg ω)
    rw [poissonTotal_complex_apply] at ha
    simpa using ha
  have hre0 := h _ hre
  have him0 := h _ him
  funext ω
  apply Complex.ext
  · simpa using congrFun hre0 ω
  · simpa using congrFun him0 ω

private theorem not_isUnit_poissonTotal_complex_of_real {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (h : ¬IsUnit (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)) :
    ¬IsUnit (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨g, hg, hg0⟩ := h
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro hinj
  apply hg0
  have hz : (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ)
      ((fun ω => (g ω : ℂ)) : Ω → ℂ) = (0 : Ω → ℂ) := by
    funext ω
    simp only [LinearMap.add_apply, Pi.add_apply, Pi.zero_apply]
    rw [poissonOp_ofReal, meanProj_ofReal]
    have ha := congrFun hg ω
    simp only [LinearMap.add_apply, Pi.add_apply, Pi.zero_apply] at ha
    rw [← Complex.ofReal_add, ha]
    rfl
  have heq := hinj _ hz
  funext ω
  simpa using congrFun heq ω

private theorem poissonSolve_ofReal_of_isUnit {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (hR : IsUnit (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ))
    (hC : IsUnit (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ))
    (g : Ω → ℝ) (ω : Ω) :
    poissonSolve (𝕜 := ℂ) μ s sites (fun ω => (g ω : ℂ)) ω =
      (poissonSolve (𝕜 := ℝ) μ s sites g ω : ℂ) := by
  have eR : (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
      (poissonSolve (𝕜 := ℝ) μ s sites g) = g := by
    exact LinearMap.congr_fun (Ring.mul_inverse_cancel _ hR) g
  have eC : (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ)
      (poissonSolve (𝕜 := ℂ) μ s sites (fun ω => (g ω : ℂ))) = (fun ω => (g ω : ℂ)) := by
    exact LinearMap.congr_fun (Ring.mul_inverse_cancel _ hC) _
  have eCR : (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ)
      (fun ω => (poissonSolve (𝕜 := ℝ) μ s sites g ω : ℂ)) = (fun ω => (g ω : ℂ)) := by
    funext ω
    simp only [LinearMap.add_apply, Pi.add_apply]
    rw [poissonOp_ofReal, meanProj_ofReal]
    have ha := congrFun eR ω
    simp only [LinearMap.add_apply, Pi.add_apply] at ha
    rw [← Complex.ofReal_add]
    exact congrArg (fun r : ℝ => (r : ℂ)) ha
  have hinj : Function.Injective (poissonOp (𝕜 := ℂ) μ s sites + meanProj (𝕜 := ℂ) μ) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot] at hC
    exact hC
  have heq := hinj (eC.trans eCR.symm)
  exact congrFun heq ω

private theorem poissonSolve_ofReal {Ω V : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (sites : Finset V)
    (g : Ω → ℝ) (ω : Ω) :
    poissonSolve (𝕜 := ℂ) μ s sites (fun ω => (g ω : ℂ)) ω =
      (poissonSolve (𝕜 := ℝ) μ s sites g ω : ℂ) := by
  classical
  by_cases hR : IsUnit (poissonOp (𝕜 := ℝ) μ s sites + meanProj (𝕜 := ℝ) μ)
  · exact poissonSolve_ofReal_of_isUnit μ s sites hR
      (isUnit_poissonTotal_complex_of_real μ s sites hR) g ω
  · have hC := not_isUnit_poissonTotal_complex_of_real μ s sites hR
    simp [poissonSolve, Ring.inverse_non_unit _ hR, Ring.inverse_non_unit _ hC]

private theorem bK_ofReal (b : Bool) : bK (𝕜 := ℂ) b = (bK (𝕜 := ℝ) b : ℂ) := by
  cases b <;> rfl

private theorem psiK_ofReal (q : Fin (n + 1) → ℝ) :
    psiK (𝕜 := ℂ) (fun i => (q i : ℂ)) = (psiK (𝕜 := ℝ) q : ℂ) := by
  simp [psiK]

private theorem fullV_ofReal (h : ℕ) (t : Pos n → ℝ) :
    fullV (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) = (fullV (𝕜 := ℝ) h t : ℂ) := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih =>
    simp only [fullV]
    rw [show (fun i => fullV (𝕜 := ℂ) h (fun δ => (t (i :: δ) : ℂ))) =
        (fun i => (fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) : ℂ)) by
      funext i
      exact ih _]
    exact psiK_ofReal _

private theorem hK_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    hK (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ k = (hK (𝕜 := ℝ) h t τ k : ℂ) := by
  simp [hK, fullV_ofReal, bK_ofReal]

private theorem k2F_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    k2F (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ j s = (k2F (𝕜 := ℝ) h t τ j s : ℂ) := by
  simp [k2F, fullV_ofReal, hK_ofReal]

private theorem blkA_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (s : Pos n) :
    blkA (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ s = (blkA (𝕜 := ℝ) h t τ s : ℂ) := by
  induction h generalizing t τ s with
  | zero => by_cases hs : s = [] <;> simp [blkA, hs]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s => simp [blkA, k2F_ofReal, ih]

private theorem blkW_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (I : Finset (Pos n)) :
    blkW (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ I = (blkW (𝕜 := ℝ) h t τ I : ℂ) := by
  simp [blkW, fullV_ofReal, bK_ofReal, blkA_ofReal]

private theorem gExt_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (g : hcΩ G S → ℝ) (J : Finset V) :
    gExt (𝕜 := ℂ) G (fun I => (g I : ℂ)) J = (gExt (𝕜 := ℝ) G g J : ℂ) := by
  by_cases h : J ∈ CritFPTAS.indepSets G S <;> simp [gExt, h]

private theorem poisC_ofReal {S : Finset (Pos n)} (W : hcΩ (tG n) S → ℝ)
    (I : Finset (Pos n)) (z : Pos n) :
    poisC (𝕜 := ℂ) (fun I => (W I : ℂ)) I z = (poisC (𝕜 := ℝ) W I z : ℂ) := by
  unfold poisC
  have hs : poissonSolve (𝕜 := ℂ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S
      (fun I => (W I : ℂ)) = fun I => (poissonSolve (𝕜 := ℝ)
        (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W I : ℂ) := by
    funext I
    exact poissonSolve_ofReal _ _ _ _ _
  rw [hs]
  simp [gExt_ofReal]

private theorem blkC_ofReal (h : ℕ) (t : Pos n → ℝ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) σ z = (blkC (𝕜 := ℝ) h t σ z : ℂ) := by
  unfold blkC
  simp_rw [blkW_ofReal]
  exact poisC_ofReal _ _ _

/-- K1-REAL-PART: real block coefficients coerce to their complex counterparts (`proof/projection.md:29`). -/
theorem k1_ofReal_proof (h : ℕ) (t : Pos n → ℝ) :
    fullV (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) = (fullV (𝕜 := ℝ) h t : ℂ) ∧
    (∀ (τ : Pos n → Bool) (s : Pos n),
      blkA (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ s = (blkA (𝕜 := ℝ) h t τ s : ℂ)) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      blkC (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) σ z = (blkC (𝕜 := ℝ) h t σ z : ℂ)) := by
  exact ⟨fullV_ofReal h t, fun τ s => blkA_ofReal h t τ s, fun σ z => blkC_ofReal h t σ z⟩

end CritFPTAS.SC.Proj.N
