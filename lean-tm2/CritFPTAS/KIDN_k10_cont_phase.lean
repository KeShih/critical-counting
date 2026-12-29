import CritFPTAS.KIDDefs

/-!
# Node proof `k10_cont_phase` (`KIDN_k10_cont_phase`)

Reuses the pointwise expansion and transfer lemmas of `sncubeN_k10_phase.lean`; the continuous
expectation uses the supplied product moments and the root principal-minor expansion.
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube.N_k10_phase

namespace K10Cont

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Powers of the continuous phase are integrable for the finite phase law (`SCPhi2Hid.lean:101`). -/
theorem phaseVal_pow_integrable (n : ℕ) :
    Integrable (fun φ : ℝ => Hid2.phaseVal φ ^ n) Hid2.phaseLaw1 := by
  have : IsProbabilityMeasure Hid2.phaseLaw1 := N2.phaseLaw1_prob
  have hcont : Continuous (fun φ : ℝ => Hid2.phaseVal φ ^ n) := by
    unfold Hid2.phaseVal
    fun_prop
  have hbd : ∀ φ : ℝ, ‖Hid2.phaseVal φ ^ n‖ ≤ 2 ^ n := by
    intro φ
    rw [norm_pow]
    have h : ‖Hid2.phaseVal φ‖ ≤ 2 := by
      unfold Hid2.phaseVal
      rw [norm_mul, Complex.norm_ofNat, mul_comm Complex.I (φ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h n
  exact Integrable.of_bound hcont.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)

/-- A phase monomial regrouped by equal output coordinates (`sncubeN_k10_phase.lean:67`). -/
theorem phase_monomial_eq {α : Type*} [Fintype α] (f : α → Q) (φ : Q → ℝ) :
    (∏ a, Hid2.phaseVal (φ (f a))) =
      ∏ q, Hid2.phaseVal (φ q) ^ (univ.filter (fun a => f a = q)).card := by
  classical
  rw [← Finset.prod_fiberwise univ f (fun a => Hid2.phaseVal (φ (f a)))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Finset.prod_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.prod_const]

/-- Phase monomials are integrable under the product law (`Mathlib.MeasureTheory.Integral.Pi`). -/
theorem integrable_monomial {α : Type*} [Fintype α] (f : α → Q) :
    Integrable (fun φ : Q → ℝ => ∏ a, Hid2.phaseVal (φ (f a)))
      (Measure.pi fun _ : Q => Hid2.phaseLaw1) := by
  classical
  have : IsProbabilityMeasure Hid2.phaseLaw1 := N2.phaseLaw1_prob
  simp_rw [phase_monomial_eq]
  exact Integrable.fintype_prod
    (μ := fun _ : Q => Hid2.phaseLaw1)
    (f := fun q : Q => fun t : ℝ => Hid2.phaseVal t ^ (univ.filter (fun a => f a = q)).card)
    (fun q => phaseVal_pow_integrable (univ.filter (fun a => f a = q)).card)

/-- A continuous monomial has expectation one exactly for injective outputs (`projection.md:167`). -/
theorem integral_monomial (hMom : PhaseContMomStmt) {α : Type*} [Fintype α] (f : α → Q) :
    (∫ φ : Q → ℝ, (∏ a, Hid2.phaseVal (φ (f a)))
      ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) = if Function.Injective f then 1 else 0 := by
  classical
  have hiff : (∀ q, (univ.filter (fun a => f a = q)).card ≤ 1) ↔ Function.Injective f := by
    constructor
    · intro h a b hab
      exact Finset.card_le_one.1 (h (f a)) a (by simp) b (by simp [hab])
    · intro hf q
      exact Finset.card_le_one.2 fun a ha b hb =>
        hf ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  simp_rw [phase_monomial_eq]
  rw [hMom (Q := Q) (fun q => (univ.filter (fun a => f a = q)).card)]
  by_cases h : Function.Injective f
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (mt hiff.1 h)]

/-- Generic continuous-phase determinant identity (`sncubeN_k10_phase.lean:158`). -/
theorem generic (hMom : PhaseContMomStmt) {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → Q → Q → ℂ) :
    (∫ φ : Q → ℝ, gLHS C (fun q => Hid2.phaseVal (φ q))
      ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) =
      ∑ σ' : n → Q, if Function.Injective σ' then
        (Matrix.of fun i j => C i (σ' i) (σ' j)).det else 0 := by
  have h1 : (∫ φ : Q → ℝ, gLHS C (fun q => Hid2.phaseVal (φ q))
      ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) =
      ∑ s : Finset n, ∑ σ' : n → Q,
        gCoef C s σ' * (if Function.Injective σ' then 1 else 0) := by
    rw [show (fun φ : Q → ℝ => gLHS C (fun q => Hid2.phaseVal (φ q))) =
      fun φ => ∑ s : Finset n, ∑ σ' : n → Q,
        gCoef C s σ' * ∏ i, Hid2.phaseVal (φ (σ' i)) from
      funext fun φ => gLHS_eq C _]
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun σ' _ =>
      (integrable_monomial σ').const_mul _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ (fun σ' _ => (integrable_monomial σ').const_mul _)]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [integral_const_mul, integral_monomial hMom]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  by_cases hσ : Function.Injective σ'
  · simp only [if_pos hσ, mul_one]
    have hmat : (Matrix.of fun i j => C i (σ' i) (σ' j)) =
        Matrix.diagonal (fun i => C i (σ' i) (σ' i)) +
          Matrix.of fun i j => if σ' i = σ' j then 0 else C i (σ' i) (σ' j) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : σ' i ≠ σ' j := fun h => hij (hσ h)
        simp [Matrix.diagonal_apply_ne _ hij, hne]
    rw [hmat, SCCube.det_diag_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinj : Function.Injective (fun a : s => σ' a) := hσ.comp Subtype.val_injective
    simp only [gCoef, if_pos hinj, one_mul]
    rfl
  · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero]

end K10Cont

/-- Continuous-phase (K10) phase expectation equals `k10Plain` (`projection.md:167`, `sncubeFinal.lean:122`). -/
theorem k10_cont_phase_proof (hMom : PhaseContMomStmt) {Q ι : Type} [Fintype Q] [DecidableEq Q]
    [DecidableEq ι] (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) :
    (∫ φ : Q → ℝ, SCCube.k10Sum I Y B (fun q => Hid2.phaseVal (φ q))
      ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) = SCCube.k10Plain I Y B := by
  have hgint (J' : Finset ι) : Integrable
      (fun φ : Q → ℝ => (∏ i ∈ I \ J', Y i) *
        gLHS (fun i : J' => B i.1) (fun q => Hid2.phaseVal (φ q)))
      (Measure.pi fun _ : Q => Hid2.phaseLaw1) := by
    simp_rw [gLHS_eq]
    have hterm (s : Finset J') (τ : J' → Q) :=
      (K10Cont.integrable_monomial τ).const_mul (gCoef (fun i : J' => B i.1) s τ)
    have hs (s : Finset J') :=
      integrable_finsetSum (univ : Finset (J' → Q)) fun τ _ => hterm s τ
    exact (integrable_finsetSum (univ : Finset (Finset J')) (fun s _ => hs s)).const_mul
      (∏ i ∈ I \ J', Y i)
  simp_rw [k10Sum_eq, P_transfer]
  rw [integral_finsetSum _ (fun J' _ => hgint J')]
  unfold SCCube.k10Plain
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [K10Cont.generic hMom]
  rw [SCCube.injOut, Finset.sum_filter]
  rfl

end CritFPTAS.SC.KID
