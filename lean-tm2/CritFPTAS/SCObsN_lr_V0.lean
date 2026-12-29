import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `lr_V0` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.lr_V0).
Frozen statement: `SCObsNodes.lean:472` (`CritFPTAS.SCObs.lr_V0`), may assume: `lr_conj`,
`lr_taylor` (explicit hypotheses `H_lr_conj : LrConjStmt`, `H_lr_taylor : LrTaylorStmt`, frozen
propositions of `SCObsDefsPlan.lean`, sha256 `7e78f42d…f9e0`).

Source (observations.md §3, "Initially the maximum is one at the zero field"; WJ §3.3: "At `t = 0`,
`V₀ = 1`, since `Λ₀(h) ≤ (C/2)Σh²/w ≤ φ*(h,0)`"). Proof:
1. At the state `(∅, 0)` the posterior is the prior `π` (`postE_eq_hcE`, `actK_zero`,
   `avail_empty`), so at the zero field `tiltMom = 1` (`sum_postLaw`) and `tiltMean = 0` (the mean
   of `σ_i − p_i` under `π` is `0`).
2. `lr_taylor` at `h = 0` gives `log tiltMom(h') ≤ (C₁/2) Σ_{w_i>0} h'_i²/w_i`.
3. `lr_conj` (3) at `y = 0` gives `φ^*(0) = 0`, and (5) at `h = 0`, `y = 0` gives
   `φ^*(h') ≥ h'²/(2ws)`, `s = 3θ^{1/3}h₀^{2/3} + θB_i(0)`.
4. `B_i(0) = A·Qsum ≤ A·Q̄`; `θ₀ = min(δ³, 1/(2C₁AQ̄ + 1))`, `δ = 1/(6C₁h₀^{2/3} + 1)`, gives
   `C₁ s ≤ 1` for `θ ≤ θ₀`.
5. Hence `L_0(h) ≤ 1` on the box and `V_0 ≤ 1` (`Real.sSup_le`).

Main theorem `CritFPTAS.SCObs.N.lr_V0` (§11.2 convention); `N.lr_V0_proof` is the same theorem
under the name requested by the prover task. Both have the plan signature (`PlanSigs.lean`): the
two `may_assume` hypotheses, then the frozen binders and conclusion verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- The choice of `θ₀` (constants only): for `0 < θ ≤ θ₀` and `0 ≤ B ≤ A Q̄`,
`C₁ (3 θ^{1/3} h₀^{2/3} + θ B) ≤ 1`. -/
theorem lr_V0_theta {h₀ C₁ A Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (hQb : 0 ≤ Qb) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ B : ℝ, 0 ≤ B → B ≤ A * Qb →
      C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * B) ≤ 1 := by
  set X : ℝ := C₁ * h₀ ^ ((2 : ℝ) / 3) with hX
  set Y : ℝ := C₁ * (A * Qb) with hY
  have hX0 : 0 ≤ X := mul_nonneg hC₁ (Real.rpow_nonneg hh₀.le _)
  have hY0 : 0 ≤ Y := mul_nonneg hC₁ (mul_nonneg hA hQb)
  set δ : ℝ := 1 / (6 * X + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδX : δ * (6 * X + 1) = 1 := by rw [hδ]; field_simp
  refine ⟨min (δ ^ 3) (1 / (2 * Y + 1)), lt_min (by positivity) (by positivity), ?_⟩
  intro θ hθ hθ₀ B hB0 hBQ
  have hθ1 : θ ≤ δ ^ 3 := hθ₀.trans (min_le_left _ _)
  have hθ2 : θ ≤ 1 / (2 * Y + 1) := hθ₀.trans (min_le_right _ _)
  -- the cube-root term
  have hcube : θ ^ ((1 : ℝ) / 3) ≤ δ := by
    have h := Real.rpow_le_rpow hθ.le hθ1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    have h3 : (δ ^ 3) ^ ((1 : ℝ) / 3) = δ := by
      have := Real.pow_rpow_inv_natCast hδ0.le (by norm_num : (3 : ℕ) ≠ 0)
      rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact this
    rwa [h3] at h
  have hr0 : 0 ≤ θ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hθ.le _
  have hT1 : 3 * X * θ ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
    have : 3 * X * θ ^ ((1 : ℝ) / 3) ≤ 3 * X * δ := mul_le_mul_of_nonneg_left hcube (by positivity)
    nlinarith
  -- the penalty term
  have hθY : θ * (2 * Y + 1) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hθ2
  have hT2 : C₁ * (θ * B) ≤ 1 / 2 := by
    have h1 : C₁ * (θ * B) ≤ θ * Y := by
      rw [hY]
      have := mul_le_mul_of_nonneg_left hBQ (mul_nonneg hC₁ hθ.le)
      nlinarith
    nlinarith
  have hsplit : C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * B) =
      3 * X * θ ^ ((1 : ℝ) / 3) + C₁ * (θ * B) := by rw [hX]; ring
  rw [hsplit]
  linarith

/-- At the state `(∅, 0)` the posterior expectation is the prior one. -/
theorem lr_V0_postE_empty {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Finset V → ℝ) :
    (clockOf H lam D ε).postE ∅ 0 f = hcE H lam univ f := by
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1⟩
  have hE0 : (∅ : Finset V) ∈ indepSets (clockOf H lam D ε).G (clockOf H lam D ε).S :=
    empty_mem_indepSets (G := H) univ
  rw [ClockData.postE_eq_hcE hM hE0, ClockData.actK_zero, ClockData.avail_empty]
  simp only [empty_union]
  rfl

/-- `tiltMom = 1` at the zero field and the state `(∅, 0)`. -/
theorem lr_V0_tiltMom_zero {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (p : V → ℝ) :
    tiltMom (clockOf H lam D ε) p 0 ∅ 0 = 1 := by
  unfold tiltMom
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, Real.exp_zero]
  rw [lr_V0_postE_empty H lam hlam D ε hε0 hε1, hcE_const hlam]

/-- `tiltMean = 0` at the zero field and the state `(∅, 0)` for `p = pOcc`: the mean of
`σ_i − p_i` under `π` is `0`. -/
theorem lr_V0_tiltMean_zero {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : V) :
    tiltMean (clockOf H lam D ε) (pOcc H lam) 0 ∅ 0 i = 0 := by
  unfold tiltMean
  rw [lr_V0_tiltMom_zero H lam hlam D ε hε0 hε1, div_one]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, Real.exp_zero, mul_one]
  rw [lr_V0_postE_empty H lam hlam D ε hε0 hε1]
  have hZ := (Zw_pos (G := H) hlam univ).ne'
  unfold hcE
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  change (_ - Zw H lam univ * pOcc H lam i) / Zw H lam univ = 0
  rw [sub_div, mul_div_cancel_left₀ _ hZ]
  unfold pOcc hcOcc hcE
  ring

/-- **lr_V0** (frozen `SCObsNodes.lean:472`), from `lr_conj` and `lr_taylor`. -/
theorem lr_V0 (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) {h₀ C₁ A Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hQb : 0 ≤ Qb) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i t, 0 ≤ q i t) →
        O4Bounds H lam D w h₀ C₁ J q →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ K : ℕ, (∀ i, Qsum ε q K i ≤ Qb) →
          VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K ∅ 0 ≤ 1 := by
  obtain ⟨θ₀, hθ₀, hθC⟩ := lr_V0_theta hh₀ hC₁ hA hQb
  refine ⟨θ₀, hθ₀, ?_⟩
  intro θ hθ hθθ₀ V _ _ H _ lam D w J q hlam hw hq hO4 ε hε hε1 K hQ
  set M := clockOf H lam D ε with hMdef
  set p := pOcc H lam with hp
  have hεM : M.ε = ε := rfl
  have hE0 : (∅ : Finset V) ∈ indepSets H univ := empty_mem_indepSets (G := H) univ
  -- the penalty at `k = 0`
  set B : V → ℝ := fun i => penB A ε q K 0 i with hBdef
  have hB0 : ∀ i, 0 ≤ B i := fun i =>
    mul_nonneg hA (sum_nonneg fun j _ => mul_nonneg hε.le (hq i _))
  have hBQ : ∀ i, B i ≤ A * Qb := by
    intro i
    have : B i = A * Qsum ε q K i := by
      simp only [hBdef, penB, Qsum, range_eq_Ico]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hQ i) hA
  -- the zero field is in the box
  have hbox0 : inBox h₀ w (0 : V → ℝ) := fun i => by
    simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hh₀.le (hw i)
  -- `L_0(h) ≤ 1` on the box
  have hLO : ∀ h : V → ℝ, inBox h₀ w h → LO M p w θ A q K ∅ 0 h ≤ 1 := by
    intro h hh
    set T : ℝ := C₁ / 2 * ∑ i ∈ suppW w, h i ^ 2 / w i with hT
    -- the log-moment bound (lr_taylor at `h = 0`)
    have hTay := H_lr_taylor H lam D w J q h₀ C₁ hlam hw hO4 ε hε.le hε1 p ∅ hE0 0 0 h hbox0 hh
    rw [lr_V0_tiltMom_zero H lam hlam D ε hε.le hε1.le, Real.log_one] at hTay
    simp only [Pi.zero_apply, sub_zero] at hTay
    have hmean : ∀ i, tiltMean (clockOf H lam D ε) p 0 ∅ 0 i = 0 := fun i =>
      lr_V0_tiltMean_zero H lam hlam D ε hε.le hε1.le i
    simp only [hmean, zero_mul, sum_const_zero, zero_add] at hTay
    have hmom : tiltMom M p h ∅ 0 ≤ Real.exp T := by
      by_cases hpos : 0 < tiltMom M p h ∅ 0
      · calc tiltMom M p h ∅ 0 = Real.exp (Real.log (tiltMom M p h ∅ 0)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hTay
      · exact (not_lt.mp hpos).trans (Real.exp_pos T).le
    -- the conjugate bound (lr_conj (3), (5) at `h = 0`, `y = 0`)
    have hconj : ∀ i ∈ suppW w, C₁ / 2 * (h i ^ 2 / w i) ≤
        phiStarO θ (w i) (penB A M.ε q K 0 i) (h i) := by
      intro i hi
      have hwi : 0 < w i := (mem_filter.mp hi).2
      rw [hεM]
      obtain ⟨-, -, h3, -, h5, -⟩ := H_lr_conj θ (w i) (B i) hθ hwi (hB0 i)
      have hφ0 : phiStarO θ (w i) (B i) 0 = 0 := by
        have := h3 0
        simp only [phiO] at this
        norm_num at this
        exact this
      have hzero : θ * w i * ((0 : ℝ) ^ 3 + B i * 0) = 0 := by ring
      have h5' := h5 h₀ hh₀ 0 (h i) 0 (by rw [abs_zero]; exact mul_nonneg hh₀.le hwi.le)
        (hh i) hzero
      rw [hφ0] at h5'
      simp only [sub_zero, zero_mul] at h5'
      set s : ℝ := 3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * B i with hs
      have hs0 : 0 < s := by
        have h1 : 0 < θ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hθ _
        have h2 : 0 < h₀ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hh₀ _
        have h3 : 0 ≤ θ * B i := mul_nonneg hθ.le (hB0 i)
        positivity
      have hCs : C₁ * s ≤ 1 := hθC θ hθ hθθ₀ (B i) (hB0 i) (hBQ i)
      refine le_trans ?_ h5'
      rw [le_div_iff₀ (by positivity)]
      have heq : C₁ / 2 * (h i ^ 2 / w i) * (2 * w i * s) = C₁ * s * h i ^ 2 := by
        field_simp
      rw [heq]
      have := sq_nonneg (h i)
      nlinarith
    have hsum : T ≤ ∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K 0 i) (h i) := by
      rw [hT, mul_sum]
      exact sum_le_sum hconj
    unfold LO
    calc Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K 0 i) (h i)) *
          tiltMom M p h ∅ 0
        ≤ Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K 0 i) (h i)) *
            Real.exp T := mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = Real.exp (T - ∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K 0 i) (h i)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
  unfold VO
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨h, hh, rfl⟩
  exact hLO h hh

/-- The node theorem under the name requested by the prover task (same type as `N.lr_V0`). -/
theorem lr_V0_proof (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) {h₀ C₁ A Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hQb : 0 ≤ Qb) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i t, 0 ≤ q i t) →
        O4Bounds H lam D w h₀ C₁ J q →
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ K : ℕ, (∀ i, Qsum ε q K i ≤ Qb) →
          VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K ∅ 0 ≤ 1 :=
  lr_V0 H_lr_conj H_lr_taylor hh₀ hC₁ hA hQb

end CritFPTAS.SCObs.N
