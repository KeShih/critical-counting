import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCClockEst

/-!
# SC-OBS (obligation `scobs`): node `lr_jump` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.lr_jump).
Frozen statement: `SCObsSubNodes.lean:44` (`CritFPTAS.SCObs.lr_jump : LrJumpStmt`, proposition
`SCObsDefsPlan.lean:167`, sha256 `7e78f42d…f9e0`), may assume: `lr_conj`, `lr_taylor` (explicit
hypotheses `H_lr_conj : LrConjStmt`, `H_lr_taylor : LrTaylorStmt`, frozen propositions of
`SCObsDefsPlan.lean`).

Source (observations.md §3): "Maximizing the right side over unrestricted `h'` gives
`log(V_t^+/L_t^+(h)) ≤ ½Σ_i(φ_i(x_i+2u_i)−φ_i(x_i)−2u_ih_i)`." Proof (planner hint, report §11.3):
1. For `h'` in the box, `lr_taylor` bounds `log E_k e^{⟨h',X⟩}` by its tangent at `h` plus
   `(C₁/2)Σ_{w_i>0}(h'_i−h_i)²/w_i`; outside `suppW w` both fields vanish (`inBox`), so the tangent
   term is a sum over `suppW w`.
2. Per coordinate `i ∈ suppW w` (`lr_jump_coord`, real numbers only): `lr_conj` (5) with
   `2C₁s_i ≤ 1` gives `(C₁/2)δ²/w_i ≤ ½(φ^*(h'_i) − φ^*(h_i) − y_iδ)`, `δ = h'_i − h_i`;
   Fenchel–Young (`lr_conj` (2)) at `y_i + 2a_i` and the equality (`lr_conj` (3)) at `y_i` give
   `−φ^*(h'_i) + x_iδ + (C₁/2)δ²/w_i ≤ −φ^*(h_i) + ½(φ(y_i+2a_i) − φ(y_i) − 2a_ih_i)`,
   `a_i = x_i − y_i`.
3. Hence `L_k(h') ≤ L_k(h)·exp(½Σ_i(…))` for every `h'` in the box (`E_k e^{⟨g,X⟩} > 0`,
   `lr_jump_tiltMom_pos`), and `V_k ≤ L_k(h)·exp(…)` by `csSup_le` (the box contains `h`).

Main theorem `CritFPTAS.SCObs.N.lr_jump` (§11.2 convention); `N.lr_jump_proof` is the same
theorem under the name requested by the prover task.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- One coordinate of the jump bound (real numbers only): from the strong convexity
`δ²/(2w s) ≤ φ^*(h') − φ^*(h) − yδ` (`δ = h' − h`) with `2C₁s ≤ 1`, Fenchel–Young
`h'(y + 2a) − φ(y + 2a) ≤ φ^*(h')` and the equality `φ^*(h) = yh − φ(y)`, `a = x − y`:
`−φ^*(h') + xδ + (C₁/2)δ²/w ≤ −φ^*(h) + ½(φ(y+2a) − φ(y) − 2ah)`. -/
theorem lr_jump_coord {C₁ s wi hh hh' y x φy φy2 Sh Sh' : ℝ} (hw : 0 < wi) (hs : 0 < s)
    (hCs : 2 * C₁ * s ≤ 1)
    (h5 : (hh' - hh) ^ 2 / (2 * wi * s) ≤ Sh' - Sh - y * (hh' - hh))
    (h2 : hh' * (y + 2 * (x - y)) - φy2 ≤ Sh')
    (h3 : Sh = y * hh - φy) :
    -Sh' + x * (hh' - hh) + C₁ / 2 * ((hh' - hh) ^ 2 / wi) ≤
      -Sh + (φy2 - φy - 2 * (x - y) * hh) / 2 := by
  have he0 : 0 ≤ (hh' - hh) ^ 2 / (2 * wi * s) := div_nonneg (sq_nonneg _) (by positivity)
  have hce : C₁ / 2 * ((hh' - hh) ^ 2 / wi) = C₁ * s * ((hh' - hh) ^ 2 / (2 * wi * s)) := by
    have hw0 : wi ≠ 0 := hw.ne'
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  have hhalf : C₁ * s * ((hh' - hh) ^ 2 / (2 * wi * s)) ≤ (hh' - hh) ^ 2 / (2 * wi * s) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hCs) he0]
  rw [hce]
  nlinarith [h5, h2, h3, hhalf]

/-- The tilted moment `E_k e^{⟨g,X⟩}` of a posterior with an independent announced set is
positive (`ClockData.sum_postLaw`, `ClockData.postLaw_nonneg`). -/
theorem lr_jump_tiltMom_pos {V : Type} [Fintype V] [DecidableEq V] (M : ClockData V)
    (hM : M.Valid) {S : Finset V} (hS : S ∈ indepSets M.G M.S) (k : ℕ) (p g : V → ℝ) :
    0 < tiltMom M p g S k := by
  unfold tiltMom ClockData.postE
  have hsum := ClockData.sum_postLaw hM hS k
  have hnn : ∀ I ∈ indepSets M.G M.S,
      0 ≤ M.postLaw S k I * Real.exp (∑ i, g i * (occ i I - p i)) := fun I _ =>
    mul_nonneg (ClockData.postLaw_nonneg hM S k I) (Real.exp_pos _).le
  refine lt_of_le_of_ne (sum_nonneg hnn) (fun hzero => ?_)
  rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero
  have h0 : ∑ I ∈ indepSets M.G M.S, M.postLaw S k I = 0 := sum_eq_zero fun I hI => by
    rcases mul_eq_zero.mp (hzero I hI) with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  rw [hsum] at h0
  exact one_ne_zero h0

/-- The jump bound at one field `h'` of the box, for an arbitrary clock experiment `M` (the
positivity of the tilted moments and the `lr_taylor` bound are taken as arguments). -/
theorem lr_jump_le {V : Type} [Fintype V] [DecidableEq V] (H_lr_conj : LrConjStmt)
    (M : ClockData V) (p w : V → ℝ) (q : V → ℝ → ℝ) (θ A h₀ C₁ : ℝ) (K k : ℕ) (S : Finset V)
    (h h' y : V → ℝ) (hθ : 0 < θ) (hh₀ : 0 < h₀) (hw : ∀ i, 0 ≤ w i)
    (hpen : ∀ i, 0 ≤ penB A M.ε q K k i ∧
      2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * penB A M.ε q K k i) ≤ 1)
    (hbox : inBox h₀ w h) (hbox' : inBox h₀ w h')
    (hy : ∀ i ∈ suppW w, θ * w i * (y i ^ 3 + penB A M.ε q K k i * y i) = h i)
    (hT : 0 < tiltMom M p h S k) (hT' : 0 < tiltMom M p h' S k)
    (hTay : Real.log (tiltMom M p h' S k) ≤ Real.log (tiltMom M p h S k) +
      ∑ i, tiltMean M p h S k i * (h' i - h i) + C₁ / 2 * ∑ i ∈ suppW w, (h' i - h i) ^ 2 / w i) :
    LO M p w θ A q K S k h' ≤ LO M p w θ A q K S k h *
      Real.exp (∑ i ∈ suppW w,
        (phiO θ (w i) (penB A M.ε q K k i) (y i + 2 * (tiltMean M p h S k i - y i)) -
          phiO θ (w i) (penB A M.ε q K k i) (y i) -
          2 * (tiltMean M p h S k i - y i) * h i) / 2) := by
  -- outside the support both fields vanish
  have hzero : ∀ i, i ∉ suppW w → h i = 0 ∧ h' i = 0 := by
    intro i hi
    have hwi : w i = 0 := by
      have : ¬ 0 < w i := fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
      exact le_antisymm (not_lt.mp this) (hw i)
    have h1 := hbox i
    have h2 := hbox' i
    rw [hwi, mul_zero] at h1 h2
    exact ⟨abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2⟩
  have hsupp : ∑ i, tiltMean M p h S k i * (h' i - h i) =
      ∑ i ∈ suppW w, tiltMean M p h S k i * (h' i - h i) := by
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    obtain ⟨h1, h2⟩ := hzero i hi
    rw [h1, h2, sub_zero, mul_zero]
  -- the coordinate bound
  have hcoord : ∀ i ∈ suppW w,
      -phiStarO θ (w i) (penB A M.ε q K k i) (h' i) + tiltMean M p h S k i * (h' i - h i) +
          C₁ / 2 * ((h' i - h i) ^ 2 / w i) ≤
        -phiStarO θ (w i) (penB A M.ε q K k i) (h i) +
          (phiO θ (w i) (penB A M.ε q K k i) (y i + 2 * (tiltMean M p h S k i - y i)) -
            phiO θ (w i) (penB A M.ε q K k i) (y i) -
            2 * (tiltMean M p h S k i - y i) * h i) / 2 := by
    intro i hi
    have hwi : 0 < w i := (mem_filter.mp hi).2
    obtain ⟨hB0, hCs⟩ := hpen i
    obtain ⟨-, h2, h3, -, h5, -⟩ := H_lr_conj θ (w i) (penB A M.ε q K k i) hθ hwi hB0
    have hs : 0 < 3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * penB A M.ε q K k i := by
      have h1 : 0 < θ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hθ _
      have h2 : 0 < h₀ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hh₀ _
      have h3 : 0 ≤ θ * penB A M.ε q K k i := mul_nonneg hθ.le hB0
      positivity
    have h3' := h3 (y i)
    rw [hy i hi] at h3'
    exact lr_jump_coord hwi hs (by linarith [hCs])
      (h5 h₀ hh₀ (h i) (h' i) (y i) (hbox i) (hbox' i) (hy i hi)) (h2 (h' i) _) h3'
  have hsum := sum_le_sum hcoord
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum] at hsum
  -- exponentiate
  unfold LO
  rw [← Real.exp_log hT', ← Real.exp_log hT, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  linarith [hTay, hsum, hsupp]

/-- **lr_jump** (frozen `SCObsSubNodes.lean:44`, `LrJumpStmt`), from `lr_conj` and `lr_taylor`. -/
theorem lr_jump (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) : LrJumpStmt := by
  unfold LrJumpStmt
  intro V _ _ H _ lam D w J q θ A h₀ C₁ ε K k S h y hθ hh₀ hlam hw hO4 hε0 hε1 hS hpen hbox hy
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1.le⟩
  have hT : ∀ g : V → ℝ, 0 < tiltMom (clockOf H lam D ε) (pOcc H lam) g S k :=
    fun g => lr_jump_tiltMom_pos _ hM hS k _ g
  unfold VO
  refine csSup_le ⟨_, h, hbox, rfl⟩ ?_
  rintro _ ⟨h', hh', rfl⟩
  exact lr_jump_le H_lr_conj (clockOf H lam D ε) (pOcc H lam) w q θ A h₀ C₁ K k S h h' y hθ hh₀
    hw hpen hbox hh' hy (hT h) (hT h')
    (H_lr_taylor H lam D w J q h₀ C₁ hlam hw hO4 ε hε0 hε1 (pOcc H lam) S hS k h h' hbox hh')

/-- The node theorem under the name requested by the prover task (same type as `N.lr_jump`). -/
theorem lr_jump_proof (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) : LrJumpStmt :=
  lr_jump H_lr_conj H_lr_taylor

end CritFPTAS.SCObs.N
