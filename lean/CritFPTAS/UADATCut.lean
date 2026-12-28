import CritFPTAS.UADATStep
import CritFPTAS.IntegDefs

/-!
# UA-DA-T, part 7: the cutoff and the error of `a = m · f` (algorithm.md §3)

Sources (verbatim), `proof/algorithm.md` §3:

* "For some `p>2`, both `DA` and `A^∨/D` have uniformly bounded `p`-th moments in the live
  measures. Moreover … `H` … has a fixed positive exponential moment."
* "Set a cutoff `H₀ = C log((2n+2)/s)`. Hölder gives `‖DA 1_{H>H₀}‖_{2,μ_t} ≤ s/2` for `C`
  sufficiently large. A multiplier equal to `D/U` on `H ≤ H₀` … and between zero and `D/U`
  elsewhere … Shrinking the accuracy parameter of the hypothesis by a factor `e^{-O(H₀)}` gives
  gauge `e^{O(L)}` and error at most `s` for `DA`."

In Lean the moments come from HYP-M: `MomentMax` (scale.md (6)) gives the level `p₀`-moment of `DA`
(`momentMax_level`), and `DampedMoments` (second clause, scale.md §6) the level exponential moment of
the damping charge `R = dampCharge` (`dampedMoments_expLevel`), which plays the role of `H`
(UADA-design.md §2).

* `cut_holder` **(CUT)**: `Σ_{live} μ X² 1{R > H₀} ≤ C₀^{2/p} C'^{1-2/p} e^{-a(1-2/p)H₀}` from
  `Σ μ X^p ≤ C₀` and `Σ μ e^{aR} ≤ C'` (Hölder at exponents `p/2`, `p/(p-2)`, then Markov).
* `cut_const`: the choice `H₀ = C_H L` making that bound `≤ (s/B)²`.
* `err_mult` **(ERR)**: `‖m f - DA‖ ≤ B ‖f - UA‖ + ‖DA 1{R > H₀}‖` for a multiplier `0 ≤ m ≤ D/U`,
  `m ≤ B`, `m = D/U` on `{R ≤ H₀}`.
* `levelNormSq_congr`.
-/

namespace CritFPTAS

open Finset

/-- **Minkowski for weighted finite sums**:
`Σ μ (x+y)² ≤ (√(Σ μ x²) + √(Σ μ y²))²` for nonnegative weights. -/
theorem wsum_sq_add_le {ι : Type*} (s : Finset ι) (μ x y : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    ∑ i ∈ s, μ i * (x i + y i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, μ i * x i ^ 2) + Real.sqrt (∑ i ∈ s, μ i * y i ^ 2)) ^ 2 := by
  have hX : 0 ≤ ∑ i ∈ s, μ i * x i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i hi) (sq_nonneg _)
  have hY : 0 ≤ ∑ i ∈ s, μ i * y i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i hi) (sq_nonneg _)
  -- Cauchy–Schwarz for `√μ x`, `√μ y`
  have hcs : ∑ i ∈ s, μ i * (x i * y i) ≤
      Real.sqrt (∑ i ∈ s, μ i * x i ^ 2) * Real.sqrt (∑ i ∈ s, μ i * y i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (μ i) * x i)
      (fun i => Real.sqrt (μ i) * y i)
    have e1 : ∀ i ∈ s, (Real.sqrt (μ i) * x i) * (Real.sqrt (μ i) * y i) = μ i * (x i * y i) := by
      intro i hi
      have := Real.mul_self_sqrt (hμ i hi)
      calc (Real.sqrt (μ i) * x i) * (Real.sqrt (μ i) * y i)
          = (Real.sqrt (μ i) * Real.sqrt (μ i)) * (x i * y i) := by ring
        _ = μ i * (x i * y i) := by rw [this]
    have e2 : ∀ (z : ι → ℝ), ∀ i ∈ s, (Real.sqrt (μ i) * z i) ^ 2 = μ i * z i ^ 2 := by
      intro z i hi
      rw [mul_pow, Real.sq_sqrt (hμ i hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (e2 x), Finset.sum_congr rfl (e2 y)] at h
    have hsq : (∑ i ∈ s, μ i * (x i * y i)) ≤
        Real.sqrt ((∑ i ∈ s, μ i * x i ^ 2) * ∑ i ∈ s, μ i * y i ^ 2) :=
      Real.le_sqrt_of_sq_le h
    rwa [Real.sqrt_mul hX] at hsq
  have hexp : ∑ i ∈ s, μ i * (x i + y i) ^ 2 =
      ∑ i ∈ s, μ i * x i ^ 2 + 2 * ∑ i ∈ s, μ i * (x i * y i) + ∑ i ∈ s, μ i * y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  nlinarith

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

open Classical in
/-- `levelNormSq` only sees live histories. -/
theorem levelNormSq_congr {f g : Fn d} {t : ℕ} (h : ∀ w : Word d t, T.live w → f t w = g t w) :
    T.levelNormSq f t = T.levelNormSq g t := by
  unfold levelNormSq
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rw [h w hw]
  · rfl

open Classical in
/-- A function vanishing on live histories of length `t` has level norm `0`. -/
theorem levelNormSq_eq_zero {f : Fn d} {t : ℕ} (h : ∀ w : Word d t, T.live w → f t w = 0) :
    T.levelNormSq f t = 0 := by
  unfold levelNormSq
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with hw
  · rw [h w hw]; ring
  · rfl

open Classical in
/-- **The level `p₀`-moment of `DA`** from scale.md (6) (`MomentMax`). -/
theorem momentMax_level (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {p₀ C₀ : ℝ}
    (h : MomentMax T b p₀ C₀) (t : ℕ) :
    ∑ w : Word d t, (if T.live w then mass d t * T.exactA b t w ^ p₀ else 0) ≤ C₀ := by
  refine le_trans ?_ (h t)
  unfold nomE
  refine Finset.sum_le_sum fun w _ => ?_
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  split_ifs with hw
  · refine mul_le_mul_of_nonneg_left ?_ hm
    have hA : 0 ≤ T.exactA b t w := mul_nonneg (Dw_pos b hb t w).le (T.Aw_nonneg hd t w hw)
    have hW := T.W_nonneg hd b hb t w
    refine le_trans ?_ (le_liveMax T.liveP _ t w hw)
    linarith [Real.rpow_nonneg hW p₀]
  · exact mul_nonneg hm (liveMaxFrom_nonneg _ _ _ t w)

end DeletionTree

open Classical in
/-- **The level exponential moment of the damping charge** from scale.md §6 (`DampedMoments`,
second clause). -/
theorem dampedMoments_expLevel {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V]
    (P : DirectedProblem V d) (b : Factor d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp : ℕ) {p₀ a C : ℝ} (h : DampedMoments hd P b Dp rb bexp p₀ a C) (t : ℕ) :
    ∑ w : Word d t, (if (P.toTree hd).live w then
      mass d t * Real.exp (a * P.dampCharge Dp rb t w) else 0) ≤ C := by
  refine le_trans ?_ (h.2.1 t)
  unfold nomE
  refine Finset.sum_le_sum fun w _ => ?_
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  split_ifs with hw
  · refine mul_le_mul_of_nonneg_left ?_ hm
    have hU : 0 ≤ P.dampU Dp rb bexp t w :=
      (Dw_pos _ (fun t w ℓ => P.dampStep_pos Dp hDp rb bexp t w ℓ) t w).le
    refine le_trans ?_ (le_liveMax P.liveP _ t w hw)
    linarith [Real.rpow_nonneg hU (-a)]
  · exact mul_nonneg hm (liveMaxFrom_nonneg _ _ _ t w)

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

open Classical in
/-- **CUT** (algorithm.md §3, "Hölder gives `‖DA 1_{H>H₀}‖_{2,μ_t} ≤ s/2`"): from a level
`p`-moment of `X ≥ 0` and a level exponential moment of `R`, Hölder at the exponents `p/2` and
`p/(p-2)` and Markov's inequality `μ{R > H₀} ≤ e^{-aH₀} Σ μ e^{aR}` give
`Σ_{live} μ X² 1{R > H₀} ≤ C₀^{2/p} C'^{1-2/p} e^{-a(1-2/p)H₀}` (live masses are at most one and
need not sum to one). -/
theorem cut_holder (t : ℕ) (X R : Fn d) {p a C₀ C' H₀ : ℝ} (hp : 2 < p) (ha : 0 < a)
    (hX : ∀ w : Word d t, T.live w → 0 ≤ X t w)
    (hmom : ∑ w : Word d t, (if T.live w then mass d t * X t w ^ p else 0) ≤ C₀)
    (hexp : ∑ w : Word d t, (if T.live w then mass d t * Real.exp (a * R t w) else 0) ≤ C') :
    ∑ w : Word d t, (if T.live w then
        mass d t * X t w ^ 2 * (if H₀ < R t w then 1 else 0) else 0) ≤
      C₀ ^ (2 / p) * C' ^ (1 - 2 / p) * Real.exp (-(a * (1 - 2 / p) * H₀)) := by
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p < 1 := (div_lt_one hp0).2 hp
  have h2p0 : 0 < 2 / p := by positivity
  set θ : ℝ := 1 - 2 / p with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hP1 : 1 < p / 2 := by linarith
  have hPQ : (p / 2).HolderConjugate θ⁻¹ := by
    refine Real.holderConjugate_iff.2 ⟨hP1, ?_⟩
    rw [inv_inv, hθ]
    field_simp
    ring
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  -- the two Hölder factors
  set μ : Word d t → ℝ := fun w => if T.live w then mass d t else 0 with hμ
  set ind : Word d t → ℝ := fun w => if H₀ < R t w then 1 else 0 with hind
  set Y : Word d t → ℝ := fun w => if T.live w then X t w else 0 with hY
  have hμ0 : ∀ w, 0 ≤ μ w := fun w => by simp only [hμ]; split_ifs <;> linarith
  have hY0 : ∀ w, 0 ≤ Y w := fun w => by
    simp only [hY]; split_ifs with hw
    · exact hX w hw
    · exact le_rfl
  have hind0 : ∀ w, 0 ≤ ind w := fun w => by simp only [hind]; split_ifs <;> norm_num
  set f : Word d t → ℝ := fun w => μ w ^ (2 / p) * Y w ^ (2 : ℕ) with hf
  set g : Word d t → ℝ := fun w => μ w ^ θ * ind w with hg
  have hf0 : ∀ w ∈ (Finset.univ : Finset (Word d t)), 0 ≤ f w := fun w _ =>
    mul_nonneg (Real.rpow_nonneg (hμ0 w) _) (sq_nonneg _)
  have hg0 : ∀ w ∈ (Finset.univ : Finset (Word d t)), 0 ≤ g w := fun w _ =>
    mul_nonneg (Real.rpow_nonneg (hμ0 w) _) (hind0 w)
  -- the left side is `Σ f g`
  have hLHS : ∑ w : Word d t, (if T.live w then
      mass d t * X t w ^ 2 * (if H₀ < R t w then 1 else 0) else 0) = ∑ w : Word d t, f w * g w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hf, hg, hμ, hY, hind]
    by_cases hw : T.live w
    · simp only [if_pos hw]
      have : mass d t ^ (2 / p) * mass d t ^ θ = mass d t := by
        rw [← Real.rpow_add' hm (by rw [hθ]; norm_num), hθ, show 2 / p + (1 - 2 / p) = 1 by ring,
          Real.rpow_one]
      calc mass d t * X t w ^ 2 * (if H₀ < R t w then 1 else 0)
          = (mass d t ^ (2 / p) * mass d t ^ θ) * X t w ^ 2 * (if H₀ < R t w then 1 else 0) := by
            rw [this]
        _ = _ := by ring
    · simp only [if_neg hw]
      rw [Real.zero_rpow h2p0.ne']
      ring
  -- `Σ f^{p/2} = Σ μ X^p`
  have hfP : ∑ w : Word d t, f w ^ (p / 2) =
      ∑ w : Word d t, (if T.live w then mass d t * X t w ^ p else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hf]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ0 w) _) (sq_nonneg _), ← Real.rpow_mul (hμ0 w),
      show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (hY0 w), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    simp only [hμ, hY]
    split_ifs
    · rfl
    · rw [Real.zero_rpow hp0.ne']; ring
  -- `Σ g^{1/θ} = Σ μ 1{R > H₀} ≤ e^{-aH₀} C'`
  have hgQ : ∑ w : Word d t, g w ^ θ⁻¹ ≤ C' * Real.exp (-(a * H₀)) := by
    have e1 : ∀ w, g w ^ θ⁻¹ = μ w * ind w := by
      intro w
      simp only [hg]
      rw [Real.mul_rpow (Real.rpow_nonneg (hμ0 w) _) (hind0 w), ← Real.rpow_mul (hμ0 w),
        mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
      simp only [hind]
      split_ifs
      · rw [Real.one_rpow]
      · rw [Real.zero_rpow (inv_pos.2 hθ0).ne']
    have e2 : ∀ w, μ w * ind w ≤ Real.exp (-(a * H₀)) *
        (if T.live w then mass d t * Real.exp (a * R t w) else 0) := by
      intro w
      simp only [hμ, hind]
      split_ifs with hw hR hR
      · have : 1 ≤ Real.exp (-(a * H₀)) * Real.exp (a * R t w) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        nlinarith
      · have : 0 ≤ Real.exp (-(a * H₀)) * (mass d t * Real.exp (a * R t w)) := by positivity
        linarith
      · simp
      · simp
    calc ∑ w : Word d t, g w ^ θ⁻¹ = ∑ w : Word d t, μ w * ind w := Finset.sum_congr rfl fun w _ => e1 w
      _ ≤ ∑ w : Word d t, Real.exp (-(a * H₀)) *
            (if T.live w then mass d t * Real.exp (a * R t w) else 0) :=
          Finset.sum_le_sum fun w _ => e2 w
      _ = Real.exp (-(a * H₀)) * ∑ w : Word d t,
            (if T.live w then mass d t * Real.exp (a * R t w) else 0) := by rw [Finset.mul_sum]
      _ ≤ Real.exp (-(a * H₀)) * C' := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = C' * Real.exp (-(a * H₀)) := mul_comm _ _
  -- nonnegativity of the bounds
  have hS1 : 0 ≤ ∑ w : Word d t, f w ^ (p / 2) :=
    Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf0 w (Finset.mem_univ _)) _
  have hS2 : 0 ≤ ∑ w : Word d t, g w ^ θ⁻¹ :=
    Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hg0 w (Finset.mem_univ _)) _
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hPQ hf0 hg0
  rw [hLHS]
  refine hH.trans ?_
  have hinvP : 1 / (p / 2) = 2 / p := by field_simp
  have hinvQ : 1 / θ⁻¹ = θ := by rw [one_div, inv_inv]
  rw [hinvP, hinvQ]
  have h1 : (∑ w : Word d t, f w ^ (p / 2)) ^ (2 / p) ≤ C₀ ^ (2 / p) :=
    Real.rpow_le_rpow hS1 (hfP ▸ hmom) h2p0.le
  have h2 : (∑ w : Word d t, g w ^ θ⁻¹) ^ θ ≤ (C' * Real.exp (-(a * H₀))) ^ θ :=
    Real.rpow_le_rpow hS2 hgQ hθ0.le
  have hC' : 0 ≤ C' := by
    have : 0 ≤ ∑ w : Word d t, (if T.live w then mass d t * Real.exp (a * R t w) else 0) :=
      Finset.sum_nonneg fun w _ => by split_ifs <;> positivity
    linarith
  have h3 : (C' * Real.exp (-(a * H₀))) ^ θ = C' ^ θ * Real.exp (-(a * θ * H₀)) := by
    rw [Real.mul_rpow hC' (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [h3] at h2
  have hA : 0 ≤ (∑ w : Word d t, f w ^ (p / 2)) ^ (2 / p) := Real.rpow_nonneg hS1 _
  have hB : 0 ≤ (∑ w : Word d t, g w ^ θ⁻¹) ^ θ := Real.rpow_nonneg hS2 _
  calc (∑ w : Word d t, f w ^ (p / 2)) ^ (2 / p) * (∑ w : Word d t, g w ^ θ⁻¹) ^ θ
      ≤ C₀ ^ (2 / p) * (C' ^ θ * Real.exp (-(a * θ * H₀))) :=
        mul_le_mul h1 h2 hB (le_trans hA h1)
    _ = C₀ ^ (2 / p) * C' ^ θ * Real.exp (-(a * θ * H₀)) := by ring

open Classical in
/-- **ERR** (algorithm.md §3, "A multiplier equal to `D/U` on `H ≤ H₀` … and between zero and `D/U`
elsewhere"): with `DA = ρ · UA`, `UA ≥ 0`, `0 ≤ m ≤ ρ`, `m ≤ B` and `m = ρ` on `{R ≤ H₀}`,
`m f - DA = m (f - UA) - (ρ - m) UA` with `|(ρ - m) UA| ≤ DA 1{R > H₀}`, so by Minkowski
`‖m f - DA‖_{μ_t} ≤ B ‖f - UA‖_{μ_t} + ‖DA 1{R > H₀}‖_{μ_t}`. -/
theorem err_mult (t : ℕ) (m fa ua da ρv R : Fn d) {B H₀ s₁ s₂ : ℝ} (hB : 0 ≤ B) (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂)
    (hlive : ∀ w : Word d t, T.live w → da t w = ρv t w * ua t w ∧ 0 ≤ ua t w ∧ 0 ≤ m t w ∧
      m t w ≤ ρv t w ∧ m t w ≤ B ∧ (R t w ≤ H₀ → m t w = ρv t w))
    (hfa : T.levelNormSq (fun tt w => fa tt w - ua tt w) t ≤ s₁ ^ 2)
    (hcut : ∑ w : Word d t, (if T.live w then
        mass d t * da t w ^ 2 * (if H₀ < R t w then 1 else 0) else 0) ≤ s₂ ^ 2) :
    T.levelNormSq (fun tt w => m tt w * fa tt w - da tt w) t ≤ (B * s₁ + s₂) ^ 2 := by
  set μ : Word d t → ℝ := fun w => if T.live w then mass d t else 0 with hμ
  have hμ0 : ∀ w ∈ (Finset.univ : Finset (Word d t)), 0 ≤ μ w := by
    intro w _
    simp only [hμ]
    split_ifs
    · unfold mass; positivity
    · exact le_rfl
  set X : Word d t → ℝ := fun w => B * |fa t w - ua t w| with hX
  set Y : Word d t → ℝ := fun w => |da t w| * (if H₀ < R t w then 1 else 0) with hY
  -- pointwise bound
  have hpt : ∀ w : Word d t, (if T.live w then mass d t * (m t w * fa t w - da t w) ^ 2 else 0) ≤
      μ w * (X w + Y w) ^ 2 := by
    intro w
    simp only [hμ]
    by_cases hw : T.live w
    · rw [if_pos hw, if_pos hw]
      have hm0 : 0 ≤ mass d t := by unfold mass; positivity
      refine mul_le_mul_of_nonneg_left ?_ hm0
      obtain ⟨hda, hua, hm, hmρ, hmB, hRm⟩ := hlive w hw
      have hdecomp : m t w * fa t w - da t w = m t w * (fa t w - ua t w) - (ρv t w - m t w) * ua t w := by
        rw [hda]; ring
      have h1 : |m t w * (fa t w - ua t w)| ≤ X w := by
        rw [hX, abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_right hmB (abs_nonneg _)
      have h2 : |(ρv t w - m t w) * ua t w| ≤ Y w := by
        simp only [hY]
        have hρ0 : 0 ≤ ρv t w := le_trans hm hmρ
        have hda0 : 0 ≤ da t w := by rw [hda]; exact mul_nonneg hρ0 hua
        rw [abs_of_nonneg hda0]
        split_ifs with hHR
        · rw [abs_of_nonneg (mul_nonneg (by linarith) hua), mul_one, hda]
          exact mul_le_mul_of_nonneg_right (by linarith) hua
        · rw [hRm (le_of_not_gt hHR), sub_self, zero_mul, abs_zero, mul_zero]
      have h3 : |m t w * fa t w - da t w| ≤ X w + Y w := by
        rw [hdecomp]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have h4 : 0 ≤ X w + Y w := le_trans (abs_nonneg _) h3
      calc (m t w * fa t w - da t w) ^ 2 = |m t w * fa t w - da t w| ^ 2 := (sq_abs _).symm
        _ ≤ (X w + Y w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    · rw [if_neg hw, if_neg hw, zero_mul]
  have hsum : T.levelNormSq (fun tt w => m tt w * fa tt w - da tt w) t ≤
      ∑ w : Word d t, μ w * (X w + Y w) ^ 2 := Finset.sum_le_sum fun w _ => hpt w
  refine hsum.trans ((wsum_sq_add_le _ μ X Y hμ0).trans ?_)
  have hXs : Real.sqrt (∑ w : Word d t, μ w * X w ^ 2) ≤ B * s₁ := by
    have e : ∑ w : Word d t, μ w * X w ^ 2 =
        B ^ 2 * T.levelNormSq (fun tt w => fa tt w - ua tt w) t := by
      unfold levelNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hμ, hX]
      split_ifs
      · rw [mul_pow, sq_abs]; ring
      · ring
    rw [e]
    calc Real.sqrt (B ^ 2 * T.levelNormSq (fun tt w => fa tt w - ua tt w) t)
        ≤ Real.sqrt (B ^ 2 * s₁ ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfa (sq_nonneg _))
      _ = B * s₁ := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg hB hs₁)]
  have hYs : Real.sqrt (∑ w : Word d t, μ w * Y w ^ 2) ≤ s₂ := by
    have e : ∑ w : Word d t, μ w * Y w ^ 2 = ∑ w : Word d t, (if T.live w then
        mass d t * da t w ^ 2 * (if H₀ < R t w then 1 else 0) else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hμ, hY]
      split_ifs <;> simp [sq_abs]
    rw [e]
    calc _ ≤ Real.sqrt (s₂ ^ 2) := Real.sqrt_le_sqrt hcut
      _ = s₂ := Real.sqrt_sq hs₂
  have h0 : 0 ≤ Real.sqrt (∑ w : Word d t, μ w * X w ^ 2) +
      Real.sqrt (∑ w : Word d t, μ w * Y w ^ 2) := by positivity
  exact pow_le_pow_left₀ h0 (add_le_add hXs hYs) 2

end DeletionTree

/-- `L = log((2n+2)/s) ≥ 1` for `0 < s < 1/2`. -/
theorem one_le_scaleL (n : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) : 1 ≤ scaleL n s := by
  unfold scaleL
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he : Real.exp 1 < 4 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
    have := (abs_le.1 h).2
    norm_num at this
    linarith
  have h4 : 4 < (2 * (n : ℝ) + 2) / s := by
    rw [lt_div_iff₀ hs]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  linarith

/-- `s = (2n+2) e^{-L}`. -/
theorem exp_neg_scaleL (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Real.exp (-scaleL n s) = s / (2 * (n : ℝ) + 2) := by
  unfold scaleL
  have hpos : 0 < (2 * (n : ℝ) + 2) / s := by positivity
  rw [Real.exp_neg, Real.exp_log hpos, inv_div]

/-- **The cutoff constant** (algorithm.md §3, "`H₀ = C log((2n+2)/s)` … for `C` sufficiently
large"): for `A ≥ 0`, `c > 0`, `B > 0` there is `C_H ≥ 0` with
`A e^{-c C_H L} ≤ (s/B)²` for all `n` and `s ∈ (0, 1/2)`. -/
theorem cut_const {A c B : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 < B) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 →
      A * Real.exp (-(c * (CH * scaleL n s))) ≤ (s / B) ^ 2 := by
  set M : ℝ := A * B ^ 2 / 4 with hM
  have hM0 : 0 ≤ M := by positivity
  set κ : ℝ := Real.log (M + 1) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by linarith)
  refine ⟨(2 + κ) / c, by positivity, fun n s hs hs2 => ?_⟩
  set L := scaleL n s with hL
  have hL1 : 1 ≤ L := one_le_scaleL n hs hs2
  have hexp : c * ((2 + κ) / c * L) = 2 * L + κ * L := by field_simp
  rw [hexp]
  -- `s ≥ 2 e^{-L}`
  have hsL : 2 * Real.exp (-L) ≤ s := by
    have h := exp_neg_scaleL n hs
    rw [← hL] at h
    rw [h]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκL : M + 1 ≤ Real.exp (κ * L) := by
    have : Real.exp κ ≤ Real.exp (κ * L) := Real.exp_le_exp.2 (by nlinarith)
    rw [hκ, Real.exp_log (by linarith)] at this
    exact this
  have key : A * Real.exp (-(2 * L + κ * L)) ≤ (2 * Real.exp (-L) / B) ^ 2 := by
    have e1 : Real.exp (-(2 * L + κ * L)) = Real.exp (-L) ^ 2 / Real.exp (κ * L) := by
      rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [e1, div_pow]
    have hE : 0 < Real.exp (-L) ^ 2 := by positivity
    have hEκ : 0 < Real.exp (κ * L) := Real.exp_pos _
    rw [mul_div_assoc', div_le_div_iff₀ hEκ (by positivity)]
    have hAB : A * B ^ 2 = 4 * M := by rw [hM]; ring
    nlinarith [mul_le_mul_of_nonneg_left hκL (le_of_lt hE)]
  refine key.trans ?_
  have h0 : 0 ≤ 2 * Real.exp (-L) / B := by positivity
  have h1 : 2 * Real.exp (-L) / B ≤ s / B := div_le_div_of_nonneg_right hsL hB.le
  exact pow_le_pow_left₀ h0 h1 2

end CritFPTAS
