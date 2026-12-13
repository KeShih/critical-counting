import CriticalCounting.HardCore.Product.Basic

/-!
# The product estimate and the clipping estimate

Paper, §2 ("From Gram matching to a nonlinear identity"):

"Consequently the projection map `f ↦ v_f` approximately respects products in empirical `L¹`.
More precisely, if `fg = k` on a live piece then `‖v_f v_g − v_k‖_{1,ν_{t,b}} ≤ C δ`.
Here the representatives can be from the current or pulled bases, with the appropriate forecasts
on the piece. Indeed `v_f w_g − v_k` has true `L²` norm `O(δ)` by the fine precision on `w_g`
paying the sup norm of `v_f`. As a formal combination of pair products its empirical `L²` norm is
also `O(δ)`. Replacing `w_g` by `v_g` costs `O(δ)` in empirical `L¹` by Cauchy–Schwarz. Sums of a
fixed number of such identities follow in the same way."

"Let `C(x)` denote clipping to `[0, 2]`. On live rows `1 − (Y_t − 1)²` is the square of the
analytic readout `√(F(y)(2 − F(y)))` ... Thus
`‖p_t − C(p_t)‖²_{2,ν_t} ≤ ∫ [(p_t − 1)² − 1]_+ dν_t = O(δ)`, by comparing with the nonnegative
square of the projected readout. Constants here can be represented by the literal `1` on the
piece. The pulled version gives the same bound for `q_i`."

## Main results

* `product_estimate`: for a finite family of identities `Σ_j f_j g_j = k` on the support of the
  true weights `μ`, projections `v_{f_j}, v_{g_j}, w_{g_j}, v_k` given by coefficient vectors over a
  list of real tests `ψ`, with true accuracies `δf, δg, δw, δk`, sup bound `S_j` of `v_{f_j}`,
  bound `G_j` of `g_j` and entrywise Gram matching within `εG` of the tests and their formal pair
  products (`pairList ψ`) between `μ` and `ν`:
  `‖Σ_j v_{f_j} v_{g_j} − v_k‖_{1,ν} ≤ √m (Σ_j (S_j δw_j + G_j δf_j) + δk + (Σ_j Bf_j Bw_j + Bk) √εG)
     + Σ_j (V_j + Bf_j √εG)(δw_j + δg_j + Bd_j √εG)`,
  where `m ≥ ν(Ω)`, `V_j ≥ ‖v_{f_j}‖_{2,μ}` and the `B`'s bound the `ℓ¹` coefficient norms of
  `v_{f_j}`, `w_{g_j}`, `v_{g_j} − w_{g_j}`, `v_k`.
* `sq_sub_clip02_le_posPart`, `posPart_le_abs`: `(p − C(p))² ≤ [(p − 1)² − 1]_+ ≤ |s² + p² − 2p|`
  for every real `s` (comparison with a nonnegative square).
* `clip_estimate`: with `s = √(Y(2 − Y))` (any real `s` with `s² + Y² = 2Y` on the true support),
  `‖p − C(p)‖_{2,ν} ≤ √(clipBound m M δ δ' B B' εG)` (the product estimate for the two-term
  identity `s·s + Y·Y = 2Y·1`).

## Deviations

* One piece: a single pair of weights `μ, ν`.  The paper matches Gram entries on each live-slot
  piece `b`; matching on every piece within `ε` gives matching of the sums within (number of
  pieces)`·ε`, and the `L¹` bounds add over pieces.
* The paper's `O(δ)` constants are explicit; the fine precision enters as the separate accuracy
  `δw` (the paper chooses it so that `S δw ≤ δ`), and the Gram error as `√εG` times coefficient
  norms (the paper's `e^{CS − AS/2} ≤ δ`).
* The bound `‖v_f‖_{2,μ} ≤ V` (and the sup bounds) are hypotheses of `product_estimate`; in
  `clip_estimate` and in `Composite.lean` they are derived from tests bounded by one (indicators)
  and the `ℓ¹` coefficient bounds ("coefficient `ℓ¹` norm, hence sup norm").
-/

noncomputable section

namespace CriticalCounting.Product

open Complex Finset CriticalCounting.Nonlinear

variable {Ω : Type*} [Fintype Ω]

/-- **The product estimate.**  If `Σ_j f_j g_j = k` on the true support, then
`‖Σ_j v_{f_j} v_{g_j} − v_k‖_{1,ν}` is bounded by the true accuracies, the fine precision paying
the sup norm of `v_{f_j}`, and Gram matching of the tests and their formal pair products. -/
theorem product_estimate {ι J : Type*} [Fintype ι] [Fintype J]
    {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (ψ : ι → Ω → ℝ) {εG m : ℝ}
    (hgram : ∀ A B, |gram μ (pairList ψ) A B - gram ν (pairList ψ) A B| ≤ εG)
    (hm : ∑ ω, ν ω ≤ m)
    (f g : J → Ω → ℂ) (k : Ω → ℂ) (hident : ∀ ω, μ ω ≠ 0 → ∑ j, f j ω * g j ω = k ω)
    (vf vg wg : J → Ω → ℂ) (vk : Ω → ℂ) (cf cg cw : J → ι → ℂ) (ck : ι → ℂ)
    (hvf_rep : ∀ j ω, vf j ω = cfit ψ (cf j) ω) (hvg_rep : ∀ j ω, vg j ω = cfit ψ (cg j) ω)
    (hwg_rep : ∀ j ω, wg j ω = cfit ψ (cw j) ω) (hvk_rep : ∀ ω, vk ω = cfit ψ ck ω)
    {δf δg δw S G V Bf Bw Bd : J → ℝ} {δk Bk : ℝ}
    (hvf : ∀ j, l2 μ (fun ω => vf j ω - f j ω) ≤ δf j)
    (hvg : ∀ j, l2 μ (fun ω => vg j ω - g j ω) ≤ δg j)
    (hwg : ∀ j, l2 μ (fun ω => wg j ω - g j ω) ≤ δw j)
    (hvk : l2 μ (fun ω => vk ω - k ω) ≤ δk)
    (hS : ∀ j, 0 ≤ S j) (hsup : ∀ j ω, μ ω ≠ 0 → ‖vf j ω‖ ≤ S j)
    (hG : ∀ j, 0 ≤ G j) (hgb : ∀ j ω, μ ω ≠ 0 → ‖g j ω‖ ≤ G j)
    (hV : ∀ j, l2 μ (vf j) ≤ V j)
    (hBf : ∀ j, cl1 (cf j) ≤ Bf j) (hBw : ∀ j, cl1 (cw j) ≤ Bw j)
    (hBd : ∀ j, cl1 (fun a => cg j a - cw j a) ≤ Bd j) (hBk : cl1 ck ≤ Bk) :
    l1 ν (fun ω => ∑ j, vf j ω * vg j ω - vk ω)
      ≤ Real.sqrt m * (∑ j, (S j * δw j + G j * δf j) + δk + (∑ j, Bf j * Bw j + Bk) * Real.sqrt εG)
        + ∑ j, (V j + Bf j * Real.sqrt εG) * (δw j + δg j + Bd j * Real.sqrt εG) := by
  have hψ := gram_of_pairList ψ hgram
  have he : 0 ≤ Real.sqrt εG := Real.sqrt_nonneg _
  -- split off the fine products
  have hsplit : (fun ω => ∑ j, vf j ω * vg j ω - vk ω)
      = fun ω => (∑ j, vf j ω * wg j ω - vk ω) + ∑ j, vf j ω * (vg j ω - wg j ω) := by
    funext ω
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  -- (a) the true `L²` norm of `Σ v_f w_g − v_k`
  have htrue : l2 μ (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
      ≤ ∑ j, (S j * δw j + G j * δf j) + δk := by
    have hcongr : l2 μ (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
        = l2 μ (fun ω => ∑ j, (vf j ω * (wg j ω - g j ω) + g j ω * (vf j ω - f j ω))
            + (k ω - vk ω)) := by
      apply l2_congr
      intro ω hω
      rw [← hident ω hω]
      have e : ∀ j, vf j ω * (wg j ω - g j ω) + g j ω * (vf j ω - f j ω)
          = vf j ω * wg j ω - f j ω * g j ω := fun j => by ring
      simp only [e, Finset.sum_sub_distrib]
      ring
    rw [hcongr]
    refine (l2_add_le hμ _ _).trans (add_le_add ?_ ?_)
    · refine (l2_sum_le hμ Finset.univ
        (fun j ω => vf j ω * (wg j ω - g j ω) + g j ω * (vf j ω - f j ω))).trans
        (Finset.sum_le_sum fun j _ => (l2_add_le hμ _ _).trans (add_le_add ?_ ?_))
      · exact (l2_mul_le hμ (hS j) (hsup j) _).trans
          (mul_le_mul_of_nonneg_left (hwg j) (hS j))
      · exact (l2_mul_le hμ (hG j) (hgb j) _).trans
          (mul_le_mul_of_nonneg_left (hvf j) (hG j))
    · rw [l2_sub_comm]; exact hvk
  -- (b) Gram transfer of the formal pair combination
  have hrep : (fun ω => ∑ j, vf j ω * wg j ω - vk ω) = cfit (pairList ψ) (pairCoeff cf cw ck) := by
    funext ω
    rw [cfit_pairCoeff]
    simp only [hvf_rep, hwg_rep, hvk_rep]
  have hcl : cl1 (pairCoeff cf cw ck) ≤ ∑ j, Bf j * Bw j + Bk := by
    refine (cl1_pairCoeff_le cf cw ck).trans (add_le_add (Finset.sum_le_sum fun j _ => ?_) hBk)
    exact mul_le_mul (hBf j) (hBw j) (cl1_nonneg _) ((cl1_nonneg _).trans (hBf j))
  have hfine : l1 ν (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
      ≤ Real.sqrt m * (∑ j, (S j * δw j + G j * δf j) + δk
          + (∑ j, Bf j * Bw j + Bk) * Real.sqrt εG) := by
    have h1 := l1_le_mass hν (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
    have h2 := l2_cfit_le_of_gram hμ hν (pairList ψ) hgram (pairCoeff cf cw ck)
    rw [← hrep] at h2
    have hm' : Real.sqrt (∑ ω, ν ω) ≤ Real.sqrt m := Real.sqrt_le_sqrt hm
    have h3 : l2 ν (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
        ≤ ∑ j, (S j * δw j + G j * δf j) + δk + (∑ j, Bf j * Bw j + Bk) * Real.sqrt εG := by
      have := mul_le_mul_of_nonneg_right hcl he
      linarith
    calc l1 ν (fun ω => ∑ j, vf j ω * wg j ω - vk ω)
        ≤ Real.sqrt (∑ ω, ν ω) * l2 ν (fun ω => ∑ j, vf j ω * wg j ω - vk ω) := h1
      _ ≤ Real.sqrt m * l2 ν (fun ω => ∑ j, vf j ω * wg j ω - vk ω) :=
          mul_le_mul_of_nonneg_right hm' (l2_nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  -- (c) replacing `w_g` by `v_g`: Cauchy–Schwarz and Gram transfer
  have hrepl : ∀ j, l1 ν (fun ω => vf j ω * (vg j ω - wg j ω))
      ≤ (V j + Bf j * Real.sqrt εG) * (δw j + δg j + Bd j * Real.sqrt εG) := by
    intro j
    have hfj : vf j = cfit ψ (cf j) := funext (hvf_rep j)
    have hdj : (fun ω => vg j ω - wg j ω) = cfit ψ (fun a => cg j a - cw j a) := by
      funext ω; rw [cfit_sub, hvg_rep, hwg_rep]
    have h1 : l2 ν (vf j) ≤ V j + Bf j * Real.sqrt εG := by
      have h := l2_cfit_le_of_gram hμ hν ψ hψ (cf j)
      rw [← hfj] at h
      have := mul_le_mul_of_nonneg_right (hBf j) he
      linarith [hV j]
    have h2 : l2 ν (fun ω => vg j ω - wg j ω) ≤ δw j + δg j + Bd j * Real.sqrt εG := by
      have h := l2_cfit_le_of_gram hμ hν ψ hψ (fun a => cg j a - cw j a)
      rw [← hdj] at h
      have h3 := l2_sub_le hμ (vg j) (g j) (wg j)
      have h4 : l2 μ (fun ω => g j ω - wg j ω) ≤ δw j := by
        rw [l2_sub_comm]; exact hwg j
      have := mul_le_mul_of_nonneg_right (hBd j) he
      linarith [hvg j]
    refine (l1_mul_le hν _ _).trans (mul_le_mul h1 h2 (l2_nonneg _ _) ?_)
    exact (l2_nonneg _ _).trans h1
  rw [hsplit]
  refine (l1_add_le ν hν _ _).trans (add_le_add hfine ?_)
  refine (l1_sum_le hν Finset.univ (fun j ω => vf j ω * (vg j ω - wg j ω))).trans ?_
  exact Finset.sum_le_sum fun j _ => hrepl j

/-! ### Clipping -/

/-- `(p − C(p))² ≤ [(p − 1)² − 1]_+`. -/
lemma sq_sub_clip02_le_posPart (p : ℝ) : (p - clip02 p) ^ 2 ≤ max ((p - 1) ^ 2 - 1) 0 := by
  unfold clip02
  rcases le_or_gt p 0 with h0 | h0
  · rw [min_eq_left (by linarith), max_eq_left h0]
    exact le_max_of_le_left (by nlinarith)
  · rcases le_or_gt p 2 with h2 | h2
    · rw [min_eq_left h2, max_eq_right h0.le, sub_self]
      norm_num
    · rw [min_eq_right h2.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_max_of_le_left (by nlinarith)

/-- Comparison with a nonnegative square: `[(p − 1)² − 1]_+ ≤ |s² + p² − 2p|`. -/
lemma posPart_le_abs (p s : ℝ) : max ((p - 1) ^ 2 - 1) 0 ≤ |s ^ 2 + p ^ 2 - 2 * p| := by
  refine max_le ?_ (abs_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  nlinarith [sq_nonneg s]

/-- `‖p − C(p)‖²_{2,ν} ≤ ∫ [(p − 1)² − 1]_+ dν ≤ ‖s² + p² − 2p‖_{1,ν}` for any real `s`. -/
theorem wnorm_clip_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (p s : Ω → ℝ) :
    wnorm ν (fun ω => p ω - clip02 (p ω))
      ≤ Real.sqrt (∑ ω, ν ω * max ((p ω - 1) ^ 2 - 1) 0) ∧
    Real.sqrt (∑ ω, ν ω * max ((p ω - 1) ^ 2 - 1) 0)
      ≤ Real.sqrt (∑ ω, ν ω * |s ω ^ 2 + p ω ^ 2 - 2 * p ω|) :=
  ⟨Real.sqrt_le_sqrt (Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sq_sub_clip02_le_posPart _) (hν ω)),
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (posPart_le_abs _ _) (hν ω))⟩

/-- The explicit clipping bound: `‖p − C(p)‖²_{2,ν} ≤ clipBound`. -/
def clipBound (m M δ δ' B B' εG : ℝ) : ℝ :=
  Real.sqrt m * (2 * B * δ' + 5 * δ + (2 * B * B' + 2 * B) * Real.sqrt εG)
    + (3 * Real.sqrt M + 2 * δ + 2 * B * Real.sqrt εG) * (δ' + δ + (B + B') * Real.sqrt εG)

lemma l2_ofReal_sub (ν : Ω → ℝ) (f g : Ω → ℝ) :
    l2 ν (fun ω => (f ω : ℂ) - (g ω : ℂ)) = wnorm ν (fun ω => f ω - g ω) := by
  rw [← l2_ofReal]
  congr 1
  funext ω
  push_cast
  ring

/-- **The clipping estimate.**  Let `s` be a real readout with `s² + Y² = 2Y` on the true support
(e.g. `s = √(Y(2 − Y))` for `Y ∈ [0, 2]`), `p, v_s` coarse projections of `Y, s` and `w_Y, w_s`
fine ones, all combinations of tests bounded by one, with Gram matching of the tests and their
pair products.  Then `‖p − C(p)‖_{2,ν} ≤ √(clipBound m M δ δ' B B' εG)`. -/
theorem clip_estimate {ι : Type*} [Fintype ι] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (ψ : ι → Ω → ℝ) (hψ : ∀ a ω, |ψ a ω| ≤ 1) {εG m M : ℝ}
    (hgram : ∀ A B, |gram μ (pairList ψ) A B - gram ν (pairList ψ) A B| ≤ εG)
    (hm : ∑ ω, ν ω ≤ m) (hM : ∑ ω, μ ω ≤ M)
    (Y s : Ω → ℝ) (hY : ∀ ω, μ ω ≠ 0 → |Y ω| ≤ 2) (hs : ∀ ω, μ ω ≠ 0 → |s ω| ≤ 1)
    (hident : ∀ ω, μ ω ≠ 0 → s ω ^ 2 + Y ω ^ 2 = 2 * Y ω)
    (p vs wY ws : Ω → ℝ) (cp cs cwY cws : ι → ℝ)
    (hp : ∀ ω, p ω = fit ψ cp ω) (hvs : ∀ ω, vs ω = fit ψ cs ω)
    (hwY : ∀ ω, wY ω = fit ψ cwY ω) (hws : ∀ ω, ws ω = fit ψ cws ω)
    {δ δ' B B' : ℝ}
    (acc_p : wnorm μ (fun ω => p ω - Y ω) ≤ δ) (acc_s : wnorm μ (fun ω => vs ω - s ω) ≤ δ)
    (fine_Y : wnorm μ (fun ω => wY ω - Y ω) ≤ δ')
    (fine_s : wnorm μ (fun ω => ws ω - s ω) ≤ δ')
    (l1_p : ∑ a, |cp a| ≤ B) (l1_s : ∑ a, |cs a| ≤ B)
    (l1_wY : ∑ a, |cwY a| ≤ B') (l1_ws : ∑ a, |cws a| ≤ B') :
    wnorm ν (fun ω => p ω - clip02 (p ω)) ≤ Real.sqrt (clipBound m M δ δ' B B' εG) := by
  have hB : 0 ≤ B := le_trans (Finset.sum_nonneg fun a _ => abs_nonneg _) l1_p
  have hsM : Real.sqrt (∑ ω, μ ω) ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
  have hsupp : ∀ ω, μ ω ≠ 0 → ‖(p ω : ℂ)‖ ≤ B := fun ω _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, hp ω]; exact (abs_fit_le hψ cp ω).trans l1_p
  have hsups : ∀ ω, μ ω ≠ 0 → ‖(vs ω : ℂ)‖ ≤ B := fun ω _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, hvs ω]; exact (abs_fit_le hψ cs ω).trans l1_s
  -- `‖v_s‖_{2,μ} ≤ √M + δ`, `‖p‖_{2,μ} ≤ 2√M + δ`
  have hVs : l2 μ (fun ω => (vs ω : ℂ)) ≤ Real.sqrt M + δ := by
    have h1 := l2_sub_le hμ (fun ω => (vs ω : ℂ)) (fun ω => (s ω : ℂ)) (fun _ => 0)
    simp only [sub_zero] at h1
    have h2 : l2 μ (fun ω => (s ω : ℂ)) ≤ 1 * Real.sqrt (∑ ω, μ ω) :=
      l2_le_of_bound hμ zero_le_one fun ω hω => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hs ω hω
    rw [l2_ofReal_sub] at h1
    linarith
  have hVp : l2 μ (fun ω => (p ω : ℂ)) ≤ 2 * Real.sqrt M + δ := by
    have h1 := l2_sub_le hμ (fun ω => (p ω : ℂ)) (fun ω => (Y ω : ℂ)) (fun _ => 0)
    simp only [sub_zero] at h1
    have h2 : l2 μ (fun ω => (Y ω : ℂ)) ≤ 2 * Real.sqrt (∑ ω, μ ω) :=
      l2_le_of_bound hμ zero_le_two fun ω hω => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hY ω hω
    rw [l2_ofReal_sub] at h1
    linarith
  have hcl : ∀ c : ι → ℝ, cl1 (fun a => (c a : ℂ)) = ∑ a, |c a| := cl1_ofReal
  have hPE := product_estimate (J := Fin 2) hμ hν ψ hgram hm
    (f := ![fun ω => (s ω : ℂ), fun ω => (Y ω : ℂ)])
    (g := ![fun ω => (s ω : ℂ), fun ω => (Y ω : ℂ)])
    (k := fun ω => 2 * (Y ω : ℂ))
    (hident := fun ω hω => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have := hident ω hω
      have e : ((s ω ^ 2 + Y ω ^ 2 : ℝ) : ℂ) = ((2 * Y ω : ℝ) : ℂ) := by rw [this]
      push_cast at e
      rw [← e]; ring)
    (vf := ![fun ω => (vs ω : ℂ), fun ω => (p ω : ℂ)])
    (vg := ![fun ω => (vs ω : ℂ), fun ω => (p ω : ℂ)])
    (wg := ![fun ω => (ws ω : ℂ), fun ω => (wY ω : ℂ)])
    (vk := fun ω => 2 * (p ω : ℂ))
    (cf := ![fun a => (cs a : ℂ), fun a => (cp a : ℂ)])
    (cg := ![fun a => (cs a : ℂ), fun a => (cp a : ℂ)])
    (cw := ![fun a => (cws a : ℂ), fun a => (cwY a : ℂ)])
    (ck := fun a => 2 * (cp a : ℂ))
    (hvf_rep := Fin.forall_fin_two.mpr ⟨fun ω => by simp [cfit_ofReal, hvs],
      fun ω => by simp [cfit_ofReal, hp]⟩)
    (hvg_rep := Fin.forall_fin_two.mpr ⟨fun ω => by simp [cfit_ofReal, hvs],
      fun ω => by simp [cfit_ofReal, hp]⟩)
    (hwg_rep := Fin.forall_fin_two.mpr ⟨fun ω => by simp [cfit_ofReal, hws],
      fun ω => by simp [cfit_ofReal, hwY]⟩)
    (hvk_rep := fun ω => by
      simp only [cfit, hp, fit]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; ring)
    (δf := fun _ => δ) (δg := fun _ => δ) (δw := fun _ => δ') (S := fun _ => B)
    (G := ![1, 2]) (V := ![Real.sqrt M + δ, 2 * Real.sqrt M + δ]) (Bf := fun _ => B)
    (Bw := fun _ => B') (Bd := fun _ => B + B') (δk := 2 * δ) (Bk := 2 * B)
    (hvf := Fin.forall_fin_two.mpr ⟨by simpa [l2_ofReal_sub] using acc_s,
      by simpa [l2_ofReal_sub] using acc_p⟩)
    (hvg := Fin.forall_fin_two.mpr ⟨by simpa [l2_ofReal_sub] using acc_s,
      by simpa [l2_ofReal_sub] using acc_p⟩)
    (hwg := Fin.forall_fin_two.mpr ⟨by simpa [l2_ofReal_sub] using fine_s,
      by simpa [l2_ofReal_sub] using fine_Y⟩)
    (hvk := by
      have e : (fun ω => 2 * (p ω : ℂ) - 2 * (Y ω : ℂ)) = fun ω => 2 * ((p ω : ℂ) - (Y ω : ℂ)) := by
        funext ω; ring
      rw [e, l2_const_mul, l2_ofReal_sub]
      norm_num
      linarith)
    (hS := fun _ => hB)
    (hsup := Fin.forall_fin_two.mpr ⟨hsups, hsupp⟩)
    (hG := Fin.forall_fin_two.mpr ⟨zero_le_one, zero_le_two⟩)
    (hgb := Fin.forall_fin_two.mpr ⟨fun ω hω => by
        simp only [Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs]; exact hs ω hω,
      fun ω hω => by
        show ‖(Y ω : ℂ)‖ ≤ 2
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hY ω hω⟩)
    (hV := Fin.forall_fin_two.mpr ⟨hVs, hVp⟩)
    (hBf := Fin.forall_fin_two.mpr ⟨by simpa [hcl] using l1_s, by simpa [hcl] using l1_p⟩)
    (hBw := Fin.forall_fin_two.mpr ⟨by simpa [hcl] using l1_ws, by simpa [hcl] using l1_wY⟩)
    (hBd := Fin.forall_fin_two.mpr
      ⟨show cl1 (fun a => (cs a : ℂ) - (cws a : ℂ)) ≤ B + B' from
        (cl1_sub_le _ _).trans (by rw [hcl, hcl]; linarith),
      show cl1 (fun a => (cp a : ℂ) - (cwY a : ℂ)) ≤ B + B' from
        (cl1_sub_le _ _).trans (by rw [hcl, hcl]; linarith)⟩)
    (hBk := by
      unfold cl1
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
      norm_num
      linarith)
  -- identify the left side and the bound
  have hL : l1 ν (fun ω => ∑ j, (![fun ω => (vs ω : ℂ), fun ω => (p ω : ℂ)] : Fin 2 → Ω → ℂ) j ω
        * (![fun ω => (vs ω : ℂ), fun ω => (p ω : ℂ)] : Fin 2 → Ω → ℂ) j ω - 2 * (p ω : ℂ))
      = ∑ ω, ν ω * |vs ω ^ 2 + p ω ^ 2 - 2 * p ω| := by
    rw [← l1_ofReal]
    congr 1
    funext ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [hL] at hPE
  have hR : Real.sqrt m * (∑ j : Fin 2, ((fun _ => B) j * (fun _ => δ') j
        + (![1, 2] : Fin 2 → ℝ) j * (fun _ => δ) j) + 2 * δ
        + (∑ j : Fin 2, (fun _ => B) j * (fun _ => B') j + 2 * B) * Real.sqrt εG)
      + ∑ j : Fin 2, ((![Real.sqrt M + δ, 2 * Real.sqrt M + δ] : Fin 2 → ℝ) j
        + (fun _ => B) j * Real.sqrt εG) * ((fun _ => δ') j + (fun _ => δ) j
        + (fun _ => B + B') j * Real.sqrt εG) = clipBound m M δ δ' B B' εG := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, clipBound]
    ring
  rw [hR] at hPE
  exact ((wnorm_clip_le hν p vs).1.trans (wnorm_clip_le hν p vs).2).trans (Real.sqrt_le_sqrt hPE)

end CriticalCounting.Product
