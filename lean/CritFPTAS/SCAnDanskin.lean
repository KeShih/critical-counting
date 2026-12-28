import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# SCAn / DANSKIN: the envelope theorem on an interval with a unique maximizer

Obligation `snan` (spin-core shared analysis nodes), node **DANSKIN**.
Design log: `formalization/reports/SCAN-design.md` §DANSKIN.

## Source

`proof/scores.md` §(B9)–(B10): `S(u) = Σ_{ρ=±1} max_h {ρ(f(v)−f(u)) − A‖h‖²/2}` over the box
`h ∈ [0,1]^{2|X|}`; "By the Hessian bound each objective is strongly concave, so the maximizing `h^ρ`
is unique." and

> Differentiating the maximum gives `∂_j S(u) = Σ_ρ ρ[(1−h^ρ_{j,+}−h^ρ_{j,−}) z_j(v^ρ) − z_j(u)]`.
> The formula also holds one-sided at the boundary, by comparing the two maxima at the two
> optimizers and using continuity from uniqueness.

Risk register `SC-RISK-REGISTER.md` R-32: "(B10) needs an envelope (Danskin) theorem on a box, with
one-sided boundary derivatives. Mathlib has none."

## The target (frozen): `danskin`

One real parameter `t` on an interval `[a,b]` (the `j`-th coordinate of `u` in the cube, so the
derivative at an endpoint is one-sided: `HasDerivWithinAt … (Icc a b)`), a compact parameter set `K`
for the maximized variable, an objective `g` jointly continuous with a jointly continuous partial
`t`-derivative `g'`, and a **unique** maximizer `h₀` at `t₀`. Then the value function
`t ↦ sSup (g t '' K)` (an optimum as a definition, P16) has derivative `g' t₀ h₀` at `t₀` within
`[a,b]`.

## Proof DAG (all nodes proved in this file)

* DK-1 `exists_isMaxOn_of_continuousOn`/`valFn_eq` — the supremum is attained;
* DK-2 `argmax_near` — maximizers near `t₀` are near `h₀` ("continuity from uniqueness");
* DK-3 `taylor_unif` — first-order expansion in `t`, uniform for `h` near `h₀` (mean value
  inequality, joint continuity of `g'`);
* `danskin` — from DK-1..3 by the two-sided comparison of the source ("comparing the two maxima
  at the two optimizers").

Reused: Mathlib `IsCompact.exists_isMaxOn`, `IsCompact.uniformContinuousOn_of_continuous`,
`norm_image_sub_le_of_norm_hasDerivWithin_le`, `hasDerivWithinAt_iff_isLittleO`.
Negative search: no envelope/Danskin theorem in Mathlib (pin `0df444a`), the previous project or the
main line (grep `Danskin`, `envelope`, `sSup`+`HasDerivWithinAt`).
-/

namespace CritFPTAS.SCAn.Danskin

open Set Filter Topology

variable {E : Type*} [MetricSpace E]

/-- The value function `t ↦ sup_{h ∈ K} g(t,h)` (an optimum as a definition). -/
noncomputable def valFn (g : ℝ → E → ℝ) (K : Set E) (t : ℝ) : ℝ := sSup ((fun h => g t h) '' K)

/-! ### DK-1: the supremum is attained -/

theorem valFn_ge {g : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K) {t : ℝ}
    (hc : ContinuousOn (g t) K) {h : E} (hh : h ∈ K) : g t h ≤ valFn g K t :=
  le_csSup ((hK.image_of_continuousOn hc).bddAbove) ⟨h, hh, rfl⟩

theorem exists_valFn_eq {g : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {t : ℝ} (hc : ContinuousOn (g t) K) : ∃ h ∈ K, g t h = valFn g K t := by
  obtain ⟨h, hh, hmax⟩ := hK.exists_isMaxOn hne hc
  refine ⟨h, hh, le_antisymm (valFn_ge hK hc hh) (csSup_le (hne.image _) ?_)⟩
  rintro _ ⟨h', hh', rfl⟩
  exact hmax hh'

/-! ### Setting -/

variable {K : Set E} {a b : ℝ} {g g' : ℝ → E → ℝ}

theorem continuousOn_slice (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ K)) {t : ℝ}
    (ht : t ∈ Icc a b) : ContinuousOn (g t) K := by
  have : ContinuousOn (fun h => Function.uncurry g (t, h)) K :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) fun h hh => ⟨ht, hh⟩
  simpa using this

/-! ### DK-2: maximizers near `t₀` are near `h₀` -/

/-- **DK-2** ("using continuity from uniqueness", `scores.md` §(B10)). -/
theorem argmax_near (hK : IsCompact K) (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ K))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {h₀ : E} (hh₀ : h₀ ∈ K)
    (hmax : ∀ h ∈ K, g t₀ h ≤ g t₀ h₀) (huniq : ∀ h ∈ K, g t₀ h = g t₀ h₀ → h = h₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc a b, |t - t₀| < δ → ∀ h ∈ K, g t h = valFn g K t → dist h h₀ < η := by
  set A := K \ Metric.ball h₀ η with hA
  have hAc : IsCompact A := hK.diff Metric.isOpen_ball
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨1, one_pos, fun t _ _ h hh _ => ?_⟩
    by_contra hc
    have : h ∈ A := ⟨hh, fun hb => hc (Metric.mem_ball.mp hb)⟩
    rw [hAe] at this
    exact this
  -- the gap `γ` between the maximum and the maximum outside the ball
  have hcA : ContinuousOn (g t₀) A := (continuousOn_slice hg ht₀).mono sdiff_subset
  obtain ⟨h₁, hh₁, hmax₁⟩ := hAc.exists_isMaxOn hAne hcA
  have hlt : g t₀ h₁ < g t₀ h₀ := by
    rcases (hmax h₁ hh₁.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := huniq h₁ hh₁.1 h
      exact hh₁.2 (by rw [this]; exact Metric.mem_ball_self hη)
  set γ := g t₀ h₀ - g t₀ h₁ with hγ
  have hγ0 : 0 < γ := by linarith
  -- uniform continuity of `g` on the compact `Icc a b ×ˢ K`
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδc⟩ := huc (γ / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht htd h hh hhmax => ?_⟩
  by_contra hfar
  have hA' : h ∈ A := ⟨hh, fun hb => hfar (Metric.mem_ball.mp hb)⟩
  have hd1 : dist ((t, h) : ℝ × E) (t₀, h) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; simpa using htd
  have hd0 : dist ((t, h₀) : ℝ × E) (t₀, h₀) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; simpa using htd
  have e1 := hδc (t, h) ⟨ht, hh⟩ (t₀, h) ⟨ht₀, hh⟩ hd1
  have e0 := hδc (t, h₀) ⟨ht, hh₀⟩ (t₀, h₀) ⟨ht₀, hh₀⟩ hd0
  simp only [Function.uncurry_apply_pair, Real.dist_eq] at e1 e0
  have hle : g t h₀ ≤ g t h := by
    rw [hhmax]; exact valFn_ge hK (continuousOn_slice hg ht) hh₀
  have hA1 : g t₀ h ≤ g t₀ h₁ := hmax₁ hA'
  have := abs_lt.mp e1
  have := abs_lt.mp e0
  linarith

/-! ### DK-3: uniform first-order expansion in `t` -/

/-- **DK-3**: `|g(t,h) − g(t₀,h) − g'(t₀,h₀)(t−t₀)| ≤ ε|t−t₀|` for `t` near `t₀` and `h` near `h₀`
(mean value inequality on the segment, joint continuity of `g'` at `(t₀,h₀)`). -/
theorem taylor_unif (hg' : ContinuousOn (Function.uncurry g') (Icc a b ×ˢ K))
    (hd : ∀ h ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => g s h) (g' t h) (Icc a b) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {h₀ : E} (hh₀ : h₀ ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ t ∈ Icc a b, |t - t₀| < δ → ∀ h ∈ K, dist h h₀ < η →
      |g t h - g t₀ h - g' t₀ h₀ * (t - t₀)| ≤ ε * |t - t₀| := by
  have hc := hg' (t₀, h₀) ⟨ht₀, hh₀⟩
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδc⟩ := hc ε hε
  refine ⟨δ / 2, by positivity, δ / 2, by positivity, fun t ht htd h hh hhd => ?_⟩
  set s : Set ℝ := Icc a b ∩ Metric.ball t₀ (δ / 2) with hs
  have hsc : Convex ℝ s := (convex_Icc a b).inter (convex_ball t₀ (δ / 2))
  have ht₀s : t₀ ∈ s := ⟨ht₀, Metric.mem_ball_self (by positivity)⟩
  have hts : t ∈ s := ⟨ht, by rw [Metric.mem_ball, Real.dist_eq]; exact htd⟩
  have hder : ∀ x ∈ s, HasDerivWithinAt (fun r => g r h - g' t₀ h₀ * r) (g' x h - g' t₀ h₀) s x :=
    fun x hx => by
      have h1 : HasDerivWithinAt (fun s => g s h) (g' x h) s x :=
        (hd h hh x hx.1).mono inter_subset_left
      have h2 : HasDerivWithinAt (fun r => g' t₀ h₀ * r) (g' t₀ h₀) s x := by
        simpa using (hasDerivWithinAt_id x s).const_mul (g' t₀ h₀)
      exact h1.sub h2
  have hbound : ∀ x ∈ s, ‖g' x h - g' t₀ h₀‖ ≤ ε := fun x hx => by
    have hdist : dist ((x, h) : ℝ × E) (t₀, h₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hx2 := hx.2
      rw [Metric.mem_ball] at hx2
      constructor <;> linarith
    have := hδc ⟨hx.1, hh⟩ hdist
    rw [Real.dist_eq] at this
    exact (Real.norm_eq_abs _ ▸ this).le
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hsc ht₀s hts
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |g t h - g t₀ h - g' t₀ h₀ * (t - t₀)|
      = |(g t h - g' t₀ h₀ * t) - (g t₀ h - g' t₀ h₀ * t₀)| := by ring_nf
    _ ≤ ε * |t - t₀| := key

/-! ### The target (frozen), proved from DK-1..3 -/

/-- **DANSKIN** (frozen target). Source, `proof/scores.md` §(B10): "Differentiating the maximum gives
`∂_j S(u) = …`. The formula also holds one-sided at the boundary, by comparing the two maxima at
the two optimizers and using continuity from uniqueness."

For a compact `K`, an objective `g : ℝ → E → ℝ` jointly continuous on `[a,b] × K` with a jointly
continuous `t`-derivative `g'` (within `[a,b]`), and a unique maximizer `h₀ ∈ K` of `g t₀` at
`t₀ ∈ [a,b]`, the value function `valFn g K = (t ↦ sSup (g t '' K))` has derivative `g' t₀ h₀`
at `t₀` within `[a,b]` (one-sided at an endpoint). -/
theorem danskin (hK : IsCompact K) (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ K))
    (hg' : ContinuousOn (Function.uncurry g') (Icc a b ×ˢ K))
    (hd : ∀ h ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => g s h) (g' t h) (Icc a b) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {h₀ : E} (hh₀ : h₀ ∈ K)
    (hmax : ∀ h ∈ K, g t₀ h ≤ g t₀ h₀) (huniq : ∀ h ∈ K, g t₀ h = g t₀ h₀ → h = h₀) :
    HasDerivWithinAt (valFn g K) (g' t₀ h₀) (Icc a b) t₀ := by
  have hne : K.Nonempty := ⟨h₀, hh₀⟩
  have hv0 : valFn g K t₀ = g t₀ h₀ := by
    obtain ⟨h, hh, hgh⟩ := exists_valFn_eq hK hne (continuousOn_slice hg ht₀)
    rw [← hgh]
    exact le_antisymm (hmax h hh) (hgh ▸ valFn_ge hK (continuousOn_slice hg ht₀) hh₀)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, η, hη, hT⟩ := taylor_unif hg' hd ht₀ hh₀ hε
  obtain ⟨δ₂, hδ₂, hA⟩ := argmax_near hK hg ht₀ hh₀ hmax huniq hη
  have hnhds : Metric.ball t₀ (min δ₁ δ₂) ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [inter_mem_nhdsWithin (Icc a b) hnhds] with t ht
  have htd : |t - t₀| < min δ₁ δ₂ := by
    have := ht.2; rw [Metric.mem_ball, Real.dist_eq] at this; exact this
  have htd1 : |t - t₀| < δ₁ := lt_of_lt_of_le htd (min_le_left _ _)
  have htd2 : |t - t₀| < δ₂ := lt_of_lt_of_le htd (min_le_right _ _)
  obtain ⟨ht', hht', hgt'⟩ := exists_valFn_eq hK hne (continuousOn_slice hg ht.1)
  -- lower bound through `h₀`
  have hlow := hT t ht.1 htd1 h₀ hh₀ (by rw [dist_self]; exact hη)
  have hge : g t h₀ ≤ valFn g K t := valFn_ge hK (continuousOn_slice hg ht.1) hh₀
  -- upper bound through the maximizer at `t`
  have hup := hT t ht.1 htd1 ht' hht' (hA t ht.1 htd2 ht' hht' hgt')
  have hle0 : g t₀ ht' ≤ g t₀ h₀ := hmax ht' hht'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hv0]
  have l1 := abs_le.mp hlow
  have l2 := abs_le.mp hup
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg (t - t₀)]
  · rw [← hgt']; nlinarith [abs_nonneg (t - t₀)]

end CritFPTAS.SCAn.Danskin
