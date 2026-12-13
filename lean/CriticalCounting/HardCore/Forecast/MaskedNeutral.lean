import CriticalCounting.HardCore.Forecast.CalibratedChord
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Neutral cancellation for the actual masked chord mean (Appendix D.3, U7 input)

Use centered endpoint coordinates and the polynomial availability 1-ρ².
On a real neighborhood the physical mean has quadratic error by U5.
This proves the full real Fréchet derivative vanishes. Any complex
differentiable germ agreeing on this real slice has zero derivative too,
because the real directions span its complexified domain.

No existence of a holomorphic extension, contour estimates, or operator
bounds are assumed in the real result. The complex result is conditional
on the existence of a complex differentiable germ with the stated trace.

The final section distinguishes fixed deaths, boundary rows and interior
rows in a generic two-chart comparison. It uses a *global* latent union
and proves the exact algebraic transport for any representation. It does
not build the graph walk, verify its predicates or instantiate the lift.

Integration notes (review). **No inequality of (U7) itself is proved here.** Review scope (2026-12-13). This module contains no part of the (U7) inequalities of Appendix D.3: neither ||A_i w|| + ||A_i^* w|| <= p(D(w) + beta||Bw||) nor the bilinear bound. Here A_i is the lifted slope minus the real slope. What it proves is a scalar real fact. The masked mean M = (1 - rho^2)·E_i a#_i, which at binary rho is exactly the common-gate row of CalibratedChord, satisfies |M - 1| <= C||z||^2 near the all-live neutral pair, for both signs of rho; this is a corollary of live_control. Hence M(0) = 1 and the real Fréchet derivative vanishes there. The complex statement maskedMean_germ only transfers the vanishing differential at the single point 0 to a supplied holomorphic germ that agrees with M on a real open neighbourhood, not merely on the binary mask slice. No such germ is constructed here, although one exists because M is real-analytic near 0. Still open: holomorphy on a fixed tube around the whole box, the quadratic factorisation of M - 1 and the linear factorisation of each slope minus one with polynomial contour bounds, and the (T1) contour estimate with two-sign perturbations. The Raw section assumes the chart model rather than deriving it: one latent union U shared by both charts, fixed sets F and insert v F, and an untyped Ω with no measure. The Green-diagonal fact, the cutoff and the closure predicate are hypotheses, and the argument that the physical charts fit this model is paper-only (U7-Physical-Support.md). The case split agrees with different_gate_impossible: the signed identity is asserted only after the two gates are shown equal on all of Ω, and a forced departure (a = v not in F) lands in the stopped case. lifted_transport assumes the lift is a real algebra homomorphism of the commutative symbol algebra Ω → ℝ. Whether the paper's two similarities have this form is not verified here.
The chart model of the `Raw` section (shared latent union `U`, fixed sets `F` and `insert v F`, no measure on `Ω`) is an assumption, checked only on paper in U7-Physical-Support.md (refereed: correct at every row not stopped by (U18)).

Contributed through the Dot helper handoff resumed-forecast-20261213/U7/verified (sha256 be62dfad...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss.Chord

open Real Filter Asymptotics
open scoped Topology

/-- Offsets of the two child tuples from the neutral angle, and the common deletion. -/
abbrev Args (d : ℕ) (K : Type) := (Fin d → K) × (Fin d → K) × K

variable {d : ℕ} {δ b : ℝ} {ψ : ℝ ≃o ℝ}

def endpoint (x : Fin d → ℝ) (i : Fin d) : ℝ := yStar d + x i

/-- Analytic choice of gate applied to the actual integral coefficients.
The endpoints are represented by their offsets. -/
def maskedMean (ψ : ℝ ≃o ℝ) (δ b : ℝ) (z : Args d ℝ) : ℝ :=
  (1 - z.2.2 ^ 2) * slotAvg (coeff ψ δ b (endpoint z.1) (endpoint z.2.1))

/-- The analytic gate agrees with either common physical availability. -/
lemma maskedMean_row (ψ : ℝ ≃o ℝ) (δ b : ℝ) (x y : Fin d → ℝ) (live : Bool) :
    maskedMean ψ δ b (x, y, if live then 0 else 1) =
      slotAvg (row live ψ δ b (endpoint x) (endpoint y)) := by
  cases live <;> simp [maskedMean, row, slotAvg]

def neutralRadius (d : ℕ) : ℝ := min 1 (min (yStar d) (2 - yStar d))

lemma neutralRadius_pos (hd : 2 ≤ d) : 0 < neutralRadius d := by
  have h := angF_mem_Ico hd (fun _ : Fin d => yStar d)
  rw [angF_yStar hd] at h
  exact lt_min zero_lt_one (lt_min (yStar_pos hd) (sub_pos.mpr h.2))

private lemma endpoint_near (hd : 2 ≤ d) {r : ℝ} (hr : r ≤ neutralRadius d)
    (x : Fin d → ℝ) (hx : ‖x‖ ≤ r) : Box (endpoint x) ∧ energy (endpoint x) ≤ r ^ 2 := by
  have hx' : ∀ i, |x i| ≤ r := by
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx
  obtain ⟨_, h⟩ := le_min_iff.mp hr
  obtain ⟨hl, hu⟩ := le_min_iff.mp h
  constructor
  · intro i
    obtain ⟨hi, hi'⟩ := abs_le.mp (hx' i)
    unfold endpoint
    exact ⟨by linarith only [hl, hi], by linarith only [hu, hi']⟩
  · unfold energy
    apply slotAvg_le_const hd
    intro i
    rw [endpoint, add_sub_cancel_left]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hx' i) 2
    rwa [sq_abs] at hs

/-- The physical drift plus a purely quadratic common mask error.
The real extension is tested on both signs of the mask variable. -/
theorem maskedMean_quad (hd : 2 ≤ d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) (z : Args d ℝ) (hz : ‖z‖ ≤ neutralRadius d) :
    |maskedMean ψ δ b z - 1| ≤
      (1 + 2 * (2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2)) * ‖z‖ ^ 2 := by
  let K := 2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hx, hx'⟩ := endpoint_near hd hz z.1 (norm_fst_le z)
  obtain ⟨hy, hy'⟩ := endpoint_near hd hz z.2.1 ((norm_fst_le z.2).trans (norm_snd_le z))
  have hs := live_control hd hδ hsmall hgap hb hψ hx hy
  let M := slotAvg (coeff ψ δ b (endpoint z.1) (endpoint z.2.1))
  have hlo : 0 ≤ 1 - M := hs.2.2.1
  have hhi : 1 - M ≤ K * (‖z‖ ^ 2 + ‖z‖ ^ 2) :=
    hs.2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add hx' hy') hK)
  have hm : z.2.2 ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le z.2).trans (norm_snd_le z)) 2
    rwa [Real.norm_eq_abs, sq_abs] at h
  have hbnd : z.2.2 ^ 2 ≤ 1 :=
    hm.trans (pow_le_one₀ (norm_nonneg _) (le_min_iff.mp hz).1)
  have hlo' : 0 ≤ 1 - (1 - z.2.2 ^ 2) * M := by
    linarith only [sq_nonneg z.2.2, mul_nonneg (sub_nonneg.mpr hbnd) hlo]
  have hhi' := mul_le_of_le_one_left hlo (sub_le_self 1 (sq_nonneg z.2.2))
  change |(1 - z.2.2 ^ 2) * M - 1| ≤ (1 + 2 * K) * ‖z‖ ^ 2
  rw [abs_sub_comm, abs_of_nonneg hlo']
  linarith only [hm, hhi, hhi']

/-- The real neutral value and the exact vanishing derivative in all
2d+1 variables, with no differentiability premise on the real chord mean. -/
theorem maskedMean_flat (hd : 2 ≤ d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) :
    maskedMean ψ δ b (0 : Args d ℝ) = 1 ∧
      HasFDerivAt (maskedMean ψ δ b) (0 : Args d ℝ →L[ℝ] ℝ) 0 := by
  have hR := neutralRadius_pos hd
  have hq := maskedMean_quad hd hδ hsmall hgap hb hψ
  have hzero := hq 0 (by simpa using hR.le)
  have h0 : maskedMean ψ δ b (0 : Args d ℝ) = 1 := by
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hzero
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  refine ⟨h0, ?_⟩
  have hg : (fun z : Args d ℝ => maskedMean ψ δ b z - 1) =O[𝓝 0] (fun z => ‖z‖ ^ 2) := by
    refine IsBigO.of_bound (1 + 2 * (2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Args d ℝ) hR] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z‖)]
    exact hq z hz.le
  rw [hasFDerivAt_iff_isLittleO]
  simpa only [h0, zero_apply, sub_zero] using
    hg.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-- Coordinatewise inclusion of the real slice. -/
def realSlice (z : Args d ℝ) : Args d ℂ :=
  (fun i => (z.1 i : ℂ), fun i => (z.2.1 i : ℂ), (z.2.2 : ℂ))

private lemma slice_smul (t : ℝ) (z : Args d ℝ) :
    realSlice (t • z) = t • realSlice z := by
  apply Prod.ext
  · funext i
    change ((t * z.1 i : ℝ) : ℂ) = t • (z.1 i : ℂ)
    rw [Complex.ofReal_mul, Complex.real_smul]
  · apply Prod.ext
    · funext i
      change ((t * z.2.1 i : ℝ) : ℂ) = t • (z.2.1 i : ℂ)
      rw [Complex.ofReal_mul, Complex.real_smul]
    · change ((t * z.2.2 : ℝ) : ℂ) = t • (z.2.2 : ℂ)
      rw [Complex.ofReal_mul, Complex.real_smul]

private lemma slice_span (w : Args d ℂ) :
    ∃ x y : Args d ℝ, w = realSlice x + Complex.I • realSlice y := by
  let x : Args d ℝ := (fun i => (w.1 i).re, fun i => (w.2.1 i).re, w.2.2.re)
  let y : Args d ℝ := (fun i => (w.1 i).im, fun i => (w.2.1 i).im, w.2.2.im)
  have h : ∀ a : ℂ, a = (a.re : ℂ) + Complex.I * a.im := by
    intro a
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨x, y, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext i; exact h (w.1 i)
  · funext i; exact h (w.2.1 i)
  · exact h w.2.2

/-- Complex linearity determines the full differential from its real trace. -/
theorem flat_of_realSlice {f : Args d ℝ → ℝ} {G : Args d ℂ → ℂ}
    (hf : HasFDerivAt f (0 : Args d ℝ →L[ℝ] ℝ) 0)
    (hG : DifferentiableAt ℂ G 0)
    (he : ∀ᶠ z in 𝓝 (0 : Args d ℝ), G (realSlice z) = (f z : ℂ)) :
    HasFDerivAt G (0 : Args d ℂ →L[ℂ] ℂ) 0 := by
  let A := fderiv ℂ G 0
  have hdG : HasFDerivAt G A 0 := hG.hasFDerivAt
  have hz : ∀ v : Args d ℝ, A (realSlice v) = 0 := by
    intro v
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hv' : HasDerivAt (fun t : ℝ => t • realSlice v) (realSlice v) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (realSlice v)
    have ha : HasDerivAt (fun t : ℝ => G (t • realSlice v)) (A (realSlice v)) 0 :=
      (hdG.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hv' (by simp)
    have hb : HasDerivAt (fun t : ℝ => f (t • v)) 0 0 :=
      hf.comp_hasDerivAt_of_eq (0 : ℝ) hv (by simp)
    have hc : HasDerivAt (fun t : ℝ => (f (t • v) : ℂ)) 0 0 := by
      simpa only [Complex.ofReal_zero] using hb.ofReal_comp
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hv.continuousAt.tendsto
    apply ha.unique
    apply hc.congr_of_eventuallyEq
    filter_upwards [ht.eventually he] with t hh
    change G (realSlice (t • v)) = (f (t • v) : ℂ) at hh
    rwa [slice_smul] at hh
  have hA : A = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨x, y, hw⟩ := slice_span w
    change A w = 0
    rw [hw, map_add, map_smul, hz x, hz y, smul_zero, add_zero]
  rwa [hA] at hdG

/-- Neutral cancellation for any complex differentiable continuation
of the physical masked mean. The existence of such a germ is separate. -/
theorem maskedMean_germ (hd : 2 ≤ d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) {G : Args d ℂ → ℂ}
    (hG : DifferentiableAt ℂ G 0)
    (he : ∀ᶠ z in 𝓝 (0 : Args d ℝ), G (realSlice z) = (maskedMean ψ δ b z : ℂ)) :
    G 0 = 1 ∧ HasFDerivAt G (0 : Args d ℂ →L[ℂ] ℂ) 0 := by
  obtain ⟨h0, hf⟩ := maskedMean_flat hd hδ hsmall hgap hb hψ
  refine ⟨?_, flat_of_realSlice hf hG he⟩
  have hz : realSlice (0 : Args d ℝ) = 0 := by
    apply Prod.ext
    · funext i; exact Complex.ofReal_zero
    · apply Prod.ext
      · funext i; exact Complex.ofReal_zero
      · exact Complex.ofReal_zero
  have h := he.self_of_nhds
  rwa [hz, h0, Complex.ofReal_one] at h

namespace Raw

/-! Fix the external prefix, fresh word, and continuation before entering
the latent space Ω. The fixed erasures F, current site a and target v are
therefore independent of ω. No global chronology predicate occurs in the
domain: U assigns a latent union to every raw atom. Missing slots already
sent to the cemetery have no comparison row. -/

variable {V Ω : Type*}

/-- Parent availability on the whole raw space, not restricted to valid histories. -/
def live (F : Set V) (U : Ω → Set V) (a : V) (ω : Ω) : Bool := by
  classical
  exact decide (a ∉ F ∪ U ω)

/-- A length-zero path contributes one if the two sites coincide and
are not fixed erased. The caller supplies this graph-dependent fact. -/
theorem common_before_source (F : Set V) (U : Ω → Set V) (a v : V)
    {short τ : ℝ} (hτ : τ ≤ 1) (hshort : short < τ) (hdiag : a = v → 1 ≤ short) :
    live (insert v F) U a = live F U a := by
  have hav : a ≠ v := fun h => (not_lt_of_ge (hτ.trans (hdiag h))) hshort
  funext ω
  simp [live, hav]

/-- Calibrated displacement with the two original parent gates.
The coordinates x and y below are angles, not centered offsets. -/
def displacement (ψ : ℝ ≃o ℝ) (l₀ l₁ : Ω → Bool)
    (x y : Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  ψ (gated (l₁ ω) (y ω)) - ψ (gated (l₀ ω) (x ω))

def weights (ψ : ℝ ≃o ℝ) (δ b : ℝ) (l : Ω → Bool)
    (x y : Ω → Fin d → ℝ) (i : Fin d) (ω : Ω) : ℝ :=
  row (l ω) ψ δ b (x ω) (y ω) i

def changes (ψ : ℝ ≃o ℝ) (x y : Ω → Fin d → ℝ) (i : Fin d) (ω : Ω) : ℝ :=
  ψ (y ω i) - ψ (x ω i)

/-- The evaluated binary slice of exactly the scalar function whose
neutral differential was computed above, including all latent deaths. -/
theorem maskedMean_weights (ψ : ℝ ≃o ℝ) (δ b : ℝ) (l : Ω → Bool)
    (x y : Ω → Fin d → ℝ) (ω : Ω) :
    maskedMean ψ δ b (fun i => x ω i - yStar d, fun i => y ω i - yStar d,
      if l ω then 0 else 1) = slotAvg (fun i => weights ψ δ b l x y i ω) := by
  have he (z : Fin d → ℝ) : endpoint (fun i => z i - yStar d) = z := by
    funext i
    unfold endpoint
    ring
  simpa only [weights, he] using maskedMean_row ψ δ b (fun i => x ω i - yStar d)
    (fun i => y ω i - yStar d) (l ω)

/-- A fixed death is an actual stop with zero displacement.
It does not require an equation for any continuation. -/
theorem fixed_failure (F : Set V) (U : Ω → Set V) (a v : V) (ha : a ∈ F)
    (ψ : ℝ ≃o ℝ) (x y : Ω → Fin d → ℝ) :
    displacement ψ (live F U a) (live (insert v F) U a) x y = 0 := by
  funext ω
  simp [displacement, live, ha, gated]

/-- Equality of raw symbols. A latent death zeros the parent and all
weights at that atom, without imposing any condition on the children. -/
theorem common_transport (hd : 2 ≤ d) (hb : 0 < b) (hψ : Chart ψ δ b (yStar d))
    {l₀ l₁ : Ω → Bool} (hl : l₁ = l₀) (x y : Ω → Fin d → ℝ) :
    displacement ψ l₀ l₁ x y =
      - ((d : ℝ)⁻¹ • ∑ i, weights ψ δ b l₀ x y i * changes ψ x y i) := by
  subst l₁
  funext ω
  rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, inv_mul_eq_div]
  simp only [Pi.mul_apply, displacement, weights, changes]
  cases l₀ ω with
  | false => simp [gated, row]
  | true => exact signed_transport hd hb hψ (x ω) (y ω)

/-- The row classification does not impose a source-free step at a
source, score frontier or terminal. `closed` covers frontier and horizon.
The caller must identify the fixed set, latent sets, cutoff, and graph
Green diagonal. This theorem constructs none of those objects. -/
theorem row_split (hd : 2 ≤ d) (hb : 0 < b) (hψ : Chart ψ δ b (yStar d))
    (F : Set V) (U : Ω → Set V) (a v : V) (x y : Ω → Fin d → ℝ)
    (closed : Prop) {short τ : ℝ} (hτ : τ ≤ 1)
    (hdiag : a ∉ F → a = v → 1 ≤ short) :
    (a ∈ F ∧ displacement ψ (live F U a) (live (insert v F) U a) x y = 0) ∨
    (a ∉ F ∧ (τ ≤ short ∨ closed)) ∨
    (a ∉ F ∧ short < τ ∧ ¬closed ∧ live (insert v F) U a = live F U a ∧
      displacement ψ (live F U a) (live (insert v F) U a) x y =
        - ((d : ℝ)⁻¹ • ∑ i, weights ψ δ b (live F U a) x y i * changes ψ x y i)) := by
  by_cases h : a ∈ F
  · exact Or.inl ⟨h, fixed_failure F U a v h ψ x y⟩
  right
  by_cases hs : τ ≤ short ∨ closed
  · exact Or.inl ⟨h, hs⟩
  obtain ⟨hl, hc⟩ := not_or.mp hs
  have hg := common_before_source F U a v hτ (lt_of_not_ge hl) (hdiag h)
  exact Or.inr ⟨h, lt_of_not_ge hl, hc, hg, common_transport hd hb hψ hg x y⟩

/-- Apply either algebra representation to the full raw-symbol identity.
No positivity, adjoint relation or operator-norm estimate is claimed.
A complex test space can be regarded as a real module. -/
theorem lifted_transport {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (Ω → ℝ) →ₐ[ℝ] Module.End ℝ E) (u : E)
    (hd : 2 ≤ d) (hb : 0 < b) (hψ : Chart ψ δ b (yStar d))
    {l₀ l₁ : Ω → Bool} (hl : l₁ = l₀) (x y : Ω → Fin d → ℝ) :
    L (displacement ψ l₀ l₁ x y) u =
      - ((d : ℝ)⁻¹ • ∑ i, L (weights ψ δ b l₀ x y i) (L (changes ψ x y i) u)) := by
  rw [common_transport hd hb hψ hl, map_neg, map_smul, map_sum]
  simp only [map_mul, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply]

end Raw

end CriticalCounting.AngularLoss.Chord
