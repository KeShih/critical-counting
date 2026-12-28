import CritFPTAS.AHAssembly
import CritFPTAS.AHProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# APPROXHYP node R11 (HÖLDER): telescoping, three-factor Hölder and conditional Jensen

Design: `formalization/reports/APPROXHYP-design.md` §2.3 R11, §1.2 S4, §2.8 RD11.

Source: `proof/readout.md:120–131`:

> Choose `2 < p₁ < p₀`, then finite `a ≥ 2` with `1/p₁ + 2/a ≤ 1/2`. … With the masked live measure
> including all auxiliary variables we now have `‖S‖_{p₀} + ‖D‖_{2a} + ‖Q‖_{2a} ≤ e^{CL}`. …
> The clipped norms in the smaller exponents are bounded by the old ones plus these errors.
> Subtract one factor at a time and apply Hölder, followed by conditional Jensen. This gives (R24)
> to error `exp(-D₀L)` in the live second norm, choosing `D₁` last. No independence between the
> three factors is needed here.

V3 §3.5 (last item): "Hölder with `1/p₁ + 2/a ≤ 1/2`, telescoping one factor at a time,
`|S_b| ≤ |S|`, `|D_b| ≤ |D|`, `|Q_b| ≤ |Q|`, all on the masked measure (`M_T ∈ {0,1}`), then
conditional Jensen. VERIFIED."

## Setting

The masked live measure with all auxiliary variables is a finite measure: live histories of length
`t` with masses `(d!d)^{-t}` (total `≤ 1`), times the finite draw laws, times finite hidden
mixtures (FT-5), times the mask `M_T ∈ {0,1}`.  We therefore state the inequalities on a finite
type `Ω` with nonnegative weights `m` of total mass `≤ 1` (`wNorm m p X = (∑ m |X|^p)^{1/p}`),
which avoids `MeasureTheory.eLpNorm`.  Conditional Jensen is stated generically (a fibred finite
space) and on the Lean objects (`levelNormSq` of a draw average `pathAvg`, `AHProduct.lean`).

## Statements (frozen)

* `wNorm_add_le` — Minkowski (`1 ≤ p`): "the clipped norms … are bounded by the old ones plus these
  errors".
* `wNorm_mul3_le` — three-factor Hölder `‖XYZ‖₂ ≤ ‖X‖_{p₁} ‖Y‖_a ‖Z‖_a` for `1/p₁ + 2/a ≤ 1/2` on a
  sub-probability space.
* `holder_telescope` — "subtract one factor at a time and apply Hölder":
  `‖SDQ − S'D'Q'‖₂ ≤ ‖S−S'‖_{p₁}‖D‖_a‖Q‖_a + ‖S'‖_{p₁}‖D−D'‖_a‖Q‖_a + ‖S'‖_{p₁}‖D'‖_a‖Q−Q'‖_a`.
* `cond_jensen` — conditional Jensen on a fibred finite space.
* `sum_liveMass_norm_pathAvg_sq_le`, `levelNormSq_pathAvg_le` — conditional Jensen for the draw
  average: the live second norm of `pathAvg X` is at most the second norm of `X` on the joint
  (history, draws) space.

Reused: `AH.liveMass` (`AHAssembly`), `AH.pathAvg`, `AH.PathFn` (`AHProduct`), `jointSupp`,
`jointWeight` (`PublicTableDraw`).
-/

namespace CritFPTAS.AH

open Finset

section Weighted

variable {Ω : Type*} [Fintype Ω]

/-- The weighted `p`-norm `(∑_ω m_ω |X_ω|^p)^{1/p}` on a finite weighted space. -/
noncomputable def wNorm (m : Ω → ℝ) (p : ℝ) (X : Ω → ℂ) : ℝ :=
  (∑ ω, m ω * ‖X ω‖ ^ p) ^ (1 / p)

/-! ### Helpers (proved, not frozen) -/

theorem wNorm_nonneg (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (p : ℝ) (X : Ω → ℂ) :
    0 ≤ wNorm m p X :=
  Real.rpow_nonneg (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) p)) _

/-- `m ‖X‖^p = (m^{1/p} ‖X‖)^p`. -/
theorem weight_rpow_eq {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) {p : ℝ} (hp : 0 < p) :
    m * x ^ p = (m ^ (1 / p) * x) ^ p := by
  rw [Real.mul_rpow (Real.rpow_nonneg hm _) hx, one_div, Real.rpow_inv_rpow hm hp.ne']

/-- **Weighted generalized Hölder**: `‖XY‖_r ≤ ‖X‖_p ‖Y‖_q` for `1/p + 1/q = 1/r`. -/
theorem wNorm_mul_le (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) {p q r : ℝ} (hpqr : p.HolderTriple q r)
    (X Y : Ω → ℂ) :
    wNorm m r (fun ω => X ω * Y ω) ≤ wNorm m p X * wNorm m q Y := by
  have hp := hpqr.left_pos
  have hq := hpqr.right_pos
  have hr := hpqr.pos'
  have hinv : p⁻¹ + q⁻¹ = r⁻¹ := hpqr.inv_add_inv_eq_inv
  set f : Ω → ℝ := fun ω => m ω ^ (1 / p) * ‖X ω‖ with hf
  set g : Ω → ℝ := fun ω => m ω ^ (1 / q) * ‖Y ω‖ with hg
  have hf0 : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ f ω := fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (hm ω) _) (norm_nonneg _)
  have hg0 : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ g ω := fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (hm ω) _) (norm_nonneg _)
  have H := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ hpqr hf0 hg0
  have e1 : ∀ ω, (f ω * g ω) ^ r = m ω * ‖X ω * Y ω‖ ^ r := by
    intro ω
    have hmm : m ω ^ (1 / p) * m ω ^ (1 / q) = m ω ^ (1 / r) := by
      rw [← Real.rpow_add' (hm ω) (by rw [one_div, one_div, hinv]; exact (inv_pos.2 hr).ne'),
        one_div, one_div, hinv, one_div]
    rw [weight_rpow_eq (hm ω) (norm_nonneg _) hr, norm_mul, ← hmm, hf, hg]
    ring_nf
  have e2 : ∀ ω, f ω ^ p = m ω * ‖X ω‖ ^ p := fun ω =>
    (weight_rpow_eq (hm ω) (norm_nonneg _) hp).symm
  have e3 : ∀ ω, g ω ^ q = m ω * ‖Y ω‖ ^ q := fun ω =>
    (weight_rpow_eq (hm ω) (norm_nonneg _) hq).symm
  simp only [e1, e2, e3] at H
  set A := ∑ ω, m ω * ‖X ω‖ ^ p with hA
  set B := ∑ ω, m ω * ‖Y ω‖ ^ q with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) p)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) q)
  have hS0 : 0 ≤ ∑ ω, m ω * ‖X ω * Y ω‖ ^ r := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) r)
  unfold wNorm
  calc (∑ ω, m ω * ‖X ω * Y ω‖ ^ r) ^ (1 / r)
      ≤ (A ^ (r / p) * B ^ (r / q)) ^ (1 / r) :=
        Real.rpow_le_rpow hS0 H (by positivity)
    _ = A ^ (1 / p) * B ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _),
          ← Real.rpow_mul hA0, ← Real.rpow_mul hB0]
        congr 2 <;> field_simp

/-- **Monotonicity of the weighted norms on a sub-probability space** (Hölder with `1`). -/
theorem wNorm_le_wNorm (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (hm1 : ∑ ω, m ω ≤ 1) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (X : Ω → ℂ) : wNorm m p X ≤ wNorm m q X := by
  rcases hpq.eq_or_lt with h | h
  · rw [h]
  have hq : 0 < q := hp.trans h
  set s := (p⁻¹ - q⁻¹)⁻¹ with hs
  have hpq' : q⁻¹ < p⁻¹ := inv_strictAnti₀ hp h
  have hs0 : 0 < s := inv_pos.2 (by linarith)
  have htr : q.HolderTriple s p := ⟨by rw [hs, inv_inv]; ring, hq, hs0⟩
  have H := wNorm_mul_le m hm htr X (fun _ => 1)
  simp only [mul_one] at H
  have h1 : wNorm m s (fun _ => (1 : ℂ)) ≤ 1 := by
    unfold wNorm
    simp only [norm_one, Real.one_rpow, mul_one]
    exact Real.rpow_le_one (Finset.sum_nonneg fun ω _ => hm ω) hm1 (by positivity)
  calc wNorm m p X ≤ wNorm m q X * wNorm m s (fun _ => (1 : ℂ)) := H
    _ ≤ wNorm m q X * 1 := mul_le_mul_of_nonneg_left h1 (wNorm_nonneg m hm q X)
    _ = wNorm m q X := mul_one _

/-- **Minkowski** (`proof/readout.md:131`, "The clipped norms in the smaller exponents are bounded
by the old ones plus these errors"): for `p ≥ 1` and nonnegative weights. -/
theorem wNorm_add_le (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) {p : ℝ} (hp : 1 ≤ p) (X Y : Ω → ℂ) :
    wNorm m p (X + Y) ≤ wNorm m p X + wNorm m p Y := by
  have hp0 : 0 < p := by linarith
  set f : Ω → ℝ := fun ω => m ω ^ (1 / p) * ‖X ω‖ with hf
  set g : Ω → ℝ := fun ω => m ω ^ (1 / p) * ‖Y ω‖ with hg
  have H := Real.Lp_add_le Finset.univ f g hp
  have ef : ∀ ω, |f ω| ^ p = m ω * ‖X ω‖ ^ p := fun ω => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hm ω) _) (norm_nonneg _))]
    exact (weight_rpow_eq (hm ω) (norm_nonneg _) hp0).symm
  have eg : ∀ ω, |g ω| ^ p = m ω * ‖Y ω‖ ^ p := fun ω => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hm ω) _) (norm_nonneg _))]
    exact (weight_rpow_eq (hm ω) (norm_nonneg _) hp0).symm
  simp only [ef, eg] at H
  have hle : ∑ ω, m ω * ‖(X + Y) ω‖ ^ p ≤ ∑ ω, |f ω + g ω| ^ p := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [weight_rpow_eq (hm ω) (norm_nonneg _) hp0]
    have h0 : 0 ≤ m ω ^ (1 / p) := Real.rpow_nonneg (hm ω) _
    rw [abs_of_nonneg (add_nonneg (mul_nonneg h0 (norm_nonneg _))
      (mul_nonneg h0 (norm_nonneg _)))]
    refine Real.rpow_le_rpow (mul_nonneg h0 (norm_nonneg _)) ?_ hp0.le
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0
  unfold wNorm
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) p)) hle (by positivity)) H

/-- **Three-factor Hölder** (`proof/readout.md:120, 131`): on a finite space of total mass at most
one, if `1/p₁ + 2/a ≤ 1/2` then `‖XYZ‖₂ ≤ ‖X‖_{p₁} ‖Y‖_a ‖Z‖_a`. -/
theorem wNorm_mul3_le (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (hm1 : ∑ ω, m ω ≤ 1) {p₁ a : ℝ}
    (hp₁ : 0 < p₁) (ha : 0 < a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2) (X Y Z : Ω → ℂ) :
    wNorm m 2 (fun ω => X ω * Y ω * Z ω) ≤ wNorm m p₁ X * wNorm m a Y * wNorm m a Z := by
  set r := (1 / p₁ + 2 / a)⁻¹ with hr
  have hsum0 : 0 < 1 / p₁ + 2 / a := by positivity
  have hr2 : 2 ≤ r := by
    rw [hr, le_inv_comm₀ (by norm_num) hsum0]
    linarith
  have ht1 : p₁.HolderTriple (a / 2) r :=
    ⟨by rw [hr, inv_inv, inv_div]; ring, hp₁, by positivity⟩
  have ht2 : a.HolderTriple a (a / 2) := ⟨by rw [inv_div]; ring, ha, ha⟩
  have h1 := wNorm_le_wNorm m hm hm1 (by norm_num : (0 : ℝ) < 2) hr2
    (fun ω => X ω * Y ω * Z ω)
  have h2 := wNorm_mul_le m hm ht1 X (fun ω => Y ω * Z ω)
  have h3 := wNorm_mul_le m hm ht2 Y Z
  simp only [← mul_assoc] at h2
  calc wNorm m 2 (fun ω => X ω * Y ω * Z ω) ≤ wNorm m r (fun ω => X ω * Y ω * Z ω) := h1
    _ ≤ wNorm m p₁ X * wNorm m (a / 2) (fun ω => Y ω * Z ω) := h2
    _ ≤ wNorm m p₁ X * (wNorm m a Y * wNorm m a Z) :=
        mul_le_mul_of_nonneg_left h3 (wNorm_nonneg m hm _ _)
    _ = wNorm m p₁ X * wNorm m a Y * wNorm m a Z := by ring

/-- **R11: telescoping one factor at a time, then Hölder** (`proof/readout.md:131`; V3 §3.5): on a
finite space of total mass at most one, with `1/p₁ + 2/a ≤ 1/2`,
`‖SDQ − S'D'Q'‖₂ ≤ ‖S−S'‖_{p₁}‖D‖_a‖Q‖_a + ‖S'‖_{p₁}‖D−D'‖_a‖Q‖_a + ‖S'‖_{p₁}‖D'‖_a‖Q−Q'‖_a`.
(No independence between the three factors is used.) -/
theorem holder_telescope (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (hm1 : ∑ ω, m ω ≤ 1) {p₁ a : ℝ}
    (hp₁ : 0 < p₁) (ha : 0 < a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2) (S S' D D' Q Q' : Ω → ℂ) :
    wNorm m 2 (fun ω => S ω * D ω * Q ω - S' ω * D' ω * Q' ω) ≤
      wNorm m p₁ (S - S') * wNorm m a D * wNorm m a Q +
        wNorm m p₁ S' * wNorm m a (D - D') * wNorm m a Q +
        wNorm m p₁ S' * wNorm m a D' * wNorm m a (Q - Q') := by
  have e : (fun ω => S ω * D ω * Q ω - S' ω * D' ω * Q' ω) =
      ((fun ω => (S - S') ω * D ω * Q ω) + (fun ω => S' ω * (D - D') ω * Q ω)) +
        (fun ω => S' ω * D' ω * (Q - Q') ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e]
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  refine (wNorm_add_le m hm h12 _ _).trans ?_
  refine (add_le_add (wNorm_add_le m hm h12 _ _) le_rfl).trans ?_
  exact add_le_add (add_le_add (wNorm_mul3_le m hm hm1 hp₁ ha hpa _ _ _)
    (wNorm_mul3_le m hm hm1 hp₁ ha hpa _ _ _)) (wNorm_mul3_le m hm hm1 hp₁ ha hpa _ _ _)

end Weighted

/-- **Jensen for a finite convex combination** (proved helper): `‖∑ π_i x_i‖² ≤ ∑ π_i ‖x_i‖²`. -/
theorem norm_sum_smul_sq_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (π : ι → ℝ) (x : ι → E) (hπ0 : ∀ i ∈ s, 0 ≤ π i) (hπ1 : ∑ i ∈ s, π i = 1) :
    ‖∑ i ∈ s, π i • x i‖ ^ 2 ≤ ∑ i ∈ s, π i * ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, π i • x i‖ ≤ ∑ i ∈ s, π i * ‖x i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ0 i hi)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (π i))
    (fun i => Real.sqrt (π i) * ‖x i‖)
  have e1 : ∀ i ∈ s, Real.sqrt (π i) * (Real.sqrt (π i) * ‖x i‖) = π i * ‖x i‖ := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hπ0 i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (π i) ^ 2 = π i := fun i hi => Real.sq_sqrt (hπ0 i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (π i) * ‖x i‖) ^ 2 = π i * ‖x i‖ ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hπ0 i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, hπ1,
    one_mul] at hCS
  have h0 : 0 ≤ ‖∑ i ∈ s, π i • x i‖ := norm_nonneg _
  nlinarith

/-- **Conditional Jensen on a fibred finite space** (`proof/readout.md:131`, "followed by
conditional Jensen"): for weights `μ ≥ 0` on the base and probability laws `π_w` on the fibres,
`∑_w μ_w |∑_D π_w(D) X_w(D)|² ≤ ∑_w μ_w ∑_D π_w(D) |X_w(D)|²`. -/
theorem cond_jensen {W : Type*} [Fintype W] {Δ : W → Type*} [∀ w, Fintype (Δ w)] (μ : W → ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (π : ∀ w, Δ w → ℝ) (hπ0 : ∀ w D, 0 ≤ π w D) (hπ1 : ∀ w, ∑ D, π w D = 1)
    (X : ∀ w, Δ w → ℂ) :
    ∑ w, μ w * ‖∑ D, (π w D : ℂ) * X w D‖ ^ 2 ≤ ∑ w, μ w * ∑ D, π w D * ‖X w D‖ ^ 2 := by
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hμ w)
  have e : ∑ D, (π w D : ℂ) * X w D = ∑ D, π w D • X w D :=
    Finset.sum_congr rfl fun D _ => (Complex.real_smul).symm
  rw [e]
  exact norm_sum_smul_sq_le _ _ _ (fun D _ => hπ0 w D) (hπ1 w)

section Draws

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Conditional Jensen for the draw average** (`proof/readout.md:131`; design §1.2 S4): the live
second norm of the draw average `pathAvg X` (the function a table reading computes) is at most the
second norm of the pathwise function `X` on the joint space of live histories and draw sequences. -/
theorem sum_liveMass_norm_pathAvg_sq_le {N : ℕ} (T : DeletionTree d N) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {𝕜 : Type} [RCLike 𝕜] (X : PathFn V d 𝔗.k 𝕜) (t : ℕ) :
    ∑ w : Word d t, liveMass T w * ‖pathAvg P 𝔗 X t w‖ ^ 2 ≤
      ∑ w : Word d t, liveMass T w *
        ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D * ‖X t w D‖ ^ 2 := by
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (liveMass_nonneg T w)
  exact norm_sum_smul_sq_le _ _ _ (fun D _ => jointWeight_nonneg P 𝔗 t w D)
    (sum_jointWeight P 𝔗 t w)

/-- The real form of `sum_liveMass_norm_pathAvg_sq_le` in the level norm of `ApproxHypT`. -/
theorem levelNormSq_pathAvg_le {N : ℕ} (T : DeletionTree d N) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (X : PathFn V d 𝔗.k ℝ) (t : ℕ) :
    T.levelNormSq (pathAvg P 𝔗 X) t ≤
      ∑ w : Word d t, liveMass T w *
        ∑ D ∈ jointSupp P 𝔗 t w, jointWeight P 𝔗 t w D * X t w D ^ 2 := by
  rw [levelNormSq_eq]
  have h := sum_liveMass_norm_pathAvg_sq_le T P 𝔗 X t
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

end Draws

end CritFPTAS.AH
