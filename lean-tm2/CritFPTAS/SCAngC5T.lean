import CritFPTAS.PoweredContraction
import CritFPTAS.CritSSM
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# SC-ANG, part 2: the row inequalities of (C5) in all the forms the spin core uses (node C5T)

Shared node **C5T** of `reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3: "The inflated (C5), factor
`e^{h·min(t,1)}` with `h = 1/(2(1+λ_c))`, from `powered_contraction`. Also: the squared deficit at
`b ∈ [2,ρ₊]`; the removed-slot inequality (`exterior.tex:166–172`); the deficit `e^{−c_T s}` at
activity deficit `s` (for (N10)); one global `b ∈ (2, 2+2s]`; the `λ ≤ λ_c` angular contraction
keeping its deficit."

Everything here is a statement about **one row** of the hard-core recursion: `d` child occupancies
`p_i ∈ [0, p̄]` (`p̄ < 1` fixed; a failed or unavailable slot has `p_i = 0`), parent activity
`λ e^{-t}` with `0 ≤ λ ≤ λ_c`, `t ≥ 0`, parent occupancy `P = parentOcc (λ e^{-t}) p`
(`= λe^{-t}∏(1-p_i) / (1 + λe^{-t}∏(1-p_i))`), angular weights `w_i = d √(P p_i)`.
Trees of rows are handled in `SCAngTree` (generic) and `SCAngHC` (instance).

Sources:
* `proof/clocks.md` (C5): "There exist `p_*>2` and `h>0` such that off the initial row, for
  uniform choice among `d` slots, `E_i(e^{h min(t,1)} d√(p p_i))^{p_*} ≤ 1`. … Lowering the activity
  by `e^{−t}` at fixed children gives the displayed exponential gain."
* `paper/parts/exterior.tex` Lemma `raised` (activity raise dropped, G1 S2 / R-2): "for `2≤b≤ρ₊`,
  `E_i(e^{γ min(s,1)} w_i)^b ≤ 1 − c E_i(Y_i−y_*)²`. Here `Y_i = artanh √p_i`. The row inequality
  holds for arbitrary child inputs in the compact range."
* `exterior.tex` (removedslot): "for each such slot `i` at a noninitial row we have
  `1 − E_j w_j^{ρ₊} + d^{−1} w_i^{ρ₊} ≥ c_d`."
* `proof/observations.md:76`: "the `a`-powers of the capped factors, divided by `d`, form a
  substochastic transition from every noninitial row. In particular the total outgoing mass there is
  at most `e^{−c min(t,1)}` when the parent is in `D`."
* `proof/levels.md:133`: "each internal step of the angular first moment contracts by `e^{−c_T s}`
  using (C5) and the activity deficit at least `s/2` in log coordinates."
* G3 check S12: "By the power mean, `d^{b'−1}Σa^{b'} ≤ (d^{b−1}Σa^b)^{b'/b}` for `b' < b`, so one
  global `b` also serves (C5) and (P16)."
* G2 check G16 glue 1: "a version at `λ ≤ λ_c` that keeps the deficit (`angular_contraction_le`
  drops it; it follows by monotonicity of the first term in `λ`)."

Reused (main line): `parentOcc`, `powered_contraction`, `sq_weight_sub_one_le`, `rpow_one_add_le`,
`angular_contraction`, `am_ang`, `am_y0`, `am_hasDerivAt_tanh`, `cs_v_eq`, `cs_tanh_nonneg`,
`cs_tanh_y0_sq`; Mathlib power means (`Real.rpow_arith_mean_le_arith_mean_rpow`) and weighted AM–GM
(`Real.geom_mean_le_arith_mean2_weighted`).

## Targets (all proved, no hypotheses beyond the displayed ones)
`c5t_inflated` (source form of (C5)), `c5t_raised` (exterior.tex Lemma `raised`), `c5t_removed_slot`,
`c5_activity_deficit`, `c5_global_b`, `angular_contraction_le_deficit`.
Nodes: `parentOcc_discount`, `infW_sq_le`, `infW_rpow_le`, `rowMean_le_rpow`,
`rowMean_le_one_of_le`, `c5_inflated_full`, `crit_deficit`, `angDef_le_occDef`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng

open CritFPTAS

/-! ### Fixed definitions -/

/-- The inflation rate `h = 1/(2(1+λ_c))` of (C5). -/
def scH (d : ℕ) : ℝ := 1 / (2 * (1 + lamc d))

/-- The angular weight `w_i = d √(P p_i)` of slot `i` at a row with parent activity `lam`. -/
def angW (d : ℕ) (lam : ℝ) (p : Fin d → ℝ) (i : Fin d) : ℝ :=
  (d : ℝ) * Real.sqrt (parentOcc lam p * p i)

/-- The inflated weight `e^{h t} · w_i` at parent activity `lam · e^{-t}`. -/
def infW (d : ℕ) (lam t : ℝ) (p : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.exp (scH d * t) * angW d (lam * Real.exp (-t)) p i

/-- The row power mean `E_i x_i^b = d⁻¹ ∑ᵢ x_i^b` (uniform choice among the `d` slots). -/
def rowMean {d : ℕ} (b : ℝ) (x : Fin d → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i, x i ^ b

/-- The occupancy deficit `Q(p) = ∑ᵢ (p_i - 1/d)²`. -/
def occDef {d : ℕ} (p : Fin d → ℝ) : ℝ := ∑ i, (p i - 1 / d) ^ 2

/-- The angular deficit `E_i (Y_i - y_*)²`, `Y_i = artanh √p_i = am_ang (1 - p_i)`. -/
def angDef {d : ℕ} (p : Fin d → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i, (am_ang (1 - p i) - am_y0 d) ^ 2

/-! ### Elementary facts -/

lemma scH_pos {d : ℕ} (hd : 2 ≤ d) : 0 < scH d := by
  have := lamc_pos hd; unfold scH; positivity

lemma two_scH {d : ℕ} : 2 * scH d = 1 / (1 + lamc d) := by
  unfold scH; field_simp

lemma parentOcc_nonneg {d : ℕ} {lam : ℝ} (hl : 0 ≤ lam) {p : Fin d → ℝ} (h1 : ∀ i, p i < 1) :
    0 ≤ parentOcc lam p := by
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := prod_pos fun i _ => inv_pos.2 (by linarith [h1 i])
  unfold parentOcc; positivity

lemma prod_inv_ge_one {d : ℕ} {p : Fin d → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) :
    1 ≤ ∏ i, (1 - p i)⁻¹ :=
  calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
    _ ≤ ∏ i, (1 - p i)⁻¹ := prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
        rw [le_inv_comm₀ one_pos (by linarith [h1 i])]; simp; linarith [h0 i]

lemma parentOcc_mono {d : ℕ} {p : Fin d → ℝ} (h1 : ∀ i, p i < 1) {lam lam' : ℝ} (hl : 0 ≤ lam)
    (hll : lam ≤ lam') : parentOcc lam p ≤ parentOcc lam' p := by
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := prod_pos fun i _ => inv_pos.2 (by linarith [h1 i])
  unfold parentOcc
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **C5T-a (the thermal gain).** `e^{t/(1+λ_c)} · P(λ e^{-t}) ≤ P(λ)` for `0 ≤ λ ≤ λ_c`, `t ≥ 0`,
child occupancies in `[0,1)` (clocks.md (C5): "Lowering the activity by `e^{−t}` at fixed children
gives the displayed exponential gain"). Proof: weighted AM–GM with weight `θ = U/(U+λ) ≥ 1/(1+λ_c)`. -/
theorem parentOcc_discount {d : ℕ} (hd : 2 ≤ d) {lam t : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (ht : 0 ≤ t) {p : Fin d → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) :
    Real.exp (t / (1 + lamc d)) * parentOcc (lam * Real.exp (-t)) p ≤ parentOcc lam p := by
  set U := ∏ i, (1 - p i)⁻¹ with hUdef
  have hU1 : 1 ≤ U := prod_inv_ge_one h0 h1
  have hlc := lamc_pos hd
  set x := Real.exp (-t) with hx
  have hx0 : 0 < x := Real.exp_pos _
  set θ := U / (U + lam) with hθ
  have hUl : 0 < U + lam := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hUl]; linarith
  have hθa : 1 / (1 + lamc d) ≤ θ := by
    rw [hθ, div_le_div_iff₀ (by linarith) hUl]; nlinarith
  -- AM–GM: x^{1-θ} ≤ θ + (1-θ) x
  have hamgm : Real.exp (-t * (1 - θ)) ≤ θ + (1 - θ) * x := by
    have h := Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ) zero_le_one
      hx0.le (by ring : θ + (1 - θ) = 1)
    rwa [Real.one_rpow, one_mul, hx, ← Real.exp_mul, mul_one] at h
  have hmono : Real.exp (-t * (1 - 1 / (1 + lamc d))) ≤ Real.exp (-t * (1 - θ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hexp : Real.exp (t / (1 + lamc d)) * x = Real.exp (-t * (1 - 1 / (1 + lamc d))) := by
    rw [hx, ← Real.exp_add]; congr 1; field_simp; ring
  -- conclude
  unfold parentOcc
  rw [← hUdef]
  have hden : 0 < U + lam * x := by have := mul_nonneg hl0 hx0.le; linarith
  rw [mul_div_assoc', div_le_div_iff₀ hden hUl]
  have key : Real.exp (t / (1 + lamc d)) * x * (U + lam) ≤ U + lam * x := by
    rw [hexp]
    calc Real.exp (-t * (1 - 1 / (1 + lamc d))) * (U + lam)
        ≤ (θ + (1 - θ) * x) * (U + lam) :=
          mul_le_mul_of_nonneg_right (le_trans hmono hamgm) hUl.le
      _ = U + lam * x := by rw [hθ]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left key hl0]

/-- The squared inflated weight is at most the critical squared weight `d² P(λ_c) p_i`. -/
theorem infW_sq_le {d : ℕ} (hd : 2 ≤ d) {lam t : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (ht : 0 ≤ t) {p : Fin d → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) (i : Fin d) :
    infW d lam t p i ^ 2 ≤ (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i := by
  have hP0 : 0 ≤ parentOcc (lam * Real.exp (-t)) p :=
    parentOcc_nonneg (mul_nonneg hl0 (Real.exp_pos _).le) h1
  unfold infW angW
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hP0 (h0 i)), ← Real.exp_nat_mul]
  have e : ((2 : ℕ) : ℝ) * (scH d * t) = t / (1 + lamc d) := by
    rw [← mul_assoc]; push_cast; rw [two_scH]; ring
  rw [e]
  have hdisc := parentOcc_discount hd hl0 hl ht h0 h1
  have hmono := parentOcc_mono h1 hl0 hl
  have hpi := h0 i
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  calc Real.exp (t / (1 + lamc d)) * ((d : ℝ) ^ 2 * (parentOcc (lam * Real.exp (-t)) p * p i))
      = (d : ℝ) ^ 2 * (Real.exp (t / (1 + lamc d)) * parentOcc (lam * Real.exp (-t)) p) * p i := by
        ring
    _ ≤ (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i := by
        gcongr; exact le_trans hdisc hmono

lemma infW_nonneg (d : ℕ) (lam t : ℝ) (p : Fin d → ℝ) (i : Fin d) : 0 ≤ infW d lam t p i := by
  unfold infW angW; positivity

/-- `x^b = (x²)^{b/2}` for `x ≥ 0`. -/
lemma rpow_eq_sq_rpow {x : ℝ} (hx : 0 ≤ x) (b : ℝ) : x ^ b = (x ^ 2) ^ (b / 2) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- Termwise domination of the inflated powered weight by the critical one. -/
theorem infW_rpow_le {d : ℕ} (hd : 2 ≤ d) {lam t : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (ht : 0 ≤ t) {p : Fin d → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) (i : Fin d) {b : ℝ}
    (hb : 0 ≤ b) :
    infW d lam t p i ^ b ≤ ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (b / 2) := by
  rw [rpow_eq_sq_rpow (infW_nonneg d lam t p i)]
  exact Real.rpow_le_rpow (sq_nonneg _) (infW_sq_le hd hl0 hl ht h0 h1 i) (by linarith)

/-! ### The power mean -/

/-- **One global `b` (power mean).** For `x ≥ 0` and `0 < b' ≤ b`,
`E_i x_i^{b'} ≤ (E_i x_i^b)^{b'/b}`. -/
theorem rowMean_le_rpow {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) {b b' : ℝ}
    (hb' : 0 < b') (hbb : b' ≤ b) : rowMean b' x ≤ (rowMean b x) ^ (b' / b) := by
  have hb : 0 < b := lt_of_lt_of_le hb' hbb
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : ∀ i ∈ (univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ _ => by positivity
  have hw1 : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hz : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ x i ^ b' := fun i _ => Real.rpow_nonneg (hx i) _
  have hp : 1 ≤ b / b' := by rw [le_div_iff₀ hb']; linarith
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ => (d : ℝ)⁻¹) (fun i => x i ^ b')
    hw hw1 hz hp
  have e1 : ∀ i, (x i ^ b') ^ (b / b') = x i ^ b := fun i => by
    rw [← Real.rpow_mul (hx i)]; congr 1; field_simp
  simp only [e1] at hJ
  have hL : rowMean b' x = ∑ i, (d : ℝ)⁻¹ * x i ^ b' := by unfold rowMean; rw [mul_sum]
  have hR : rowMean b x = ∑ i, (d : ℝ)⁻¹ * x i ^ b := by unfold rowMean; rw [mul_sum]
  rw [hL, hR]
  have hL0 : 0 ≤ ∑ i, (d : ℝ)⁻¹ * x i ^ b' :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hx i) _)
  calc ∑ i, (d : ℝ)⁻¹ * x i ^ b' = ((∑ i, (d : ℝ)⁻¹ * x i ^ b') ^ (b / b')) ^ (b' / b) := by
        rw [← Real.rpow_mul hL0]
        rw [show b / b' * (b' / b) = 1 by field_simp, Real.rpow_one]
    _ ≤ (∑ i, (d : ℝ)⁻¹ * x i ^ b) ^ (b' / b) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) hJ (by positivity)

theorem rowMean_le_one_of_le {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) {b b' : ℝ}
    (hb' : 0 < b') (hbb : b' ≤ b) (h : rowMean b x ≤ 1) : rowMean b' x ≤ 1 := by
  have hb : 0 < b := lt_of_lt_of_le hb' hbb
  have h0 : 0 ≤ rowMean b x := by
    unfold rowMean
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _)
  calc rowMean b' x ≤ (rowMean b x) ^ (b' / b) := rowMean_le_rpow hd hx hb' hbb
    _ ≤ 1 := Real.rpow_le_one h0 h (by positivity)

/-! ### C5T: inflation, global exponent, activity deficit -/

/-- **C5T-b (inflated (C5), full inflation).** For every `p̄ < 1` there is `s > 0` such that, at
every parent activity `λ e^{-t}` with `0 ≤ λ ≤ λ_c`, `t ≥ 0`, and child occupancies in `[0,p̄]`,
`E_i (e^{h t} w_i)^{2+2s} ≤ 1`. -/
theorem c5_inflated_full {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → rowMean (2 + 2 * s) (infW d lam t p) ≤ 1 := by
  obtain ⟨s, hs, hpc⟩ := powered_contraction hd hp0 hp1
  refine ⟨s, hs, fun lam t hl0 hl ht p h0 hpb => ?_⟩
  have h1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hc := hpc (lamc d) (lamc_pos hd).le le_rfl p h0 hpb
  unfold rowMean
  have hterm : ∀ i, infW d lam t p i ^ (2 + 2 * s) ≤
      ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) := fun i => by
    have := infW_rpow_le hd hl0 hl ht h0 h1 i (b := 2 + 2 * s) (by linarith)
    rwa [show (2 + 2 * s) / 2 = 1 + s by ring] at this
  calc (d : ℝ)⁻¹ * ∑ i, infW d lam t p i ^ (2 + 2 * s)
      ≤ (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by positivity)
    _ ≤ 1 := by simpa [one_div] using hc

/-- **C5T-c (one global exponent).** For every `p̄ < 1` there is `s > 0` such that the inflated
row inequality `E_i (e^{h t} w_i)^b ≤ 1` holds for **every** `b ∈ (0, 2+2s]` at once. -/
theorem c5_global_b {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (infW d lam t p) ≤ 1 := by
  obtain ⟨s, hs, h⟩ := c5_inflated_full hd hp0 hp1
  exact ⟨s, hs, fun b hb hbs lam t hl0 hl ht p h0 hpb =>
    rowMean_le_one_of_le (by omega) (infW_nonneg d lam t p) hb hbs
      (h lam t hl0 hl ht p h0 hpb)⟩

/-- **C5T-d (activity deficit, `levels.md:133`, `observations.md:76`).** With the exponent of
`c5_global_b`: at parent activity `λ e^{-t}` (`λ ≤ λ_c`) the uninflated powered row mean is at most
`e^{-b h t}`. -/
theorem c5_activity_deficit {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (angW d (lam * Real.exp (-t)) p) ≤ Real.exp (-(b * scH d * t)) := by
  obtain ⟨s, hs, h⟩ := c5_global_b hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs lam t hl0 hl ht p h0 hpb => ?_⟩
  have hI := h b hb hbs lam t hl0 hl ht p h0 hpb
  have e2 : ∀ i, (Real.exp (scH d * t) * angW d (lam * Real.exp (-t)) p i) ^ b =
      Real.exp (b * scH d * t) * angW d (lam * Real.exp (-t)) p i ^ b := by
    intro i
    have hw : 0 ≤ angW d (lam * Real.exp (-t)) p i := by unfold angW; positivity
    rw [Real.mul_rpow (Real.exp_pos _).le hw, ← Real.exp_mul]
    congr 2; ring
  have e : rowMean b (infW d lam t p) =
      Real.exp (b * scH d * t) * rowMean b (angW d (lam * Real.exp (-t)) p) := by
    unfold rowMean infW
    simp only [e2]
    rw [← mul_sum]; ring
  rw [e] at hI
  calc rowMean b (angW d (lam * Real.exp (-t)) p)
      = Real.exp (-(b * scH d * t)) *
          (Real.exp (b * scH d * t) * rowMean b (angW d (lam * Real.exp (-t)) p)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-(b * scH d * t)) * 1 := mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    _ = Real.exp (-(b * scH d * t)) := mul_one _

/-- **C5T-e (inflated (C5), source form).** clocks.md (C5): there are `p_* > 2` and the explicit
`h = scH d` with `E_i(e^{h min(t,1)} d√(P p_i))^{p_*} ≤ 1` at every parent activity `λ e^{-t}`
(`0 ≤ λ ≤ λ_c`, `t ≥ 0`) and child occupancies in `[0,p̄]`. -/
theorem c5t_inflated {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ pstar : ℝ, 2 < pstar ∧ ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean pstar (fun i => Real.exp (scH d * min t 1) * angW d (lam * Real.exp (-t)) p i)
          ≤ 1 := by
  obtain ⟨s, hs, h⟩ := c5_inflated_full hd hp0 hp1
  refine ⟨2 + 2 * s, by linarith, fun lam t hl0 hl ht p h0 hpb => ?_⟩
  refine le_trans ?_ (h lam t hl0 hl ht p h0 hpb)
  unfold rowMean infW
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  have hw : 0 ≤ angW d (lam * Real.exp (-t)) p i := by unfold angW; positivity
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hw
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (scH_pos hd).le

/-! ### C5T: the squared deficit and the removed slot -/

/-- **Critical squared deficit for all exponents near two** (the core of exterior.tex Lemma
`raised`, rebuilt from the proof of `powered_contraction`): for every `p̄ < 1` there are
`s₁ ∈ (0,1]` and `c > 0` with `d⁻¹ ∑ᵢ (d² P(λ_c) p_i)^{1+s} ≤ 1 - c ∑ᵢ (p_i - 1/d)²` for all
`s ∈ [0, s₁]` and all child vectors in `[0,p̄]^d`. -/
theorem crit_deficit {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s₁ c : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ 0 < c ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) ≤
          1 - c * occDef p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  obtain ⟨M, hM0, hMb⟩ := sq_weight_sub_one_le hd hp0 hp1
  have hlc := lamc_pos hd
  set A : ℝ := max (1 / (1 - pbar)) ((d : ℝ) / (d - 1)) with hAdef
  have hA1 : 1 ≤ A := le_trans (by rw [le_div_iff₀ hd1]; linarith) (le_max_right _ _)
  set κ : ℝ := ((d : ℝ) / (d - 1)) ^ d / 6 / (A ^ d + lamc d) with hκ
  have hκpos : 0 < κ := by positivity
  set K : ℝ := 1 + ((d : ℝ) ^ 2) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min 1 (κ / (2 * K * (M + 1))), κ / 2, lt_min one_pos (by positivity), min_le_left _ _,
    by positivity, ?_⟩
  intro s hs0 hs1 p hp0' hpb
  have hsK : s * K * M ≤ κ / 2 := by
    have h1 : s ≤ κ / (2 * K * (M + 1)) := le_trans hs1 (min_le_right _ _)
    have h2 : s * (2 * K * (M + 1)) ≤ κ := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hs0 hKpos.le]
  have hs1' : s ≤ 1 := le_trans hs1 (min_le_left _ _)
  have hp1' : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := prod_pos fun i _ => inv_pos.2 (by linarith [hp1' i])
  have hUA : ∏ i, (1 - p i)⁻¹ ≤ A ^ d := by
    calc ∏ i, (1 - p i)⁻¹ ≤ ∏ _i : Fin d, A :=
          prod_le_prod₀ (fun i _ => (inv_pos.2 (by linarith [hp1' i])).le)
            (fun i _ => le_trans (by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith [hpb i]))
              (le_max_left _ _))
      _ = A ^ d := by simp
  have hPc0 : 0 ≤ parentOcc (lamc d) p := by simp only [parentOcc]; positivity
  have hPc1 : parentOcc (lamc d) p ≤ 1 := by
    simp only [parentOcc]; rw [div_le_one (by linarith)]; linarith
  set x : Fin d → ℝ := fun i => (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; have := hp0' i; positivity
  have hxX : ∀ i, x i ≤ (d : ℝ) ^ 2 := by
    intro i; simp only [hx]
    have h1 : p i ≤ 1 := (hp1' i).le
    calc (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i ≤ (d : ℝ) ^ 2 * 1 * 1 := by
          gcongr; exact hp0' i
      _ = (d : ℝ) ^ 2 := by ring
  have hX1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hstep : ∀ i, x i ^ (1 + s) ≤ x i + s * (x i - 1) + s * K * (x i - 1) ^ 2 := fun i =>
    rpow_one_add_le (hx0 i) (hxX i) hX1 hs0 hs1'
  set Q := ∑ j, (p j - 1 / d) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => sq_nonneg _
  have hmean : (1 / (d : ℝ)) * ∑ i, x i = d * parentOcc (lamc d) p * ∑ i, p i := by
    simp only [hx, ← mul_sum]; field_simp
  have hang := angular_contraction hd p hp0' hp1'
  have hdef : κ * Q ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    simp only [hκ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q := by positivity
    nlinarith
  have hE : d * parentOcc (lamc d) p * ∑ i, p i ≤ 1 - κ * Q := by
    have : d * parentOcc (lamc d) p * ∑ i, p i +
        ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
      simpa [parentOcc, hQ] using hang
    linarith
  have hvar : (1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2 ≤ M * Q := by
    have : ∑ i, (x i - 1) ^ 2 ≤ ∑ _i : Fin d, M * Q :=
      sum_le_sum fun i _ => by simpa [hx, hQ] using hMb p hp0' hpb i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdpos]; linarith
  have hsum : (1 / (d : ℝ)) * ∑ i, x i ^ (1 + s) ≤
      (1 / (d : ℝ)) * ∑ i, x i + s * ((1 / (d : ℝ)) * ∑ i, x i - 1) +
        s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => hstep i
    have heq : (1 / (d : ℝ)) * ∑ i, (x i + s * (x i - 1) + s * K * (x i - 1) ^ 2) =
        (1 / (d : ℝ)) * ∑ i, x i + s * ((1 / (d : ℝ)) * ∑ i, x i - 1) +
          s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) := by
      clear_value x
      have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [hmean] at hsum
  have hsKMQ : s * K * (M * Q) ≤ κ / 2 * Q := by nlinarith
  have hsKv : s * K * ((1 / (d : ℝ)) * ∑ i, (x i - 1) ^ 2) ≤ s * K * (M * Q) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have hfinal : (1 / (d : ℝ)) * ∑ i, x i ^ (1 + s) ≤ 1 - κ / 2 * Q := by
    nlinarith [mul_le_mul_of_nonneg_left hE hs0, mul_nonneg (mul_nonneg hs0 hκpos.le) hQ0]
  simpa [one_div, occDef, hQ] using hfinal

/-- **C5T-h (removed slot; exterior.tex (removedslot), lines 166–172):** "for each such slot `i` at a
noninitial row we have `1 − E_j w_j^{ρ₊} + d^{−1} w_i^{ρ₊} ≥ c_d`." Here for every exponent
`b ∈ [2, ρ]`, every parent activity `λ e^{-t}` (`0 ≤ λ ≤ λ_c`, `t ≥ 0`; `t = 0` gives the uninflated
weights) and children in `[0,p̄]`. Proof: `crit_deficit`, and, when the deficit is small,
`(d² P(λ_c) p_i - 1)² ≤ M Q(p)` (`sq_weight_sub_one_le`, reused) keeps `w_i` near one. -/
theorem c5t_removed_slot {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → ∀ i : Fin d,
        c ≤ 1 - rowMean b (infW d lam t p) + (d : ℝ)⁻¹ * infW d lam t p i ^ b := by
  obtain ⟨s₁, c, hs₁, hs₁1, hc, hdef⟩ := crit_deficit hd hp0 hp1
  obtain ⟨M, hM0, hMb⟩ := sq_weight_sub_one_le hd hp0 hp1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set δ : ℝ := 1 / (4 * (M + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  refine ⟨2 + 2 * s₁, min (c * δ) (1 / (4 * d)), by linarith, lt_min (by positivity) (by positivity),
    ?_⟩
  intro b hb2 hbρ lam t hl0 hl ht p h0 hpb i
  have h1 : ∀ j, p j < 1 := fun j => lt_of_le_of_lt (hpb j) hp1
  set x : Fin d → ℝ := fun j => (d : ℝ) ^ 2 * parentOcc (lamc d) p * p j with hx
  have hP0 : 0 ≤ parentOcc (lamc d) p := parentOcc_nonneg (lamc_pos hd).le h1
  have hx0 : ∀ j, 0 ≤ x j := fun j => by simp only [hx]; have := h0 j; positivity
  have hterm : ∀ j, infW d lam t p j ^ b ≤ x j ^ (b / 2) := fun j =>
    infW_rpow_le hd hl0 hl ht h0 h1 j (by linarith)
  have hD := hdef ((b - 2) / 2) (by linarith) (by linarith) p h0 hpb
  rw [show 1 + (b - 2) / 2 = b / 2 by ring] at hD
  have hs1 := add_sum_erase univ (fun j => infW d lam t p j ^ b) (mem_univ i)
  have hs2 := add_sum_erase univ (fun j => x j ^ (b / 2)) (mem_univ i)
  have herase : ∑ j ∈ univ.erase i, infW d lam t p j ^ b ≤ ∑ j ∈ univ.erase i, x j ^ (b / 2) :=
    sum_le_sum fun j _ => hterm j
  have hkey : c * occDef p + (d : ℝ)⁻¹ * x i ^ (b / 2) ≤
      1 - rowMean b (infW d lam t p) + (d : ℝ)⁻¹ * infW d lam t p i ^ b := by
    unfold rowMean
    have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left herase hdi
    rw [← hs1]
    rw [← hs2] at hD
    nlinarith
  have hQ0 : 0 ≤ occDef p := sum_nonneg fun j _ => sq_nonneg _
  have hxi0 : 0 ≤ (d : ℝ)⁻¹ * x i ^ (b / 2) := mul_nonneg (by positivity)
    (Real.rpow_nonneg (hx0 i) _)
  by_cases hQ : δ ≤ occDef p
  · calc min (c * δ) (1 / (4 * d)) ≤ c * δ := min_le_left _ _
      _ ≤ c * occDef p := mul_le_mul_of_nonneg_left hQ hc.le
      _ ≤ _ := by linarith
  · push Not at hQ
    have hxi : 1 / 2 ≤ x i := by
      have hm := hMb p h0 hpb i
      have : M * occDef p ≤ M * δ := mul_le_mul_of_nonneg_left hQ.le hM0
      have hMδ : M * δ < 1 / 4 := by
        rw [hδ, mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      have hsq : (x i - 1) ^ 2 < 1 / 4 := by
        have : (x i - 1) ^ 2 ≤ M * occDef p := by simpa [hx, occDef] using hm
        linarith
      nlinarith [sq_nonneg (x i - 1)]
    have hpow : (1 / 4 : ℝ) ≤ x i ^ (b / 2) := by
      have h2 : ((1 : ℝ) / 2) ^ (b / 2) ≤ x i ^ (b / 2) :=
        Real.rpow_le_rpow (by norm_num) hxi (by linarith)
      have h3 : ((1 : ℝ) / 2) ^ (2 : ℝ) ≤ ((1 : ℝ) / 2) ^ (b / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h4 : ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 := by norm_num
      linarith
    calc min (c * δ) (1 / (4 * d)) ≤ 1 / (4 * d) := min_le_right _ _
      _ = (d : ℝ)⁻¹ * (1 / 4) := by field_simp
      _ ≤ (d : ℝ)⁻¹ * x i ^ (b / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hc.le hQ0]

/-- Occupancy deficit controls the angular deficit on the compact child range:
`E_i (Y_i - y_*)² ≤ C · ∑ᵢ (p_i - 1/d)²` for children in `[0, p̄]`. -/
theorem angDef_le_occDef {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
      angDef p ≤ C * occDef p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set B : ℝ := max (am_ang (1 - pbar)) (am_y0 d) with hB
  have hB0 : 0 ≤ B := le_trans (am_y0_nonneg d) (le_max_right _ _)
  set C0 : ℝ := Real.cosh B ^ 2 with hC0
  have hC0pos : 0 < C0 := by positivity
  refine ⟨C0 ^ 2, by positivity, fun p h0 hpb => ?_⟩
  have hy0 := cs_tanh_y0_sq hd
  have hty0 : 0 ≤ Real.tanh (am_y0 d) := cs_tanh_nonneg (am_y0_nonneg d)
  -- the lower Lipschitz bound of tanh on [0, B]
  have hlow : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ B → (b - a) / C0 ≤ Real.tanh b - Real.tanh a := by
    intro a b ha hab hb
    have hc : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2)
      hab hc.continuousOn (fun x _ => am_hasDerivAt_tanh x)
    have hcosh : Real.cosh c ^ 2 ≤ C0 := by
      have h1 : Real.cosh c ≤ Real.cosh B := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hc1.1]), abs_of_nonneg hB0]
        linarith [hc1.2]
      exact pow_le_pow_left₀ (Real.cosh_pos c).le h1 2
    have hba : 0 < b - a := by linarith
    have heq : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc2]; field_simp
    have hc0 : 0 < Real.cosh c ^ 2 := by have := Real.cosh_pos c; positivity
    have h3 : 1 / C0 ≤ 1 / Real.cosh c ^ 2 := one_div_le_one_div_of_le hc0 hcosh
    rw [heq]
    calc (b - a) / C0 = (1 / C0) * (b - a) := by ring
      _ ≤ (1 / Real.cosh c ^ 2) * (b - a) := mul_le_mul_of_nonneg_right h3 hba.le
  have hsq : ∀ a b : ℝ, 0 ≤ a → a ≤ B → 0 ≤ b → b ≤ B →
      (a - b) ^ 2 / C0 ^ 2 ≤ (Real.tanh a - Real.tanh b) ^ 2 := by
    intro a b ha0 haB hb0 hbB
    rcases lt_trichotomy a b with h | h | h
    · have h1 := hlow a b ha0 h hbB
      calc (a - b) ^ 2 / C0 ^ 2 = ((b - a) / C0) ^ 2 := by rw [div_pow]; ring
        _ ≤ (Real.tanh b - Real.tanh a) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by linarith) hC0pos.le) h1 2
        _ = (Real.tanh a - Real.tanh b) ^ 2 := by ring
    · subst h; simp
    · have h1 := hlow b a hb0 h haB
      calc (a - b) ^ 2 / C0 ^ 2 = ((a - b) / C0) ^ 2 := by rw [div_pow]
        _ ≤ (Real.tanh a - Real.tanh b) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by linarith) hC0pos.le) h1 2
  -- one coordinate
  have hcoord : ∀ j, (am_ang (1 - p j) - am_y0 d) ^ 2 ≤ C0 ^ 2 * d * (p j - 1 / d) ^ 2 := by
    intro j
    have hv0 : 0 < 1 - p j := by linarith [hpb j]
    have hv1 : 1 - p j ≤ 1 := by linarith [h0 j]
    set u := am_ang (1 - p j) with hu
    have hu0 : 0 ≤ u := am_ang_nonneg _
    have huB : u ≤ B := by
      refine le_trans ?_ (le_max_left _ _)
      rw [hu]
      unfold am_ang
      rw [Real.arsinh_le_arsinh]
      apply Real.sqrt_le_sqrt
      have h1p : 0 < 1 - pbar := by linarith
      have : 1 - pbar ≤ 1 - p j := by linarith [hpb j]
      have : 1 / (1 - p j) ≤ 1 / (1 - pbar) := one_div_le_one_div_of_le h1p this
      linarith
    have hpj : p j = Real.tanh u ^ 2 := by have := cs_v_eq hv0 hv1; linarith
    have htu : 0 ≤ Real.tanh u := cs_tanh_nonneg hu0
    have hg := hsq u (am_y0 d) hu0 huB (am_y0_nonneg d) (le_max_right _ _)
    have h2 : 1 / (d : ℝ) ≤ (Real.tanh u + Real.tanh (am_y0 d)) ^ 2 := by
      rw [← hy0]; nlinarith
    have e : p j - 1 / d = (Real.tanh u - Real.tanh (am_y0 d)) *
        (Real.tanh u + Real.tanh (am_y0 d)) := by rw [hpj, ← hy0]; ring
    have hprod : (u - am_y0 d) ^ 2 / C0 ^ 2 * (1 / d) ≤ (p j - 1 / d) ^ 2 := by
      rw [e, mul_pow]
      exact mul_le_mul hg h2 (by positivity) (sq_nonneg _)
    have : (u - am_y0 d) ^ 2 = (u - am_y0 d) ^ 2 / C0 ^ 2 * (1 / d) * (C0 ^ 2 * d) := by
      field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ C0 ^ 2 * d)]
  unfold angDef occDef
  calc (d : ℝ)⁻¹ * ∑ i, (am_ang (1 - p i) - am_y0 d) ^ 2
      ≤ (d : ℝ)⁻¹ * ∑ i, C0 ^ 2 * d * (p i - 1 / d) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hcoord j) (by positivity)
    _ = C0 ^ 2 * ∑ i, (p i - 1 / d) ^ 2 := by
        rw [← mul_sum, ← mul_assoc, ← mul_assoc]; field_simp

/-- **C5T-f (exterior.tex Lemma `raised`, source form, activity raise dropped).** For every
`p̄ < 1` there are `ρ₊ > 2` and `c > 0` such that for all `b ∈ [2, ρ₊]`, parent activities `λ e^{-s}`
(`0 ≤ λ ≤ λ_c`, `s ≥ 0`) and children in `[0, p̄]`:
`E_i(e^{h min(s,1)} w_i)^b ≤ 1 − c E_i(Y_i − y_*)²` with `h = scH d`, `Y_i = artanh √p_i`. -/
theorem c5t_raised {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam s : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ s → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (fun i => Real.exp (scH d * min s 1) * angW d (lam * Real.exp (-s)) p i)
          ≤ 1 - c * angDef p := by
  obtain ⟨s₁, c, hs₁, hs₁1, hc, hdef⟩ := crit_deficit hd hp0 hp1
  obtain ⟨C, hC, hang⟩ := angDef_le_occDef hd hp0 hp1
  refine ⟨2 + 2 * s₁, c / C, by linarith, div_pos hc hC, ?_⟩
  intro b hb2 hbρ lam s hl0 hl hs p h0 hpb
  have h1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hD := hdef ((b - 2) / 2) (by linarith) (by linarith) p h0 hpb
  rw [show 1 + (b - 2) / 2 = b / 2 by ring] at hD
  have hA := hang p h0 hpb
  have hterm : ∀ i, (Real.exp (scH d * min s 1) * angW d (lam * Real.exp (-s)) p i) ^ b ≤
      ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (b / 2) := by
    intro i
    have hw : 0 ≤ angW d (lam * Real.exp (-s)) p i := by unfold angW; positivity
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      (infW_rpow_le hd hl0 hl hs h0 h1 i (by linarith))
    unfold infW
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hw
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (scH_pos hd).le
  have hsum : rowMean b (fun i => Real.exp (scH d * min s 1) * angW d (lam * Real.exp (-s)) p i)
      ≤ (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (b / 2) := by
    unfold rowMean
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by positivity)
  have hcA : c / C * angDef p ≤ c * occDef p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
  linarith

/-- **C5T-g (`λ ≤ λ_c` angular contraction keeping its deficit;** G2 check G16 glue 1). For every
parent activity `0 ≤ λ ≤ λ_c` and children in `[0,1)`,
`d P(λ) ∑ p_i + (d/(d-1))^d ∑(p_i - 1/d)² / (6(U + λ_c)) ≤ 1`, `U = ∏(1-p_i)⁻¹`. -/
theorem angular_contraction_le_deficit {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) :
    (d : ℝ) * parentOcc lam p * ∑ i, p i +
      ((d : ℝ) / (d - 1)) ^ d / 6 * (∑ i, (p i - 1 / d) ^ 2) /
        ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
  have hA := angular_contraction hd p h0 h1
  have hmono := parentOcc_mono h1 hl0 hl
  have hsum : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => h0 i
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) * parentOcc lam p * ∑ i, p i ≤ (d : ℝ) * parentOcc (lamc d) p * ∑ i, p i := by
    gcongr
  unfold parentOcc at this hA ⊢
  linarith

end CritFPTAS.SCAng
