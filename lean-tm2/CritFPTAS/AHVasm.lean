import CritFPTAS.AHPivotIds
import CritFPTAS.InterpLog
import CritFPTAS.AHCutoff
import CritFPTAS.AHULocal
import CritFPTAS.ScaleDampLemmas

/-!
# APPROXHYP M1, node V-ASM: proved components (round 1; not frozen)

Design: `formalization/reports/APPROXHYP-design.md` §2.6 (V-ASM), §6.7 (the five-step plan of
`v_asm_at`), §6.7.2 (this round). Sources: `proof/pivots.md:104–123`, `interpolation.md:24–29`,
`reports/V4-interpolation.md` F2.

These are the generic and the mask components of the proof of `AHV8.v_asm_at`.  Everything here is
proved.  Round 2 (§6.7.3): the import of `AHV8` was replaced by its own imports (`AHPivotIds`,
`InterpLog`), and `mask_step` takes the body of `V9Hyp` written out, so that the dependency order is
now `AHVasm → AHM1Gen → AHM1Asm → AHV8` (the proof of `v_asm_at` lives in `AHM1Asm.v_asm_core`).

* `wvec`, `norm_wvec_sq`, `wvec_sum` — the weighted-`ℓ²` scaling `u ↦ (√μ_ω u_ω)_ω` into
  `EuclideanSpace ℂ Ω` (the pattern of `CriticalCounting.Walks.Prop31.Glue.toW`/`norm_toW_sq`,
  restated with Mathlib's `EuclideanSpace.norm_sq_eq` to avoid importing the Prop 3.1 operator
  library).
* `wl2_interpolation` — `InterpLog.log_subst_interpolation` for families of scalar polynomials in
  weighted `L²` (the form needed for the x-tube and ζ-tube steps on the live augmented space, with
  `μ = 1{live}·mass·postW`).
* `wl2_coeff_le` — `AHCutoff.norm_poly_coeff_le` in weighted `L²` (the Cauchy coefficient bounds of
  the w-disk, x-tube and ζ-tube steps).
* `augMu`, `augMu_nonneg`, `augLiveSum_eq`, `sum_augMu_le_one` — the live augmented space as the
  finite weighted space `Word d t × (Fin t → Fin m)` of total mass `≤ 1` (for `wvec` and Hölder).
* `Hpoly_damp`, `norm_evalC2_Hpoly_antitone` — `H` carries the damping only through `U`, so (I2)
  holds at every larger damping.
* `monoIdx2`, `evalC2_eq_support`, `evalC2_eq_box`, `monoIdx_apply`, `evalC3_eq_support`,
  `evalC3_eq_box` — complex evaluation of a two- or three-variable real polynomial of total degree
  `≤ D` as a finite sum over the coefficient box (`MvPolynomial.as_sum`, `aeval_monomial`,
  `le_totalDegree`); with `D` the `Finset.sup` of the total degrees over the augmented space, this
  puts `H` and `𝒞` in the `polyEval` form of the interpolation lemmas.
* `v9_mono`, `mask_step` — V-ASM step 1: (V9) at every larger damping (`AHULocal.dampU_antitone`),
  and `‖(1 − M_{C_T L}) UA‖_{L²(μ_t)} ≤ s/4` with `C_T = 2 + (|C| + 4)/c` (`AHBias.mask_loss`,
  `ScaleDampLemmas.sdl_sandwich_bounds`).
-/

open Finset

namespace CritFPTAS.AH

section WL2

variable {Ω : Type} [Fintype Ω]

/-- The weighted-`ℓ²` vector `(√μ_ω u_ω)_ω` in `EuclideanSpace ℂ Ω` (the scaling of
`CriticalCounting.Walks.Prop31.Glue.toW`, restated with Mathlib's `EuclideanSpace.norm_sq_eq`). -/
noncomputable def wvec (μ : Ω → ℝ) (u : Ω → ℂ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 (fun ω => ((Real.sqrt (μ ω) : ℝ) : ℂ) * u ω)

theorem norm_wvec_sq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (u : Ω → ℂ) :
    ‖wvec μ u‖ ^ 2 = ∑ ω, μ ω * ‖u ω‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [wvec, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (hμ ω)]

omit [Fintype Ω] in
theorem wvec_sum {ι : Type*} (s : Finset ι) (μ : Ω → ℝ) (a : ι → ℂ) (u : ι → Ω → ℂ) :
    ∑ i ∈ s, a i • wvec μ (u i) = wvec μ (fun ω => ∑ i ∈ s, a i * u i ω) := by
  ext ω
  simp only [wvec, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Weighted-`L²` interpolation** (`InterpLog.log_subst_interpolation` in
`EuclideanSpace ℂ Ω` via `wvec`): a family of polynomials `p_ω(z) = Σ_{j≤D} c_{ω,j} z^j` bounded by
`B` in weighted `L²` on the tube of radius `r` has `p(1)` within `ξ` (weighted `L²`) of the fixed
combination `Σ_j λ_{K,j} c_{·,j}` once `K ≥ K₀(1 + log max(1, B/ξ))`.  The weights `λ ∈ [0,1]`
vanish beyond `K` and do not depend on `Ω`, `μ`, `c`. -/
theorem wl2_interpolation (r : ℝ) (hr : 0 < r) :
    ∃ (K₀ : ℝ) (lam : ℕ → ℕ → ℝ), 0 < K₀ ∧
      (∀ K j, 0 ≤ lam K j ∧ lam K j ≤ 1) ∧ (∀ K j, K < j → lam K j = 0) ∧
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) →
        ∀ (D : ℕ) (c : Ω → ℕ → ℂ) (B ξ : ℝ), 0 ≤ B → 0 < ξ →
          (∀ z ∈ InterpLog.tube r,
            ∑ ω, μ ω * ‖∑ j ∈ range (D + 1), z ^ j * c ω j‖ ^ 2 ≤ B ^ 2) →
          ∀ K : ℕ, K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ K →
            ∑ ω, μ ω * ‖∑ j ∈ range (D + 1), c ω j -
              ∑ j ∈ range (D + 1), (lam K j : ℂ) * c ω j‖ ^ 2 ≤ ξ ^ 2 := by
  obtain ⟨K₀, lam, hK₀, hlam, hlam0, hint⟩ := InterpLog.log_subst_interpolation r hr
  refine ⟨K₀, lam, hK₀, hlam, hlam0, ?_⟩
  intro Ω _ μ hμ D c B ξ hB hξ hbd K hK
  set v : ℕ → EuclideanSpace ℂ Ω := fun j => wvec μ (fun ω => c ω j) with hv
  have hpe : ∀ z : ℂ, InterpLog.polyEval D v z =
      wvec μ (fun ω => ∑ j ∈ range (D + 1), z ^ j * c ω j) := by
    intro z
    unfold InterpLog.polyEval
    exact wvec_sum _ μ (fun j => z ^ j) (fun j ω => c ω j)
  have hB' : ∀ z ∈ InterpLog.tube r, ‖InterpLog.polyEval D v z‖ ≤ B := by
    intro z hz
    rw [hpe]
    have h2 := (norm_wvec_sq hμ _).trans_le (hbd z hz)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1 h2
  have h := hint D v B ξ hξ hB' K hK
  have e : InterpLog.polyEval D v 1 - ∑ j ∈ range (D + 1), (lam K j : ℂ) • v j =
      wvec μ (fun ω => ∑ j ∈ range (D + 1), c ω j -
        ∑ j ∈ range (D + 1), (lam K j : ℂ) * c ω j) := by
    rw [hpe, wvec_sum _ μ (fun j => (lam K j : ℂ)) (fun j ω => c ω j)]
    ext ω
    simp only [wvec, PiLp.toLp_apply, WithLp.ofLp_sub, Pi.sub_apply, one_pow, one_mul]
    ring
  rw [e] at h
  rw [← norm_wvec_sq hμ]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Weighted-`L²` Cauchy estimate** (`AHCutoff.norm_poly_coeff_le` in `EuclideanSpace ℂ Ω`):
a polynomial family bounded by `B` in weighted `L²` on the circle `|z| = R` has its `k`-th
coefficient bounded by `B / R^k`. -/
theorem wl2_coeff_le {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (N : ℕ)
    (c : Ω → ℕ → ℂ) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hbd : ∀ z : ℂ, ‖z‖ = R → ∑ ω, μ ω * ‖∑ j ∈ range (N + 1), z ^ j * c ω j‖ ^ 2 ≤ B ^ 2)
    (k : ℕ) (hk : k ≤ N) : ∑ ω, μ ω * ‖c ω k‖ ^ 2 ≤ (B / R ^ k) ^ 2 := by
  set v : ℕ → EuclideanSpace ℂ Ω := fun j => wvec μ (fun ω => c ω j) with hv
  have hB' : ∀ z : ℂ, ‖z‖ = R → ‖∑ j ∈ range (N + 1), z ^ j • v j‖ ≤ B := by
    intro z hz
    rw [wvec_sum _ μ (fun j => z ^ j) (fun j ω => c ω j)]
    have h2 := (norm_wvec_sq hμ _).trans_le (hbd z hz)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1 h2
  have h := norm_poly_coeff_le N v hR hB' k hk
  rw [← norm_wvec_sq hμ]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end WL2

open Classical in
/-- (V9) holds at every larger damping (`dampU_antitone`: `0 ≤ U' ≤ U`, and `UA = U·A`). -/
theorem v9_mono {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2)
    {rb rb' bexp bexp' : ℕ} (hrb : rb ≤ rb') (hb : bexp ≤ bexp') (c : ℝ) (t : ℕ) :
    ∑ w : Word d t, (if P.live w then mass d t *
        ((P.toTree hd).exactA (P.dampStep Dp rb' bexp') t w) ^ 2 *
          Real.exp (c * biasCharge P t w) else 0) ≤
      ∑ w : Word d t, (if P.live w then mass d t *
        ((P.toTree hd).exactA (P.dampStep Dp rb bexp) t w) ^ 2 *
          Real.exp (c * biasCharge P t w) else 0) := by
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · have hm : 0 ≤ mass d t := by unfold mass; positivity
    obtain ⟨h0, h1, -⟩ := dampU_antitone P hDp hrb hb t w
    have e : ∀ r b, (P.toTree hd).exactA (P.dampStep Dp r b) t w =
        P.dampU Dp r b t w * (P.toTree hd).Aw t w := fun _ _ => rfl
    rw [e, e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hm) (Real.exp_pos _).le
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
  · exact le_rfl

open Classical in
/-- **V-ASM step 1, the mask** (`pivots.md:113`; V4 F2): from (V9), at every larger damping, the
mask threshold `T = C_T L` with `C_T = 2 + (|C| + 4)/c` gives `‖(1 − M_T) UA‖_{L²(μ_t)} ≤ s/4`.
The hypothesis is the body of `AHV8.V9Hyp d hd`, written out (round 2: this file no longer imports
`AHV8`, so that `AHV8` can import the proof of `v_asm_at`); `V9Hyp d hd` unfolds to it. -/
theorem mask_step {d : ℕ} (hd : 2 ≤ d) (hV9 : ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then mass d t *
            ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
              Real.exp (c * biasCharge P t w) else 0) ≤ (2 * (n : ℝ) + 2) ^ C) :
    ∃ (rb₀ bexp₀ : ℕ) (CT : ℝ), 0 ≤ CT ∧ ∀ rb bexp : ℕ, rb₀ ≤ rb → bexp₀ ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2 := by
  obtain ⟨c, C, rb9, bexp9, hc, h9⟩ := hV9
  refine ⟨rb9, bexp9, 2 + (|C| + 4) / c, by positivity, ?_⟩
  intro rb bexp hrb hb V _ _ P Dp n t s hs0 hs1 hn hD
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 := fun v => by
    have := P.sdl_sandwich_bounds hD v; constructor <;> linarith [this.1, this.2]
  have hv9 := (v9_mono hd P hDp hrb hb c t).trans (h9 V P Dp n hn hD t)
  have hm := mask_loss P hd (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) hn hc hv9
    (T := (2 + (|C| + 4) / c) * scaleL n s)
  refine hm.trans ?_
  set L := scaleL n s with hL
  have hLpos : 0 < L := scaleL_pos' hs0 hs1
  have hn2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hratio : 2 * (n : ℝ) + 2 ≤ (2 * (n : ℝ) + 2) / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have hexpL : Real.exp L = (2 * (n : ℝ) + 2) / s := by
    rw [hL]; unfold scaleL; exact Real.exp_log (by positivity)
  have h4 : (4 : ℝ) ≤ (2 * (n : ℝ) + 2) / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hL1 : 3 / 4 ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < (2 * (n : ℝ) + 2) / s)
    have hinv : ((2 * (n : ℝ) + 2) / s)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    rw [hL]; unfold scaleL; linarith
  -- `(2n+2)^C ≤ e^{|C| L}`
  have hpowC : (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * L) := by
    calc (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ |C| :=
          Real.rpow_le_rpow_of_exponent_le hn2 (le_abs_self C)
      _ ≤ ((2 * (n : ℝ) + 2) / s) ^ |C| :=
          Real.rpow_le_rpow (by linarith) hratio (abs_nonneg C)
      _ = Real.exp (|C| * L) := by
          rw [← hexpL, ← Real.exp_mul, mul_comm]
  -- `e^{−4L} ≤ (s/4)^2`
  have hs4 : Real.exp (-(4 * L)) ≤ (s / 4) ^ 2 := by
    have he : Real.exp (-L) = s / (2 * (n : ℝ) + 2) := by
      rw [Real.exp_neg, hexpL, inv_div]
    have h1 : Real.exp (-L) ≤ s / 2 := by
      rw [he]; exact div_le_div_of_nonneg_left hs0.le (by norm_num) (by linarith)
    have h2 : Real.exp (-L) ≤ 1 / 4 := by
      rw [he, div_le_iff₀ (by linarith)]; nlinarith
    have h0 : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
    have e4 : Real.exp (-(4 * L)) = Real.exp (-L) ^ 2 * Real.exp (-L) ^ 2 := by
      rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e4]
    calc Real.exp (-L) ^ 2 * Real.exp (-L) ^ 2 ≤ (s / 2) ^ 2 * (1 / 4) ^ 2 := by gcongr
      _ ≤ (s / 4) ^ 2 := by nlinarith
  refine le_trans ?_ hs4
  calc Real.exp (c * (1 - (2 + (|C| + 4) / c) * L)) * (2 * (n : ℝ) + 2) ^ C
      ≤ Real.exp (c * (1 - (2 + (|C| + 4) / c) * L)) * Real.exp (|C| * L) :=
        mul_le_mul_of_nonneg_left hpowC (Real.exp_pos _).le
    _ = Real.exp (c * (1 - 2 * L) - 4 * L) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
    _ ≤ Real.exp (-(4 * L)) := Real.exp_le_exp.2 (by nlinarith)

open MvPolynomial

section Aug

variable {V : Type*} [DecidableEq V] {d m : ℕ}

open Classical in
/-- The weight of the live augmented space at level `t`: `1{live}·(d!d)^{-t}·postW`. -/
noncomputable def augMu (P : DirectedProblem V d) (Qd : Quadrature d m) (t : ℕ)
    (ω : Word d t × (Fin t → Fin m)) : ℝ :=
  if P.live ω.1 then mass d t * postW Qd ω.1 ω.2 else 0

theorem augMu_nonneg (P : DirectedProblem V d) (Qd : Quadrature d m) (t : ℕ)
    (ω : Word d t × (Fin t → Fin m)) : 0 ≤ augMu P Qd t ω := by
  unfold augMu
  split_ifs
  · exact mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd _ _)
  · exact le_rfl

/-- `E_live,π` as a weighted sum over the augmented space `Word d t × (Fin t → Fin m)`. -/
theorem augLiveSum_eq (P : DirectedProblem V d) (Qd : Quadrature d m) (F : AugFn d m) (t : ℕ) :
    augLiveSum P Qd F t = ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω * F t ω.1 ω.2 := by
  unfold augLiveSum augMu
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
  · simp

open Classical in
/-- The total live augmented mass is at most one. -/
theorem sum_augMu_le_one (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m) (t : ℕ) :
    ∑ ω : Word d t × (Fin t → Fin m), augMu P Qd t ω ≤ 1 := by
  have h := augLiveSum_eq P Qd (fun _ _ _ => 1) t
  simp only [mul_one] at h
  rw [← h]
  unfold augLiveSum
  simp only [mul_one, postW_sum Qd hd]
  calc ∑ w : Word d t, (if P.live w then mass d t else 0) ≤ ∑ _w : Word d t, mass d t :=
        Finset.sum_le_sum fun w _ => by
          split_ifs
          · exact le_rfl
          · unfold mass; positivity
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mass]
        have hc : Fintype.card (Word d t) = (d.factorial * d) ^ t := by
          simp [Word, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
        rw [hc]
        have hpos : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
          have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
          exact_mod_cast this.ne'
        push_cast
        rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hpos), one_pow]

end Aug

section Damp

variable {V : Type*} [DecidableEq V] {d m : ℕ}

/-- `H` carries the damping only through the scalar `U` (`interpolation.md:19`, `H = U q^{−t} …`). -/
theorem Hpoly_damp (P : DirectedProblem V d) (Qd : Quadrature d m) (Dp : V → ℝ) {t : ℕ}
    (w : Word d t) (ρ : Fin t → Fin m) :
    ∃ Hb : MvPolynomial (Fin 2) ℝ, ∀ rb bexp : ℕ,
      Hpoly P Qd Dp rb bexp t w ρ = C (P.dampU Dp rb bexp t w) * Hb := by
  refine ⟨if (P.bareRun w).isSome then C ((qd d)⁻¹ ^ t) *
      ∑ I ∈ indepSets P.G P.S,
        C (gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k))) *
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            (1 + (C (p0 d) + C (Qd.node (ρ (Fin.rev k)) - p0 d) * X 0 +
                C (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) * X 1) *
              C (Xsp (d := d) I (slotAt P w k s)))
    else 0, fun rb bexp => ?_⟩
  unfold Hpoly
  split_ifs
  · rw [C_mul, mul_assoc]
  · rw [mul_zero]

/-- `|H|` decreases with the damping (pointwise at every complex point). -/
theorem norm_evalC2_Hpoly_antitone (P : DirectedProblem V d) (Qd : Quadrature d m) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb rb' bexp bexp' : ℕ} (hrb : rb ≤ rb') (hb : bexp ≤ bexp')
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ) :
    ‖evalC2 x y (Hpoly P Qd Dp rb' bexp' t w ρ)‖ ≤ ‖evalC2 x y (Hpoly P Qd Dp rb bexp t w ρ)‖ := by
  obtain ⟨Hb, hH⟩ := Hpoly_damp P Qd Dp w ρ
  obtain ⟨h0, h1, -⟩ := dampU_antitone P hDp hrb hb t w
  rw [hH, hH]
  unfold evalC2
  simp only [map_mul, aeval_C, Complex.coe_algebraMap, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end Damp

section Box

/-- The exponent `x^b w^e` in two variables. -/
noncomputable def monoIdx2 (b e : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 b + Finsupp.single 1 e

theorem monoIdx2_apply (v : Fin 2 →₀ ℕ) : monoIdx2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> simp [monoIdx2]

theorem evalC2_eq_support (p : MvPolynomial (Fin 2) ℝ) (x y : ℂ) :
    evalC2 x y p = ∑ v ∈ p.support, ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * x ^ (v 0) * y ^ (v 1) := by
  unfold evalC2
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp [Fin.prod_univ_two, mul_assoc]

/-- **Box representation** of a two-variable polynomial of total degree `≤ D`. -/
theorem evalC2_eq_box (p : MvPolynomial (Fin 2) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D) (x y : ℂ) :
    evalC2 x y p = ∑ b ∈ range (D + 1), ∑ e ∈ range (D + 1),
      ((AddMonoidAlgebra.coeff p (monoIdx2 b e) : ℝ) : ℂ) * x ^ b * y ^ e := by
  rw [evalC2_eq_support, ← Finset.sum_product']
  have hinj : Set.InjOn (fun be : ℕ × ℕ => monoIdx2 be.1 be.2)
      ((range (D + 1)) ×ˢ (range (D + 1)) : Finset (ℕ × ℕ)) := by
    intro a _ b _ h
    have h0 := congrArg (fun v : Fin 2 →₀ ℕ => v 0) h
    have h1 := congrArg (fun v : Fin 2 →₀ ℕ => v 1) h
    simp [monoIdx2] at h0 h1
    exact Prod.ext h0 h1
  have himg := Finset.sum_image (f := fun v : Fin 2 →₀ ℕ => ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * x ^ (v 0) * y ^ (v 1))
    hinj
  have hval : ∀ be : ℕ × ℕ, (monoIdx2 be.1 be.2) 0 = be.1 ∧ (monoIdx2 be.1 be.2) 1 = be.2 := by
    intro be; simp [monoIdx2]
  rw [show (∑ be ∈ (range (D + 1)) ×ˢ (range (D + 1)),
      ((AddMonoidAlgebra.coeff p (monoIdx2 be.1 be.2) : ℝ) : ℂ) * x ^ be.1 * y ^ be.2) =
      ∑ be ∈ (range (D + 1)) ×ˢ (range (D + 1)),
        (fun v : Fin 2 →₀ ℕ => ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * x ^ (v 0) * y ^ (v 1)) (monoIdx2 be.1 be.2) from
      Finset.sum_congr rfl fun be _ => by simp only [(hval be).1, (hval be).2]]
  rw [← himg]
  refine Finset.sum_subset ?_ ?_
  · intro v hv
    rw [Finset.mem_image]
    have hdeg := le_totalDegree hv
    have hs : v.sum (fun _ e => e) = v 0 + v 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    refine ⟨(v 0, v 1), ?_, monoIdx2_apply v⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro v _ hv
    rw [MvPolynomial.notMem_support_iff.1 hv]
    simp

theorem monoIdx_apply (v : Fin 3 →₀ ℕ) : monoIdx (v 0, v 1, v 2) = v := by
  ext i; fin_cases i <;> simp [monoIdx]

theorem evalC3_eq_support (p : MvPolynomial (Fin 3) ℝ) (ζ x y : ℂ) :
    evalC3 ζ x y p = ∑ v ∈ p.support, ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * ζ ^ (v 0) * x ^ (v 1) * y ^ (v 2) := by
  unfold evalC3
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp [Fin.prod_univ_three, mul_assoc]

/-- **Box representation** of a three-variable polynomial of total degree `≤ D`. -/
theorem evalC3_eq_box (p : MvPolynomial (Fin 3) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D) (ζ x y : ℂ) :
    evalC3 ζ x y p = ∑ a ∈ range (D + 1), ∑ b ∈ range (D + 1), ∑ e ∈ range (D + 1),
      ((AddMonoidAlgebra.coeff p (monoIdx (a, b, e)) : ℝ) : ℂ) * ζ ^ a * x ^ b * y ^ e := by
  rw [evalC3_eq_support]
  simp_rw [← Finset.sum_product']
  set box := (range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ (range (D + 1))) with hbox
  have hinj : Set.InjOn (fun α : ℕ × ℕ × ℕ => monoIdx α) (box : Set (ℕ × ℕ × ℕ)) := by
    intro a _ b _ h
    have h0 := congrArg (fun v : Fin 3 →₀ ℕ => v 0) h
    have h1 := congrArg (fun v : Fin 3 →₀ ℕ => v 1) h
    have h2 := congrArg (fun v : Fin 3 →₀ ℕ => v 2) h
    simp [monoIdx] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have himg := Finset.sum_image (s := box)
    (f := fun v : Fin 3 →₀ ℕ => ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * ζ ^ (v 0) * x ^ (v 1) * y ^ (v 2)) hinj
  have hval : ∀ α : ℕ × ℕ × ℕ, (monoIdx α) 0 = α.1 ∧ (monoIdx α) 1 = α.2.1 ∧
      (monoIdx α) 2 = α.2.2 := by
    intro α; simp [monoIdx]
  rw [show (∑ α ∈ box, ((AddMonoidAlgebra.coeff p (monoIdx (α.1, α.2.1, α.2.2)) : ℝ) : ℂ) * ζ ^ α.1 * x ^ α.2.1 *
      y ^ α.2.2) = ∑ α ∈ box, (fun v : Fin 3 →₀ ℕ => ((AddMonoidAlgebra.coeff p v : ℝ) : ℂ) * ζ ^ (v 0) *
        x ^ (v 1) * y ^ (v 2)) (monoIdx α) from
      Finset.sum_congr rfl fun α _ => by simp only [(hval α).1, (hval α).2.1, (hval α).2.2]]
  rw [← himg]
  refine Finset.sum_subset ?_ ?_
  · intro v hv
    rw [Finset.mem_image]
    have hdeg := le_totalDegree hv
    have hs : v.sum (fun _ e => e) = v 0 + v 1 + v 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    refine ⟨(v 0, v 1, v 2), ?_, monoIdx_apply v⟩
    simp only [hbox, Finset.mem_product, Finset.mem_range]
    omega
  · intro v _ hv
    rw [MvPolynomial.notMem_support_iff.1 hv]
    simp

end Box

end CritFPTAS.AH
