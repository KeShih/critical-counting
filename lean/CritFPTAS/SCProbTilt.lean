import CritFPTAS.SCProbDV

/-!
# SCPROB: TILT-CORE (graph-free tilted second-moment lemma behind (N9) and (N9′))

Design: `formalization/reports/SCPROB-design.md` §3.5 (v0) and §11 (v1, row-dependent `ε_i`).
Merge row: SPINCORE-SIMPLIFIED §3.2 M-13
("TILT-CORE: one graph-free lemma with ‖L_J‖‖B_J‖ as a parameter; (N9) and (N9′) are two norm
instances … CORRECTED: (N9) is **not** the w ≡ 1 case of (N9′)").

## Source (quoted)

`G6-levels-projection-stops-shortening.md`, S3: "The abstract core is graph-free. Fix a finite
hard-core Gibbs measure μ, functions S_i = Σ_z c_iz D_z + ξ_i with c_iz omitting σ_z, |c_iz| ≤ L_iz,
flip bounds B_iz, |ξ_i| ≤ ε, and any law ν. Then: E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) +
C(‖L_J‖‖B_J‖)·KL(ν‖μ), whenever ‖L_J‖‖B_J‖ ≤ c."  The check: "Valid formal shape: one graph-free
lemma with ‖L_J‖‖B_J‖ as a parameter, plus two separate norm instantiations."

The proof is that of (N9) (`proof/levels.md:105–115`): "tilt by e^f with f = t Σ_J S_i² … For each
coefficient condition on all spins except z. The residual pairs against the difference of S_i e^f
at the two ends of a feasible flip. At the end of higher f the absolute difference after dividing by
this larger exponential is at most B_iz + 2t|S_i| Σ_j B_jz|S_j| … The mass of this end dominates the
conditional variance factor. … Absorb the second for 0 ≤ t ≤ c e^{c₂r−Cg}. Integrating the bound on
E_t ΣS_i² and applying entropy duality proves (N9). For a set selected by a finite random record R
made from the sample, apply (N9) to each conditional law and average. Replace |J| by its
expectation and K by K + H_ν(R)."

## Formal shape (judgment calls J6–J8 of the design report)

* "graph-free": configurations `σ : Z → Bool` on a finite site set; `μ ≥ 0` any probability on
  them (feasible = `μ σ > 0`; a hard-core Gibbs measure is the instance); `D_z = hbRes μ z` the
  heat-bath residual `σ_z − μ(σ_z = 1 | σ_{−z})` (zero where a flip is infeasible);
* `‖L_J‖‖B_J‖` enters only through the bilinear bound `hnorm` (a parameter `κ`), which the operator
  norms imply by Cauchy–Schwarz; no smallness condition is needed (the tilt is taken at
  `t = 1/(8κ)`), and the constants are explicit (`2` and `8`);
* "integrating in t" is replaced by Gibbs' inequality for the tilted law at the single `t`
  (`kl_tilt_eq`, design report J7): only the absorbed bound at that `t` is used.

## Statements (frozen; status in the design report)

* `flipAt`, `hbRes`, `sqSum` (definitions).
* `tc_flip` — the per-coefficient flip estimate (proved; helpers `flipAt_flipAt`,
  `flip_pair_bound`, `sqSum_flip_le`).
* `tilt_absorb` — the absorbed tilted inequality at every `t ≥ 0` (proved from `tc_flip`).
* `tilt_core` — the target (proved from `tilt_absorb`, `dv_gibbs`, `kl_tilt_eq`).
* `tilt_core_rec` — the record version (proved from `tilt_core`, `kl_record`).

**v1 (statement review 2026-12-23).** `tilt_absorb`, `tilt_core`, `tilt_core_rec` take row-dependent
error bounds `ε : ι → ℝ` (`|ξ_i| ≤ ε_i`) and conclude with `Σ_{i∈J} ε_i²` in place of `ε²|J|`, as
(N9′) requires (`reports/WN-residual.md` §2.4 and F6).  A constant `ε_i = ε` recovers v0.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb

open Finset Real

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- The configuration with the spin at `z` flipped. -/
def flipAt (σ : Z → Bool) (z : Z) : Z → Bool := Function.update σ z (!σ z)

/-- The heat-bath residual `D_z(σ) = σ_z − μ(σ_z = 1 | σ_{−z})` (`0/0 = 0` on null fibres). -/
def hbRes (μ : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool) : ℝ :=
  (if σ z then 1 else 0) -
    μ (Function.update σ z true) / (μ (Function.update σ z true) + μ (Function.update σ z false))

/-- `F(σ) = Σ_{i∈J} S_i(σ)²`. -/
def sqSum (J : Finset ι) (S : ι → (Z → Bool) → ℝ) (σ : Z → Bool) : ℝ := ∑ i ∈ J, S i σ ^ 2

/-! ### Helpers for `tc_flip` (proved, not frozen) -/

theorem flipAt_flipAt (σ : Z → Bool) (z : Z) : flipAt (flipAt σ z) z = σ := by
  funext y; by_cases hy : y = z
  · subst hy; simp [flipAt]
  · simp [flipAt, hy]

/-- The difference of `S e^f` at the two ends of a flip, at the end `a` of higher `f`. -/
theorem flip_pair_bound {Sa Sb fa fb Bi D : ℝ} (hBi : |Sa - Sb| ≤ Bi) (hf : fb ≤ fa)
    (hD : fa - fb ≤ D) :
    |Sa * Real.exp fa - Sb * Real.exp fb| ≤ Real.exp fa * (Bi + |Sa| * D) := by
  have h1 : Real.exp fa - Real.exp fb ≤ Real.exp fa * (fa - fb) := by
    have := Real.add_one_le_exp (-(fa - fb))
    have e : Real.exp fb = Real.exp fa * Real.exp (-(fa - fb)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos fa).le
    nlinarith [Real.exp_pos fa]
  have h2 : 0 ≤ Real.exp fa - Real.exp fb := sub_nonneg.2 (Real.exp_le_exp.2 hf)
  have e : Sa * Real.exp fa - Sb * Real.exp fb =
      (Sa - Sb) * Real.exp fb + Sa * (Real.exp fa - Real.exp fb) := by ring
  rw [e]
  calc |(Sa - Sb) * Real.exp fb + Sa * (Real.exp fa - Real.exp fb)|
      ≤ |Sa - Sb| * Real.exp fb + |Sa| * (Real.exp fa - Real.exp fb) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h2]
    _ ≤ Bi * Real.exp fa + |Sa| * (Real.exp fa * (fa - fb)) := by
        have hB0 : 0 ≤ Bi := (abs_nonneg _).trans hBi
        have h3 : |Sa - Sb| * Real.exp fb ≤ Bi * Real.exp fa :=
          mul_le_mul hBi (Real.exp_le_exp.2 hf) (Real.exp_pos _).le hB0
        have h4 : |Sa| * (Real.exp fa - Real.exp fb) ≤ |Sa| * (Real.exp fa * (fa - fb)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        linarith
    _ ≤ Real.exp fa * (Bi + |Sa| * D) := by
        have := mul_le_mul_of_nonneg_left hD (mul_nonneg (abs_nonneg Sa) (Real.exp_pos fa).le)
        nlinarith [Real.exp_pos fa]

/-- `F(a) − F(b) ≤ 2 Σ_j B_j |S_j(a)|` across a feasible flip. -/
theorem sqSum_flip_le (J : Finset ι) (S : ι → (Z → Bool) → ℝ) (Bz : ι → ℝ) (a b : Z → Bool)
    (h : ∀ j ∈ J, |S j a - S j b| ≤ Bz j) :
    sqSum J S a - sqSum J S b ≤ 2 * ∑ j ∈ J, Bz j * |S j a| := by
  rw [sqSum, sqSum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := h j hj
  have e : S j a ^ 2 - S j b ^ 2 = 2 * S j a * (S j a - S j b) - (S j a - S j b) ^ 2 := by ring
  rw [e]
  have h1 : 2 * S j a * (S j a - S j b) ≤ 2 * (|S j a| * |S j a - S j b|) := by
    rw [mul_assoc, ← abs_mul]; nlinarith [le_abs_self (S j a * (S j a - S j b))]
  have h2 : |S j a| * |S j a - S j b| ≤ |S j a| * Bz j := mul_le_mul_of_nonneg_left hj' (abs_nonneg _)
  nlinarith [sq_nonneg (S j a - S j b)]

/-- **TC-FLIP** (the flip estimate for one coefficient, fixed `i ∈ J`, `z`, `t ≥ 0`):
`|E_μ[c_iz D_z S_i e^{tF}]| ≤ L_iz E_μ[e^{tF}(B_iz + 2t|S_i| Σ_j B_jz|S_j|)]`.
Source (`proof/levels.md:107–112`): "For each coefficient condition on all spins except z. The
residual pairs against the difference of S_i e^f at the two ends of a feasible flip. At the end of
higher f the absolute difference after dividing by this larger exponential is at most
B_iz + 2t|S_i| Σ_j B_jz|S_j| by writing S_i e^f − S'_i e^{f'} = (S_i − S'_i)e^{f'} + S_i(e^f − e^{f'})
and f − f' ≤ 2t Σ_j B_jz|S_j|. The mass of this end dominates the conditional variance factor."
(WN F6 step 6: "using S² − S'² ≤ 2|S||S − S'| at the end of higher f, and
π(1−π)e^{f_max} ≤ E[e^f | σ_{−z}]".) -/
theorem tc_flip (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset ι)
    (S : ι → (Z → Bool) → ℝ) (c : (Z → Bool) → ℝ) (Lz : ℝ) (hLz : 0 ≤ Lz) (Bz : ι → ℝ)
    (hBz : ∀ j, 0 ≤ Bz j) (i : ι) (hi : i ∈ J) (z : Z) {t : ℝ} (ht : 0 ≤ t)
    (homit : ∀ σ, c (flipAt σ z) = c σ)
    (hc : ∀ σ, 0 < μ σ → |c σ| ≤ Lz)
    (hflip : ∀ j ∈ J, ∀ σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S j σ - S j (flipAt σ z)| ≤ Bz j) :
    |∑ σ, μ σ * (c σ * hbRes μ z σ * (S i σ * Real.exp (t * sqSum J S σ)))| ≤
      Lz * ∑ σ, μ σ * Real.exp (t * sqSum J S σ) *
        (Bz i + 2 * t * |S i σ| * ∑ j ∈ J, Bz j * |S j σ|) := by
  set T : (Z → Bool) → ℝ := fun σ =>
    μ σ * (c σ * hbRes μ z σ * (S i σ * Real.exp (t * sqSum J S σ))) with hT
  set X : (Z → Bool) → ℝ := fun σ => Bz i + 2 * t * |S i σ| * ∑ j ∈ J, Bz j * |S j σ| with hX
  set H : (Z → Bool) → ℝ := fun σ => μ σ * Real.exp (t * sqSum J S σ) * X σ with hH
  have hX0 : ∀ σ, 0 ≤ X σ := fun σ => add_nonneg (hBz i) (mul_nonneg (by positivity)
    (sum_nonneg fun j _ => mul_nonneg (hBz j) (abs_nonneg _)))
  have hH0 : ∀ σ, 0 ≤ H σ := fun σ => mul_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) (hX0 σ)
  -- the flip involution
  have hinv : Function.Involutive (fun σ : Z → Bool => flipAt σ z) := fun σ => flipAt_flipAt σ z
  have hsym : ∀ G : (Z → Bool) → ℝ, ∑ σ, G σ = (∑ σ, (G σ + G (flipAt σ z))) / 2 := by
    intro G
    have hc : ∑ σ, G (flipAt σ z) = ∑ σ, G σ :=
      Fintype.sum_equiv (hinv.toPerm _) _ _ (fun _ => rfl)
    rw [sum_add_distrib, hc]; ring
  -- the pair estimate on `σ₁ = σ[z↦1]`, `σ₀ = σ[z↦0]`
  have key : ∀ σ, |T (Function.update σ z true) + T (Function.update σ z false)| ≤
      Lz * (H (Function.update σ z true) + H (Function.update σ z false)) := by
    intro σ
    set σ1 := Function.update σ z true with hσ1
    set σ0 := Function.update σ z false with hσ0
    have hf1 : flipAt σ1 z = σ0 := by simp [flipAt, hσ1, hσ0, Function.update_idem]
    have hf0 : flipAt σ0 z = σ1 := by simp [flipAt, hσ1, hσ0, Function.update_idem]
    have hcc : c σ0 = c σ1 := by rw [← hf1]; exact homit σ1
    set p1 := μ σ1
    set p0 := μ σ0
    have hb1 : hbRes μ z σ1 = 1 - p1 / (p1 + p0) := by
      simp [hbRes, hσ1, hσ0, Function.update_idem, p1, p0]
    have hb0 : hbRes μ z σ0 = 0 - p1 / (p1 + p0) := by
      simp [hbRes, hσ1, hσ0, Function.update_idem, p1, p0]
    have hp1 : 0 ≤ p1 := hμ σ1
    have hp0 : 0 ≤ p0 := hμ σ0
    set g1 := S i σ1 * Real.exp (t * sqSum J S σ1)
    set g0 := S i σ0 * Real.exp (t * sqSum J S σ0)
    have hTsum : T σ1 + T σ0 = c σ1 * (p1 * p0 / (p1 + p0)) * (g1 - g0) := by
      simp only [hT]
      rw [hb1, hb0, hcc]
      rcases (add_nonneg hp1 hp0).eq_or_lt with hz | hpos
      · have h1 : μ σ1 = 0 := by simp only [p1, p0] at hz hp1 hp0; linarith
        have h0 : μ σ0 = 0 := by simp only [p1, p0] at hz hp1 hp0; linarith
        simp [h1, h0, p1, p0]
      · field_simp; ring
    rw [hTsum]
    rcases hp1.eq_or_lt with h1 | h1
    · rw [← h1]; simp only [zero_mul, zero_div, mul_zero, abs_zero]
      exact mul_nonneg hLz (add_nonneg (hH0 _) (hH0 _))
    rcases hp0.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [mul_zero, zero_div, zero_mul, abs_zero]
      exact mul_nonneg hLz (add_nonneg (hH0 _) (hH0 _))
    have hcabs : |c σ1| ≤ Lz := hc σ1 h1
    have hfl1 : ∀ j ∈ J, |S j σ1 - S j σ0| ≤ Bz j := fun j hj => by
      have := hflip j hj σ1 h1 (by rw [hf1]; exact h0); rwa [hf1] at this
    have hfl0 : ∀ j ∈ J, |S j σ0 - S j σ1| ≤ Bz j := fun j hj => by
      have := hflip j hj σ0 h0 (by rw [hf0]; exact h1); rwa [hf0] at this
    have hw0 : 0 ≤ p1 * p0 / (p1 + p0) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    rcases le_total (t * sqSum J S σ0) (t * sqSum J S σ1) with hle | hle
    · -- `σ₁` is the end of higher `f`
      have hD : t * sqSum J S σ1 - t * sqSum J S σ0 ≤ 2 * t * ∑ j ∈ J, Bz j * |S j σ1| := by
        have := mul_le_mul_of_nonneg_left (sqSum_flip_le J S Bz σ1 σ0 hfl1) ht
        nlinarith
      have hg := flip_pair_bound (hfl1 i hi) hle hD
      have hw : p1 * p0 / (p1 + p0) ≤ p1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hX1 : Real.exp (t * sqSum J S σ1) * (Bz i + |S i σ1| * (2 * t * ∑ j ∈ J, Bz j * |S j σ1|))
          = Real.exp (t * sqSum J S σ1) * X σ1 := by simp only [hX]; ring
      rw [hX1] at hg
      calc |c σ1| * (p1 * p0 / (p1 + p0)) * |g1 - g0|
          ≤ Lz * p1 * (Real.exp (t * sqSum J S σ1) * X σ1) := by
            gcongr
          _ = Lz * H σ1 := by simp only [hH]; ring
          _ ≤ Lz * (H σ1 + H σ0) := by nlinarith [hH0 σ0]
    · -- `σ₀` is the end of higher `f`
      have hD : t * sqSum J S σ0 - t * sqSum J S σ1 ≤ 2 * t * ∑ j ∈ J, Bz j * |S j σ0| := by
        have := mul_le_mul_of_nonneg_left (sqSum_flip_le J S Bz σ0 σ1 hfl0) ht
        nlinarith
      have hg := flip_pair_bound (hfl0 i hi) hle hD
      have hw : p1 * p0 / (p1 + p0) ≤ p0 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hX0' : Real.exp (t * sqSum J S σ0) * (Bz i + |S i σ0| * (2 * t * ∑ j ∈ J, Bz j * |S j σ0|))
          = Real.exp (t * sqSum J S σ0) * X σ0 := by simp only [hX]; ring
      rw [hX0', abs_sub_comm] at hg
      calc |c σ1| * (p1 * p0 / (p1 + p0)) * |g1 - g0|
          ≤ Lz * p0 * (Real.exp (t * sqSum J S σ0) * X σ0) := by
            gcongr
          _ = Lz * H σ0 := by simp only [hH]; ring
          _ ≤ Lz * (H σ1 + H σ0) := by nlinarith [hH0 σ1]
  have hpair : ∀ σ, |T σ + T (flipAt σ z)| ≤ Lz * (H σ + H (flipAt σ z)) := by
    intro σ
    cases hσz : σ z
    · have e1 : Function.update σ z false = σ := by rw [← hσz]; exact Function.update_eq_self z σ
      have e2 : flipAt σ z = Function.update σ z true := by simp [flipAt, hσz]
      have := key σ
      rw [e1] at this
      rw [e2, add_comm (T σ), add_comm (H σ)]; exact this
    · have e1 : Function.update σ z true = σ := by rw [← hσz]; exact Function.update_eq_self z σ
      have e2 : flipAt σ z = Function.update σ z false := by simp [flipAt, hσz]
      have := key σ
      rw [e1] at this
      rw [e2]; exact this
  calc |∑ σ, T σ| = |(∑ σ, (T σ + T (flipAt σ z))) / 2| := by rw [← hsym]
    _ ≤ (∑ σ, |T σ + T (flipAt σ z)|) / 2 := by
        rw [abs_div, abs_two]; gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ σ, Lz * (H σ + H (flipAt σ z))) / 2 := by gcongr with σ; exact hpair σ
    _ = Lz * ∑ σ, H σ := by rw [← mul_sum, hsym H]; ring

/-- **TC-ABSORB**: the tilted inequality before absorption, at every `t ≥ 0`, with row-dependent
error bounds `|ξ_i| ≤ ε_i`:
`E_μ[e^{tF} F] ≤ E_μ[e^{tF}(Σ_{J,z} L B + Σ_J ε_i² + (2tκ + 1/4) F)]`.
Source (`proof/levels.md:105–113`): "In (N7) times S_i, the error costs at most one quarter of the
desired sum plus C e^{−cr}|J| … Thus after summing, apart from the error, we get at most
Σ_{iz} L_iz B_iz + 2t‖L‖‖B‖ E_t Σ_i S_i²." -/
theorem tilt_absorb (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ t : ℝ} (ht : 0 ≤ t)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, μ σ * Real.exp (t * sqSum J S σ) * sqSum J S σ ≤
      ∑ σ, μ σ * Real.exp (t * sqSum J S σ) *
        ((∑ i ∈ J, ∑ z, L i z * B i z) + (∑ i ∈ J, ε i ^ 2) + (2 * t * κ + 1 / 4) * sqSum J S σ) := by
  set e : (Z → Bool) → ℝ := fun σ => μ σ * Real.exp (t * sqSum J S σ) with he
  have he0 : ∀ σ, 0 ≤ e σ := fun σ => mul_nonneg (hμ σ) (Real.exp_pos _).le
  set G : ι → Z → (Z → Bool) → ℝ := fun i z σ =>
    B i z + 2 * t * |S i σ| * ∑ j ∈ J, B j z * |S j σ| with hG
  -- (A) the bound for one row
  have hrow : ∀ i ∈ J, ∑ σ, e σ * S i σ ^ 2 ≤
      ∑ z, L i z * ∑ σ, e σ * G i z σ + ∑ σ, e σ * (ε i ^ 2 + S i σ ^ 2 / 4) := by
    intro i hi
    have hsplit : ∑ σ, e σ * S i σ ^ 2 =
        ∑ z, ∑ σ, μ σ * (c i z σ * hbRes μ z σ * (S i σ * Real.exp (t * sqSum J S σ))) +
        ∑ σ, e σ * (ξ i σ * S i σ) := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rcases (hμ σ).eq_or_lt with h0 | hpos
      · simp [he, ← h0]
      · have hr := hrep i hi σ hpos
        calc e σ * S i σ ^ 2 = e σ * S i σ * S i σ := by ring
          _ = e σ * S i σ * (∑ z, c i z σ * hbRes μ z σ + ξ i σ) := by rw [← hr]
          _ = _ := by
            rw [mul_add, mul_sum]
            congr 1
            · exact sum_congr rfl fun z _ => by simp only [he]; ring
            · simp only [he]; ring
    rw [hsplit]
    refine add_le_add (sum_le_sum fun z _ => ?_) (sum_le_sum fun σ _ => ?_)
    · refine (le_abs_self _).trans ?_
      have := tc_flip μ hμ J S (c i z) (L i z) (hL i z) (fun j => B j z) (fun j => hB j z) i hi z ht
        (fun σ => homit i hi z σ) (fun σ hσ => hc i hi z σ hσ)
        (fun j hj σ h1 h2 => hflip j hj z σ h1 h2)
      exact this
    · rcases (hμ σ).eq_or_lt with h0 | hpos
      · simp [he, ← h0]
      · refine mul_le_mul_of_nonneg_left ?_ (he0 σ)
        have h1 := hξ i hi σ hpos
        have h2 : ξ i σ * S i σ ≤ |ξ i σ| * |S i σ| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : |ξ i σ| * |S i σ| ≤ ε i * |S i σ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        nlinarith [sq_nonneg (ε i - |S i σ| / 2), sq_abs (S i σ)]
  -- (B) sum over the rows
  have hsum := sum_le_sum hrow
  have hL1 : ∑ i ∈ J, ∑ σ, e σ * S i σ ^ 2 = ∑ σ, e σ * sqSum J S σ := by
    simp only [sqSum, mul_sum]; rw [sum_comm]
  rw [hL1] at hsum
  -- (C) interchange and compare pointwise
  have hR1 : ∑ i ∈ J, ∑ z, L i z * ∑ σ, e σ * G i z σ =
      ∑ σ, e σ * ∑ i ∈ J, ∑ z, L i z * G i z σ := by
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := J)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun z _ => by ring
  have hR2 : ∑ i ∈ J, ∑ σ, e σ * (ε i ^ 2 + S i σ ^ 2 / 4) =
      ∑ σ, e σ * ∑ i ∈ J, (ε i ^ 2 + S i σ ^ 2 / 4) := by
    simp only [mul_sum]; rw [sum_comm]
  have hre : ∀ σ, ∑ i ∈ J, ∑ z, L i z * G i z σ = (∑ i ∈ J, ∑ z, L i z * B i z) +
      2 * t * ∑ i ∈ J, ∑ j ∈ J, |S i σ| * (∑ z, L i z * B j z) * |S j σ| := by
    intro σ
    simp only [hG, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by ring
  have hpt : ∀ σ, (∑ i ∈ J, ∑ z, L i z * G i z σ) + ∑ i ∈ J, (ε i ^ 2 + S i σ ^ 2 / 4) ≤
      (∑ i ∈ J, ∑ z, L i z * B i z) + (∑ i ∈ J, ε i ^ 2) + (2 * t * κ + 1 / 4) * sqSum J S σ := by
    intro σ
    have hbil := hnorm (fun i => |S i σ|) (fun i => abs_nonneg _)
    have hsq : ∑ i ∈ J, |S i σ| ^ 2 = sqSum J S σ := by simp [sqSum, sq_abs]
    rw [hsq] at hbil
    have hε : ∑ i ∈ J, (ε i ^ 2 + S i σ ^ 2 / 4) = (∑ i ∈ J, ε i ^ 2) + sqSum J S σ / 4 := by
      rw [sum_add_distrib, sqSum, sum_div]
    rw [hre σ, hε]
    have : 2 * t * (∑ i ∈ J, ∑ j ∈ J, |S i σ| * (∑ z, L i z * B j z) * |S j σ|) ≤
        2 * t * (κ * sqSum J S σ) := mul_le_mul_of_nonneg_left hbil (by positivity)
    nlinarith
  calc ∑ σ, e σ * sqSum J S σ
      ≤ ∑ i ∈ J, (∑ z, L i z * ∑ σ, e σ * G i z σ + ∑ σ, e σ * (ε i ^ 2 + S i σ ^ 2 / 4)) := hsum
    _ = ∑ σ, e σ * ((∑ i ∈ J, ∑ z, L i z * G i z σ) + ∑ i ∈ J, (ε i ^ 2 + S i σ ^ 2 / 4)) := by
        rw [sum_add_distrib, hR1, hR2, ← sum_add_distrib]
        exact sum_congr rfl fun σ _ => by ring
    _ ≤ ∑ σ, e σ * ((∑ i ∈ J, ∑ z, L i z * B i z) + (∑ i ∈ J, ε i ^ 2) +
          (2 * t * κ + 1 / 4) * sqSum J S σ) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (he0 σ)

/-- **TILT-CORE** (target; v1: row-dependent error bounds). For a probability `μ` on
configurations, rows `J`, residual expansions `S_i = Σ_z c_iz D_z + ξ_i` with `c_iz` omitting `σ_z`,
`|c_iz| ≤ L_iz`, flip bounds `B_iz`, `|ξ_i| ≤ ε_i`, and the bilinear bound
`Σ_{i,j∈J} x_i (L Bᵀ)_{ij} x_j ≤ κ Σ x_i²` (`κ` stands for `‖L_J‖‖B_J‖`), every law `ν ≪ μ` satisfies
`E_ν Σ_J S_i² ≤ 2(Σ_{J,z} L_iz B_iz + Σ_J ε_i²) + 8κ KL(ν‖μ)`.
Source (`G6-…md` S3): "E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) + C(‖L_J‖‖B_J‖)·KL(ν‖μ), whenever
‖L_J‖‖B_J‖ ≤ c."  The row-dependent form (constant `ε_i = ε` gives `ε²|J|`) is what (N9′) needs
(`reports/WN-residual.md` F6 step 6: "the error ξ̃ costs ¼E_tΣS̃² + Ce^{−2cr}Σd^{−2|y_i|}", with
`|ξ̃_i| ≤ C d^{−|y_i|} e^{−cr}`); statement review 2026-12-23, design report §11. -/
theorem tilt_core (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + (∑ i ∈ J, ε i ^ 2)) + 8 * κ * kl ν μ := by
  set F := sqSum J S with hFdef
  set a := (∑ i ∈ J, ∑ z, L i z * B i z) + (∑ i ∈ J, ε i ^ 2) with ha_def
  have ha : 0 ≤ a := add_nonneg (sum_nonneg fun i _ => sum_nonneg fun z _ =>
    mul_nonneg (hL i z) (hB i z)) (sum_nonneg fun i _ => sq_nonneg _)
  have hkl0 : 0 ≤ kl ν μ := kl_nonneg_of_le ν μ hν hμ hac (by rw [hμ1, hν1])
  -- the tilted mean is at most `2a` whenever `2tκ ≤ 1/4`
  have hmean : ∀ t, 0 ≤ t → 2 * t * κ ≤ 1 / 4 →
      ∑ σ, μ σ * Real.exp (t * F σ) * F σ ≤ 2 * a * ∑ σ, μ σ * Real.exp (t * F σ) := by
    intro t ht htκ
    have h := tilt_absorb μ hμ J S ξ c L B hL hB ε ht hrep homit hc hξ hflip hnorm
    have hF0 : ∀ σ, 0 ≤ F σ := fun σ => sum_nonneg fun i _ => sq_nonneg _
    have e1 : ∑ σ, μ σ * Real.exp (t * F σ) * (a + (2 * t * κ + 1 / 4) * F σ) =
        a * ∑ σ, μ σ * Real.exp (t * F σ) +
          (2 * t * κ + 1 / 4) * ∑ σ, μ σ * Real.exp (t * F σ) * F σ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun σ _ => by ring
    rw [e1] at h
    have hS0 : 0 ≤ ∑ σ, μ σ * Real.exp (t * F σ) * F σ :=
      sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) (hF0 σ)
    nlinarith
  -- DV at a tilt `t > 0` with `2tκ ≤ 1/4`
  have hdvt : ∀ t, 0 < t → 2 * t * κ ≤ 1 / 4 → t * ∑ σ, ν σ * F σ ≤ kl ν μ + t * (2 * a) := by
    intro t ht htκ
    have hdv := dv_gibbs ν μ (fun σ => t * F σ) hν hν1 hμ hac
    have hW : 0 < ∑ σ, μ σ * Real.exp (t * F σ) := by
      obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
        by_contra hcon; push_neg at hcon
        have : ∑ σ, μ σ = 0 := sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
        linarith
      exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
        (single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (mem_univ σ))
    have htilt := kl_tilt_eq μ (fun σ => t * F σ) hμ hW
    have htilt0 : 0 ≤ kl (tilt μ fun σ => t * F σ) μ := by
      refine kl_nonneg_of_le _ μ (fun σ => div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le)
        hW.le) hμ (fun σ h => by simp [tilt, h]) ?_
      rw [hμ1]; simp only [tilt]; rw [← sum_div, div_self hW.ne']
    have hm := hmean t ht.le htκ
    have hmean' : ∑ σ, tilt μ (fun σ => t * F σ) σ * (t * F σ) ≤ t * (2 * a) := by
      simp only [tilt]
      have : ∑ σ, μ σ * Real.exp (t * F σ) / (∑ σ', μ σ' * Real.exp (t * F σ')) * (t * F σ) =
          t * (∑ σ, μ σ * Real.exp (t * F σ) * F σ) / (∑ σ', μ σ' * Real.exp (t * F σ')) := by
        rw [mul_sum, sum_div]; exact sum_congr rfl fun σ _ => by ring
      rw [this, div_le_iff₀ hW]
      nlinarith
    have hsum : ∑ σ, ν σ * (t * F σ) = t * ∑ σ, ν σ * F σ := by
      rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    rw [hsum] at hdv
    linarith
  rcases hκ.eq_or_lt with hκ0 | hκpos
  · -- `κ = 0`: every tilt is admissible
    rw [← hκ0]
    simp only [mul_zero, zero_mul, add_zero]
    by_contra hcon
    push_neg at hcon
    set d := ∑ σ, ν σ * F σ - 2 * a with hd
    have hdpos : 0 < d := by linarith
    have ht : 0 < (kl ν μ + 1) / d := by positivity
    have h := hdvt ((kl ν μ + 1) / d) ht (by rw [← hκ0]; simp)
    have : (kl ν μ + 1) / d * d = kl ν μ + 1 := by field_simp
    nlinarith
  · -- `κ > 0`: tilt at `t = 1/(8κ)`
    have ht : 0 < 1 / (8 * κ) := by positivity
    have h := hdvt (1 / (8 * κ)) ht (by field_simp; norm_num)
    have e : 1 / (8 * κ) * (8 * κ) = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 8 * κ)
    nlinarith

/-- **TILT-CORE, record version** (v1: row-dependent error bounds `|ξ_i| ≤ ε_i`). For a finite
record `R` of the sample selecting the rows `Jr (R σ)` (all hypotheses of `tilt_core` for every
possible row set, with one `κ`):
`E_ν Σ_{J(R)} S_i² ≤ 2 E_ν(Σ_{J(R),z} L B + Σ_{J(R)} ε_i²) + 8κ (KL(ν‖μ) + H_ν(R))`.
Source (`proof/levels.md:115`): "For a set selected by a finite random record R made from the
sample, apply (N9) to each conditional law and average. Replace |J| by its expectation and K by
K + H_ν(R), with Shannon entropy in natural units." -/
theorem tilt_core_rec {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (R : (Z → Bool) → ρ) (Jr : ρ → Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ r, ∀ i ∈ Jr r, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ r, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ Jr r, ∑ j ∈ Jr r, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ Jr r, x i ^ 2) :
    ∑ σ, ν σ * sqSum (Jr (R σ)) S σ ≤
      2 * ∑ σ, ν σ * ((∑ i ∈ Jr (R σ), ∑ z, L i z * B i z) + ∑ i ∈ Jr (R σ), ε i ^ 2) +
        8 * κ * (kl ν μ + entR ν R) := by
  set p : ρ → ℝ := fun r => ∑ σ ∈ univ.filter (fun σ => R σ = r), ν σ with hp
  set a : ρ → ℝ := fun r => (∑ i ∈ Jr r, ∑ z, L i z * B i z) + ∑ i ∈ Jr r, ε i ^ 2 with ha
  have hp0 : ∀ r, 0 ≤ p r := fun r => sum_nonneg fun σ _ => hν σ
  -- the bound for one value of the record
  have hper : ∀ r, ∑ σ ∈ univ.filter (fun σ => R σ = r), ν σ * sqSum (Jr r) S σ ≤
      2 * (p r * a r) + 8 * κ * (p r * kl (condR ν R r) μ) := by
    intro r
    rcases (hp0 r).eq_or_lt with h0 | hpos
    · have hz : ∀ σ ∈ univ.filter (fun σ => R σ = r), ν σ = 0 :=
        (sum_eq_zero_iff_of_nonneg fun σ _ => hν σ).1 h0.symm
      rw [sum_eq_zero fun σ hσ => by rw [hz σ hσ, zero_mul], ← h0]; simp
    · have hcν : ∀ σ, 0 ≤ condR ν R r σ := fun σ => by
        simp only [condR]; split_ifs
        · exact div_nonneg (hν σ) (hp0 r)
        · exact le_rfl
      have hsum_ite : ∀ f : (Z → Bool) → ℝ, ∑ σ, condR ν R r σ * f σ =
          (∑ σ ∈ univ.filter (fun σ => R σ = r), ν σ * f σ) / p r := by
        intro f
        simp only [condR, ite_mul, zero_mul]
        rw [← sum_filter, sum_div]
        exact sum_congr rfl fun σ _ => by ring
      have hcν1 : ∑ σ, condR ν R r σ = 1 := by
        have := hsum_ite (fun _ => 1)
        simp only [mul_one] at this
        rw [this, div_self hpos.ne']
      have hcac : ∀ σ, μ σ = 0 → condR ν R r σ = 0 := fun σ h => by
        simp only [condR, hac σ h, zero_div, ite_self]
      have hcond := tilt_core μ hμ hμ1 (condR ν R r) hcν hcν1 hcac (Jr r) S ξ c L B hL hB ε hκ
        (hrep r) (homit r) (hc r) (hξ r) (hflip r) (hnorm r)
      rw [hsum_ite, div_le_iff₀ hpos] at hcond
      have : (2 * a r + 8 * κ * kl (condR ν R r) μ) * p r =
          2 * (p r * a r) + 8 * κ * (p r * kl (condR ν R r) μ) := by ring
      linarith
  -- sum over the values of the record
  have hL : ∑ σ, ν σ * sqSum (Jr (R σ)) S σ =
      ∑ r, ∑ σ ∈ univ.filter (fun σ => R σ = r), ν σ * sqSum (Jr r) S σ := by
    rw [← sum_fiberwise univ R (fun σ => ν σ * sqSum (Jr (R σ)) S σ)]
    exact sum_congr rfl fun r _ => sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
  have hA : ∑ σ, ν σ * a (R σ) = ∑ r, p r * a r := by
    rw [← sum_fiberwise univ R (fun σ => ν σ * a (R σ))]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], ← sum_mul]
  have hK := kl_record ν μ R hν hμ hac
  calc ∑ σ, ν σ * sqSum (Jr (R σ)) S σ
      ≤ ∑ r, (2 * (p r * a r) + 8 * κ * (p r * kl (condR ν R r) μ)) := by
        rw [hL]; exact sum_le_sum fun r _ => hper r
    _ = 2 * ∑ σ, ν σ * a (R σ) + 8 * κ * (kl ν μ + entR ν R) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hA, ← hK]

end CritFPTAS.SCProb
