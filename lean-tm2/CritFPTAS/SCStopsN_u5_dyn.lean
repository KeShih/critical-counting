import CritFPTAS.SCStopsLib
import Mathlib.Algebra.Order.Chebyshev

/-!
# SC-STOPS node `u5_dyn` (`stops.md:75–83`)

Proves `CritFPTAS.SCStops.Sys.u5_dyn_proof` (verbatim type of frozen `SCStopsNodes.lean`
`Sys.u5_dyn`) and exports alias `CritFPTAS.SCStops.N.u5_dyn`, importing only sorry-free modules.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg ind_le_one ind_true ind_false ind_and geom_partial_le)

namespace CritFPTAS.SCStops

namespace U5Dyn

open scoped Classical

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- Ranges (a)+(b) predicate: below `N_g` and not a moderated-gap candidate (`stops.md:75–76`). -/
private def detCond (X : Sys Ω ι Λ Y Ex P K) (A0 M Nst M1 g : ℕ) (i : ι) (r : ℕ) : Prop :=
  r < Ng M Nst g ∧ ¬ X.midC A0 M Nst M1 i g r

private lemma supE_nonneg (X : Sys Ω ι Λ Y Ex P K) (i : ι) (g r : ℕ) (σ : Ω) :
    0 ≤ X.supE i g r σ :=
  Real.iSup_nonneg fun _ => sq_nonneg _

private lemma poly_le_exp {α : ℝ} (hα : 0 < α) (r : ℕ) :
    (1 + (r : ℝ)) ≤ (1 + 1 / α) * Real.exp (α * r) := by
  have h1 : 1 + α * (r : ℝ) ≤ Real.exp (α * r) := by linarith [Real.add_one_le_exp (α * (r : ℝ))]
  have h2 : 1 + (r : ℝ) ≤ (1 + 1 / α) * (1 + α * (r : ℝ)) := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    field_simp
    nlinarith [mul_nonneg hα.le hr0]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

private lemma poly_pow_le_exp {α : ℝ} (hα : 0 < α) (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    (1 + (r : ℝ)) ^ k ≤ (1 + (k : ℝ) / α) ^ k * Real.exp (α * r) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := poly_le_exp (α := α / k) (div_pos hα hk0) r
  have h1' : 1 + (r : ℝ) ≤ (1 + (k : ℝ) / α) * Real.exp (α / k * r) := by
    rwa [one_div_div] at h1
  have hpow := pow_le_pow_left₀ (by positivity) h1' k
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hexp : (k : ℝ) * (α / k * r) = α * r := by field_simp
  rwa [hexp] at hpow

private lemma sum_one_add_mul_pow_le (s : Finset ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ g ∈ s, (1 + (g : ℝ)) * q ^ g ≤ 1 / (1 - q) + q / (1 - q) ^ 2 := by
  set Nm := s.sup id + 1
  have hsub : s ⊆ range Nm := fun g hg => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hg))
  have h1 : ∑ g ∈ s, (1 + (g : ℝ)) * q ^ g ≤ ∑ g ∈ range Nm, (1 + (g : ℝ)) * q ^ g :=
    sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => by positivity
  have h2 : ∑ g ∈ range Nm, (1 + (g : ℝ)) * q ^ g =
      ∑ g ∈ range Nm, q ^ g + ∑ g ∈ range Nm, (g : ℝ) * q ^ g := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
  have h3 := geom_partial_le hq0 hq1 Nm
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h4 : ∑ g ∈ range Nm, (g : ℝ) * q ^ g ≤ q / (1 - q) ^ 2 :=
    sum_le_hasSum (range Nm) (fun g _ => mul_nonneg (Nat.cast_nonneg g) (pow_nonneg hq0 g))
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm)
  linarith

private lemma geom_crude {q : ℝ} (hq1 : 1 ≤ q) (n : ℕ) :
    ∑ r ∈ range n, q ^ r ≤ (n : ℝ) * q ^ n := by
  calc ∑ r ∈ range n, q ^ r
      ≤ ∑ _r ∈ range n, q ^ n :=
        sum_le_sum fun r hr => pow_le_pow_right₀ hq1 (mem_range.1 hr).le
    _ = (n : ℝ) * q ^ n := by rw [sum_const, card_range, nsmul_eq_mul]

private lemma Bm_sq_eq {d : ℕ} {Ce eps : ℝ} (hd : 1 ≤ d) (g : ℕ) :
    Bm d Ce eps g ^ 2 = Ce ^ 2 * Real.exp ((2 * eps - 2 * Real.log d) * g) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ = Real.exp (-Real.log d) := by rw [Real.exp_neg, Real.exp_log hd0]
  unfold Bm
  rw [hinv, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_assoc, ← Real.exp_add]
  congr 2; push_cast; ring

private lemma swap_biUnion {ι : Type} (I : Finset ι) (t : ι → Finset ℕ) (f : ι → ℕ → ℝ) :
    ∑ i ∈ I, ∑ a ∈ t i, f i a =
      ∑ a ∈ I.biUnion t, ∑ i ∈ I.filter (fun i => a ∈ t i), f i a := by
  classical
  have h1 : ∀ i ∈ I, ∑ a ∈ t i, f i a = ∑ a ∈ I.biUnion t, (if a ∈ t i then f i a else 0) := by
    intro i hi
    rw [← sum_filter]
    congr 1; ext a; simp only [mem_filter]
    exact ⟨fun ha => ⟨mem_biUnion.2 ⟨i, hi, ha⟩, ha⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_filter]

private lemma sum_ind_eq_card {ι : Type} (I : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ I, ind (p i) = ((I.filter p).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [ind, h]

/-! ### Pointwise bounds on `supE` -/

/-- On `detCond`, `EllOK` kills `1[ℓ ≤ r]`, leaving `supE ≤ 1[ρ ≤ r] · (2 B_m(g))²` (`stops.md:75`). -/
private lemma supE_le_det [Nonempty Ex] (X : Sys Ω ι Λ Y Ex P K) (A0 M Nst M1 : ℕ)
    (hE : X.EllOK M Nst) (d : ℕ) (Ce eps : ℝ)
    (hstat : ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g)
    (i : ι) (g : ℕ) (hg : g ∈ X.gaps i) (r : ℕ) (hr : r < X.R i)
    (hdc : detCond X A0 M Nst M1 g i r) (σ : Ω) :
    X.supE i g r σ ≤ ind (X.rho i ≤ r) * (2 * Bm d Ce eps g) ^ 2 := by
  have hellgt : r < X.ell i g σ := lt_of_lt_of_le (lt_min hdc.1 hr) (hE i g σ).1
  have hgate0 : ind (X.ell i g σ ≤ r) = 0 := ind_false (not_le.2 hellgt)
  by_cases hρ : X.rho i ≤ r
  · have hg1 : X.gate i g r σ = 1 := by unfold Sys.gate; rw [ind_true hρ, hgate0]; ring
    rw [ind_true hρ, one_mul]
    refine ciSup_le fun e => ?_
    unfold Sys.Esucc; rw [hg1, one_mul]
    have ha := abs_le.1 (hstat i g hg r σ e)
    have hb := abs_le.1 (hstat i g hg (r + 1) σ e)
    have hUU : |X.U i g r σ e - X.U i g (r + 1) σ e| ≤ 2 * Bm d Ce eps g := by
      rw [abs_le]; constructor <;> linarith
    calc (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2
        = |X.U i g r σ e - X.U i g (r + 1) σ e| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * Bm d Ce eps g) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hUU 2
  · have hg0 : X.gate i g r σ = 0 := by unfold Sys.gate; rw [ind_false hρ, hgate0]; ring
    rw [ind_false hρ, zero_mul]
    refine ciSup_le fun e => ?_
    unfold Sys.Esucc; rw [hg0]; norm_num

/-- Range (c) pointwise bound: (U6) + Cauchy–Schwarz + scaled `d^{-g}` (`stops.md:77`). -/
private lemma supE_le_cs_scaled [Nonempty Ex] (X : Sys Ω ι Λ Y Ex P K) (d A0 : ℕ) (Ce eps : ℝ)
    (hU6 : X.U6Diff d A0 Ce eps) (i : ι) (g : ℕ) (hg : g ∈ X.gaps i) (r : ℕ)
    (hA0 : A0 * (1 + g) ≤ r) (hr : r < X.R i) (σ : Ω) :
    X.supE i g r σ ≤ Ce ^ 2 * Real.exp (2 * eps * g) * (X.J i g).card *
      ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by
  have hgate : |X.gate i g r σ| ≤ 1 := by
    unfold Sys.gate
    have h1 := ind_le_one (X.rho i ≤ r); have h1' := ind_nonneg (X.rho i ≤ r)
    have h2 := ind_le_one (X.ell i g σ ≤ r); have h2' := ind_nonneg (X.ell i g σ ≤ r)
    rw [abs_le]; constructor <;> linarith
  have hgate2 : X.gate i g r σ ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (X.gate i g r σ)]
  have hcs : (∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 ≤
      (X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := X.J i g) (f := fun y => |X.dt y r σ|)
  have hpull : Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2) =
      Ce ^ 2 * Real.exp (2 * eps * g) * (X.J i g).card *
        ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by
    have hsum : ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 =
        (((d : ℝ)⁻¹) ^ g) ^ 2 * ∑ y ∈ X.J i g, X.dt y r σ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    have hexp : Real.exp (2 * eps * (g : ℝ)) = Real.exp (eps * g) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsum, hexp]; unfold Bm; ring
  refine ciSup_le fun e => ?_
  have hU := hU6 i g hg r σ e hA0 hr
  have hU2 : (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2 ≤
      Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2) := by
    calc (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2
        = |X.U i g r σ e - X.U i g (r + 1) σ e| ^ 2 := (sq_abs _).symm
      _ ≤ (Bm d Ce eps g * ∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = Bm d Ce eps g ^ 2 * (∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 := by ring
      _ ≤ Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  calc X.Esucc i g r σ e ^ 2
      = X.gate i g r σ ^ 2 * (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2 := by
        unfold Sys.Esucc; ring
    _ ≤ 1 * (Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2)) :=
        mul_le_mul hgate2 hU2 (sq_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, hpull]

/-- Range (d) pointwise bound: (U6) + `ind_rho_le` + Cauchy–Schwarz (`stops.md:75`). -/
private lemma supE_le_cs_Ay [Nonempty Ex] (X : Sys Ω ι Λ Y Ex P K) (d A0 : ℕ) (Ce eps : ℝ)
    (hT : X.TUnit) (hU6 : X.U6Diff d A0 Ce eps) (i : ι) (g : ℕ) (hg : g ∈ X.gaps i) (r : ℕ)
    (hA0 : A0 * (1 + g) ≤ r) (hr : r < X.R i) (σ : Ω) :
    X.supE i g r σ ≤ 2 * Bm d Ce eps g ^ 2 * (X.J i g).card *
      ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
  have hgate : ∀ y, X.gate i g r σ * X.dt y r σ = -(X.Ay i g y r σ + X.Ey i y r σ) := by
    intro y; unfold Sys.gate Sys.Ay Sys.Ey; rw [X.ind_rho_le i hr, ind_true hr]; ring
  have hE1 : ∀ y, |X.Ey i y r σ| ≤ 1 := by
    intro y
    have hdt : |X.dt y r σ| ≤ 1 := by
      unfold Sys.dt; have h1 := hT y r σ; have h2 := hT y (r + 1) σ
      rw [abs_le]; constructor <;> linarith
    unfold Sys.Ey
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
    calc ind (r < X.R i) * ind (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i) * |X.dt y r σ|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (ind_le_one _) (ind_le_one _) (ind_nonneg _)
          zero_le_one) hdt (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hsum : ∑ y ∈ X.J i g, (X.gate i g r σ * X.dt y r σ) ^ 2 ≤
      2 * ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [hgate y]
    have h1 : X.Ey i y r σ ^ 2 ≤ |X.Ey i y r σ| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (X.Ey i y r σ), hE1 y]
    nlinarith [sq_nonneg (X.Ay i g y r σ - X.Ey i y r σ)]
  have hcs : (∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 ≤
      (X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := X.J i g) (f := fun y => |X.dt y r σ|)
  refine ciSup_le fun e => ?_
  have hU := hU6 i g hg r σ e hA0 hr
  have hU2 : (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2 ≤
      Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2) := by
    calc (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2
        = |X.U i g r σ e - X.U i g (r + 1) σ e| ^ 2 := (sq_abs _).symm
      _ ≤ (Bm d Ce eps g * ∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = Bm d Ce eps g ^ 2 * (∑ y ∈ X.J i g, |X.dt y r σ|) ^ 2 := by ring
      _ ≤ Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have hpull : X.gate i g r σ ^ 2 *
      (Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2)) =
      Bm d Ce eps g ^ 2 * (X.J i g).card *
        ∑ y ∈ X.J i g, (X.gate i g r σ * X.dt y r σ) ^ 2 := by
    have hrw : ∑ y ∈ X.J i g, (X.gate i g r σ * X.dt y r σ) ^ 2 =
        X.gate i g r σ ^ 2 * ∑ y ∈ X.J i g, X.dt y r σ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [hrw]; ring
  calc X.Esucc i g r σ e ^ 2
      = X.gate i g r σ ^ 2 * (X.U i g r σ e - X.U i g (r + 1) σ e) ^ 2 := by
        unfold Sys.Esucc; ring
    _ ≤ X.gate i g r σ ^ 2 *
          (Bm d Ce eps g ^ 2 * ((X.J i g).card * ∑ y ∈ X.J i g, X.dt y r σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hU2 (sq_nonneg _)
    _ = Bm d Ce eps g ^ 2 * (X.J i g).card *
          ∑ y ∈ X.J i g, (X.gate i g r σ * X.dt y r σ) ^ 2 := hpull
    _ ≤ Bm d Ce eps g ^ 2 * (X.J i g).card *
          (2 * ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Bm d Ce eps g ^ 2 * (X.J i g).card *
          ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by ring

/-! ### Ranges (a)+(b): deterministic bound -/

private lemma range_a_sum (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (A0 : ℕ)
    (b Crho Z κU : ℝ) (hκU : 0 ≤ κU) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (hCrho : 0 ≤ Crho)
    (hRho : X.RhoCount I b Crho Z) (g : ℕ) :
    ∑ i ∈ I, ∑ r ∈ (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ r < A0 * (1 + g)),
        Real.exp (κU * r) ≤
      Crho * Z * ((A0 * (1 + g) : ℕ) : ℝ) * Real.exp ((κU + b) * ((A0 * (1 + g) : ℕ) : ℝ)) := by
  classical
  set t : ι → Finset ℕ := fun i =>
    (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ r < A0 * (1 + g))
  have hsub : I.biUnion t ⊆ range (A0 * (1 + g)) := by
    intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hr
    exact mem_range.2 (mem_filter.1 hi).2.2
  rw [swap_biUnion I t (fun _ r => Real.exp (κU * r))]
  have hstep : ∑ r ∈ I.biUnion t, ∑ i ∈ I.filter (fun i => r ∈ t i), Real.exp (κU * r) ≤
      ∑ r ∈ range (A0 * (1 + g)), Crho * Z * Real.exp ((κU + b) * r) := by
    refine (sum_le_sum fun r hr => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity)
    have hsubF : I.filter (fun i => r ∈ t i) ⊆ I.filter (fun i => X.rho i ≤ r ∧ r < X.R i) := by
      intro i hi
      obtain ⟨hiI, hit⟩ := mem_filter.1 hi
      obtain ⟨hrR, hρ, _⟩ := mem_filter.1 hit
      exact mem_filter.2 ⟨hiI, hρ, mem_range.1 hrR⟩
    rw [sum_const, nsmul_eq_mul]
    have hc : ((I.filter (fun i => r ∈ t i)).card : ℝ) ≤ Crho * Real.exp (b * r) * Z :=
      le_trans (Nat.cast_le.2 (card_le_card hsubF)) (hRho r)
    calc ((I.filter (fun i => r ∈ t i)).card : ℝ) * Real.exp (κU * r)
        ≤ (Crho * Real.exp (b * r) * Z) * Real.exp (κU * r) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = Crho * Z * Real.exp ((κU + b) * r) := by
          rw [show (κU + b) * (r : ℝ) = b * r + κU * r by ring, Real.exp_add]; ring
  refine hstep.trans ?_
  rw [← mul_sum]
  have hq1 : (1 : ℝ) ≤ Real.exp (κU + b) := Real.one_le_exp (by linarith)
  have hpow : ∀ r : ℕ, Real.exp ((κU + b) * r) = Real.exp (κU + b) ^ r := fun r => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [hpow]
  have hgb := geom_crude hq1 (A0 * (1 + g))
  exact (mul_le_mul_of_nonneg_left hgb (mul_nonneg hCrho hZ)).trans_eq (by ring)

private lemma range_b_sum (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (M1 Ncap : ℕ) (hM1 : 1 ≤ M1)
    (b Crho Z κU : ℝ) (hκU : 0 ≤ κU) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (hCrho : 0 ≤ Crho)
    (hRho : X.RhoCount I b Crho Z) :
    ∑ i ∈ I, ∑ r ∈ (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ncap),
        Real.exp (κU * r) ≤
      Crho * Z * (Ncap : ℝ) * Real.exp ((κU + b / M1) * (Ncap : ℝ)) := by
  classical
  have hM1R : (0 : ℝ) < M1 := by exact_mod_cast hM1
  set t : ι → Finset ℕ := fun i =>
    (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ncap)
  have hsub : I.biUnion t ⊆ range Ncap := by
    intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hr
    exact mem_range.2 (mem_filter.1 hi).2.2.2
  rw [swap_biUnion I t (fun _ r => Real.exp (κU * r))]
  have hstep : ∑ r ∈ I.biUnion t, ∑ i ∈ I.filter (fun i => r ∈ t i), Real.exp (κU * r) ≤
      ∑ r ∈ range Ncap, Crho * Z * Real.exp ((κU + b / M1) * r) := by
    refine (sum_le_sum fun r _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity)
    have hsubF : I.filter (fun i => r ∈ t i) ⊆
        I.filter (fun i => X.rho i ≤ r / M1 ∧ r / M1 < X.R i) := by
      intro i hi
      obtain ⟨hiI, hit⟩ := mem_filter.1 hi
      obtain ⟨hrR, _, hmid, _⟩ := mem_filter.1 hit
      have hdiv : X.rho i ≤ r / M1 :=
        (Nat.le_div_iff_mul_le hM1).2 (by rw [mul_comm]; exact hmid.le)
      exact mem_filter.2 ⟨hiI, hdiv, lt_of_le_of_lt (Nat.div_le_self r M1) (mem_range.1 hrR)⟩
    rw [sum_const, nsmul_eq_mul]
    have hc : ((I.filter (fun i => r ∈ t i)).card : ℝ) ≤ Crho * Real.exp (b * (r / M1 : ℕ)) * Z :=
      le_trans (Nat.cast_le.2 (card_le_card hsubF)) (hRho (r / M1))
    have hdivR : Real.exp (b * (r / M1 : ℕ)) ≤ Real.exp (b / M1 * r) := by
      apply Real.exp_le_exp.2
      have h1 : ((r / M1 : ℕ) : ℝ) ≤ (r : ℝ) / M1 := Nat.cast_div_le
      calc b * ((r / M1 : ℕ) : ℝ) ≤ b * ((r : ℝ) / M1) := mul_le_mul_of_nonneg_left h1 hb
        _ = b / M1 * r := by ring
    calc ((I.filter (fun i => r ∈ t i)).card : ℝ) * Real.exp (κU * r)
        ≤ (Crho * Real.exp (b * (r / M1 : ℕ)) * Z) * Real.exp (κU * r) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ ≤ (Crho * Real.exp (b / M1 * r) * Z) * Real.exp (κU * r) := by
          gcongr
      _ = Crho * Z * Real.exp ((κU + b / M1) * r) := by
          rw [show (κU + b / M1) * (r : ℝ) = b / M1 * r + κU * r by ring, Real.exp_add]; ring
  refine hstep.trans ?_
  rw [← mul_sum]
  have hq1 : (1 : ℝ) ≤ Real.exp (κU + b / M1) :=
    Real.one_le_exp (add_nonneg hκU (div_nonneg hb hM1R.le))
  have hpow : ∀ r : ℕ, Real.exp ((κU + b / M1) * r) = Real.exp (κU + b / M1) ^ r := fun r => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [hpow]
  have hgb := geom_crude hq1 Ncap
  exact (mul_le_mul_of_nonneg_left hgb (mul_nonneg hCrho hZ)).trans_eq (by ring)

private lemma det_core {d : ℕ} {Ce eps rate κU δ Crho Z Pcoef Scoef : ℝ} (g : ℕ) (hd : 1 ≤ d)
    (hCrho : 0 ≤ Crho) (hZ : 0 ≤ Z) (hP : 0 ≤ Pcoef)
    (hρ : (Scoef + 1) * κU + Scoef * rate + 2 * eps - 2 * Real.log d ≤ -δ) :
    Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 *
        (Crho * Z * (Pcoef * (1 + (g : ℝ))) * Real.exp ((κU + rate) * (Scoef * (1 + (g : ℝ))))) ≤
      4 * Ce ^ 2 * Crho * Z * Pcoef * Real.exp (Scoef * (κU + rate)) *
        ((1 + (g : ℝ)) * Real.exp (-δ) ^ g) := by
  have hBm : (2 * Bm d Ce eps g) ^ 2 = 4 * Ce ^ 2 * Real.exp ((2 * eps - 2 * Real.log d) * g) := by
    rw [mul_pow, Bm_sq_eq hd]; ring
  rw [hBm]
  have heq : Real.exp (κU * g) * (4 * Ce ^ 2 * Real.exp ((2 * eps - 2 * Real.log d) * g)) *
      (Crho * Z * (Pcoef * (1 + (g : ℝ))) * Real.exp ((κU + rate) * (Scoef * (1 + (g : ℝ))))) =
      4 * Ce ^ 2 * Crho * Z * Pcoef * Real.exp (Scoef * (κU + rate)) * (1 + (g : ℝ)) *
        Real.exp ((g : ℝ) * ((Scoef + 1) * κU + Scoef * rate + 2 * eps - 2 * Real.log d)) := by
    have h1 : Real.exp (κU * g) * Real.exp ((2 * eps - 2 * Real.log d) * g) *
        Real.exp ((κU + rate) * (Scoef * (1 + (g : ℝ)))) =
        Real.exp (Scoef * (κU + rate)) *
          Real.exp ((g : ℝ) * ((Scoef + 1) * κU + Scoef * rate + 2 * eps - 2 * Real.log d)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = 4 * Ce ^ 2 * Crho * Z * Pcoef * (1 + (g : ℝ)) *
            (Real.exp (κU * g) * Real.exp ((2 * eps - 2 * Real.log d) * g) *
              Real.exp ((κU + rate) * (Scoef * (1 + (g : ℝ))))) := by ring
      _ = _ := by rw [h1]; ring
  rw [heq]
  have hpow : Real.exp (-δ) ^ g = Real.exp ((g : ℝ) * (-δ)) := by rw [← Real.exp_nat_mul]
  rw [hpow, ← mul_assoc]
  gcongr

/-- Combined deterministic bound on ranges (a)+(b) (`stops.md:75–76`). -/
private lemma det_bound (d A0 M Nst M1 : ℕ) (Ce eps b Crho κU : ℝ) (hd : 2 ≤ d) (hA0 : 1 ≤ A0)
    (hM1 : 1 ≤ M1) (hCe : 0 ≤ Ce) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hbA : b * A0 + 2 * eps < 2 * Real.log d) (hbM : b * M / M1 + 2 * eps < 2 * Real.log d)
    (hCrho : 0 ≤ Crho) (hκU : 0 < κU)
    (hκA : κU ≤ (2 * Real.log d - b * A0 - 2 * eps) / 2 / ((A0 : ℝ) + 1))
    (hκB : κU ≤ (2 * Real.log d - b * M / M1 - 2 * eps) / 2 / ((M : ℝ) + 1)) :
    ∃ Kdet : ℝ, 0 ≤ Kdet ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Ex] [Nonempty Ex]
        (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        0 ≤ Z → X.EllOK M Nst →
        (∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g) →
        X.RhoCount I b Crho Z →
        ∀ σ : Ω, ∑ i ∈ I, ∑ g ∈ X.gaps i,
            ∑ r ∈ (range (X.R i)).filter (detCond X A0 M Nst M1 g i),
              Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ ≤ Kdet * Z := by
  have hd1 : 1 ≤ d := by omega
  set δA := (2 * Real.log d - b * A0 - 2 * eps) / 2
  set δB := (2 * Real.log d - b * M / M1 - 2 * eps) / 2
  have hδA : 0 < δA := by dsimp [δA]; linarith
  have hδB : 0 < δB := by dsimp [δB]; linarith
  have hρA : ((A0 : ℝ) + 1) * κU + A0 * b + 2 * eps - 2 * Real.log d ≤ -δA := by
    have h1 := mul_le_mul_of_nonneg_left hκA (show (0 : ℝ) ≤ (A0 : ℝ) + 1 by positivity)
    have h2 : ((A0 : ℝ) + 1) * (δA / ((A0 : ℝ) + 1)) = δA := by field_simp
    dsimp [δA] at h1 h2 ⊢; linarith
  have hρB : ((M : ℝ) + 1) * κU + M * (b / M1) + 2 * eps - 2 * Real.log d ≤ -δB := by
    have h1 := mul_le_mul_of_nonneg_left hκB (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
    have h2 : ((M : ℝ) + 1) * (δB / ((M : ℝ) + 1)) = δB := by field_simp
    have h3 : (M : ℝ) * (b / M1) = b * M / M1 := by ring
    dsimp [δB] at h1 h2 ⊢; linarith
  have hqA1 : Real.exp (-δA) < 1 := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.2 (neg_lt_zero.2 hδA)
  have hqB1 : Real.exp (-δB) < 1 := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.2 (neg_lt_zero.2 hδB)
  have h1A : 0 < 1 - Real.exp (-δA) := by linarith
  have h1B : 0 < 1 - Real.exp (-δB) := by linarith
  set GA := 1 / (1 - Real.exp (-δA)) + Real.exp (-δA) / (1 - Real.exp (-δA)) ^ 2
  set GB := 1 / (1 - Real.exp (-δB)) + Real.exp (-δB) / (1 - Real.exp (-δB)) ^ 2
  set K1 := 4 * Ce ^ 2 * Crho * A0 * Real.exp ((A0 : ℝ) * (κU + b)) * GA
  set K2 := 4 * Ce ^ 2 * Crho * ((M : ℝ) + Nst) * Real.exp (((M : ℝ) + Nst) * (κU + b / M1)) * GB
  refine ⟨K1 + K2, by positivity, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ X I Z hZ hEll hstat hRho σ
  classical
  set S1 : ι → ℕ → ℝ := fun i g =>
    ∑ r ∈ (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ r < A0 * (1 + g)), Real.exp (κU * r)
  set S2 : ι → ℕ → ℝ := fun i g =>
    ∑ r ∈ (range (X.R i)).filter (fun r => X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g),
      Real.exp (κU * r)
  set Fg : ι → ℕ → ℝ := fun i g =>
    Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * (S1 i g + S2 i g)
  have hrow : ∀ i ∈ I, ∀ g ∈ X.gaps i,
      ∑ r ∈ (range (X.R i)).filter (detCond X A0 M Nst M1 g i),
          Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ ≤ Fg i g := by
    intro i _ g hg
    have hpt : ∀ r ∈ (range (X.R i)).filter (detCond X A0 M Nst M1 g i),
        Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ ≤
          Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * Real.exp (κU * r) *
            (ind (X.rho i ≤ r ∧ r < A0 * (1 + g)) +
              ind (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g)) := by
      intro r hr
      obtain ⟨hrR, hdc⟩ := mem_filter.1 hr
      have hsup := supE_le_det X A0 M Nst M1 hEll d Ce eps hstat i g hg r (mem_range.1 hrR) hdc σ
      have he : Real.exp (κU * ((g : ℝ) + r)) = Real.exp (κU * g) * Real.exp (κU * r) := by
        rw [← Real.exp_add]; ring_nf
      rw [he]
      by_cases hρ : X.rho i ≤ r
      · rw [ind_true hρ, one_mul] at hsup
        have hcases : r < A0 * (1 + g) ∨ M1 * X.rho i < r := by
          by_contra hc
          have h1 : A0 * (1 + g) ≤ r := le_of_not_gt fun h => hc (Or.inl h)
          have h2 : r ≤ M1 * X.rho i := le_of_not_gt fun h => hc (Or.inr h)
          exact hdc.2 ⟨h1, hdc.1, mem_range.1 hrR, h2, hρ⟩
        have hge1 : (1 : ℝ) ≤ ind (X.rho i ≤ r ∧ r < A0 * (1 + g)) +
            ind (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g) := by
          rcases hcases with h1 | h2
          · have hi1 : ind (X.rho i ≤ r ∧ r < A0 * (1 + g)) = 1 := ind_true ⟨hρ, h1⟩
            rw [hi1]; linarith [ind_nonneg (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g)]
          · have hi2 : ind (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g) = 1 :=
              ind_true ⟨hρ, h2, hdc.1⟩
            rw [hi2]; linarith [ind_nonneg (X.rho i ≤ r ∧ r < A0 * (1 + g))]
        calc Real.exp (κU * g) * Real.exp (κU * r) * X.supE i g r σ
            ≤ Real.exp (κU * g) * Real.exp (κU * r) * (2 * Bm d Ce eps g) ^ 2 := by gcongr
          _ = Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * Real.exp (κU * r) * 1 := by ring
          _ ≤ _ := by gcongr
      · rw [ind_false hρ, zero_mul] at hsup
        have hz := le_antisymm hsup (supE_nonneg X i g r σ)
        rw [hz, mul_zero]
        have hnn1 := ind_nonneg (X.rho i ≤ r ∧ r < A0 * (1 + g))
        have hnn2 := ind_nonneg (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g)
        positivity
    refine (sum_le_sum hpt).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => by
      have h1 := ind_nonneg (X.rho i ≤ r ∧ r < A0 * (1 + g))
      have h2 := ind_nonneg (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g)
      positivity).trans_eq ?_
    have heq : ∀ r ∈ range (X.R i),
        Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * Real.exp (κU * r) *
          (ind (X.rho i ≤ r ∧ r < A0 * (1 + g)) +
            ind (X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g)) =
        Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 *
          ((if X.rho i ≤ r ∧ r < A0 * (1 + g) then Real.exp (κU * r) else 0) +
           (if X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g then Real.exp (κU * r) else 0)) := by
      intro r _
      by_cases h1 : X.rho i ≤ r ∧ r < A0 * (1 + g)
      · by_cases h2 : X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g
        · rw [ind_true h1, ind_true h2, if_pos h1, if_pos h2]; ring
        · rw [ind_true h1, ind_false h2, if_pos h1, if_neg h2]; ring
      · by_cases h2 : X.rho i ≤ r ∧ M1 * X.rho i < r ∧ r < Ng M Nst g
        · rw [ind_false h1, ind_true h2, if_neg h1, if_pos h2]; ring
        · rw [ind_false h1, ind_false h2, if_neg h1, if_neg h2]; ring
    rw [sum_congr rfl heq, ← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]
  calc ∑ i ∈ I, ∑ g ∈ X.gaps i,
        ∑ r ∈ (range (X.R i)).filter (detCond X A0 M Nst M1 g i),
          Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ
      ≤ ∑ i ∈ I, ∑ g ∈ X.gaps i, Fg i g :=
        sum_le_sum fun i hi => sum_le_sum fun g hg => hrow i hi g hg
    _ = ∑ g ∈ I.biUnion X.gaps, ∑ i ∈ I.filter (fun i => g ∈ X.gaps i), Fg i g :=
        swap_biUnion I X.gaps Fg
    _ ≤ ∑ g ∈ I.biUnion X.gaps,
          (4 * Ce ^ 2 * Crho * Z * A0 * Real.exp ((A0 : ℝ) * (κU + b)) *
              ((1 + (g : ℝ)) * Real.exp (-δA) ^ g) +
           4 * Ce ^ 2 * Crho * Z * ((M : ℝ) + Nst) * Real.exp (((M : ℝ) + Nst) * (κU + b / M1)) *
              ((1 + (g : ℝ)) * Real.exp (-δB) ^ g)) := by
        refine sum_le_sum fun g _ => ?_
        have hext : ∑ i ∈ I.filter (fun i => g ∈ X.gaps i), Fg i g ≤ ∑ i ∈ I, Fg i g :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
            have h1 : 0 ≤ S1 i g := sum_nonneg fun _ _ => (Real.exp_pos _).le
            have h2 : 0 ≤ S2 i g := sum_nonneg fun _ _ => (Real.exp_pos _).le
            dsimp [Fg]; positivity
        have hfac : ∑ i ∈ I, Fg i g =
            Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * (∑ i ∈ I, S1 i g) +
            Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * (∑ i ∈ I, S2 i g) := by
          dsimp [Fg]; rw [← mul_sum, sum_add_distrib, mul_add]
        rw [hfac] at hext
        refine hext.trans (add_le_add ?_ ?_)
        · have hA1 := range_a_sum X I A0 b Crho Z κU hκU.le hb hZ hCrho hRho g
          have hA2 := det_core (d := d) (Ce := Ce) (eps := eps) (rate := b) (κU := κU) (δ := δA)
            (Crho := Crho) (Z := Z) (Pcoef := A0) (Scoef := A0) g hd1 hCrho hZ (Nat.cast_nonneg _)
            hρA
          have hcast : ((A0 * (1 + g) : ℕ) : ℝ) = (A0 : ℝ) * (1 + (g : ℝ)) := by push_cast; ring
          rw [hcast] at hA1
          exact (mul_le_mul_of_nonneg_left hA1 (by positivity)).trans hA2
        · have hB1 := range_b_sum X I M1 (Ng M Nst g) hM1 b Crho Z κU hκU.le hb hZ hCrho hRho
          have hNg : ((Ng M Nst g : ℕ) : ℝ) = (M : ℝ) * (1 + (g : ℝ)) + (Nst : ℝ) := by
            unfold Ng; push_cast; ring
          rw [hNg] at hB1
          have hB1' : Crho * Z * ((M : ℝ) * (1 + (g : ℝ)) + Nst) *
              Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)) + Nst)) ≤
              Real.exp ((κU + b / M1) * Nst) *
                (Crho * Z * (((M : ℝ) + Nst) * (1 + (g : ℝ))) *
                  Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ))))) := by
            have hle : (M : ℝ) * (1 + (g : ℝ)) + Nst ≤ ((M : ℝ) + Nst) * (1 + (g : ℝ)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) g]
            have hexp : Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)) + Nst)) =
                Real.exp ((κU + b / M1) * Nst) *
                  Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)))) := by
              rw [← Real.exp_add]; ring_nf
            rw [hexp]
            calc Crho * Z * ((M : ℝ) * (1 + (g : ℝ)) + Nst) *
                  (Real.exp ((κU + b / M1) * Nst) *
                    Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)))))
                ≤ Crho * Z * (((M : ℝ) + Nst) * (1 + (g : ℝ))) *
                  (Real.exp ((κU + b / M1) * Nst) *
                    Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ))))) := by gcongr
              _ = _ := by ring
          have hB2 := det_core (d := d) (Ce := Ce) (eps := eps) (rate := b / M1) (κU := κU)
            (δ := δB) (Crho := Crho) (Z := Z) (Pcoef := (M : ℝ) + Nst) (Scoef := M) g hd1 hCrho hZ
            (by positivity) hρB
          calc Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 * ∑ i ∈ I, S2 i g
              ≤ Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 *
                  (Real.exp ((κU + b / M1) * Nst) *
                    (Crho * Z * (((M : ℝ) + Nst) * (1 + (g : ℝ))) *
                      Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)))))) :=
                mul_le_mul_of_nonneg_left (hB1.trans hB1') (by positivity)
            _ = Real.exp ((κU + b / M1) * Nst) *
                  (Real.exp (κU * g) * (2 * Bm d Ce eps g) ^ 2 *
                    (Crho * Z * (((M : ℝ) + Nst) * (1 + (g : ℝ))) *
                      Real.exp ((κU + b / M1) * ((M : ℝ) * (1 + (g : ℝ)))))) := by ring
            _ ≤ Real.exp ((κU + b / M1) * Nst) *
                  (4 * Ce ^ 2 * Crho * Z * ((M : ℝ) + Nst) *
                    Real.exp ((M : ℝ) * (κU + b / M1)) *
                    ((1 + (g : ℝ)) * Real.exp (-δB) ^ g)) :=
                mul_le_mul_of_nonneg_left hB2 (Real.exp_pos _).le
            _ = _ := by
                have hexp : Real.exp ((κU + b / M1) * Nst) * Real.exp ((M : ℝ) * (κU + b / M1)) =
                    Real.exp (((M : ℝ) + Nst) * (κU + b / M1)) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc _ = 4 * Ce ^ 2 * Crho * Z * ((M : ℝ) + Nst) *
                      (Real.exp ((κU + b / M1) * Nst) * Real.exp ((M : ℝ) * (κU + b / M1))) *
                      ((1 + (g : ℝ)) * Real.exp (-δB) ^ g) := by ring
                  _ = _ := by rw [hexp]
    _ = 4 * Ce ^ 2 * Crho * Z * A0 * Real.exp ((A0 : ℝ) * (κU + b)) *
          ∑ g ∈ I.biUnion X.gaps, (1 + (g : ℝ)) * Real.exp (-δA) ^ g +
        4 * Ce ^ 2 * Crho * Z * ((M : ℝ) + Nst) * Real.exp (((M : ℝ) + Nst) * (κU + b / M1)) *
          ∑ g ∈ I.biUnion X.gaps, (1 + (g : ℝ)) * Real.exp (-δB) ^ g := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 4 * Ce ^ 2 * Crho * Z * A0 * Real.exp ((A0 : ℝ) * (κU + b)) * GA +
        4 * Ce ^ 2 * Crho * Z * ((M : ℝ) + Nst) * Real.exp (((M : ℝ) + Nst) * (κU + b / M1)) * GB :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_one_add_mul_pow_le _ (Real.exp_pos _).le hqA1) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_one_add_mul_pow_le _ (Real.exp_pos _).le hqB1) (by positivity))
    _ = (K1 + K2) * Z := by dsimp [K1, K2]; ring

/-! ### Range (c): moderated-gap per-level bound -/

private lemma range_c_level [Nonempty Ex] (d A0 M Nst M1 : ℕ) (Ce eps b Crho CJ C9 c1 c2 κU : ℝ)
    (hd : 2 ≤ d) (hA0 : 1 ≤ A0) (hCe : 0 ≤ Ce) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hεA : 2 * eps / A0 < min (c1 - b) c2) (hCrho : 0 ≤ Crho) (hCJ : 0 ≤ CJ) (hC9 : 0 ≤ C9)
    (hκU : 0 < κU) (hκc : κU ≤ (min (c1 - b) c2 - 2 * eps / A0) / 4)
    (μ ν : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ)
    (hμ : IsProb μ) (hν : IsLaw ν μ) (hZ : 0 ≤ Z) (hJ : X.JCard CJ) (hU6 : X.U6Diff d A0 Ce eps)
    (hRho : X.RhoCount I b Crho Z) (hN9 : X.N9pIface d A0 M Nst M1 I μ C9 c1 c2) (r : ℕ) :
    ∑ σ, ν σ * ∑ i : I, ∑ g ∈ X.gaps i,
        ind (X.midC A0 M Nst M1 i g r) * Real.exp (κU * g) * X.supE i g r σ ≤
      (Ce ^ 2 * CJ * C9 * (1 + 3 / ((min (c1 - b) c2 - 2 * eps / A0) / 4)) ^ 3 *
          (CJ * (1 / (1 - ((d : ℝ)⁻¹) ^ 2) + ((d : ℝ)⁻¹) ^ 2 / (1 - ((d : ℝ)⁻¹) ^ 2) ^ 2) * Crho + 1) + 1) *
        Real.exp (-((min (c1 - b) c2 - 2 * eps / A0) / 2) * r) * (Z + SCProb.kl ν μ) := by
  classical
  set mc := min (c1 - b) c2 - 2 * eps / A0
  have hmc : 0 < mc := by dsimp [mc]; linarith
  set γc := mc / 4
  have hγc : 0 < γc := by positivity
  set κc := mc / 2
  set qd : ℝ := ((d : ℝ)⁻¹) ^ 2
  have hqd0 : 0 ≤ qd := sq_nonneg _
  have hqd1 : qd < 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    dsimp [qd]; nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ d by linarith)]
  have h1qd : 0 < 1 - qd := by linarith
  set Kd := 1 / (1 - qd) + qd / (1 - qd) ^ 2
  have hKd : 0 ≤ Kd := by positivity
  set Cp3 := (1 + 3 / γc) ^ 3
  have hCp3 : 0 ≤ Cp3 := by positivity
  have hK0 : 0 ≤ SCProb.kl ν μ :=
    SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (by rw [hμ.2, hν.2.1])
  have hZK : 0 ≤ Z + SCProb.kl ν μ := add_nonneg hZ hK0
  have hA0R : (0 : ℝ) < A0 := by exact_mod_cast hA0
  have hA01 : (1 : ℝ) ≤ A0 := by exact_mod_cast hA0
  -- Pointwise bound at each `(i, g, σ)`
  have hpt : ∀ σ, ∑ i : I, ∑ g ∈ X.gaps i,
        ind (X.midC A0 M Nst M1 i g r) * Real.exp (κU * g) * X.supE i g r σ ≤
      Ce ^ 2 * CJ * (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) *
        ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
          ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by
    intro σ
    rw [← Finset.sum_coe_sort I, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    by_cases hm : X.midC A0 M Nst M1 i g r
    · rw [ind_true hm, one_mul, one_mul]
      have hsup := supE_le_cs_scaled X d A0 Ce eps hU6 i g hg r hm.1 hm.2.2.1 σ
      have hgA : (A0 : ℝ) * g ≤ r := by
        have : A0 * g ≤ r := le_trans (Nat.mul_le_mul_left A0 (by omega)) hm.1
        exact_mod_cast this
      have hgr : (g : ℝ) ≤ (r : ℝ) / A0 := (le_div_iff₀ hA0R).2 (by linarith)
      have h1gr : 1 + (g : ℝ) ≤ 1 + (r : ℝ) := by
        have : 1 + g ≤ r := le_trans (Nat.le_mul_of_pos_left _ hA0) hm.1
        have : (1 + (g : ℝ)) ≤ r := by exact_mod_cast this
        linarith
      have hJbd : ((X.J i g).card : ℝ) ≤ CJ * (1 + (r : ℝ)) :=
        (hJ i g hg).trans (mul_le_mul_of_nonneg_left h1gr hCJ)
      have hexp : Real.exp (κU * g) * Real.exp (2 * eps * g) ≤
          Real.exp (((κU + 2 * eps) / A0) * r) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : (κU + 2 * eps) * g ≤ (κU + 2 * eps) * ((r : ℝ) / A0) :=
          mul_le_mul_of_nonneg_left hgr (by linarith)
        linarith [show (κU + 2 * eps) * ((r : ℝ) / A0) = (κU + 2 * eps) / A0 * r by ring]
      have hS0 : 0 ≤ ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      calc Real.exp (κU * g) * X.supE i g r σ
          ≤ Real.exp (κU * g) * (Ce ^ 2 * Real.exp (2 * eps * g) * (X.J i g).card *
              ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le
        _ = Ce ^ 2 * (X.J i g).card * (Real.exp (κU * g) * Real.exp (2 * eps * g)) *
              ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by ring
        _ ≤ Ce ^ 2 * (CJ * (1 + (r : ℝ))) * Real.exp (((κU + 2 * eps) / A0) * r) *
              ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by gcongr
        _ = _ := by ring
    · rw [ind_false hm, zero_mul, zero_mul, zero_mul, mul_zero]
  -- Bound the deterministic `D(r)` sum in `N9pIface` via `JCard` + `RhoCount`
  have hD : ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
        ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 ≤ CJ * Kd * Crho * Real.exp (b * r) * Z := by
    have hrow : ∀ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
          ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 ≤
        ind (X.rho i ≤ r ∧ r < X.R i) * (CJ * Kd) := by
      intro i _
      have hinner : ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
            ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2 ≤
          ind (X.rho i ≤ r ∧ r < X.R i) * CJ * ∑ g ∈ X.gaps i, (1 + (g : ℝ)) * qd ^ g := by
        rw [mul_sum]
        refine sum_le_sum fun g hg => ?_
        have hpow : (((d : ℝ)⁻¹) ^ g) ^ 2 = qd ^ g := by dsimp [qd]; rw [← pow_mul, mul_comm, pow_mul]
        rw [sum_const, nsmul_eq_mul, hpow]
        by_cases hm : X.midC A0 M Nst M1 i g r
        · rw [ind_true hm, ind_true ⟨hm.2.2.2.2, hm.2.2.1⟩, one_mul, one_mul]
          have h1 := hJ i g hg
          calc ((X.J i g).card : ℝ) * qd ^ g ≤ (CJ * (1 + (g : ℝ))) * qd ^ g :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hqd0 g)
            _ = _ := by ring
        · rw [ind_false hm, zero_mul]
          exact mul_nonneg (mul_nonneg (ind_nonneg _) hCJ) (by positivity)
      refine hinner.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_one_add_mul_pow_le (X.gaps i) hqd0 hqd1) hCJ)
        (ind_nonneg _)
    calc ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
            ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g) ^ 2
        ≤ ∑ i ∈ I, ind (X.rho i ≤ r ∧ r < X.R i) * (CJ * Kd) := sum_le_sum hrow
      _ = ((I.filter (fun i => X.rho i ≤ r ∧ r < X.R i)).card : ℝ) * (CJ * Kd) := by
          rw [← sum_mul, sum_ind_eq_card]
      _ ≤ (Crho * Real.exp (b * r) * Z) * (CJ * Kd) :=
          mul_le_mul_of_nonneg_right (hRho r) (mul_nonneg hCJ hKd)
      _ = CJ * Kd * Crho * Real.exp (b * r) * Z := by ring
  -- Apply `N9pIface` and absorb `(1 + r)^3` into `exp(γc * r)`
  have hN9' := hN9 r ν hν
  have hpoly3 : (1 + (r : ℝ)) ^ 3 ≤ Cp3 * Real.exp (γc * r) :=
    poly_pow_le_exp hγc 3 (by norm_num) r
  have h1le3 : (1 + (r : ℝ)) ≤ (1 + (r : ℝ)) ^ 3 := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [sq_nonneg (r : ℝ)]
  have hκA0 : κU / A0 ≤ γc := le_trans (div_le_self hκU.le hA01) hκc
  have hrate1 : (κU + 2 * eps) / A0 - c1 + b ≤ -(κc + γc) := by
    have hmin : mc ≤ (c1 - b) - 2 * eps / A0 := by dsimp [mc]; linarith [min_le_left (c1 - b) c2]
    have hsplit : (κU + 2 * eps) / A0 = κU / A0 + 2 * eps / A0 := by ring
    dsimp [κc, γc] at hκA0 ⊢; linarith
  have hrate2 : (κU + 2 * eps) / A0 - c2 ≤ -(κc + γc) := by
    have hmin : mc ≤ c2 - 2 * eps / A0 := by dsimp [mc]; linarith [min_le_right (c1 - b) c2]
    have hsplit : (κU + 2 * eps) / A0 = κU / A0 + 2 * eps / A0 := by ring
    dsimp [κc, γc] at hκA0 ⊢; linarith
  have hE1 : (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) *
      Real.exp (-(c1 * r)) * Real.exp (b * r) ≤ Cp3 * Real.exp (-κc * r) := by
    have he1 : Real.exp (((κU + 2 * eps) / A0) * r) * Real.exp (-(c1 * r)) * Real.exp (b * r) =
        Real.exp (((κU + 2 * eps) / A0 - c1 + b) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (γc * r) * Real.exp (-(κc + γc) * r) = Real.exp (-κc * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc (1 + (r : ℝ)), mul_assoc (1 + (r : ℝ)), he1]
    calc (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0 - c1 + b) * r)
        ≤ (Cp3 * Real.exp (γc * r)) * Real.exp (-(κc + γc) * r) :=
          mul_le_mul (h1le3.trans hpoly3)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hrate1 (Nat.cast_nonneg r)))
            (Real.exp_pos _).le (by positivity)
      _ = Cp3 * Real.exp (-κc * r) := by rw [mul_assoc, he2]
  have hE2 : (1 + (r : ℝ)) ^ 3 * Real.exp (((κU + 2 * eps) / A0) * r) *
      Real.exp (-(c2 * r)) ≤ Cp3 * Real.exp (-κc * r) := by
    have he1 : Real.exp (((κU + 2 * eps) / A0) * r) * Real.exp (-(c2 * r)) =
        Real.exp (((κU + 2 * eps) / A0 - c2) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (γc * r) * Real.exp (-(κc + γc) * r) = Real.exp (-κc * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc ((1 + (r : ℝ)) ^ 3), he1]
    calc (1 + (r : ℝ)) ^ 3 * Real.exp (((κU + 2 * eps) / A0 - c2) * r)
        ≤ (Cp3 * Real.exp (γc * r)) * Real.exp (-(κc + γc) * r) :=
          mul_le_mul hpoly3
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hrate2 (Nat.cast_nonneg r)))
            (Real.exp_pos _).le (by positivity)
      _ = Cp3 * Real.exp (-κc * r) := by rw [mul_assoc, he2]
  calc ∑ σ, ν σ * ∑ i : I, ∑ g ∈ X.gaps i,
        ind (X.midC A0 M Nst M1 i g r) * Real.exp (κU * g) * X.supE i g r σ
      ≤ ∑ σ, ν σ * (Ce ^ 2 * CJ * (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) *
          ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
            ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν.1 σ)
    _ = Ce ^ 2 * CJ * (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) *
          ∑ σ, ν σ * ∑ i ∈ I, ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) *
            ∑ y ∈ X.J i g, (((d : ℝ)⁻¹) ^ g * X.dt y r σ) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ Ce ^ 2 * CJ * (1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) *
          (C9 * Real.exp (-(c1 * r)) * (CJ * Kd * Crho * Real.exp (b * r) * Z) +
           C9 * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c2 * r)) * SCProb.kl ν μ) := by
        refine mul_le_mul_of_nonneg_left (hN9'.trans (add_le_add ?_ le_rfl)) (by positivity)
        exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = Ce ^ 2 * CJ * C9 * (CJ * Kd * Crho) *
          ((1 + (r : ℝ)) * Real.exp (((κU + 2 * eps) / A0) * r) * Real.exp (-(c1 * r)) *
            Real.exp (b * r)) * Z +
        Ce ^ 2 * CJ * C9 *
          ((1 + (r : ℝ)) ^ 3 * Real.exp (((κU + 2 * eps) / A0) * r) * Real.exp (-(c2 * r))) *
          SCProb.kl ν μ := by ring
    _ ≤ Ce ^ 2 * CJ * C9 * (CJ * Kd * Crho) * (Cp3 * Real.exp (-κc * r)) * Z +
        Ce ^ 2 * CJ * C9 * (Cp3 * Real.exp (-κc * r)) * SCProb.kl ν μ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (by positivity)) hZ)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 (by positivity)) hK0)
    _ = Ce ^ 2 * CJ * C9 * Cp3 * Real.exp (-κc * r) * ((CJ * Kd * Crho) * Z + SCProb.kl ν μ) := by
        ring
    _ ≤ Ce ^ 2 * CJ * C9 * Cp3 * Real.exp (-κc * r) *
          ((CJ * Kd * Crho + 1) * (Z + SCProb.kl ν μ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ CJ * Kd * Crho by positivity) hK0]
    _ = (Ce ^ 2 * CJ * C9 * Cp3 * (CJ * Kd * Crho + 1)) *
          Real.exp (-κc * r) * (Z + SCProb.kl ν μ) := by ring
    _ ≤ (Ce ^ 2 * CJ * C9 * Cp3 * (CJ * Kd * Crho + 1) + 1) *
          Real.exp (-κc * r) * (Z + SCProb.kl ν μ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hZK

/-! ### Range (d): high-depth (`r ≥ N_g`) per-level bound -/

private lemma range_d_level [Nonempty Ex] [DecidableEq Y] (d A0 M Nst : ℕ)
    (Ce eps CJ C15 Cg κN κU : ℝ) (hd : 2 ≤ d) (hA0 : 1 ≤ A0) (hA0M : A0 ≤ M) (hCe : 0 ≤ Ce)
    (hκN : 0 < κN) (hCg : 0 ≤ Cg) (hMCg : 2 * Cg ≤ M * κN) (hCJ : 0 ≤ CJ) (hC15 : 0 ≤ C15)
    (hκU : 0 < κU) (hκd : κU ≤ 2 * Real.log d - 2 * eps)
    (μ ν : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ)
    (hμ : IsProb μ) (hν : IsLaw ν μ) (hZ : 0 ≤ Z) (hT : X.TUnit) (hJ : X.JCard CJ)
    (hU6 : X.U6Diff d A0 Ce eps) (hN15 : X.N15Iface M Nst I X.presU5 μ C15 Cg κN Z)
    (hG : X.GapsPos) (r : ℕ) :
    ∑ σ, ν σ * ∑ i : I, ∑ g ∈ X.gaps i,
        ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ ≤
      (2 * Ce ^ 2 * CJ * C15 * (1 + 2 / (κN / 4)) ^ 2 + 1) *
        Real.exp (-(κN / 4) * r) * (Z + SCProb.kl ν μ) := by
  classical
  have hM : 1 ≤ M := hA0.trans hA0M
  have hd1 : 1 ≤ d := by omega
  set κq := κN / 4
  have hκq : 0 < κq := by positivity
  set Cp2 := (1 + 2 / κq) ^ 2
  have hCp2 : 0 ≤ Cp2 := by positivity
  have hK0 : 0 ≤ SCProb.kl ν μ :=
    SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (by rw [hμ.2, hν.2.1])
  have hZK : 0 ≤ Z + SCProb.kl ν μ := add_nonneg hZ hK0
  set Gset := I.biUnion X.gaps
  -- Rewrite double sum over `(i : I, g ∈ gaps i)` as `(g ∈ Gset, i ∈ I)`
  have hreidx : ∑ σ, ν σ * ∑ i : I, ∑ g ∈ X.gaps i,
        ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ =
      ∑ g ∈ Gset, ind (Ng M Nst g ≤ r) * ∑ σ, ν σ * ∑ i ∈ I,
        ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ := by
    have hσ : ∀ σ, ∑ i : I, ∑ g ∈ X.gaps i,
          ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ =
        ∑ g ∈ Gset, ind (Ng M Nst g ≤ r) * ∑ i ∈ I,
          ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ := by
      intro σ
      have h1 : ∀ i : I, ∑ g ∈ X.gaps i,
            ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ =
          ∑ g ∈ Gset, ind (g ∈ X.gaps i) *
            (ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ) := by
        intro i
        have hsub : X.gaps i ⊆ Gset := subset_biUnion_of_mem X.gaps i.2
        have hfilt : Gset.filter (fun g => g ∈ X.gaps i) = X.gaps i := by
          ext g; simp only [mem_filter]; exact ⟨fun h => h.2, fun hg => ⟨hsub hg, hg⟩⟩
        nth_rw 1 [← hfilt]
        rw [sum_filter]
        refine sum_congr rfl fun g _ => ?_
        by_cases hg : g ∈ X.gaps i
        · rw [ind_true hg, if_pos hg, one_mul]
        · rw [ind_false hg, if_neg hg, zero_mul]
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_sum, ← Finset.sum_coe_sort I]
      refine sum_congr rfl fun i _ => ?_
      by_cases hg : g ∈ X.gaps i <;> by_cases hN : Ng M Nst g ≤ r <;>
        by_cases hR : r < X.R i <;> simp [ind, hg, hN, hR]
    simp_rw [hσ, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun σ _ => sum_congr rfl fun i _ => by ring
  rw [hreidx]
  -- Bound a single gap `g ∈ Gset` with `Ng M Nst g ≤ r`
  have hgap : ∀ g ∈ Gset, Ng M Nst g ≤ r →
      ∑ σ, ν σ * ∑ i ∈ I, ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ ≤
        2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ) := by
    intro g hgG hNr
    obtain ⟨i₀, _, hi₀⟩ := mem_biUnion.1 hgG
    have hg1 : 1 ≤ g := hG i₀ g hi₀
    have hA0r : A0 * (1 + g) ≤ r := by
      have : A0 * (1 + g) ≤ M * (1 + g) := Nat.mul_le_mul_right _ hA0M
      unfold Ng at hNr; omega
    have h1gr : 1 + (g : ℝ) ≤ 1 + (r : ℝ) := by
      have : 1 + g ≤ r := by
        have : 1 * (1 + g) ≤ M * (1 + g) := Nat.mul_le_mul_right _ hM
        unfold Ng at hNr; omega
      have : (1 + (g : ℝ)) ≤ r := by exact_mod_cast this
      linarith
    have hBm : Real.exp (κU * g) * Bm d Ce eps g ^ 2 ≤ Ce ^ 2 := by
      rw [Bm_sq_eq hd1]
      have h1 : Real.exp (κU * g) * (Ce ^ 2 * Real.exp ((2 * eps - 2 * Real.log d) * g)) =
          Ce ^ 2 * Real.exp ((κU + 2 * eps - 2 * Real.log d) * g) := by
        rw [show (κU + 2 * eps - 2 * Real.log d) * (g : ℝ) =
          κU * g + (2 * eps - 2 * Real.log d) * g by ring, Real.exp_add]; ring
      rw [h1]
      have hle : Real.exp ((κU + 2 * eps - 2 * Real.log d) * g) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg g))
      nlinarith [sq_nonneg Ce]
    have hpt : ∀ σ, ∑ i ∈ I, ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ ≤
        2 * Ce ^ 2 * CJ * (1 + (r : ℝ)) *
          ∑ i ∈ I, ∑ y ∈ X.presU5 i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
      intro σ
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hS0 : 0 ≤ ∑ y ∈ X.presU5 i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) :=
        sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (abs_nonneg _)
      by_cases hcond : g ∈ X.gaps i ∧ r < X.R i
      · rw [ind_true hcond, one_mul]
        have hsup := supE_le_cs_Ay X d A0 Ce eps hT hU6 i g hcond.1 r hA0r hcond.2 σ
        have hpres : X.presU5 i g = X.J i g := by unfold Sys.presU5; rw [if_pos hcond.1]
        rw [hpres]
        have hJbd : ((X.J i g).card : ℝ) ≤ CJ * (1 + (r : ℝ)) :=
          (hJ i g hcond.1).trans (mul_le_mul_of_nonneg_left h1gr hCJ)
        have hS0' : 0 ≤ ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := hpres ▸ hS0
        calc Real.exp (κU * g) * X.supE i g r σ
            ≤ Real.exp (κU * g) * (2 * Bm d Ce eps g ^ 2 * (X.J i g).card *
                ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|)) :=
              mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le
          _ = 2 * (Real.exp (κU * g) * Bm d Ce eps g ^ 2) * (X.J i g).card *
                ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by ring
          _ ≤ 2 * Ce ^ 2 * (CJ * (1 + (r : ℝ))) *
                ∑ y ∈ X.J i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by gcongr
          _ = _ := by ring
      · rw [ind_false hcond, zero_mul, zero_mul]
        exact mul_nonneg (by positivity) hS0
    have hCg_bd : Cg * g - κN * r ≤ -(κN / 2) * r := by
      have hMg : (M : ℝ) * g ≤ r := by
        have : M * g ≤ r := by
          have : M * g ≤ M * (1 + g) := Nat.mul_le_mul_left M (by omega)
          unfold Ng at hNr; omega
        exact_mod_cast this
      have h1 : 2 * Cg * g ≤ M * κN * g := mul_le_mul_of_nonneg_right hMCg (Nat.cast_nonneg g)
      nlinarith
    have hN := hN15 g r hg1 hNr ν hν
    calc ∑ σ, ν σ * ∑ i ∈ I, ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ
        ≤ ∑ σ, ν σ * (2 * Ce ^ 2 * CJ * (1 + (r : ℝ)) *
            ∑ i ∈ I, ∑ y ∈ X.presU5 i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|)) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν.1 σ)
      _ = 2 * Ce ^ 2 * CJ * (1 + (r : ℝ)) *
            ∑ σ, ν σ * ∑ i ∈ I, ∑ y ∈ X.presU5 i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
          rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
      _ ≤ 2 * Ce ^ 2 * CJ * (1 + (r : ℝ)) *
            (C15 * Real.exp (Cg * g) * Real.exp (-(κN * r)) * (Z + SCProb.kl ν μ)) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = 2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (Cg * g - κN * r) *
            (Z + SCProb.kl ν μ) := by
          rw [show Cg * (g : ℝ) - κN * r = Cg * g + -(κN * r) by ring, Real.exp_add]; ring
      _ ≤ 2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (-(κN / 2) * r) *
            (Z + SCProb.kl ν μ) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hCg_bd) (by positivity)) hZK
  -- Count active gaps `≤ r + 1` and absorb `(1 + r)^2`
  have hcount : ((Gset.filter (fun g => Ng M Nst g ≤ r)).card : ℝ) ≤ 1 + (r : ℝ) := by
    have hsub : Gset.filter (fun g => Ng M Nst g ≤ r) ⊆ range (r + 1) := by
      intro g hg
      have hNr := (mem_filter.1 hg).2
      rw [mem_range]
      have : 1 * (1 + g) ≤ M * (1 + g) := Nat.mul_le_mul_right _ hM
      unfold Ng at hNr; omega
    have h1 := card_le_card hsub
    rw [card_range] at h1
    have : ((Gset.filter (fun g => Ng M Nst g ≤ r)).card : ℝ) ≤ (r + 1 : ℕ) := Nat.cast_le.2 h1
    push_cast at this; linarith
  have hpoly2 : (1 + (r : ℝ)) ^ 2 ≤ Cp2 * Real.exp (κq * r) :=
    poly_pow_le_exp hκq 2 (by norm_num) r
  calc ∑ g ∈ Gset, ind (Ng M Nst g ≤ r) * ∑ σ, ν σ * ∑ i ∈ I,
          ind (g ∈ X.gaps i ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ
      ≤ ∑ g ∈ Gset, ind (Ng M Nst g ≤ r) *
          (2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (-(κN / 2) * r) *
            (Z + SCProb.kl ν μ)) := by
        refine sum_le_sum fun g hg => ?_
        by_cases hNr : Ng M Nst g ≤ r
        · rw [ind_true hNr, one_mul, one_mul]; exact hgap g hg hNr
        · rw [ind_false hNr, zero_mul, zero_mul]
    _ = ((Gset.filter (fun g => Ng M Nst g ≤ r)).card : ℝ) *
          (2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (-(κN / 2) * r) *
            (Z + SCProb.kl ν μ)) := by
        rw [← sum_mul, sum_ind_eq_card]
    _ ≤ (1 + (r : ℝ)) *
          (2 * Ce ^ 2 * CJ * C15 * (1 + (r : ℝ)) * Real.exp (-(κN / 2) * r) *
            (Z + SCProb.kl ν μ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 2 * Ce ^ 2 * CJ * C15 * ((1 + (r : ℝ)) ^ 2 * Real.exp (-(κN / 2) * r)) *
          (Z + SCProb.kl ν μ) := by ring
    _ ≤ 2 * Ce ^ 2 * CJ * C15 * ((Cp2 * Real.exp (κq * r)) * Real.exp (-(κN / 2) * r)) *
          (Z + SCProb.kl ν μ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpoly2 (Real.exp_pos _).le) (by positivity)) hZK
    _ = 2 * Ce ^ 2 * CJ * C15 * Cp2 * Real.exp (-κq * r) * (Z + SCProb.kl ν μ) := by
        have he : Real.exp (κq * r) * Real.exp (-(κN / 2) * r) = Real.exp (-κq * r) := by
          rw [← Real.exp_add]; dsimp [κq]; ring_nf
        calc _ = 2 * Ce ^ 2 * CJ * C15 * Cp2 *
              (Real.exp (κq * r) * Real.exp (-(κN / 2) * r)) * (Z + SCProb.kl ν μ) := by ring
          _ = _ := by rw [he]
    _ ≤ (2 * Ce ^ 2 * CJ * C15 * Cp2 + 1) * Real.exp (-κq * r) * (Z + SCProb.kl ν μ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hZK

end U5Dyn

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- **Node U5-DYN** (`stops.md:75–83`): verbatim type of frozen `SCStopsNodes.lean` `Sys.u5_dyn`. -/
theorem u5_dyn_proof (d A0 M Nst M1 : ℕ) (Ce eps b Crho CJ C9 c1 c2 C15 Cg κN : ℝ) (hd : 2 ≤ d)
    (hA0 : 1 ≤ A0) (hA0M : A0 ≤ M) (hM1 : 1 ≤ M1) (hCe : 0 ≤ Ce) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hbA : b * A0 + 2 * eps < 2 * Real.log d) (hbM : b * M / M1 + 2 * eps < 2 * Real.log d)
    (hbc : b < c1) (hc2 : 0 < c2) (hεA : 2 * eps / A0 < min (c1 - b) c2) (hκN : 0 < κN)
    (hCg : 0 ≤ Cg) (hMCg : 2 * Cg ≤ M * κN) (hCrho : 0 ≤ Crho) (hCJ : 0 ≤ CJ) (hC9 : 0 ≤ C9)
    (hC15 : 0 ≤ C15) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Ex] [Nonempty Ex] [DecidableEq Y]
        (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.TUnit → X.EllOK M Nst → X.JCard CJ →
        (∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g) →
        X.U6Diff d A0 Ce eps → X.RhoCount I b Crho Z → X.N9pIface d A0 M Nst M1 I μ C9 c1 c2 →
        X.N15Iface M Nst I X.presU5 μ C15 Cg κN Z → X.GapsPos →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤
          Real.exp (C * Z) := by
  set δA := (2 * Real.log d - b * A0 - 2 * eps) / 2
  set δB := (2 * Real.log d - b * M / M1 - 2 * eps) / 2
  set δd := 2 * Real.log d - 2 * eps
  set mc := min (c1 - b) c2 - 2 * eps / A0
  have hδA : 0 < δA := by dsimp [δA]; linarith
  have hδB : 0 < δB := by dsimp [δB]; linarith
  have hδd : 0 < δd := by
    have : 0 ≤ b * (A0 : ℝ) := mul_nonneg hb (Nat.cast_nonneg A0)
    dsimp [δd]; linarith
  have hmc : 0 < mc := by dsimp [mc]; linarith
  set κ0a := δA / ((A0 : ℝ) + 1)
  set κ0b := δB / ((M : ℝ) + 1)
  set κ₀ := min (min κ0a κ0b) (min (min (mc / 4) (κN / 8)) δd)
  have hκ₀ : 0 < κ₀ :=
    lt_min (lt_min (div_pos hδA (by positivity)) (div_pos hδB (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) hδd)
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  have hκA : κU ≤ κ0a := le_trans hκUle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hκB : κU ≤ κ0b := le_trans hκUle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hκc : κU ≤ mc / 4 :=
    le_trans hκUle (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hκN8 : κU ≤ κN / 8 :=
    le_trans hκUle (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hκd : κU ≤ δd := le_trans hκUle (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨Kdet, hKdet, hdetB⟩ := U5Dyn.det_bound d A0 M Nst M1 Ce eps b Crho κU hd hA0 hM1 hCe
    heps hb hbA hbM hCrho hκU hκA hκB
  set qd : ℝ := ((d : ℝ)⁻¹) ^ 2
  have hqd1 : qd < 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    dsimp [qd]; nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ d by linarith)]
  have h1qd : 0 < 1 - qd := by linarith
  set CXc := Ce ^ 2 * CJ * C9 * (1 + 3 / (mc / 4)) ^ 3 *
    (CJ * (1 / (1 - qd) + qd / (1 - qd) ^ 2) * Crho + 1) + 1
  set CXd := 2 * Ce ^ 2 * CJ * C15 * (1 + 2 / (κN / 4)) ^ 2 + 1
  set CX := CXc + CXd
  have hCX : 0 < CX := by
    have h1 : 0 < CXc := by dsimp [CXc]; positivity
    have h2 : 0 < CXd := by dsimp [CXd]; positivity
    linarith
  set κm := min (mc / 2) (κN / 4)
  have hκUκm : κU < κm := lt_min (by linarith) (by linarith)
  set c := (1 - Real.exp (-(κm - κU))) / CX
  have hc : 0 < c := by
    have h1 : Real.exp (-(κm - κU)) < 1 := by
      simpa [Real.exp_zero] using Real.exp_lt_exp.2 (show -(κm - κU) < 0 by linarith)
    exact div_pos (by linarith) hCX
  refine ⟨c, c * Kdet + 1, hc, by positivity, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ μ X I Z hμ hZ hT hEll hJ hstat hU6 hRho hN9 hN15 hG
  classical
  set Rmax := I.sup X.R + 1
  set Xrc : I → ℕ → Ω → ℝ := fun i r σ =>
    ∑ g ∈ X.gaps i, ind (X.midC A0 M Nst M1 i g r) * Real.exp (κU * g) * X.supE i g r σ
  set Xrd : I → ℕ → Ω → ℝ := fun i r σ =>
    ∑ g ∈ X.gaps i, ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ
  set Xr : I → ℕ → Ω → ℝ := fun i r σ => Xrc i r σ + Xrd i r σ
  -- Per-level bound for `bk_level_sum`
  have hlev : ∀ ν : Ω → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 → (∀ σ, μ σ = 0 → ν σ = 0) →
      ∀ r < Rmax, ∑ σ, ν σ * ∑ i, Xr i r σ ≤ CX * Real.exp (-κm * r) * (Z + SCProb.kl ν μ) := by
    intro ν hν0 hν1 hac r _
    have hlaw : IsLaw ν μ := ⟨hν0, hν1, hac⟩
    have hK0 : 0 ≤ SCProb.kl ν μ :=
      SCProb.kl_nonneg_of_le ν μ hν0 hμ.1 hac (by rw [hμ.2, hν1])
    have hZK : 0 ≤ Z + SCProb.kl ν μ := add_nonneg hZ hK0
    have hsplit : ∑ σ, ν σ * ∑ i, Xr i r σ =
        (∑ σ, ν σ * ∑ i, Xrc i r σ) + (∑ σ, ν σ * ∑ i, Xrd i r σ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_add, ← sum_add_distrib]
    rw [hsplit]
    have hc_bd := U5Dyn.range_c_level d A0 M Nst M1 Ce eps b Crho CJ C9 c1 c2 κU hd hA0 hCe heps
      hb hεA hCrho hCJ hC9 hκU hκc μ ν X I Z hμ hlaw hZ hJ hU6 hRho hN9 r
    have hd_bd := U5Dyn.range_d_level d A0 M Nst Ce eps CJ C15 Cg κN κU hd hA0 hA0M hCe hκN hCg
      hMCg hCJ hC15 hκU hκd μ ν X I Z hμ hlaw hZ hT hJ hU6 hN15 hG r
    have hec : Real.exp (-(mc / 2) * r) ≤ Real.exp (-κm * r) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg r))
    have hed : Real.exp (-(κN / 4) * r) ≤ Real.exp (-κm * r) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg r))
    have hCXc0 : 0 ≤ CXc := by dsimp [CXc]; positivity
    have hCXd0 : 0 ≤ CXd := by dsimp [CXd]; positivity
    have hc' : ∑ σ, ν σ * ∑ i, Xrc i r σ ≤ CXc * Real.exp (-κm * r) * (Z + SCProb.kl ν μ) :=
      hc_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hec hCXc0) hZK)
    have hd' : ∑ σ, ν σ * ∑ i, Xrd i r σ ≤ CXd * Real.exp (-κm * r) * (Z + SCProb.kl ν μ) :=
      hd_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed hCXd0) hZK)
    linarith
  -- Apply Lemma BK
  have hbk := Probe3LEVELS.bk_level_sum μ hμ.1 hμ.2 Xr Rmax hCX hκUκm hZ hlev
  have hpos : 0 < ∑ σ, μ σ * Real.exp (c * ∑ i, ∑ r ∈ range Rmax, Real.exp (κU * r) * Xr i r σ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hc'
      have hz : ∑ σ, μ σ = 0 := sum_eq_zero fun σ _ =>
        le_antisymm (le_of_not_gt fun h => hc' ⟨σ, h⟩) (hμ.1 σ)
      rw [hμ.2] at hz; norm_num at hz
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (single_le_sum (fun σ _ => mul_nonneg (hμ.1 σ) (Real.exp_pos _).le) (mem_univ σ))
  have hmidM : ∑ σ, μ σ * Real.exp (c * ∑ i, ∑ r ∈ range Rmax, Real.exp (κU * r) * Xr i r σ) ≤
      Real.exp Z := (Real.log_le_iff_le_exp hpos).1 hbk
  -- Identify `Tsq` sum as `detS + midS`
  set detS : Ω → ℝ := fun σ => ∑ i ∈ I, ∑ g ∈ X.gaps i,
    ∑ r ∈ (range (X.R i)).filter (U5Dyn.detCond X A0 M Nst M1 g i),
      Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ
  set midS : Ω → ℝ := fun σ => ∑ i : I, ∑ r ∈ range Rmax, Real.exp (κU * r) * Xr i r σ
  have hsplit_all : ∀ σ, ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ = detS σ + midS σ := by
    intro σ
    have hmid_eq : midS σ = ∑ i ∈ I, ∑ g ∈ X.gaps i,
        ∑ r ∈ (range (X.R i)).filter (fun r => ¬ U5Dyn.detCond X A0 M Nst M1 g i r),
          Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ := by
      dsimp [midS]
      rw [← Finset.sum_coe_sort I]
      refine sum_congr rfl fun i _ => ?_
      have hRi : X.R i ≤ Rmax := by
        have := le_sup (f := X.R) i.2; dsimp [Rmax]; omega
      have hrw : ∀ r ∈ range Rmax, Real.exp (κU * r) * Xr i r σ =
          ∑ g ∈ X.gaps i, ind (r < X.R i ∧ ¬ U5Dyn.detCond X A0 M Nst M1 g i r) *
            (Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ) := by
        intro r _
        dsimp [Xr, Xrc, Xrd]
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        have he : Real.exp (κU * ((g : ℝ) + r)) = Real.exp (κU * r) * Real.exp (κU * g) := by
          rw [← Real.exp_add]; ring_nf
        rw [he]
        have hind : ind (X.midC A0 M Nst M1 i g r) + ind (Ng M Nst g ≤ r ∧ r < X.R i) =
            ind (r < X.R i ∧ ¬ U5Dyn.detCond X A0 M Nst M1 g i r) := by
          unfold U5Dyn.detCond
          by_cases hR : r < X.R i
          · by_cases hN : Ng M Nst g ≤ r
            · have hnm : ¬ X.midC A0 M Nst M1 i g r := fun hm => absurd hm.2.1 (not_lt.2 hN)
              have hnd : ¬ (r < Ng M Nst g ∧ ¬ X.midC A0 M Nst M1 i g r) := fun h => not_lt.2 hN h.1
              rw [ind_false hnm, ind_true ⟨hN, hR⟩, ind_true ⟨hR, hnd⟩]; ring
            · have hlt : r < Ng M Nst g := not_le.1 hN
              by_cases hm : X.midC A0 M Nst M1 i g r
              · rw [ind_true hm, ind_false (fun h => hN h.1),
                  ind_true ⟨hR, fun h => h.2 hm⟩]; ring
              · rw [ind_false hm, ind_false (fun h => hN h.1),
                  ind_false (fun h => h.2 ⟨hlt, hm⟩)]; ring
          · have hnm : ¬ X.midC A0 M Nst M1 i g r := fun hm => hR hm.2.2.1
            rw [ind_false hnm, ind_false (fun h => hR h.2), ind_false (fun h => hR h.1)]; ring
        calc Real.exp (κU * r) * (ind (X.midC A0 M Nst M1 i g r) * Real.exp (κU * g) * X.supE i g r σ +
              ind (Ng M Nst g ≤ r ∧ r < X.R i) * Real.exp (κU * g) * X.supE i g r σ)
            = (ind (X.midC A0 M Nst M1 i g r) + ind (Ng M Nst g ≤ r ∧ r < X.R i)) *
                (Real.exp (κU * r) * Real.exp (κU * g) * X.supE i g r σ) := by ring
          _ = _ := by rw [hind]
      rw [sum_congr rfl hrw, sum_comm]
      refine sum_congr rfl fun g _ => ?_
      have heq : ∀ r ∈ range Rmax,
          ind (r < X.R i ∧ ¬ U5Dyn.detCond X A0 M Nst M1 g i r) *
            (Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ) =
          if r < X.R i ∧ ¬ U5Dyn.detCond X A0 M Nst M1 g i r then
            Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ else 0 := by
        intro r _; by_cases h : r < X.R i ∧ ¬ U5Dyn.detCond X A0 M Nst M1 g i r <;> simp [ind, h]
      rw [sum_congr rfl heq, ← sum_filter]
      congr 1; ext r; simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h.1 hRi, h⟩⟩
    rw [hmid_eq]
    dsimp [detS]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    unfold Sys.Tsq
    exact (sum_filter_add_sum_filter_not (range (X.R i)) (U5Dyn.detCond X A0 M Nst M1 g i)
      (fun r => Real.exp (κU * ((g : ℝ) + r)) * X.supE i g r σ)).symm
  -- Combine deterministic and BK bounds
  have hdetAll := hdetB X I Z hZ hEll hstat hRho
  calc ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ)
      ≤ ∑ σ, μ σ * (Real.exp (c * Kdet * Z) * Real.exp (c * midS σ)) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 σ)
        rw [hsplit_all σ, mul_add, Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left (hdetAll σ) hc.le
        linarith
    _ = Real.exp (c * Kdet * Z) * ∑ σ, μ σ * Real.exp (c * midS σ) := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ Real.exp (c * Kdet * Z) * Real.exp Z :=
        mul_le_mul_of_nonneg_left hmidM (Real.exp_pos _).le
    _ = Real.exp ((c * Kdet + 1) * Z) := by rw [← Real.exp_add]; ring_nf

end Sys

namespace N

/-- Alias for `Sys.u5_dyn_proof` in `CritFPTAS.SCStops.N` (matching sibling `SCStopsN_*` files). -/
theorem u5_dyn (d A0 M Nst M1 : ℕ) (Ce eps b Crho CJ C9 c1 c2 C15 Cg κN : ℝ) (hd : 2 ≤ d)
    (hA0 : 1 ≤ A0) (hA0M : A0 ≤ M) (hM1 : 1 ≤ M1) (hCe : 0 ≤ Ce) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hbA : b * A0 + 2 * eps < 2 * Real.log d) (hbM : b * M / M1 + 2 * eps < 2 * Real.log d)
    (hbc : b < c1) (hc2 : 0 < c2) (hεA : 2 * eps / A0 < min (c1 - b) c2) (hκN : 0 < κN)
    (hCg : 0 ≤ Cg) (hMCg : 2 * Cg ≤ M * κN) (hCrho : 0 ≤ Crho) (hCJ : 0 ≤ CJ) (hC9 : 0 ≤ C9)
    (hC15 : 0 ≤ C15) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Ex] [Nonempty Ex] [DecidableEq Y]
        (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K) (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.TUnit → X.EllOK M Nst → X.JCard CJ →
        (∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g) →
        X.U6Diff d A0 Ce eps → X.RhoCount I b Crho Z → X.N9pIface d A0 M Nst M1 I μ C9 c1 c2 →
        X.N15Iface M Nst I X.presU5 μ C15 Cg κN Z → X.GapsPos →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, ∑ g ∈ X.gaps i, X.Tsq κU i g σ) ≤
          Real.exp (C * Z) :=
  Sys.u5_dyn_proof d A0 M Nst M1 Ce eps b Crho CJ C9 c1 c2 C15 Cg κN hd hA0 hA0M hM1 hCe heps hb
    hbA hbM hbc hc2 hεA hκN hCg hMCg hCrho hCJ hC9 hC15

end N

end CritFPTAS.SCStops
