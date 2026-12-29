import CritFPTAS.SCStopsDefs
import CritFPTAS.Probe2A5Core

/-!
# SC-STOPS, shared helper lemmas and the two telescoping targets (sorry-free)

Obligation `scstops`; design log `reports/SCSTOPS-design.md` §5. One library module for the cluster
(LOCAL_WORKFLOW §4e item 4).

* caps: `S_le_R`, `rho_le_S`, `F_eq_of_rho_lt_S`, `ind_rho_le`;
* telescoping (G6 S2): `tele_sub`, `sum_Ico_tele`; targets **`u2`** ((U2), `stops.md:30–34`) and
  **`u4`** ((U4), `stops.md:51`);
* `lip_tele`: coordinatewise Lipschitz on a box gives the ℓ¹ difference bound (the telescoping step
  of (U1), (U6), `stops.md:17, 73`);
* `sum_finset_geom`, `wcs_exp`: weighted Cauchy–Schwarz in `r` (`stops.md:42` "with `2κ < κ₁`");
* `fam_weight_le`: span-discounted family count (`stops.md:96`; root `window_weight_sum` pattern);
* `exp_wsum_le`: Jensen with a slack mass at `0` (`stops.md:96` "Hölder … with weights proportional
  to the span discounts").

Reused: root `Probe3LEVELS.{ind, ind_*, tele_from, rhoCap, rhoCap_le, rhoCap_le_iff, geom_partial_le}`;
probe `Probe2A5.exp_mul_le_convex` (`Probe2A5Core`, sha256 `f7f7d0d6…`, outside the root); Mathlib
`sum_mul_sq_le_sq_mul_sq`, `ConvexOn.map_sum_le`, `convexOn_exp`, `Finset.sum_comp`,
`hasSum_coe_mul_geometric_of_norm_lt_one`, `sum_le_hasSum`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg ind_le_one ind_true ind_false tele_from rhoCap
  rhoCap_le rhoCap_le_iff geom_partial_le)

namespace CritFPTAS.SCStops

/-! ## 1. Telescoping (G6 S2) -/

/-- `A(x) − A(y) = Σ_{r<R}(1[x≤r] − 1[y≤r])(A(r) − A(r+1))` for `x, y ≤ R`. -/
theorem tele_sub (A : ℕ → ℝ) {x y R : ℕ} (hx : x ≤ R) (hy : y ≤ R) :
    A x - A y = ∑ r ∈ range R, (ind (x ≤ r) - ind (y ≤ r)) * (A r - A (r + 1)) := by
  have h1 := tele_from A hx
  have h2 := tele_from A hy
  have e : A x - A y = (A x - A R) - (A y - A R) := by ring
  rw [e, h1, h2, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

/-- `Σ_{N≤r<R} 1[x≤r](A(r) − A(r+1)) = A(x) − A(R)` for `N ≤ x ≤ R`. -/
theorem sum_Ico_tele (A : ℕ → ℝ) {N x R : ℕ} (hNx : N ≤ x) (hxR : x ≤ R) :
    ∑ r ∈ Ico N R, ind (x ≤ r) * (A r - A (r + 1)) = A x - A R := by
  rw [tele_from A hxR, ← sum_range_add_sum_Ico _ (hNx.trans hxR)]
  have h0 : ∑ r ∈ range N, ind (x ≤ r) * (A r - A (r + 1)) = 0 :=
    sum_eq_zero fun r hr => by
      rw [ind_false (by simp only [mem_range] at hr; omega)]; ring
  rw [h0, zero_add]

/-! ## 2. Caps -/

namespace Sys

variable {Ω ι Λ Y Ex P K : Type} (X : Sys Ω ι Λ Y Ex P K)

theorem S_le_R (i : ι) : X.S i ≤ X.R i := by
  unfold S
  exact ENat.toNat_le_of_le_natCast (min_le_left _ _)

private theorem min_ne_top (i : ι) : min (X.R i : ℕ∞) (X.H i) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _)

theorem rho_le_S (i : ι) : X.rho i ≤ X.S i := by
  unfold rho S rhoCap
  rw [← min_assoc]
  exact ENat.toNat_le_toNat (min_le_left _ _) (X.min_ne_top i)

theorem rho_le_R (i : ι) : X.rho i ≤ X.R i := (X.rho_le_S i).trans (X.S_le_R i)

/-- If `ρ_i < S_i` the cap `F_i` is attained: `F_i = ρ_i`. -/
theorem F_eq_of_rho_lt_S (i : ι) (h : X.rho i < X.S i) : X.F i = (X.rho i : ℕ∞) := by
  unfold rho S rhoCap at *
  rw [← min_assoc] at *
  set a := min (X.R i : ℕ∞) (X.H i) with ha
  have hatop : a ≠ ⊤ := X.min_ne_top i
  have hb : min a (X.F i) ≠ ⊤ := ne_top_of_le_ne_top hatop (min_le_left _ _)
  have hlt : min a (X.F i) < a := by
    by_contra hc
    have := ENat.toNat_le_toNat (not_lt.1 hc) hb
    omega
  have hF : X.F i < a := lt_of_not_ge fun h' => by
    rw [min_eq_left h'] at hlt; exact lt_irrefl _ hlt
  rw [min_eq_right hF.le, ENat.natCast_toNat (ne_top_of_lt hF)]

/-- `1[ρ_i ≤ r] = 1[H_i ≤ r] + 1[F_i ≤ r < H_i]` for `r < R_i` (the triangle inequality "through
`H_i`", `stops.md:42`). -/
theorem ind_rho_le (i : ι) {r : ℕ} (hr : r < X.R i) :
    ind (X.rho i ≤ r) = ind (X.H i ≤ (r : ℕ∞)) + ind (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i) := by
  have hρ := rhoCap_le_iff (X.H i) (X.F i) hr
  unfold rho
  by_cases hH : X.H i ≤ (r : ℕ∞)
  · rw [ind_true (hρ.2 (Or.inl hH)), ind_true hH, ind_false (fun h => (not_lt.2 hH) h.2)]; ring
  · by_cases hF : X.F i ≤ (r : ℕ∞)
    · rw [ind_true (hρ.2 (Or.inr hF)), ind_false hH, ind_true ⟨hF, not_le.1 hH⟩]; ring
    · rw [ind_false (fun h => by rcases hρ.1 h with h | h; exacts [hH h, hF h]), ind_false hH,
        ind_false (fun h => hF h.1)]; ring

/-! ## 3. Targets (U2), (U4) -/

/-- **Target (U2)** (`stops.md:30–34`: "This telescopes including absent labels"): with
`N_g ≤ S_i ⇒ N_g ≤ ℓ_{ig} ≤ R_i`, `A(ρ_i) = A° + C^lo + Σ_{N_g≤r<R_i} C^hi_r`. -/
theorem u2 (CB M Nst : ℕ) (Γ : Λ) (σ : Ω)
    (hℓ : X.NL CB M Nst Γ ≤ X.S (X.slot Γ) →
      X.NL CB M Nst Γ ≤ X.ell (X.slot Γ) (gOf CB (X.m Γ)) σ ∧
        X.ell (X.slot Γ) (gOf CB (X.m Γ)) σ ≤ X.R (X.slot Γ)) :
    X.A Γ (X.rho (X.slot Γ)) σ = X.Aref CB M Nst Γ σ + X.Clo CB M Nst Γ σ +
      ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)), X.Chi CB M Nst Γ r σ := by
  set i := X.slot Γ
  set N := X.NL CB M Nst Γ
  by_cases hρ : X.rho i < N
  · have h0 : ∑ r ∈ Ico N (X.R i), X.Chi CB M Nst Γ r σ = 0 :=
      sum_eq_zero fun r _ => by
        unfold Chi; rw [ind_false (not_le.2 hρ)]; ring
    rw [h0]; unfold Clo; rw [ind_true hρ]; ring
  · have hNρ : N ≤ X.rho i := not_lt.1 hρ
    have hNS : N ≤ X.S i := hNρ.trans (X.rho_le_S i)
    obtain ⟨hNℓ, hℓR⟩ := hℓ hNS
    have hAref : X.Aref CB M Nst Γ σ = X.A Γ (X.ell i (gOf CB (X.m Γ)) σ) σ := by
      unfold Aref; rw [if_neg (not_lt.2 hNS)]
    have hClo : X.Clo CB M Nst Γ σ = 0 := by unfold Clo; rw [ind_false hρ]; ring
    have hsum : ∑ r ∈ Ico N (X.R i), X.Chi CB M Nst Γ r σ =
        ∑ r ∈ Ico N (X.R i), ind (X.rho i ≤ r) * (X.A Γ r σ - X.A Γ (r + 1) σ) -
        ∑ r ∈ Ico N (X.R i), ind (X.ell i (gOf CB (X.m Γ)) σ ≤ r) *
          (X.A Γ r σ - X.A Γ (r + 1) σ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun r _ => ?_
      unfold Chi gate; rw [ind_true hNρ]; ring
    rw [hsum, sum_Ico_tele (fun r => X.A Γ r σ) hNρ (X.rho_le_R i),
      sum_Ico_tele (fun r => X.A Γ r σ) hNℓ hℓR, hAref, hClo]
    ring

/-- **Target (U2)** from `EllOK` (the interface form of `ℓ ∈ [min(N_g,R_i), R_i]`). -/
theorem u2_of_ellOK (CB M Nst : ℕ) (hE : X.EllOK M Nst) (Γ : Λ) (σ : Ω) :
    X.A Γ (X.rho (X.slot Γ)) σ = X.Aref CB M Nst Γ σ + X.Clo CB M Nst Γ σ +
      ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)), X.Chi CB M Nst Γ r σ := by
  refine X.u2 CB M Nst Γ σ fun hNS => ?_
  obtain ⟨h1, h2⟩ := hE (X.slot Γ) (gOf CB (X.m Γ)) σ
  have hNR : X.NL CB M Nst Γ ≤ X.R (X.slot Γ) := hNS.trans (X.S_le_R _)
  refine ⟨?_, h2⟩
  have : min (Ng M Nst (gOf CB (X.m Γ))) (X.R (X.slot Γ)) = X.NL CB M Nst Γ :=
    min_eq_left hNR
  rw [← this]; exact h1

/-- **Target (U4)** (`stops.md:51`: "Use `R_i` as the default even if `R_i < N_g`"):
`U_{ig}(ρ_i) = B_{ig} + Σ_{r<R_i} E_{ig,r}` whenever `ℓ_{ig} ≤ R_i`. -/
theorem u4 (i : ι) (g : ℕ) (σ : Ω) (e : Ex) (hℓ : X.ell i g σ ≤ X.R i) :
    X.U i g (X.rho i) σ e = X.Bsucc i g σ e + ∑ r ∈ range (X.R i), X.Esucc i g r σ e := by
  have h := tele_sub (fun r => X.U i g r σ e) (X.rho_le_R i) hℓ
  unfold Bsucc Esucc gate
  linarith [h]

end Sys

/-! ## 4. Coordinatewise Lipschitz telescoping (the step of (U1), (U6)) -/

/-- **LIP-TELE** (`stops.md:17` "telescope …, differentiating the probabilities entering just one
block at a time"; `stops.md:73`): if `Φ` reads only `s` and is `B`-Lipschitz in each input on the box
`[lo, hi]^s`, then `|Φ x − Φ x′| ≤ B Σ_{y∈s} |x_y − x′_y|` for `x, x′` in the box. -/
theorem lip_tele {Y : Type} [DecidableEq Y] (Φ : (Y → ℝ) → ℝ) (s : Finset Y) (lo hi B : ℝ)
    (hloc : ∀ x x' : Y → ℝ, (∀ y ∈ s, x y = x' y) → Φ x = Φ x')
    (hlip : ∀ (x : Y → ℝ) (y : Y) (a b : ℝ), (∀ z ∈ s, lo ≤ x z ∧ x z ≤ hi) →
      lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi →
      |Φ (Function.update x y a) - Φ (Function.update x y b)| ≤ B * |a - b|)
    (x x' : Y → ℝ) (hx : ∀ z ∈ s, lo ≤ x z ∧ x z ≤ hi) (hx' : ∀ z ∈ s, lo ≤ x' z ∧ x' z ≤ hi) :
    |Φ x - Φ x'| ≤ B * ∑ y ∈ s, |x y - x' y| := by
  classical
  let mix : Finset Y → Y → ℝ := fun t y => if y ∈ t then x' y else x y
  have hbox : ∀ t, ∀ z ∈ s, lo ≤ mix t z ∧ mix t z ≤ hi := by
    intro t z hz
    simp only [mix]; split_ifs
    · exact hx' z hz
    · exact hx z hz
  have key : ∀ t ⊆ s, |Φ x - Φ (mix t)| ≤ B * ∑ y ∈ t, |x y - x' y| := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      have : mix ∅ = x := by funext y; simp [mix]
      rw [this, sub_self, abs_zero, sum_empty, mul_zero]
    | insert a t ha ih =>
      intro hsub
      have hat : a ∈ s := hsub (mem_insert_self a t)
      have ht : t ⊆ s := fun z hz => hsub (mem_insert_of_mem hz)
      have e1 : mix (insert a t) = Function.update (mix t) a (x' a) := by
        funext y
        by_cases hy : y = a
        · subst hy; simp [mix]
        · simp [mix, mem_insert, hy]
      have e2 : mix t = Function.update (mix t) a (x a) := by
        funext y
        by_cases hy : y = a
        · subst hy; simp [mix, ha]
        · simp [Function.update_of_ne hy]
      have hstep : |Φ (mix t) - Φ (mix (insert a t))| ≤ B * |x a - x' a| := by
        have h := hlip (mix t) a (x a) (x' a) (hbox t) (hx a hat).1 (hx a hat).2 (hx' a hat).1
          (hx' a hat).2
        rw [← e2] at h
        rw [e1]; exact h
      rw [sum_insert ha]
      calc |Φ x - Φ (mix (insert a t))|
          ≤ |Φ x - Φ (mix t)| + |Φ (mix t) - Φ (mix (insert a t))| := abs_sub_le _ _ _
        _ ≤ B * ∑ y ∈ t, |x y - x' y| + B * |x a - x' a| := add_le_add (ih ht) hstep
        _ = B * (|x a - x' a| + ∑ y ∈ t, |x y - x' y|) := by ring
  have hs : Φ (mix s) = Φ x' := hloc _ _ fun y hy => by simp [mix, hy]
  have := key s le_rfl
  rwa [hs] at this

/-! ## 5. Geometric sums, weighted Cauchy–Schwarz -/

/-- `Σ_{r∈s} q^r ≤ 1/(1−q)` for any finite `s ⊆ ℕ`, `0 ≤ q < 1`. -/
theorem sum_finset_geom (s : Finset ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ r ∈ s, q ^ r ≤ 1 / (1 - q) := by
  have hsub : s ⊆ range (s.sup id + 1) := fun r hr =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hr))
  calc ∑ r ∈ s, q ^ r ≤ ∑ r ∈ range (s.sup id + 1), q ^ r :=
        sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => pow_nonneg hq0 r
    _ ≤ 1 / (1 - q) := geom_partial_le hq0 hq1 _

theorem cKap_nonneg (κ κ₁ : ℝ) : 0 ≤ cKap κ κ₁ := Real.sqrt_nonneg _

/-- **Weighted Cauchy–Schwarz in `r`** (`stops.md:42` "by weighted Cauchy–Schwarz with `2κ < κ₁`"):
`Σ_{r∈s} e^{κr} f_r ≤ (1 − e^{-(κ₁−2κ)})^{-1/2} (Σ_{r∈s} e^{κ₁r} f_r²)^{1/2}` for `f ≥ 0`. -/
theorem wcs_exp (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) {κ κ₁ : ℝ} (h : 2 * κ < κ₁) :
    ∑ r ∈ s, Real.exp (κ * r) * f r ≤
      cKap κ κ₁ * Real.sqrt (∑ r ∈ s, Real.exp (κ₁ * r) * f r ^ 2) := by
  set q := Real.exp (-(κ₁ - 2 * κ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-(κ₁ - 2 * κ)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun r => Real.exp ((κ - κ₁ / 2) * r))
    (fun r => Real.exp (κ₁ * r / 2) * f r)
  have e1 : ∀ r : ℕ, Real.exp ((κ - κ₁ / 2) * r) * (Real.exp (κ₁ * r / 2) * f r) =
      Real.exp (κ * r) * f r := by
    intro r; rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have e2 : ∀ r : ℕ, Real.exp ((κ - κ₁ / 2) * r) ^ 2 = q ^ r := by
    intro r; rw [sq, ← Real.exp_add, hq, ← Real.exp_nat_mul]; ring_nf
  have e3 : ∀ r : ℕ, (Real.exp (κ₁ * r / 2) * f r) ^ 2 = Real.exp (κ₁ * r) * f r ^ 2 := by
    intro r; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  simp only [e1, e2, e3] at hcs
  have hL0 : 0 ≤ ∑ r ∈ s, Real.exp (κ * r) * f r :=
    sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (hf r)
  have hT0 : 0 ≤ ∑ r ∈ s, Real.exp (κ₁ * r) * f r ^ 2 :=
    sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hg := sum_finset_geom s hq0.le hq1
  have h2 : (∑ r ∈ s, Real.exp (κ * r) * f r) ^ 2 ≤
      (1 / (1 - q)) * ∑ r ∈ s, Real.exp (κ₁ * r) * f r ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hg hT0)
  have h1q : 0 ≤ 1 / (1 - q) := by have : 0 < 1 - q := by linarith
                                   positivity
  calc ∑ r ∈ s, Real.exp (κ * r) * f r
      = Real.sqrt ((∑ r ∈ s, Real.exp (κ * r) * f r) ^ 2) := (Real.sqrt_sq hL0).symm
    _ ≤ Real.sqrt ((1 / (1 - q)) * ∑ r ∈ s, Real.exp (κ₁ * r) * f r ^ 2) := Real.sqrt_le_sqrt h2
    _ = cKap κ κ₁ * Real.sqrt (∑ r ∈ s, Real.exp (κ₁ * r) * f r ^ 2) := by
        rw [Real.sqrt_mul h1q]; rfl

/-! ## 6. Span-discounted families and Jensen with slack -/

/-- The family weight bound `q/(1−q)² + c₀/(1−q)`, `q = e^{-δ′}`. -/
def WtB (δ' : ℝ) (c0 : ℕ) : ℝ :=
  Real.exp (-δ') / (1 - Real.exp (-δ')) ^ 2 + c0 / (1 - Real.exp (-δ'))

theorem WtB_nonneg {δ' : ℝ} (hδ : 0 < δ') (c0 : ℕ) : 0 ≤ WtB δ' c0 := by
  have hq1 : Real.exp (-δ') < 1 := by
    have : Real.exp (-δ') < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  have : 0 < 1 - Real.exp (-δ') := by linarith
  unfold WtB; have := Real.exp_pos (-δ'); positivity

/-- **Span-discounted family count** (`stops.md:96`; the pattern of root `window_weight_sum`): with
at most `h + c₀` families of span `h`, `Σ_k e^{-δ′h_k} ≤ WtB δ′ c₀`. -/
theorem fam_weight_le {K : Type} [Fintype K] (h : K → ℕ) (c0 : ℕ)
    (hc : ∀ n : ℕ, (univ.filter (fun k => h k = n)).card ≤ n + c0) {δ' : ℝ} (hδ : 0 < δ') :
    ∑ k, Real.exp (-(δ' * h k)) ≤ WtB δ' c0 := by
  classical
  set q := Real.exp (-δ') with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have : Real.exp (-δ') < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  have hqn : ∀ n : ℕ, Real.exp (-(δ' * n)) = q ^ n := by
    intro n; rw [hq, ← Real.exp_nat_mul]; ring_nf
  have e1 : ∑ k, Real.exp (-(δ' * h k)) = ∑ n ∈ univ.image h,
      ((univ.filter (fun k => h k = n)).card : ℝ) * q ^ n := by
    rw [Finset.sum_comp (fun n : ℕ => Real.exp (-(δ' * n))) h]
    refine sum_congr rfl fun n _ => ?_
    rw [nsmul_eq_mul, hqn]
  rw [e1]
  set Nm := (univ.image h).sup id + 1
  have hsub : univ.image h ⊆ range Nm := fun n hn =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hn))
  calc ∑ n ∈ univ.image h, ((univ.filter (fun k => h k = n)).card : ℝ) * q ^ n
      ≤ ∑ n ∈ univ.image h, ((n : ℝ) + c0) * q ^ n :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hc n)
          (pow_nonneg hq0.le n)
    _ ≤ ∑ n ∈ range Nm, ((n : ℝ) + c0) * q ^ n :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    _ = ∑ n ∈ range Nm, (n : ℝ) * q ^ n + c0 * ∑ n ∈ range Nm, q ^ n := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
    _ ≤ q / (1 - q) ^ 2 + c0 * (1 / (1 - q)) := by
        have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
        have hs1 : ∑ n ∈ range Nm, (n : ℝ) * q ^ n ≤ q / (1 - q) ^ 2 :=
          sum_le_hasSum (range Nm) (fun n _ => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0.le n))
            (hasSum_coe_mul_geometric_of_norm_lt_one hnorm)
        have hs2 := geom_partial_le hq0.le hq1 Nm
        have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg c0
        nlinarith
    _ = WtB δ' c0 := by unfold WtB; rw [← hq]; ring

/-- **Jensen with a slack mass at `0`**: for `θ ≥ 0`, `Σθ ≤ 1`,
`exp(Σ θ_k x_k) ≤ Σ θ_k e^{x_k} + (1 − Σθ)`. -/
theorem exp_wsum_le {K : Type} (s : Finset K) (θ x : K → ℝ) (hθ : ∀ k ∈ s, 0 ≤ θ k)
    (hθ1 : ∑ k ∈ s, θ k ≤ 1) :
    Real.exp (∑ k ∈ s, θ k * x k) ≤ ∑ k ∈ s, θ k * Real.exp (x k) + (1 - ∑ k ∈ s, θ k) := by
  set Θ := ∑ k ∈ s, θ k with hΘ
  have hΘ0 : 0 ≤ Θ := sum_nonneg hθ
  rcases hΘ0.eq_or_lt with h0 | hpos
  · have hz : ∀ k ∈ s, θ k = 0 := (sum_eq_zero_iff_of_nonneg hθ).1 h0.symm
    have e1 : ∑ k ∈ s, θ k * x k = 0 := sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
    have e2 : ∑ k ∈ s, θ k * Real.exp (x k) = 0 := sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
    rw [e1, e2, Real.exp_zero, ← h0]; norm_num
  · have hw : ∀ k ∈ s, 0 ≤ θ k / Θ := fun k hk => div_nonneg (hθ k hk) hΘ0
    have hw1 : ∑ k ∈ s, θ k / Θ = 1 := by rw [← sum_div, div_self hpos.ne']
    have hJ := (convexOn_exp).map_sum_le (t := s) (w := fun k => θ k / Θ) (p := x) hw hw1
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have e : ∑ k ∈ s, θ k * x k = Θ * ∑ k ∈ s, θ k / Θ * x k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp
    rw [e]
    have hc := Probe2A5.exp_mul_le_convex hΘ0 hθ1 (∑ k ∈ s, θ k / Θ * x k)
    have e2 : Θ * ∑ k ∈ s, θ k / Θ * Real.exp (x k) = ∑ k ∈ s, θ k * Real.exp (x k) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp
    calc Real.exp (Θ * ∑ k ∈ s, θ k / Θ * x k)
        ≤ Θ * Real.exp (∑ k ∈ s, θ k / Θ * x k) + (1 - Θ) := hc
      _ ≤ Θ * ∑ k ∈ s, θ k / Θ * Real.exp (x k) + (1 - Θ) := by
          gcongr
      _ = ∑ k ∈ s, θ k * Real.exp (x k) + (1 - Θ) := by rw [e2]

end CritFPTAS.SCStops
