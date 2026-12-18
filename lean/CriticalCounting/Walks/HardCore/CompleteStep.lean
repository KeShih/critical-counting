import CriticalCounting.Walks.HardCore.CompleteLevel

/-!
# Walks/HardCore/CompleteStep: one level of "Why a small trial succeeds"

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Applying (3.9) with the reference predictions yields `‖p⁰_t − F(q⁰)‖_{2,ν_t} = O_Δ(J²τ)`.
> The fitted-value map in (3.4) is linear and nonexpanding in empirical `L²`. ... With
> `a_t = ‖Ŷ_t − p⁰_t‖_{2,µ_t}` and `q` the fitted pulls we get
>   `a_t ≤ ‖r_t − p⁰_t‖_{2,ν_t} + 2τ ≤ ((1/d)∑_i ‖q_i − q_i⁰‖²_{2,ν_t})^{1/2} + O_Δ(J²τ)
>        ≤ a_{t+1} + O_Δ(J²τ)`.
> Here we used (3.5) at both ends, nonexpansion of `F` in the middle and (3.3) at the end. Thus
> (3.12) applies to the fitted predictions with `b = O_Δ((H+1)J²τ)`.
> There are `O_Δ(J)` auxiliary functions, each with reference penalty at most `τ²` in (3.10).
> Comparison with these references gives `σ = O_Δ((H+1)J³τ)`.
>
> **Two shortcuts.** If no prefix law was changed in constructing `ν_t`, then `ν_t = µ_t`. In that
> case one may replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`. ... The left side is at most
> `a_t + a_{t+1} + 4τ` by nonexpansion.

## Formalization (one directed query, one level `t`)

* `TrialParams d m h l τ ζ b₀ A Al R`: the trial's global conditions (`OrderOK m τ`, `τ ≤ 1/2`,
  `b₀ ∈ [√λ − τ, √λ]`, `h ≤ l`, `2 ≤ Al`, `A ≤ Al`, `2^h τ ≤ A`, `2^l τ ≤ Al`, `(1 + Al)² ≤ R`,
  `R √ζ ≤ τ`).  With the paper's choices `A = A_h`, `Al = A_l`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`.
* `RefAt`: the references at level `t` — `p⁰_t`, `p⁰_{t+1}` of order `≤ h`, coefficient sum
  `≤ 2^h τ`, true error `≤ τ`; auxiliary references `c⁰` of order `≤ l`, block coefficient sums
  `≤ 2^l τ`, true errors `≤ τ/(1 + A)` (for every `j ≤ J`; zero outside the blocks).
* `FitAt`: the sample and the fit at level `t` — `ν ≥ 0`, `ν(1) ≤ 1`, `MomentMatch` at order `l`
  with tolerance `ζ`, rounded responses `|r − F(q)| ≤ τ` on the sample, `c` an **exact ridge
  minimiser** of (3.4) of order `≤ h`; both predictions have coefficient sum `≤ A`.
* `ref_resE_nu_le`: the reference residuals are `≤ K0 d · τ` in `ν_t` (`K0 d = 19 + 2e²√d`).
* `level_step` (**`a_t ≤ a_{t+1} + O_Δ(J²τ)`**, explicit): `a_t ≤ a_{t+1} + Kstep d · J² · τ`.
* `level_sigma_le` (**the bound on `σ`**): for every `σ ≥ 0` not exceeding the minimum of (3.10)
  (i.e. `σ² ≤ checkObj c'` for all auxiliaries `c'` of order `≤ l`), if `a_t, a_{t+1} ≤ a` then
  `σ ≤ √((d+1)J) · (20 τ + 2e² √d (a + τ))`.
* `level_exact_le` (**exact-sample shortcut**): if `ν_t = µ_t` then
  `‖Ŷ_t − r_t‖_{ν_t} + τ ≤ a_t + a_{t+1} + 4τ`.

## Deviations

* The fitted predictions at depth `t + 1` enter only through their coefficient vector `cn`
  (order `≤ h`, sum `≤ A`); `a_{t+1}` is measured against the reference `p⁰_{t+1}`.
* All `O_Δ` constants are explicit: `Mr = 2e²` (bound of the true intermediates on the box),
  `K0 d = 19 + Mr √d`, `Kstep d = 4 + 2(d+1) + 10(d+1) K0 d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-- The bound `2e²` of the true intermediates on the box. -/
def Mr : ℝ := 2 * exp 2

/-- `K0 d = 19 + Mr √d`: the reference residuals are `≤ K0 d · τ`. -/
def K0 (d : ℕ) : ℝ := 19 + Mr * √(d : ℝ)

/-- The constant of the error recursion `a_t ≤ a_{t+1} + Kstep d · J² τ`. -/
def Kstep (d : ℕ) : ℝ := 4 + 2 * (d + 1) + 10 * (d + 1) * K0 d

lemma Mr_nonneg : 0 ≤ Mr := by unfold Mr; positivity
lemma K0_nonneg (d : ℕ) : 0 ≤ K0 d := by unfold K0; have := Mr_nonneg; positivity
lemma Kstep_nonneg (d : ℕ) : 0 ≤ Kstep d := by unfold Kstep; have := K0_nonneg d; positivity

/-- The global conditions of a trial. -/
structure TrialParams (d m h l : ℕ) (τ ζ b₀ A Al R : ℝ) : Prop where
  orderOK : OrderOK m τ
  tau_le : τ ≤ 1 / 2
  b0_nonneg : 0 ≤ b₀
  b0_le : b₀ ≤ √(lamC d)
  b0_close : √(lamC d) - b₀ ≤ τ
  h_le_l : h ≤ l
  two_le_Al : 2 ≤ Al
  A_le_Al : A ≤ Al
  refh : 2 ^ h * τ ≤ A
  refl : 2 ^ l * τ ≤ Al
  R_ge : (1 + Al) ^ 2 ≤ R
  R_zeta : R * √ζ ≤ τ

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The references at level `t`. -/
structure RefAt (m h l : ℕ) (τ b₀ A : ℝ) (t : ℕ) (α0 : Pat V d t → ℝ)
    (α1 : Pat V d (t + 1) → ℝ) (c0 : AuxCoef V d t) : Prop where
  o0 : OrderLE h α0
  l0 : l1 α0 ≤ 2 ^ h * τ
  e0 : l2 (Hist.mu P s t) (fun w => linCyl P s α0 w - Hist.Y P s t w) ≤ τ
  o1 : OrderLE h α1
  l1' : l1 α1 ≤ 2 ^ h * τ
  e1 : l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s α1 w - Hist.Y P s (t + 1) w) ≤ τ
  oc : ∀ i j, OrderLE l (c0 i j)
  lc : ∀ i j, IsBlock (2 * m + 1) i j → l1 (c0 i j) ≤ 2 ^ l * τ
  ec : ∀ i j, j ≤ 2 * m + 1 → l2 (Hist.mu P s t) (auxErr P s (2 * m + 1) m b₀ c0 i j) ≤ τ / (1 + A)

/-- The sample and the exact ridge fit at level `t`. -/
structure FitAt (h l : ℕ) (τ ζ A : ℝ) (t : ℕ) (ν r : Word d t → ℝ) (c : Pat V d t → ℝ)
    (cn : Pat V d (t + 1) → ℝ) : Prop where
  nu_nonneg : ∀ w, 0 ≤ ν w
  nu_mass : ∑ w, ν w ≤ 1
  moments : MomentMatch P s t l (Hist.mu P s t) ν ζ
  resp : ∀ w, ν w ≠ 0 → |r w - angF (lamC d) (fun i => Hist.pull P s i (linCyl P s cn) w)| ≤ τ
  ridge : IsRidgeMin P s h ν r c
  cl : l1 c ≤ A
  cno : OrderLE h cn
  cnl : l1 cn ≤ A

/-! ### Helpers -/

lemma abs_pull_le {t : ℕ} {g : Word d (t + 1) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ w, |g w| ≤ K)
    (i : Fin d) (w : Word d t) : |Hist.pull P s i g w| ≤ K := by
  unfold Hist.pull; split_ifs
  · exact hg _
  · simpa using hK

lemma abs_xVec_linCyl_le {t : ℕ} {α : Pat V d t → ℝ} {β : Pat V d (t + 1) → ℝ} {A : ℝ}
    (hα : l1 α ≤ A) (hβ : l1 β ≤ A) (i : Fin (d + 1)) (w : Word d t) :
    |xVec P s (linCyl P s α) (linCyl P s β) i w| ≤ A := by
  unfold xVec
  split_ifs
  · exact abs_pull_le P s ((l1_nonneg β).trans hβ)
      (fun v => (abs_linCyl_le P s β v).trans hβ) _ w
  · exact (abs_linCyl_le P s α w).trans hα

/-- The error of `x̂ = (pulls of pn, p)` against the true `x = (y, Y_t)`. -/
lemma l2_xVec_sub_le (hd : 0 < d) {t : ℕ} {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ}
    {e : ℝ} (hp : l2 (Hist.mu P s t) (fun w => p w - Hist.Y P s t w) ≤ e)
    (hpn : l2 (Hist.mu P s (t + 1)) (fun w => pn w - Hist.Y P s (t + 1) w) ≤ e)
    (i : Fin (d + 1)) :
    l2 (Hist.mu P s t) (fun w => xVec P s p pn i w - Xt P s t i w) ≤ √(d : ℝ) * e := by
  have hd1 : (1 : ℝ) ≤ √(d : ℝ) := by
    rw [one_le_sqrt]; exact_mod_cast hd
  have he : 0 ≤ e := (l2_nonneg _ _).trans hp
  unfold Xt xVec
  by_cases hi : (i : ℕ) < d
  · simp only [hi, dif_pos]
    have e1 : (fun w => Hist.pull P s ⟨i, hi⟩ pn w - Hist.pull P s ⟨i, hi⟩ (Hist.Y P s (t + 1)) w)
        = Hist.pull P s ⟨i, hi⟩ (fun w => pn w - Hist.Y P s (t + 1) w) := by
      funext w; rw [Hist.pull_sub]
    rw [e1]
    exact (l2_pull_le P s hd _ _).trans (mul_le_mul_of_nonneg_left hpn (sqrt_nonneg _))
  · simp only [hi, dif_neg, not_false_eq_true]
    nlinarith

/-- (3.2) in an arbitrary weight: `‖F(a) − F(b)‖_ω ≤ √((∑_i ‖a_i − b_i‖²_ω)/d)`. -/
lemma l2_angF_sub_le (hd : 2 ≤ d) {Ω : Type*} [Fintype Ω] {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o)
    (a b : Fin d → Ω → ℝ) :
    l2 ω (fun o => angF (lamC d) (fun i => a i o) - angF (lamC d) (fun i => b i o))
      ≤ √((∑ i, l2 ω (fun o => a i o - b i o) ^ 2) / d) := by
  unfold l2
  apply sqrt_le_sqrt
  simp_rw [sq_sqrt (sum_nonneg fun o _ => mul_nonneg (hω o) (sq_nonneg _))]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun o _ => ?_
  have h := angF_sq_sub_le hd (fun i => b i o) (fun i => a i o)
  calc ω o * (angF (lamC d) (fun i => a i o) - angF (lamC d) (fun i => b i o)) ^ 2
      ≤ ω o * ((∑ i, (a i o - b i o) ^ 2) / d) := mul_le_mul_of_nonneg_left h (hω o)
    _ = (∑ i, ω o * (a i o - b i o) ^ 2) / d := by rw [mul_div_assoc', mul_sum]

/-- Minkowski on `Fin d` with weights `1/d`: `√(∑(x_i + τ)²/d) ≤ √(∑ x_i²/d) + τ`. -/
lemma sqrt_mean_add_le (hd : 0 < d) {x : Fin d → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
    √((∑ i, (x i + τ) ^ 2) / d) ≤ √((∑ i, x i ^ 2) / d) + τ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hω : ∀ _i : Fin d, (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ => by positivity
  have h := l2_add_le hω x (fun _ => τ)
  have e1 : ∀ f : Fin d → ℝ, l2 (fun _ => (d : ℝ)⁻¹) f = √((∑ i, f i ^ 2) / d) := by
    intro f; unfold l2; congr 1; rw [← mul_sum, div_eq_inv_mul]
  rw [e1, e1, e1] at h
  have e2 : √((∑ _i : Fin d, τ ^ 2) / d) = τ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hd0.ne', sqrt_sq hτ]
  rw [e2] at h
  exact h

/-! ### The reference residuals -/

/-- The reference residuals are `≤ K0 d · τ` in `ν_t`. -/
theorem ref_resE_nu_le (hd : 2 ≤ d) (hs : P.Good s) {m h l : ℕ} {τ ζ b₀ A Al R : ℝ}
    (hT : TrialParams d m h l τ ζ b₀ A Al R) {t : ℕ} {α0 : Pat V d t → ℝ}
    {α1 : Pat V d (t + 1) → ℝ} {c0 : AuxCoef V d t} (hR : RefAt P s m h l τ b₀ A t α0 α1 c0)
    {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < 2 * m + 1) :
    l2 ν (resE P s (2 * m + 1) b₀ (linCyl P s α0) (linCyl P s α1) c0 i j) ≤ K0 d * τ := by
  have hτ := hT.orderOK.tau_pos
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 2 ^ h * τ).trans hT.refh
  have hb2 : b₀ ≤ 2 := hT.b0_le.trans (sqrt_lamC_le_two hd)
  -- `µ` bound
  have hmu := l2_resE_mu_le P s hd hs hT.orderOK hT.b0_nonneg hT.b0_le hT.b0_close
    (A := A) (η := τ / (1 + A)) (Mu := Mr) hA0 Mr_nonneg
    (abs_xVec_linCyl_le P s (hR.l0.trans hT.refh) (hR.l1'.trans hT.refh)) hR.ec
    (fun i j w hj => abs_uT_le hd hT.b0_nonneg hb2 (childAngles_mem_realBox P s hd hs w) m i hj)
    i hj
  have hx := l2_xVec_sub_le P s (by omega) (e := τ) hR.e0 hR.e1 i
  have hη : (2 + A) * (τ / (1 + A)) ≤ 2 * τ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  -- transfer
  have hAl1 : (1 : ℝ) ≤ Al := by linarith [hT.two_le_Al]
  have hp : IsLin (testVal P s (t := t) (l := l)) Al (linCyl P s α0) :=
    (isLin_linCyl P s α0 (hR.o0.mono hT.h_le_l)).mono
      (hR.l0.trans (hT.refh.trans hT.A_le_Al))
  have hpn : ∀ i, IsLin (testVal P s (t := t) (l := l)) Al (Hist.pull P s i (linCyl P s α1)) :=
    fun i => (isLin_pull_linCyl P s α1 (hR.o1.mono hT.h_le_l) i).mono
      (hR.l1'.trans (hT.refh.trans hT.A_le_Al))
  have hnu := l2_resE_nu_le P s (m := m) (τ := τ) (b₀ := b₀)
    (by rw [abs_of_nonneg hT.b0_nonneg]; linarith [hT.two_le_Al]) hAl1 hT.R_ge hT.R_zeta hp hpn
    hR.oc (fun i j hb => (hR.lc i j hb).trans hT.refl) hν hM i hj
  have hmr := Mr_nonneg
  have : Mr * l2 (Hist.mu P s t) (fun w => xVec P s (linCyl P s α0) (linCyl P s α1) i w
      - Xt P s t i w) ≤ Mr * (√(d : ℝ) * τ) := mul_le_mul_of_nonneg_left hx hmr
  unfold K0
  nlinarith

/-! ### The error recursion -/

/-- **One level of the error recursion**: `a_t ≤ a_{t+1} + Kstep d · J² · τ`. -/
theorem level_step (hd : 2 ≤ d) (hs : P.Good s) {m h l : ℕ} {τ ζ b₀ A Al R : ℝ}
    (hT : TrialParams d m h l τ ζ b₀ A Al R) {t : ℕ} {α0 : Pat V d t → ℝ}
    {α1 : Pat V d (t + 1) → ℝ} {c0 : AuxCoef V d t} (hR : RefAt P s m h l τ b₀ A t α0 α1 c0)
    {ν r : Word d t → ℝ} {c : Pat V d t → ℝ} {cn : Pat V d (t + 1) → ℝ}
    (hF : FitAt P s h l τ ζ A t ν r c cn) :
    l2 (Hist.mu P s t) (fun w => linCyl P s c w - linCyl P s α0 w)
      ≤ l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - linCyl P s α1 w)
        + Kstep d * (2 * m + 1) ^ 2 * τ := by
  have hτ := hT.orderOK.tau_pos
  have hd0 : 0 < d := by omega
  have hμ := Hist.mu_nonneg P s t
  have hν := hF.nu_nonneg
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 2 ^ h * τ).trans hT.refh
  have hRA : A + A ≤ R := by nlinarith [hT.R_ge, hT.A_le_Al, hT.two_le_Al]
  -- (1) transfer at the left end
  have h1 : l2 (Hist.mu P s t) (fun w => linCyl P s c w - linCyl P s α0 w)
      ≤ l2 ν (fun w => linCyl P s c w - linCyl P s α0 w) + τ := by
    have hlin : IsLin (testVal P s (t := t) (l := l)) (A + A)
        (fun w => linCyl P s c w - linCyl P s α0 w) := by
      refine ((isLin_linCyl P s (fun x => c x - α0 x)
        ((hF.ridge.1.sub' hR.o0).mono hT.h_le_l)).mono ?_).congr fun w => linCyl_sub P s c α0 w
      exact (l1_sub_le c α0).trans (add_le_add hF.cl (hR.l0.trans hT.refh))
    exact (transfer_lin P s hμ hν hF.moments hRA hT.R_zeta hlin).1
  -- (2) the ridge fit around the reference
  have h2 := ridge_compare P s hν hF.ridge hR.o0
  have h2' : (2⁻¹ : ℝ) ^ h * √(l2sq α0) ≤ τ := by
    have := sqrt_l2sq_le_l1 α0
    calc (2⁻¹ : ℝ) ^ h * √(l2sq α0) ≤ (2⁻¹ : ℝ) ^ h * (2 ^ h * τ) :=
          mul_le_mul_of_nonneg_left (this.trans hR.l0) (by positivity)
      _ = τ := by rw [← mul_assoc, ← mul_pow]; norm_num
  -- (3) rounding, then `F` at the fitted and at the reference pulls
  set q : Fin d → Word d t → ℝ := fun i => Hist.pull P s i (linCyl P s cn)
  set q0 : Fin d → Word d t → ℝ := fun i => Hist.pull P s i (linCyl P s α1)
  have hround : l2 ν (fun w => r w - angF (lamC d) (fun i => q i w)) ≤ τ := by
    refine (l2_le_of_abs_le hν hτ.le fun w hw => hF.resp w hw).trans ?_
    have : √(∑ w, ν w) ≤ 1 := by rw [sqrt_le_one]; exact hF.nu_mass
    nlinarith [sqrt_nonneg (∑ w, ν w)]
  have h3 : l2 ν (fun w => r w - linCyl P s α0 w)
      ≤ τ + l2 ν (fun w => angF (lamC d) (fun i => q i w) - angF (lamC d) (fun i => q0 i w))
        + l2 ν (fun w => angF (lamC d) (fun i => q0 i w) - linCyl P s α0 w) := by
    have a1 := l2_sub_le hν r (fun w => angF (lamC d) (fun i => q i w)) (linCyl P s α0)
    have a2 := l2_sub_le hν (fun w => angF (lamC d) (fun i => q i w))
      (fun w => angF (lamC d) (fun i => q0 i w)) (linCyl P s α0)
    linarith
  -- (4)–(6) nonexpansion of `F`, transfer of the pulls, (3.3)
  have h4 := l2_angF_sub_le hd hν q q0
  have hpulls : ∀ i, l2 ν (fun w => q i w - q0 i w)
      ≤ l2 (Hist.mu P s t) (fun w => q i w - q0 i w) + τ := by
    intro i
    have hlin : IsLin (testVal P s (t := t) (l := l)) (A + A) (fun w => q i w - q0 i w) := by
      refine ((isLin_pull_linCyl P s (fun x => cn x - α1 x)
        ((hF.cno.sub' hR.o1).mono hT.h_le_l) i).mono ?_).congr fun w => ?_
      · exact (l1_sub_le cn α1).trans (add_le_add hF.cnl (hR.l1'.trans hT.refh))
      · simp only [q, q0]
        rw [← Hist.pull_sub]
        congr 1
        funext v
        exact linCyl_sub P s cn α1 v
    exact (transfer_lin P s hμ hν hF.moments hRA hT.R_zeta hlin).2
  have h5 : √((∑ i, l2 ν (fun w => q i w - q0 i w) ^ 2) / d)
      ≤ √((∑ i, l2 (Hist.mu P s t) (fun w => q i w - q0 i w) ^ 2) / d) + τ := by
    refine le_trans (sqrt_le_sqrt (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      pow_le_pow_left₀ (l2_nonneg _ _) (hpulls i) 2) (by positivity))) ?_
    exact sqrt_mean_add_le hd0 hτ.le
  have h6 : √((∑ i, l2 (Hist.mu P s t) (fun w => q i w - q0 i w) ^ 2) / d)
      = l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - linCyl P s α1 w) := by
    have e : ∀ i, (fun w => q i w - q0 i w)
        = Hist.pull P s i (fun w => linCyl P s cn w - linCyl P s α1 w) := by
      intro i; funext w; simp only [q, q0]; rw [Hist.pull_sub]
    simp_rw [e]
    rw [Hist.push P s hd0, sqrt_sq (l2_nonneg _ _)]
  -- (7) the reference check (3.9) in `ν`
  have h7 : l2 ν (fun w => angF (lamC d) (fun i => q0 i w) - linCyl P s α0 w)
      ≤ 2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (K0 d * τ) := by
    have hCB : CheckBoundSub d m τ := checkBound_sub hd hT.orderOK
    have hres := fun i j (hj : j < 2 * m + 1) =>
      ref_resE_nu_le P s hd hs hT hR hν hF.moments i hj
    have h := hCB ν hν hF.nu_mass b₀ (K0 d * τ) hT.b0_nonneg hT.b0_le hT.b0_close
      (xVec P s (linCyl P s α0) (linCyl P s α1)) (auxU P s (2 * m + 1) b₀ c0)
      (auxB P s (2 * m + 1) b₀ c0) (fun w => auxB_zero P s _ b₀ c0 w)
      (fun i w => auxU_zero P s _ b₀ c0 i w) (fun i w => auxU_J P s (by omega) b₀ c0 i w) hres
    simp only [xVec_last, xVec_castSucc] at h
    rw [l2_sub_comm]
    exact h
  have hK : (1 : ℝ) ≤ (2 * m + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have hK0 := K0_nonneg d
  have hfin : 4 * τ + 2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (K0 d * τ)
      ≤ Kstep d * (2 * m + 1) ^ 2 * τ := by
    unfold Kstep
    have : (4 + 2 * ((d : ℝ) + 1)) * τ ≤ (4 + 2 * ((d : ℝ) + 1)) * ((2 * m + 1) ^ 2 * τ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  linarith [h4, h5, h6, h3, h2, h2', h1, h7, hfin]

/-! ### The bound on `σ` and the exact-sample shortcut -/

/-- **The bound on `σ`** (comparison with the auxiliary references): if `a_t, a_{t+1} ≤ a` and `σ`
does not exceed the minimum of (3.10), then `σ ≤ √((d+1)J) (20τ + Mr √d (a + τ))`. -/
theorem level_sigma_le (hd : 2 ≤ d) (hs : P.Good s) {m h l : ℕ} {τ ζ b₀ A Al R : ℝ}
    (hT : TrialParams d m h l τ ζ b₀ A Al R) {t : ℕ} {α0 : Pat V d t → ℝ}
    {α1 : Pat V d (t + 1) → ℝ} {c0 : AuxCoef V d t} (hR : RefAt P s m h l τ b₀ A t α0 α1 c0)
    {ν r : Word d t → ℝ} {c : Pat V d t → ℝ} {cn : Pat V d (t + 1) → ℝ}
    (hF : FitAt P s h l τ ζ A t ν r c cn) {a : ℝ}
    (ha0 : l2 (Hist.mu P s t) (fun w => linCyl P s c w - linCyl P s α0 w) ≤ a)
    (ha1 : l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - linCyl P s α1 w) ≤ a)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ c' : AuxCoef V d t, (∀ i j, OrderLE l (c' i j)) →
      σ ^ 2 ≤ checkObj P s (2 * m + 1) l b₀ (linCyl P s c) (linCyl P s cn) ν c') :
    σ ≤ √((d + 1) * (2 * m + 1)) * (20 * τ + Mr * √(d : ℝ) * (a + τ)) := by
  have hτ := hT.orderOK.tau_pos
  have hd0 : 0 < d := by omega
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 2 ^ h * τ).trans hT.refh
  have hb2 : b₀ ≤ 2 := hT.b0_le.trans (sqrt_lamC_le_two hd)
  have ha : 0 ≤ a := (l2_nonneg _ _).trans ha0
  -- prediction errors against the truth
  have hep : l2 (Hist.mu P s t) (fun w => linCyl P s c w - Hist.Y P s t w) ≤ a + τ := by
    have := l2_sub_le (Hist.mu_nonneg P s t) (linCyl P s c) (linCyl P s α0) (Hist.Y P s t)
    linarith [hR.e0]
  have hepn : l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - Hist.Y P s (t + 1) w)
      ≤ a + τ := by
    have := l2_sub_le (Hist.mu_nonneg P s (t + 1)) (linCyl P s cn) (linCyl P s α1)
      (Hist.Y P s (t + 1))
    linarith [hR.e1]
  -- (3.12) for the fitted predictions
  have hres : ∀ i, ∀ j < 2 * m + 1,
      l2 ν (resE P s (2 * m + 1) b₀ (linCyl P s c) (linCyl P s cn) c0 i j)
        ≤ 19 * τ + Mr * √(d : ℝ) * (a + τ) := by
    intro i j hj
    have hmu := l2_resE_mu_le P s hd hs hT.orderOK hT.b0_nonneg hT.b0_le hT.b0_close
      (A := A) (η := τ / (1 + A)) (Mu := Mr) hA0 Mr_nonneg
      (abs_xVec_linCyl_le P s hF.cl hF.cnl) hR.ec
      (fun i j w hj => abs_uT_le hd hT.b0_nonneg hb2 (childAngles_mem_realBox P s hd hs w) m i hj)
      i hj
    have hx := l2_xVec_sub_le P s hd0 hep hepn i
    have hη : (2 + A) * (τ / (1 + A)) ≤ 2 * τ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have hAl1 : (1 : ℝ) ≤ Al := by linarith [hT.two_le_Al]
    have hp : IsLin (testVal P s (t := t) (l := l)) Al (linCyl P s c) :=
      (isLin_linCyl P s c (hF.ridge.1.mono hT.h_le_l)).mono (hF.cl.trans hT.A_le_Al)
    have hpn : ∀ i, IsLin (testVal P s (t := t) (l := l)) Al (Hist.pull P s i (linCyl P s cn)) :=
      fun i => (isLin_pull_linCyl P s cn (hF.cno.mono hT.h_le_l) i).mono
        (hF.cnl.trans hT.A_le_Al)
    have hnu := l2_resE_nu_le P s (m := m) (τ := τ) (b₀ := b₀)
      (by rw [abs_of_nonneg hT.b0_nonneg]; linarith [hT.two_le_Al]) hAl1 hT.R_ge hT.R_zeta hp
      hpn hR.oc (fun i j hb => (hR.lc i j hb).trans hT.refl) hF.nu_nonneg hF.moments i hj
    have := mul_le_mul_of_nonneg_left hx Mr_nonneg
    nlinarith
  have hobj := checkObj_le P s hres (fun i j hb => hR.lc i j hb)
  have hσ2 := (hσ c0 hR.oc).trans hobj
  set M := 19 * τ + Mr * √(d : ℝ) * (a + τ)
  have hM0 : 0 ≤ M := by have := Mr_nonneg; positivity
  have hJ : (0 : ℝ) ≤ (d + 1) * (2 * m + 1) := by positivity
  rw [← sqrt_sq hσ0]
  calc √(σ ^ 2) ≤ √((d + 1) * (2 * m + 1) * (M ^ 2 + τ ^ 2)) := sqrt_le_sqrt hσ2
    _ = √((d + 1) * (2 * m + 1)) * √(M ^ 2 + τ ^ 2) := sqrt_mul hJ _
    _ ≤ √((d + 1) * (2 * m + 1)) * (M + τ) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        rw [sqrt_le_left (by positivity)]
        nlinarith
    _ = √((d + 1) * (2 * m + 1)) * (20 * τ + Mr * √(d : ℝ) * (a + τ)) := by
        congr 1; simp only [M]; ring

/-- **Exact-sample shortcut** (completeness): if `ν_t = µ_t` then
`‖Ŷ_t − r_t‖_{ν_t} + τ ≤ a_t + a_{t+1} + 4τ`. -/
theorem level_exact_le (hd : 2 ≤ d) (hs : P.Good s) {m h l : ℕ} {τ ζ b₀ A Al R : ℝ}
    (hT : TrialParams d m h l τ ζ b₀ A Al R) {t : ℕ} {α0 : Pat V d t → ℝ}
    {α1 : Pat V d (t + 1) → ℝ} {c0 : AuxCoef V d t} (hR : RefAt P s m h l τ b₀ A t α0 α1 c0)
    {ν r : Word d t → ℝ} {c : Pat V d t → ℝ} {cn : Pat V d (t + 1) → ℝ}
    (hF : FitAt P s h l τ ζ A t ν r c cn) (hνμ : ∀ w, ν w = Hist.mu P s t w) :
    l2 ν (fun w => linCyl P s c w - r w) + τ
      ≤ l2 (Hist.mu P s t) (fun w => linCyl P s c w - linCyl P s α0 w)
        + l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - linCyl P s α1 w) + 4 * τ := by
  have hτ := hT.orderOK.tau_pos
  have e : ν = Hist.mu P s t := funext hνμ
  subst e
  have hμ := Hist.mu_nonneg P s t
  set F : Word d t → ℝ := fun w => angF (lamC d) (fun i => Hist.pull P s i (linCyl P s cn) w)
  have a1 := l2_sub_le hμ (linCyl P s c) (linCyl P s α0) r
  have a2 := l2_sub_le hμ (linCyl P s α0) (Hist.Y P s t) r
  have a3 := l2_sub_le hμ (Hist.Y P s t) F r
  have hYF : l2 (Hist.mu P s t) (fun w => Hist.Y P s t w - F w)
      ≤ l2 (Hist.mu P s (t + 1)) (fun w => Hist.Y P s (t + 1) w - linCyl P s cn w) := by
    have hc := Hist.l2_angF_pull_sub_le P s hd (Hist.Y P s (t + 1)) (linCyl P s cn)
    refine le_trans (le_of_eq (l2_congr fun w hw => ?_)) hc
    have hlive : (P.runF s t w).isSome := by
      by_contra h
      exact hw ((Hist.mu_eq_zero_iff P s (by omega)).mpr (by simpa using h))
    rw [Hist.Y_eq_angF P s hd hs hlive]
  have hYn := l2_sub_le (Hist.mu_nonneg P s (t + 1)) (Hist.Y P s (t + 1)) (linCyl P s α1)
    (linCyl P s cn)
  have hround : l2 (Hist.mu P s t) (fun w => F w - r w) ≤ τ := by
    refine (l2_le_of_abs_le hμ hτ.le fun w hw => ?_).trans ?_
    · rw [abs_sub_comm]; exact hF.resp w hw
    · have : √(∑ w, Hist.mu P s t w) ≤ 1 := by rw [sqrt_le_one]; exact hF.nu_mass
      nlinarith [sqrt_nonneg (∑ w, Hist.mu P s t w)]
  have he0 : l2 (Hist.mu P s t) (fun w => linCyl P s α0 w - Hist.Y P s t w) ≤ τ := hR.e0
  have he1 : l2 (Hist.mu P s (t + 1)) (fun w => Hist.Y P s (t + 1) w - linCyl P s α1 w) ≤ τ := by
    rw [l2_sub_comm]; exact hR.e1
  have hsw : l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s α1 w - linCyl P s cn w)
      = l2 (Hist.mu P s (t + 1)) (fun w => linCyl P s cn w - linCyl P s α1 w) := l2_sub_comm _ _ _
  linarith

end CriticalCounting.Walks.HardCore
