import CriticalCounting.Walks.Prop31.Moment.HolderRow
import CriticalCounting.Walks.Prop31.Moment.Phi
import CriticalCounting.Walks.Prop31.Transport.Prime

/-!
# Moment/RowGain: the per-row gain in the `r`-mean and in `φ` (B4.1.10, B4.1.11)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 737–743):

> By (eq:square) and (eq:realcal) we have `N_2² − ‖Z‖² ≥ c'e² − PD(Z)²` … If `Var x ≤ c'e²/2`
> this suffices. Otherwise (eq:highmoment), pointwise Hölder and Minkowski give
> `‖(1−Π)Z'‖ ≤ N_{q_1}` for `Z' = E_i K_i Z_i`. Use `‖ΠZ'‖² ≤ 2‖ΠZ‖² + 2‖Z−Z'‖²` and both
> estimates in (eq:prime) with sufficiently small tolerance of order `1/P_1`. In either case
> `N_r² ≥ ‖Z‖² + (c/P_1)e² − PD(Z)² − C‖ΠZ‖²`. … gives
> `E_iφ(x_i) − φ(‖Z‖) ≥ m^{r−2}((c/P_1)e² − PD(Z)² − PI)`.

Setting: one row `R : Row d ι` of L4's Lemma 7.1 (`RowHyp w C c γ R`: (eq:row) with constants
`c, C`, (eq:pert) with constant `C`), `Z = E_i (K_i + A_i) Z_i` (`hz`), `D(u) ≤ γ‖u‖` (F5, a
consequence of (eq:car)), a diagonal indicator `Π ∈ {0,1}` with `E_i K_i^{P_1} ≤ 1` where `Π = 0`.

Main statements:
* **`row_pm_gain`** (B4.1.10): `N_r² ≥ ‖Z‖² + g e² − P_D D(Z)² − 2‖ΠZ‖²` with
  `g = gainC = c/(1024 C d³ P_1)`, `P_D = DcoefC = 176C³/c + 45056 C³d³P_1/c + 6C²`, under
  `24576 C² d³ P_1 γ ≤ c`.
* **`row_phi_gain`** (B4.1.11): if moreover `a + x_i ≤ m` and `m ≤ a + C_K x_j` for some `j`
  (`C_K ≥ 1`), then `E_iφ(x_i) − φ(‖Z‖) ≥ m^{r−2}(g e²/2 − Λ(P_D D(Z)² + 2‖ΠZ‖²))`,
  `Λ = 2(C_K d)²`.

Deviations (per review R-B4a items 3–4): (eq:square)/(eq:prime) are taken from L4
(`local_lower`, `local_prime1`, `local_prime2`) with L4's polynomial row constant `C`; the
fixed-constant route of B4.1.8 (and its hypothesis `hfixed`) is dropped — the gain `g` is
`≍ c/(C P_1)` instead of `≍ 1/P_1`, which costs a polynomial factor only. The tolerance is
`η = c/(2048 C d³ P_1)`, and the single smallness condition `24576 C² d³ P_1 γ ≤ c` covers
`γ ≤ η/(12C)`, `6(Cγ(2 + c^{-1/2}))² ≤ η` and L4's `96C²γ ≤ c`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting.Walks.Prop31.Transport

namespace CriticalCounting.Walks.Prop31.Moment

/-- The gain constant `g = c/(1024 C d³ P_1)` of (B4.1.10). -/
def gainC (d : ℕ) (C c : ℝ) (P1 : ℕ) : ℝ := c / (1024 * C * (d : ℝ) ^ 3 * P1)

/-- The `D(Z)²` coefficient of (B4.1.10). -/
def DcoefC (d : ℕ) (C c : ℝ) (P1 : ℕ) : ℝ :=
  176 * C ^ 3 / c + 45056 * C ^ 3 * (d : ℝ) ^ 3 * P1 / c + 6 * C ^ 2

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
variable {w : ι → ℝ} {C c γ : ℝ} {R : Row d ι} {z : ι → ℂ} {zc : Fin d → ι → ℂ}

lemma gainC_pos (hC : 1 ≤ C) (hc : 0 < c) {P1 : ℕ} (hP : 4 ≤ P1) : 0 < gainC d C c P1 := by
  have hd := d_pos (d := d)
  have hP0 : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
  have hC0 : 0 < C := by linarith
  unfold gainC; positivity

lemma DcoefC_nonneg (hC : 1 ≤ C) (hc : 0 < c) (P1 : ℕ) : 0 ≤ DcoefC d C c P1 := by
  have hC0 : 0 < C := by linarith
  unfold DcoefC; positivity

lemma nsq_split (hw : ∀ x, 0 ≤ w x) (Pi : ι → ℝ) (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1) (u : ι → ℂ) :
    nsq w u = nsq w (dg (fun x => 1 - Pi x) u) + nsq w (dg Pi u) := by
  unfold nsq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [dg_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases hPi x with h | h <;> rw [h] <;> norm_num

lemma nsq_dg_ind_le (hw : ∀ x, 0 ≤ w x) (Pi : ι → ℝ) (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1)
    (u : ι → ℂ) : nsq w (dg Pi u) ≤ nsq w u := by
  have := nrm_dg_le hw (k := Pi) (m := 1) (fun x => by rcases hPi x with h | h <;> rw [h] <;> norm_num) u
  simpa using this


lemma sq_add_le2 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- The tolerance facts of case 2 of (B4.1.10), for `η = c/(2048 C d³ P_1)`. -/
lemma eta_facts (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) {P1 : ℕ} (hP : 4 ≤ P1)
    (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ c) :
    0 < c / (2048 * C * (d : ℝ) ^ 3 * P1) ∧ c / (2048 * C * (d : ℝ) ^ 3 * P1) ≤ 1 ∧
      12 * C * γ ≤ c / (2048 * C * (d : ℝ) ^ 3 * P1) ∧
      6 * (C * γ * (2 + (√c)⁻¹)) ^ 2 ≤ c / (2048 * C * (d : ℝ) ^ 3 * P1) := by
  have hd := d_pos (d := d)
  have hd1 := one_le_d (d := d)
  have hP4 : (4 : ℝ) ≤ P1 := by exact_mod_cast hP
  have hC0 : 0 < C := by linarith
  have hd3 : 1 ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have h1 : 1 ≤ C * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hC hd3
  have hCdP : 1 ≤ C * (d : ℝ) ^ 3 * P1 := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  set η := c / (2048 * C * (d : ℝ) ^ 3 * P1) with hη
  have hden : 0 < 2048 * C * (d : ℝ) ^ 3 * P1 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [hη, div_le_one hden]; linarith
  · rw [hη, le_div_iff₀ hden]
    have e : 12 * C * γ * (2048 * C * (d : ℝ) ^ 3 * P1) = 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ := by
      ring
    linarith
  · have hsc : 0 < √c := Real.sqrt_pos.mpr hc
    have hsc1 : √c ≤ 1 := Real.sqrt_le_one.mpr hc1
    have hinv1 : 1 ≤ (√c)⁻¹ := (one_le_inv₀ hsc).mpr hsc1
    set k := 2 + (√c)⁻¹ with hk
    have hk3 : k ≤ 3 * (√c)⁻¹ := by rw [hk]; linarith
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have hk2 : k ^ 2 ≤ 9 / c := by
      have h : k ^ 2 ≤ (3 * (√c)⁻¹) ^ 2 := pow_le_pow_left₀ hk0 hk3 2
      have e : (3 * (√c)⁻¹) ^ 2 = 9 / c := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hc.le]; ring
      linarith
    have hCγ0 : 0 ≤ C * γ := mul_nonneg hC0.le hγ0
    have hCγ : 24576 * (C * γ) ≤ c := by
      have hC2 : C ≤ C ^ 2 * (d : ℝ) ^ 3 * P1 := by
        have := le_mul_of_one_le_right hC0.le hCdP
        have e : C * (C * (d : ℝ) ^ 3 * P1) = C ^ 2 * (d : ℝ) ^ 3 * P1 := by ring
        linarith
      have := mul_le_mul_of_nonneg_right hC2 hγ0
      have e : C ^ 2 * (d : ℝ) ^ 3 * P1 * γ * 24576 = 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ := by ring
      nlinarith
    have e1 : 6 * (C * γ * k) ^ 2 ≤ 54 * (C * γ) ^ 2 / c := by
      have h := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ 6 * (C * γ) ^ 2)
      have e : 6 * (C * γ * k) ^ 2 = 6 * (C * γ) ^ 2 * k ^ 2 := by ring
      have e' : 6 * (C * γ) ^ 2 * (9 / c) = 54 * (C * γ) ^ 2 / c := by ring
      linarith
    refine e1.trans ?_
    rw [hη, div_le_div_iff₀ hc hden]
    have hA2 : (C * γ) * (24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ) ≤ (c / 24576) * c :=
      mul_le_mul (by linarith) hγ (by positivity) (by positivity)
    have e : 54 * (C * γ) ^ 2 * (2048 * C * (d : ℝ) ^ 3 * P1) =
        9 / 2 * ((C * γ) * (24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ)) := by ring
    have hcc : 0 ≤ c * c := mul_self_nonneg c
    nlinarith

/-- **(B4.1.10)** Per-row gain in the `r`-mean, `r = 1 + 2/P_1`. -/
theorem row_pm_gain (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hDle : ∀ u, R.D u ≤ γ * nrm w u)
    (hz : z = vavg fun i => R.op i (zc i)) {P1 : ℕ} (hP : 4 ≤ P1) (Pi : ι → ℝ)
    (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1) (hm : ∀ x, Pi x = 0 → (∑ i, R.K i x ^ P1) / d ≤ 1)
    (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ c) :
    nsq w z + gainC d C c P1 * eSq w R z zc - DcoefC d C c P1 * R.D z ^ 2 -
        2 * nsq w (dg Pi z) ≤ pm (rP P1) (fun i => nrm w (zc i)) ^ 2 := by
  have hd := d_pos (d := d)
  have hd1 := one_le_d (d := d)
  have hP4 : (4 : ℝ) ≤ P1 := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P1 := by linarith
  obtain ⟨hq1, hq1r, hr2, -⟩ := exps_P1 hP
  set x : Fin d → ℝ := fun i => nrm w (zc i) with hxdef
  have hx : ∀ i, 0 ≤ x i := fun i => nrm_nonneg _
  set e2 := eSq w R z zc with he2
  set D := R.D z with hD
  have he0 : 0 ≤ e2 := by
    rw [he2]; unfold eSq
    exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le) (nsq_nonneg hw _)
  have hD0 : 0 ≤ D := apply_nonneg _ _
  have hPz := nsq_nonneg hw (dg Pi z)
  set c8 := c / (8 * C) with hc8
  have hc80 : 0 < c8 := by positivity
  have hd3 : 1 ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hdP : 4 ≤ (d : ℝ) ^ 3 * P1 := by nlinarith
  have hγ96 : 96 * C ^ 2 * γ ≤ c := by
    have : 96 * C ^ 2 * γ ≤ 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ := by
      have hC2 : 0 ≤ C ^ 2 * γ := by positivity
      nlinarith
    linarith
  -- (eq:square), lower bound (L4)
  have hlow := local_lower hw h hC hc hc1 hγ0 hγ96 hz
  rw [← he2, ← hD] at hlow
  have hN2 : pm 2 x ^ 2 = (∑ i, nsq w (zc i)) / d := by
    rw [pm_sq_two hx]; congr 1; exact sum_congr rfl fun i _ => nrm_sq hw _
  have hDlt : Dlt w z zc = pm 2 x ^ 2 - nsq w z := by rw [hN2]; rfl
  rw [hDlt] at hlow
  have hA := pm_two_sub_le hx (show 1 ≤ rP P1 by linarith)
  have hB := pm_gap_P1 hx hP
  have hg : gainC d C c P1 = c8 / (128 * (d : ℝ) ^ 3 * P1) := by
    rw [gainC, hc8]; field_simp; ring
  have hgle : gainC d C c P1 ≤ c8 / 2 := by
    rw [hg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hDc1 : 176 * C ^ 3 / c ≤ DcoefC d C c P1 := by
    unfold DcoefC
    have : 0 ≤ 45056 * C ^ 3 * (d : ℝ) ^ 3 * P1 / c := by positivity
    nlinarith [sq_nonneg C]
  have hgain0 : 0 ≤ gainC d C c P1 := (gainC_pos hC hc hP).le
  by_cases hv : varU x ≤ c8 * e2 / 2
  · -- Case 1
    have h1 : gainC d C c P1 * e2 ≤ c8 / 2 * e2 := mul_le_mul_of_nonneg_right hgle he0
    have h2 : 176 * C ^ 3 / c * D ^ 2 ≤ DcoefC d C c P1 * D ^ 2 :=
      mul_le_mul_of_nonneg_right hDc1 (sq_nonneg _)
    linarith
  · -- Case 2
    rw [not_le] at hv
    set η := c / (2048 * C * (d : ℝ) ^ 3 * P1) with hη
    obtain ⟨hη0, hη1, hγη, hCγk⟩ := eta_facts (d := d) hC hc hc1 hγ0 hP hγ
    rw [← hη] at hη0 hη1 hγη hCγk
    set k := 2 + (√c)⁻¹ with hk
    have hp2 := local_prime2 hw h hC hc hγ0 hDle hz hη0 hη1 hγη
    have hp1 := local_prime1 hw h hC hc hγ0 hDle hz
    rw [← he2, ← hD] at hp2 hp1
    rw [← hk] at hp2 hp1
    set z' := vavg fun i => dg (R.K i) (zc i) with hz'
    have hH := holder_row hw (by omega : 2 ≤ P1) R.K h.K_nonneg Pi hPi hm zc
    rw [← hz'] at hH
    have hsplit := nsq_split hw Pi hPi z'
    -- `‖Π Z'‖² ≤ 2‖ΠZ‖² + 2‖Z − Z'‖²`
    have hPiz : nsq w (dg Pi z') ≤ 2 * nsq w (dg Pi z) + 2 * nsq w (z - z') := by
      have e : dg Pi z' = dg Pi z - dg Pi (z - z') := by rw [dg_sub]; abel
      rw [e]
      exact (nsq_sub_le hw _ _).trans (by
        have := nsq_dg_ind_le hw Pi hPi (z - z'); linarith)
    have hzz : nsq w (z - z') ≤ 2 * C ^ 2 * D ^ 2 + 2 * (C * γ * k) ^ 2 * e2 := by
      have h1 := nsq_le_of_nrm_le hw hp1
      have h2 := sq_add_le2 (C * D) (C * γ * k * √e2)
      have e : 2 * (C * D) ^ 2 + 2 * (C * γ * k * √e2) ^ 2 =
          2 * C ^ 2 * D ^ 2 + 2 * (C * γ * k) ^ 2 * e2 := by
        rw [mul_pow (C * γ * k), Real.sq_sqrt he0]; ring
      linarith
    have hp2' := (abs_le.mp hp2).2
    have hBv : c8 * e2 / (64 * (d : ℝ) ^ 3 * P1) ≤ varU x / (32 * (d : ℝ) ^ 3 * P1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ 64 * (d : ℝ) ^ 3 * P1 := by positivity
      have := mul_le_mul_of_nonneg_right hv.le h0
      have e : c8 * e2 * (32 * (d : ℝ) ^ 3 * P1) = c8 * e2 / 2 * (64 * (d : ℝ) ^ 3 * P1) := by ring
      linarith
    -- assemble
    have hηe : (η + 2 * (C * γ * k) ^ 2) * e2 + 4 * (C * γ * k) ^ 2 * e2 ≤
        c8 * e2 / (128 * (d : ℝ) ^ 3 * P1) := by
      have h1 : η + 6 * (C * γ * k) ^ 2 ≤ c8 / (128 * (d : ℝ) ^ 3 * P1) := by
        have e : c8 / (128 * (d : ℝ) ^ 3 * P1) = 2 * η := by rw [hη, hc8]; field_simp; ring
        rw [e]; linarith
      have := mul_le_mul_of_nonneg_right h1 he0
      have e' : c8 / (128 * (d : ℝ) ^ 3 * P1) * e2 = c8 * e2 / (128 * (d : ℝ) ^ 3 * P1) := by ring
      linarith
    have hDsum : (22 * (C ^ 2 / η) + 2 * C ^ 2) * D ^ 2 + 4 * C ^ 2 * D ^ 2 ≤
        DcoefC d C c P1 * D ^ 2 := by
      have e : 22 * (C ^ 2 / η) = 45056 * C ^ 3 * (d : ℝ) ^ 3 * P1 / c := by
        rw [hη]; field_simp; ring
      rw [e]
      have : 0 ≤ 176 * C ^ 3 / c * D ^ 2 := by positivity
      have e2' : DcoefC d C c P1 * D ^ 2 - ((45056 * C ^ 3 * (d : ℝ) ^ 3 * P1 / c + 2 * C ^ 2) * D ^ 2 +
          4 * C ^ 2 * D ^ 2) = 176 * C ^ 3 / c * D ^ 2 := by unfold DcoefC; ring
      linarith
    have hgain : gainC d C c P1 * e2 = c8 * e2 / (128 * (d : ℝ) ^ 3 * P1) := by rw [hg]; ring
    have hhalf : c8 * e2 / (64 * (d : ℝ) ^ 3 * P1) =
        2 * (c8 * e2 / (128 * (d : ℝ) ^ 3 * P1)) := by field_simp; ring
    linarith

/-- **(B4.1.11)** Per-row increment of `φ`: with `x_i = ‖Z_i‖`, `a + x_i ≤ m` and
`m ≤ a + C_K x_j` for some `j` (`C_K ≥ 1`),
`m^{r−2}(g e²/2 − Λ(P_D D(Z)² + 2‖ΠZ‖²)) ≤ E_i φ(x_i) − φ(‖Z‖)`, `Λ = 2(C_K d)²`. -/
theorem row_phi_gain (hw : ∀ x, 0 ≤ w x) (h : RowHyp w C c γ R) (hC : 1 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hDle : ∀ u, R.D u ≤ γ * nrm w u)
    (hz : z = vavg fun i => R.op i (zc i)) {P1 : ℕ} (hP : 4 ≤ P1) (Pi : ι → ℝ)
    (hPi : ∀ x, Pi x = 0 ∨ Pi x = 1) (hm : ∀ x, Pi x = 0 → (∑ i, R.K i x ^ P1) / d ≤ 1)
    (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ c) {a m CK : ℝ} (ha : 0 < a) (hCK : 1 ≤ CK)
    (hm1 : ∀ i, a + nrm w (zc i) ≤ m) (hm2 : ∃ j, m ≤ a + CK * nrm w (zc j)) :
    m ^ (rP P1 - 2) * (gainC d C c P1 * eSq w R z zc / 2 -
        2 * (CK * d) ^ 2 * (DcoefC d C c P1 * R.D z ^ 2 + 2 * nsq w (dg Pi z))) ≤
      (∑ i, phiF a (rP P1) (nrm w (zc i))) / d - phiF a (rP P1) (nrm w z) := by
  have hd := d_pos (d := d)
  have hd1 := one_le_d (d := d)
  obtain ⟨hq1, hq1r, hr2, -⟩ := exps_P1 hP
  have hr1 : 1 ≤ rP P1 := by linarith
  set x : Fin d → ℝ := fun i => nrm w (zc i) with hxdef
  have hx : ∀ i, 0 ≤ x i := fun i => nrm_nonneg _
  have hgap := row_pm_gain hw h hC hc hc1 hγ0 hDle hz hP Pi hPi hm hγ
  have he0 : 0 ≤ eSq w R z zc := by
    unfold eSq
    exact add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd.le) (nsq_nonneg hw _)
  obtain ⟨j, hj⟩ := hm2
  set N := pm (rP P1) x with hN
  have hN0 : 0 ≤ N := pm_nonneg hx _
  have hxj : x j ≤ d * N := by
    have := le_pm hx hr1 j
    rw [← hN, div_le_iff₀ hd] at this; linarith
  have hCKd : 1 ≤ CK * d := one_le_mul_of_one_le_of_one_le hCK hd1
  have hΛ : 1 ≤ 2 * (CK * d) ^ 2 := by
    have := one_le_pow₀ (n := 2) hCKd; linarith
  have hm2' : m ^ 2 ≤ 2 * (CK * d) ^ 2 * (N ^ 2 + a ^ 2) := by
    have hm0 : 0 ≤ m := le_trans (by linarith [hx j]) (hm1 j)
    have h1 : m ≤ CK * d * (a + N) := by
      have : a ≤ CK * d * a := le_mul_of_one_le_left ha.le hCKd
      have : CK * x j ≤ CK * d * N := by
        have := mul_le_mul_of_nonneg_left hxj (by linarith : (0 : ℝ) ≤ CK)
        linarith
      linarith
    have h2 : m ^ 2 ≤ (CK * d * (a + N)) ^ 2 := pow_le_pow_left₀ hm0 h1 2
    nlinarith [sq_nonneg (a - N)]
  have hAp : 0 ≤ gainC d C c P1 * eSq w R z zc :=
    mul_nonneg (gainC_pos hC hc hP).le he0
  have hAm : 0 ≤ DcoefC d C c P1 * R.D z ^ 2 + 2 * nsq w (dg Pi z) :=
    add_nonneg (mul_nonneg (DcoefC_nonneg hC hc P1) (sq_nonneg _))
      (mul_nonneg (by norm_num) (nsq_nonneg hw _))
  have hz2 : nrm w z ^ 2 = nsq w z := nrm_sq hw z
  exact phi_gain ha hr1 hr2 x hx (nrm_nonneg z) hm1 hΛ hm2' hAp hAm (by rw [hz2]; linarith)

end CriticalCounting.Walks.Prop31.Moment
