import CriticalCounting.Walks.Prop31.Moment.RowGain
import CriticalCounting.Walks.Prop31.Transport.Weighted

/-!
# Moment/RBound: the backward estimate with exponent `r` close to one, (eq:rbound) (B4.1.12)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 726–744):

> Let `Π` be the diagonal indicator of common live rows outside the small box of
> (eq:highmoment). Section 9.3 constructs a nonnegative `I` with `‖ΠZ‖² ⪯ D(Z)² + I`. Given this
> estimate we claim
>   `E Σ_{j<σ} m_j^{r−2} S'_j ⪯ E‖Z_σ‖^r + a^{r−2} E Σ_{j<σ} I_j   (a > 0)`   (eq:rbound)
> where `m_j = a + max(‖Z_j‖, max_i ‖Z_{ji}‖)`. … Telescope and use (eq:weighted) to absorb the
> perturbations, retaining the initial term `φ(‖Z_0‖) ≍ l_0^{r−2}‖Z_0‖²`. Bound `φ(x) ≤ x^r` and
> the weight on `I` by `a^{r−2}`, proving (eq:rbound).

## Setting (L4's Lemma 7.1, `Transport/Cond.lean`)
Stopped `d`-ary tree `(stop, v, n)` of words, weighted `ℓ²` space `ι → ℂ`, rows `R`, process `Z`,
`THyp w C c γ stop R Z v n` = (eq:row) with constants `c ≤ 1 ≤ C`, (eq:pert) with constant `C`,
(eq:car) from every subtree root, and the recursion `Z = E_i (K_i + A_i) Z_i` at every row.
`E Σ_{j<σ}` is `tS stop · v n`, `E(· at σ)` is `tE stop · v n`, `m_j` is L4's `mW`, `S'` is `SpN`.

## Per-row data (hypothesis `hrow`, at every row `y = v ++ x`, `|x| < n`, not stopped)
* `Π_y ∈ {0,1}` pointwise, and `E_i K_i^{P_1} ≤ 1` wherever `Π_y = 0` ((eq:highmoment); at blocked
  rows `K = 0`, review R-B4a item 6);
* `‖(K_i + A_i)u‖ ≤ C_K ‖u‖` (bounded lifted row operators, B4.0.2; only used for `‖Z‖ ≲ max_i‖Z_i‖`);
* `I_y ≥ 0` and `‖Π_y Z_y‖² ≤ P_Π (D_y(Z_y)² + I_y)` (supplied by §9.3, B4.3.3).

## Result
**`rbound`**: for `P_1 ≥ 4`, `r = 1 + 2/P_1`, every `a > 0`,
`E Σ_{j<σ} m_j^{r−2} S'_j ≤ rbConst · (E‖Z_σ‖^r + a^{r−2} E Σ_{j<σ} I_j)`, with
`rbConst = (4/g)(1 + 4(C_K d)² P_Π)`, `g = gainC = c/(1024 C d³ P_1)`, under the smallness
conditions: L4's `hsmall` (with `n ≤ 2^K`), `24576 C² d³ P_1 γ ≤ c` (`hγ`), and the absorption
condition `rbD · betaW d C c γ K ≤ g/4` (`hβ`; `betaW ≍ (K+1)² γ² poly(C, 1/c)` is L4's
(eq:weighted) constant, so this is an inverse-polynomial condition on `γ`; see `hβ_of_small`).

Deviations: (eq:square)/(eq:prime) from L4 (review R-B4a item 3), hence the gain `g ≍ c/(C P_1)`;
all constants explicit. No weakening of the paper's claim: `⪯` is made explicit as `rbConst`,
which is polynomial in `(C, 1/c, d, P_1, C_K, P_Π)`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting.Walks.Prop31.Transport

namespace CriticalCounting.Walks.Prop31.Moment

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]

/-- The coefficient of `E Σ m^{r−2} D²` to be absorbed by (eq:weighted). -/
def rbD (d : ℕ) (C c : ℝ) (P1 : ℕ) (CK PPi : ℝ) : ℝ :=
  2 * (CK * d) ^ 2 * (DcoefC d C c P1 + 2 * PPi) + gainC d C c P1 / 2

/-- The constant of (eq:rbound). -/
def rbConst (d : ℕ) (C c : ℝ) (P1 : ℕ) (CK PPi : ℝ) : ℝ :=
  4 / gainC d C c P1 * (1 + 4 * (CK * d) ^ 2 * PPi)

/-- Telescoping along the stopped tree: `E g(σ) = g(v) + E Σ_{j<σ} (E_i g(·i) − g)`. -/
lemma tE_tel (stop : Word d → Bool) (g : Word d → ℝ) (v : Word d) (n : ℕ) :
    tE stop g v n = g v + tS stop (fun y => (∑ i : Fin d, g (y ++ [i])) / d - g y) v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [tE_succ, tS_succ]
    split_ifs with hs
    · simp
    · simp_rw [ih]
      rw [sum_add_distrib, add_div]
      ring

lemma gainC_le_one {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) {P1 : ℕ} (hP : 4 ≤ P1) :
    gainC d C c P1 ≤ 1 := by
  have hd1 := one_le_d (d := d)
  have hP4 : (4 : ℝ) ≤ P1 := by exact_mod_cast hP
  have hd3 : 1 ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have h1 : 1 ≤ C * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hC hd3
  have h2 : 1 ≤ C * (d : ℝ) ^ 3 * P1 := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  unfold gainC
  rw [div_le_one (by positivity)]
  nlinarith

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

/-- One row of (eq:rbound): with `M = m^{r−2}`, `G = E_iφ(‖Z_i‖) − φ(‖Z‖)`,
`(g/2) M S' ≤ G + (rbD) M D(Z)² + 4(C_K d)² P_Π a^{r−2} I`. -/
lemma rbound_row (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) {P1 : ℕ} (hP : 4 ≤ P1) (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ c)
    (Pi : Word d → ι → ℝ) (I : Word d → ℝ) {CK PPi : ℝ} (hCK : 1 ≤ CK) (hPPi : 0 ≤ PPi)
    {a : ℝ} (ha : 0 < a) {x : Word d} (hx : x.length < n) (hs : stop (v ++ x) = false)
    (hPi : ∀ y, Pi (v ++ x) y = 0 ∨ Pi (v ++ x) y = 1)
    (hhm : ∀ y, Pi (v ++ x) y = 0 → (∑ i, (R (v ++ x)).K i y ^ P1) / d ≤ 1)
    (hop : ∀ i u, nrm w ((R (v ++ x)).op i u) ≤ CK * nrm w u) (hI0 : 0 ≤ I (v ++ x))
    (hPiI : nsq w (dg (Pi (v ++ x)) (Z (v ++ x))) ≤
      PPi * ((R (v ++ x)).D (Z (v ++ x)) ^ 2 + I (v ++ x))) :
    gainC d C c P1 / 2 * (mW w Z a (v ++ x) ^ (rP P1 - 2) * SpN w R Z (v ++ x)) ≤
      ((∑ i : Fin d, phiF a (rP P1) (nrm w (Z (v ++ x ++ [i])))) / d -
          phiF a (rP P1) (nrm w (Z (v ++ x)))) +
        rbD d C c P1 CK PPi * (mW w Z a (v ++ x) ^ (rP P1 - 2) * (R (v ++ x)).D (Z (v ++ x)) ^ 2) +
        4 * (CK * d) ^ 2 * PPi * a ^ (rP P1 - 2) * I (v ++ x) := by
  have hw := h.w_nonneg
  have hd := d_pos (d := d)
  obtain ⟨hq1, hq1r, hr2, -⟩ := exps_P1 hP
  have hRH := h.row x hx hs
  have hD : ∀ u, (R (v ++ x)).D u ≤ γ * nrm w u := fun u => h.D_le hγ0 hx hs u
  have hz := h.recur x hx hs
  set y := v ++ x with hy
  set m := mW w Z a y with hm
  have hm1 : ∀ i, a + nrm w (Z (y ++ [i])) ≤ m := fun i => lW_child_le_mW (w := w) (Z := Z) y i
  have hm2 : ∃ j, m ≤ a + CK * nrm w (Z (y ++ [j])) := by
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => nrm w (Z (y ++ [i]))) univ_nonempty
    refine ⟨j, ?_⟩
    have hxj := nrm_nonneg (w := w) (Z (y ++ [j]))
    have hZ : nrm w (Z y) ≤ CK * nrm w (Z (y ++ [j])) := by
      rw [hz]
      refine (nrm_vavg_le hw _).trans ?_
      rw [div_le_iff₀ hd]
      calc ∑ i, nrm w ((R y).op i (Z (y ++ [i]))) ≤ ∑ _i : Fin d, CK * nrm w (Z (y ++ [j])) :=
            sum_le_sum fun i _ => (hop i _).trans
              (mul_le_mul_of_nonneg_left (hj i (mem_univ i)) (by linarith))
        _ = CK * nrm w (Z (y ++ [j])) * d := by simp; ring
    rw [hm]; unfold mW lW
    apply max_le
    · linarith
    · apply Finset.sup'_le; intro i _
      have := hj i (mem_univ i)
      have : nrm w (Z (y ++ [j])) ≤ CK * nrm w (Z (y ++ [j])) := le_mul_of_one_le_left hxj hCK
      linarith
  have hgain := row_phi_gain hw hRH hC hc hc1 hγ0 hD hz hP (Pi y) hPi hhm hγ ha hCK hm1 hm2
  set M := m ^ (rP P1 - 2) with hM
  set g := gainC d C c P1 with hg
  set Λ := 2 * (CK * (d : ℝ)) ^ 2 with hΛ
  have hm0 : a ≤ m := le_trans (le_add_of_nonneg_right (nrm_nonneg (w := w) (Z y)))
    (lW_le_mW (w := w) (Z := Z) (a := a) y)
  have hM0 : 0 ≤ M := rpow_nonneg (ha.le.trans hm0) _
  have hMa : M ≤ a ^ (rP P1 - 2) := rpow_le_rpow_of_nonpos ha hm0 (by linarith)
  have hΛ0 : 0 ≤ Λ := by positivity
  set D2 := (R y).D (Z y) ^ 2 with hD2
  set Pn := nsq w (dg (Pi y) (Z y)) with hPn
  have hSp : SpN w R Z y = eSq w (R y) (Z y) (fun i => Z (y ++ [i])) + D2 := rfl
  have h1 : Λ * (DcoefC d C c P1 * D2 + 2 * Pn) ≤
      Λ * (DcoefC d C c P1 + 2 * PPi) * D2 + 2 * Λ * PPi * I y := by
    have := mul_le_mul_of_nonneg_left hPiI (by positivity : (0 : ℝ) ≤ 2 * Λ)
    nlinarith
  have h2 : M * (Λ * (DcoefC d C c P1 * D2 + 2 * Pn)) ≤
      M * (Λ * (DcoefC d C c P1 + 2 * PPi) * D2 + 2 * Λ * PPi * I y) :=
    mul_le_mul_of_nonneg_left h1 hM0
  have h3 : M * (2 * Λ * PPi * I y) ≤ a ^ (rP P1 - 2) * (2 * Λ * PPi * I y) :=
    mul_le_mul_of_nonneg_right hMa (by positivity)
  have e4 : 4 * (CK * d) ^ 2 * PPi * a ^ (rP P1 - 2) * I y =
      a ^ (rP P1 - 2) * (2 * Λ * PPi * I y) := by rw [hΛ]; ring
  have e5 : rbD d C c P1 CK PPi = Λ * (DcoefC d C c P1 + 2 * PPi) + g / 2 := by
    rw [rbD, hΛ, hg]
  rw [e4, e5, hSp]
  linarith

/-- **(eq:rbound)** (B4.1.12). -/
theorem rbound (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3)
    {P1 : ℕ} (hP : 4 ≤ P1) (hγ : 24576 * C ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ c)
    (Pi : Word d → ι → ℝ) (I : Word d → ℝ) {CK PPi : ℝ} (hCK : 1 ≤ CK) (hPPi : 0 ≤ PPi)
    (hrow : ∀ x : Word d, x.length < n → stop (v ++ x) = false →
      (∀ y, Pi (v ++ x) y = 0 ∨ Pi (v ++ x) y = 1) ∧
      (∀ y, Pi (v ++ x) y = 0 → (∑ i, (R (v ++ x)).K i y ^ P1) / d ≤ 1) ∧
      (∀ i u, nrm w ((R (v ++ x)).op i u) ≤ CK * nrm w u) ∧
      0 ≤ I (v ++ x) ∧
      nsq w (dg (Pi (v ++ x)) (Z (v ++ x))) ≤
        PPi * ((R (v ++ x)).D (Z (v ++ x)) ^ 2 + I (v ++ x)))
    (hβ : rbD d C c P1 CK PPi * betaW d C c γ K ≤ gainC d C c P1 / 4)
    {a : ℝ} (ha : 0 < a) :
    tS stop (fun y => mW w Z a y ^ (rP P1 - 2) * SpN w R Z y) v n ≤
      rbConst d C c P1 CK PPi *
        (tE stop (fun y => nrm w (Z y) ^ rP P1) v n + a ^ (rP P1 - 2) * tS stop I v n) := by
  have hw := h.w_nonneg
  obtain ⟨hq1, hq1r, hr2, -⟩ := exps_P1 hP
  have hr1 : 1 ≤ rP P1 := by linarith
  set r := rP P1 with hr
  set g := gainC d C c P1 with hg
  have hg0 : 0 < g := gainC_pos hC hc hP
  have hg1 : g ≤ 1 := gainC_le_one hC hc hc1 hP
  set P4 := 4 * (CK * (d : ℝ)) ^ 2 * PPi with hP4
  have hP40 : 0 ≤ P4 := by positivity
  set φ : Word d → ℝ := fun y => phiF a r (nrm w (Z y)) with hφ
  set fS : Word d → ℝ := fun y => mW w Z a y ^ (r - 2) * SpN w R Z y with hfS
  set fD : Word d → ℝ := fun y => mW w Z a y ^ (r - 2) * (R y).D (Z y) ^ 2 with hfD
  -- rows
  have hrows : ∀ x : Word d, x.length < n → stop (v ++ x) = false →
      (fun y => g / 2 * fS y) (v ++ x) ≤
        (fun y => ((∑ i : Fin d, φ (y ++ [i])) / d - φ y) + rbD d C c P1 CK PPi * fD y +
          P4 * a ^ (r - 2) * I y) (v ++ x) := by
    intro x hx hs
    obtain ⟨hPi, hhm, hop, hI0, hPiI⟩ := hrow x hx hs
    exact rbound_row h hC hc hc1 hγ0 hP hγ Pi I hCK hPPi ha hx hs hPi hhm hop hI0 hPiI
  have hsum := tS_mono stop (f := fun y => g / 2 * fS y)
    (f' := fun y => ((∑ i : Fin d, φ (y ++ [i])) / d - φ y) + rbD d C c P1 CK PPi * fD y +
      P4 * a ^ (r - 2) * I y) (v := v) (n := n) hrows
  rw [tS_mul_left, tS_add, tS_add, tS_mul_left] at hsum
  have eI : tS stop (fun y => P4 * a ^ (r - 2) * I y) v n = P4 * a ^ (r - 2) * tS stop I v n :=
    tS_mul_left stop (P4 * a ^ (r - 2)) I v n
  rw [eI] at hsum
  have htel := tE_tel stop φ v n
  -- (eq:weighted)
  have hW := weighted (a := a) (r := r) h hC hc hc1 hγ0 hK hsmall ha hr1 hr2
  set L0 := lW w Z a v ^ (r - 2) * nsq w (Z v) with hL0
  set SS := tS stop fS v n with hSS
  set SD := tS stop fD v n with hSD
  set SI := tS stop I v n with hSI
  have hL00 : 0 ≤ L0 := mul_nonneg (rpow_nonneg (lW_pos ha v).le _) (nsq_nonneg hw _)
  have hSS0 : 0 ≤ SS := tS_nonneg' stop (fun y => mul_nonneg
    (rpow_nonneg (le_trans (lW_pos ha y).le (lW_le_mW y)) _)
    (add_nonneg (add_nonneg (div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _))
      (nsq_nonneg hw _)) (sq_nonneg _))) v n
  have hSI0 : 0 ≤ SI := tS_nonneg stop fun x hx hs => (hrow x hx hs).2.2.2.1
  have hβ0 : 0 ≤ rbD d C c P1 CK PPi := by
    unfold rbD; have := DcoefC_nonneg (d := d) hC hc P1; positivity
  have hDabs : rbD d C c P1 CK PPi * SD ≤ g / 4 * (L0 + SS) := by
    have h1 := mul_le_mul_of_nonneg_left hW hβ0
    have h2 := mul_le_mul_of_nonneg_right hβ (add_nonneg hL00 hSS0)
    calc rbD d C c P1 CK PPi * SD ≤ rbD d C c P1 CK PPi * (betaW d C c γ K * (L0 + SS)) := h1
      _ = rbD d C c P1 CK PPi * betaW d C c γ K * (L0 + SS) := by ring
      _ ≤ g / 4 * (L0 + SS) := h2
  -- initial term
  have hφv : L0 / 2 ≤ φ v := by
    have := phi_lower (r := r) ha (nrm_nonneg (w := w) (Z v)) hr1 hr2
    rw [hφ, hL0, lW, ← nrm_sq hw]
    linarith
  -- terminal term
  have hφσ : tE stop φ v n ≤ tE stop (fun y => nrm w (Z y) ^ r) v n :=
    tE_mono stop fun x _ _ => phi_le_rpow ha.le (nrm_nonneg _) (by linarith) hr2
  have hEr0 : 0 ≤ tE stop (fun y => nrm w (Z y) ^ r) v n :=
    tE_nonneg' stop (fun y => rpow_nonneg (nrm_nonneg _) _) v n
  have haI : 0 ≤ a ^ (r - 2) * SI := mul_nonneg (rpow_nonneg ha.le _) hSI0
  -- combine: `(g/4) SS ≤ E‖Z_σ‖^r + P4 a^{r−2} SI`
  have hmain : g / 4 * SS ≤ tE stop (fun y => nrm w (Z y) ^ r) v n + P4 * (a ^ (r - 2) * SI) := by
    have hgL : g / 4 * L0 ≤ L0 / 2 := by nlinarith
    have : P4 * a ^ (r - 2) * SI = P4 * (a ^ (r - 2) * SI) := by ring
    linarith
  have hfin : SS ≤ 4 / g * (tE stop (fun y => nrm w (Z y) ^ r) v n + P4 * (a ^ (r - 2) * SI)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]; linarith
  have hP4' : P4 * (a ^ (r - 2) * SI) ≤ P4 * (tE stop (fun y => nrm w (Z y) ^ r) v n +
      a ^ (r - 2) * SI) := mul_le_mul_of_nonneg_left (by linarith) hP40
  have hrb : rbConst d C c P1 CK PPi = 4 / g * (1 + P4) := by rw [rbConst, hg, hP4]
  rw [hrb]
  have h4g : 0 ≤ 4 / g := by positivity
  calc SS ≤ 4 / g * (tE stop (fun y => nrm w (Z y) ^ r) v n + P4 * (a ^ (r - 2) * SI)) := hfin
    _ ≤ 4 / g * ((1 + P4) * (tE stop (fun y => nrm w (Z y) ^ r) v n + a ^ (r - 2) * SI)) := by
        apply mul_le_mul_of_nonneg_left _ h4g; nlinarith
    _ = _ := by ring

/-- A sufficient explicit smallness condition for the absorption hypothesis `hβ` of `rbound`:
`(K+1)² γ² · rbD · ((8 + 128 A₂ + 16 d) · 2A₂ + 4d) ≤ g/4`. -/
lemma hβ_of_small (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) {K P1 : ℕ} {CK PPi : ℝ}
    (hβ0 : 0 ≤ rbD d C c P1 CK PPi)
    (h : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (rbD d C c P1 CK PPi *
      ((8 + 128 * A2 C c + 16 * d) * (2 * A2 C c) + 4 * d)) ≤ gainC d C c P1 / 4) :
    rbD d C c P1 CK PPi * betaW d C c γ K ≤ gainC d C c P1 / 4 := by
  have hA := A2_ge hC hc hc1
  have hK1 : 1 ≤ ((K : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb : betaW d C c γ K ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 *
      ((8 + 128 * A2 C c + 16 * d) * (2 * A2 C c) + 4 * d) := by
    unfold betaW
    have h4 : 4 * d * γ ^ 2 ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (4 * d) := by
      have := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ 4 * d * γ ^ 2)
      linarith
    nlinarith
  calc rbD d C c P1 CK PPi * betaW d C c γ K ≤ rbD d C c P1 CK PPi * (((K : ℝ) + 1) ^ 2 * γ ^ 2 *
        ((8 + 128 * A2 C c + 16 * d) * (2 * A2 C c) + 4 * d)) := mul_le_mul_of_nonneg_left hb hβ0
    _ = _ := by ring
    _ ≤ _ := h

end CriticalCounting.Walks.Prop31.Moment
