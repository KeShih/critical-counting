import CriticalCounting.Walks.HardCore.CompleteRidge
import CriticalCounting.Walks.HardCore.CompleteTrue

/-!
# Walks/HardCore/CompleteLevel: the residuals of the check with auxiliary references, (3.12)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Why a small trial succeeds":

> Thus with `l ≥ h` polynomially large in the same logarithm, each of these functions has a
> reference of order `l`, true error at most `τ/(1+A_h)` and coefficient sum at most `2^l τ`. The
> required precision uses `A_h`, fixed before choosing `l`. For predictions with coefficient sums
> at most `A_h` and true errors at most `b` against `F(y), y_i`, these auxiliary references give
>   `m_{µ_t}, m_{ν_t} = O_Δ(τ + b)`.                                                     (3.12)
> Indeed in (3.8) replace the auxiliary references by their true values first. Their precision
> covers multiplication by `x_i`, of modulus at most `A_h`. Now replace the predictions by the true
> angles, using boundedness of the true intermediate values. Transfer the resulting norm bound by
> (3.5).
> ... There are `O_Δ(J)` auxiliary functions, each with reference penalty at most `τ²` in (3.10).

## Formalization (one directed query `(P, s)`, one depth `t`)

* `Ut P s m b₀ t i j w = uT m b₀ (y(w)) i j` (the true intermediates along the history, `y(w)` the
  child angles), `Xt P s t i w` (the true `x = (y, Y_t)`), `trueRes` (the true residual).
* `l2_trueRes_le`: `‖E_{i,j}(true)‖_{µ_t} ≤ 16 τ` for `j < J` (from `abs_rowRes_uT_le`, since on
  live histories `Y_t = F(y)`).
* `resE_decomp`: the exact pointwise decomposition of a residual `E_{i,j}` of (3.8) with
  predictions `p, pn` and auxiliaries `c` into the true residual, the auxiliary errors
  `δ = u − u(true)` and the prediction error `x̂ − x`.
* `l2_resE_mu_le` (**(3.12) in `µ_t`**): if `|x̂| ≤ A`, every auxiliary error is `≤ η` in `µ_t`
  and `|u(true)| ≤ M` then `‖E_{i,j}‖_{µ_t} ≤ 16τ + (2 + A) η + M ‖x̂_i − x_i‖_{µ_t}`.
* `l2_resE_nu_le` (**(3.12) in `ν_t`**, by (3.5)): `‖E_{i,j}‖_{ν_t} ≤ ‖E_{i,j}‖_{µ_t} + τ`.
* `checkObj_le` (**reference penalty**): if every residual is `≤ M` in `ν_t` and every unknown
  block has coefficient sum `≤ 2^l τ`, the objective (3.10) is `≤ (d+1) J (M² + τ²)`.
* Helpers: `l2_pull_le` (`‖pull_i g‖_{µ_t} ≤ √d ‖g‖_{µ_{t+1}}`, from (3.3)), `transfer_lin`
  ((3.5) for test combinations), `l1_sub_le`.

## Deviations

* The true residuals are `O(τ)` everywhere (not only in the last row) because of the choice of
  `b_i` with `sech` (see `CompleteTrue.lean`).  Constants are explicit: `16τ`, `2 + A`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The true intermediates along the history. -/
def Ut (m : ℕ) (b₀ : ℝ) (t : ℕ) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) : ℝ :=
  uT m b₀ (childAngles P s t w) i j

/-- The true `x = (y, Y_t)` along the history. -/
def Xt (t : ℕ) (i : Fin (d + 1)) (w : Word d t) : ℝ :=
  xVec P s (Hist.Y P s t) (Hist.Y P s (t + 1)) i w

/-- The true residual `E_{i,j}` along the history. -/
def trueRes (m : ℕ) (b₀ : ℝ) (t : ℕ) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) : ℝ :=
  rowRes d (fun k => Xt P s t k w) (fun k l => Ut P s m b₀ t k l w)
    (fun k => bT b₀ (childAngles P s t w) k) i j

/-! ### Generic helpers -/

lemma l1_sub_le {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    l1 (fun x => α x - β x) ≤ l1 α + l1 β := by
  unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun x _ => abs_sub _ _

lemma l1_add_le {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    l1 (fun x => α x + β x) ≤ l1 α + l1 β := by
  unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun x _ => abs_add_le _ _

lemma OrderLE.sub' {t h : ℕ} {c e : Pat V d t → ℝ} (hc : OrderLE h c) (he : OrderLE h e) :
    OrderLE h (fun x => c x - e x) := fun x hx => by simp [hc x hx, he x hx]

lemma l2_sq_le_of_le {Ω : Type*} [Fintype Ω] {ω f : Ω → ℝ} {a : ℝ} (h : l2 ω f ≤ a) :
    l2 ω f ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (l2_nonneg _ _) h 2

/-- `‖pull_i g‖_{µ_t} ≤ √d ‖g‖_{µ_{t+1}}` (from (3.3)). -/
lemma l2_pull_le (hd : 0 < d) {t : ℕ} (g : Word d (t + 1) → ℝ) (i : Fin d) :
    l2 (Hist.mu P s t) (Hist.pull P s i g) ≤ √(d : ℝ) * l2 (Hist.mu P s (t + 1)) g := by
  have hp := Hist.push P s hd g
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : l2 (Hist.mu P s t) (Hist.pull P s i g) ^ 2
      ≤ ∑ k, l2 (Hist.mu P s t) (Hist.pull P s k g) ^ 2 :=
    single_le_sum (f := fun k => l2 (Hist.mu P s t) (Hist.pull P s k g) ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ i)
  have h2 : ∑ k, l2 (Hist.mu P s t) (Hist.pull P s k g) ^ 2
      = d * l2 (Hist.mu P s (t + 1)) g ^ 2 := by
    rw [← hp]; field_simp
  rw [← sqrt_sq (l2_nonneg _ _), ← sqrt_sq (l2_nonneg _ g), ← sqrt_mul hd0.le]
  exact sqrt_le_sqrt (h1.trans h2.le)

/-- (3.5) for a test combination with coefficient sum `≤ B ≤ R`, `R √ζ ≤ τ`. -/
lemma transfer_lin {t l : ℕ} {μ ν : Word d t → ℝ} (hμ : ∀ w, 0 ≤ μ w) (hν : ∀ w, 0 ≤ ν w)
    {ζ τ R B : ℝ} (hM : MomentMatch P s t l μ ν ζ) (hBR : B ≤ R) (hRζ : R * √ζ ≤ τ)
    {f : Word d t → ℝ} (hf : IsLin (testVal P s (t := t) (l := l)) B f) :
    l2 μ f ≤ l2 ν f + τ ∧ l2 ν f ≤ l2 μ f + τ := by
  classical
  have hpc := hf.isPairComb (fun w => testVal_test0 P s (t := t) (l := l) w)
  have h := norm_transfer hμ hν hM hpc
  have hB : B * √ζ ≤ τ := (mul_le_mul_of_nonneg_right hBR (sqrt_nonneg _)).trans hRζ
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

/-! ### The true residuals -/

lemma Xt_live (hd : 2 ≤ d) (hs : P.Good s) {t : ℕ} {w : Word d t}
    (hw : (P.runF s t w).isSome) : (fun k => Xt P s t k w) = xT (childAngles P s t w) := by
  funext k
  unfold Xt xVec xT
  split_ifs
  · rfl
  · rw [Hist.Y_eq_angF P s hd hs hw]; rfl

/-- `‖E_{i,j}(true)‖_{µ_t} ≤ 16 τ` for `j < J`. -/
theorem l2_trueRes_le (hd : 2 ≤ d) (hs : P.Good s) {m : ℕ} {τ : ℝ} (hm : OrderOK m τ)
    {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ) (t : ℕ)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < 2 * m + 1) :
    l2 (Hist.mu P s t) (trueRes P s m b₀ t i j) ≤ 16 * τ := by
  have hτ := hm.tau_pos
  have hμ := Hist.mu_nonneg P s t
  refine (l2_le_of_abs_le hμ (c := 16 * τ) (by positivity) fun w hw => ?_).trans ?_
  · have hlive : (P.runF s t w).isSome := by
      by_contra h
      exact hw ((Hist.mu_eq_zero_iff P s (by omega)).mpr (by simpa using h))
    unfold trueRes
    rw [Xt_live P s hd hs hlive]
    exact abs_rowRes_uT_le hd hm hb0 hb1 hb2 (childAngles_mem_realBox P s hd hs w) i hj
  · have h1 : √(∑ w, Hist.mu P s t w) ≤ 1 := by
      rw [sqrt_le_one]; exact Hist.sum_mu_le_one P s (by omega) t
    nlinarith [sqrt_nonneg (∑ w, Hist.mu P s t w)]

/-! ### The decomposition of a residual -/

/-- The auxiliary error `δ_{i,j} = u_{i,j} − u_{i,j}(true)`. -/
def auxErr (J : ℕ) (m : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ)
    (w : Word d t) : ℝ :=
  auxU P s J b₀ c i j w - Ut P s m b₀ t i j w

/-- The error of the inhomogeneous term: `δ_{i+1,0}` on even `j` of rows `i < d`, else `0`. -/
def zErr (J : ℕ) (m : ℕ) (b₀ : ℝ) {t : ℕ} (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ)
    (w : Word d t) : ℝ :=
  if h : (i : ℕ) < d then (if Even j then auxErr P s J m b₀ c ⟨(i : ℕ) + 1, by omega⟩ 0 w else 0)
  else 0

/-- **Pointwise decomposition** of a residual of (3.8). -/
lemma resE_decomp (m : ℕ) (b₀ : ℝ) {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) :
    resE P s (2 * m + 1) b₀ p pn c i j w
      = trueRes P s m b₀ t i j w + auxErr P s (2 * m + 1) m b₀ c i j w
        - xVec P s p pn i w / ((j : ℝ) + 1) * auxErr P s (2 * m + 1) m b₀ c i (j + 1) w
        - (xVec P s p pn i w - Xt P s t i w) / ((j : ℝ) + 1) * Ut P s m b₀ t i (j + 1) w
        - zErr P s (2 * m + 1) m b₀ c i j w := by
  unfold resE trueRes rowRes auxErr zErr
  by_cases hi : (i : ℕ) < d
  · have hb : auxB P s (2 * m + 1) b₀ c ((i : ℕ) + 1) w
        = auxU P s (2 * m + 1) b₀ c ⟨(i : ℕ) + 1, by omega⟩ 0 w := by
      simp [auxB, show (i : ℕ) + 1 < d + 1 by omega]
    have hbt : bT b₀ (childAngles P s t w) ((i : ℕ) + 1)
        = Ut P s m b₀ t ⟨(i : ℕ) + 1, by omega⟩ 0 w := by
      simp [Ut, uT_zero]
    simp only [hi, if_true, dif_pos, hb, hbt, auxErr]
    split_ifs <;> ring
  · simp only [hi, if_false, dif_neg, not_false_eq_true]
    ring

/-- **(3.12) in `µ_t`.** -/
theorem l2_resE_mu_le (hd : 2 ≤ d) (hs : P.Good s) {m : ℕ} {τ : ℝ} (hm : OrderOK m τ)
    {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ) {t : ℕ}
    {p : Word d t → ℝ} {pn : Word d (t + 1) → ℝ} {c : AuxCoef V d t} {A η Mu : ℝ}
    (hA : 0 ≤ A) (hMu : 0 ≤ Mu) (hx : ∀ i w, |xVec P s p pn i w| ≤ A)
    (hδ : ∀ i j, j ≤ 2 * m + 1 → l2 (Hist.mu P s t) (auxErr P s (2 * m + 1) m b₀ c i j) ≤ η)
    (hU : ∀ i j w, j ≤ 2 * m + 1 → |Ut P s m b₀ t i j w| ≤ Mu)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < 2 * m + 1) :
    l2 (Hist.mu P s t) (resE P s (2 * m + 1) b₀ p pn c i j)
      ≤ 16 * τ + (2 + A) * η
        + Mu * l2 (Hist.mu P s t) (fun w => xVec P s p pn i w - Xt P s t i w) := by
  have hμ := Hist.mu_nonneg P s t
  set μ := Hist.mu P s t
  set T := trueRes P s m b₀ t i j
  set δ0 := auxErr P s (2 * m + 1) m b₀ c i j
  set δ1 := auxErr P s (2 * m + 1) m b₀ c i (j + 1)
  set ex : Word d t → ℝ := fun w => xVec P s p pn i w - Xt P s t i w
  set g := zErr P s (2 * m + 1) m b₀ c i j
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hpt : ∀ w, |resE P s (2 * m + 1) b₀ p pn c i j w|
      ≤ |(fun w => |T w| + |δ0 w| + A * |δ1 w| + Mu * |ex w| + |g w|) w| := by
    intro w
    rw [resE_decomp]
    have e1 : |xVec P s p pn i w / ((j : ℝ) + 1) * δ1 w| ≤ A * |δ1 w| := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (j : ℝ) + 1)]
      gcongr
      exact (div_le_self (abs_nonneg _) hj1).trans (hx i w)
    have e2 : |(xVec P s p pn i w - Xt P s t i w) / ((j : ℝ) + 1) * Ut P s m b₀ t i (j + 1) w|
        ≤ Mu * |ex w| := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (j : ℝ) + 1), mul_comm]
      gcongr
      · exact hU i (j + 1) w hj
      · exact div_le_self (abs_nonneg _) hj1
    have hnn : 0 ≤ |T w| + |δ0 w| + A * |δ1 w| + Mu * |ex w| + |g w| := by positivity
    rw [abs_of_nonneg hnn]
    calc _ ≤ |T w| + |δ0 w| + |xVec P s p pn i w / ((j : ℝ) + 1) * δ1 w|
          + |(xVec P s p pn i w - Xt P s t i w) / ((j : ℝ) + 1) * Ut P s m b₀ t i (j + 1) w|
          + |g w| := by
          have := abs_sub (T w + δ0 w - xVec P s p pn i w / ((j : ℝ) + 1) * δ1 w
            - (xVec P s p pn i w - Xt P s t i w) / ((j : ℝ) + 1) * Ut P s m b₀ t i (j + 1) w) (g w)
          have := abs_sub (T w + δ0 w - xVec P s p pn i w / ((j : ℝ) + 1) * δ1 w)
            ((xVec P s p pn i w - Xt P s t i w) / ((j : ℝ) + 1) * Ut P s m b₀ t i (j + 1) w)
          have := abs_sub (T w + δ0 w) (xVec P s p pn i w / ((j : ℝ) + 1) * δ1 w)
          have := abs_add_le (T w) (δ0 w)
          linarith
      _ ≤ _ := by linarith
  have hg : l2 μ g ≤ η := by
    by_cases hi : (i : ℕ) < d
    · by_cases he : Even j
      · have : g = auxErr P s (2 * m + 1) m b₀ c ⟨(i : ℕ) + 1, by omega⟩ 0 := by
          funext w; simp [g, zErr, hi, he]
        rw [this]; exact hδ _ 0 (by omega)
      · have : g = fun _ => 0 := by funext w; simp [g, zErr, hi, he]
        rw [this, l2_zero]; exact (l2_nonneg _ _).trans (hδ i j hj.le)
    · have : g = fun _ => 0 := by funext w; simp [g, zErr, hi]
      rw [this, l2_zero]; exact (l2_nonneg _ _).trans (hδ i j hj.le)
  refine (l2_mono hμ fun w _ => hpt w).trans ?_
  have hsum := l2_add_le hμ (fun w => |T w| + |δ0 w| + A * |δ1 w| + Mu * |ex w|) (fun w => |g w|)
  have hsum2 := l2_add_le hμ (fun w => |T w| + |δ0 w| + A * |δ1 w|) (fun w => Mu * |ex w|)
  have hsum3 := l2_add_le hμ (fun w => |T w| + |δ0 w|) (fun w => A * |δ1 w|)
  have hsum4 := l2_add_le hμ (fun w => |T w|) (fun w => |δ0 w|)
  have hT := l2_trueRes_le P s hd hs hm hb0 hb1 hb2 t i hj
  have hδ0 := hδ i j hj.le
  have hδ1 := hδ i (j + 1) hj
  rw [Check.l2_abs] at hsum4
  rw [Check.l2_abs] at hsum4
  rw [Check.l2_const_mul, Check.l2_abs, abs_of_nonneg hA] at hsum3
  rw [Check.l2_const_mul, Check.l2_abs, abs_of_nonneg hMu] at hsum2
  rw [Check.l2_abs] at hsum
  have hη : 0 ≤ η := (l2_nonneg _ _).trans hδ0
  have := mul_le_mul_of_nonneg_left hδ1 hA
  linarith

/-- **(3.12) in `ν_t`** (transfer by (3.5)). -/
theorem l2_resE_nu_le {m l : ℕ} {τ : ℝ} {b₀ Al R ζ : ℝ} (hb0 : |b₀| ≤ Al) (hA1 : 1 ≤ Al)
    (hR : (1 + Al) ^ 2 ≤ R) (hRζ : R * √ζ ≤ τ) {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} (hp : IsLin (testVal P s (t := t) (l := l)) Al p)
    (hpn : ∀ i, IsLin (testVal P s (t := t) (l := l)) Al (Hist.pull P s i pn))
    {c : AuxCoef V d t} (hc : ∀ i j, OrderLE l (c i j))
    (hcl : ∀ i j, IsBlock (2 * m + 1) i j → l1 (c i j) ≤ Al)
    {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (hM : MomentMatch P s t l (Hist.mu P s t) ν ζ)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < 2 * m + 1) :
    l2 ν (resE P s (2 * m + 1) b₀ p pn c i j)
      ≤ l2 (Hist.mu P s t) (resE P s (2 * m + 1) b₀ p pn c i j) + τ := by
  have hpc := (isPairComb_resE P s (by omega) hb0 hA1 hp hpn hc hcl i hj).mono hR
  have h := norm_transfer (Hist.mu_nonneg P s t) hν hM hpc
  have := (abs_le.mp h).1
  linarith

/-- **Reference penalty**: residuals `≤ M` in `ν` and blocks with coefficient sum `≤ 2^l τ` give
`checkObj ≤ (d+1) J (M² + τ²)`. -/
theorem checkObj_le {m l : ℕ} {b₀ τ M : ℝ} {t : ℕ} {p : Word d t → ℝ}
    {pn : Word d (t + 1) → ℝ} {ν : Word d t → ℝ} {c : AuxCoef V d t}
    (hres : ∀ i, ∀ j < 2 * m + 1, l2 ν (resE P s (2 * m + 1) b₀ p pn c i j) ≤ M)
    (hcl : ∀ i j, IsBlock (2 * m + 1) i j → l1 (c i j) ≤ 2 ^ l * τ) :
    checkObj P s (2 * m + 1) l b₀ p pn ν c ≤ (d + 1) * (2 * m + 1) * (M ^ 2 + τ ^ 2) := by
  unfold checkObj auxPen
  have h1 : ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1),
      l2 ν (resE P s (2 * m + 1) b₀ p pn c i j) ^ 2
      ≤ ∑ _i : Fin (d + 1), ∑ _j ∈ range (2 * m + 1), M ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j hj =>
      pow_le_pow_left₀ (l2_nonneg _ _) (hres i j (mem_range.mp hj)) 2
  have h2 : ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1),
      (if j = 0 ∧ (i : ℕ) = 0 then 0 else l2sq (c i j))
      ≤ ∑ _i : Fin (d + 1), ∑ _j ∈ range (2 * m + 1), (2 ^ l * τ) ^ 2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    split_ifs with h0
    · positivity
    · have hb : IsBlock (2 * m + 1) i j := ⟨mem_range.mp hj, fun hj0 hi => h0 ⟨hj0, hi⟩⟩
      have := sqrt_l2sq_le_l1 (c i j)
      have hl := hcl i j hb
      have hl0 : 0 ≤ l1 (c i j) := l1_nonneg _
      calc l2sq (c i j) = √(l2sq (c i j)) ^ 2 := (sq_sqrt (l2sq_nonneg _)).symm
        _ ≤ (2 ^ l * τ) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) (this.trans hl) 2
  simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul] at h1 h2
  have h22 : (2⁻¹ : ℝ) ^ (2 * l) * (2 ^ l * τ) ^ 2 = τ ^ 2 := by
    rw [inv_pow, pow_mul']; field_simp
  have h3 : (2⁻¹ : ℝ) ^ (2 * l) * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1),
      (if j = 0 ∧ (i : ℕ) = 0 then 0 else l2sq (c i j))
      ≤ (2⁻¹ : ℝ) ^ (2 * l) * (((d + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) * (2 ^ l * τ) ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : (2⁻¹ : ℝ) ^ (2 * l) * (((d + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) * (2 ^ l * τ) ^ 2))
      = ((d : ℝ) + 1) * (2 * m + 1) * τ ^ 2 := by
    rw [← h22]; push_cast; ring
  push_cast at h1 h3 e3 ⊢
  nlinarith

end CriticalCounting.Walks.HardCore
