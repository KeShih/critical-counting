import CriticalCounting.HardCore.Wiring.SpecProjection
import CriticalCounting.HardCore.Wiring.Readouts
import CriticalCounting.HardCore.Seeds.Reset

/-!
# The step inputs of §2 from the forecast estimate (deliverable (b))

Paper, §2: "Write `δ = e^{−L}`, let `p_t` be the coarse projection of `Y_t`, and let `q_i` be
`p_{t+1}` pulled through slot `i` (zero on failure). ... The projection `v_f` has coefficient
`ℓ¹` norm, hence sup norm, at most `(n + 2)^{C(h+1)}` ... Use the same law at precision `L′` ...
for a finer projection `w_f`. ... Both orders remain polynomial in `L`; henceforth `h` includes
both." and ("From Gram matching to a nonlinear identity") "Integrate the product Cauchy formula
for `F` and use linearity of the current projection, with the readouts extended by zero on
invalidity."

This file builds, for a good root `s` with injective ports, a horizon `H`, a test order `hT`
and every time `t < H`, the structure `Product.StepInputs` with

* records `P.SRecAll s H`, live law `μ = seedMu t`, the reset target `μ′ = seedTarget (t + 1)`
  (`Seeds/Reset.lean`), slots `seedPull`;
* base tests `recTest`: the indicators `D_{t′}(hT)` of all times `t′ ≤ H`, each read on the
  current seeds of a time-`t′` record (zero on other times), one index type `RIdx` for all times;
* the projections of `SpecProjection.lean`, computed under the original seed law at time `t`
  and lifted to `RIdx` (`liftC`): the current angle `cY`, the readout `s = √(Y(2 − Y))` (`cS`)
  and the contour readouts `R_i(x, ·)` (`cR`), at the coarse order `h` and the fine order `h′`;
* the forecast accuracies from `ForecastEstimate` at `(L, h)` and `(L′, h′)` with the common
  neighbourhood `Uread d` and bound `Bread d` (transfer to the record law: `l2_seedMu_le`; to the
  reset target: `seedTarget_forecast_norm`);
* `lin_p` and `cont_v` exactly, by linearity of the explicit projection, the product Cauchy
  formula and the Gibbs identity `Y = F(y)` at the seed level (`curAngle_live`);
* the coefficient bound `coefB` (deliverable (c), explicit and finite).

The remaining inputs of the step are hypotheses of `stepOfForecast`: Gram matching of the list
of the step under the empirical measure `ν` (`hgram`) and its mass bound (`hν1`).

## Deviations

* The coarse and fine projections are taken on the same test family `D(hT)`, `hT ≥ h, h′`
  ("henceforth `h` includes both").
* The coefficient bound is the explicit `coefB P s H h`; that it is `(n + 2)^{O_d(h+1)}` is
  `coefB_le` in `Budget.lean`.
* Mass bounds `m = M = 1` (the live law and the merged empirical measure are subprobabilities).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Finset Complex CriticalCounting.Nonlinear CriticalCounting.Product CriticalCounting.Seeds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-! ### Tests on records and lifted coefficients -/

/-- One index type for the tests of all times `t ≤ H`. -/
abbrev RIdx (H hT : ℕ) : Type := Σ t : Fin (H + 1), P.SeedTests s t hT

/-- The test `a = (t′, τ)` on records: `1_τ` of the current seeds of a time-`t′` record, zero on
records of other times. -/
def recTest {H hT : ℕ} (a : RIdx P s H hT) (ω : P.SRecAll s H) : ℝ :=
  if e : ω.1 = a.1 then
    testFn a.2.1 (cast (congrArg (fun i : Fin (H + 1) => P.Sd s i) e) ω.2.1)
  else 0

/-- Zero extension of time-`t` coefficients to `RIdx`. -/
def liftC {R : Type*} [Zero R] {H hT : ℕ} (c : ∀ t : ℕ, P.SeedTests s t hT → R) (t : ℕ)
    (a : RIdx P s H hT) : R :=
  if (a.1 : ℕ) = t then c a.1 a.2 else 0

lemma abs_recTest_le {H hT : ℕ} (a : RIdx P s H hT) (ω : P.SRecAll s H) :
    |recTest P s a ω| ≤ 1 := by
  unfold recTest
  split_ifs
  · rw [testFn_eq_ind]; split_ifs <;> norm_num
  · norm_num

lemma recTest_cur {H hT : ℕ} (a : RIdx P s H hT) (t : Fin (H + 1)) (σ : P.Sd s t)
    (ν ν' : Fin d → P.Sd s (t + 1)) :
    recTest P s a ⟨t, (σ, ν)⟩ = recTest P s a ⟨t, (σ, ν')⟩ := rfl

lemma fit_liftC {H hT : ℕ} (c : ∀ t : ℕ, P.SeedTests s t hT → ℝ) (t : Fin (H + 1))
    (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)) :
    fit (recTest P s) (liftC P s c t) ⟨t, (σ, ν)⟩
      = ∑ τ : P.SeedTests s t hT, c t τ * testFn τ.1 σ := by
  unfold fit
  rw [Fintype.sum_sigma, Finset.sum_eq_single t (fun b _ hb => ?_)
    (fun h0 => absurd (mem_univ _) h0)]
  · simp [liftC, recTest]
  · have hb' : (b : ℕ) ≠ (t : ℕ) := fun e => hb (Fin.ext e)
    simp [liftC, hb']

lemma cfit_liftC {H hT : ℕ} (c : ∀ t : ℕ, P.SeedTests s t hT → ℂ) (t : Fin (H + 1))
    (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)) :
    cfit (recTest P s) (liftC P s c t) ⟨t, (σ, ν)⟩
      = ∑ τ : P.SeedTests s t hT, c t τ * (testFn τ.1 σ : ℂ) := by
  unfold cfit
  rw [Fintype.sum_sigma, Finset.sum_eq_single t (fun b _ hb => ?_)
    (fun h0 => absurd (mem_univ _) h0)]
  · simp [liftC, recTest]
  · have hb' : (b : ℕ) ≠ (t : ℕ) := fun e => hb (Fin.ext e)
    simp [liftC, hb']

lemma sum_abs_liftC {H hT : ℕ} (c : ∀ t : ℕ, P.SeedTests s t hT → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t : Fin (H + 1), ∑ τ, |c t τ| ≤ B) (t : ℕ) :
    ∑ a : RIdx P s H hT, |liftC P s c t a| ≤ B := by
  rw [Fintype.sum_sigma]
  by_cases ht : t < H + 1
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (H + 1)) (fun b _ hb => ?_)
      (fun h0 => absurd (mem_univ _) h0)]
    · simpa [liftC] using hB ⟨t, ht⟩
    · have hb' : (b : ℕ) ≠ t := fun e => hb (Fin.ext e)
      simp [liftC, hb']
  · rw [Finset.sum_eq_zero]
    · exact hB0
    · intro b _
      have hb' : (b : ℕ) ≠ t := by have := b.isLt; omega
      simp [liftC, hb']

lemma cl1_liftC {H hT : ℕ} (c : ∀ t : ℕ, P.SeedTests s t hT → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t : Fin (H + 1), cl1 (c t) ≤ B) (t : ℕ) :
    cl1 (liftC P s (H := H) c t) ≤ B := by
  unfold cl1
  rw [Fintype.sum_sigma]
  by_cases ht : t < H + 1
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (H + 1)) (fun b _ hb => ?_)
      (fun h0 => absurd (mem_univ _) h0)]
    · simpa [liftC, cl1] using hB ⟨t, ht⟩
    · have hb' : (b : ℕ) ≠ t := fun e => hb (Fin.ext e)
      simp [liftC, hb']
  · rw [Finset.sum_eq_zero]
    · exact hB0
    · intro b _
      have hb' : (b : ℕ) ≠ t := by have := b.isLt; omega
      simp [liftC, hb']

/-! ### From the seed law to the record law -/

lemma nomSeedLaw_nonneg (t : ℕ) : ∀ j b, 0 ≤ P.nomSeedLaw (rootDart s) t j b :=
  fun j b => (Seeds.seedLaw_pos _ _ j b).le

lemma nomSeedLaw_sum (t : ℕ) : ∀ j, ∑ b, P.nomSeedLaw (rootDart s) t j b = 1 :=
  fun j => Seeds.sum_seedLaw _ _ j

lemma recLaw_nonneg' {H : ℕ} (ω : P.SRecAll s H) : 0 ≤ P.recLaw s ω := by
  unfold PortNumbering.recLaw
  refine mul_nonneg (mul_nonneg (pmass_nonneg (nomSeedLaw_nonneg P s _) _) ?_)
    (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
  split_ifs <;> norm_num

/-- Functions of the current seeds: the record-law norm is at most the seed-law norm (records
of zero mass are not constrained). -/
theorem l2_seedMu_le (hd : 1 ≤ d) {H : ℕ} (t : Fin (H + 1)) (F : P.SRecAll s H → ℂ)
    (g : P.Sd s t → ℂ)
    (hF : ∀ (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)),
      0 < P.recLaw s (H := H) ⟨t, (σ, ν)⟩ → F ⟨t, (σ, ν)⟩ = g σ) :
    l2 (P.seedMu s H t) F ≤ l2 (pmass (P.nomSeedLaw (rootDart s) t)) g := by
  unfold l2
  apply Real.sqrt_le_sqrt
  rw [P.sum_seedMu_slice s t (fun ω => ‖F ω‖ ^ 2)]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ P.wS s t σ := pmass_nonneg (nomSeedLaw_nonneg P s _) σ
  calc ∑ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨t, (σ, ν)⟩ * ‖F ⟨t, (σ, ν)⟩‖ ^ 2
      ≤ ∑ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨t, (σ, ν)⟩ * ‖g σ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ν _ => ?_
        rcases (recLaw_nonneg' P s (H := H) ⟨t, (σ, ν)⟩).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · rw [hF σ ν hpos]
    _ = P.wS s t σ * (if P.liveS s t σ = true then 1 else 0) * ‖g σ‖ ^ 2 := by
        rw [← Finset.sum_mul]
        congr 1
        have e : ∀ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨t, (σ, ν)⟩
            = (P.wS s t σ * (if P.liveS s t σ = true then 1 else 0))
              * ∏ k, P.kap s t σ k (ν k) := fun ν => rfl
        rw [Finset.sum_congr rfl fun ν _ => e ν, ← Finset.mul_sum, P.sum_prod_kap s hd t σ,
          mul_one]
    _ ≤ pmass (P.nomSeedLaw (rootDart s) t) σ * ‖g σ‖ ^ 2 := by
        have : P.wS s t σ = pmass (P.nomSeedLaw (rootDart s) t) σ := rfl
        rw [← this]
        split_ifs
        · rw [mul_one]
        · rw [mul_zero, zero_mul]; exact mul_nonneg hw (sq_nonneg _)

lemma sum_seedMu_le_one (hd : 1 ≤ d) (H t : ℕ) : ∑ ω, P.seedMu s H t ω ≤ 1 := by
  by_cases ht : t < H + 1
  · have h := P.sum_seedMu_slice s (⟨t, ht⟩ : Fin (H + 1)) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    calc ∑ σ : P.Sd s t, ∑ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨⟨t, ht⟩, (σ, ν)⟩
        = ∑ σ : P.Sd s t, P.wS s t σ * (if P.liveS s t σ = true then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have e : ∀ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨⟨t, ht⟩, (σ, ν)⟩
              = (P.wS s t σ * (if P.liveS s t σ = true then 1 else 0))
                * ∏ k, P.kap s t σ k (ν k) := fun ν => rfl
          rw [Finset.sum_congr rfl fun ν _ => e ν, ← Finset.mul_sum, P.sum_prod_kap s hd t σ,
            mul_one]
      _ ≤ ∑ σ : P.Sd s t, P.wS s t σ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hw : 0 ≤ P.wS s t σ := pmass_nonneg (nomSeedLaw_nonneg P s _) σ
          split_ifs <;> simp [hw]
      _ = 1 := P.sum_wS s t
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro ω _
      have : (ω.1 : ℕ) ≠ t := by have := ω.1.isLt; omega
      simp [PortNumbering.seedMu, this]

/-! ### Seed-level functions and the Gibbs identity -/

/-- The current angle as a function of the seeds at time `t`. -/
def fY (t : ℕ) (σ : P.Sd s t) : ℝ := P.curAngle G (lamC d) s t (P.Xs s t σ)

/-- The readout `s = √(Y(2 − Y))` as a function of the seeds. -/
def fS (t : ℕ) (σ : P.Sd s t) : ℝ := Real.sqrt (fY P s t σ * (2 - fY P s t σ))

/-- The contour readout `R_i(x, y)` of the child angles (zero on invalidity). -/
def fR (t : ℕ) (i : ℕ) (x : Fin d → ℂ) (σ : P.Sd s t) : ℂ :=
  P.readoutVal G (lamC d) s t (readoutFn d i x) (P.Xs s t σ)

lemma curAngle_mem (hd : 2 ≤ d) (hs : P.Good s) (t : ℕ) (p : ℕ → NState V d) :
    P.curAngle G (lamC d) s t p ∈ Set.Icc (0 : ℝ) 2 := by
  unfold PortNumbering.curAngle
  have h := P.stAngle_mem hd (o := P.histOf s p t) fun s' h => (P.histOf_card hs p t h).1
  exact ⟨h.1, h.2⟩

lemma childAngle_mem (hd : 2 ≤ d) (t : ℕ) (p : ℕ → NState V d) (k : Fin d) :
    P.childAngle G (lamC d) s t p k ∈ Set.Icc (0 : ℝ) 2 := by
  unfold PortNumbering.childAngle
  have h := P.stAngle_mem hd (o := (P.histOf s p t).bind fun st => P.child st k) (by
    intro s' hs'
    rcases e : P.histOf s p t with _ | st
    · rw [e] at hs'; simp at hs'
    · rw [e] at hs'; exact P.child_good hs')
  exact ⟨h.1, h.2⟩

lemma curAngle_live (hd : 2 ≤ d) (hs : P.Good s) (t : ℕ) (p : ℕ → NState V d)
    {st : HState V d} (h : P.histOf s p t = some st) :
    P.curAngle G (lamC d) s t p = angF (lamC d) (fun k => P.childAngle G (lamC d) s t p k) := by
  unfold PortNumbering.curAngle PortNumbering.childAngle
  rw [h]
  simp only [PortNumbering.stAngle, Option.bind_some]
  exact P.gibbs (lamC_pos hd).le (P.histOf_card hs p t h).1

lemma curAngle_dead (t : ℕ) (p : ℕ → NState V d) (h : P.histOf s p t = none) :
    P.curAngle G (lamC d) s t p = 0 := by
  unfold PortNumbering.curAngle; rw [h]; rfl

lemma readoutVal_dead (t : ℕ) (Gf : (Fin d → ℂ) → ℂ) (p : ℕ → NState V d)
    (h : P.histOf s p t = none) : P.readoutVal G (lamC d) s t Gf p = 0 := by
  unfold PortNumbering.readoutVal; rw [h]; rfl

lemma readoutVal_live (t : ℕ) (Gf : (Fin d → ℂ) → ℂ) (p : ℕ → NState V d)
    {st : HState V d} (h : P.histOf s p t = some st) :
    P.readoutVal G (lamC d) s t Gf p = Gf (fun k => (P.childAngle G (lamC d) s t p k : ℂ)) := by
  unfold PortNumbering.readoutVal; rw [h]; rfl

lemma fY_mem (hd : 2 ≤ d) (hs : P.Good s) (t : ℕ) (σ : P.Sd s t) :
    fY P s t σ ∈ Set.Icc (0 : ℝ) 2 := curAngle_mem P s hd hs t _

/-- The readout `s` is the analytic readout `√(F(y)(2 − F(y)))` of the child angles. -/
lemma fS_eq_readoutVal (hd : 2 ≤ d) (hs : P.Good s) (t : ℕ) (σ : P.Sd s t) :
    ((fS P s t σ : ℝ) : ℂ) = P.readoutVal G (lamC d) s t (sReadout d) (P.Xs s t σ) := by
  rcases h : P.histOf s (P.Xs s t σ) t with _ | st
  · rw [readoutVal_dead P s t _ _ h]
    unfold fS fY
    rw [curAngle_dead P s t _ h]
    simp
  · rw [readoutVal_live P s t _ _ h, sReadout_ofReal hd]
    unfold fS fY
    rw [curAngle_live P s hd hs t _ h]

lemma norm_fR_le (hd : 2 ≤ d) (t i : ℕ) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (σ : P.Sd s t) :
    ‖fR P s t i x σ‖ ≤ (8 * (d : ℝ)) ^ d := by
  unfold fR
  rcases h : P.histOf s (P.Xs s t σ) t with _ | st
  · rw [readoutVal_dead P s t _ _ h, norm_zero]; positivity
  · rw [readoutVal_live P s t _ _ h]
    exact norm_readoutFn_le hd hx i _ fun k => childAngle_mem P s hd t _ k

lemma continuousOn_fR (hd : 2 ≤ d) (t : ℕ) (σ : P.Sd s t) :
    ContinuousOn (fun x => fR P s t 0 x σ) (bdryPi (corner0 d) (corner1 d) d) := by
  unfold fR
  rcases h : P.histOf s (P.Xs s t σ) t with _ | st
  · simp_rw [readoutVal_dead P s t _ _ h]
    exact continuousOn_const
  · simp_rw [readoutVal_live P s t _ _ h]
    exact continuousOn_readoutFn_zero hd _ fun k => childAngle_mem P s hd t _ k

/-- The contour formula on the seeds: `(2πi)^{−d} ∮ F(z) R_0(z, y) dz = Y` (both sides zero on
invalidity). -/
lemma iterRect_fR (hd : 2 ≤ d) (hs : P.Good s) (t : ℕ) (σ : P.Sd s t) :
    ((2 * Real.pi * I) ^ d)⁻¹ * iterRect (corner0 d) (corner1 d) d
      (fun x => angFc (lamC d) x * fR P s t 0 x σ) = (fY P s t σ : ℂ) := by
  unfold fR fY
  rcases h : P.histOf s (P.Xs s t σ) t with _ | st
  · simp_rw [readoutVal_dead P s t _ _ h, mul_zero]
    rw [iterRect_zero_fun, mul_zero, curAngle_dead P s t _ h, Complex.ofReal_zero]
  · simp_rw [readoutVal_live P s t _ _ h]
    rw [angF_eq_iterRect_readoutFn hd _ fun k => childAngle_mem P s hd t _ k,
      curAngle_live P s hd hs t _ h]

/-! ### The projection coefficients and their bounds -/

/-- Coefficients of the projection of the current angle (order `h`, on `D(hT)`). -/
def cY (h hT t : ℕ) (τ : P.SeedTests s t hT) : ℝ :=
  projR (P.nomSeedLaw (rootDart s) t) h (fY P s t) τ.1

/-- Coefficients of the projection of the readout `s`. -/
def cS (h hT t : ℕ) (τ : P.SeedTests s t hT) : ℝ :=
  projR (P.nomSeedLaw (rootDart s) t) h (fS P s t) τ.1

/-- Coefficients of the projection of the contour readout `R_i(x, ·)`. -/
def cR (h hT t i : ℕ) (x : Fin d → ℂ) (τ : P.SeedTests s t hT) : ℂ :=
  projC (P.nomSeedLaw (rootDart s) t) h (fR P s t i x) τ.1

/-- The coefficient budgets of all times `t ≤ H`. -/
def tBudget (H h : ℕ) : ℝ :=
  ∑ t : Fin (H + 1),
    specBudget (2 ^ PortNumbering.padExp (t : ℕ)) (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h

/-- **The explicit coefficient bound** (deliverable (c)): `((8d)^d + 2) · Σ_{t ≤ H} budget + 1`. -/
def coefB (H h : ℕ) : ℝ := ((8 * (d : ℝ)) ^ d + 2) * tBudget P s H h + 1

lemma tBudget_nonneg (H h : ℕ) : 0 ≤ tBudget P s H h :=
  Finset.sum_nonneg fun _ _ => specBudget_nonneg _ _ _

lemma one_le_coefB (H h : ℕ) : 1 ≤ coefB P s H h := by
  have := tBudget_nonneg P s H h
  unfold coefB
  have : 0 ≤ ((8 * (d : ℝ)) ^ d + 2) * tBudget P s H h := by positivity
  linarith

lemma budget_le_coefB {H : ℕ} (h : ℕ) (t : Fin (H + 1)) {Bf : ℝ}
    (hBf : Bf ≤ (8 * (d : ℝ)) ^ d + 2) :
    Bf * specBudget (2 ^ PortNumbering.padExp (t : ℕ)) (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h
      ≤ coefB P s H h := by
  have h1 : specBudget (2 ^ PortNumbering.padExp (t : ℕ)) (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h
      ≤ tBudget P s H h :=
    Finset.single_le_sum (f := fun t : Fin (H + 1) =>
      specBudget (2 ^ PortNumbering.padExp (t : ℕ)) (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h)
      (fun _ _ => specBudget_nonneg _ _ _) (mem_univ t)
  have h0 := specBudget_nonneg (2 ^ PortNumbering.padExp (t : ℕ))
    (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h
  have hB0 := tBudget_nonneg P s H h
  unfold coefB
  have := mul_le_mul hBf h1 h0 (by positivity)
  linarith

lemma sum_abs_cY_le (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (h hT : ℕ) (t : Fin (H + 1)) :
    ∑ τ, |cY P s h hT t τ| ≤ coefB P s H h := by
  have h8 : (0 : ℝ) ≤ (8 * (d : ℝ)) ^ d := by positivity
  refine (sum_abs_projR_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) h hT
    (f := fY P s t) (Bf := 2) fun σ => ?_).trans (budget_le_coefB P s h t (by linarith))
  have := fY_mem P s hd hs t σ
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma sum_abs_cS_le {H : ℕ} (h hT : ℕ) (t : Fin (H + 1)) :
    ∑ τ, |cS P s h hT t τ| ≤ coefB P s H h := by
  have h8 : (0 : ℝ) ≤ (8 * (d : ℝ)) ^ d := by positivity
  refine (sum_abs_projR_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) h hT
    (f := fS P s t) (Bf := 1) fun σ => ?_).trans (budget_le_coefB P s h t (by linarith))
  unfold fS
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  nlinarith [sq_nonneg (fY P s t σ - 1)]

lemma cl1_cR_le (hd : 2 ≤ d) {H : ℕ} (h hT : ℕ) (t : Fin (H + 1)) (i : ℕ)
    {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) :
    cl1 (cR P s h hT t i x) ≤ coefB P s H h :=
  (cl1_projC_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) h hT
    (f := fR P s t i x) (Bf := (8 * (d : ℝ)) ^ d) fun σ => norm_fR_le P s hd t i hx σ).trans
    (budget_le_coefB P s h t (by linarith))

/-! ### Forecast accuracies on the record law -/

section Forecasts

variable {L : ℝ} {h hT : ℕ} {U : Set (Fin d → ℂ)} {Bu : ℝ}

/-- The current-angle forecast on records at any time `t ≤ H`. -/
theorem forecastY_rec (hFE : P.ForecastEstimate s L h U Bu) (hh : h ≤ hT) (hd1 : 1 ≤ d)
    {H : ℕ} (t : ℕ) (ht : t ≤ H) :
    wnorm (P.seedMu s H t) (fun ω => fit (recTest P s (hT := hT)) (liftC P s (cY P s h hT) t) ω
      - P.Yseed G s (lamC d) H ω) ≤ Real.exp (-L) := by
  have hproj := wnorm_projR_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) hh (fY P s t)
    (hFE t).1
  refine le_trans ?_ hproj
  rw [← l2_ofReal, ← l2_ofReal]
  refine l2_seedMu_le P s hd1 (⟨t, by omega⟩ : Fin (H + 1)) _ _ fun σ ν _ => ?_
  simp only
  congr 2
  exact fit_liftC P s _ (⟨t, by omega⟩ : Fin (H + 1)) σ ν

/-- The readout `s` on records at any time `t ≤ H`. -/
theorem forecastS_rec (hd : 2 ≤ d) (hs : P.Good s)
    (hFE : P.ForecastEstimate s L h (Uread d) (Bread d)) (hh : h ≤ hT)
    {H : ℕ} (t : ℕ) (ht : t ≤ H) :
    wnorm (P.seedMu s H t) (fun ω => fit (recTest P s (hT := hT)) (liftC P s (cS P s h hT) t) ω
      - sAng (P.Yseed G s (lamC d) H) ω) ≤ Real.exp (-L) := by
  have hA := (hFE t).2 (sReadout d) (sReadout_mem hd)
  have hfun : (fun σ => P.readoutVal G (lamC d) s t (sReadout d) (P.nomDecode (rootDart s) t σ))
      = fun σ => ((fS P s t σ : ℝ) : ℂ) := by
    funext σ; exact (fS_eq_readoutVal P s hd hs t σ).symm
  rw [hfun] at hA
  have hproj := wnorm_projR_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) hh (fS P s t) hA
  refine le_trans ?_ hproj
  rw [← l2_ofReal, ← l2_ofReal]
  refine l2_seedMu_le P s (by omega) (⟨t, by omega⟩ : Fin (H + 1)) _ _ fun σ ν _ => ?_
  simp only
  congr 2
  exact fit_liftC P s _ (⟨t, by omega⟩ : Fin (H + 1)) σ ν

/-- On positive-mass records the pulled angles are the child angles of the seeds. -/
lemma pullFn_Yseed (hd1 : 1 ≤ d) (hinj : P.PortInj) {H : ℕ} {ω : P.SRecAll s H}
    (hpos : 0 < P.recLaw s ω) (ht : (ω.1 : ℕ) < H) (k : Fin d) :
    pullFn (P.seedPull s H) (P.Yseed G s (lamC d) H) k ω
      = P.childAngle G (lamC d) s ω.1 (P.Xs s ω.1 ω.2.1) k := by
  have hlive := P.recLaw_pos_live s hpos
  unfold PortNumbering.liveS at hlive
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
  simp only [PortNumbering.childAngle, hst, Option.bind_some, pullFn, PortNumbering.seedPull]
  by_cases hk : P.liveK s ω.1 ω.2.1 k = true
  · rw [dif_pos ⟨ht, hk⟩]
    simp only [PortNumbering.Yseed, PortNumbering.curAngle]
    rw [P.histOf_next s hinj hd1 hst k (P.recLaw_pos_next s hpos hk)]
  · rw [dif_neg (fun e => hk e.2)]
    unfold PortNumbering.liveK at hk
    rw [hst] at hk
    simp only [Option.bind_some] at hk
    rcases hc : P.child st k with _ | st'
    · rfl
    · rw [hc] at hk; simp at hk

/-- The contour readouts on records at times `t < H`. -/
theorem forecastR_rec (hd : 2 ≤ d) (hinj : P.PortInj)
    (hFE : P.ForecastEstimate s L h (Uread d) (Bread d)) (hh : h ≤ hT)
    {H : ℕ} (t : ℕ) (ht : t < H) {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d)
    (i : ℕ) :
    l2 (P.seedMu s H t) (fun ω => cfit (recTest P s (hT := hT))
        (liftC P s (fun t' => cR P s h hT t' i x) t) ω
      - exactReadout (childAng (P.seedPull s H) (P.Yseed G s (lamC d) H)) i x ω)
      ≤ Real.exp (-L) := by
  have hA := (hFE t).2 (readoutFn d i x) (readoutFn_mem hd hx i)
  have hproj := l2_projC_le (nomSeedLaw_nonneg P s t) (nomSeedLaw_sum P s t) hh
    (fR P s t i x) hA
  refine le_trans ?_ hproj
  refine l2_seedMu_le P s (by omega) (⟨t, by omega⟩ : Fin (H + 1)) _ _ fun σ ν hpos => ?_
  simp only
  rw [show cfit (recTest P s (hT := hT)) (liftC P s (fun t' => cR P s h hT t' i x) t)
      ⟨⟨t, by omega⟩, (σ, ν)⟩ = cfit (fun τ : P.SeedTests s t hT => testFn τ.1)
        (fun τ => projC (P.nomSeedLaw (rootDart s) t) h (fR P s t i x) τ.1) σ from
    cfit_liftC P s _ (⟨t, by omega⟩ : Fin (H + 1)) σ ν]
  congr 1
  rw [exactReadout_eq_readoutFn]
  have hlive := P.recLaw_pos_live s hpos
  unfold PortNumbering.liveS at hlive
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
  unfold fR
  rw [readoutVal_live P s t _ _ hst]
  congr 1
  funext k
  unfold childAng
  rw [pullFn_Yseed P s (by omega) hinj hpos ht k]

end Forecasts

/-! ### The step inputs -/

lemma Yseed_mem (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (ω : P.SRecAll s H) :
    P.Yseed G s (lamC d) H ω ∈ Set.Icc (0 : ℝ) 2 :=
  curAngle_mem P s hd hs _ _

/-- **Linearity of the current projection** (`lin_p`): the projection coefficients of the
current angle are the contour integrals of those of the readouts `R_0(z, ·)`. -/
lemma lin_cY (hd : 2 ≤ d) (hs : P.Good s) (h hT t : ℕ) (τ : P.SeedTests s t hT) :
    ((cY P s h hT t τ : ℝ) : ℂ) = ((2 * Real.pi * I) ^ d)⁻¹ *
      iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * cR P s h hT t 0 x τ) := by
  have hL : ((cY P s h hT t τ : ℝ) : ℂ)
      = ∑ σ, ((signCount (2 ^ PortNumbering.padExp t) h (specDom τ.1)
          * specKer (P.nomSeedLaw (rootDart s) t) τ.1 σ : ℝ) : ℂ) * (fY P s t σ : ℂ) := by
    unfold cY
    rw [← projC_ofReal, projC_eq_sum]
  have hR : ∀ x, angFc (lamC d) x * cR P s h hT t 0 x τ
      = ∑ σ, ((signCount (2 ^ PortNumbering.padExp t) h (specDom τ.1)
          * specKer (P.nomSeedLaw (rootDart s) t) τ.1 σ : ℝ) : ℂ)
          * (angFc (lamC d) x * fR P s t 0 x σ) := by
    intro x
    unfold cR
    rw [projC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hsum := iterRect_sum (z := corner0 d) (w := corner1 d) (d := d) univ
    (fun σ x => ((signCount (2 ^ PortNumbering.padExp t) h (specDom τ.1)
          * specKer (P.nomSeedLaw (rootDart s) t) τ.1 σ : ℝ) : ℂ)
          * (angFc (lamC d) x * fR P s t 0 x σ))
    (fun σ _ => continuousOn_const.mul
      ((continuousOn_angFc_bdry hd).mul (continuousOn_fR P s hd t σ)))
  simp_rw [hR]
  rw [hsum, Finset.mul_sum, hL]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [iterRect_const_mul, ← iterRect_fR P s hd hs t σ]
  ring

/-- The coarse projection coefficients used as the regression comparator `cF`. -/
def cF (h hT H : ℕ) : ℕ → RIdx P s H hT → ℝ := fun t => liftC P s (cY P s h hT) t

/-- **The step inputs of §2 at time `t < H`**, from the forecast estimate at the coarse
`(L, h)` and the fine `(L′, h′)` precision, Gram matching of the step list under `ν`
(`hgram`) and the mass bound of `ν`. -/
def stepOfForecast (hd : 2 ≤ d) (hinj : P.PortInj) (hs : P.Good s) {L L' : ℝ} {h h' hT : ℕ}
    (hh : h ≤ hT) (hh' : h' ≤ hT)
    (hFE : P.ForecastEstimate s L h (Uread d) (Bread d))
    (hFE' : P.ForecastEstimate s L' h' (Uread d) (Bread d))
    {H : ℕ} (t : ℕ) (ht : t < H) (ν : P.SRecAll s H → ℝ) {εG : ℝ}
    (hgram : ∀ A A', |gram (P.seedMu s H t)
        (pairList (stepList (P.seedPull s H) (recTest P s (hT := hT)) (recTest P s))) A A'
      - gram ν (pairList (stepList (P.seedPull s H) (recTest P s) (recTest P s))) A A'| ≤ εG)
    (hν1 : ∑ ω, ν ω ≤ 1) :
    StepInputs d (P.seedMu s H t) (P.seedTarget s H (t + 1)) ν (P.seedPull s H)
      (recTest P s) (recTest P s) (cF P s h hT H t) (cF P s h hT H (t + 1))
      (Real.exp (-L)) (Real.exp (-L')) (coefB P s H h) (coefB P s H h') εG 1 1 where
  Y := P.Yseed G s (lamC d) H
  Y_mem := Yseed_mem P s hd hs
  push := fun f => P.seedTarget_push s (by omega) hinj ht f
  test_cur := abs_recTest_le P s
  test_next := abs_recTest_le P s
  cs := liftC P s (cS P s h hT) t
  cs' := liftC P s (cS P s h hT) (t + 1)
  cv := fun i x => liftC P s (fun t' => cR P s h hT t' i x) t
  cwY := liftC P s (cY P s h' hT) t
  cws := liftC P s (cS P s h' hT) t
  cwY' := liftC P s (cY P s h' hT) (t + 1)
  cws' := liftC P s (cS P s h' hT) (t + 1)
  forecast_p := forecastY_rec P s hFE hh (by omega) t ht.le
  forecast_s := forecastS_rec P s hd hs hFE hh t ht.le
  forecast_g := by
    have e := P.seedTarget_forecast_norm s ht (recTest P s (hT := hT)) (fun a σ ν₁ ν₂ => rfl)
      (cF P s h hT H (t + 1)) (lamC d) id
    simp only [id] at e
    rw [e]
    exact forecastY_rec P s hFE hh (by omega) (t + 1) ht
  forecast_s' := by
    have e := P.seedTarget_forecast_norm s ht (recTest P s (hT := hT)) (fun a σ ν₁ ν₂ => rfl)
      (liftC P s (cS P s h hT) (t + 1)) (lamC d) (fun y => Real.sqrt (y * (2 - y)))
    change wnorm (P.seedTarget s H (t + 1)) (fun ω => fit (recTest P s)
      (liftC P s (cS P s h hT) (t + 1)) ω
      - Real.sqrt (P.Yseed G s (lamC d) H ω * (2 - P.Yseed G s (lamC d) H ω))) ≤ _
    rw [e]
    exact forecastS_rec P s hd hs hFE hh (t + 1) ht
  forecast_v := fun x hx i _ => forecastR_rec P s hd hinj hFE hh t ht hx i
  fine_Y := forecastY_rec P s hFE' hh' (by omega) t ht.le
  fine_s := forecastS_rec P s hd hs hFE' hh' t ht.le
  fine_Y' := by
    have e := P.seedTarget_forecast_norm s ht (recTest P s (hT := hT)) (fun a σ ν₁ ν₂ => rfl)
      (liftC P s (cY P s h' hT) (t + 1)) (lamC d) id
    simp only [id] at e
    rw [e]
    exact forecastY_rec P s hFE' hh' (by omega) (t + 1) ht
  fine_s' := by
    have e := P.seedTarget_forecast_norm s ht (recTest P s (hT := hT)) (fun a σ ν₁ ν₂ => rfl)
      (liftC P s (cS P s h' hT) (t + 1)) (lamC d) (fun y => Real.sqrt (y * (2 - y)))
    change wnorm (P.seedTarget s H (t + 1)) (fun ω => fit (recTest P s)
      (liftC P s (cS P s h' hT) (t + 1)) ω
      - Real.sqrt (P.Yseed G s (lamC d) H ω * (2 - P.Yseed G s (lamC d) H ω))) ≤ _
    rw [e]
    exact forecastS_rec P s hd hs hFE' hh' (t + 1) ht
  coeff_p := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h])
    (fun t' => sum_abs_cY_le P s hd hs h hT t') t
  coeff_g := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h])
    (fun t' => sum_abs_cY_le P s hd hs h hT t') (t + 1)
  coeff_s := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h])
    (fun t' => sum_abs_cS_le P s h hT t') t
  coeff_s' := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h])
    (fun t' => sum_abs_cS_le P s h hT t') (t + 1)
  coeff_v := fun x hx i _ => cl1_liftC P s _ (by linarith [one_le_coefB P s H h])
    (fun t' => cl1_cR_le P s hd h hT t' i hx) t
  one_le_B := one_le_coefB P s H h
  coeff_wY := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h'])
    (fun t' => sum_abs_cY_le P s hd hs h' hT t') t
  coeff_ws := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h'])
    (fun t' => sum_abs_cS_le P s h' hT t') t
  coeff_wY' := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h'])
    (fun t' => sum_abs_cY_le P s hd hs h' hT t') (t + 1)
  coeff_ws' := sum_abs_liftC P s _ (by linarith [one_le_coefB P s H h'])
    (fun t' => sum_abs_cS_le P s h' hT t') (t + 1)
  mass_ν := hν1
  mass_μ := sum_seedMu_le_one P s (by omega) H t
  gram_list := hgram
  cont_v := fun a => by
    unfold liftC
    split_ifs
    · unfold cR
      simp_rw [projC_eq_sum]
      refine continuousOn_finsetSum _ fun σ _ => ?_
      exact continuousOn_const.mul (continuousOn_fR P s hd _ σ)
    · exact continuousOn_const
  lin_p := fun a => by
    unfold cF liftC
    split_ifs
    · exact lin_cY P s hd hs h hT a.1 a.2
    · simp only [Complex.ofReal_zero, mul_zero]
      rw [iterRect_zero_fun, mul_zero]

end CriticalCounting.Wiring
