import CriticalCounting.HardCore.D3.LogColumn
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Step 9 bookkeeping: (U21), (U15), (U22), hit and terminal sums ⇒ (U14) ⇒ `hlog`

Paper (App. D.3, (U21), line ~1463, and "Summation", lines ~1483–1525):

> ‖Z_{pχ}u‖² ≤ p{ Σ_t M_t² + e^{−AL} + Σ_{t ordinary} M_t^{2−r}(H_{pt} + E_{γ,l}‖Tu‖^r)
>               + E_{γ,l} Σ_{s<σ} I_s }.                                            (U21)
> Section D.4 supplies the cold cost in (U11) with Σ_p P(p) ∫ Σ_t E_{γ,l} Σ_{s<σ} I_s dχ ≤ p. (U22)
> … Thus summing H_{pt}^q over p, χ, t costs p(1+2W+R)^{2−q} … Hölder with (U15) bounds the hit
> term … For ordinary terminals … terminal squares cost p; the same Hölder pair with (U15) pays
> their term. This proves (U14).

and (U15): Σ_p P(p) ∫ Σ_t M_t² dχ ≤ p.

This file proves the summation as pure bookkeeping on the raw prefix sum `RawRowTrial.raw`
(the paper's Σ_p P(p), with `P(p) = d^{−|p|}`) and the fresh word law `μ` (the paper's
`dχ = Σ_j d Pr_j`, the `columnCost` convention of `RawSpike`):

* `young_split`: `x^{2−r} y ≤ x² + y^{2/r}` (`0 < r ≤ 2`); this replaces the paper's Hölder
  pair `(2/(2−r), 2/r)`; since the target is a polynomial bound, `𝓜^{(2−r)/2}𝓗^{r/2} ≤ 𝓜 + 𝓗`
  loses nothing of substance.
* `term_jensen`: `(E‖T‖^r)^{2/r} ≤ E‖T‖²` for a probability vector (the horizon/reroll
  mixture), so the terminal input may be given as integrated squares.
* `column_of_U21`: on any raw tree, for any external field `Z` (angular or ℓ), the
  pointwise-on-tested-rows, integrated-per-type (U21), the integrated (U15), hit, terminal and
  (U22) sums, and a crude bound on untested (remote) rows of small raw mass give
  `raw(columnCost(Z)) ≤ c(m ε n + (2+c_H)𝓜 + c_H 𝓗 + 𝓣 + 𝓘) + C_cr ε_rem`.
* `hlogInput_of_U21`: the same on the actual objects of `columns_of_transport`, producing
  `HlogInput A R γ β K W` (the hypothesis `hlog`) with an explicit `W`, uniformly over grades,
  admitted starts and priors.

The paper's data enter as functions of the raw row `t`, the fresh word `(j, a)` and a launch
index `k : ι` (positions of the word; zero on non-launches and, for `Hs`, `Tr`, `Ic`, on
non-ordinary launches):
`Mx = M_t` (maximum calibrated tested norm at the launch and its candidate children),
`Hs = (R+1)τ^{−1}·C·H_{pt}` (the (U20) local-source charge), `Tr = E_{γ,l}‖Tu‖^r`,
`Ic = E_{γ,l} Σ_{s<σ} I_s` (the cold charge of (U11)/(U22)), `ε = e^{−AL}`.

Deviations. (1) (U21) is used integrated over the fresh law of each type (the paper states it
pathwise; the integrated form is weaker and is what the refereed `D3-prefix-density` route
proves, its (D)). (2) The identification of `Mx, Hs, Tr, Ic` with the physical quantities is
*not* formalized: they are arbitrary nonnegative functions here, and only the joint hypotheses
constrain them. In particular each of `U21`, `U15`, … alone is trivially satisfiable; the
content is that the same functions satisfy all of them. (3) Rows outside the admitted
(score-frontier) class are handled by the `Remote` hypothesis (crude bound times raw mass),
which is the paper's "remote outer score tail paid before projecting" (arithmetic in
`SourceKernel.remote_tail`). (4) Only the plus lift at `u = δ_∅`.

Review note (adversarial referee, 2026-12-13: bookkeeping correct, but no reduction of `hlog`).
The data `tested`, `Mx`, `Hs`, `Tr`, `Ic` are free. With `Ic` free, (U21) ∧ (U22) already contain the
conclusion: taking `Ic` := the row's own cost, `Mx = Hs = Tr = 0`, `c = 1`, `ε = 0`, `tested ≡ true`,
the ℓ-column bound alone proves (U21) ∧ (U22) ∧ Remote, and (U15), HitSum, TermSum hold trivially
(checked in Lean by the referee). So `D3Inputs` is equivalent to `hlog` up to constants, and
`hlogInput_of_U21` reduces nothing until `Ic` is the physical D.4 cold charge and `tested`, `Mx`,
`Hs`, `Tr` are physical. Lean's (U21) bounds the ℓ-field per type, while the paper's (U21) is the
pathwise angular `Z_{pχ}`; passing between them needs `EllMult`, which is not discharged. The data
cannot depend on `st`. Deviation (1) above ("what the note's (D) proves") holds on paper only.
-/

noncomputable section

open Finset

namespace CriticalCounting.HardCore.D3

open CriticalCounting.ForecastSwap CriticalCounting.ForecastSwap.LiftedPulse
  CriticalCounting.ForecastSwap.RawSpike CriticalCounting.Triangular
  CriticalCounting.RawRowTrial

section Scalar

/-- Young's inequality in the form used for the hit and terminal terms. -/
theorem young_split {r x y : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2 - r) * y ≤ x ^ (2:ℝ) + y ^ (2 / r) := by
  have hw1 : 0 ≤ (2 - r) / 2 := by linarith
  have hw2 : 0 ≤ r / 2 := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hx 2) (Real.rpow_nonneg hy (2 / r)) (by ring)
  have e1 : (x ^ (2:ℝ)) ^ ((2 - r) / 2) = x ^ (2 - r) := by
    rw [← Real.rpow_mul hx]; congr 1; ring
  have e2 : (y ^ (2 / r)) ^ (r / 2) = y := by
    rw [← Real.rpow_mul hy]
    rw [show 2 / r * (r / 2) = 1 by field_simp]
    exact Real.rpow_one y
  rw [e1, e2] at h
  have h1 : (2 - r) / 2 * x ^ (2:ℝ) ≤ x ^ (2:ℝ) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hx 2) (by linarith)
  have h2 : r / 2 * y ^ (2 / r) ≤ y ^ (2 / r) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hy (2 / r)) (by linarith)
  linarith

/-- Jensen for the horizon/reroll mixture: `(E X^r)^{2/r} ≤ E X²`. -/
theorem term_jensen {ι : Type*} (s : Finset ι) (π x : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (h1 : ∑ i ∈ s, π i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    (∑ i ∈ s, π i * x i ^ r) ^ (2 / r) ≤ ∑ i ∈ s, π i * x i ^ (2:ℝ) := by
  have hp : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  refine (Real.rpow_arith_mean_le_arith_mean_rpow (s := s) π (fun i => x i ^ r) hπ h1
    (fun i hi => Real.rpow_nonneg (hx i hi) r) hp).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  rw [← Real.rpow_mul (hx i hi), show r * (2 / r) = 2 by field_simp]

end Scalar

section RawFacts

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

theorem raw_const (hd : 2 ≤ d) (a : ℝ) (n : ℕ) (s : S) :
    raw child (fun _ => a) n s = n * a := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    simp only [raw, ih]
    rw [AngularLoss.slotAvg_const hd]
    push_cast; ring

end RawFacts

section Bookkeeping

variable {d m : ℕ} {S : Type*} (child : S → Fin d → S) {Ω : Fin m → Type*}
  [∀ j, Fintype (Ω j)] (μ : ∀ j, Ω j → ℝ) {ι : Type*} [Fintype ι]

/-- Integrated launch data of a row: `Σ_j Σ_a μ_j(a) Σ_k F(t,j,a,k)` (the `∫ Σ_t · dχ` of the
paper at one outer prefix). -/
def dens (F : S → ∀ j, Ω j → ι → ℝ) (t : S) : ℝ :=
  ∑ j, ∑ a, μ j a * ∑ k, F t j a k

variable (α : ℝ) (k : ℕ) (Z : S → External Ω) (tested : S → Bool)
  (Mx Hs Tr Ic : S → ∀ j, Ω j → ι → ℝ)

/-- **(U21)**, integrated over the fresh law of each type, at every tested (admitted) row. -/
def U21 (r c ε cH : ℝ) : Prop :=
  ∀ t, tested t = true → ∀ j,
    ∑ a, μ j a * cost μ α k (Z t j a) ≤
      c * (ε + ∑ a, μ j a * ∑ i, (Mx t j a i ^ (2:ℝ) +
        Mx t j a i ^ (2 - r) * (cH * Hs t j a i + Tr t j a i) + Ic t j a i))

/-- **(U15)**: the summed squared launch maxima. -/
def U15 (n : ℕ) (s : S) (bM : ℝ) : Prop :=
  raw child (dens μ fun t j a i => Mx t j a i ^ (2:ℝ)) n s ≤ bM

/-- The local-source (hit) sum at the dual exponent `q = 2/r` (paper: `Σ H_{pt}^q ≤ p`). -/
def HitSum (r : ℝ) (n : ℕ) (s : S) (bH : ℝ) : Prop :=
  raw child (dens μ fun t j a i => Hs t j a i ^ (2 / r)) n s ≤ bH

/-- The ordinary-terminal sum (with `Tr = E‖Tu‖^r`, `Tr^{2/r} ≤ E‖Tu‖²` by `term_jensen`). -/
def TermSum (r : ℝ) (n : ℕ) (s : S) (bT : ℝ) : Prop :=
  raw child (dens μ fun t j a i => Tr t j a i ^ (2 / r)) n s ≤ bT

/-- **(U22)**: the integrated cold charge. -/
def U22 (n : ℕ) (s : S) (bI : ℝ) : Prop :=
  raw child (dens μ Ic) n s ≤ bI

/-- Untested (remote) rows: a crude column bound and small raw mass. -/
def Remote (Ccr : ℝ) (n : ℕ) (s : S) (εrem : ℝ) : Prop :=
  (∀ t, tested t = false → columnCost μ α k (Z t) ≤ Ccr) ∧
    raw child (missed tested) n s ≤ εrem

variable {μ}

theorem dens_add (F G : S → ∀ j, Ω j → ι → ℝ) (t : S) :
    dens μ (fun t j a i => F t j a i + G t j a i) t = dens μ F t + dens μ G t := by
  simp only [dens, sum_add_distrib, mul_add]

theorem dens_smul (b : ℝ) (F : S → ∀ j, Ω j → ι → ℝ) (t : S) :
    dens μ (fun t j a i => b * F t j a i) t = b * dens μ F t := by
  simp only [dens, ← mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Pointwise consequence of (U21) and Young at a tested row. -/
theorem row_of_U21 (hμ : ∀ j a, 0 ≤ μ j a) {r c ε cH : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hc : 0 ≤ c) (hcH : 0 ≤ cH)
    (hM : ∀ t j a i, 0 ≤ Mx t j a i) (hH : ∀ t j a i, 0 ≤ Hs t j a i)
    (hT : ∀ t j a i, 0 ≤ Tr t j a i)
    (h : U21 μ α k Z tested Mx Hs Tr Ic r c ε cH) (t : S) (ht : tested t = true) :
    columnCost μ α k (Z t) ≤
      c * (m * ε + ((2 + cH) * dens μ (fun t j a i => Mx t j a i ^ (2:ℝ)) t +
        cH * dens μ (fun t j a i => Hs t j a i ^ (2 / r)) t +
        dens μ (fun t j a i => Tr t j a i ^ (2 / r)) t + dens μ Ic t)) := by
  have hpt (j : Fin m) (a : Ω j) (i : ι) :
      Mx t j a i ^ (2:ℝ) + Mx t j a i ^ (2 - r) * (cH * Hs t j a i + Tr t j a i) + Ic t j a i ≤
        (2 + cH) * Mx t j a i ^ (2:ℝ) + cH * Hs t j a i ^ (2 / r) +
          Tr t j a i ^ (2 / r) + Ic t j a i := by
    have y1 := young_split hr0 hr2 (hM t j a i) (hH t j a i)
    have y2 := young_split hr0 hr2 (hM t j a i) (hT t j a i)
    have := mul_le_mul_of_nonneg_left y1 hcH
    nlinarith
  calc columnCost μ α k (Z t) = ∑ j, ∑ a, μ j a * cost μ α k (Z t j a) := rfl
    _ ≤ ∑ j : Fin m, c * (ε + ∑ a, μ j a * ∑ i, ((2 + cH) * Mx t j a i ^ (2:ℝ) +
          cH * Hs t j a i ^ (2 / r) + Tr t j a i ^ (2 / r) + Ic t j a i)) := by
        refine sum_le_sum fun j _ => (h t ht j).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => hpt j a i) (hμ j a)
    _ = c * (m * ε + ((2 + cH) * dens μ (fun t j a i => Mx t j a i ^ (2:ℝ)) t +
        cH * dens μ (fun t j a i => Hs t j a i ^ (2 / r)) t +
        dens μ (fun t j a i => Tr t j a i ^ (2 / r)) t + dens μ Ic t)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 2
        rw [← dens_smul, ← dens_smul, ← dens_add, ← dens_add, ← dens_add]
        rfl

theorem raw_dens_nonneg (hμ : ∀ j a, 0 ≤ μ j a) (F : S → ∀ j, Ω j → ι → ℝ)
    (hF : ∀ t j a i, 0 ≤ F t j a i) (n : ℕ) (s : S) : 0 ≤ raw child (dens μ F) n s :=
  raw_nonneg child (fun t => sum_nonneg fun j _ => sum_nonneg fun a _ =>
    mul_nonneg (hμ j a) (sum_nonneg fun i _ => hF t j a i)) n s

/-- **(U21) + (U15) + hit + terminal + (U22) + remote ⇒ (U14)** on a raw tree. -/
theorem column_of_U21 (hd : 2 ≤ d) (hμ : ∀ j a, 0 ≤ μ j a)
    {r c ε cH Ccr εrem bM bH bT bI : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hcH : 0 ≤ cH) (hCcr : 0 ≤ Ccr)
    (hM : ∀ t j a i, 0 ≤ Mx t j a i) (hH : ∀ t j a i, 0 ≤ Hs t j a i)
    (hT : ∀ t j a i, 0 ≤ Tr t j a i) (hI : ∀ t j a i, 0 ≤ Ic t j a i)
    {n : ℕ} {s : S}
    (h21 : U21 μ α k Z tested Mx Hs Tr Ic r c ε cH)
    (h15 : U15 child μ Mx n s bM) (hhit : HitSum child μ Hs r n s bH)
    (hterm : TermSum child μ Tr r n s bT) (h22 : U22 child μ Ic n s bI)
    (hrem : Remote child μ α k Z tested Ccr n s εrem) :
    raw child (fun t => columnCost μ α k (Z t)) n s ≤
      c * (n * (m * ε) + ((2 + cH) * bM + cH * bH + bT + bI)) + Ccr * εrem := by
  set DM := dens μ (fun t j a i => Mx t j a i ^ (2:ℝ))
  set DH := dens μ (fun t j a i => Hs t j a i ^ (2 / r))
  set DT := dens μ (fun t j a i => Tr t j a i ^ (2 / r))
  set DI := dens μ Ic
  have hdn (F : S → ∀ j, Ω j → ι → ℝ) (hF : ∀ t j a i, 0 ≤ F t j a i) (t : S) :
      0 ≤ dens μ F t :=
    sum_nonneg fun j _ => sum_nonneg fun a _ =>
      mul_nonneg (hμ j a) (sum_nonneg fun i _ => hF t j a i)
  have hDM := hdn _ (fun t j a i => Real.rpow_nonneg (hM t j a i) 2)
  have hDH := hdn _ (fun t j a i => Real.rpow_nonneg (hH t j a i) (2 / r))
  have hDT := hdn _ (fun t j a i => Real.rpow_nonneg (hT t j a i) (2 / r))
  have hDI := hdn _ hI
  have hpt (t : S) : columnCost μ α k (Z t) ≤
      c * (m * ε) + (c * (2 + cH) * DM t + c * cH * DH t + c * DT t + c * DI t) +
        Ccr * missed tested t := by
    cases ht : tested t
    · have hm : missed tested t = 1 := by simp [missed, ht]
      rw [hm, mul_one]
      have h0 : 0 ≤ c * (m * ε) + (c * (2 + cH) * DM t + c * cH * DH t + c * DT t +
          c * DI t) := by
        have := hDM t; have := hDH t; have := hDT t; have := hDI t
        have : 0 ≤ (m:ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
        positivity
      exact (hrem.1 t ht).trans (le_add_of_nonneg_left h0)
    · have hm : missed tested t = 0 := by simp [missed, ht]
      rw [hm, mul_zero, add_zero]
      refine (row_of_U21 α k Z tested Mx Hs Tr Ic hμ hr0 hr2 hc hcH hM hH hT h21 t ht).trans
        (le_of_eq ?_)
      ring
  refine (raw_mono child hpt n s).trans ?_
  rw [raw_add child (fun t => c * (m * ε) + (c * (2 + cH) * DM t + c * cH * DH t + c * DT t +
      c * DI t)) (fun t => Ccr * missed tested t)]
  rw [raw_add child (fun _ => c * (m * ε)) (fun t => c * (2 + cH) * DM t + c * cH * DH t +
      c * DT t + c * DI t)]
  rw [raw_add child (fun t => c * (2 + cH) * DM t + c * cH * DH t + c * DT t)
      (fun t => c * DI t)]
  rw [raw_add child (fun t => c * (2 + cH) * DM t + c * cH * DH t) (fun t => c * DT t)]
  rw [raw_add child (fun t => c * (2 + cH) * DM t) (fun t => c * cH * DH t)]
  rw [raw_const child hd, raw_const_mul, raw_const_mul, raw_const_mul, raw_const_mul,
    raw_const_mul]
  have hb : c * (2 + cH) * raw child DM n s + c * cH * raw child DH n s +
      c * raw child DT n s + c * raw child DI n s ≤
      c * (2 + cH) * bM + c * cH * bH + c * bT + c * bI := by
    have h2 : 0 ≤ c * (2 + cH) := by positivity
    have h3 : 0 ≤ c * cH := by positivity
    have := mul_le_mul_of_nonneg_left h15 h2
    have := mul_le_mul_of_nonneg_left hhit h3
    have := mul_le_mul_of_nonneg_left hterm hc
    have := mul_le_mul_of_nonneg_left h22 hc
    linarith
  have hr := mul_le_mul_of_nonneg_left hrem.2 hCcr
  nlinarith

end Bookkeeping

section Downstream

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {P : PortNumbering G d}

open CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical
  CriticalCounting.ForecastLayers.Dyadic.Branch CriticalCounting.ForecastLayers.Dyadic
  CriticalCounting.Seeds CriticalCounting.ForecastLayers CriticalCounting.Integration
  CriticalCounting.Fourier CriticalCounting.ForecastLayers.Dyadic.Chronology

variable {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}
  (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)

/-- The D.3 inputs at one grade `q`, prior `H` and admitted start `st`, for the log-vacancy
field, on the actual raw slot tree from `start P st hs` with the horizon of `hlog`. The data
`Mx, Hs, Tr, Ic, tested` may depend on the grade and the prior. -/
def D3Inputs {ι : Type*} [Fintype ι] (q : ℕ) (H : Finset V) (st : HState V d) (hs : P.Good st)
    (tested : Slot P → Bool) (Mx Hs Tr Ic : Slot P → ∀ j, NomBlocks P s t r j → ι → ℝ)
    (ex cc ε cH Ccr εrem bM bH bT bI : ℝ) : Prop :=
  U21 (passing P s t r E c) β q (fun u => unionChange (wordsAt P s t r c) (ellRow P H u))
      tested Mx Hs Tr Ic ex cc ε cH ∧
    U15 (step P) (passing P s t r E c) Mx (st.S.card+1) (start P st hs) bM ∧
    HitSum (step P) (passing P s t r E c) Hs ex (st.S.card+1) (start P st hs) bH ∧
    TermSum (step P) (passing P s t r E c) Tr ex (st.S.card+1) (start P st hs) bT ∧
    U22 (step P) (passing P s t r E c) Ic (st.S.card+1) (start P st hs) bI ∧
    Remote (step P) (passing P s t r E c) β q
      (fun u => unionChange (wordsAt P s t r c) (ellRow P H u)) tested Ccr
      (st.S.card+1) (start P st hs) εrem

/-- **(U21) + (U15) + hit + terminal + (U22) + remote ⇒ `hlog`.** If at every grade `q < R`,
under the lower-order induction hypotheses, every admitted start and prior carries the D.3
inputs with uniform constants, then the hypothesis `hlog` of `columns_of_transport` holds with
`W = c((|V|+1)·m·ε + (2+c_H)𝓜 + c_H𝓗 + 𝓣 + 𝓘) + C_cr·ε_rem`, `m` the number of cells. -/
theorem hlogInput_of_U21 (hd : 2 ≤ d) {ι : Type*} [Fintype ι]
    (tested : ℕ → Finset V → Slot P → Bool)
    (Mx Hs Tr Ic : ℕ → Finset V → Slot P → ∀ j, NomBlocks P s t r j → ι → ℝ)
    {ex cc ε cH Ccr εrem bM bH bT bI : ℝ} (hex0 : 0 < ex) (hex2 : ex ≤ 2)
    (hc : 0 ≤ cc) (hε : 0 ≤ ε) (hcH : 0 ≤ cH) (hCcr : 0 ≤ Ccr)
    (hM : ∀ q H t j a i, 0 ≤ Mx q H t j a i) (hH : ∀ q H t j a i, 0 ≤ Hs q H t j a i)
    (hT : ∀ q H t j a i, 0 ≤ Tr q H t j a i) (hI : ∀ q H t j a i, 0 ≤ Ic q H t j a i)
    (hin : ∀ q, q < R →
      (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
      ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
        Allowed A (band A R γ (q+1)) st H →
        D3Inputs (c := c) (E := E) β q H st hs (tested q H) (Mx q H) (Hs q H) (Tr q H)
          (Ic q H) ex cc ε cH Ccr εrem bM bH bT bI) :
    HlogInput A R γ β K
      (cc * (((Fintype.card V : ℝ) + 1) * ((cells r : ℝ) * ε) +
        ((2 + cH) * bM + cH * bH + bT + bI)) + Ccr * εrem) := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  rw [hlogInput_iff A R γ β K hd]
  intro q hq hl hg st hs H ha
  obtain ⟨h21, h15, hhit, hterm, h22, hrem⟩ := hin q hq hl hg st hs H ha
  refine (column_of_U21 (step P) β q _ (tested q H) (Mx q H) (Hs q H) (Tr q H) (Ic q H)
    hd hμ hex0 hex2 hc hε hcH hCcr (hM q H) (hH q H) (hT q H) (hI q H)
    h21 h15 hhit hterm h22 hrem).trans ?_
  have hn : ((st.S.card + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
    have h0 : (st.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ st.S
    push_cast
    linarith
  have hmε : 0 ≤ (cells r : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have := mul_le_mul_of_nonneg_right hn hmε
  have := mul_le_mul_of_nonneg_left this hc
  linarith

end Downstream

end CriticalCounting.HardCore.D3
