import CriticalCounting.Walks.HardCore.SampleRun
import CriticalCounting.Walks.HardCore.CheckAux
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Walks/HardCore/Prop31: the statement of Proposition 3.1 (approximation on histories)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3,
before §3.1 (`paper/critical-counting-walks.tex`):

> A cylinder of order `h` fixes the incoming darts at up to `h` specified positions of the walk.
> Its value is the indicator of these equalities. The following approximation statement is the
> only model-specific estimate needed beyond (3.2). It is an existence result. The algorithm will
> learn the coefficients without the true angles.
>
> **Proposition 3.1 (Approximation on histories).** Fix a complex neighborhood of `[0, A₀]^d`.
> For `0 < s < 1/2` one can take `h, log B ≤ poly_Δ(1 + log((n+2)/s))` so that for every analytic
> `f` bounded by one there, the readout `f(y)` has an approximant `v_f` satisfying
>   `‖v_f − f(y)‖_{2,µ_t} ≤ s`,  `v_f = ∑_{order ≤ h} c_j φ_j`,  `∑_j |c_j| ≤ B`.
> Here `φ_j` are cylinders. The bounds are uniform in the directed query and `t`, with constants
> allowed to depend on the neighborhood. For a real readout take the real part of the approximant.

This file states Proposition 3.1 and records its elementary consequences. The proposition is
**proved** (2026-12-17) in `CriticalCounting.Walks.Prop31.Final.prop31 : 2 ≤ d → Prop31 d`
(directory `Walks/Prop31/`, paper §§4–9; see `Walks/Prop31/README.md`). The statement below is
unchanged from the version of 2026-12-14 that the hard-core time bound was conditioned on.

## Clause-by-clause map

| paper | Lean |
| --- | --- |
| `G` on `n` vertices, maximum degree `≤ Δ = d + 1` | `V : Type`, `Fintype.card V = n`, `P : PortNumbering G d` (`d + 1` ports per vertex, `adj_iff`), injective (`PortInj P`: distinct ports carry distinct neighbours, i.e. a simple graph) |
| directed query: a vertex, its predecessor kept as a vacant site, earlier deletions removed | a state `st : HState V d` (alive set `st.S`, vertex `st.x`, incoming port `st.inc`) with `P.Good st` (vertex alive, predecessor erased) and a predecessor on the incoming port (`∃ u, P.nbr st.x st.inc = some u`) |
| `µ_t`, histories, `y` = pulls of the true angles `Y_{t+1}` | `Hist.mu P st t`, `Word d t`, `childAngles P st t w i = Hist.pull P st i (Hist.Y P st (t+1)) w` |
| `A₀ = arsinh √λ`, the box `[0, A₀]^d` | `A0 d = arsinh √(lamC d)`, `realBox d` |
| "fix a complex neighborhood of `[0, A₀]^d`" | `∀ U : Set (Fin d → ℂ)`, `IsOpen U`, `∀ y ∈ realBox d, ofRealVec y ∈ U` (`Prop31`) |
| constants allowed to depend on the neighborhood (and `Δ`) | `∃ C K` inside `∀ U` (`Prop31At d U`); `d` is fixed |
| `0 < s < 1/2` | `0 < s`, `s < 1 / 2` |
| `h, log B ≤ poly_Δ(1 + log((n+2)/s))` | `(h : ℝ) ≤ C (1 + log((n+2)/s))^K`, `0 < B`, `log B ≤ C (1 + log((n+2)/s))^K`; `h, B` depend only on `n, s` (and `U, d`) |
| uniform in the directed query and `t` | `h, B` are chosen before the graph, the query and `t` |
| "every analytic `f` bounded by one there" | `f : (Fin d → ℂ) → ℂ`, `DifferentiableOn ℂ f U`, `∀ z ∈ U, ‖f z‖ ≤ 1` |
| `v_f = ∑_{order ≤ h} c_j φ_j`, `∑ |c_j| ≤ B` (cylinders at depth `t`, complex `c_j`) | `α : Pat V d t → ℂ`, `α c = 0` for `order c > h`, `∑_c ‖α c‖ ≤ B`, `v_f = linCylC P st α` |
| `‖v_f − f(y)‖_{2,µ_t} ≤ s` | `l2 (Hist.mu P st t) (fun w => ‖linCylC P st α w − f (ofRealVec (childAngles P st t w))‖) ≤ s` |
| "for a real readout take the real part" | a consequence, not a hypothesis: `Prop31At.real_approx` |

## Remarks on faithfulness (nothing stronger than the paper)

* Quantifying `h, B` before the graph is equivalent to allowing them to depend on the instance
  subject to the same bounds: cylinder supports of order `≤ h'` are of order `≤ h` for `h' ≤ h`,
  and coefficient sums `≤ B'` are `≤ B` for `B' ≤ B`.
* The extra hypotheses `PortInj P` and "a predecessor exists" only weaken the statement; both
  hold for every directed query of the paper.
* `n = |V|` counts all vertices of `G`; deletions are encoded in the alive set `st.S`.
* The readout is evaluated at real points of the box (`childAngles_mem_realBox`), so only the
  values of `f` on `U` matter.

## Consequences proved here

* `childAngles_mem_realBox`: the child-angle tuple lies in `[0, A₀]^d` (live or dead word).
* `Prop31At.real_approx`: for `f` real on the box (`f (ofRealVec y) = g y`) and bounded by `M ≥ 1`
  on `U`, the real readout `g(y)` has a **real** approximant of order `≤ h` with coefficient sum
  `≤ M B` and error `≤ s`, where `h, log B ≤ C (1 + log((n+2) M / s))^K` (take the real part of
  the approximant of `f / M` at accuracy `s / M`).
* Sanity (the statement is not trivially false): `prop31_const` (every constant readout of
  modulus `≤ 1` is represented exactly with `h = 0`, `B = 1`) and `prop31_depth_zero` (at
  `t = 0`, where `µ_0` is one atom, every readout bounded by one is represented exactly with
  `h = 0`, `B = 1`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-- `A₀ = arsinh √λ`, the largest value of `F`. -/
def A0 (d : ℕ) : ℝ := arsinh √(lamC d)

/-- The real box `[0, A₀]^d`. -/
def realBox (d : ℕ) : Set (Fin d → ℝ) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ A0 d}

/-- A real tuple as a complex tuple. -/
def ofRealVec {d : ℕ} (y : Fin d → ℝ) : Fin d → ℂ := fun i => (y i : ℂ)

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- The child-angle tuple `y` at depth `t`: the pulls of the true angles `Y_{t+1}`
(`0` for a failed slot). -/
def childAngles (t : ℕ) (w : Word d t) : Fin d → ℝ :=
  fun i => Hist.pull P st i (Hist.Y P st (t + 1)) w

/-- A complex cylinder combination `∑_c α_c φ_c`. -/
def linCylC {t : ℕ} (α : Pat V d t → ℂ) (w : Word d t) : ℂ := ∑ c, α c * (cyl P st c w : ℂ)

end Defs

/-- **Proposition 3.1 for one fixed neighbourhood `U`.**  See the module docstring for the map
from the paper's clauses to this statement. -/
def Prop31At (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∃ (C : ℝ) (K : ℕ), ∀ (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 →
    ∃ (h : ℕ) (B : ℝ), (h : ℝ) ≤ C * (1 + Real.log ((n + 2) / s)) ^ K ∧ 0 < B ∧
      Real.log B ≤ C * (1 + Real.log ((n + 2) / s)) ^ K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        ∀ (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
          (∃ u, P.nbr st.x st.inc = some u) →
        ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ), DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
          ∃ α : Pat V d t → ℂ, (∀ c, h < order c → α c = 0) ∧ ∑ c, ‖α c‖ ≤ B ∧
            l2 (Hist.mu P st t)
              (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st t w))‖) ≤ s

/-- **Proposition 3.1** (`Δ = d + 1`): for every open complex neighbourhood `U` of `[0, A₀]^d`,
`Prop31At d U`.  Proved in `Walks.Prop31.Final.prop31` (for `d ≥ 2`). -/
def Prop31 (d : ℕ) : Prop :=
  ∀ U : Set (Fin d → ℂ), IsOpen U → (∀ y ∈ realBox d, ofRealVec y ∈ U) → Prop31At d U

/-! ### The child angles lie in the box -/

section Box

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

lemma Y_mem_A0 (hd : 2 ≤ d) (hs : P.Good st) {t : ℕ} (w : Word d t) :
    0 ≤ Hist.Y P st t w ∧ Hist.Y P st t w ≤ A0 d := by
  by_cases hw : (P.runF st t w).isSome
  · rw [Hist.Y_eq_angF P st hd hs hw]
    exact ⟨angF_nonneg _ _, angF_le _ _⟩
  · rw [Hist.Y_of_none P st (Option.not_isSome_iff_eq_none.mp hw)]
    exact ⟨le_rfl, by unfold A0; exact arsinh_nonneg_iff.mpr (sqrt_nonneg _)⟩

lemma A0_nonneg (d : ℕ) : 0 ≤ A0 d := by unfold A0; exact arsinh_nonneg_iff.mpr (sqrt_nonneg _)

lemma A0_lt_two {d : ℕ} (hd : 2 ≤ d) : A0 d < 2 := by
  have := angF_mem_Ico hd (fun _ : Fin 0 => (0 : ℝ))
  unfold angF at this
  simpa [A0] using this.2

/-- The child-angle tuple lies in `[0, A₀]^d`. -/
theorem childAngles_mem_realBox (hd : 2 ≤ d) (hs : P.Good st) {t : ℕ} (w : Word d t) :
    childAngles P st t w ∈ realBox d := by
  intro i
  unfold childAngles
  rw [Hist.pull_Y]
  exact Y_mem_A0 P st hd hs _

end Box

/-! ### Real readouts -/

section Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

lemma linCylC_re {t : ℕ} (α : Pat V d t → ℂ) (w : Word d t) :
    (linCylC P st α w).re = linCyl P st (fun c => (α c).re) w := by
  unfold linCylC linCyl
  rw [Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Complex.re_mul_ofReal]

/-- Taking real parts: a complex approximant of a real readout gives a real approximant with the
same order, coefficient sum and error bound. -/
lemma real_of_complex {t h : ℕ} {B s : ℝ} (g : Word d t → ℝ) (α : Pat V d t → ℂ)
    (hord : ∀ c, h < order c → α c = 0) (hB : ∑ c, ‖α c‖ ≤ B)
    (herr : l2 (Hist.mu P st t) (fun w => ‖linCylC P st α w - (g w : ℂ)‖) ≤ s) :
    OrderLE h (fun c => (α c).re) ∧ l1 (fun c => (α c).re) ≤ B ∧
      l2 (Hist.mu P st t) (fun w => linCyl P st (fun c => (α c).re) w - g w) ≤ s := by
  refine ⟨fun c hc => by simp [hord c hc], ?_, ?_⟩
  · refine le_trans (sum_le_sum fun c _ => ?_) hB
    exact Complex.abs_re_le_norm _
  · refine le_trans (l2_mono (Hist.mu_nonneg P st t) fun w _ => ?_) herr
    rw [← linCylC_re, abs_norm, show (linCylC P st α w).re - g w
      = (linCylC P st α w - (g w : ℂ)).re by simp]
    exact Complex.abs_re_le_norm _

end Real

/-- **Real readouts with a general bound** (consequence of `Prop31At`): for `f` analytic on `U`,
bounded by `M ≥ 1` there and real on the box (`f (ofRealVec y) = g y`), the real readout `g(y)`
has a real approximant of order `≤ h`, coefficient sum `≤ M B` and `µ_t`-error `≤ s`, where
`h, log B ≤ C (1 + log((n+2) M / s))^K`. -/
theorem Prop31At.real_approx {d : ℕ} (hd : 2 ≤ d) {U : Set (Fin d → ℂ)} (hP : Prop31At d U) :
    ∃ (C : ℝ) (K : ℕ), ∀ (n : ℕ) (M s : ℝ), 0 < s → 1 ≤ M → s < M / 2 →
      ∃ (h : ℕ) (B : ℝ), (h : ℝ) ≤ C * (1 + Real.log ((n + 2) * M / s)) ^ K ∧ 0 < B ∧
        Real.log B ≤ C * (1 + Real.log ((n + 2) * M / s)) ^ K ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n →
          ∀ (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
            (∃ u, P.nbr st.x st.inc = some u) →
          ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ) (g : (Fin d → ℝ) → ℝ), DifferentiableOn ℂ f U →
            (∀ z ∈ U, ‖f z‖ ≤ M) → (∀ y ∈ realBox d, f (ofRealVec y) = (g y : ℂ)) →
            ∃ α : Pat V d t → ℝ, OrderLE h α ∧ l1 α ≤ M * B ∧
              l2 (Hist.mu P st t) (fun w => linCyl P st α w - g (childAngles P st t w)) ≤ s := by
  obtain ⟨C, K, hCK⟩ := hP
  refine ⟨C, K, fun n M s hs hM hsM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hs' : 0 < s / M := div_pos hs hM0
  have hs'' : s / M < 1 / 2 := by rw [div_lt_iff₀ hM0]; linarith
  obtain ⟨h, B, hh, hB0, hB, hall⟩ := hCK n (s / M) hs' hs''
  have e : ((n : ℝ) + 2) / (s / M) = (n + 2) * M / s := by field_simp
  rw [e] at hh hB
  refine ⟨h, B, hh, hB0, hB, ?_⟩
  intro V _ _ G _ hn P st hinj hs hpred t f g hf hfM hfg
  obtain ⟨α, hord, hαB, herr⟩ := hall V G hn P st hinj hs hpred t (fun z => f z / M)
    (fun z hz => by simpa only [div_eq_mul_inv] using (hf z hz).mul_const ((M : ℂ)⁻¹)) (fun z hz => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0, div_le_one hM0]
      exact hfM z hz)
  -- scale back by `M`
  set β : Pat V d t → ℂ := fun c => (M : ℂ) * α c with hβ
  have hβord : ∀ c, h < order c → β c = 0 := fun c hc => by simp [hβ, hord c hc]
  have hβB : ∑ c, ‖β c‖ ≤ M * B := by
    simp only [hβ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hαB hM0.le
  have hβerr : l2 (Hist.mu P st t)
      (fun w => ‖linCylC P st β w - (g (childAngles P st t w) : ℂ)‖) ≤ s := by
    have e2 : ∀ w, ‖linCylC P st β w - (g (childAngles P st t w) : ℂ)‖
        = M * ‖linCylC P st α w - f (ofRealVec (childAngles P st t w)) / M‖ := by
      intro w
      rw [hfg _ (childAngles_mem_realBox P st hd hs w)]
      have : linCylC P st β w - (g (childAngles P st t w) : ℂ)
          = (M : ℂ) * (linCylC P st α w - (g (childAngles P st t w) : ℂ) / M) := by
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
        simp only [linCylC, hβ]
        rw [mul_sub, mul_sum, mul_div_cancel₀ _ hMc]
        simp only [mul_assoc]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
    simp_rw [e2]
    have hsc : l2 (Hist.mu P st t) (fun w => M * ‖linCylC P st α w
        - f (ofRealVec (childAngles P st t w)) / M‖)
        = M * l2 (Hist.mu P st t) (fun w => ‖linCylC P st α w
          - f (ofRealVec (childAngles P st t w)) / M‖) := by
      rw [Check.l2_const_mul, abs_of_pos hM0]
    rw [hsc]
    calc M * _ ≤ M * (s / M) := mul_le_mul_of_nonneg_left herr hM0.le
      _ = s := by field_simp
  obtain ⟨h1, h2, h3⟩ := real_of_complex P st (fun w => g (childAngles P st t w)) β hβord hβB
    hβerr
  exact ⟨_, h1, h2, h3⟩

/-! ### Sanity: the statement is not trivially false -/

section Sanity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- The constant-cylinder coefficient vector `a · φ_∅`. -/
def constCoef {t : ℕ} (a : ℂ) : Pat V d t → ℂ := fun c => if c = patEmpty then a else 0

lemma linCylC_constCoef {t : ℕ} (a : ℂ) (w : Word d t) :
    linCylC P st (constCoef a) w = a := by
  unfold linCylC constCoef
  rw [sum_eq_single patEmpty (fun c _ hc => by simp [hc]) (by simp)]
  simp

lemma constCoef_order {t : ℕ} (a : ℂ) : ∀ c : Pat V d t, 0 < order c → constCoef a c = 0 := by
  intro c hc
  unfold constCoef
  rw [if_neg]
  rintro rfl
  simp at hc

lemma sum_norm_constCoef {t : ℕ} (a : ℂ) : ∑ c : Pat V d t, ‖constCoef a c‖ = ‖a‖ := by
  unfold constCoef
  rw [sum_eq_single patEmpty (fun c _ hc => by simp [hc]) (by simp)]
  simp

/-- **Sanity 1**: every constant readout of modulus `≤ 1` is represented exactly by a cylinder
combination of order `0` with coefficient sum `≤ 1` (at every depth, for every query). -/
theorem prop31_const {t : ℕ} (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ∃ α : Pat V d t → ℂ, (∀ c, 0 < order c → α c = 0) ∧ ∑ c, ‖α c‖ ≤ 1 ∧
      l2 (Hist.mu P st t)
        (fun w => ‖linCylC P st α w - (fun _ : Fin d → ℂ => a) (ofRealVec (childAngles P st t w))‖)
        ≤ 0 := by
  refine ⟨constCoef a, constCoef_order a, by rw [sum_norm_constCoef]; exact ha, ?_⟩
  simp only [linCylC_constCoef, sub_self, norm_zero]
  rw [l2_zero]

/-- **Sanity 2**: at depth `t = 0` (`µ_0` is one atom of mass one) every readout bounded by one
is represented exactly by a constant cylinder: order `0`, coefficient sum `≤ 1`. -/
theorem prop31_depth_zero (f : (Fin d → ℂ) → ℂ) (U : Set (Fin d → ℂ))
    (hbd : ∀ z ∈ U, ‖f z‖ ≤ 1) (hU : ∀ w : Word d 0, ofRealVec (childAngles P st 0 w) ∈ U) :
    ∃ α : Pat V d 0 → ℂ, (∀ c, 0 < order c → α c = 0) ∧ ∑ c, ‖α c‖ ≤ 1 ∧
      l2 (Hist.mu P st 0)
        (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st 0 w))‖) ≤ 0 := by
  let w₀ : Word d 0 := fun i => i.elim0
  refine ⟨constCoef (f (ofRealVec (childAngles P st 0 w₀))), constCoef_order _, ?_, ?_⟩
  · rw [sum_norm_constCoef]; exact hbd _ (hU w₀)
  · rw [Hist.l2_mu_zero P st w₀, linCylC_constCoef, sub_self, norm_zero, abs_zero]

end Sanity

end CriticalCounting.Walks.HardCore
