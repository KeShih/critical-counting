import CriticalCounting.Walks.Prop31.Top.Nominal
import CriticalCounting.Walks.Prop31.Top.Dyadic

/-!
# Walks/Prop31/Top/ScaleTail: the one-scale tail hypothesis (interface for §4 "One scale")

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 379):

> Hence it suffices to bound by `e^{−5L}` the squared mass with more than `P` active intervals at
> any one scale.

## The objects

For a directed query (`P : PortNumbering G d`, `st : HState V d`) and a depth `t`:

* `rd P st t f`: the readout `f(y)` on live words, `0` on dead words (`Nominal.lean`);
* the uniform law on words `Word d t = Fin t → Fin d` (the nominal law), with squared norm
  `nsq g / d^t = E|g|²`;
* `famT P st t`: the commuting family of interval projections `E_I` of the nominal dart chain
  (`I = (m, k)` ranges over the truncated dyadic intervals `[lo t I, hi t I]`, `Dyadic.lean`);
  `E_I` integrates out the nominal darts strictly inside `I` given all other darts
  (`Driven.E_eq_condD`);
* `scale t m`: the intervals of scale `m` (`1 ≤ m ≤ nsc t = ⌈log₂ t⌉`) with nonempty interior;
* for `B ⊆ scale t m`, the one-scale component
  `(famT P st t).act ((famT P st t).comp (scale t m) B) g = ∏_{I ∈ B} (1 − E_I) ∏_{I ∈ scale t m \ B} E_I g`.

## `ScaleTail d U`

There are constants `C, K` such that for every instance quantified exactly as in `Prop31At`
(graph on `n` vertices, injective port numbering, good state with a predecessor), every depth `t`,
every `f` analytic on `U` and bounded by one there, every `L ∈ ℕ` with `L ≥ C (1 + log(n+2))`, and
every scale `1 ≤ m ≤ nsc t`, with `Pa = ⌊C L^K⌋`:
  `∑_{B ⊆ scale t m, |B| > Pa} E| ∏_{I ∈ B} (1 − E_I) ∏_{I ∈ scale t m \ B} E_I (rd f) |² ≤ e^{−5L}`.

The left side is the squared mass, in the one-scale decomposition, of the components with more
than `Pa` active intervals (`tailMass`; equal to the squared norm of their sum, `tailMass_eq`); it
equals the squared mass of the components of the simultaneous decomposition (all scales) having
more than `Pa` active intervals at scale `m` (`CommFam.sum_act_tail`).

`ScaleTailB1` is the literal form recommended by the §4 blueprint (`blueprint/B1-sec4.md`,
"Recommended form of L1's ScaleTail"): lower bound `L ≥ C + log(n+2)`, all scales `m ≥ 1`, norm
of the sum.  `scaleTail_of_B1 : ScaleTailB1 d U → ScaleTail d U` (the interface asks for fewer
`L`, so it is robust to a lower bound of the form `C (1 + log(n+2))`).

## Deviations

* Truncated dyadic intervals instead of padding (`Dyadic.lean`): the same projections as the
  blueprint's padding `â_j = a_{min(j,t)}` (the nominal chain `ndart` is clamped at `t`, so the
  terminal position is a boundary at every scale); intervals with left end `≥ t` or without
  interior are omitted (their `E_I` is the identity on functions of the darts).
* `E_I` by letter resampling; equal to the blueprint's/paper's `E_I` (average over words with the
  same darts outside the strict interior) on functions of the darts (`Driven.E_eq_condD`); the
  readout is such a function under `PortInj` (`rd_dep`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open scoped IsMulCommutative

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The commuting family of truncated dyadic interval projections of the nominal chain. -/
def famT (P : PortNumbering G d) (st : HState V d) (t : ℕ) : CommFam (ℕ × ℕ) (Word d t) :=
  (nomChain P st t).fam (lo t) (hi t) (lo_le_hi t) (lam t)

lemma famT_e (P : PortNumbering G d) (st : HState V d) (t : ℕ) (i : ℕ × ℕ) :
    (famT P st t).e i = (nomChain P st t).E (lo t i) (hi t i) := rfl

/-- The squared `L²` mass at scale `m` of the components with more than `Pa` active intervals,
for the uniform word law. -/
def tailMass (P : PortNumbering G d) (st : HState V d) (t m Pa : ℕ) (g : Word d t → ℂ) : ℝ :=
  (∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
    nsq ((famT P st t).act ((famT P st t).comp (scale t m) B) g)) / (d : ℝ) ^ t

/-- **The one-scale tail hypothesis** (the interface proved by the "One scale" argument of §4,
in the form recommended by the §4 blueprint, `blueprint/B1-sec4.md`, "Recommended form"):
there are constants `C, K` such that for every instance (as in `Prop31At`), every depth `t`, every
`f` analytic and bounded by one on `U`, every `L : ℕ` with `L ≥ C (1 + log(n+2))` (`n = |V|`) and
every scale `1 ≤ m ≤ nsc t`, the squared mass of the one-scale components of the readout with
more than `⌊C L^K⌋` active intervals is at most `e^{−5L}`. -/
def ScaleTail (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∃ (C : ℝ) (K : ℕ),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
      (∃ u, P.nbr st.x st.inc = some u) →
    ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ), DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
    ∀ L : ℕ, C * (1 + Real.log (Fintype.card V + 2)) ≤ L →
    ∀ m ∈ Icc 1 (nsc t),
      tailMass P st t m ⌊C * (L : ℝ) ^ K⌋₊ (rd P st t f) ≤ Real.exp (-(5 * (L : ℝ)))

/-- The blueprint's literal form: lower bound `L ≥ C + log(n+2)`, the norm of the sum of the
tail components (equal to the sum of their squared norms by orthogonality, `tailMass_eq`). -/
def ScaleTailB1 (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∃ (C : ℝ) (K : ℕ),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
      (∃ u, P.nbr st.x st.inc = some u) →
    ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ), DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
    ∀ L : ℕ, C + Real.log (Fintype.card V + 2) ≤ L →
    ∀ m, 1 ≤ m →
      nsq (∑ B ∈ (scale t m).powerset.filter (fun B => ⌊C * (L : ℝ) ^ K⌋₊ < #B),
        (famT P st t).act ((famT P st t).comp (scale t m) B) (rd P st t f)) / (d : ℝ) ^ t
        ≤ Real.exp (-(5 * (L : ℝ)))

lemma tailMass_eq (P : PortNumbering G d) (st : HState V d) (t m Pa : ℕ) (g : Word d t → ℂ) :
    tailMass P st t m Pa g = nsq (∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
      (famT P st t).act ((famT P st t).comp (scale t m) B) g) / (d : ℝ) ^ t := by
  unfold tailMass
  rw [CommFam.nsq_sum_comp _ (filter_subset _ _)]

/-- The tail mass decreases when the threshold grows. -/
lemma tailMass_anti (P : PortNumbering G d) (st : HState V d) (t m : ℕ) {Pa Pb : ℕ}
    (hab : Pa ≤ Pb) (g : Word d t → ℂ) : tailMass P st t m Pb g ≤ tailMass P st t m Pa g := by
  unfold tailMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg
  · intro B hB
    simp only [mem_filter] at hB ⊢
    exact ⟨hB.1, lt_of_le_of_lt hab hB.2⟩
  · intro B _ _; exact nsq_nonneg _

/-- The blueprint's literal form implies the interface. -/
theorem scaleTail_of_B1 {d : ℕ} {U : Set (Fin d → ℂ)} (h : ScaleTailB1 d U) : ScaleTail d U := by
  obtain ⟨C, K, hCK⟩ := h
  refine ⟨max C 1, K, ?_⟩
  intro V _ _ G _ P st hP hs hpred t f hf hf1 L hL m hm
  have hlog : 0 ≤ Real.log (Fintype.card V + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)])
  have hL' : C + Real.log (Fintype.card V + 2) ≤ L := by
    have h1 : C ≤ max C 1 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    nlinarith
  have := hCK V G P st hP hs hpred t f hf hf1 L hL' m (mem_Icc.1 hm).1
  rw [← tailMass_eq] at this
  refine le_trans (tailMass_anti P st t m (Nat.floor_le_floor ?_) _) this
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The paper's threshold implies the interface threshold: if `L ≥ log((n+2)/s)` and
`0 < s ≤ 1`, then `e^{−5L} ≤ s²/(n+2)`. -/
lemma exp_neg_five_le {n : ℕ} {s L : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : Real.log ((n + 2) / s) ≤ L) : Real.exp (-(5 * L)) ≤ s ^ 2 / (n + 2) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  have hx : 0 < s / (n + 2) := div_pos hs hn
  have hx1 : s / (n + 2) ≤ 1 := by
    rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : Real.exp (-(5 * L)) ≤ (s / (n + 2)) ^ 5 := by
    have : -(5 * L) ≤ 5 * Real.log (s / (n + 2)) := by
      rw [show s / (n + 2) = ((n + 2) / s)⁻¹ by field_simp, Real.log_inv]
      linarith
    calc Real.exp (-(5 * L)) ≤ Real.exp (5 * Real.log (s / (n + 2))) := Real.exp_le_exp.2 this
      _ = (s / (n + 2)) ^ 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have h2 : (s / (n + 2)) ^ 5 ≤ (s / (n + 2)) ^ 2 :=
    pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  have h3 : (s / (n + 2)) ^ 2 ≤ s ^ 2 / (n + 2) := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) hn
    nlinarith
  linarith

end CriticalCounting.Walks.Prop31.Top
