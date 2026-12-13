import CriticalCounting.HardCore.Induction.Numerics

/-!
# The order induction with one uniform choice of constants, and `RootPrograms`

Paper (Appendix E, "Order induction"): *"Use the additive score `b(D)` of the geometry estimates.
Choose a polynomial base allowance `U` as below. [...] Put `U_q = U + (R − q)(C∗ + 3)S₀`. [...] Use
common exponents throughout: `L^{C1}` for the squared column bound and `L^{−C2}` for the required
perturbation norm. Choose `α` a sufficiently small inverse polynomial last, so the gates meet their
thresholds and `α L^{C1/2}(1 + log R) ≤ L^{−C2}`. For `b(D) ≤ U_q` and `1 ≤ q ≤ R` we claim
`c_q² Σ_p P(p) Σ_{|Q|=q} E_Q |∂_Q Y_p(∅)|² ≤ α² L^{C1}/q²` (I). [...] Apply the physical column
estimate to the plus lift and the unit vector on the empty summand. Keep only outputs `T` of size
`q − 1` not containing the external index `j`. [...] `c_q²/c_{q−1}² = α²/q`, proving (I). At base
score `U` the same argument at full order `R` makes each required field perturbation small [...]
(II)."* Dependency table, steps 10 and 11.

## What is proved here

`rootPrograms_of_inputs : ScreenInput Adm → ColumnEstimate Adm → RootPrograms` for every
interface class `Adm`. Together with `Physical.forecast_of_root_programs` this gives
`forecast_of_inputs : ScreenInput Adm → ColumnEstimate Adm → ForecastTheorem`.

All constants are chosen before the graph, in this order: the discard exponent `A_d`, the screen
exponent `CU_s` (from `ScreenInput`), the order scale `c₀`, the score exponent `CU`, then the
column exponents `C1, C2` and the comparison slack `γ` (from `ColumnEstimate`), then the amplitude
`α = (D_α L^{E_α})⁻¹` with `E_α = 1 + C1/2 + C2` (chosen last, inverse polynomial), the order
`R = ⌈3L + c_R⌉`, the readout cutoff `k = cutoff R α 1`, the recovery order `j = jcut`, and finally
the degree exponent `C = 2E_α + 4 + log₂ degConst`. There is no `1/α` in the column budget: the
column bound `K = L^{C1}` is fixed before `α`.

The order induction itself (steps 3–4 and 10 of the dependency table: grade zero, `(I_{<q})` gives the
frozen stacks, (U14) gives `(I_q)` by the spike identity with the exact factor `α²/q²`) is the
proved `AllStart.integrated_of_columns` (with `RawSpike.raw_top`, `lower_grades`), invoked through
`AllStart.roots_of_columns`; the final order `s = R` and (II) on the retained draw (step 11) are the
proved `PhysicalRoots.frozen_of_roots`, `PositiveStack.mixed_of_frozen` and `ContourFamily` (the
union-only virtual child tuple, uniform in the readout), invoked through
`Physical.forecast_of_root_programs`. `levelInput_of_columns` is the composite "a column bound at
every positive tag gives `LevelInput`" that the `AllStart` notes record as not stated, and
`mixed_of_columns` states step 11 directly.

## The two remaining inputs (named `Prop`s, not proved)

* `ColumnEstimate Adm` — the column estimate (U14) of D.3 in the form consumed by the order
  induction (`AllStart.ColumnStep`, i.e. (U14) at the plus lift and `u = δ_∅`, at every Good state,
  every prior within the score band, with `(I_{≤q})` and the frozen grades as hypotheses), with a
  polynomial bound `K = L^{C1}`, for every amplitude `β` with `β L^{C1/2}(1 + log R) ≤ L^{−C2}`,
  every order `R ≤ c₀ L`, every positive tag of an admissible screen and every admissible
  certificate of polynomial budget. Constants `C1, C2, γ` depend only on `d, K₀, CA, CU, c₀`.
  The common-input estimate (H1) of D.2 enters only inside the proof of this Prop; its split into
  a D.3 statement and a D.2 statement is not written (no such module exists).
* `ScreenInput Adm` — steps 12–13 (helper stream): for every requested discard exponent `A_d` a
  polynomial exponent `CU` and, at every level, a screen whose discarded live mass is at most
  `e^{−A_d L}` and an admissible score certificate of budget `≤ L^{CU}` at every positive tag.

`Adm : TagClass` is the interface between the two (e.g. "the passing law has density
`≤ e^{40Λ}` against the bare word law, each word passes the single-word geometric tests, and the
certificate weight dominates the geometric score `Bsc ≤ L^{CA}·w`"). The theorem holds for every
`Adm`; a trivial `Adm` makes `ColumnEstimate` strong and a restrictive `Adm` makes `ScreenInput`
strong. With `Adm` false, `ScreenInput` should fail whenever there is a live history (every tag would have
to be discarded); this is not proved.

Deviations: the paper's `R = ⌈C₀L⌉` and `a₀ = 20/C₀` are replaced by `R = ⌈3L + c_R⌉`, `a = 1`;
the screen of each level is chosen independently; the number of levels is bounded by `2L`.
No cost model; no running time is claimed.

Review note (adversarial referee, 2026-12-13: sound; split not canonical). `forecast_of_inputs`
concludes the actual `ForecastTheorem`, with all exponents and constants fixed before the graph,
from the single hypothesis "for some `Adm : TagClass`, `ScreenInput Adm ∧ ColumnEstimate Adm`".
No concrete `Adm` is formalised, and the split is not canonical: the referee proved in a scratch
file that `ScreenInput` holds for `Adm = True` (accept-all screen, zero-weight certificate), so
`ForecastTheorem` follows from `ColumnEstimate (fun … => True)` alone, and that `ColumnEstimate`
is trivially true for the tautological `Adm` ("this weight already satisfies `ColumnStep`").
`ColumnEstimate` bundles all of D.2–D.3 ((H1) is not separate, (A1), (U6), (U13) stay inside it)
and controls the priors by one additive charge only, so for permissive `Adm` it may be stronger
than the paper's (U14) (the paper assumes polynomial G-profiles of retained priors and word
density `≤ e^{CL}`). Steps 3–4 are covered only to the extent of `AllStart.lower_grades` (frozen
stacks). `ForecastTheorem` is not proved.
-/

noncomputable section

namespace CriticalCounting.HardCore.Induction

open Finset Real ForecastLayers ForecastLayers.Dyadic ForecastLayers.Dyadic.Branch
  ForecastLayers.Dyadic.Branch.Physical ForecastLayers.Dyadic.Branch.Physical.Scored
  ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart

/-- The interface between the screens (steps 12–13) and the column estimate (U14): a predicate on
a screen, a positive tag, an exponent, the scale `L` and a certificate weight. -/
abbrev TagClass : Type 1 :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (P : PortNumbering G d) (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t)),
    Extra P s t r → Coarse P s t r → ℝ → ℝ → (V → ℝ) → Prop

section Cert

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r}

/-- The tail parameter `v` of `Scored.Certificate` occurs in none of its fields. -/
def reindexCert {v : ℝ} (A : Certificate P s t r c E v) (v' : ℝ) :
    Certificate P s t r c E v' where
  w := A.w
  a := A.a
  b := A.b
  initial := A.initial
  terminal := A.terminal
  nonneg := A.nonneg
  fixed := A.fixed
  last := A.last
  word := A.word
  witness := A.witness

/-- The deterministic part of the score reserve `Scored.reserve`. -/
def certBudget {v : ℝ} (A : Certificate P s t r c E v) : ℝ :=
  A.initial + A.terminal + Real.exp 1 * (A.a + A.b)

end Cert

/-- **Steps 12–13 (helper stream), stated, not proved.** For every requested discard exponent
`A_d` there is a polynomial exponent `CU` such that at every level a screen discards live mass at
most `e^{−A_d L}` on the original nominal law and every positive tag carries an admissible score
certificate with budget `≤ L^{CU}`. -/
def ScreenInput (Adm : TagClass) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (K0 : ℕ) (Ad : ℝ), ∃ CU : ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), P.PortInj → P.Good s →
      (univ \ s.S).card ≤ K0 + 1 →
      ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
      ∀ t < s.S.card, ∀ r : Fin (PortNumbering.padExp t),
        ∃ E : Extra P s t r, discard P s t r E ≤ Real.exp (-(Ad * L)) ∧
          ∀ c : Coarse P s t r, positive P s t r E c →
            ∃ A : Certificate P s t r c E 0,
              Adm V G P s t r E c CU L A.w ∧ certBudget A ≤ L ^ CU

/-- **The column estimate (U14) of D.3 in the order-induction form, stated, not proved.**
Polynomial squared column bound `L^{C1}` for every inverse-polynomial amplitude, every order
`R ≤ c₀ L`, every positive tag of an admissible screen and every admissible certificate whose
score reserve is polynomial. `ColumnStep` already contains `(I_{≤q})` and the frozen grades as
hypotheses at each grade `q < R`. -/
def ColumnEstimate (Adm : TagClass) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (K0 : ℕ) (CA CU c0 : ℝ), ∃ C1 C2 γ : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ γ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), P.PortInj → P.Good s →
      (univ \ s.S).card ≤ K0 + 1 →
      ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
      ∀ t < s.S.card, ∀ (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)
        (c : Coarse P s t r), positive P s t r E c →
      ∀ (v : ℝ) (A : Certificate P s t r c E v), Adm V G P s t r E c CA L A.w →
        certBudget A + v ≤ L ^ CU →
      ∀ R : ℕ, (R : ℝ) ≤ c0 * L →
      ∀ β : ℝ, 0 < β → β * L ^ (C1 / 2) * (1 + Real.log R) ≤ L ^ (-C2) →
        ColumnStep A R γ β (L ^ C1)

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
  (E : Extra P s t r) (D : Order)

/-- **Steps 10–11 at one level.** A column bound at amplitude `D.α` at every positive tag gives
`LevelInput` with `W = α² K` and `τ = e^{−v}`: the order induction `roots_of_columns`
(`(U14) ⇒ (I_q)` for all `q ≤ R` by the spike identity), then the score chords `level_of_scored`. -/
theorem levelInput_of_columns {N : ℕ} {B v γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hsmall : (d : ℝ) ^ 2 * (((D.R : ℝ) + 1) * (D.R * ((Contour.size N) ^ 2 * (D.α ^ 2 * K))))
      ≤ 1 / 2)
    (hpay : (Contour.magnitude N d (Contour.common B)) ^ 2 * 2 +
      ForecastSwap.PositiveStack.penalty (cells r) D.R D.α
        (Contour.magnitude N d (Contour.common B)) * Real.exp (-v) ≤ D.C)
    (h : ∀ c, positive P s t r E c →
      ∃ A : Certificate P s t r c E v, ColumnStep A D.R γ D.α K) :
    LevelInput P s t r E D N B :=
  level_of_scored P s t r E D (W := D.α ^ 2 * K) (by positivity) hsmall hpay fun c hc => by
    obtain ⟨A, hA⟩ := h c hc
    exact ⟨A, roots_of_columns A γ D.α K D hγ hK le_rfl hA⟩

/-- **Step 11 stated directly.** Under the same hypotheses, (II) in the base-averaged form
`BranchMixed.Mixed` holds for both real parts of every readout `g` in the common contour family
(in particular the current angle and every analytic readout), with one constant `D.C`. -/
theorem mixed_of_columns (hd : 2 ≤ d) {N : ℕ} {B v γ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    {g : Read d} {b : Bool}
    (hs : Triangular.StableFamily univ (Contour.coord N)
      (Contour.family N d (Contour.common B) b) (Contour.magnitude N d (Contour.common B)))
    (hg : Contour.family N d (Contour.common B) b D.R (fun u => part b (g u.val)))
    (hsmall : (d : ℝ) ^ 2 * (((D.R : ℝ) + 1) * (D.R * ((Contour.size N) ^ 2 * (D.α ^ 2 * K))))
      ≤ 1 / 2)
    (hpay : (Contour.magnitude N d (Contour.common B)) ^ 2 * 2 +
      ForecastSwap.PositiveStack.penalty (cells r) D.R D.α
        (Contour.magnitude N d (Contour.common B)) * Real.exp (-v) ≤ D.C)
    (h : ∀ c, positive P s t r E c →
      ∃ A : Certificate P s t r c E v, ColumnStep A D.R γ D.α K) :
    Mixed P s t r E g b D :=
  mixed_of_roots P s t r E D hd hs hg
    (levelInput_of_columns P s t r E D hγ hK hsmall hpay h)

end Glue

/-! ## The uniform choice of constants -/

section Steps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
  (E : Extra P s t r)

/-- The score reserve stays polynomial after adding the tail parameter `v = tailExp`. -/
theorem budget_step {CUs c0 Ms L b : ℝ} {R n : ℕ} (hc0 : 0 ≤ c0) (hL : 2 ≤ L) (hn1 : 1 ≤ n)
    (hlogn : Real.log (2 * (n : ℝ) + 3) ≤ L) (hR : (R : ℝ) ≤ c0 * L) (hb : b ≤ L ^ CUs) :
    b + tailExp R n Ms ≤ L ^ (max CUs 2 + Real.logb 2 (1 + 3 * c0 + Ms ^ 2)) := by
  have hL1 : 1 ≤ L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hv : tailExp R n Ms ≤ 3 * c0 * L ^ 2 + Ms ^ 2 := by
    unfold tailExp
    have h8 : Real.log (8 * (n : ℝ)) ≤ 3 * L := by
      have hle : 8 * (n : ℝ) ≤ (2 * (n : ℝ) + 3) ^ 3 := by
        have he : (2 * (n : ℝ) + 3) ^ 3 = 8 * (n : ℝ) ^ 3 + 36 * (n : ℝ) ^ 2 + 54 * n + 27 := by
          ring
        rw [he]
        have h1 := pow_nonneg (show (0 : ℝ) ≤ n by linarith) 3
        have h2 := sq_nonneg (n : ℝ)
        linarith
      have := Real.log_le_log (by linarith) hle
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have h80 : 0 ≤ Real.log (8 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have h1 : (R : ℝ) * Real.log (8 * n) ≤ (c0 * L) * (3 * L) :=
      mul_le_mul hR h8 h80 (by positivity)
    have h2 : Real.log (1 + Ms ^ 2) ≤ Ms ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Ms ^ 2 by positivity)
      linarith
    have h3 : (c0 * L) * (3 * L) = 3 * c0 * L ^ 2 := by ring
    linarith
  have hmax : 1 ≤ L ^ (max CUs 2) := Real.one_le_rpow hL1 ((le_max_right _ _).trans' (by norm_num))
  have hCUs : L ^ CUs ≤ L ^ (max CUs 2) := rpow_mono hL1 (le_max_left _ _)
  have hL2' : L ^ 2 ≤ L ^ (max CUs 2) := by
    have := rpow_mono hL1 (le_max_right CUs (2 : ℝ))
    rwa [show (L : ℝ) ^ (2 : ℝ) = L ^ 2 by norm_cast] at this
  have habs := absorb (c := 1 + 3 * c0 + Ms ^ 2) (e := max CUs 2)
    (by nlinarith [sq_nonneg Ms]) hL
  have hMs2 : 0 ≤ Ms ^ 2 := sq_nonneg _
  have h3 : 3 * c0 * L ^ 2 ≤ 3 * c0 * L ^ (max CUs 2) :=
    mul_le_mul_of_nonneg_left hL2' (by positivity)
  have h4 : Ms ^ 2 ≤ Ms ^ 2 * L ^ (max CUs 2) := le_mul_of_one_le_right hMs2 hmax
  calc b + tailExp R n Ms ≤ L ^ CUs + (3 * c0 * L ^ 2 + Ms ^ 2) := add_le_add hb hv
    _ ≤ (1 + 3 * c0 + Ms ^ 2) * L ^ (max CUs 2) := by
        rw [show (1 + 3 * c0 + Ms ^ 2) * L ^ (max CUs 2) =
          L ^ (max CUs 2) + 3 * c0 * L ^ (max CUs 2) + Ms ^ 2 * L ^ (max CUs 2) by ring]
        linarith
    _ ≤ _ := habs

/-- One level of `Program`: `LevelInput` from column bounds at every positive tag. -/
theorem level_step {N : ℕ} {B γ L C1 : ℝ} {n R j : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ : 0 ≤ γ) (hL0 : 0 < L) (hn1 : 1 ≤ n) (htn : t ≤ n)
    (hsmall : (d : ℝ) ^ 2 * (((R : ℝ) + 1) * (R * ((Contour.size N) ^ 2 * (α ^ 2 * L ^ C1))))
      ≤ 1 / 2)
    (hcol : ∀ c, positive P s t r E c →
      ∃ A : Certificate P s t r c E (tailExp R n (Contour.magnitude N d (Contour.common B))),
        ColumnStep A R γ α (L ^ C1)) :
    LevelInput P s t r E ⟨j, R, α, 1, 2 * (Contour.magnitude N d (Contour.common B)) ^ 2 + 1,
      hα0, by positivity⟩ N B := by
  have hm : cells r ≤ 2 * n := (cells_le_two_mul r).trans (by omega)
  refine levelInput_of_columns P s t r E _ (v := tailExp R n (Contour.magnitude N d
    (Contour.common B))) (γ := γ) (K := L ^ C1) hγ (Real.rpow_nonneg hL0.le _) hsmall ?_ hcol
  have := penalty_pay (Ms := Contour.magnitude N d (Contour.common B)) hα0 hα1 (R := R) hm hn1
  change _ * 2 + ForecastSwap.PositiveStack.penalty (cells r) R α _ * _ ≤ 2 * _ + 1
  linarith

omit [DecidableRel G.Adj] in
/-- One level of `Program`: the cost `2·componentCost ≤ e^{−3L}`. -/
theorem cost_step (D : Order) {M L : ℝ} {n : ℕ} (hM1 : 1 ≤ M) (htn : t ≤ n)
    (hj : D.j = jcut M D.k n L)
    (hdisc : M ^ 2 * discard P s t r E ≤ Real.exp (-(3 * L)) / 12)
    (herr : 8 * D.err ≤ Real.exp (-(3 * L)) / 3) :
    2 * componentCost P s t r E D M ≤ Real.exp (-(3 * L)) := by
  have hm : cells r ≤ 2 * n := (cells_le_two_mul r).trans (by omega)
  unfold componentCost branchCost
  rw [hj]
  exact level_cost hM1 hm hdisc herr

end Steps

theorem rootPrograms_of_inputs (Adm : TagClass) (hS : ScreenInput Adm)
    (hC : ColumnEstimate Adm) : RootPrograms := by
  intro d hd B K0 N hN
  -- constants fixed before the graph (kept opaque)
  obtain ⟨Ms, hMs⟩ : ∃ x, x = Contour.magnitude N d (Contour.common B) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ x, x = max 2 B := ⟨_, rfl⟩
  obtain ⟨sz, hsz⟩ : ∃ x, x = Contour.size N := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_trans (by norm_num) (le_max_left _ _)
  have hsz1 : 1 ≤ sz := by
    rw [hsz]
    unfold Contour.size
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨Ad, hAd⟩ : ∃ x, x = 3 + Real.log (12 * M ^ 2) := ⟨_, rfl⟩
  obtain ⟨CUs, hS'⟩ := hS d hd K0 Ad
  obtain ⟨cR, hcR⟩ : ∃ x, x = Real.log (24 * (2 * Ms ^ 2 + 1)) := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by rw [hcR]; exact Real.log_nonneg (by nlinarith [sq_nonneg Ms])
  obtain ⟨c0, hc0⟩ : ∃ x, x = 4 + cR := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by linarith
  obtain ⟨CU, hCU⟩ : ∃ x, x = max CUs 2 + Real.logb 2 (1 + 3 * c0 + Ms ^ 2) := ⟨_, rfl⟩
  obtain ⟨C1, C2, γ, hC1, hC2, hγ, hC'⟩ := hC d hd K0 CUs CU c0
  obtain ⟨Dα, hDα⟩ : ∃ x, x = 2 * (d : ℝ) * sz * (5 + cR) := ⟨_, rfl⟩
  obtain ⟨Eα, hEα⟩ : ∃ x, x = 1 + C1 / 2 + C2 := ⟨_, rfl⟩
  have hDα0 : 0 < Dα := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hDα]
    positivity
  have hEα0 : 0 ≤ Eα := by rw [hEα]; positivity
  refine ⟨2 * Eα + 4 + Real.logb 2 (degConst c0 Dα M), ?_⟩
  intro V _ _ G _ P s hinj hs hv L hL t ht
  -- the graph-dependent scales
  obtain ⟨n, hn⟩ : ∃ x, x = Fintype.card V := ⟨_, rfl⟩
  have hSn : s.S.card ≤ n := hn ▸ card_le_univ _
  have htn : t ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLn : 2 + Real.log (2 * (n : ℝ) + 3) ≤ L := by rw [hn]; exact hL
  have hlogn : Real.log (2 * (n : ℝ) + 3) ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * n + 3 by linarith)
    linarith
  have hL2 : 2 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * n + 3 by linarith)
    linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hnexp : (n : ℝ) ≤ Real.exp L := by
    have h1 : 2 * (n : ℝ) + 3 ≤ Real.exp L := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * n + 3 by linarith)]
      exact Real.exp_le_exp.mpr hlogn
    linarith
  -- the screens
  have hscr := fun r => hS' V G P s hinj hs hv L hL t ht r
  choose E hdisc hcert using hscr
  -- the order, the amplitude (chosen last) and the cutoffs, kept opaque
  have hspec := amp_spec hd hsz1 hC1 hC2 hcR0 hL2
  rw [← hDα, ← hEα] at hspec
  obtain ⟨R, hR⟩ : ∃ x, x = orderR cR L := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ x, x = amp Dα Eα L := ⟨_, rfl⟩
  rw [← hR, ← hα] at hspec
  obtain ⟨hα0, hα1, hsmall, htol⟩ := hspec
  have hRle : (R : ℝ) ≤ c0 * L := by rw [hR, hc0]; exact orderR_le hcR0 hL1
  have hRge : 3 * L + cR ≤ (R : ℝ) := by rw [hR]; exact orderR_ge cR L
  obtain ⟨k, hk⟩ : ∃ x, x = ForecastSwap.cutoff R α 1 := ⟨_, rfl⟩
  have hCpos : (0 : ℝ) ≤ 2 * Ms ^ 2 + 1 := by positivity
  let D : Order := ⟨jcut M k n L, R, α, 1, 2 * Ms ^ 2 + 1, hα0, hCpos⟩
  have hDk : D.k = k := hk.symm
  refine ⟨E, fun _ => D, fun r => ?_, ?_, ?_⟩
  · -- LevelInput at every level: steps 10 and 11
    have hsm : (d : ℝ) ^ 2 * (((R : ℝ) + 1) * (R * ((Contour.size N) ^ 2 * (α ^ 2 * L ^ C1))))
        ≤ 1 / 2 := by rw [← hsz]; exact hsmall
    have hlev := level_step P s t r (E r) (N := N) (B := B) (j := jcut M k n L) hα0 hα1 hγ hL0
      hn1 htn hsm ?_
    · subst hMs
      exact hlev
    · intro c hc
      obtain ⟨A0, hAdm, hbud⟩ := hcert r c hc
      refine ⟨reindexCert A0 _, ?_⟩
      refine hC' V G P s hinj hs hv L hL t ht r (E r) c hc
        (tailExp R n (Contour.magnitude N d (Contour.common B)))
        (reindexCert A0 _) hAdm ?_ R hRle α hα0 htol
      change certBudget A0 + _ ≤ L ^ CU
      rw [hCU, ← hMs]
      exact budget_step hc00 hL2 hn1 hlogn hRle hbud
  · -- the degree budget
    have hlev : (PortNumbering.padExp t : ℝ) ≤ 2 * L := padExp_le_two_L htn hlogn
    have hdeg := degree_bound (R := R) (lev := PortNumbering.padExp t) (n := n) hc00 hDα0 hEα0
      hM1 hL2 hRle hlev hlogn (α := α) hα
    rw [← hk] at hdeg
    have habs := absorb (degConst_ge c0 Dα M hc00 (by linarith)) hL2 (e := 2 * Eα + 4)
    have hsum : 1 + ∑ _r : Fin (PortNumbering.padExp t), (D.j + D.k)
        = 1 + PortNumbering.padExp t * (jcut M k n L + k) := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hDk]
    show 1 + ∑ _r : Fin (PortNumbering.padExp t), (D.j + D.k) ≤ _
    rw [hsum]
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    exact hdeg.trans habs
  · -- the cost budget
    have hexp3 : ∀ r : Fin (PortNumbering.padExp t),
        2 * componentCost P s t r (E r) D (max 2 B) ≤ Real.exp (-(3 * L)) := by
      intro r
      rw [← hM]
      refine cost_step P s t r (E r) D hM1 htn (by rw [hDk]) ?_ ?_
      · have hl : 0 ≤ Real.log (12 * M ^ 2) := Real.log_nonneg (by nlinarith)
        have hl1 : Real.log (12 * M ^ 2) ≤ Real.log (12 * M ^ 2) * L := le_mul_of_one_le_right hl hL1
        have h1 : Real.exp (-(Ad * L)) ≤
            Real.exp (-(3 * L)) * Real.exp (-Real.log (12 * M ^ 2)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hAd]
          linarith
        rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h1
        have h2 := mul_le_mul_of_nonneg_left ((hdisc r).trans h1) (sq_nonneg M)
        have hM0 : 0 < M ^ 2 := by positivity
        calc M ^ 2 * discard P s t r (E r) ≤ M ^ 2 * (Real.exp (-(3 * L)) * (12 * M ^ 2)⁻¹) := h2
          _ = Real.exp (-(3 * L)) / 12 := by field_simp
      · change 8 * ((2 * Ms ^ 2 + 1) * Real.exp (-1 * (R : ℝ))) ≤ Real.exp (-(3 * L)) / 3
        have hp : 0 < 2 * Ms ^ 2 + 1 := by positivity
        have h1 : Real.exp (-1 * (R : ℝ)) ≤ Real.exp (-(3 * L)) * Real.exp (-cR) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        rw [hcR, Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hp.le
        have h3 : (2 * Ms ^ 2 + 1) * (Real.exp (-(3 * L)) * (24 * (2 * Ms ^ 2 + 1))⁻¹) =
            Real.exp (-(3 * L)) / 24 := by field_simp
        linarith
    calc ∑ r, 2 * componentCost P s t r (E r) D (max 2 B)
        ≤ ∑ _r : Fin (PortNumbering.padExp t), Real.exp (-(3 * L)) :=
          sum_le_sum fun r _ => hexp3 r
      _ = (PortNumbering.padExp t : ℝ) * Real.exp (-(3 * L)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Real.exp L * Real.exp (-(3 * L)) :=
          mul_le_mul_of_nonneg_right ((padExp_le_card htn).trans hnexp) (Real.exp_pos _).le
      _ = Real.exp (-L) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring

/-- The actual forecast statement of the paper, conditional on the two named inputs. -/
theorem forecast_of_inputs (Adm : TagClass) (hS : ScreenInput Adm)
    (hC : ColumnEstimate Adm) : ForecastTheorem :=
  forecast_of_root_programs (rootPrograms_of_inputs Adm hS hC)

end CriticalCounting.HardCore.Induction
