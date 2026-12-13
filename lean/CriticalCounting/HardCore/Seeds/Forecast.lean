import CriticalCounting.HardCore.Seeds.Nominal
import CriticalCounting.HardCore.Nonlinear.ComplexAngle

/-!
# Base tests `D_t(h)` and the forecast estimate over the seed model

Paper, §2 ("Forecast estimate (proved in Appendices D and E)"): "For each time `t` generate the
nominal path by independent seeds ... Let `D_t(h)` consist of indicators specifying values of at
most `h` seeds, including `1`. For `L ≥ 2 + log(n + H + 2)` the following estimate is the input:
`‖f − proj_{span D_t(h)} f‖₂ ≤ e^{−L}`, `h = L^{O_Δ(1)}`. Here `f` is the current angle or a
bounded analytic readout of the child angles, set to zero on invalidity. The norm uses the
original seed law. The order is uniform for a fixed common complex neighborhood and bound."
Appendix E: "We approximate the current angle and bounded analytic functions of the child tuple,
set to zero on invalidity."

## Definitions

* `Seeds.BaseTest Ω h`: partial specifications `τ` of at most `h` seed values; `Seeds.testFn τ`
  its indicator (`D_t(h)`); `oneTest` (no specified seed) gives the constant `1`.
* `Seeds.SpanApprox w φ f δ`: some complex combination of the tests `φ` is within `δ` of `f` in
  `L²(w)`.  Since the `L²` projection onto a finite-dimensional span is the best approximation,
  this is exactly `‖f − proj_{span φ} f‖_{2,w} ≤ δ`.
* Functions of the nominal path (via the replayed history `histOf`, `Nominal.lean`):
  `curAngle` (the current angle `Y_t`, `0` on a dead history), `childAngle k` (the angle of the
  child through slot `k`, `0` on failure), `readoutVal Gf` (`Gf` of the child-angle tuple, `0` on
  invalidity).
* `AnalyticReadout d U B`: complex-differentiable functions on `U ⊆ ℂ^d` bounded by `B` there.
* `ForecastEstimate P s L h U B` (**deliverable (d)**): for every time `t`, the current angle and
  every bounded analytic readout of the child angles, as functions of the seeds at time `t`, are
  within `e^{−L}` of `span D_t(h)` in `L²` of the original seed law.
* `ForecastTheorem`: the paper's claim (Appendices D–E): for every `d ≥ 2`, every open
  neighbourhood `U` of `[0, 2]^d`, bound `B` and number `K0` of extra initial vacancies there is
  `C` with `ForecastEstimate P s L ⌈L^C⌉ U B` for every graph, injective port numbering and good
  root with at most `K0` other vacancies, and every `L ≥ 2 + log(n + H + 2)`, `H = n + 1`.
  **Not proved** (it is the main analytic input of the hard-core algorithm).

## Results (sanity links to the record model of `Main.lean`)

* `testFn_oneTest`: the constant `1` belongs to `D_t(h)`.
* `curAngle_nomPathRec`, `childAngle_nomPathRec`: under `PortInj`, on the nominal path of a
  padded word the current angle is `Yrec` and the child angles are the pulled true angles
  `pullFn truePull Yrec k` (the inputs of the response `F(C(·))` of `RegressionRun`).
* `pexp_curAngle_sq`: the seed-law `L²` norm of the current angle equals the true live-law norm
  `‖Y‖_{2, µ_t}` (`trueLaw`), so "the norm uses the original seed law" is consistent with the
  regression's `µ_t` for functions vanishing on invalidity.

## Deviations

* Readouts are complex valued (the contour readouts `R_i(z, y)` of §2 are); the current angle is
  embedded in `ℂ`.  Coefficients of the approximant are complex.
* The neighbourhood `U` and bound `B` are parameters of `ForecastEstimate`; `ForecastTheorem`
  quantifies over open `U ⊇ [0, 2]^d`.  "`O_Δ(1)` other initial vacancies" is a parameter `K0`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset

namespace Seeds

variable {M : ℕ} {Ω : Fin M → Type*}

/-- Base tests `D(h)`: partial specifications of at most `h` seed values. -/
def BaseTest (Ω : Fin M → Type*) (h : ℕ) : Type _ :=
  {τ : ∀ i, Option (Ω i) // (univ.filter fun i => (τ i).isSome).card ≤ h}

instance (Ω : Fin M → Type*) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (h : ℕ) :
    Fintype (BaseTest Ω h) := by
  unfold BaseTest; infer_instance

/-- The indicator of a partial specification: `1` iff every specified seed has its value. -/
def testFn [∀ i, DecidableEq (Ω i)] (τ : ∀ i, Option (Ω i)) (x : ∀ i, Ω i) : ℝ :=
  ∏ i, (τ i).elim 1 (fun b => if x i = b then 1 else 0)

/-- The empty specification: the constant test `1`. -/
def oneTest (Ω : Fin M → Type*) (h : ℕ) : BaseTest Ω h := ⟨fun _ => none, by simp⟩

lemma testFn_oneTest [∀ i, DecidableEq (Ω i)] (h : ℕ) (x : ∀ i, Ω i) :
    testFn (oneTest Ω h).1 x = 1 := by
  simp [testFn, oneTest]

lemma testFn_eq_ind [∀ i, DecidableEq (Ω i)] (τ : ∀ i, Option (Ω i)) (x : ∀ i, Ω i) :
    testFn τ x = if ∀ i b, τ i = some b → x i = b then 1 else 0 := by
  unfold testFn
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    rcases hτ : τ i with _ | b
    · rfl
    · simp [h i b hτ]
  · push Not at h
    obtain ⟨i, b, hτ, hne⟩ := h
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [hτ, hne]

/-- `f` is within `δ` of `span φ` in `L²(w)` (complex coefficients); equivalently the `L²`
projection error of `f` onto `span φ` is at most `δ`. -/
def SpanApprox {κ ι : Type*} [Fintype κ] [Fintype ι] (w : κ → ℝ) (φ : ι → κ → ℝ) (f : κ → ℂ)
    (δ : ℝ) : Prop :=
  ∃ c : ι → ℂ, Real.sqrt (∑ x, w x * ‖f x - ∑ a, c a * (φ a x : ℂ)‖ ^ 2) ≤ δ

end Seeds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Bounded analytic readouts on `U ⊆ ℂ^d`. -/
def AnalyticReadout (d : ℕ) (U : Set (Fin d → ℂ)) (B : ℝ) : Set ((Fin d → ℂ) → ℂ) :=
  {Gf | DifferentiableOn ℂ Gf U ∧ ∀ z ∈ U, ‖Gf z‖ ≤ B}

/-- The nominal root state of a directed root `s`: its dart. -/
def rootDart (s : HState V d) : NState V d := some (s.x, s.inc)

namespace PortNumbering

variable (P : PortNumbering G d)

variable (G) in
/-- The current angle at time `t` as a function of the nominal path (`0` if the replayed history
is dead). -/
def curAngle (lam : ℝ) (s : HState V d) (t : ℕ) (p : ℕ → NState V d) : ℝ :=
  stAngle G lam (P.histOf s p t)

variable (G) in
/-- The angle of the child through slot `k` at time `t` (`0` on failure). -/
def childAngle (lam : ℝ) (s : HState V d) (t : ℕ) (p : ℕ → NState V d) (k : Fin d) : ℝ :=
  stAngle G lam ((P.histOf s p t).bind fun st => P.child st k)

variable (G) in
/-- A readout `Gf` of the child angles, set to zero on invalidity. -/
def readoutVal (lam : ℝ) (s : HState V d) (t : ℕ) (Gf : (Fin d → ℂ) → ℂ)
    (p : ℕ → NState V d) : ℂ :=
  if (P.histOf s p t).isSome then Gf (fun k => (P.childAngle G lam s t p k : ℂ)) else 0

/-- The base tests `D_t(h)` at time `t` for the root `s`. -/
abbrev SeedTests (s : HState V d) (t h : ℕ) : Type :=
  Seeds.BaseTest (Seeds.SAlph (P.padQ t) (rootDart s) (padExp t)) h

/-- **The forecast estimate** (the paper's input, §2): for every time `t`, the current angle and
every bounded analytic readout of the child angles (zero on invalidity), as functions of the
seeds at time `t`, have `L²` projection error at most `e^{−L}` onto `span D_t(h)`, the norm being
taken under the original (product) seed law. -/
def ForecastEstimate (s : HState V d) (L : ℝ) (h : ℕ) (U : Set (Fin d → ℂ)) (B : ℝ) : Prop :=
  ∀ t : ℕ,
    Seeds.SpanApprox (Seeds.pmass (P.nomSeedLaw (rootDart s) t))
        (fun τ : P.SeedTests s t h => Seeds.testFn τ.1)
        (fun σ => ((P.curAngle G (lamC d) s t (P.nomDecode (rootDart s) t σ) : ℝ) : ℂ))
        (Real.exp (-L)) ∧
      ∀ Gf ∈ AnalyticReadout d U B,
        Seeds.SpanApprox (Seeds.pmass (P.nomSeedLaw (rootDart s) t))
          (fun τ : P.SeedTests s t h => Seeds.testFn τ.1)
          (fun σ => P.readoutVal G (lamC d) s t Gf (P.nomDecode (rootDart s) t σ))
          (Real.exp (-L))

end PortNumbering

/-- **The paper's forecast theorem** (Appendices D–E; *not proved here*): `h = L^{O_Δ(1)}`
suffices, uniformly for a fixed complex neighbourhood `U ⊇ [0, 2]^d` and bound `B`, for every
graph of maximum degree `≤ d + 1` with an injective port numbering, every good directed root
with at most `K0` initial vacancies besides its predecessor, and every `L ≥ 2 + log(n + H + 2)`
with `H = n + 1`.  `Good s` also admits a root whose incoming port is missing
(`P.nbr s.x s.inc = none`); this behaves like a vacant predecessor and slightly generalises the
paper's root "with an incoming edge whose predecessor is fixed vacant". -/
def ForecastTheorem : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (U : Set (Fin d → ℂ)) (B : ℝ) (K0 : ℕ), IsOpen U →
    (∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → (fun i => (y i : ℂ)) ∈ U) →
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), P.PortInj → P.Good s →
      (univ \ s.S).card ≤ K0 + 1 →
      ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
        P.ForecastEstimate s L ⌈L ^ C⌉₊ U B

namespace PortNumbering

variable (P : PortNumbering G d)

/-! ### Links to the record model of `Main.lean` -/

/-- The replayed history at time `t` reads the path only on `[0, t]`. -/
lemma histOf_congr (s : HState V d) {p p' : ℕ → NState V d} :
    ∀ t, (∀ i ≤ t, p i = p' i) → P.histOf s p t = P.histOf s p' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [histOf]
    rw [ih fun i hi => h i (by omega), h (t + 1) le_rfl]

lemma curAngle_nomPathRec (hinj : P.PortInj) (lam : ℝ) (s : HState V d) {H : ℕ}
    (w : Fin H → Fin d) {t : ℕ} (ht : t ≤ H) :
    P.curAngle G lam s t (P.nomPathRec (rootDart s) w) = P.Yrec G lam s H (⟨t, by omega⟩, w) := by
  unfold curAngle Yrec rootDart
  rw [P.histOf_nomPathRec hinj s w t ht]

/-- On the nominal path of a padded word, the child angles are the true angles pulled through
the slots (`0` on failure), i.e. the inputs of the response `F(C(·))` of `RegressionRun`. -/
lemma childAngle_nomPathRec (hinj : P.PortInj) (lam : ℝ) (s : HState V d) {H : ℕ}
    (w : Fin H → Fin d) {t : ℕ} (ht : t < H) (k : Fin d) :
    P.childAngle G lam s t (P.nomPathRec (rootDart s) w) k
      = pullFn (P.truePull s H) (P.Yrec G lam s H) k (⟨t, by omega⟩, w) := by
  unfold childAngle rootDart
  rw [P.histOf_nomPathRec hinj s w t ht.le]
  have hrs := P.recState_succ s H ht w k
  simp only [pullFn, truePull]
  rw [dif_pos (show ((⟨t, by omega⟩ : Fin (H + 1)) : ℕ) < H from ht)]
  by_cases hl : (P.recState s H (⟨t + 1, by omega⟩, Function.update w ⟨t, ht⟩ k)).isSome
  · rw [if_pos hl]
    simp only [Yrec]
    rw [hrs]
  · rw [if_neg hl]
    rw [hrs] at hl
    rcases hb : (P.recState s H (⟨t, by omega⟩, w)).bind fun s' => P.child s' k with _ | st
    · rfl
    · rw [hb] at hl; simp at hl

/-- The current angle of the decoded seeds, against any test function of the angle, has the
law of the true angle under uniform padded words. -/
theorem pexp_curAngle (hd : 1 ≤ d) (hinj : P.PortInj) (lam : ℝ) (s : HState V d) {t H : ℕ}
    (ht : t ≤ H) (g : ℝ → ℝ) :
    Seeds.pexp (P.nomSeedLaw (rootDart s) t)
        (fun σ => g (P.curAngle G lam s t (P.nomDecode (rootDart s) t σ)))
      = ∑ w : Fin H → Fin d, ((d : ℝ)⁻¹) ^ H * g (P.Yrec G lam s H (⟨t, by omega⟩, w)) := by
  have h := P.pexp_nomDecode_eq_words hd (rootDart s) ht
    (fun q => g (P.curAngle G lam s t (extPath q)))
  have hext : ∀ X : ℕ → NState V d,
      P.curAngle G lam s t (extPath fun i : Fin (t + 1) => X i) = P.curAngle G lam s t X := by
    intro X
    unfold curAngle
    rw [P.histOf_congr s (p := extPath fun i : Fin (t + 1) => X i) (p' := X) t
      fun i hi => by simp [extPath, min_eq_left hi]]
  simp only [hext] at h
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [P.curAngle_nomPathRec hinj lam s w ht]

/-- **The seed-law `L²` norm of the current angle is its live-law norm**: with
`µ_t = trueLaw s H t`, `E_seeds[Y_t²] = ‖Y‖²_{2, µ_t}`. -/
theorem pexp_curAngle_sq (hd : 1 ≤ d) (hinj : P.PortInj) (lam : ℝ) (s : HState V d)
    {t H : ℕ} (ht : t ≤ H) :
    Seeds.pexp (P.nomSeedLaw (rootDart s) t)
        (fun σ => P.curAngle G lam s t (P.nomDecode (rootDart s) t σ) ^ 2)
      = wnorm (P.trueLaw s H t) (P.Yrec G lam s H) ^ 2 := by
  rw [P.pexp_curAngle hd hinj lam s ht (fun y => y ^ 2),
    wnorm_sq (P.trueLaw_nonneg s H t), P.sum_trueLaw_slice s H t ht]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold trueLaw
  by_cases hl : (P.recState s H (⟨t, by omega⟩, w)).isSome
  · rw [if_pos ⟨rfl, hl⟩]
  · rw [if_neg (fun h => hl h.2)]
    have : P.recState s H (⟨t, by omega⟩, w) = none := Option.not_isSome_iff_eq_none.mp hl
    simp [Yrec, this, stAngle]

end PortNumbering

end CriticalCounting
