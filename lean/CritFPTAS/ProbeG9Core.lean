import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probe (G9), part 1: the length/arithmetic core of shortening §1.1 (`ProbeG9Core`)

Probe track G9 (packet item A3 of `reports/simplify/phase0/R01-HUMAN-REVIEW-PACKET.md`).  Report:
`reports/simplify/probe/G9-lean.md`.  This file is **outside the root** (not imported by
`CritFPTAS.lean`); it imports Mathlib only.  Status of everything below: **FORMAL-COND** — each
theorem is proved (no `sorry`), conditional on the named geometric steps listed here, each of which
is one step of the informal argument of `proof/shortening.md:30–34`, or of its two independent
re-derivations `reports/simplify/probe/G9-derivation-A.md` (A) and `-B.md` (B).

Lengths are natural numbers (graph and tree distances, depths, positions) or reals (the source's
decoupled bounds); `δ, ω, β` are reals.

## What is formalized

* §0 `arith_lemma`: `(1−2δ)(1+δ) < 1−δ` under `0 < 2δ ≤ ω < 1/4` (`shortening.md:34`), and the
  form actually used, `coeff_gap`: `2δ² ≤ (1−δ) − (1−ω)(1+δ)`.
* §1 **The source's route** (decoupled bounds, `shortening.md:32–34`).  `SourceBounds` = the four
  length bounds; `source_r_bounded`: `r ≤ R0 = (c_N + c_L + c_S)/(2δ²)` ("these bounds force `r`
  bounded").  `SourceSteps` = the case-by-case steps of `:32–34` at one site;
  `source_close_bounded` and `source_I4`: `dist ≥ δr − C` with the explicit
  `C = max C₀ (δ·R0)` ("Increasing `C` proves the assertion").  `R0` does not depend on `C₀`, so
  "increasing `C`" is not circular.
* §2 **The sharp route** (A Lemma SL = B Lemma C; no additive constant at reached roots).
  `RootSteps` = the facts at a reached root; `lemma_SL`: `δ·r_y < dist(y, v_o)` under the sharp
  condition `δ ≤ ω(1+δ)` (implied by the source condition, `sharp_of_paramOK`) and a positive (K4)
  buffer `β`.  `SiteSteps` = displacement from the site to the root of its piece;
  `theorem_I4`: `dist(s, v_o) ≥ δr − C_Z` with `C_Z = (1+δ)h₀ + δ` (B's constant).
  `sourceBounds_of_root`: the sharp facts imply the source's bounds with `c_N = h₀`,
  `c_L = c_S = 0`, so the source's route closes with `R0 = h₀/(2δ²)` (`source_route_closes`).
* §3 **(G9)**: `g9_affine` (`δt ≤ m + D_c + C_Z`, the affine form of repair R1 of A and B),
  `g9_lumped` / `g9_nat` (`t ≤ C₁(1+m)` with `C₁ = (D_c + C_Z + 1)/δ`, resp. its ceiling; this is
  `FGeom.FG9` of the non-root module `SCPhiFilter`, restated here because that module is not in
  the official build), `g9_shifted` (`t = 0`), and the end-to-end `g9_of_steps`.

## Named hypotheses (the geometric steps; each cites its source)

`SourceSteps` (one site `s`, depth `r`, distance `ds` to a tested ordinary pivot `v_o`; the steps
after the first are stated under the closeness assumption `ds < δr − C₀` of `:32`, as in the
source):
* `close_natural` — `shortening.md:32` "If the distance of the site is less than `δr−C` with `C`
  sufficiently large, this root has a close target. Therefore the reduced walk there is natural";
* `natural_prefix` — `:32` "and the initial natural part of the route has length at least
  `(1−δ)r−O(B)`";
* `side_none` — `:34` "On an ordinary side such a prefix cannot occur" (B R4(a): also a
  non-successor directional slot, whose root is off both backbone edges, R04 (I3));
* `forward_lag` — `:34` "On a direction it is forward, since the incoming edge is forbidden. Its
  target is ahead at lag at most `(1+δ)r+O(B)`";
* `gap_le_lag` — `:34` "Thus the next prescribed stop has distance `g` at most this large"
  (projection.md:66 "the first position belonging to another selected core"; R04 F1 (D4*));
* `gapExc_none` — `:34` "At the bounded gap exception there is no successor short trajectory";
* `succ_upper` — `:34` "On the successor an actual short trajectory either leaves the natural path
  before the artificial shell or enters a bounded last piece before that shell. It therefore has
  initial natural length at most `(1−ω)g+O(B)`".

`RootSteps` (a reached block root `y ≠` slot root, depth `ry`, distance `dy` to `v_o`):
* `close_natural` — A Cor. 1′ / B Lemma A, from `shortening.md:32` "a nonnatural witness at the
  root of any reached block forces the preceding regular block to stop, by `D_*` in (Z1)" and the
  witness definition `:7` ("A witness requires `dist(w,o) ≤ δr` and the nonnatural condition");
* `depth_pos` (`1 ≤ ry`) and `cancel_le` (`j ≤ dy`: cancellation only at the join, A Lemma 2,
  B Lemma B);
* `natural_walk` — A Lemma 2 / B Lemma B (the reduced walk = arm then geodesic with `j` cancelled
  pairs at the join, equal to the backbone segment): `ry ≤ N + j` and `lag + 2j = ry + dy`;
* `side_none` — as above (`:34`), guarded by `j < ry` (the reduced walk contains the first leg
  step; without the guard the statement is false at far roots whose geodesic retraces the arm);
* `gap_le_lag` — as above (`:34`; a natural walk containing the first step `v_i → v_{i+1}` is
  forward, so its target is a later ordinary pivot, and the stop precedes it, R04 F1 (D4*)), same
  guard;
* `succ_upper` — A Lemma 3 / B Lemma C case 3, the (K4) reading (`projection.md:66–68`, R04 (I2)):
  on the successor slot, a reached root on a genuine leg has natural run
  `N ≤ (1−ω)g − β` with `β = 4B_buf + 4 > 0`; case (a) of (K4) (bounded gap) has no legs.

`SiteSteps` (a site `s` at depth `r` and the root `y` of its piece): `below` (`y` is on the route
of `s`), `disp` (`shortening.md:32` "within `2B+1` steps"; A: `h₀ = B+1`; B: `B₁ ≤ B_blk + 1`),
`tri` (triangle inequality along the tree route `y → s`).  The alternative `ry ≤ 1` is the slot
root ("distinct from the start", `:32`), whose piece is absorbed in the constant.

(G9): `hI4` (Theorem I4 at the end `w` of the receiving prefix; `o ∉ W′`, `shortening.md:3`,
`cover.md:32`), `hcontact` (`shortening.md:34` "by the triangle inequality": `dist(w, v_o) ≤ m + D_c`,
R04 §4.9).

What stays informal (the geometric content of these steps) is listed in the report.
-/

namespace CritFPTAS.ProbeG9

/-! ## 0. Parameters and the arithmetic lemma -/

/-- **The source parameter condition** (`shortening.md:32`: "Use the natural stop of (K4) with
parameters `0<2δ≤ω<1/4`"). -/
structure ParamOK (δ ω : ℝ) : Prop where
  pos : 0 < δ
  two_le : 2 * δ ≤ ω
  lt_quarter : ω < 1 / 4

/-- **The arithmetic lemma** (`shortening.md:34`: "Since `(1−2δ)(1+δ)<1−δ`, these bounds force `r`
bounded"), under `0 < 2δ ≤ ω < 1/4`.  Indeed `(1−2δ)(1+δ) = 1 − δ − 2δ²`. -/
theorem arith_lemma {δ ω : ℝ} (h : ParamOK δ ω) : (1 - 2 * δ) * (1 + δ) < 1 - δ := by
  have hδ := h.pos
  nlinarith [mul_pos hδ hδ]

/-- The exact identity behind `arith_lemma` (A §3.5, B §4.1: "`(1−2δ)(1+δ) = 1−δ−2δ²`"). -/
theorem arith_identity (δ : ℝ) : (1 - 2 * δ) * (1 + δ) = 1 - δ - 2 * δ ^ 2 := by ring

/-- **The form of the arithmetic lemma that the source's route uses**: with `ω ≥ 2δ` the
coefficient gap `(1−δ) − (1−ω)(1+δ)` is at least `2δ²` (A §3.5: "With `ω ≥ 2δ` the coefficient gap
is `(1−δ) − (1−2δ)(1+δ) = 2δ² > 0`"). -/
theorem coeff_gap {δ ω : ℝ} (h : ParamOK δ ω) : 2 * δ ^ 2 ≤ (1 - δ) - (1 - ω) * (1 + δ) := by
  have hδ := h.pos
  have h2 := h.two_le
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (le_of_lt (by linarith : (0 : ℝ) < 1 + δ))]

/-- `(1−ω)(1+δ) < 1−δ` under the source condition (`(1−ω)(1+δ) ≤ (1−2δ)(1+δ) < 1−δ`). -/
theorem arith_lemma_omega {δ ω : ℝ} (h : ParamOK δ ω) : (1 - ω) * (1 + δ) < 1 - δ := by
  have := coeff_gap h
  have hδ := h.pos
  nlinarith [mul_pos hδ hδ]

/-- **The sharp condition is implied by the source condition** (A R3, B R3: "the proof needs only
`ω(1+δ) ≥ δ`; `0 < 2δ ≤ ω < 1/4` implies it"). -/
theorem sharp_of_paramOK {δ ω : ℝ} (h : ParamOK δ ω) : δ ≤ ω * (1 + δ) := by
  have hδ := h.pos
  have h2 := h.two_le
  nlinarith

/-! ## 1. The source's route (decoupled bounds, `shortening.md:32–34`) -/

/-- **The four length bounds of `shortening.md:32–34`** at a site of pivot depth `r` with a close
tested target.  `N` is the initial natural length of the site's route (one quantity: the route is
the actual short trajectory on the successor), `lag` the lag of the target, `g` the distance to the
next prescribed stop; `cN, cL, cS` are the three `O(B)` terms. -/
structure SourceBounds (δ ω cN cL cS : ℝ) (r N lag g : ℝ) : Prop where
  /-- `:32` "the initial natural part of the route has length at least `(1−δ)r−O(B)`" -/
  nat_lower : (1 - δ) * r - cN ≤ N
  /-- `:34` "Its target is ahead at lag at most `(1+δ)r+O(B)`" -/
  lag_upper : lag ≤ (1 + δ) * r + cL
  /-- `:34` "Thus the next prescribed stop has distance `g` at most this large" -/
  gap_le_lag : g ≤ lag
  /-- `:34` "It therefore has initial natural length at most `(1−ω)g+O(B)`" -/
  succ_upper : N ≤ (1 - ω) * g + cS

/-- **The depth bound `R₀`** of the source's route: `(c_N + c_L + c_S)/(2δ²)`.  It depends on
`δ` and the three `O(B)` terms only — not on `ω` beyond `ω ≥ 2δ`, and not on the constant `C` of
the assertion (A §3.5: "The bound `r_*` does not depend on `C`"). -/
noncomputable def R0 (δ cN cL cS : ℝ) : ℝ := (cN + cL + cS) / (2 * δ ^ 2)

/-- **"These bounds force `r` bounded"** (`shortening.md:34`): from the four length bounds and
`0 < 2δ ≤ ω < 1/4`, `r ≤ R₀ = (c_N + c_L + c_S)/(2δ²)` (for `c_L ≥ 0`). -/
theorem source_r_bounded {δ ω cN cL cS : ℝ} (hp : ParamOK δ ω) (hcL : 0 ≤ cL)
    {r N lag g : ℝ} (hr : 0 ≤ r) (h : SourceBounds δ ω cN cL cS r N lag g) :
    r ≤ R0 δ cN cL cS := by
  have hδ := hp.pos
  have hgap := coeff_gap hp
  have h1ω : 0 ≤ 1 - ω := by linarith [hp.lt_quarter]
  have hω : 0 ≤ ω := by linarith [hp.two_le]
  have hg : (1 - ω) * g ≤ (1 - ω) * lag := mul_le_mul_of_nonneg_left h.gap_le_lag h1ω
  have hl : (1 - ω) * lag ≤ (1 - ω) * ((1 + δ) * r + cL) :=
    mul_le_mul_of_nonneg_left h.lag_upper h1ω
  have key : ((1 - δ) - (1 - ω) * (1 + δ)) * r ≤ cN + (1 - ω) * cL + cS := by
    have h1 := h.nat_lower
    have h2 := h.succ_upper
    nlinarith
  have h3 : 2 * δ ^ 2 * r ≤ ((1 - δ) - (1 - ω) * (1 + δ)) * r :=
    mul_le_mul_of_nonneg_right hgap hr
  have h4 : (1 - ω) * cL ≤ cL := by nlinarith
  unfold R0
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The case-by-case steps of `shortening.md:32–34` at one site** `s` (pivot depth `r`, graph
distance `ds` to a tested ordinary pivot `v_o`), for the closeness constant `C₀` ("with `C`
sufficiently large").  `natural`: the reduced walk at the reached root is natural;
`offBackbone`: the slot root is off both backbone edges (ordinary side, or a non-successor
directional slot); `gapExc`: the bounded-gap exception of (K4).  Each field is one sentence of the
source (see the module docstring). -/
structure SourceSteps (δ ω C₀ cN cL cS : ℝ) (r ds N lag g : ℝ)
    (natural offBackbone gapExc : Prop) : Prop where
  /-- `:32` "If the distance of the site is less than `δr−C` with `C` sufficiently large, this root
  has a close target. Therefore the reduced walk there is natural" -/
  close_natural : ds < δ * r - C₀ → natural
  /-- `:32` "and the initial natural part of the route has length at least `(1−δ)r−O(B)`" (under
  the closeness assumption of the same sentence) -/
  natural_prefix : ds < δ * r - C₀ → natural → (1 - δ) * r - cN ≤ N
  /-- `:34` "On an ordinary side such a prefix cannot occur." (`such a prefix`: the long natural
  prefix of a close site) -/
  side_none : ds < δ * r - C₀ → natural → offBackbone → False
  /-- `:34` "On a direction it is forward, since the incoming edge is forbidden. Its target is
  ahead at lag at most `(1+δ)r+O(B)`." -/
  forward_lag : ds < δ * r - C₀ → natural → ¬ offBackbone → lag ≤ (1 + δ) * r + cL
  /-- `:34` "Thus the next prescribed stop has distance `g` at most this large." -/
  gap_le_lag : ds < δ * r - C₀ → natural → ¬ offBackbone → g ≤ lag
  /-- `:34` "At the bounded gap exception there is no successor short trajectory." -/
  gapExc_none : ¬ offBackbone → gapExc → False
  /-- `:34` "On the successor an actual short trajectory … has initial natural length at most
  `(1−ω)g+O(B)`." -/
  succ_upper : ¬ offBackbone → ¬ gapExc → N ≤ (1 - ω) * g + cS

/-- The four length bounds follow from the steps at a close site. -/
theorem sourceBounds_of_steps {δ ω C₀ cN cL cS : ℝ} {r ds N lag g : ℝ}
    {natural offBackbone gapExc : Prop}
    (h : SourceSteps δ ω C₀ cN cL cS r ds N lag g natural offBackbone gapExc)
    (hclose : ds < δ * r - C₀) : SourceBounds δ ω cN cL cS r N lag g := by
  have hn := h.close_natural hclose
  have hob : ¬ offBackbone := fun hob => h.side_none hclose hn hob
  have hge : ¬ gapExc := fun hge => h.gapExc_none hob hge
  exact ⟨h.natural_prefix hclose hn, h.forward_lag hclose hn hob, h.gap_le_lag hclose hn hob,
    h.succ_upper hob hge⟩

/-- **"These bounds force `r` bounded"** at a close site (`shortening.md:32–34`). -/
theorem source_close_bounded {δ ω C₀ cN cL cS : ℝ} (hp : ParamOK δ ω) (hcL : 0 ≤ cL)
    {r ds N lag g : ℝ} {natural offBackbone gapExc : Prop} (hr : 0 ≤ r)
    (h : SourceSteps δ ω C₀ cN cL cS r ds N lag g natural offBackbone gapExc)
    (hclose : ds < δ * r - C₀) : r ≤ R0 δ cN cL cS :=
  source_r_bounded hp hcL hr (sourceBounds_of_steps h hclose)

/-- **The constant of the assertion** on the source's route: `C = max C₀ (δ·R₀)`. -/
noncomputable def sourceC (δ C₀ cN cL cS : ℝ) : ℝ := max C₀ (δ * R0 δ cN cL cS)

/-- **Theorem (I4) on the source's route, FORMAL-COND** (`shortening.md:32`: "Every site at pivot
depth `r` on a genuine retained trajectory … has distance at least `δr−C` from each tested ordinary
pivot"; `:34`: "Increasing `C` proves the assertion").  Constants `δ, ω, C₀, c_N, c_L, c_S` first;
then every site satisfying the steps of `SourceSteps` has `ds ≥ δr − C` with
`C = max C₀ (δ·(c_N + c_L + c_S)/(2δ²))`. -/
theorem source_I4 {δ ω C₀ cN cL cS : ℝ} (hp : ParamOK δ ω) (hcL : 0 ≤ cL)
    {r ds N lag g : ℝ} {natural offBackbone gapExc : Prop} (hr : 0 ≤ r) (hds : 0 ≤ ds)
    (h : SourceSteps δ ω C₀ cN cL cS r ds N lag g natural offBackbone gapExc) :
    δ * r - sourceC δ C₀ cN cL cS ≤ ds := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hC₀ : C₀ ≤ sourceC δ C₀ cN cL cS := le_max_left _ _
  have hCR : δ * R0 δ cN cL cS ≤ sourceC δ C₀ cN cL cS := le_max_right _ _
  have hclose : ds < δ * r - C₀ := by linarith
  have hrR := source_close_bounded hp hcL hr h hclose
  have : δ * r ≤ δ * R0 δ cN cL cS := mul_le_mul_of_nonneg_left hrR (le_of_lt hp.pos)
  linarith

/-! ## 2. The sharp route (A Lemma SL = B Lemma C; A Theorem 1.1 = B Theorem I4) -/

/-- **The facts at a reached block root** `y ≠` slot root (depth `ry`, graph distance `dy` to a
tested ordinary pivot `v_o`), with `j` the number of cancelled pairs at the join of the reduced
walk, `N` the natural run of the leg to `y`, `lag = |o − i|`, `g` the (K4) gap, `β > 0` the (K4)
buffer.  Each field is one step of A §3 / B §§2–4 (see the module docstring). -/
structure RootSteps (δ ω β : ℝ) (ry dy : ℕ) (natural offBackbone : Prop) (j N lag g : ℕ) : Prop where
  /-- `y ≠` the pivot: a reached root has depth `≥ 1` (indeed `≥ 1 + L`; `geometry.md:7`, depth of
  the slot root is `1`). -/
  depth_pos : 1 ≤ ry
  /-- A Lemma 2, B Lemma B: cancellation at the join removes `j ≤ dy` steps from each side (the
  arm and the canonical geodesic are simple, so they cancel only at the join). -/
  cancel_le : j ≤ dy
  /-- A Cor. 1′, B Lemma A (`shortening.md:32` "a nonnatural witness at the root of any reached
  block forces the preceding regular block to stop, by `D_*` in (Z1)"): a close reached root is not
  a witness, so its reduced walk is natural. -/
  close_natural : (dy : ℝ) ≤ δ * ry → natural
  /-- A Lemma 2, B Lemma B: the natural reduced walk is the first `ry − j` leg steps followed by the
  last `dy − j` geodesic steps, equal to the backbone segment of length `lag`. -/
  natural_walk : natural → ry ≤ N + j ∧ lag + 2 * j = ry + dy
  /-- `shortening.md:34` "On an ordinary side such a prefix cannot occur" (B R4(a): also a
  non-successor directional slot).  Guard `j < ry`: the reduced walk contains the first leg step
  `v_i → x` (A Lemma 2: "Since `j ≤ ℓ ≤ δr < r`, the reduced walk contains the first leg step"),
  which is off both backbone edges. -/
  side_none : natural → j < ry → offBackbone → False
  /-- `shortening.md:34` "On a direction it is forward, since the incoming edge is forbidden. …
  Thus the next prescribed stop has distance `g` at most this large": a natural reduced walk
  containing the first leg step `v_i → v_{i+1}` runs forward to a later ordinary pivot, and the stop
  precedes it (R04 F1 (D4*)). -/
  gap_le_lag : natural → j < ry → ¬ offBackbone → g ≤ lag
  /-- A Lemma 3, B Lemma C case 3 (the (K4) reading, `projection.md:66–68`, R04 (I2)): on the
  successor slot a reached root on a genuine leg has `N ≤ (1−ω)g − β`. -/
  succ_upper : ¬ offBackbone → (N : ℝ) + β ≤ (1 - ω) * g

/-- **Lemma SL** (A §2 "Sharp Lemma SL", B §4 "Lemma C"), FORMAL-COND: under the sharp condition
`δ ≤ ω(1+δ)`, `δ < 1`, `ω ≤ 1/2` and a positive buffer `β`, every reached root satisfies
`dist(y, v_o) > δ·dep(y)`, with no additive constant. -/
theorem lemma_SL {δ ω β : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hω : ω ≤ 1 / 2)
    (hsharp : δ ≤ ω * (1 + δ)) (hβ : 0 < β) {ry dy : ℕ} {natural offBackbone : Prop}
    {j N lag g : ℕ} (h : RootSteps δ ω β ry dy natural offBackbone j N lag g) : δ * ry < dy := by
  by_contra hle
  replace hle := not_lt.1 hle
  have hn := h.close_natural hle
  obtain ⟨h1, h2⟩ := h.natural_walk hn
  -- the reduced walk contains the first leg step: `j ≤ dy ≤ δ·ry < ry`
  have hjr : j < ry := by
    have hr1 : (1 : ℝ) ≤ ry := by exact_mod_cast h.depth_pos
    have hjd : (j : ℝ) ≤ dy := by exact_mod_cast h.cancel_le
    have : δ * (ry : ℝ) < ry := by nlinarith
    exact_mod_cast (show (j : ℝ) < ry by linarith)
  have hob : ¬ offBackbone := fun hob => h.side_none hn hjr hob
  have hg := h.gap_le_lag hn hjr hob
  have hs := h.succ_upper hob
  have h1' : (ry : ℝ) ≤ N + j := by exact_mod_cast h1
  have h2' : (lag : ℝ) + 2 * j = ry + dy := by exact_mod_cast h2
  have hg' : (g : ℝ) ≤ lag := by exact_mod_cast hg
  have h1ω : 0 ≤ 1 - ω := by linarith
  have hω0 : 0 ≤ ω := by
    by_contra hneg
    replace hneg := not_le.1 hneg
    nlinarith
  have hgl : (1 - ω) * (g : ℝ) ≤ (1 - ω) * lag := mul_le_mul_of_nonneg_left hg' h1ω
  have hdy : (1 - ω) * (dy : ℝ) ≤ (1 - ω) * (δ * ry) := mul_le_mul_of_nonneg_left hle h1ω
  have hj : 0 ≤ (1 - 2 * ω) * (j : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg j)
  have hry : (δ - ω * (1 + δ)) * (ry : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg ry)
  nlinarith

/-- **Displacement facts for a site** `s` (depth `r`, graph distance `ds` to `v_o`) and the root
`y` of its piece (depth `ry`, distance `dy`). -/
structure SiteSteps (h₀ : ℕ) (r ry ds dy : ℕ) : Prop where
  /-- `y` lies on the tree route of `s` (`shortening.md:32` "use a reached root on its route"). -/
  below : ry ≤ r
  /-- `shortening.md:32` "within `2B+1` steps" (A: `h₀ = B+1`; B: `B₁ ≤ B_blk + 1`). -/
  disp : r ≤ ry + h₀
  /-- Triangle inequality in `G` along the tree route `y → s` of length `r − ry`. -/
  tri : dy ≤ ds + (r - ry)

/-- **The constant `C_Z = (1+δ)h₀ + δ`** (B §5, repair R2; A: `(1+δ)(B+1)` with `h₀ = B+1`). -/
noncomputable def CZ (δ : ℝ) (h₀ : ℕ) : ℝ := (1 + δ) * h₀ + δ

/-- **Theorem I4** (A Theorem 1.1, B Theorem I4; R04 (I4)), FORMAL-COND: every site `s` whose piece
root `y` is either the slot root (`ry ≤ 1`) or a reached root with the facts `RootSteps` satisfies
`dist(s, v_o) ≥ δr − C_Z`, `C_Z = (1+δ)h₀ + δ`. -/
theorem theorem_I4 {δ ω β : ℝ} {h₀ : ℕ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hω : ω ≤ 1 / 2)
    (hsharp : δ ≤ ω * (1 + δ)) (hβ : 0 < β)
    {r ry ds dy : ℕ} (hs : SiteSteps h₀ r ry ds dy)
    (hy : ry ≤ 1 ∨ ∃ (natural offBackbone : Prop) (j N lag g : ℕ),
      RootSteps δ ω β ry dy natural offBackbone j N lag g) :
    δ * r - CZ δ h₀ ≤ ds := by
  have hb : ((r - ry : ℕ) : ℝ) = (r : ℝ) - ry := Nat.cast_sub hs.below
  have hdisp : (r : ℝ) ≤ ry + h₀ := by exact_mod_cast hs.disp
  have htri : (dy : ℝ) ≤ ds + ((r - ry : ℕ) : ℝ) := by exact_mod_cast hs.tri
  have hbelow : (ry : ℝ) ≤ r := by exact_mod_cast hs.below
  have hds : (0 : ℝ) ≤ ds := Nat.cast_nonneg ds
  have hh₀ : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
  unfold CZ
  rcases hy with hslot | ⟨natural, offBackbone, j, N, lag, g, hroot⟩
  · have hslot' : (ry : ℝ) ≤ 1 := by exact_mod_cast hslot
    have : δ * (r : ℝ) ≤ δ * (1 + h₀) := mul_le_mul_of_nonneg_left (by linarith) hδ
    nlinarith
  · have hSL := lemma_SL hδ hδ1 hω hsharp hβ hroot
    rw [hb] at htri
    have : δ * ((r : ℝ) - ry) ≤ δ * h₀ := mul_le_mul_of_nonneg_left (by linarith) hδ
    nlinarith

/-- **Theorem I4 under the source condition** `0 < 2δ ≤ ω < 1/4` (which implies the sharp one). -/
theorem theorem_I4_param {δ ω β : ℝ} {h₀ : ℕ} (hp : ParamOK δ ω) (hβ : 0 < β)
    {r ry ds dy : ℕ} (hs : SiteSteps h₀ r ry ds dy)
    (hy : ry ≤ 1 ∨ ∃ (natural offBackbone : Prop) (j N lag g : ℕ),
      RootSteps δ ω β ry dy natural offBackbone j N lag g) :
    δ * r - CZ δ h₀ ≤ ds :=
  theorem_I4 (le_of_lt hp.pos) (by linarith [hp.lt_quarter, hp.two_le, hp.pos])
    (by linarith [hp.lt_quarter]) (sharp_of_paramOK hp) hβ hs hy

/-- **The sharp facts imply the source's decoupled bounds**, with explicit `O(B)` terms
`c_N = h₀`, `c_L = c_S = 0`, at a site `s` whose piece root `y` is close (A §3.5 "The source's own
route, checked with its constants"; B §4.1).  Uses in addition `j ≤ dy` (B Lemma B: "removes
`j ≤ ρ` steps"). -/
theorem sourceBounds_of_root {δ ω β : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
    {h₀ r ry dy j N lag g : ℕ} (hbelow : ry ≤ r) (hdisp : r ≤ ry + h₀)
    (hclose : (dy : ℝ) ≤ δ * ry) (hj : j ≤ dy)
    (hwalk : ry ≤ N + j ∧ lag + 2 * j = ry + dy) (hgap : g ≤ lag)
    (hsucc : (N : ℝ) + β ≤ (1 - ω) * g) :
    SourceBounds δ ω (h₀ : ℝ) 0 0 (r : ℝ) (N : ℝ) (lag : ℝ) (g : ℝ) := by
  have hb : (ry : ℝ) ≤ r := by exact_mod_cast hbelow
  have hd : (r : ℝ) ≤ ry + h₀ := by exact_mod_cast hdisp
  have hj' : (j : ℝ) ≤ dy := by exact_mod_cast hj
  have h1 : (ry : ℝ) ≤ N + j := by exact_mod_cast hwalk.1
  have h2 : (lag : ℝ) + 2 * j = ry + dy := by exact_mod_cast hwalk.2
  have hg : (g : ℝ) ≤ lag := by exact_mod_cast hgap
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hh₀ : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
  refine ⟨?_, ?_, hg, ?_⟩
  · -- `N ≥ ry − j ≥ (1−δ)ry ≥ (1−δ)r − h₀`
    have : (1 - δ) * (r : ℝ) ≤ (1 - δ) * (ry + h₀) := mul_le_mul_of_nonneg_left hd (by linarith)
    nlinarith
  · -- `lag = ry + dy − 2j ≤ (1+δ)ry ≤ (1+δ)r`
    have : δ * (ry : ℝ) ≤ δ * r := mul_le_mul_of_nonneg_left hb hδ
    nlinarith
  · linarith

/-- **The source's route closes with explicit constants**: at a close piece root, the site depth
satisfies `r ≤ h₀/(2δ²)` (A §3.5: "`r_y ≤ max(c_K4, 0)/(2δ²)`"; B §4.1). -/
theorem source_route_closes {δ ω β : ℝ} (hp : ParamOK δ ω) (hβ : 0 ≤ β)
    {h₀ r ry dy j N lag g : ℕ} (hbelow : ry ≤ r) (hdisp : r ≤ ry + h₀)
    (hclose : (dy : ℝ) ≤ δ * ry) (hj : j ≤ dy)
    (hwalk : ry ≤ N + j ∧ lag + 2 * j = ry + dy) (hgap : g ≤ lag)
    (hsucc : (N : ℝ) + β ≤ (1 - ω) * g) :
    (r : ℝ) ≤ R0 δ h₀ 0 0 := by
  have hδ1 : δ ≤ 1 := by linarith [hp.two_le, hp.lt_quarter, hp.pos]
  exact source_r_bounded hp le_rfl (Nat.cast_nonneg r)
    (sourceBounds_of_root (le_of_lt hp.pos) hδ1 hβ hbelow hdisp hclose hj hwalk hgap hsucc)

/-! ## 3. (G9) -/

/-- **(G9), affine form** (A R1 / B R1; R04 §4.9: "`dist(v_o, w) ≤ m + D_c`. … (I4) gives
`dist(w, v_o) ≥ δt − C_Z`. Hence `t ≤ (m + D_c + C_Z)/δ`"): `δt ≤ m + D_c + C_Z`. -/
theorem g9_affine {δ CZ' : ℝ} {Dc m t dist : ℕ} (hI4 : δ * t - CZ' ≤ dist)
    (hcontact : dist ≤ m + Dc) : δ * t ≤ m + Dc + CZ' := by
  have : (dist : ℝ) ≤ m + Dc := by exact_mod_cast hcontact
  linarith

/-- **(G9), lumped form with explicit `C₁ = (D_c + C_Z + 1)/δ`** (R04 Lemma F(f);
`geometry.md:91` "`t ≤ C_1(1+m)`"). -/
theorem g9_lumped {δ CZ' : ℝ} (hδ : 0 < δ) (hCZ : 0 ≤ CZ') {Dc m t dist : ℕ}
    (hI4 : δ * t - CZ' ≤ dist) (hcontact : dist ≤ m + Dc) :
    (t : ℝ) ≤ ((Dc : ℝ) + CZ' + 1) / δ * (1 + m) := by
  have ha := g9_affine hI4 hcontact
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD : (0 : ℝ) ≤ Dc := Nat.cast_nonneg Dc
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith

/-- **(G9) as the natural-number test `t ≤ C₁(1+m)`** with `C₁ = ⌈(D_c + C_Z + 1)/δ⌉₊`; this is
`FGeom.FG9 C₁ m t` of `SCPhiFilter` (`def FG9 (C₁ m t : ℕ) : Prop := t ≤ C₁ * (1 + m)`). -/
theorem g9_nat {δ CZ' : ℝ} (hδ : 0 < δ) (hCZ : 0 ≤ CZ') {Dc m t dist : ℕ}
    (hI4 : δ * t - CZ' ≤ dist) (hcontact : dist ≤ m + Dc) :
    t ≤ ⌈((Dc : ℝ) + CZ' + 1) / δ⌉₊ * (1 + m) := by
  have h1 := g9_lumped hδ hCZ hI4 hcontact
  have h2 : ((Dc : ℝ) + CZ' + 1) / δ * (1 + m) ≤ (⌈((Dc : ℝ) + CZ' + 1) / δ⌉₊ : ℝ) * (1 + m) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast le_trans h1 h2

/-- **Shifted targets** (`shortening.md:34` "with depth zero for shifted targets"; `geometry.md:93`
"A shift with `t=0` always satisfies this"). -/
theorem g9_shifted (C₁ m : ℕ) : (0 : ℕ) ≤ C₁ * (1 + m) := Nat.zero_le _

/-- **(G9) end to end, FORMAL-COND**: constants `δ, ω, β, h₀, D_c` with `0 < 2δ ≤ ω < 1/4` and
`β > 0` first; then for every contact whose receiving prefix ends at a site `w` of depth `t`
(piece root `y` the slot root or a reached root with `RootSteps`), with `dist(w, v_o) ≤ m + D_c`:
`δt ≤ m + D_c + C_Z` and `t ≤ C₁(1+m)`, `C_Z = (1+δ)h₀ + δ`, `C₁ = ⌈(D_c + C_Z + 1)/δ⌉₊`. -/
theorem g9_of_steps {δ ω β : ℝ} {h₀ Dc : ℕ} (hp : ParamOK δ ω) (hβ : 0 < β)
    {t ry ds dy m : ℕ} (hs : SiteSteps h₀ t ry ds dy)
    (hy : ry ≤ 1 ∨ ∃ (natural offBackbone : Prop) (j N lag g : ℕ),
      RootSteps δ ω β ry dy natural offBackbone j N lag g)
    (hcontact : ds ≤ m + Dc) :
    δ * t ≤ m + Dc + CZ δ h₀ ∧ t ≤ ⌈((Dc : ℝ) + CZ δ h₀ + 1) / δ⌉₊ * (1 + m) := by
  have hI4 := theorem_I4_param hp hβ hs hy
  have hCZ : 0 ≤ CZ δ h₀ := by
    unfold CZ
    have := hp.pos
    positivity
  exact ⟨g9_affine hI4 hcontact, g9_nat hp.pos hCZ hI4 hcontact⟩

end CritFPTAS.ProbeG9
