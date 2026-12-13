import CriticalCounting.HardCore.Walk.AppendixC
import CriticalCounting.HardCore.Geometry.GuardCut
import CriticalCounting.HardCore.Geometry.G5Capture
import CriticalCounting.HardCore.Forecast.PulseColumns
import CriticalCounting.HardCore.Forecast.GateScale

/-!
# Step 0: the uniform raw setup, before any grade

Paper (Appendix C and the dependency table, step 0): the geometry arguments derive (G1) globally on
ambient simple paths at degree at most `d + 1`, (G2) both deterministic and bare-tail, (G3), (G4)
off small raw mass, and (G5) on each good trunk; no estimate is conditioned on a named endpoint.
*"(G5) Off an event of probability `e^{-AL}` [...] every interval of the final word admits a
partition [...]; consequently, if `G(y, N_J) ≥ a > 4ε₀` then `G_{≤C(2b₀+1)/a}(y, N_J) ≥ a/2`."*

This module packages the proved Appendix C results into one statement, `RawGeometry d`, valid for
every `d ≥ 2` and uniformly over all finite simple graphs of maximum degree `≤ d + 1`
(`raw_geometry`). For a port numbering the degree hypothesis is automatic
(`Walk.degree_le_of_portNumbering`), so `RawGeometry` applies to every graph carrying an
injective port numbering (`ports_degree`).

* `segment_windows` is the one-line composite of `Geometry.stopped_windows_of_G4` (through
  `Walk.appendixC_claims`) with `Geometry.Bare.windows_segment`: off the *single* (G4) event, of
  probability `≤ e^{-AL}`, every contiguous subword `(word q l).drop a |>.take m` of the final word
  (not only every prefix) is `WindowReady` at every tolerance. The event is literally the
  `G4Claim` event (`Bare.breach`), with its own decider.
* `cells_small`: the cells of a `WindowReady` word are `Geometry.SmallCell`s, the hypothesis of the
  (G5) capture clause and of the D.2 restart estimate (`SmallCell.capture`, `SmallCell.restart`).
* `RawGeometry` also records (G1) (`Visits.G1_unconditional`), (G3) (`appendixC_G3`), the score
  claims and (G4) (`appendixC_claims`) and the (G5) restart in the exact form of
  `SmallCell.restart`.
* `columns_of_gate` restates `AllStart.columns_of_transport` with its geometric clock premise
  `hclock` discharged, for the gate score `A.w = gateScore G d τ` (`GateScale.gateClock`, which
  uses (G1) and the score moment).

Deviations: none in content; this is a composition of proved statements. The transfer from the bare
walk to runs with prior erasures is not part of this module (see `SlotPath.raw_collect`). No cost
model.

Review note (adversarial referee, 2026-12-13: sound repackaging). `raw_geometry` bundles proved
Appendix C results ((G1), (G3), score claims, (G4), (G4)/(G5) windows on every contiguous subword
off one `e^{−AL}` event, (G5) restart) uniformly over graphs of max degree `≤ d+1`, `d ≥ 2`, for
the bare walk only; the deterministic (G2) and the (G5) closing clause are not included.
`columns_of_gate` discharges only `hclock` of `columns_of_transport`. Nothing in this module feeds
`forecast_of_inputs`.
-/

noncomputable section

namespace CriticalCounting.HardCore.Induction

open Finset Real CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

/-- The (G1) constant `H_d` of `Visits.G1_unconditional` and `stopped_windows_of_G4`. -/
def g1H (d : ℕ) : ℝ := g1Const d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) 242

/-- The (G1) row coefficient `B_d` (so that `Σ_y G(x,y)² ≤ B_d log(2n)`). -/
def g1B (d : ℕ) : ℝ := 2 * (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) ^ 2 * ((d : ℝ) + 2)

theorem g1H_pos (d : ℕ) : 0 < g1H d := by unfold g1H g1Const; positivity

theorem g1B_pos (d : ℕ) : 0 < g1B d := by unfold g1B; positivity

/-- **(G4)/(G5) on every contiguous subword**, unconditional for `d ≥ 2`: the composite of
`stopped_windows_of_G4` with `GuardCut.windows_segment`. One exceptional event pays for every
offset `a`, every length `m` and every tolerance. -/
theorem segment_windows {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cb : ℝ, 0 < Cb ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ L : ℝ, 2 + Real.log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @runProb W _ _ G _ d q E dec ≤ Real.exp (-(A * L)) ∧
        ∀ l, ¬E l → ∀ a m, WindowReady G d ⌈Cb * L⌉₊ (g1H d)
          (g1B d * Real.log (2 * Fintype.card W)) (L ^ κ) (((word q l).drop a).take m) := by
  obtain ⟨Cb, hCb, h4⟩ := (appendixC_claims hd).2.2.2.2
  refine ⟨Cb, hCb, fun A hA => ?_⟩
  obtain ⟨κ, hκ⟩ := h4 A hA
  refine ⟨κ, ?_⟩
  intro W _ _ G _ hdeg L hL q hq
  have hn : 1 ≤ Fintype.card W := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  have hn' : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have hβ : 0 < g1B d * Real.log (2 * Fintype.card W) :=
    mul_pos (g1B_pos d) (Real.log_pos (by linarith))
  have hP : 0 ≤ L ^ κ := pow_nonneg (by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Fintype.card W + 2)]) _
  have hG1 := (Visits.G1_unconditional hd hdeg).2
  refine ⟨_, _, hκ W G hdeg L hL q hq, ?_⟩
  intro l hl a m
  exact Bare.windows_segment (by omega) hdeg (g1H_pos d) hβ hP hG1.1 hG1.2 hl a m

/-- The cells of a `WindowReady` partition are exactly the `SmallCell`s consumed by the (G5)
capture clause and the D.2 restart estimate. -/
theorem cells_small {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d b : ℕ} {H β P : ℝ} {w : List V}
    (hw : WindowReady G d b H β P w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (a : ℕ → ℕ), (K : ℝ) ≤ windowCost d (Fintype.card V) b H β P ε ∧
      a 0 = 0 ∧ a K = w.length ∧ (∀ k < K, a k < a (k + 1)) ∧
      ∀ k < K, SmallCell G d b w (Ico (a k) (a (k + 1))) ε := by
  obtain ⟨K, a, hK, h0, hl, hinc, hcent⟩ := hw.2.2 ε hε
  exact ⟨K, a, hK, h0, hl, hinc, fun k hk y => hcent k hk y⟩

/-- **The uniform raw geometry of Appendix C**, as consumed downstream: score claims and (G4),
(G1), (G3), (G4)/(G5) on all contiguous subwords off one event, and the (G5) restart. -/
structure RawGeometry (d : ℕ) : Prop where
  claims : AdditiveScoreClaim d ∧ SpineScoreClaim d ∧ BSumClaim d ∧ G2TailClaim d ∧ G4Claim d
  g1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) →
      (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
      (∀ j x y, greenJ G d j x y ≤ g1H d / ((j : ℝ) + 1) ^ 2) ∧
      (∀ x, ∑ y, green G d x y ^ 2 ≤ g1B d * Real.log (2 * Fintype.card V))
  g3 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (r : ℕ) (x z : V),
      ∑ w, green G d x w * greenLe G d r w z ≤
        (r + 1) * (bubbleConst d * Real.log (2 * Fintype.card V)) * green G d x z ∧
      ∑ w, greenLe G d r x w * greenLe G d r w z ≤
        (r + 1) * (bubbleConst d * Real.log (2 * Fintype.card V)) * greenLe G d (2 * r) x z
  segments : ∃ Cb : ℝ, 0 < Cb ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ L : ℝ, 2 + Real.log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @runProb W _ _ G _ d q E dec ≤ Real.exp (-(A * L)) ∧
        ∀ l, ¬E l → ∀ a m, WindowReady G d ⌈Cb * L⌉₊ (g1H d)
          (g1B d * Real.log (2 * Fintype.card W)) (L ^ κ) (((word q l).drop a).take m)
  restart : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (b : ℕ) (w : List V) (I : Finset ℕ) (ε a : ℝ),
      SmallCell G d b w I ε → 0 < ε → 4 * ε < a → ∀ x : V,
      ∃ c, (I.filter (fun i => ¬Far b c i)).card ≤ 2 * b + 1 ∧
        (∑ i ∈ I.filter (fun i => Far b c i), greenN G d x (nbAt G w i)) ≤ ε ∧
        ∀ (p : List V), x :: p ∈ SP G →
        ∀ (E : List V → Prop) [DecidablePred E],
          (∀ l, E l → ∃ z ∈ word (x :: p) l,
            ∃ S ⊆ (I.filter (fun i => Far b c i)).biUnion (nbAt G w), a ≤ greenN G d z S) →
          runProb G d (x :: p) E ≤
            2 * ((captureRadius d b (captureH d) a : ℝ) + 1) *
              (2 * (captureM d) ^ 2 * ((d : ℝ) + 2) * Real.log (2 * Fintype.card V)) * ε / a

/-- **Step 0**: the uniform raw geometry holds for every `d ≥ 2`. -/
theorem raw_geometry {d : ℕ} (hd : 2 ≤ d) : RawGeometry d where
  claims := appendixC_claims hd
  g1 := fun _ _ _ _ _ hdeg => Visits.G1_unconditional hd hdeg
  g3 := fun _ _ _ _ _ hdeg r x z => appendixC_G3 hd hdeg r x z
  segments := segment_windows hd
  restart := fun _ _ _ _ _ hdeg _ _ _ _ _ hw hε ha x => hw.restart hd hdeg hε ha x

/-- Every graph carrying a port numbering of degree `d` has maximum degree `≤ d + 1`, so
`RawGeometry d` applies to it. -/
theorem ports_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) : ∀ v, G.degree v ≤ d + 1 :=
  degree_le_of_portNumbering P

section Gate

open ForecastLayers.Dyadic ForecastLayers.Dyadic.Branch ForecastLayers.Dyadic.Branch.Physical
  ForecastLayers.Dyadic.Branch.Physical.Scored ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
  ForecastSwap.LiftedPulse RawRowTrial

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}

/-- `AllStart.columns_of_transport` with its geometric premise `hclock` discharged: for the gate
score `A.w = gateScore G d τ` the Green-form clock is `GateScale.gateClock` (step 0 input). The
remaining premises are the analytic ones (`hX`, `hmult`, `hlog`) and parameter inequalities. -/
theorem columns_of_gate (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)
    (hd : 2 ≤ d) (hinj : P.PortInj)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K)
    {τ δ X C W : ℝ} (hτ : 0 ≤ τ) (hδ : δ ≤ γ + 1) (hC : 0 ≤ C)
    (hw : A.w = gateScore G d τ)
    (hX : ∀ x, (∑ y, green G d x y *
      intensity (wordsAt P s t r c) (passing P s t r E c) y) ≤ X)
    (hsmall : (R : ℝ) * (β ^ 2 * K) ≤ 1)
    (htax : ∀ q, q < R → ((cells r : ℝ) * crude (cells r) q β) *
      (2 * (Fintype.card V : ℝ) * Real.exp (-(τ * δ))) ≤ 1)
    (habs : 5 * X + C * (d : ℝ) ^ 2 * W + 1 ≤ K)
    (hmult : ∀ q, q < R → Grades A R γ β K q →
      ∀ b : HState V d, P.Good b → (∃ y, P.nbr b.x b.inc = some y) →
      ∀ H : Finset V, baseline P s t r c ⊆ H →
        Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q + 1) + δ →
      ∀ j a, 0 < passing P s t r E c j a → b.x ∉ wordsAt P s t r c j a →
        Mult (passing P s t r E c) β q C
          (factor P H (wordsAt P s t r c) (ordered P s t r c) b j a))
    (hlog : ∀ q, q < R →
      (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
      ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
        Allowed A (band A R γ (q + 1)) st H →
      raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
        (passing P s t r E c) β q) (st.S.card + 1) (start P st hs) ≤ W) :
    ColumnStep A R γ β K :=
  columns_of_transport A R γ β K hd hinj hγ hβ hK hτ hδ hC
    (fun x => by rw [hw]; exact gateClock P hd hτ x) hX hsmall htax habs hmult hlog

end Gate

end CriticalCounting.HardCore.Induction
