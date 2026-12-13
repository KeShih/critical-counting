import CriticalCounting.HardCore.Forecast.SlotPath
import CriticalCounting.HardCore.Forecast.ScoreDefs
import CriticalCounting.HardCore.Forecast.RawClock

/-!
# Geometric X and omitted-row cost for the physical U14 transfer

X is the Green potential of the fresh hit intensity, with no positive-atom
lower bound and no division by the number of types. The omitted mass
uses a nonnegative, possibly rescaled score on the permanent prior and
all earlier static erasures. The tested threshold excludes only strict
excess; a path needs no validity against the fixed prior H.

Integration notes (review). Status: sound. Two conditional suppliers for RawPulse.raw_column at a fresh start (start P s hs), with the same horizon n and prior H. (1) raw_hit (PortInj, μ ≥ 0): raw_n(hitMass P J μ)(start) ≤ X := Σ_y G(s.x,y)·intensity J μ y = Σ_j E_{μ_j} G(s.x,J_j). The proof is exact via hit_eq_collect and SlotPath.raw_collect, with no factors of d, n or m. Whether X is polynomially bounded is the profile-family score Σ_j G(x,A_j) of ScoredRoots scope (i). It is NOT proved. (2) raw_missed (d ≥ 2, PortInj, w ≥ 0, V\s.S ⊆ H, τ ≥ 0): assume hR, 4τ·sup_x Σ_y G(x,y)·w(N[y]) ≤ 1. Then raw_n(missed(testedScore P H w δ))(start) ≤ 2n·e^{−τδ}. Each departure is charged the full closed neighbourhood of the parent pivot (priorScore_step), and overlaps are not credited. hR is NOT derived from Scored.Certificate (pointwise `terminal` bound, charge ≤ 1 per passing word); with `terminal` alone, τ ≲ 1/(terminal·sup_x G(x,V)) and the tail is vacuous in effect. So the ε input is conditional on a new Green first-moment score estimate, and it needs δ ≳ τ^{-1}log(2n·m·crude). Trials (B pointwise, C = Mult) must then hold at all rows with priorScore ≤ charge H + δ. With w = Certificate.w and δ = γ+1 these are the rows covered by AllStart.Grades' band, but the glue is not written: a descendant row u must be Allowed for H ∪ (V\u.S), and physical H u must be identified with physical (H ∪ (V\u.S)) u. RootCap's H = ∅ convention must be replaced by H ⊇ V\st.S. Not closed: B, C and W of raw_column, the smallness of X, and hR. These are D.3/E inputs; no D.2 item is closed here. No cost model. Contributed through the Dot handoff resumed-forecast-20261213/hc-slot-geometry.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-geometry (sha256 1c865094...; lint fixes: two omit lines); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse
open Finset RawRowTrial ForecastLayers.Dyadic.Branch.Physical
open HardCore.Walk (green)
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)
  (H : Finset V) (w : V → ℝ) {m : ℕ} {Ω : Fin m → Type*}
  [∀ j, Fintype (Ω j)] {μ : ∀ j, Ω j → ℝ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem hit_eq_collect (J : ∀ j, Ω j → Finset V) (μ : ∀ j, Ω j → ℝ) :
    hitMass P J μ = collect P (intensity J μ) := by
  funext t
  cases ht : t.val <;> simp [hitMass, hit, intensity, collect, ht]

/-- Actual fresh-hit charge. No extra factors of d, number of generations,
or number of types multiply the Green potential. -/
theorem raw_hit (hinj : P.PortInj) (J : ∀ j, Ω j → Finset V)
    (hμ : ∀ j a, 0 ≤ μ j a) (n : ℕ) (s : HState V d) (hs : P.Good s) :
    raw (step P) (hitMass P J μ) n (start P s hs) ≤
      ∑ y, green G d s.x y * intensity J μ y := by
  rw [hit_eq_collect]
  apply raw_collect P hinj _ _ n _ (s := s) rfl
  intro y
  exact sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (hμ i a)
    (by split <;> norm_num)

omit [DecidableRel G.Adj] in
theorem priorScore_nonneg (hw : ∀ y, 0 ≤ w y) (t : Slot P) : 0 ≤ priorScore P H w t := by
  unfold priorScore
  cases t.val with
  | none => exact le_rfl
  | some a => exact Scored.charge_nonneg hw _

/-- One departure costs at most the full closed-neighbourhood score.
The child tree does not depend on H. The dead slot carries no score. -/
theorem priorScore_step (hw : ∀ y, 0 ≤ w y) (t : Slot P) (i : Fin d) :
    priorScore P H w (step P t i) ≤ priorScore P H w t +
      collect P (fun y => Scored.charge w (insert y (G.neighborFinset y))) t := by
  cases ht : t.val with
  | none => simp [priorScore, collect, step, ht]
  | some s =>
    have ht' : (step P t i).val = P.child s i := by simp [step, ht]
    cases hc : P.child s i with
    | none =>
      simp only [priorScore, ht', hc, ht, collect, Option.map_some, Option.getD_some]
      exact add_nonneg (Scored.charge_nonneg hw _) (Scored.charge_nonneg hw _)
    | some a =>
      simp only [priorScore, ht', hc, ht, collect, Option.map_some, Option.getD_some]
      refine (Scored.charge_mono hw ?_).trans
        (Scored.charge_union hw (H ∪ (univ \ s.S)) (insert s.x (G.neighborFinset s.x)))
      rw [union_assoc]
      exact union_subset_union Subset.rfl (Scored.child_prior P hc).2.2

/-- Geometric omitted-row bound. Applies to any nonnegative choice of
score w whose closed-neighbourhood Green potential fits 4τ times the
potential ≤ 1, including non-unit rescaling. The horizon n counts all
layers of the column, not the additional child layer of the log stack. -/
theorem raw_missed (hd : 2 ≤ d) (hinj : P.PortInj) (hw : ∀ y, 0 ≤ w y)
    (s : HState V d) (hs : P.Good s) (hsub : univ \ s.S ⊆ H)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hR : ∀ x, 4 * τ * (∑ y, green G d x y * Scored.charge w (insert y (G.neighborFinset y))) ≤ 1)
    (δ : ℝ) (n : ℕ) :
    raw (step P) (missed (testedScore P H w δ)) n (start P s hs) ≤
      2 * (n : ℝ) * Real.exp (-(τ * δ)) := by
  let f := fun y => Scored.charge w (insert y (G.neighborFinset y))
  have hf : ∀ y, 0 ≤ f y := fun _ => Scored.charge_nonneg hw _
  have hc : ∀ t, 0 ≤ collect P f t := by
    intro t
    cases ht : t.val with
    | none => simp [collect, ht]
    | some a => simpa only [collect, ht, Option.map_some, Option.getD_some] using hf a.x
  have hclock (l : ℕ) (t : Slot P) : 4 * τ * raw (step P) (collect P f) l t ≤ 1 := by
    cases ht : t.val with
    | none => simp [collect_dead P f l ht]
    | some a =>
      exact (mul_le_mul_of_nonneg_left (raw_collect P hinj f hf l t ht)
        (by positivity : 0 ≤ 4 * τ)).trans (hR a.x)
  have h0 : priorScore P H w (start P s hs) = Scored.charge w H := by
    change Scored.charge w (H ∪ (univ \ s.S)) = _
    rw [union_eq_left.mpr hsub]
  have ht := raw_clock_tail (step P) hd hc hτ hclock (priorScore_step P H w hw)
    (Scored.charge w H + δ) n (start P s hs)
  rw [h0, add_sub_cancel_left] at ht
  exact ht

end CriticalCounting.ForecastSwap.LiftedPulse
