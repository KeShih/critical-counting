import CriticalCounting.HardCore.Forecast.SlotGeometry
import CriticalCounting.HardCore.Walk.Bridge
import CriticalCounting.HardCore.Walk.ScoreMoment
import CriticalCounting.HardCore.Walk.Visits.G1
import CriticalCounting.HardCore.Geometry.G2Det

/-!
# Discharging the normalized prior clock and controlling Green set costs

The site score may be rescaled. For the clock one needs only its upper
comparison w ≤ ρ Bsc. For Green control one uses Bsc ≤ M w. In particular
w = Bsc/M, M>0, meets both at ρ=1/M. The two cutoff directions and all
scale tests are explicit; neither comparison requires a probability atom
lower bound. G1 is unconditional via the owner heat and visits estimates.

Integration notes (review). Status: sound, read-only review. clock_of_score turns PulseColumns' hclock (equivalently SlotGeometry.raw_missed's hR, with w := A.w) into three explicit conditions: a pointwise comparison w ≤ ρ·Bsc_k, a dyadic scale 8 log(2n) ≤ 2^k, and 4τρ·clockC(d)·log(2n)^4 ≤ 1. The Green first moment of Bsc on closed neighbourhoods is then unconditional, from G1_unconditional and ScoreMoment.neighborhood_moment. So hclock is reduced to a structural requirement on the Certificate weight, not derived from Scored.Certificate. Existence of a Certificate with A.w comparable to Bsc (cellScore ≤ 1 per passing word, witness, initial/terminal budgets) is still ScoredRoots scope (i). With this τ, htax requires δ ≳ 4ρ·clockC·L^4·log(2|V|·cells·crude), and the band slack must satisfy γ+1 ≥ δ. green_of_score is a G2_det bound in the score's units: greenN(x,D) ≤ greenC(d,Cj)·(L + M·B)·L whenever charge_w(D) ≤ B and Bsc_k ≤ M·w, with 2 ≤ k and 2^k ≤ Cj L. For both lemmas at one k one needs 8L ≤ 2^k ≤ Cj·L; Cj ≥ 16 suffices. w = Bsc_k/M with ρ = 1/M meets both comparisons. green_site (G(x,x) ≥ 1) gives intensity(x) ≤ Σ_y G(x,y)·intensity(y). So hX implies the hypothesis of ScopedMultiplier.gate_frozen at the parent pivot. The diagonal fact duplicates the inline argument in Geometry.G5Capture.no_hit_of_greenN_lt_one. hX itself is not proved here (see EmissionCount). No choice of final scales, no progress on hmult, hlog, D.2 or (U14). No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-capacity, file SlotCapacity.lean (sha256 4e9b1194...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset HardCore HardCore.Walk ForecastLayers.Dyadic.Branch.Physical
open scoped Classical

def visitsC (d : ℕ) : ℝ :=
  3 * Real.exp 12 * (1 + 2 / (1 / (16 * (4 * (d:ℝ) + 5))))

def bubbleC (d : ℕ) : ℝ := 2 * (visitsC d)^2 * ((d:ℝ)+2)

def clockC (d : ℕ) : ℝ :=
  ScoreMoment.momentCoef d (g1Const d (visitsC d) 242) (bubbleC d)

/-- The G2 coefficient; a positive part obviates rechecking the sign
in every application. -/
def greenC (d : ℕ) (Cj : ℝ) : ℝ := max 0
    (((d : ℝ) + 1) / d * (4 * (Cj * (((d : ℝ) + 1) / d) + 2) *
        (2 * Real.log (2 * Real.sqrt (bubbleC d + 1)) + 1) + 4) + 4)

def greenCapCost (d : ℕ) (Cj L B : ℝ) : ℝ := greenC d Cj * ((L + B) * L)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d k : ℕ} (P : PortNumbering G d)
  {w : V → ℝ} {ρ M τ Cj : ℝ}

include P in
/-- RawClock's first-moment hypothesis from the actual site score.
The only scale payment is 4τ ρ times the explicit C_d log(2n)^4. -/
theorem clock_of_score (hd : 2 ≤ d) (hρ : 0 ≤ ρ)
    (hw : ∀ y, w y ≤ ρ * Geometry.Bsc G d k y) (hτ : 0 ≤ τ)
    (hk : 8 * Real.log (2 * Fintype.card V) ≤ (2:ℝ)^k)
    (hsmall : 4 * τ * (ρ * (clockC d * Real.log (2 * Fintype.card V)^4)) ≤ 1)
    (x : V) :
    4 * τ * (∑ y, green G d x y * Scored.charge w (insert y (G.neighborFinset y))) ≤ 1 := by
  have hdeg := degree_le_of_portNumbering P
  have hg := (Visits.G1_unconditional hd hdeg).2
  have hH : 0 ≤ g1Const d (visitsC d) 242 := by unfold g1Const visitsC; positivity
  have hcap := ScoreMoment.neighborhood_moment hd hdeg (K := bubbleC d) hH hg.1 hg.2 hk x
  refine le_trans ?_ hsmall
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcap hρ)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm ρ]
  apply mul_le_mul_of_nonneg_left _ (green_nonneg _ _)
  unfold Scored.charge Geometry.bD Geometry.nbhd
  rw [mul_sum]
  exact sum_le_sum fun z _ => hw z

include P in
/-- Uniform G2 bound for any set of bounded normalized score, with
the *other* cutoff inequality and reciprocal scale shown explicitly. -/
theorem green_of_score (hd : 2 ≤ d) (hM : 0 ≤ M) (hCj : 0 ≤ Cj)
    (hw : ∀ y, Geometry.Bsc G d k y ≤ M * w y) (hk : 2 ≤ k)
    (hk' : ((2 ^ k : ℕ) : ℝ) ≤ Cj * Real.log (2 * Fintype.card V))
    (D : Finset V) {B : ℝ} (hb : Scored.charge w D ≤ B) (x : V) :
    Geometry.greenN G d x D ≤ greenCapCost d Cj (Real.log (2 * Fintype.card V)) (M * B) := by
  have hdeg := degree_le_of_portNumbering P
  have hC : 0 ≤ bubbleC d := by unfold bubbleC; positivity
  have hg := Geometry.G2_det (by omega : 1 ≤ d) hdeg hk hCj hC hk'
    (Visits.G1_unconditional hd hdeg).2.2 D x
  have hn : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩) : 1 ≤ Fintype.card V)
  have hL : 0 ≤ Real.log (2 * Fintype.card V) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ Geometry.bD G d k D :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hB' : Geometry.bD G d k D ≤ M * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hM)
    unfold Geometry.bD Scored.charge
    rw [mul_sum]
    exact sum_le_sum fun y _ => hw y
  refine hg.trans ?_
  unfold greenCapCost greenC
  exact mul_le_mul (le_max_right _ _)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hB') hL)
    (mul_nonneg (add_nonneg hL hB) hL) (le_max_left _ _)

/-- An alive-mask estimate can use the same X as the raw Green cost. -/
theorem green_site {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (x : V) :
    f x ≤ ∑ y, green G d x y * f y := by
  have hx : 1 ≤ green G d x x := by
    have hj : greenJ G d 0 x x = 1 := by
      rw [greenJ, spaths, ext_zero, sum_singleton]
      simp
    rw [← hj]
    exact single_le_sum (f := fun j => greenJ G d j x x)
      (fun _ _ => greenJ_nonneg _ _ _) (mem_range.mpr (Fintype.card_pos_iff.mpr ⟨x⟩))
  exact (le_mul_of_one_le_left (hf x) hx).trans
    (single_le_sum (f := fun y => green G d x y * f y)
      (fun y _ => mul_nonneg (green_nonneg _ _) (hf y)) (mem_univ _))

end CriticalCounting.ForecastSwap.LiftedPulse
