import CriticalCounting.HardCore.Forecast.NominalPayment
import CriticalCounting.HardCore.Forecast.TicketSupport
import CriticalCounting.HardCore.Forecast.GateScale
import CriticalCounting.HardCore.Forecast.DensityGuard

/-!
# Paid coarse selection at one nominal level

Combines the actual nominal seed law, the static deterministic Green score,
the legal ticket and both density floors. No global-validity conditioning,
no union over the tag space and no assumption on minimum atom mass.
The previous unary test E and its original-law discard are still explicit.

Integration notes (review 2026-12-13, accept with caveats). gateScale τ = 1 + 4τ·clockC·L⁴, so the intensity cap is polylogarithmic only for polylogarithmic τ, b; ξ is unconstrained in `selected_certified` and the floors are informative only for ξ > 0. The choice of E and of (τ, b, ξ), the nominal-to-erasure link and hlog/(U14) remain open.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-nominal-admission (sha256 2fcad30b...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset HardCore.Walk ForecastLayers.Dyadic Chronology Branch Branch.Physical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)
  (τ b ξ : ℝ)

def selected : Extra P s t r :=
  let w := gateScore G d τ
  enforceDensity P s t r (retainTicket P s t r (unitCells P s t r E w) w 1 b) ξ

theorem discard_selected (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    (hτ : 1 ≤ τ) (hξ : 0 ≤ ξ) :
    Branch.discard P s t r (selected P s t r E τ b ξ) ≤ Branch.discard P s t r E +
      4 * Real.exp (-τ) + Real.exp (-b) + ξ +
      (cells r : ℝ) * ((Fintype.card (NState V d) : ℝ) * ξ) := by
  let w := gateScore G d τ
  have hw : ∀ y, 0 ≤ w y := gateScore_nonneg τ
  have ht0 : 0 ≤ τ := zero_le_one.trans hτ
  have hclock := gateClock P hd ht0
  have hu := discard_unitCells P s t r E w hw
  have hhigh := nominalHigh_le P w hd hinj hw s hs t r ht0 hclock 1
  have hticket := discard_ticket_paid P w hd hinj hw s hs t r (unitCells P s t r E w)
    ht0 hclock 1 b
  rw [mul_one] at hhigh hticket
  refine (discard_density P s t r (retainTicket P s t r (unitCells P s t r E w) w 1 b)
    hinj (by omega) hs hξ).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact hticket.trans (by linarith only [hu,hhigh])

theorem selected_certified (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    (hτ : 1 ≤ τ) (v : ℝ) (c : Coarse P s t r)
    (hc : positive P s t r (selected P s t r E τ b ξ) c) :
    strongKernel P s t r ξ c ∧ ample P s t r (selected P s t r E τ b ξ) ξ c ∧
    (∀ j u, 0 < passing P s t r (selected P s t r E τ b ξ) c j u → E c j u) ∧
    (∀ x, (∑ y, green G d x y * intensity (Scored.wordsAt P s t r c)
      (passing P s t r (selected P s t r E τ b ξ) c) y) ≤
      intensityCap d 16 (gateLog (Fintype.card V)) (gateScale d (Fintype.card V) τ) 1 b) ∧
    ∃ A : Scored.Certificate P s t r c (selected P s t r E τ b ξ) v,
      A.w = gateScore G d τ ∧ A.a = 1 ∧ A.b = b ∧
      A.initial = Scored.charge (gateScore G d τ) (univ \ s.S) + 1 ∧
      A.terminal = 1 ∧ liveTicket P s t r c (selected P s t r E τ b ξ) A.w A.a A.b := by
  let w := gateScore G d τ
  let E₁ := unitCells P s t r E w
  let E₂ := retainTicket P s t r E₁ w 1 b
  let E₃ := selected P s t r E τ b ξ
  have hw : ∀ y, 0 ≤ w y := gateScore_nonneg τ
  obtain ⟨hc2,hπ₂,hk,ha⟩ := density_factors P s t r E₂ (ξ := ξ) c hc
  have hπ : passing P s t r E₃ c = passing P s t r E₂ c := hπ₂
  have hl : liveTicket P s t r c E₃ w 1 b := by
    unfold liveTicket
    rw [hπ]
    exact (retained_ticket P s t r E₁ w 1 b c hc2).2
  have hu : ∀ j u, 0 < passing P s t r E₃ c j u → E₁ c j u := by
    intro j u hyp
    rw [hπ] at hyp
    exact retained_sub P s t r E₁ w c j u (supported_extra P s t r E₂ c hc2 j u hyp)
  let A := scoredFromTicket hl hinj (by omega) hs hw (fun j u hp => (hu j u hp).2)
    1 (gateLast P hd hτ) v
  exact ⟨hk,ha,fun j u h => (hu j u h).1,gateIntensity P A rfl hl hd hinj,
    A,rfl,rfl,rfl,rfl,rfl,hl⟩

end CriticalCounting.ForecastSwap.LiftedPulse
