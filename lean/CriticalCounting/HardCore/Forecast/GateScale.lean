import CriticalCounting.HardCore.Forecast.NominalProfile

/-!
# A single calibrated score for the raw clock and the nominal Green cap

The start need not have a true predecessor for this calculation.
No score normalisation, cutoff or Green antecedent is left existential.

Integration notes (review). Status: sound, read-only review. One explicit global score w=gateScore=Bsc_k/M, the same at every root, tag and grade. k=gateCut n=clog₂⌈8L⌉ satisfies 2≤k and 8L≤2^k≤16L (gateCut_fits), and M=1+max(0,4τ·clockC(d)·L⁴), with L=log(2|V|). gateClock (d≥2, τ≥0) is exactly hR of NominalPayment.nominalHigh_le and discard_ticket_paid. Once A.w=gateScore is rewritten, it is also PulseColumns' hclock. gateLast (τ≥1) gives charge_w(N[x])≤1, i.e. Certificate.last with terminal=1, once a Certificate exists. gateIntensity proves columns_of_transport's hX with X=intensityCap(d,16,L,M,A.a,A.b), given a Certificate with A.w=gateScore and the liveTicket. Closes: the SlotCapacity/NominalProfile item 'no joint statement at one k for w=Bsc_k/M'; the clock_of_score half of the composite recorded as unwritten in README rows 294/295, RejectedTags and NominalPayment; the w and k part of 'one global (w,a,b,k)'. Not written: the corollary nominalHigh(gateScore) ≤ 2e^{−τa} (a one-line substitution) and the columns_of_transport packaging. Open: construction of the Certificate (word, fixed, witness/ticket via retained_ticket) and discard(E). Also open: the choice of (τ,a,b). Since M grows with τ, X is polylogarithmic only for τ=O(1) and a·M, b polylogarithmic. Also open: Allocation, hmult, hlog, (U14). The docstring remark on 'no true predecessor' refers to no statement in this module. No cost model. README needs the E rows updated.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-gate-scale (sha256 4ad9afca...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset HardCore HardCore.Walk ForecastLayers.Dyadic Branch
open Branch.Physical

def gateLog (n : ℕ) : ℝ := Real.log (2 * (n:ℝ))

def gateCut (n : ℕ) : ℕ := Nat.clog 2 ⌈8 * gateLog n⌉₊

def gateScale (d n : ℕ) (τ : ℝ) : ℝ :=
  1 + max 0 (4 * τ * (clockC d * gateLog n ^ 4))

theorem gateScale_pos (d n : ℕ) (τ : ℝ) : 0 < gateScale d n τ :=
  add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)

theorem gateCut_fits {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ gateCut n ∧ 8 * gateLog n ≤ (2:ℝ)^gateCut n ∧
      ((2 ^ gateCut n : ℕ) : ℝ) ≤ 16 * gateLog n := by
  have hL : (1/2:ℝ) ≤ gateLog n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ 2*n)
    unfold gateLog
    norm_num at hh
    linarith
  have hlo : 8 * gateLog n ≤ (2:ℝ)^gateCut n := by
    refine (Nat.le_ceil (8 * gateLog n)).trans ?_
    exact_mod_cast Nat.le_pow_clog one_lt_two ⌈8 * gateLog n⌉₊
  have h2 : 2 ≤ gateCut n := by
    by_contra h
    have h' : gateCut n = 0 ∨ gateCut n = 1 := by omega
    rcases h' with h' | h' <;> rw [h'] at hlo <;> norm_num at hlo <;> linarith
  refine ⟨h2,hlo,?_⟩
  have hc : 1 < ⌈8 * gateLog n⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have ht : ((2 ^ (gateCut n).pred : ℕ):ℝ) < 8 * gateLog n :=
    Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self one_lt_two hc)
  rw [show gateCut n = (gateCut n).pred+1 by rw [Nat.pred_eq_sub_one]; omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- The same score function is used at every coarse tag and grade. -/
def gateScore (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (τ : ℝ) (x : V) : ℝ :=
  (gateScale d (Fintype.card V) τ)⁻¹ * Geometry.Bsc G d (gateCut (Fintype.card V)) x

theorem gateScore_nonneg (τ : ℝ) (x : V) : 0 ≤ gateScore G d τ x := by
  exact mul_nonneg (inv_nonneg.mpr (gateScale_pos _ _ _).le)
    (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

include P in
theorem gateClock (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) (x : V) :
    4 * τ * (∑ y, green G d x y *
      Scored.charge (gateScore G d τ) (insert y (G.neighborFinset y))) ≤ 1 := by
  let n := Fintype.card V
  let M := gateScale d n τ
  have hm : 0 < M := gateScale_pos _ _ _
  have hfit := gateCut_fits (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩) : 1 ≤ n)
  refine clock_of_score P hd (inv_nonneg.mpr hm.le)
    (k := gateCut n) (w := gateScore G d τ) (fun _ => le_rfl) hτ hfit.2.1 ?_ x
  change 4 * τ * (M⁻¹ * (clockC d * gateLog n ^ 4)) ≤ 1
  rw [show 4 * τ * (M⁻¹ * (clockC d * gateLog n ^ 4)) =
    (4 * τ * (clockC d * gateLog n ^ 4)) / M by ring, div_le_one hm]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)

include P in
theorem gateLast (hd : 2 ≤ d) {τ : ℝ} (hτ : 1 ≤ τ) (x : V) :
    Scored.charge (gateScore G d τ) (insert x (G.neighborFinset x)) ≤ 1 := by
  let f := fun y => Scored.charge (gateScore G d τ) (insert y (G.neighborFinset y))
  have hf : ∀ y, 0 ≤ f y := fun _ => Scored.charge_nonneg (gateScore_nonneg _) _
  have h := (mul_le_mul_of_nonneg_left (green_site (G := G) (d := d) hf x)
    (show 0 ≤ 4 * τ by linarith)).trans (gateClock P hd (by linarith : 0 ≤ τ) x)
  exact (le_mul_of_one_le_left (hf x) (by linarith : 1 ≤ 4 * τ)).trans h

theorem gateIntensity {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
    {E : Extra P s t r} {c : Coarse P s t r} {v τ : ℝ}
    (A : Scored.Certificate P s t r c E v)
    (hw : A.w = gateScore G d τ) (h : liveTicket P s t r c E A.w A.a A.b)
    (hd : 2 ≤ d) (hinj : P.PortInj) (x : V) :
    (∑ y, green G d x y * intensity (Scored.wordsAt P s t r c) (passing P s t r E c) y) ≤
      intensityCap d 16 (gateLog (Fintype.card V)) (gateScale d (Fintype.card V) τ)
        A.a A.b := by
  let n := Fintype.card V
  have hfit := gateCut_fits (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩) : 1 ≤ n)
  have hm := gateScale_pos d n τ
  refine nominal_intensity A h hd hinj hm.le (by norm_num : (0:ℝ) ≤ 16) ?_ hfit.1 hfit.2.2 x
  intro y
  rw [hw, gateScore, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

end CriticalCounting.ForecastSwap.LiftedPulse
