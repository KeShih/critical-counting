import CriticalCounting.HardCore.Forecast.SlotCapacity
import CriticalCounting.HardCore.Forecast.EmissionCount

/-!
# Expected fresh-hit intensity on the independent passing law

A live, low-score event is used as a lower-mass witness only. The
product law is never conditioned on it. No multiplicity bound is assumed
on the complement. This differs from an argument using a score-only
witness, which would not justify a bound on overlaps.

Integration notes (review). Status: sound, read-only review; conditional on the ticket and a Certificate. intensity_potential is the exact identity Σ_y G(x,y)·intensity(y) = Σ_j E_{μ_j} G(x,J_j); SlotGeometry's notes state it without a proof. intensity_site is SlotCapacity.green_site applied to the intensity (duplication). profile_of_live is ProductChord.profile_bound normalised by a per-word Green cap Q > 0 on positive atoms; its event A of mass ≥ e^{-b} is never conditioned on. liveLight is joint liveS of draw(rep c, z) together with total cellScore ≤ a. liveTicket is the lower bound e^{-b} ≤ Pr_{passing E c}(liveLight); liveTicket.score derives Certificate.witness from it, which closes ScoredRoots scope (ii) for this event. nominal_intensity assumes a Scored.Certificate A, the liveTicket at (A.w, A.a, A.b), 2 ≤ d, PortInj, M, Cj ≥ 0, Bsc_k ≤ M·A.w, 2 ≤ k and 2^k ≤ Cj·log(2|V|). It proves PulseColumns.columns_of_transport's hX, for every x, with X = intensityCap = e[(d+2)·greenCapCost(M·a) + b·max(1, greenCapCost(M))]/(e−1). The per-word cap comes from A.word and green_of_score. The joint cap, on live-and-light draws only, comes from EmissionCount.live_green_total ((d+2) overlap) and green_of_score. No off-event term m·Pr[not live] arises. This closes the open item in EmissionCount's notes. For hX it also removes the profile-family part of ScoredRoots scope (i): the Green profile Σ_j G(x,A_j) is controlled through G2_det by the single additive weight, given Bsc_k ≤ M·w. Not proved here. The ticket is a hypothesis, discharged on retained positive tags only through RejectedTags.retained_ticket; that composition is not written. The Certificate fields word (Bsc_k(A_j) ≤ M on passing words, a screen in E whose loss goes into discard), fixed (baseline and anchors; the paper's joint event also bounds the anchor score, this one does not) and last are not constructed. Smallness of X needs M·a and b polylogarithmic, and so depends on bounding RejectedTags.nominalHigh at that a. clock_of_score needs w ≤ ρ·Bsc_k at the same k; w = Bsc_k/M with 8L ≤ 2^k ≤ Cj·L meets both, but no joint statement exists. No progress on hmult, hlog, AllRoots or (U14). No cost model. README needs an E row.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-nominal-profile, file NominalProfile.lean (sha256 7f649599...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset HardCore HardCore.Walk ForecastLayers ForecastLayers.Dyadic
open Chronology Branch Branch.Physical Seeds Integration Fourier
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]

private lemma greenN_indicator (x : V) (D : Finset V) :
    Geometry.greenN G d x D = ∑ y, green G d x y * (if y ∈ D then 1 else 0) := by
  simp only [Geometry.greenN, mul_ite, mul_one, mul_zero, ← sum_filter]
  have he : univ.filter (fun y => y ∈ D) = D := by ext; simp
  rw [he]

theorem intensity_potential (x : V) (J : ∀ j, Ω j → Finset V) (μ : ∀ j, Ω j → ℝ) :
    (∑ y, green G d x y * intensity J μ y) =
      ProductChord.profile μ (fun j a => Geometry.greenN G d x (J j a)) := by
  unfold ProductChord.profile intensity
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [greenN_indicator, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem intensity_site (J : ∀ j, Ω j → Finset V) {μ : ∀ j, Ω j → ℝ}
    (hμ : ∀ j a, 0 ≤ μ j a) (x : V) :
    intensity J μ x ≤ ∑ y, green G d x y * intensity J μ y :=
  green_site (f := intensity J μ) (fun _ => sum_nonneg fun j _ =>
    sum_nonneg fun a _ => mul_nonneg (hμ j a) (by split <;> norm_num)) x

/-- One uniform per-word Green bound Q and one joint total bound B.
Only positive individual atoms need to satisfy Q. -/
theorem profile_of_live (J : ∀ j, Ω j → Finset V) {μ : ∀ j, Ω j → ℝ}
    (hμ : ∀ j a, 0 ≤ μ j a) (h1 : ∀ j, ∑ a, μ j a = 1)
    {A : (∀ j, Ω j) → Prop} [DecidablePred A] {b Q B : ℝ} (hQ : 0 < Q)
    (hA : Real.exp (-b) ≤ pexp μ (fun z => if A z then 1 else 0))
    (x : V) (hword : ∀ j a, 0 < μ j a → Geometry.greenN G d x (J j a) ≤ Q)
    (hjoint : ∀ z, 0 < pmass μ z → A z →
      (∑ j, Geometry.greenN G d x (J j (z j))) ≤ B) :
    (∑ y, green G d x y * intensity J μ y) ≤ Real.exp 1 * (B + b * Q) / (Real.exp 1 - 1) := by
  let X := fun j a => Geometry.greenN G d x (J j a) / Q
  have hX : ∀ j a, 0 < μ j a → X j a ∈ Set.Icc (0:ℝ) 1 := by
    intro j a ha
    exact ⟨div_nonneg (sum_nonneg fun _ _ => green_nonneg _ _) hQ.le,
      (div_le_one hQ).mpr (hword j a ha)⟩
  have htot : ∀ z, 0 < pmass μ z → A z → ProductChord.total X z ≤ B / Q := by
    intro z hz he
    unfold ProductChord.total X
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (hjoint z hz he) hQ.le
  have hp := ProductChord.profile_bound hμ h1 hX hA htot
  have hnorm : ProductChord.profile μ X =
      ProductChord.profile μ (fun j a => Geometry.greenN G d x (J j a)) / Q := by
    simp only [ProductChord.profile, X, sum_div, mul_div_assoc]
  rw [hnorm, ← mul_div_assoc, div_le_iff₀ hQ] at hp
  have hpos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  rw [intensity_potential, le_div_iff₀ hpos, mul_comm]
  simpa only [mul_assoc, add_mul, div_mul_cancel₀ _ hQ.ne'] using hp

variable (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (r : Fin (PortNumbering.padExp t)) (c : Coarse P s t r) (E : Extra P s t r)

def liveLight (w : V → ℝ) (a : ℝ) (z : Words P s t r) : Prop :=
  P.liveS s t (draw P s t r (rep P s t r c) z) = true ∧
    ProductChord.total (Scored.cellScore P s t r c w) z ≤ a

/-- The last coarse-tag test. Keep the product of unary-passing laws;
do not replace it by a law conditioned on the joint event. -/
def liveTicket (w : V → ℝ) (a b : ℝ) : Prop :=
  Real.exp (-b) ≤ pexp (passing P s t r E c)
    (fun z => if liveLight P s t r c w a z then 1 else 0)

omit [DecidableRel G.Adj] in
private lemma passing_facts :
    (∀ j a, 0 ≤ passing P s t r E c j a) ∧ (∀ j, ∑ a, passing P s t r E c j a = 1) :=
  ⟨screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le)),
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))⟩

variable {P s t r c E} {w : V → ℝ} {a b : ℝ}

omit [DecidableRel G.Adj] in
/-- The same ticket discharges the weaker witness in Scored.Certificate. -/
theorem liveTicket.score (h : liveTicket P s t r c E w a b) :
    Real.exp (-b) ≤ pexp (passing P s t r E c)
      (fun z => if ProductChord.total (Scored.cellScore P s t r c w) z ≤ a then 1 else 0) := by
  refine le_trans h (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    (pmass_nonneg (passing_facts P s t r c E).1 z))
  by_cases he : liveLight P s t r c w a z
  · simp [he, he.2]
  · simp only [if_neg he]
    split <;> norm_num

def intensityCap (d : ℕ) (Cj L M a b : ℝ) : ℝ :=
  Real.exp 1 * (((d:ℝ)+2) * greenCapCost d Cj L (M*a) +
    b * max 1 (greenCapCost d Cj L M)) / (Real.exp 1 - 1)

/-- Uniform Green intensity bound from actual nominal word erasures.
The lower mass of legal AND light bases is an explicit separate input. -/
theorem nominal_intensity {v : ℝ} (A : Scored.Certificate P s t r c E v)
    (h : liveTicket P s t r c E A.w A.a A.b)
    (hd : 2 ≤ d) (hinj : P.PortInj) {k : ℕ} {M Cj : ℝ}
    (hM : 0 ≤ M) (hCj : 0 ≤ Cj) (hw : ∀ y, Geometry.Bsc G d k y ≤ M * A.w y)
    (hk : 2 ≤ k) (hk' : ((2 ^ k : ℕ) : ℝ) ≤ Cj * Real.log (2 * Fintype.card V))
    (x : V) :
    (∑ y, green G d x y * intensity (Scored.wordsAt P s t r c) (passing P s t r E c) y) ≤
      intensityCap d Cj (Real.log (2 * Fintype.card V)) M A.a A.b := by
  obtain ⟨hμ,h1⟩ := passing_facts P s t r c E
  have hq : 0 < max 1 (greenCapCost d Cj (Real.log (2 * Fintype.card V)) M) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold intensityCap
  refine profile_of_live (Scored.wordsAt P s t r c) hμ h1
    (A := liveLight P s t r c A.w A.a) hq h x ?_ ?_
  · intro j a ha
    refine le_trans ?_ (le_max_right _ _)
    have hc := green_of_score P hd hM hCj hw hk hk' _ (A.word j a ha) x
    simpa only [mul_one] using hc
  · intro z _ hz
    have hs := (Scored.charge_biUnion A.nonneg univ
      (fun j => Scored.wordsAt P s t r c j (z j))).trans hz.2
    exact (live_green_total P s t r c hinj (by omega) z hz.1 x).trans
      (mul_le_mul_of_nonneg_left (green_of_score P hd hM hCj hw hk hk' _ hs x)
        (by positivity))

end CriticalCounting.ForecastSwap.LiftedPulse
