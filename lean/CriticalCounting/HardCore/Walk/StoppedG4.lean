import CriticalCounting.HardCore.Walk.StoppedRaw

/-!
# Appendix C.2: simultaneous stopped-law (G4) from the Green profile

All sets, stopping weights, old taboo histories and multiplicities are those
of Geometry.Statements. The only remaining hypothesis is a stopped-law
profile tail. Use exponent A+1 for both events, paying |S|+1 ≤ exp L.
The cutoff coefficient 2 is absolute for all d ≥ 2.

Integration notes (review). `G4_of_profile` proves the literal `Geometry.G4Claim d` (d ≥ 2) from `ProfileTail d`. ProfileTail is the stopped-law profile disjunct of G4Claim alone: ∀A ≥ 1 ∃k, uniformly over graphs of maximum degree ≤ d+1, for L ≥ 2+log(n+2) and every simple start, runProb{∃y, L^k < profile(word)} ≤ e^{-AL}. G4Claim trivially implies ProfileTail, so the content is that the distant-pair half of (G4) follows from the profile half. Constants: Cb = 2 for every d ≥ 2, because the lag cutoff needs only n·d^{-b} ≤ 1. The exponent is κ(A) = k(A+1)+1+e(A) with 2^e ≥ `lagConstant d A`. All scales 2^j with j < n+3 are tested at union cost n+4 ≤ e^L. The pair half comes from `stopped_lag_tail` (runProb of a profile-good pairSum excess ≤ |S|e^{-u}), which uses `StoppedRaw.runProb_le_witness` and `G4Lag.nominal_lag_tail`. No conditioning on survival or on an endpoint occurs. `has_ports` repeats the existence half of `Wiring.portsOf` to avoid an import; `stopW_nonneg_of_ext` and `prob_cover` are generic runProb facts that could move to Geometry. ProfileTail is discharged in `G2Profile.profile_of_G2`. Combined with `bare_score_claims` and `Visits.G1_unconditional`, this makes G4Claim unconditional for d ≥ 2 (see G2Profile notes). No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stopped-g4 (sha256 e5e4dacb...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Walk.Entropy
open CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

def safeLag (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℕ)
    (S : Finset ℕ) (M u : ℝ) (w : List V) : Prop :=
  (∀ y, profile G d w y ≤ M) ∧
    ∃ r ∈ S, lagThreshold d r M u < pairSum G d b (4*r) w

/-- Lag excess on a profile-good stopped output, from every earlier
simple history, including a loose root. No conditioning on survival. -/
theorem stopped_lag_tail (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (P : PortNumbering G d) {q : List V} (hq : q ∈ SP G)
    {b : ℕ} (hb : ((d : ℝ)⁻¹)^b * Fintype.card V ≤ 1)
    (S : Finset ℕ) {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    runProb G d q (fun l => safeLag G d b S M u (word q l)) ≤
      S.card * exp (-u) := by
  cases q with
  | nil => exact (ne_nil_of_mem_SP hq rfl).elim
  | cons x p =>
    refine runProb_le_witness (by omega : 1 ≤ d) hdeg P
      (safeLag G d b S M u) x p hq ?_
    intro i
    let X := nominalX G P (some (x,i))
    have hn := nominal_lag_tail hd hdeg P (some (x,i)) x hb (Fintype.card V) S hM u
    refine le_trans ?_ hn
    refine ex_mono (slotKernel_valid (by omega : 1 ≤ d)) _ _ ?_
    intro ω hω
    simp only [List.nil_append]
    unfold witnessMass
    by_cases he : witnessed X x (safeLag G d b S M u) ω
    · rw [if_pos he]
      refine le_of_eq (Eq.symm (if_pos ?_))
      obtain ⟨m, hm, hl, hp, r, hr, ht⟩ := he
      exact ⟨r, hr, m, hm.trans_eq hω, hl, hp, ht⟩
    · rw [if_neg he]
      split_ifs <;> norm_num

/-- The weights are nonnegative on extensions of the given start.
It is essential here that the current state is a nonempty chain. -/
theorem stopW_nonneg_of_ext (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q) :
    0 ≤ stopW G d q l := by
  obtain ⟨hne, hnd, hc⟩ := mem_SP.1 hq
  have hlc := ((mem_ext hne hnd hc).1 hl).2.2.2
  refine mul_nonneg (runW_nonneg hd q l) (sub_nonneg.2 ((div_le_one (slots_pos hd l)).2 ?_))
  rw [slots]
  split_ifs with h
  · cases l with
    | nil => exact (ne_nil_of_mem_ext hne hl rfl).elim
    | cons v p => exact_mod_cast (card_step_le_degree (G := G) v p).trans (hdeg v)
  · exact_mod_cast card_step_le_of_two_le hdeg (by omega : 2 ≤ l.length) hlc

private lemma prob_cover (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {q : List V} (hq : q ∈ SP G)
    (E A B : List V → Prop) [DecidablePred E] [DecidablePred A] [DecidablePred B]
    (hc : ∀ l, E l → A l ∨ B l) :
    runProb G d q E ≤ runProb G d q A + runProb G d q B := by
  unfold runProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  have hw := stopW_nonneg_of_ext hd hdeg hq hl
  by_cases he : E l
  · rw [if_pos he]
    rcases hc l he with ha | hb
    · rw [if_pos ha]
      exact le_add_of_nonneg_right (by split_ifs; exact hw; exact le_rfl)
    · rw [if_pos hb]
      exact le_add_of_nonneg_left (by split_ifs; exact hw; exact le_rfl)
  · rw [if_neg he]
    exact add_nonneg (by split_ifs; exact hw; exact le_rfl)
      (by split_ifs; exact hw; exact le_rfl)

/- Lightweight existence proof using the same enumeration as Wiring.portsOf;
avoid importing the later Estimator/Forecast dependency into geometry. -/
private lemma has_ports (hdeg : ∀ v, G.degree v ≤ d+1) :
    Nonempty (PortNumbering G d) := by
  refine ⟨⟨fun v i => if h : (i : ℕ) < (G.neighborFinset v).card then
    some ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).1 else none, ?_⟩⟩
  intro v u
  constructor
  · intro hadj
    have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    set j := (G.neighborFinset v).equivFin ⟨u, hu⟩ with hj
    have hjd : (j : ℕ) < d+1 :=
      lt_of_lt_of_le j.isLt (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
    refine ⟨⟨j, hjd⟩, ?_⟩
    rw [dif_pos j.isLt]
    simp only [hj, Fin.eta, Equiv.symm_apply_apply]
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · cases hi
      exact (G.mem_neighborFinset v _).mp ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).2

private lemma cutoff (hd : 2 ≤ d) {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ)+2) ≤ L) :
    ((d : ℝ)⁻¹)^⌈2 * L⌉₊ * n ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  have hlog : (1 : ℝ)/2 ≤ log d := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have he := log_le_log (by norm_num : (0 : ℝ) < 2) hd'
    norm_num at ht
    linarith
  have hpow : log ((n : ℝ)+2) ≤ log ((d : ℝ)^⌈2 * L⌉₊) := by
    rw [log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) ⌈2 * L⌉₊)
    linarith [Nat.le_ceil (2 * L)]
  rw [inv_pow]
  refine (inv_mul_le_iff₀ (by positivity : 0 < (d : ℝ)^⌈2 * L⌉₊)).2 ?_
  rw [mul_one]
  exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((Real.log_le_log_iff (by positivity) (by positivity)).1 hpow)

/-- The extra scales above 4n cost nothing asymptotically; this avoids
filtering and the bound is valid even for n = 0. -/
def tested (n : ℕ) : Finset ℕ := (range (n+3)).image fun k => 2^k

private lemma tested_cost {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ)+2) ≤ L) (A : ℝ) :
    exp (-((A+1)*L)) + (tested n).card * exp (-((A+1)*L)) ≤ exp (-(A*L)) := by
  have hc : (tested n).card ≤ n+3 :=
    (card_image_le (s := range (n+3)) (f := fun k => (2:ℕ)^k)).trans_eq (card_range _)
  have hc' : ((tested n).card : ℝ) ≤ n+3 := by exact_mod_cast hc
  have he : 1 + ((tested n).card : ℝ) ≤ exp L := by
    refine le_trans ?_ (exp_le_exp.2 hL)
    rw [exp_add, exp_log (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h2 := Real.add_one_le_exp (2 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n+2)]
  calc
    _ = (1 + ((tested n).card : ℝ)) * exp (-((A+1)*L)) := by ring
    _ ≤ exp L * exp (-((A+1)*L)) := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

def lagConstant (d : ℕ) (A : ℝ) : ℝ :=
  2 * (lagLoss d + lagLoss d * ((d : ℝ)/(d-1)) * (6*(A+2)))

private lemma threshold_le (hd : 2 ≤ d) {A L : ℝ} (ha : 1 ≤ A) (hL : 2 ≤ L)
    {e : ℕ} (he : lagConstant d A ≤ (2 : ℝ)^e) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    lagThreshold d r (L^k) ((A+1)*L) ≤ L^(k+1+e) * r := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 ≤ lagLoss d := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ (d : ℝ)/(d-1) := div_nonneg (by positivity) (by linarith)
  have hL' : 0 < L := by linarith
  have hA' : 0 < A := by linarith
  have hlr : 1 ≤ L * r := by nlinarith
  have hrat : (((4*r+2 : ℕ) : ℝ) * ((A+1)*L+1)) ≤ (6*r)*((A+2)*L) := by
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · push_cast; linarith
    · nlinarith
  calc
    _ ≤ 2*(lagLoss d * L^k * (L*r) +
        lagLoss d * ((d : ℝ)/(d-1)) * L^k * ((6*r)*((A+2)*L))) := by
          unfold lagThreshold lagGain
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact le_mul_of_one_le_right (by positivity) hlr
          · exact mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = lagConstant d A * (L^(k+1) * r) := by rw [lagConstant, pow_succ]; ring
    _ ≤ L^e * (L^(k+1) * r) := mul_le_mul_of_nonneg_right
      (he.trans (pow_le_pow_left₀ (by norm_num) hL e)) (by positivity)
    _ = _ := by rw [pow_add L (k+1) e]; ring

/-- The appendix profile tail alone. In particular, this hypothesis
has no pair term and there is no conditioning on the final word. -/
def ProfileTail (d : ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ k : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) →
    ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
    ∀ q ∈ SP H, runProb H d q
      (fun l => ∃ y, L ^ k < profile H d (word q l) y) ≤ exp (-(A * L))

/-- Exact G4Claim, conditional only on the stopped-law profile estimate.
If the input exponent at A+1 is k, the output exponent at A is k+1+e,
where lagConstant d A ≤ 2^e. The coefficient Cb is always 2. -/
theorem G4_of_profile (hd : 2 ≤ d) (hp : ProfileTail d) : Geometry.G4Claim d := by
  refine ⟨2, by norm_num, ?_⟩
  intro A ha
  obtain ⟨k, hk⟩ := hp (A+1) (by linarith)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (lagConstant d A) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+1+e, ?_⟩
  intro W _ _ H _ hdeg L hL q hq
  have hL2 : 2 ≤ L := by
    have hn : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
    linarith [log_nonneg (by linarith : (1 : ℝ) ≤ Fintype.card W + 2)]
  have hL0 : 0 < L := by linarith
  have hk' : L^k ≤ L^(k+1+e) := pow_le_pow_right₀ (by linarith) (by omega)
  obtain ⟨P⟩ := has_ports hdeg
  have h1 := hk W H hdeg L hL q hq
  have h2 := stopped_lag_tail hd hdeg P hq (cutoff hd hL)
    (tested (Fintype.card W)) (by positivity : 0 ≤ L^k) ((A+1)*L)
  refine le_trans ?_ ((add_le_add h1 h2).trans (tested_cost hL A))
  -- Keep all three decision procedures as supplied by the target.
  refine @prob_cover W _ _ H _ d (by omega) hdeg q hq _ _ _ ?_ ?_ ?_ ?_
  intro l hf
  by_cases hy : ∃ y, L^k < profile H d (word q l) y
  · exact Or.inl hy
  have hg : ∀ y, profile H d (word q l) y ≤ L^k :=
    fun y => le_of_not_gt fun h => hy ⟨y,h⟩
  right
  refine ⟨hg, ?_⟩
  rcases hf with ⟨y, hy'⟩ | ⟨j, hj, _, hj'⟩
  · exact (not_lt_of_ge ((hg y).trans hk') hy').elim
  · refine ⟨2^j, mem_image.2 ⟨j, hj, rfl⟩, ?_⟩
    have hth := threshold_le hd ha hL2 he.le k (show 1 ≤ (2:ℕ)^j by
      exact Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [Nat.cast_pow, Nat.cast_ofNat] at hth
    exact lt_of_le_of_lt hth hj'

end CriticalCounting.HardCore.Walk.PreSlot
