import CriticalCounting.HardCore.Walk.StoppedG4
import CriticalCounting.HardCore.Geometry.G2Det
import CriticalCounting.HardCore.Walk.ScoreStopped

/-!
# Appendix C.2: from the stopped B-sum to the profile, hence to (G4)

Apply G2_det to the set of pivots, NOT to the set obtained by forgetting
neighbourhood multiplicities. Each pivot contributes once, and each of its
neighbours is charged by the one-endpoint G3 comparison. The hypothesis
G2TailClaim is exactly the owner's; the other input is the bubble in G1.

Integration notes (review). `profile_of_G2` discharges `StoppedG4.ProfileTail d` (d ≥ 2) from the two hypotheses `Geometry.G2TailClaim d` and a bubble bound Σ_z G(x,z)² ≤ Cb·log(2n), uniform over graphs of maximum degree ≤ d+1. The route deviates from the paper (which bounds the profile by (d+2)·G(y,∪N_i)). Here `profile_le_pivots` bounds the closed-neighbourhood profile by (d+2)(d+(d+1)/d)·G(y, pivot set) for simple words, and `Geometry.G2_det` is applied to the pivot set D with b(D) ≤ bsum (`pivot_bD_le_bsum`). The dyadic scale k0 ≥ 2 satisfies both the lower constraint Cj·log 2n ≤ 2^{k0} of G2TailClaim and the upper constraint 2^{k0} ≤ 2(Cj+8)·log 2n of G2_det, which settles Statements note (4). The output exponent is 6+e(A). `G4_of_G2` and `G4_of_green` then give the literal `Geometry.G4Claim d`. Both hypotheses of `G4_of_green` are supplied by `Visits.G1_unconditional` (the same instantiation as `BareScoreClaims.bare_score_claims`). So G4Claim d holds with no hypothesis beyond d ≥ 2, but the one-line corollary `G4_of_green hd hH (fun W _ _ G _ hdeg => (Visits.G1_unconditional hd hdeg).2)` is not yet stated. It needs a module importing both G2Profile and Visits.G1. Downstream, `Geometry.StoppedG5.stopped_windows_of_G4` then becomes unconditional as well. Superseded documentation: the PreSlot notes (hstrip, G2_det and ScoreExp 'unproved', G4Claim 'not discharged even conditionally'), Statements note (1) and the Statements header ('no deterministic part of (G4) is formalized'), and README row C.2 (G4). The hc-profile-g2 packet contains no author note. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-profile-g2 (sha256 57a4f8c4...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

def neighborLoss (d : ℕ) : ℝ :=
  ((d : ℝ)+2) * ((d : ℝ) + ((d : ℝ)+1)/d)

private lemma neighborLoss_nonneg (d : ℕ) : 0 ≤ neighborLoss d := by
  unfold neighborLoss
  positivity

private lemma neighbor_row (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) (x y : V) :
    greenN G d y (nbhd G x) ≤ neighborLoss d * green G d y x := by
  let K := ((d : ℝ) + ((d : ℝ)+1)/d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcard : ((nbhd G x).card : ℝ) ≤ (d : ℝ)+2 := by
    have hc : (nbhd G x).card ≤ d+2 := by
      refine (card_insert_le _ _).trans ?_
      rw [G.card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (hdeg x)
    exact_mod_cast hc
  calc
    _ ≤ ∑ _z ∈ nbhd G x, K * green G d y x := by
      refine sum_le_sum ?_
      intro z hz
      simp only [nbhd, mem_insert, SimpleGraph.mem_neighborFinset] at hz
      have h := greenLe_nbr_left hd hdeg hz (Fintype.card V) y
      rw [greenLe_eq_green (by omega : Fintype.card V ≤ Fintype.card V + 1),
        greenLe_eq_green (by omega : Fintype.card V ≤ Fintype.card V + 1 + 1)] at h
      rw [green_symm y z, green_symm y x]
      exact h
    _ = ((nbhd G x).card : ℝ) * (K * green G d y x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ)+2) * (K * green G d y x) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hK (green_nonneg _ _))
    _ = _ := by rw [← mul_assoc]; rfl

private lemma profile_cons (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (x : V) (w : List V) (y : V) :
    profile G d (x :: w) y = greenN G d y (nbhd G x) + profile G d w y := by
  rw [profile, List.length_cons, sum_range_succ', add_comm]
  simp [profile, nbAt]

/-- The sum over a list of entire neighbourhoods is controlled by the
Green mass of just its pivots, with no assumption of disjointness. -/
theorem profile_le_pivots (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {w : List V} (hw : w.Nodup) (y : V) :
    profile G d w y ≤ neighborLoss d * greenN G d y w.toFinset := by
  induction w with
  | nil => simp [profile, greenN]
  | cons x w ih =>
    obtain ⟨hx, hw'⟩ := List.nodup_cons.1 hw
    have hnot : x ∉ w.toFinset := by simpa using hx
    have he : greenN G d y (x :: w).toFinset =
        green G d y x + greenN G d y w.toFinset := by
      rw [List.toFinset_cons, greenN, sum_insert hnot]; rfl
    rw [profile_cons, he, mul_add]
    exact add_le_add (neighbor_row hd hdeg x y) (ih hw')

/-- The centre contributes its own nonnegative B-score. -/
theorem pivot_bD_le_bsum (G : SimpleGraph V) [DecidableRel G.Adj] (d k₀ : ℕ)
    {w : List V} (hw : w.Nodup) :
    bD G d k₀ w.toFinset ≤ bsum G d k₀ w := by
  induction w with
  | nil => simp [bD, bsum]
  | cons x w ih =>
    obtain ⟨hx, hw'⟩ := List.nodup_cons.1 hw
    have hnot : x ∉ w.toFinset := by simpa using hx
    rw [List.toFinset_cons, bD, sum_insert hnot, bsum, List.map_cons, List.sum_cons]
    exact add_le_add (single_le_sum (f := Bsc G d k₀) (fun _ _ => Bsc_nonneg _ _)
      (mem_insert_self x (G.neighborFinset x))) (ih hw')

private lemma choose_scale {Cj t : ℝ} (hCj : 0 < Cj) (ht : 1/2 ≤ t) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ Cj*t ≤ (2 : ℝ)^k₀ ∧
      ((2^k₀ : ℕ) : ℝ) ≤ 2*(Cj+8)*t := by
  have h0 : 0 ≤ t := by linarith
  have h4 : 4 ≤ (Cj+8)*t := by nlinarith [mul_nonneg hCj.le h0]
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
    (show 1 ≤ (Cj+8)*t by linarith) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j+1, ?_, ?_, ?_⟩
  · cases j with
    | zero => norm_num at hj'; linarith
    | succ j => omega
  · nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    nlinarith

private lemma log_size {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 2+log ((n : ℝ)+2) ≤ L) :
    1/2 ≤ log (2*(n : ℝ)) ∧ log (2*(n : ℝ)) ≤ L ∧ 2 ≤ L := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hl
  refine ⟨?_, ?_, ?_⟩
  · linarith [log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 2*n)]
  · rw [log_mul (by norm_num) hn0.ne']
    linarith [log_le_log hn0 (show (n : ℝ) ≤ n+2 by linarith)]
  · linarith [log_nonneg (by linarith : (1 : ℝ) ≤ n+2)]

/-- The literal constant of G2_det, with the upper dyadic scale constant
2(Cj+8). The lower scale Cj is the one selected by G2TailClaim. -/
def detFactor (d : ℕ) (Cj B : ℝ) : ℝ :=
  ((d : ℝ)+1)/d * (4 * (2*(Cj+8) * (((d : ℝ)+1)/d) + 2) *
    (2 * log (2 * √(B+1)) + 1) + 4) + 4

private lemma detFactor_nonneg (d : ℕ) {Cj B : ℝ} (hCj : 0 < Cj) (hB : 0 ≤ B) :
    0 ≤ detFactor d Cj B := by
  have hs : 1 ≤ √(B+1) := by rw [Real.one_le_sqrt]; linarith
  have ht : 0 ≤ log (2 * √(B+1)) := log_nonneg (by linarith)
  unfold detFactor
  positivity

private lemma bscore_envelope {t L C A b : ℝ} (ht : 1/2 ≤ t) (htL : t ≤ L)
    (hL : 2 ≤ L) (hA : 1 ≤ A) (hb : b ≤ C*A*L*t^4) :
    (t+b)*t ≤ (1+|C| * A)*L^6 := by
  have ht0 : 0 ≤ t := by linarith
  have ha0 : 0 ≤ A := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hb' : b ≤ |C| * A*L^5 := by
    calc
      b ≤ C*A*L*t^4 := hb
      _ ≤ |C| * A*L*t^4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) ha0) hl0) (by positivity)
      _ ≤ |C| * A*L*L^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htL 4) (by positivity)
      _ = _ := by ring
  have ht5 : t ≤ L^5 := htL.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num : 1 ≤ 5))
  calc
    _ ≤ ((1+|C| * A)*L^5) * L := mul_le_mul (by linarith) htL ht0 (by positivity)
    _ = _ := by ring

/-- G1's uniform bubble is all that is needed beyond the owner's
stopped G2 probability bound. A possibly signed supplied constant Cb is
enlarged to max Cb 0 before use. -/
theorem profile_of_G2 (hd : 2 ≤ d) (htail : G2TailClaim d) {Cb : ℝ}
    (hbubble : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d+1) → ∀ x,
      ∑ z, green H d x z ^ 2 ≤ Cb * log (2*Fintype.card W)) :
    ProfileTail d := by
  obtain ⟨Cj, C, hCj, htail'⟩ := htail
  intro A hA
  let B := max Cb 0
  have hB : 0 ≤ B := le_max_right _ _
  let D := neighborLoss d * detFactor d Cj B
  have hD : 0 ≤ D := mul_nonneg (neighborLoss_nonneg d) (detFactor_nonneg d hCj hB)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (D*(1+|C| * A)) (by norm_num : (1:ℝ)<2)
  refine ⟨6+e, ?_⟩
  intro W _ _ H _ hdeg L hL q hq
  have hn : 1 ≤ Fintype.card W := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  let t := log (2*(Fintype.card W : ℝ))
  obtain ⟨ht, htL, hL2⟩ := log_size hn hL
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hd1 : 1 ≤ d := by omega
  have hβ : ∀ x, ∑ z, green H d x z ^ 2 ≤ B * t := fun x =>
    (hbubble W H hdeg x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)
  obtain ⟨k₀, hk₀, hklo, hkhi⟩ := choose_scale hCj ht
  have hrow := htail' W H hdeg k₀ hklo A L hA hL q hq
  refine le_trans ?_ hrow
  unfold runProb
  refine sum_le_sum fun i _ => sum_le_sum fun l hl => ?_
  have hw : (word q l).Nodup := by
    obtain ⟨hnq, hndq, hcq⟩ := mem_SP.1 hq
    obtain ⟨_, _, hndl, _⟩ := (mem_ext hnq hndq hcq).1 hl
    exact List.nodup_reverse.2 (hndl.sublist (List.take_sublist _ _))
  have hgood : bsum H d k₀ (word q l) ≤ C*A*L*t^4 →
      ∀ y, profile H d (word q l) y ≤ L^(6+e) := by
    intro hsmall y
    let b := bD H d k₀ (word q l).toFinset
    have hsmall' : b ≤ C*A*L*t^4 :=
      (pivot_bD_le_bsum H d k₀ hw).trans hsmall
    have hdet : greenN H d y (word q l).toFinset ≤ detFactor d Cj B * ((t+b)*t) :=
      G2_det hd1 hdeg hk₀ (by positivity : 0 ≤ 2*(Cj+8)) hB hkhi hβ _ y
    calc
      _ ≤ neighborLoss d * greenN H d y (word q l).toFinset :=
        profile_le_pivots hd1 hdeg hw y
      _ ≤ neighborLoss d * (detFactor d Cj B * ((t+b)*t)) :=
        mul_le_mul_of_nonneg_left hdet (neighborLoss_nonneg d)
      _ = D*((t+b)*t) := (mul_assoc _ _ _).symm
      _ ≤ D*((1+|C| * A)*L^6) :=
        mul_le_mul_of_nonneg_left (bscore_envelope ht htL hL2 hA hsmall') hD
      _ = (D*(1+|C| * A))*L^6 := (mul_assoc _ _ _).symm
      _ ≤ L^e * L^6 := mul_le_mul_of_nonneg_right
        (he.le.trans (pow_le_pow_left₀ (by norm_num) hL2 e)) (by positivity)
      _ = _ := by rw [pow_add L 6 e, mul_comm]
  split_ifs with hfirst hsecond
  · exact le_rfl
  · obtain ⟨y, hy⟩ := hfirst
    exact (not_lt_of_ge (hgood (le_of_not_gt hsecond) y) hy).elim
  · exact stopW_nonneg_of_ext hd1 hdeg hq hl
  · exact le_rfl

/-- Uniform G1 bubble + G2 probability statement, with the deterministic
part proved upstream, imply the owner's exact G4 statement. -/
theorem G4_of_G2 (hd : 2 ≤ d) (htail : G2TailClaim d) {Cb : ℝ}
    (hbubble : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d+1) → ∀ x,
      ∑ z, green H d x z ^ 2 ≤ Cb * log (2*Fintype.card W)) :
    Geometry.G4Claim d :=
  G4_of_profile hd (profile_of_G2 hd htail hbubble)

/-- In particular, no G2 or profile hypothesis remains once the two
uniform Green estimates of (G1) are available. -/
theorem G4_of_green (hd : 2 ≤ d) {H K : ℝ} (hH : 0 ≤ H)
    (hG₁ : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      (∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2) ∧
      (∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card W))) :
    Geometry.G4Claim d :=
  G4_of_G2 hd (ScoreStopped.G2TailClaim_of_green hd hH hG₁) (Cb := K)
    (fun W _ _ G _ hdeg => (hG₁ W G hdeg).2)

end CriticalCounting.HardCore.Walk.PreSlot
