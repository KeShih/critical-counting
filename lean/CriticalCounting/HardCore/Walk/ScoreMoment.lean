import CriticalCounting.HardCore.Walk.CycleCode
import CriticalCounting.HardCore.Geometry.Defs

/-!
# A deterministic Green first moment for the bare neighborhood score

This supplies the first moment input to Walk.ScoreExp from the endpoint
and bubble bounds of (G1), with no nearest-site estimate. All graph
objects use the actual Geometry.Defs and Geometry.Score conventions.
The logarithmic factor arises once from additive cycle occupation, twice
from the two Green bubbles, and once from summing active dyadic levels.

Integration notes (review). Scope: Appendix C.2, the bound on B_j and B and 'the expected B-sum along any run is O(log⁴(2n)); the same holds for sums over closed neighborhoods', in Green form. `neighborhood_moment` proves Σ_x G(y,x)·bD(k₀,N[x]) ≤ momentCoef(d,H,K)·log⁴(2n) for every y, for the literal `Geometry.Bsc`/`bD`/`nbhd`. Hypotheses: d ≥ 2; maximum degree ≤ d+1; H ≥ 0 with greenJ G d r u v ≤ H/(r+1)²; the row bubble Σ_w G(x,w)² ≤ K log(2n); and the lower cutoff 8 log(2n) ≤ 2^{k₀} (a d-independent instance of the paper's 'j₀ dyadic above C_d log(2n)'). Here momentCoef = 6(d+2)(d+κ)(8κ² + 32K²·cycleCoef d H) and κ = (d+1)/d. The two analytic premises are exactly the second and third conjuncts of `Visits.G1_unconditional` (H = g1Const d (3e¹²(1+32(4d+5))) 242, K = 2(3e¹²(1+32(4d+5)))²(d+2)). Hence this Green-form first moment holds unconditionally for d ≥ 2 with constants depending only on d. It closes the open items 'first moment behind ScoreExp not proved' (notes of `Walk/ScoreExp.lean`) and 'bridge cycleCharge = 2·Geometry.cs not proved' (notes of `Walk/PairSplit.lean`, by `cycleCharge_eq_two_cs`). The route differs from the paper. The paper's nearest-site estimate and the reversal bound Σ_t m_r(X_t,u) ≤ Cd^r are replaced by the Green cut `green_one_cap_G3`, applied once more (`charged_prefix_convolution`). The n·d^{-j/4} term is absorbed through the cutoff 2n·d^{-⌊j/4⌋} ≤ 1 (`green_window_le`). Not covered: the run or stopped-law form (`ScoreExpectation.BSumClaim_of_green`); the deterministic half of (G2) (`Geometry.G2_det`, which uses an upper cutoff 2^{k₀} ≤ Cj log(2n)). Joint use with G2_det needs the least admissible k₀, which has 2^{k₀} ≤ 16 log(2n) and k₀ ≥ 3; no theorem here states that. 'Actual' and 'exact' in the docstrings refer to the project's literal definitions, not to any cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-additive-suite/Moment/fix1 (sha256 440a1a11...); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.ScoreMoment

open PairSplit CycleCode

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Every oriented proper lap lies in exactly one dyadic block. -/
theorem cycleCharge_eq_two_cs (x : V) :
    cycleCharge G d x = 2 * Geometry.cs G d x := by
  have hsum : (∑ k ∈ range (Fintype.card V), ∑ L ∈ lapBlock G (2^k) x, lapMass d L) =
      cycleCharge G d x := by
    simp_rw [lapBlock, sum_filter]
    rw [sum_comm, cycleCharge]
    refine sum_congr rfl fun L hL => ?_
    obtain ⟨hl, -, hn, -⟩ := mem_laps.1 hL
    have hne : L.length ≠ 0 := by omega
    have hk : Nat.log 2 L.length ∈ range (Fintype.card V) :=
      mem_range.2 ((Nat.log_lt_self 2 hne).trans_le hn.length_le_card)
    have hwin : 2 ^ (Nat.log 2 L.length) ≤ L.length ∧ L.length < 2 * 2 ^ (Nat.log 2 L.length) := by
      exact ⟨Nat.pow_log_le_self 2 hne, by
        simpa only [pow_succ, mul_comm] using
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L.length⟩
    rw [sum_eq_single (Nat.log 2 L.length)]
    · exact if_pos hwin
    · intro k _ hne
      exact if_neg fun hw => hne (Geometry.dyadic_unique hw hwin)
    · exact fun h => (h hk).elim
  simp_rw [Geometry.cs, cj_eq_lapBlock, ← mul_sum]
  rw [hsum]
  ring

/-- An explicit logarithmic bound in the oriented convention used by
the paired-path term, via the owner's existing dyadic Green lemma. -/
theorem green_cycleCharge_le {C : ℝ} (hC : 0 ≤ C)
    (h : Geometry.AdditiveScore G d C) (x : V) :
    ∑ z, green G d x z * cycleCharge G d z ≤ 4 * C * Real.log (2 * Fintype.card V) := by
  calc
    _ = 2 * ∑ z, green G d x z * Geometry.cs G d z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by rw [cycleCharge_eq_two_cs, mul_left_comm]
    _ ≤ _ := by linarith only [Geometry.green_cs_le hC h x]

/-- Exact finite geometric estimate; no extension to infinite sums. -/
private lemma geom_index_le_four (hd : 2 ≤ d) (m : ℕ) :
    ∑ r ∈ range m, ((d : ℝ) ^ r)⁻¹ * ((r:ℝ)+1) ≤ 4 := by
  let F : ℕ → ℝ := fun r => (2*((r:ℝ)+2))/2^r
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ ∑ r ∈ range m, (F r - F (r+1)) := by
      refine sum_le_sum fun r _ => ?_
      calc
        _ ≤ ((2:ℝ)^r)⁻¹ * ((r:ℝ)+1) := by
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hd' r)) (by positivity)
        _ = _ := by unfold F; push_cast; rw [pow_succ]; field_simp; ring
    _ ≤ 4 := by
      rw [sum_range_sub']
      have hm : 0 ≤ F m := by unfold F; positivity
      exact (sub_le_self _ hm).trans_eq (by norm_num [F])

/-- A second Green convolution paid by a row bubble, with the common prefix
retaining both copies of its path weight. No nearest-position lemma needed. -/
theorem charged_prefix_convolution {M : ℝ} (hd : 2 ≤ d)
    (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ M)
    (m : ℕ) (y u : V) :
    (∑ x, green G d y x * ∑ r ∈ range m, ((d:ℝ)^r)⁻¹ * greenJ G d r x u) ≤
      4 * M * green G d y u := by
  have hM : 0 ≤ M := (sum_nonneg fun _ _ => sq_nonneg _).trans (hB u)
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range m, (((d:ℝ)^r)⁻¹ * ((r:ℝ)+1)) * (M * green G d y u) := by
      refine sum_le_sum fun r _ => ?_
      calc
        _ ≤ ((d:ℝ)^r)⁻¹ * ∑ x, green G d y x * greenCap G d r u x := by
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          rw [mul_left_comm, greenCap_symm r u x]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun k => greenJ G d k x u)
              (fun k _ => greenJ_nonneg k x u) (mem_range.2 (Nat.lt_succ_self r)))
            (green_nonneg _ _)) (by positivity)
        _ ≤ ((d:ℝ)^r)⁻¹ * (((r:ℝ)+1) * M * green G d y u) :=
          mul_le_mul_of_nonneg_left (green_one_cap_G3 hB r y u) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc (4:ℝ)]
      exact mul_le_mul_of_nonneg_right (geom_index_le_four hd m)
        (mul_nonneg hM (green_nonneg _ _))

/-- Apply the contraction directly to the oriented-cycle term. -/
theorem off_diagonal_green_le {M C : ℝ} (hd : 2 ≤ d)
    (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ M)
    (hC : 0 ≤ C) (h : Geometry.AdditiveScore G d C) (y : V) :
    (∑ x, green G d y x * ∑ u, (∑ r ∈ range (Fintype.card V),
      ((d:ℝ)^r)⁻¹ * greenJ G d r x u) * cycleCharge G d u) ≤
      16 * M * C * Real.log (2 * Fintype.card V) := by
  have hM : 0 ≤ M := (sum_nonneg fun _ _ => sq_nonneg _).trans (hB y)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  calc
    _ ≤ 4*M * ∑ u, green G d y u * cycleCharge G d u := by
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (charged_prefix_convolution hd hB _ y u)
        (sum_nonneg fun _ _ => by unfold lapMass; positivity)
    _ ≤ 4*M * (4*C * Real.log (2 * Fintype.card V)) :=
      mul_le_mul_of_nonneg_left (green_cycleCharge_le hC h y) (by positivity)
    _ = _ := by ring

private lemma geom_le_two (hd : 2 ≤ d) (m : ℕ) :
    ∑ r ∈ range m, ((d:ℝ)^r)⁻¹ ≤ 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ, mul_inv, ← sum_mul, pow_zero, inv_one]
    have h := mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr hdp.le)
    have hh : (2:ℝ) * (d:ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hdp, one_mul]
      exact hd'
    linarith only [h, hh]

private lemma geom_icc_le (hd : 2 ≤ d) (a b : ℕ) :
    ∑ r ∈ Icc a b, ((d:ℝ)^r)⁻¹ ≤ 2 * ((d:ℝ)^a)⁻¹ := by
  have hsub : Icc a b ⊆ (range (b+1)).image fun k => k+a := by
    intro r hr
    obtain ⟨ha,hb⟩ := mem_Icc.1 hr
    exact mem_image.2 ⟨r-a, mem_range.2 (by omega), by omega⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun r => ((d:ℝ)^r)⁻¹)
    hsub (fun _ _ _ => by positivity)) ?_
  rw [sum_image (by intro i _ k _ h; exact Nat.add_right_cancel h)]
  simp_rw [pow_add, mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (geom_le_two hd (b+1)) (by positivity)

private lemma green_row_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) (y : V) :
    ∑ x, green G d y x ≤ (Fintype.card V : ℝ) * (((d:ℝ)+1)/d) := by
  unfold green
  rw [sum_comm]
  have h := sum_le_sum (s := range (Fintype.card V))
    fun r _ => sum_greenJ_le (G := G) hd hdeg r y
  simpa only [sum_const, card_range, nsmul_eq_mul] using h

/-- The actual B_j Green bound. The finite cutoff is deliberately
separated from its logarithmic sufficient condition. -/
theorem green_window_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {M C : ℝ} (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ M)
    (hC : 0 ≤ C) (h : Geometry.AdditiveScore G d C)
    (j : ℕ) (hcut : 2 * (Fintype.card V : ℝ) * ((d:ℝ)^(j/4))⁻¹ ≤ 1) (y : V) :
    (∑ x, green G d y x * ∑ w, (∑ k ∈ Icc (j/4) (2*j), greenJ G d k x w)^2) ≤
      (((d:ℝ)+1)/d)^2 + 32 * j * M^2 * C * Real.log (2 * Fintype.card V) := by
  have hd₁ : 1 ≤ d := by omega
  have hM : 0 ≤ M := (sum_nonneg fun _ _ => sq_nonneg _).trans (hB y)
  let κ := ((d:ℝ)+1)/d
  let I := Icc (j/4) (2*j)
  have hI : I ⊆ range (2*j+1) :=
    fun _ hi => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hi).2)
  let F := fun x => ∑ u, (∑ r ∈ range (Fintype.card V),
    ((d:ℝ)^r)⁻¹ * greenJ G d r x u) * cycleCharge G d u
  calc
    _ ≤ ∑ x, green G d y x * (κ * (∑ k ∈ I, ((d:ℝ)^k)⁻¹)
        + (((2*j:ℕ):ℝ) * M) * F x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (window_pair_bound hd₁ hdeg hB I hI x) (green_nonneg _ _)
    _ = (∑ x, green G d y x) * (κ * ∑ k ∈ I, ((d:ℝ)^k)⁻¹)
        + (((2*j:ℕ):ℝ) * M) * ∑ x, green G d y x * F x := by
      rw [sum_mul, mul_sum _ _ (((2*j:ℕ):ℝ)*M), ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ κ^2 + 32 * j * M^2 * C * Real.log (2 * Fintype.card V) := by
      refine add_le_add ?_ ?_
      · calc
          _ ≤ (Fintype.card V : ℝ) * κ * (κ * (2 * ((d:ℝ)^(j/4))⁻¹)) :=
            mul_le_mul (green_row_le hd₁ hdeg y)
              (mul_le_mul_of_nonneg_left (geom_icc_le hd _ _) (by unfold κ; positivity))
              (mul_nonneg (by unfold κ; positivity) (sum_nonneg fun _ _ => by positivity))
              (by unfold κ; positivity)
          _ = (2 * (Fintype.card V : ℝ) * ((d:ℝ)^(j/4))⁻¹) * κ^2 := by ring
          _ ≤ κ^2 := by simpa using mul_le_mul_of_nonneg_right hcut (sq_nonneg κ)
      · refine le_trans (mul_le_mul_of_nonneg_left (off_diagonal_green_le hd hB hC h y)
          (by positivity : (0:ℝ) ≤ ((2*j:ℕ):ℝ) * M)) ?_
        apply le_of_eq
        push_cast
        ring

/-! ### Active dyads for the exact Geometry.Bsc sum -/

private lemma half_log_two : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  linarith

private lemma half_log_two_mul (n : ℕ) (hn : 1 ≤ n) : (1/2:ℝ) ≤ Real.log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact half_log_two.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma dyad_cutoff (hd : 2 ≤ d) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 8 * Real.log (2*n) ≤ (2:ℝ)^k) :
    2 * (n : ℝ) * ((d:ℝ)^((2:ℕ)^k / 4))⁻¹ ≤ 1 := by
  have hl := half_log_two_mul n hn
  have hk2 : 2 ≤ k := by
    by_contra h
    have h0 : k = 0 ∨ k = 1 := by omega
    rcases h0 with rfl | rfl <;> norm_num at hk <;> linarith
  have hdiv : 4 ∣ (2:ℕ)^k := Nat.pow_dvd_pow 2 hk2
  have hquad : (4:ℝ) * (((2:ℕ)^k / 4 : ℕ) : ℝ) = (2:ℝ)^k := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hlog := half_log_two.trans (Real.log_le_log (by norm_num) hd')
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  linarith only [hquad,hk,mul_le_mul_of_nonneg_left hlog
    (show (0:ℝ) ≤ (((2:ℕ)^k / 4 : ℕ) : ℝ) by positivity)]

private lemma dyad_inactive {k : ℕ} (hk : Nat.log 2 (Fintype.card V) + 3 ≤ k) (x : V) :
    Geometry.Bj G d (2^k) x = 0 := by
  let n := Fintype.card V
  have hn := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hnk : 4*n ≤ 2^k := by
    calc
      4*n ≤ 4*2^(Nat.log 2 n+1) := Nat.mul_le_mul_left _ hn.le
      _ = 2^(Nat.log 2 n+3) := by
        rw [show Nat.log 2 n+3 = Nat.log 2 n+1+2 by omega, pow_add]
        ring
      _ ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by norm_num) hk
  unfold Geometry.Bj Geometry.greenIcc Geometry.greenS
  refine sum_eq_zero fun z _ => ?_
  have hh : ∑ r ∈ Icc (2^k/4) (2*2^k), greenJ G d r x z = 0 := by
    refine sum_eq_zero fun r hr => greenJ_eq_zero_of_card_le ?_ x z
    have ha := (mem_Icc.1 hr).1
    change n ≤ r
    omega
  rw [hh]
  norm_num

private lemma green_level_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {K C : ℝ} (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card V))
    (hC : 0 ≤ C) (h : Geometry.AdditiveScore G d C)
    {k : ℕ} (hk : 8 * Real.log (2 * Fintype.card V) ≤ (2:ℝ)^k) (y : V) :
    (∑ x, green G d y x * (Geometry.Bj G d (2^k) x / 2^k)) ≤
      (8 * (((d:ℝ)+1)/d)^2 + 32 * K^2 * C) * Real.log (2 * Fintype.card V)^3 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩
  have hw := green_window_le hd hdeg hB hC h (2^k) (dyad_cutoff hd hn hk) y
  change (∑ x, green G d y x * Geometry.Bj G d (2^k) x) ≤ _ at hw
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hw
  simp_rw [← mul_div_assoc]
  conv_lhs => simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  refine hw.trans ?_
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (half_log_two_mul _ hn) 3
  have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ 8 * Real.log (2 * Fintype.card V)^3 := by linarith
  have h3 := h1.trans (le_mul_of_one_le_right (show (0:ℝ) ≤ 2^k by positivity) h2)
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (((d:ℝ)+1)/d))]

/-- The raw B score, with its actual upper cutoff n+3. Only the active
levels below Nat.log 2 n + 3 count against the logarithmic factor. -/
theorem green_Bsc_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {K C : ℝ} (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card V))
    (hC : 0 ≤ C) (h : Geometry.AdditiveScore G d C)
    {k₀ : ℕ} (hk₀ : 8 * Real.log (2 * Fintype.card V) ≤ (2:ℝ)^k₀) (y : V) :
    (∑ x, green G d y x * Geometry.Bsc G d k₀ x) ≤
      6 * (8 * (((d:ℝ)+1)/d)^2 + 32 * K^2 * C) * Real.log (2 * Fintype.card V)^4 := by
  let n := Fintype.card V
  let L := Real.log (2*n)
  let D := 8 * (((d:ℝ)+1)/d)^2 + 32 * K^2 * C
  let J := Ico k₀ (n+3)
  let A := J.filter fun k => k < Nat.log 2 n + 3
  let F := fun k : ℕ => ∑ x, green G d y x * (Geometry.Bj G d (2^k) x / 2^k)
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨y⟩
  have hL : 0 ≤ L := (show (0:ℝ) ≤ 1/2 by norm_num).trans (half_log_two_mul n hn)
  have hD : 0 ≤ D := by unfold D; positivity
  have ha : (A.card : ℝ) ≤ 6 * L := by
    have hs : A ⊆ range (Nat.log 2 n + 3) := fun _ hk => mem_range.2 (mem_filter.1 hk).2
    have hcard := (card_le_card hs).trans (card_range _).le
    have hcard' : (A.card : ℝ) ≤ (Nat.log 2 n : ℝ) + 3 := by exact_mod_cast hcard
    unfold L
    linarith only [hcard', Geometry.natLog_succ_le n hn, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  calc
    _ = ∑ k ∈ J, F k := by
      simp_rw [Geometry.Bsc, mul_sum]
      exact sum_comm
    _ = ∑ k ∈ A, F k := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro k hk hna
      have hkl : Nat.log 2 n + 3 ≤ k :=
        le_of_not_gt fun hh => hna (mem_filter.2 ⟨hk,hh⟩)
      exact sum_eq_zero fun x _ => by rw [dyad_inactive hkl, zero_div, mul_zero]
    _ ≤ ∑ _k ∈ A, D * L^3 := by
      refine sum_le_sum fun k hk => ?_
      have hk0 : k₀ ≤ k := (mem_Ico.1 (mem_filter.1 hk).1).1
      exact green_level_le hd hdeg hB hC h (hk₀.trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk0)) y
    _ ≤ 6 * L * (D * L^3) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 6 * D * L^4 := by ring

/-! ### The closed-neighborhood score -/

private lemma shift (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) (y z : V) :
    (∑ x ∈ Geometry.nbhd G z, green G d y x) ≤
      (((d:ℝ)+2) * (d + ((d:ℝ)+1)/d)) * green G d y z := by
  let n := Fintype.card V
  have hcard : (Geometry.nbhd G z).card ≤ d+2 := by
    refine (card_insert_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.succ_le_succ (hdeg z)
  have hcard' : ((Geometry.nbhd G z).card : ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast hcard
  calc
    _ ≤ ∑ _x ∈ Geometry.nbhd G z, ((d:ℝ) + ((d:ℝ)+1)/d) * green G d y z := by
      refine sum_le_sum fun x hx => ?_
      have ha : x = z ∨ G.Adj z x := by simpa [Geometry.nbhd] using hx
      have hshift := Geometry.greenLe_nbr_left hd hdeg ha n y
      rw [Geometry.greenLe_eq_green (r := n) (by change n ≤ n+1; omega),
        Geometry.greenLe_eq_green (r := n+1) (by change n ≤ n+1+1; omega)] at hshift
      rw [green_symm y x, green_symm y z]
      exact hshift
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard'
        (mul_nonneg (by positivity) (green_nonneg _ _))

private lemma green_neighborhood_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (y : V) :
    (∑ x, green G d y x * ∑ z ∈ Geometry.nbhd G x, w z) ≤
      (((d:ℝ)+2) * (d + ((d:ℝ)+1)/d)) * ∑ z, green G d y z * w z := by
  calc
    _ = ∑ x, ∑ z, if x ∈ Geometry.nbhd G z then green G d y x * w z else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have he : (univ.filter fun z => x ∈ Geometry.nbhd G z) = Geometry.nbhd G x := by
        ext z
        simp [Geometry.nbhd, eq_comm, G.adj_comm]
      rw [← sum_filter, he, mul_sum]
    _ = ∑ z, (∑ x ∈ Geometry.nbhd G z, green G d y x) * w z := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_filter, sum_mul]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (shift hd hdeg y z) (hw z)

/-- Additive-score constant in the owner's unoriented convention. -/
def cycleCoef (d : ℕ) (H : ℝ) : ℝ :=
  (((d:ℝ)+1) / (d-1)) * (((d:ℝ)+1) / d) * (1+16*H) / 2

/-- Constant in the first-moment estimate; independent of n and the initial state. -/
def momentCoef (d : ℕ) (H K : ℝ) : ℝ :=
  6 * ((d:ℝ)+2) * ((d:ℝ) + ((d:ℝ)+1)/d) *
    (8 * (((d:ℝ)+1)/d)^2 + 32 * K^2 * cycleCoef d H)

/-- The exact first moment for w(x)=b(N[x]) used in ScoreExp. The two
analytic inputs are precisely the endpoint and bubble inequalities in (G1). -/
theorem neighborhood_moment (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {H K : ℝ} (hH : 0 ≤ H)
    (heat : ∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2)
    (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card V))
    {k₀ : ℕ} (hk₀ : 8 * Real.log (2 * Fintype.card V) ≤ (2:ℝ)^k₀) (y : V) :
    (∑ x, green G d y x * Geometry.bD G d k₀ (Geometry.nbhd G x)) ≤
      momentCoef d H K * Real.log (2 * Fintype.card V)^4 := by
  have ha : Geometry.AdditiveScore G d (cycleCoef d H) :=
    additiveScore_of_heat hd hdeg hH heat
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d:ℝ)-1 := by linarith
  have hC : 0 ≤ cycleCoef d H := by unfold cycleCoef; positivity
  have hw : ∀ x, 0 ≤ Geometry.Bsc G d k₀ x :=
    fun _ => sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (green_neighborhood_le (by omega : 1 ≤ d) hdeg hw y).trans ?_
  refine (mul_le_mul_of_nonneg_left (green_Bsc_le hd hdeg hB hC ha hk₀ y)
    (by positivity : (0:ℝ) ≤ ((d:ℝ)+2) * (d + ((d:ℝ)+1)/d))).trans_eq ?_
  unfold momentCoef
  ring

end CriticalCounting.HardCore.Walk.ScoreMoment
