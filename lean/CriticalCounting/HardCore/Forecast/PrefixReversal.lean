import CriticalCounting.HardCore.Forecast.PrefixDensityTelescope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Finite prediction reversal for the absolute drift in Appendix D.3

The group labels can be selected after seeing the trajectory. Only the
scores and pair tests must be known at the later row. Reversal is against
the unconditioned raw prefixes, with quotient zero on a raw-null atom.
An unused time can be put in a dummy group with b = 0 and weight 1
between dummy rows. This does not prove the application-specific bounds
on the predictions, nor the full physical column estimate.

Scope (review). `prefix_reversal` is the finite, integrated core of estimate (C) in handoffs/resumed-forecast-20261213/cold/D3-prefix-density.md. It runs from the grouped Cauchy/log-load step through the two prefix identities. It replaces, in integrated form, the proof of the paper's (U19) in D.3: the dyadic-bin and n_t-restart Cauchy paragraph just after (U19). It does not replace the pathwise (U19), and it does not replace the centered-increment paragraph, which is (A) in PrefixDensityTelescope. The statement is Σ_{i∈G} ν_i (Σ_s b_s)² ≤ card γ·log(1+NK/η)·[η Σ_s E_P b_s² + Σ_t ∫ L_t dν]. Here L_t is the raw P-prediction of Σ_s A_ts b_s² on the h t-atom, with 0 on raw-null atoms. card γ counts a dummy tag for inactive rows, so with (run, dyadic bin) tags it equals J·B_M + 1. P must be the full, unconditioned raw law. To restrict to an event that is not h 0-measurable (a failure event, a length class), replace ν by ν·1_F (or use G). Do not restrict P: that turns every L_t into an F-conditioned prediction. Not proved here: the retention split (M_s < η) and the bound ηWB²C² on the regularizer; L_t ≤ 3^{2-r} M_t^{2-r} Q_t; the physical raw scores b_s ≤ B·M_s; the run count on G and the mass of G^c; adaptedness of {s<σ(t)} at h s; the physical majorants on K, W and B, and the choice of η; the small-M remainder; the conditional score bound (B) on Q_t through (U20); the fixed-type bound (D); (U21), (U11) and (U14).

Warning (review): `P` must be the full unconditioned raw law. `predict` is a ratio, so restricting `P` to an event `F` that is not `h 0`-measurable turns every `L_t` into a conditional prediction given `F`; any such restriction (e.g. to a failure event or a length submeasure) must go into `ν` (`ν·1_F ≤ K·P` still holds) or into `G`, never into `P`.

Contributed through the Dot helper handoff resumed-forecast-20261213/cold/reversal (sha256 4f9b7000...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.PrefixDensity.Reversal

open Real Finset

set_option linter.unusedSectionVars false

variable {γ Ω κ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype Ω] [Fintype κ] [DecidableEq κ] {N : ℕ} {η K : ℝ}

/-- A partial-sum estimate, with no lower cutoff on positive summands. -/
lemma harmonic (hη : 0 < η) (a : ℕ → ℝ) (ha : ∀ s < N, 0 ≤ a s) :
    ∑ s ∈ range N, a s / (η + ∑ t ∈ range (s + 1), a t) ≤
      log (η + ∑ s ∈ range N, a s) - log η := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hpre : ∀ t < n, 0 ≤ a t := fun t ht => ha t (Nat.lt_succ_of_lt ht)
    have hnew := ha n (Nat.lt_succ_self _)
    let x := η + ∑ t ∈ range n, a t
    have hx : 0 < x := add_pos_of_pos_of_nonneg hη
      (sum_nonneg fun t ht => hpre t (mem_range.mp ht))
    have hy := add_pos_of_pos_of_nonneg hx hnew
    have hlog := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at hlog
    have hsum : x / (x + a n) + a n / (x + a n) = 1 := by
      rw [← add_div, div_self hy.ne']
    have htotal : η + ∑ t ∈ range (n + 1), a t = x + a n := by
      unfold x
      rw [sum_range_succ, add_assoc]
    rw [sum_range_succ, htotal]
    have hp : ∑ s ∈ range n, a s / (η + ∑ t ∈ range (s + 1), a t) ≤
        log x - log η := ih hpre
    linarith only [hp, hlog, hsum]

/-- Logarithmic load bound for arbitrary, possibly retrospective, groups. -/
lemma grouped_load (hη : 0 < η) (hK : 0 ≤ K)
    (tag : ℕ → γ) (d S : ℕ → ℝ) (hd : ∀ s < N, 0 ≤ d s)
    (hcap : ∀ s < N, d s ≤ K)
    (hS : ∀ s < N, η + (∑ t ∈ range (s + 1), if tag t = tag s then d t else 0) ≤ S s) :
    ∑ s ∈ range N, d s / S s ≤
      (Fintype.card γ : ℝ) * (log (η + (N : ℝ) * K) - log η) := by
  have part (j : γ) : ∑ s ∈ range N, (if tag s = j then d s else 0) / S s ≤
      log (η + (N : ℝ) * K) - log η := by
    let a := fun t => if tag t = j then d t else 0
    have ha (t : ℕ) (ht : t < N) : 0 ≤ a t := by
      unfold a
      split
      · exact hd t ht
      · exact le_rfl
    have hsum : ∑ t ∈ range N, a t ≤ (N : ℝ) * K := by
      calc
        _ ≤ ∑ _t ∈ range N, K := by
          refine sum_le_sum fun t ht => ?_
          unfold a
          split
          · exact hcap t (mem_range.mp ht)
          · exact hK
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ ∑ s ∈ range N, a s / (η + ∑ t ∈ range (s + 1), a t) := by
        refine sum_le_sum fun s hs => ?_
        have hs' := mem_range.mp hs
        have hl : 0 < η + ∑ t ∈ range (s + 1), a t := by
          refine add_pos_of_pos_of_nonneg hη (sum_nonneg fun t ht => ha t ?_)
          exact lt_of_lt_of_le (mem_range.mp ht) (show s + 1 ≤ N from hs')
        by_cases he : tag s = j
        · have hu := hS s hs'
          rw [he] at hu
          exact div_le_div_of_nonneg_left (ha s hs') hl hu
        · simp [a, he]
      _ ≤ _ := harmonic hη a ha
      _ ≤ _ := by
        have h0 : 0 < η + ∑ t ∈ range N, a t :=
          add_pos_of_pos_of_nonneg hη (sum_nonneg fun t ht => ha t (mem_range.mp ht))
        have hlog := log_le_log h0 (add_le_add le_rfl hsum)
        linarith only [hlog]
  calc
    _ = ∑ j : γ, ∑ s ∈ range N, (if tag s = j then d s else 0) / S s := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_div]
      simp
    _ ≤ ∑ _j : γ, (log (η + (N : ℝ) * K) - log η) := sum_le_sum fun j _ => part j
    _ = _ := by simp [nsmul_eq_mul, mul_sub]

lemma grouped_square (hη : 0 < η) (hK : 0 ≤ K)
    (tag : ℕ → γ) (d S b : ℕ → ℝ) (hd : ∀ s < N, 0 < d s)
    (hcap : ∀ s < N, d s ≤ K) (hpos : ∀ s < N, 0 < S s)
    (hS : ∀ s < N, η + (∑ t ∈ range (s + 1), if tag t = tag s then d t else 0) ≤ S s) :
    (∑ s ∈ range N, b s) ^ 2 ≤
      ((Fintype.card γ : ℝ) * (log (η + (N : ℝ) * K) - log η)) *
        ∑ s ∈ range N, S s * b s ^ 2 / d s := by
  have hnn (s : ℕ) (hs : s ∈ range N) : 0 ≤ S s * b s ^ 2 / d s :=
    div_nonneg (mul_nonneg (hpos s (mem_range.mp hs)).le (sq_nonneg _))
      (hd s (mem_range.mp hs)).le
  calc
    _ ≤ (∑ s ∈ range N, d s / S s) * ∑ s ∈ range N, S s * b s ^ 2 / d s := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ hnn ?_
      · exact fun s hs => div_nonneg (hd s (mem_range.mp hs)).le (hpos s (mem_range.mp hs)).le
      · intro s hs
        have hd' := (hd s (mem_range.mp hs)).ne'
        have hS' := (hpos s (mem_range.mp hs)).ne'
        exact le_of_eq (by field_simp)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (grouped_load hη hK tag d S (fun s hs => (hd s hs).le) hcap hS) (sum_nonneg hnn)

variable {P ν : Ω → ℝ}

def density (P ν : Ω → ℝ) (h : Ω → κ) (i : Ω) : ℝ := shifted 0 P ν h i

/-- Bare expectation on the prefix atom. Division by zero gives zero. -/
def predict (P : Ω → ℝ) (h : Ω → κ) (f : Ω → ℝ) (i : Ω) : ℝ :=
  (∑ j ∈ block h (h i), P j * f j) / ∑ j ∈ block h (h i), P j

lemma predict_null (P : Ω → ℝ) (h : Ω → κ) (f : Ω → ℝ) (i : Ω)
    (hi : ∑ j ∈ block h (h i), P j = 0) : predict P h f i = 0 := by
  simp [predict, hi]

/-- No measurability hypothesis on f. In particular f may test a future stop. -/
lemma backward_pair (P ν : Ω → ℝ) (h : Ω → κ) (f : Ω → ℝ) :
    ∑ i, P i * density P ν h i * f i = ∑ i, ν i * predict P h f i := by
  rw [← sum_fiberwise univ h (fun i => P i * density P ν h i * f i),
    ← sum_fiberwise univ h (fun i => ν i * predict P h f i)]
  refine sum_congr rfl fun a _ => ?_
  let s := block h a
  change ∑ i ∈ s, P i * density P ν h i * f i = ∑ i ∈ s, ν i * predict P h f i
  calc
    _ = ((∑ i ∈ s, ν i) / (∑ i ∈ s, P i)) * ∑ i ∈ s, P i * f i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have he : h i = a := (mem_filter.mp hi).2
      simp only [density, shifted, ratio, he, add_zero, s]
      ring
    _ = (∑ i ∈ s, ν i) * ((∑ i ∈ s, P i * f i) / ∑ i ∈ s, P i) := by ring
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have he : h i = a := (mem_filter.mp hi).2
      simp only [predict, he, s]

lemma density_bounds (hP : ∀ i, 0 ≤ P i) (hν : ∀ i, 0 ≤ ν i)
    (hK : 0 ≤ K) (hdom : ∀ i, ν i ≤ K * P i) (h : Ω → κ) (i : Ω) :
    0 ≤ density P ν h i ∧ density P ν h i ≤ K := by
  simpa only [density, shifted, add_zero] using
    (ratio_spec hP hν hK hdom 0 (block h (h i))).1

lemma density_pos (hP : ∀ i, 0 ≤ P i) (hν : ∀ i, 0 ≤ ν i)
    (hdom : ∀ i, ν i ≤ K * P i) (h : Ω → κ) (i : Ω) (hi : 0 < ν i) :
    0 < density P ν h i := by
  have hp : 0 < P i := by
    rcases (hP i).eq_or_lt with he | he
    · have hu := hdom i
      rw [← he, mul_zero] at hu
      exact False.elim ((not_lt_of_ge hu) hi)
    · exact he
  have hm : i ∈ block h (h i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hn := hi.trans_le (single_le_sum (f := ν) (fun j _ => hν j) hm)
  have hd := hp.trans_le (single_le_sum (f := P) (fun j _ => hP j) hm)
  simpa only [density, shifted, ratio, add_zero] using div_pos hn hd

/-- At zero density the quotient contributes zero; equality need not hold. -/
lemma cancel_density (hP : ∀ i, 0 ≤ P i) (hν : ∀ i, 0 ≤ ν i)
    (hK : 0 ≤ K) (hdom : ∀ i, ν i ≤ K * P i)
    (h : Ω → κ) (B : Ω → ℝ) (hB : Known h B) (hB0 : ∀ i, 0 ≤ B i) :
    ∑ i, ν i * (B i / density P ν h i) ≤ ∑ i, P i * B i := by
  let f := fun i => B i / density P ν h i
  have hf : Known h f := by
    intro i j hij
    simp only [f, density, shifted, hB i j hij, hij]
  have hp := shifted_pair hP hν hK hdom 0 h f hf
  simp only [zero_mul, add_zero] at hp
  change ∑ i, ν i * f i ≤ _
  rw [← hp]
  refine sum_le_sum fun i _ => ?_
  change P i * density P ν h i * (B i / density P ν h i) ≤ P i * B i
  by_cases hd : density P ν h i = 0
  · rw [hd, mul_zero, zero_mul]
    exact mul_nonneg (hP i) (hB0 i)
  · rw [mul_assoc, mul_comm (density P ν h i), div_mul_cancel₀ _ hd]

/-- Pair expansion followed by the raw conditional average. -/
lemma expand_pairs (η : ℝ) (P ν : Ω → ℝ) (N : ℕ) (h : ℕ → Ω → κ)
    (A : ℕ → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) :
    ∑ s ∈ range N, ∑ i, P i *
      ((η + ∑ t ∈ range N, density P ν (h t) i * A t s i) * b s i ^ 2) =
    η * (∑ s ∈ range N, ∑ i, P i * b s i ^ 2) +
    ∑ t ∈ range N, ∑ i, ν i *
      predict P (h t) (fun j => ∑ s ∈ range N, A t s j * b s j ^ 2) i := by
  let F := fun s t i => P i * density P ν (h t) i * (A t s i * b s i ^ 2)
  have swap : (∑ s ∈ range N, ∑ i, ∑ t ∈ range N, F s t i) =
      ∑ t ∈ range N, ∑ i, ∑ s ∈ range N, F s t i := by
    calc
      _ = ∑ i, ∑ s ∈ range N, ∑ t ∈ range N, F s t i := sum_comm
      _ = ∑ i, ∑ t ∈ range N, ∑ s ∈ range N, F s t i := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  calc
    _ = η * (∑ s ∈ range N, ∑ i, P i * b s i ^ 2) +
        ∑ s ∈ range N, ∑ i, ∑ t ∈ range N, F s t i := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
      rw [add_mul, mul_add, sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun t _ => ?_)
      unfold F
      ring
    _ = _ := by
      rw [swap]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [← backward_pair P ν (h t) (fun j => ∑ s ∈ range N, A t s j * b s j ^ 2)]
      refine sum_congr rfl fun i _ => ?_
      simp only [F, Finset.mul_sum]

/-- Integrated drift bound. All A-tests are known *at s*, and every prediction
    averages the entire future test under the raw mass on the atom at t.
    No assumption is made on the predictability of G or of the labels tag. -/
theorem prefix_reversal (hη : 0 < η) (hP : ∀ i, 0 ≤ P i) (hν : ∀ i, 0 ≤ ν i)
    (hK : 0 ≤ K) (hdom : ∀ i, ν i ≤ K * P i) (N : ℕ) (h : ℕ → Ω → κ)
    (A : ℕ → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (G : Finset Ω) (tag : Ω → ℕ → γ)
    (href : ∀ s < N, ∀ t ≤ s, Known (h s) (h t))
    (hA : ∀ t < N, ∀ s < N, Known (h s) (A t s))
    (hb : ∀ s < N, Known (h s) (b s))
    (hA0 : ∀ t < N, ∀ s < N, ∀ i, 0 ≤ A t s i)
    (hcausal : ∀ t < N, ∀ s < t, ∀ i, A t s i = 0)
    (hcover : ∀ i ∈ G, ∀ s < N, ∀ t ≤ s, tag i t = tag i s → 1 ≤ A t s i) :
    ∑ i ∈ G, ν i * (∑ s ∈ range N, b s i) ^ 2 ≤
      ((Fintype.card γ : ℝ) * (log (η + (N : ℝ) * K) - log η)) *
        (η * (∑ s ∈ range N, ∑ i, P i * b s i ^ 2) +
         ∑ t ∈ range N, ∑ i, ν i *
            predict P (h t) (fun j => ∑ s ∈ range N, A t s j * b s j ^ 2) i) := by
  let D := fun t i => density P ν (h t) i
  let S := fun s i => η + ∑ t ∈ range N, D t i * A t s i
  let B := fun s i => S s i * b s i ^ 2
  let V := fun s i => B s i / D s i
  let M := (Fintype.card γ : ℝ) * (log (η + (N : ℝ) * K) - log η)
  have hM : 0 ≤ M := by
    have hle : η ≤ η + (N : ℝ) * K := le_add_of_nonneg_right (by positivity)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (log_le_log hη hle))
  have hD (t : ℕ) (i : Ω) : 0 ≤ D t i ∧ D t i ≤ K :=
    density_bounds hP hν hK hdom (h t) i
  have hpos (s : ℕ) (hs : s < N) (i : Ω) : 0 < S s i := by
    refine add_pos_of_pos_of_nonneg hη (sum_nonneg fun t ht => ?_)
    exact mul_nonneg (hD t i).1 (hA0 t (mem_range.mp ht) s hs i)
  have hB0 (s : ℕ) (hs : s < N) (i : Ω) : 0 ≤ B s i :=
    mul_nonneg (hpos s hs i).le (sq_nonneg _)
  have hB (s : ℕ) (hs : s < N) : Known (h s) (B s) := by
    intro i j hij
    unfold B S
    rw [hb s hs i j hij]
    refine congrArg (fun z => (η + z) * b s j ^ 2) (sum_congr rfl fun t ht => ?_)
    have ht' := mem_range.mp ht
    by_cases hts : t ≤ s
    · have he := href s hs t hts i j hij
      simp only [D, density, shifted, he, hA t ht' s hs i j hij]
    · rw [hcausal t ht' s (lt_of_not_ge hts) i, hcausal t ht' s (lt_of_not_ge hts) j,
        mul_zero, mul_zero]
  have hload (i : Ω) (hi : i ∈ G) (s : ℕ) (hs : s < N) :
      η + (∑ t ∈ range (s + 1), if tag i t = tag i s then D t i else 0) ≤ S s i := by
    unfold S
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ t ∈ range (s + 1), D t i * A t s i := by
        refine sum_le_sum fun t ht => ?_
        have hts : t ≤ s := Nat.le_of_lt_succ (mem_range.mp ht)
        by_cases he : tag i t = tag i s
        · rw [if_pos he]
          exact le_mul_of_one_le_right (hD t i).1 (hcover i hi s hs t hts he)
        · rw [if_neg he]
          exact mul_nonneg (hD t i).1 (hA0 t (lt_of_le_of_lt hts hs) s hs i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (show s + 1 ≤ N from hs))
        fun t ht _ => mul_nonneg (hD t i).1 (hA0 t (mem_range.mp ht) s hs i)
  have hsq (i : Ω) (hi : i ∈ G) :
      ν i * (∑ s ∈ range N, b s i) ^ 2 ≤ ν i * (M * ∑ s ∈ range N, V s i) := by
    rcases (hν i).eq_or_lt with hz | hp
    · simp [← hz]
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      exact grouped_square hη hK (tag i) (fun t => D t i) (fun s => S s i) (fun s => b s i)
        (fun t _ => density_pos hP hν hdom (h t) i hp)
        (fun t _ => (hD t i).2) (fun s hs => hpos s hs i) (hload i hi)
  calc
    _ ≤ ∑ i ∈ G, ν i * (M * ∑ s ∈ range N, V s i) := sum_le_sum hsq
    _ ≤ ∑ i, ν i * (M * ∑ s ∈ range N, V s i) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ G) fun i _ _ => ?_
      exact mul_nonneg (hν i) (mul_nonneg hM (sum_nonneg fun s hs =>
        div_nonneg (hB0 s (mem_range.mp hs) i) (hD s i).1))
    _ = M * ∑ s ∈ range N, ∑ i, ν i * V s i := by
      rw [sum_comm (s := range N) (t := univ), Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      ring
    _ ≤ M * ∑ s ∈ range N, ∑ i, P i * B s i := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => ?_) hM
      exact cancel_density hP hν hK hdom (h s) (B s)
        (hB s (mem_range.mp hs)) (hB0 s (mem_range.mp hs))
    _ = _ := congrArg (M * ·) (expand_pairs η P ν N h A b)

end CriticalCounting.PrefixDensity.Reversal
