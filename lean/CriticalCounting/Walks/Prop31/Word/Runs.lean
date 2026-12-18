import CriticalCounting.Walks.Prop31.Word.Defs
import CriticalCounting.Walks.Prop31.Predict.All

/-!
# Walks Prop 3.1, lane L13: runs of ordinary departures, deterministic part of B4.2.11

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 777–783, 810–812):

> Subtract `κ(d_t − d_{t j_t})` with `κ = (3−d)/4`. These corrections telescope since
> `d_{t j_t} = d_{t+1}` when the word continues. [...] For the actual word, charge other exceptional
> departures by `O(M_t)` and resume with the updated prior. [...] The two telescope endpoints cost
> `O(M_t)` at the corresponding first and last steps. Sum over the polynomially many runs by
> Cauchy–Schwarz.

Blueprint B4.2.5 (consequences), B4.2.8 ("a run is a maximal block of consecutive ordinary
departures"), B4.2.11 (proof). This file is the purely deterministic part, for one word: the
departures `t < ℓ` are split into exceptional departures and maximal runs of ordinary ones (each
run starts at a deterministic time `k₀ ∈ starts` and ends at `runEnd k₀`, the first exceptional
time `≥ k₀` or `ℓ`); on each run the departure terms are rewritten with the slot correction
(L11's `slot_telescope`) as slot means + centred terms + two telescope endpoints; then
Cauchy–Schwarz over the pieces.

## Main statements

* `runEnd`, `starts`, `ord_eq_biUnion`, `runs_disjoint`, `sum_split_runs` (partition of `[0, ℓ)`).
* `card_starts_le` (`#starts ≤ #exceptional + 1`).
* `word_det_bound`: if `‖mean_t‖ ≤ c_m β_t` at ordinary `t`, `‖d_t‖, ‖d_{t,i}‖ ≤ C μ_t`, the run
  sums satisfy the prediction bound `(Σ_run β)² ≤ A_p Σ_run μ^{2−r} Q_{k₀} + B_p` and the crossing
  bound `‖Σ_run ξ‖² ≤ A_c(Σ_run μ² + η)`, `μ_t^{2−r} Q_{k₀,t} ≤ R_t` on the runs, every departure from
  `T_b` on is exceptional with zero term (after the first (b)-time), and there are at most `N`
  exceptional departures before `T_b`, then
  `‖Σ_{t<ℓ} (d_t + Σ_{i<j_t} d_{t,i})‖² ≤ 6(N+1)[c_m² A_p Σ_{t ord} R_t + K Σ_t μ_t² + (N+1)(c_m² B_p + A_c η)]`,
  `K = (1+d)²C² + A_c + 4κ²C²`.

## Deviations
The bound is stated for any real normed space and any data; the probabilistic inputs (prediction,
crossing) enter as hypotheses on each run, discharged in `WordProb.lean` from L11's `predict_union`
and `crossing_union`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting.Walks.Prop31.Predict

/-! ### Runs -/

section Runs

variable (ℓ : ℕ) (o : ℕ → Prop) [DecidablePred o]

/-- The end of the run started at `k₀`: the first exceptional time `≥ k₀`, or `ℓ`. -/
def runEnd (k₀ : ℕ) : ℕ := hitTime ℓ (fun t => k₀ ≤ t ∧ ¬ o t)

/-- Run starts: ordinary departures whose predecessor is exceptional (or `t = 0`). -/
def starts : Finset ℕ := (range ℓ).filter fun k => o k ∧ (k = 0 ∨ ¬ o (k - 1))

variable {ℓ o}

lemma runEnd_le (k₀ : ℕ) : runEnd ℓ o k₀ ≤ ℓ := hitTime_le _ _

lemma ord_of_mem_run {k₀ t : ℕ} (h1 : k₀ ≤ t) (h2 : t < runEnd ℓ o k₀) : o t := by
  by_contra h
  exact not_of_lt_hitTime h2 ⟨h1, h⟩

lemma lt_runEnd {k₀ t : ℕ} (ht : t < ℓ) (hall : ∀ t', k₀ ≤ t' → t' ≤ t → o t') :
    t < runEnd ℓ o k₀ := by
  by_contra h
  push Not at h
  have hlt : runEnd ℓ o k₀ < ℓ := lt_of_le_of_lt h ht
  have hs := hitTime_spec hlt
  exact hs.2 (hall _ hs.1 h)

lemma lt_runEnd_self {k₀ : ℕ} (hk : k₀ ∈ starts ℓ o) : k₀ < runEnd ℓ o k₀ := by
  simp only [starts, mem_filter, mem_range] at hk
  exact lt_runEnd hk.1 fun t' h1 h2 => by rw [show t' = k₀ by omega]; exact hk.2.1

lemma ord_eq_biUnion :
    (range ℓ).filter o = (starts ℓ o).biUnion (fun k₀ => Ico k₀ (runEnd ℓ o k₀)) := by
  ext t
  simp only [mem_filter, mem_range, mem_biUnion, mem_Ico]
  constructor
  · rintro ⟨ht, hot⟩
    have hex : ∃ m, m ≤ t ∧ ∀ t', m ≤ t' → t' ≤ t → o t' :=
      ⟨t, le_rfl, fun t' h1 h2 => by rwa [show t' = t by omega]⟩
    classical
    let k₀ := Nat.find hex
    have hk := Nat.find_spec hex
    refine ⟨k₀, ?_, hk.1, lt_runEnd ht hk.2⟩
    simp only [starts, mem_filter, mem_range]
    refine ⟨by have := hk.1; omega, hk.2 k₀ le_rfl hk.1, ?_⟩
    by_cases h0 : k₀ = 0
    · exact Or.inl h0
    · right
      intro hprev
      have hm : (k₀ - 1) ≤ t ∧ ∀ t', k₀ - 1 ≤ t' → t' ≤ t → o t' := by
        refine ⟨by have := hk.1; omega, fun t' h1 h2 => ?_⟩
        rcases Nat.lt_or_ge t' k₀ with h | h
        · rwa [show t' = k₀ - 1 by omega]
        · exact hk.2 t' h h2
      have := Nat.find_min' hex hm
      omega
  · rintro ⟨k₀, _, h1, h2⟩
    exact ⟨lt_of_lt_of_le h2 (runEnd_le k₀), ord_of_mem_run h1 h2⟩

lemma runs_disjoint :
    (↑(starts ℓ o) : Set ℕ).PairwiseDisjoint (fun k₀ => Ico k₀ (runEnd ℓ o k₀)) := by
  intro a ha b hb hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t hta htb
  simp only [mem_Ico] at hta htb
  simp only [coe_filter, starts, mem_range, Set.mem_ofPred_eq] at ha hb
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · -- a < b ≤ t < runEnd a: then `b - 1` is in the run of `a`
    rcases hb.2.2 with hb0 | hb1
    · omega
    · exact hb1 (ord_of_mem_run (ℓ := ℓ) (k₀ := a) (by omega) (by omega))
  · rcases ha.2.2 with ha0 | ha1
    · omega
    · exact ha1 (ord_of_mem_run (ℓ := ℓ) (k₀ := b) (by omega) (by omega))

/-- Partition of `[0, ℓ)` into exceptional departures and runs. -/
lemma sum_split_runs {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ range ℓ, f t = ∑ t ∈ (range ℓ).filter (fun t => ¬ o t), f t +
      ∑ k₀ ∈ starts ℓ o, ∑ t ∈ Ico k₀ (runEnd ℓ o k₀), f t := by
  rw [← sum_filter_not_add_sum_filter (range ℓ) o, ord_eq_biUnion (o := o), sum_biUnion runs_disjoint]

lemma sum_runs_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ k₀ ∈ starts ℓ o, ∑ t ∈ Ico k₀ (runEnd ℓ o k₀), g t = ∑ t ∈ (range ℓ).filter o, g t := by
  rw [ord_eq_biUnion (o := o), sum_biUnion runs_disjoint]

lemma card_starts_le : (starts ℓ o).card ≤ ((range ℓ).filter (fun t => ¬ o t)).card + 1 := by
  have hsub : (starts ℓ o).erase 0 ⊆ ((range ℓ).filter (fun t => ¬ o t)).image (· + 1) := by
    intro k hk
    simp only [mem_erase, starts, mem_filter, mem_range] at hk
    simp only [mem_image, mem_filter, mem_range]
    refine ⟨k - 1, ⟨by omega, ?_⟩, by omega⟩
    rcases hk.2.2.2 with h | h
    · omega
    · exact h
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (range ℓ).filter (fun t => ¬ o t)) (f := (· + 1))
  have h3 := pred_card_le_card_erase (s := starts ℓ o) (a := 0)
  omega

/-- Variant: if every departure from `Tb` on is exceptional, then
`#starts ≤ #{exceptional departures before Tb} + 1`. -/
lemma card_starts_le' {Tb : ℕ} (hTb : ∀ t, Tb ≤ t → t < ℓ → ¬ o t) :
    (starts ℓ o).card ≤ ((range ℓ).filter (fun t => ¬ o t ∧ t < Tb)).card + 1 := by
  have hsub : (starts ℓ o).erase 0 ⊆ ((range ℓ).filter (fun t => ¬ o t ∧ t < Tb)).image (· + 1) := by
    intro k hk
    simp only [mem_erase, starts, mem_filter, mem_range] at hk
    simp only [mem_image, mem_filter, mem_range]
    have hkTb : k < Tb := by
      by_contra h
      exact hTb k (by omega) hk.2.1 hk.2.2.1
    refine ⟨k - 1, ⟨by omega, ?_, by omega⟩, by omega⟩
    rcases hk.2.2.2 with h | h
    · omega
    · exact h
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (range ℓ).filter (fun t => ¬ o t ∧ t < Tb)) (f := (· + 1))
  have h3 := pred_card_le_card_erase (s := starts ℓ o) (a := 0)
  omega

end Runs

/-! ### The deterministic bound for one word -/

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The departure term `d_t + Σ_{i<j_t} d_{t,i}`. -/
def depV (Dv : ℕ → E) (ev : ℕ → Fin d → E) (j : ℕ → Fin d) (t : ℕ) : E :=
  Dv t + ∑ i ∈ Iio (j t), ev t i

/-- The slot mean `E_j s_t(j)`. -/
def meanV (Dv : ℕ → E) (ev : ℕ → Fin d → E) (t : ℕ) : E :=
  ((d : ℝ)⁻¹) • ∑ j' : Fin d, slotCorr d (Dv t) (ev t) j'

/-- The centred corrected summand `s_t(j_t) − E_j s_t(j)` (a martingale difference). -/
def xiV (Dv : ℕ → E) (ev : ℕ → Fin d → E) (j : ℕ → Fin d) (t : ℕ) : E :=
  slotCorr d (Dv t) (ev t) (j t) - meanV Dv ev t

lemma Ico_eq_Icc {a b : ℕ} (h : a < b) : Ico a b = Icc a (b - 1) := by
  ext t; simp only [mem_Ico, mem_Icc]; omega

/-- One run: `Σ_run (d_t + Σ_{i<j_t} d_{t,i}) = Σ_run mean_t + Σ_run ξ_t + κ(d_{k₀} − d_{e−1, j_{e−1}})`. -/
lemma run_identity (Dv : ℕ → E) (ev : ℕ → Fin d → E) (j : ℕ → Fin d) {k₀ e : ℕ} (hke : k₀ < e)
    (hchain : ∀ t, k₀ ≤ t → t + 1 < e → ev t (j t) = Dv (t + 1)) :
    ∑ t ∈ Ico k₀ e, depV Dv ev j t = ∑ t ∈ Ico k₀ e, meanV Dv ev t +
      ∑ t ∈ Ico k₀ e, xiV Dv ev j t + kappa d • (Dv k₀ - ev (e - 1) (j (e - 1))) := by
  rw [Ico_eq_Icc hke]
  have := slot_telescope (d := d) Dv ev j (t₀ := k₀) (t₁ := e - 1) (by omega)
    (fun t h1 h2 => hchain t h1 (by omega))
  simp only [depV]
  rw [this, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp [xiV]

variable (ℓ : ℕ) (o : ℕ → Prop) [DecidablePred o]

/-- **B4.2.11, deterministic part.** See the module docstring. -/
theorem word_det_bound (hd : 0 < d) (Dv : ℕ → E) (ev : ℕ → Fin d → E) (j : ℕ → Fin d)
    (β μ : ℕ → ℝ) (Qs : ℕ → ℕ → ℝ) (R : ℕ → ℝ) {r cm C Ap Bp Ac η : ℝ} {N : ℕ}
    (htele : ∀ t, t + 1 < ℓ → ev t (j t) = Dv (t + 1))
    (hμ : ∀ t, 0 ≤ μ t) (hC : 0 ≤ C)
    (hAc : 0 ≤ Ac) (hη : 0 ≤ η) (hBp : 0 ≤ Bp)
    (hmean : ∀ t, t < ℓ → o t → ‖meanV Dv ev t‖ ≤ cm * β t)
    (hD : ∀ t, t < ℓ → ‖Dv t‖ ≤ C * μ t) (he : ∀ t i, t < ℓ → ‖ev t i‖ ≤ C * μ t)
    (hpred : ∀ k₀ ∈ starts ℓ o, (∑ t ∈ Ico k₀ (runEnd ℓ o k₀), β t) ^ 2 ≤
      Ap * ∑ t ∈ Ico k₀ (runEnd ℓ o k₀), μ t ^ (2 - r) * Qs k₀ t + Bp)
    (hR : ∀ k₀ ∈ starts ℓ o, ∀ t ∈ Ico k₀ (runEnd ℓ o k₀), μ t ^ (2 - r) * Qs k₀ t ≤ R t)
    (hcross : ∀ k₀ ∈ starts ℓ o, ‖∑ t ∈ Ico k₀ (runEnd ℓ o k₀), xiV Dv ev j t‖ ^ 2 ≤
      Ac * (∑ t ∈ Ico k₀ (runEnd ℓ o k₀), μ t ^ 2 + η))
    (Tb : ℕ) (hTb : ∀ t, Tb ≤ t → t < ℓ → ¬ o t ∧ depV Dv ev j t = 0)
    (hN : ((range ℓ).filter (fun t => ¬ o t ∧ t < Tb)).card ≤ N) (hAp : 0 ≤ Ap) :
    ‖∑ t ∈ range ℓ, depV Dv ev j t‖ ^ 2 ≤ 6 * (N + 1) *
      (cm ^ 2 * Ap * ∑ t ∈ (range ℓ).filter o, R t +
        ((1 + d) ^ 2 * C ^ 2 + Ac + 4 * kappa d ^ 2 * C ^ 2) * ∑ t ∈ range ℓ, μ t ^ 2 +
        (N + 1) * (cm ^ 2 * Bp + Ac * η)) := by
  classical
  have hcs := card_starts_le' (ℓ := ℓ) (o := o) (Tb := Tb) fun t h1 h2 => (hTb t h1 h2).1
  have hExx : ∑ t ∈ (range ℓ).filter (fun t => ¬ o t), depV Dv ev j t =
      ∑ t ∈ (range ℓ).filter (fun t => ¬ o t ∧ t < Tb), depV Dv ev j t := by
    symm
    refine sum_subset (fun t ht => ?_) (fun t ht hnt => ?_)
    · simp only [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
    · simp only [mem_filter, mem_range, not_and, not_lt] at ht hnt
      exact (hTb t (hnt ht.1 ht.2) ht.1).2
  set St := starts ℓ o
  set Ex := (range ℓ).filter (fun t => ¬ o t ∧ t < Tb)
  set Or' := (range ℓ).filter o
  set A : ℕ → E := fun k => ∑ t ∈ Ico k (runEnd ℓ o k), meanV Dv ev t
  set B : ℕ → E := fun k => ∑ t ∈ Ico k (runEnd ℓ o k), xiV Dv ev j t
  set Cc : ℕ → E := fun k => kappa d • (Dv k - ev (runEnd ℓ o k - 1) (j (runEnd ℓ o k - 1)))
  have hSt : (St.card : ℝ) ≤ N + 1 := by
    exact_mod_cast (show St.card ≤ N + 1 by omega)
  have hExN : (Ex.card : ℝ) ≤ N := by exact_mod_cast hN
  have hκ : 0 ≤ kappa d ^ 2 := sq_nonneg _
  -- Step 1: the decomposition
  have hdec : ∑ t ∈ range ℓ, depV Dv ev j t =
      ∑ t ∈ Ex, depV Dv ev j t + ∑ k ∈ St, (A k + B k + Cc k) := by
    rw [sum_split_runs (o := o), hExx]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hke := lt_runEnd_self hk
    exact run_identity Dv ev j hke fun t h1 h2 => htele t (by have := runEnd_le (ℓ := ℓ) (o := o) k; omega)
  -- Step 2: Cauchy–Schwarz over the pieces
  have hrange : ∀ k ∈ St, ∀ t ∈ Ico k (runEnd ℓ o k), t < ℓ := fun k _ t ht =>
    lt_of_lt_of_le (mem_Ico.1 ht).2 (runEnd_le k)
  set a := ∑ t ∈ Ex, ‖depV Dv ev j t‖
  set b := ∑ k ∈ St, (‖A k‖ + ‖B k‖ + ‖Cc k‖)
  have hnorm : ‖∑ t ∈ range ℓ, depV Dv ev j t‖ ≤ a + b := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ((norm_sum_le _ _).trans ?_))
    exact sum_le_sum fun k _ => (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have ha0 : 0 ≤ a := sum_nonneg fun _ _ => norm_nonneg _
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => by positivity
  have ha2 : a ^ 2 ≤ N * ∑ t ∈ Ex, ‖depV Dv ev j t‖ ^ 2 :=
    (sq_sum_le_card_mul_sum_sq).trans
      (mul_le_mul_of_nonneg_right hExN (sum_nonneg fun _ _ => sq_nonneg _))
  have hb2 : b ^ 2 ≤ (N + 1) * ∑ k ∈ St, 3 * (‖A k‖ ^ 2 + ‖B k‖ ^ 2 + ‖Cc k‖ ^ 2) := by
    refine (sq_sum_le_card_mul_sum_sq).trans
      (mul_le_mul hSt (sum_le_sum fun k _ => ?_) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    nlinarith [sq_nonneg (‖A k‖ - ‖B k‖), sq_nonneg (‖B k‖ - ‖Cc k‖), sq_nonneg (‖A k‖ - ‖Cc k‖)]
  -- Step 3: per-piece bounds
  have hdepV : ∀ t, t < ℓ → ‖depV Dv ev j t‖ ^ 2 ≤ (1 + d) ^ 2 * C ^ 2 * μ t ^ 2 := by
    intro t ht
    have h1 : ‖depV Dv ev j t‖ ≤ (1 + d) * C * μ t := by
      unfold depV
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖∑ i ∈ Iio (j t), ev t i‖ ≤ d * (C * μ t) := by
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _).trans ?_
        refine (sum_le_sum fun i _ => he t i ht).trans ?_
        simp
      nlinarith [hD t ht]
    have h0 : 0 ≤ (1 + d) * C * μ t := by have := hμ t; positivity
    calc ‖depV Dv ev j t‖ ^ 2 ≤ ((1 + d) * C * μ t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + d) ^ 2 * C ^ 2 * μ t ^ 2 := by ring
  have hA : ∀ k ∈ St, ‖A k‖ ^ 2 ≤
      cm ^ 2 * (Ap * ∑ t ∈ Ico k (runEnd ℓ o k), R t + Bp) := by
    intro k hk
    have h1 : ‖A k‖ ≤ cm * ∑ t ∈ Ico k (runEnd ℓ o k), β t := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun t ht => hmean t (hrange k hk t ht)
        (ord_of_mem_run (mem_Ico.1 ht).1 (mem_Ico.1 ht).2)
    have h2 : ‖A k‖ ^ 2 ≤ cm ^ 2 * (∑ t ∈ Ico k (runEnd ℓ o k), β t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans (mul_le_mul_of_nonneg_left ((hpred k hk).trans ?_) (sq_nonneg _))
    gcongr with t ht
    exact hR k hk t ht
  have hrunμ : ∀ k ∈ St, ∀ t ∈ Ico k (runEnd ℓ o k),
      μ t ^ 2 ≤ ∑ t' ∈ Ico k (runEnd ℓ o k), μ t' ^ 2 := fun k _ t ht =>
    single_le_sum (f := fun t => μ t ^ 2) (fun _ _ => sq_nonneg _) ht
  have hCc : ∀ k ∈ St, ‖Cc k‖ ^ 2 ≤ 4 * kappa d ^ 2 * C ^ 2 *
      ∑ t ∈ Ico k (runEnd ℓ o k), μ t ^ 2 := by
    intro k hk
    have hke := lt_runEnd_self hk
    have hk1 : k ∈ Ico k (runEnd ℓ o k) := mem_Ico.2 ⟨le_rfl, hke⟩
    have hk2 : runEnd ℓ o k - 1 ∈ Ico k (runEnd ℓ o k) := mem_Ico.2 ⟨by omega, by omega⟩
    have hn : ‖Dv k - ev (runEnd ℓ o k - 1) (j (runEnd ℓ o k - 1))‖ ≤
        C * μ k + C * μ (runEnd ℓ o k - 1) :=
      (norm_sub_le _ _).trans (add_le_add (hD k (hrange k hk k hk1))
        (he _ _ (hrange k hk _ hk2)))
    have hC0 : 0 ≤ C * μ k + C * μ (runEnd ℓ o k - 1) := by
      have := hμ k; have := hμ (runEnd ℓ o k - 1); positivity
    have h1 : ‖Cc k‖ ^ 2 ≤ kappa d ^ 2 * (C * μ k + C * μ (runEnd ℓ o k - 1)) ^ 2 := by
      simp only [Cc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hκ
    have h3 := hrunμ k hk k hk1
    have h4 := hrunμ k hk _ hk2
    have h5 : (C * μ k + C * μ (runEnd ℓ o k - 1)) ^ 2 ≤
        2 * C ^ 2 * (μ k ^ 2 + μ (runEnd ℓ o k - 1) ^ 2) := by
      nlinarith [sq_nonneg (μ k - μ (runEnd ℓ o k - 1))]
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg _
    calc ‖Cc k‖ ^ 2 ≤ kappa d ^ 2 * (2 * C ^ 2 * (μ k ^ 2 + μ (runEnd ℓ o k - 1) ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h5 hκ)
      _ ≤ kappa d ^ 2 * (2 * C ^ 2 * (2 * ∑ t ∈ Ico k (runEnd ℓ o k), μ t ^ 2)) := by
          gcongr; linarith
      _ = 4 * kappa d ^ 2 * C ^ 2 * ∑ t ∈ Ico k (runEnd ℓ o k), μ t ^ 2 := by ring
  -- Step 4: summing the pieces
  have hμsum : ∀ T ⊆ range ℓ, ∑ t ∈ T, μ t ^ 2 ≤ ∑ t ∈ range ℓ, μ t ^ 2 := fun T hT =>
    sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _
  have hOr : Or' ⊆ range ℓ := filter_subset _ _
  have hEx : Ex ⊆ range ℓ := filter_subset _ _
  have hSA : ∑ k ∈ St, ‖A k‖ ^ 2 ≤ cm ^ 2 * Ap * ∑ t ∈ Or', R t +
      (N + 1) * (cm ^ 2 * Bp) := by
    refine (sum_le_sum hA).trans ?_
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [sum_runs_eq (ℓ := ℓ) (o := o)]
    have : (St.card : ℝ) * (cm ^ 2 * Bp) ≤ (N + 1) * (cm ^ 2 * Bp) :=
      mul_le_mul_of_nonneg_right hSt (by positivity)
    nlinarith [this]
  have hSB : ∑ k ∈ St, ‖B k‖ ^ 2 ≤ Ac * ∑ t ∈ range ℓ, μ t ^ 2 + (N + 1) * (Ac * η) := by
    refine (sum_le_sum hcross).trans ?_
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h1 : ∑ k ∈ St, ∑ t ∈ Ico k (runEnd ℓ o k), μ t ^ 2 ≤ ∑ t ∈ range ℓ, μ t ^ 2 := by
      rw [sum_runs_eq (ℓ := ℓ) (o := o)]; exact hμsum _ hOr
    have h2 : (St.card : ℝ) * (Ac * η) ≤ (N + 1) * (Ac * η) :=
      mul_le_mul_of_nonneg_right hSt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hAc]
  have hSC : ∑ k ∈ St, ‖Cc k‖ ^ 2 ≤ 4 * kappa d ^ 2 * C ^ 2 * ∑ t ∈ range ℓ, μ t ^ 2 := by
    refine (sum_le_sum hCc).trans ?_
    rw [← mul_sum, sum_runs_eq (ℓ := ℓ) (o := o)]
    exact mul_le_mul_of_nonneg_left (hμsum _ hOr) (by positivity)
  have hSE : ∑ t ∈ Ex, ‖depV Dv ev j t‖ ^ 2 ≤ (1 + d) ^ 2 * C ^ 2 * ∑ t ∈ range ℓ, μ t ^ 2 := by
    refine (sum_le_sum fun t ht => hdepV t (mem_range.1 (hEx ht))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hμsum _ hEx) (by positivity)
  have hμ0 : 0 ≤ ∑ t ∈ range ℓ, μ t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ ∑ t ∈ Ex, ‖depV Dv ev j t‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖∑ t ∈ range ℓ, depV Dv ev j t‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    _ ≤ 2 * (N * ∑ t ∈ Ex, ‖depV Dv ev j t‖ ^ 2) +
        2 * ((N + 1) * ∑ k ∈ St, 3 * (‖A k‖ ^ 2 + ‖B k‖ ^ 2 + ‖Cc k‖ ^ 2)) := by
        gcongr
    _ ≤ 6 * (N + 1) * (∑ t ∈ Ex, ‖depV Dv ev j t‖ ^ 2 +
        (∑ k ∈ St, ‖A k‖ ^ 2 + ∑ k ∈ St, ‖B k‖ ^ 2 + ∑ k ∈ St, ‖Cc k‖ ^ 2)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
        nlinarith [mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ N + 1 by linarith) hE0]
    _ ≤ 6 * (N + 1) * ((1 + d) ^ 2 * C ^ 2 * ∑ t ∈ range ℓ, μ t ^ 2 +
        ((cm ^ 2 * Ap * ∑ t ∈ Or', R t + (N + 1) * (cm ^ 2 * Bp)) +
          (Ac * ∑ t ∈ range ℓ, μ t ^ 2 + (N + 1) * (Ac * η)) +
          4 * kappa d ^ 2 * C ^ 2 * ∑ t ∈ range ℓ, μ t ^ 2)) := by
        gcongr
    _ = _ := by ring


end Bound

end CriticalCounting.Walks.Prop31.Word
