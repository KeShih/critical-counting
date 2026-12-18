import CriticalCounting.Walks.Prop31.Predict.Filtration
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Predicted visits: the eligible-visit restart argument of (eq:predict) (walks paper §9.2)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, "The sum of the
conditional means"):

> At a visit let `n_t` predict the remaining number of visits to that bin including the current one.
> At the first visit with `n_t ≤ z` the conditional chance of `⌈2z⌉` further visits is at most `1/2`.
> Restart after that many at the next eligible visit. Thus except on the stated mass there are at
> most `CL⁴z` eligible visits, simultaneously over bins and dyadic `1 ≤ z ≤ 2H`. Of `N` visits at
> least half have `n_t ≥ N/(C'L⁴)`, also for small `N` since `n_t ≥ 1`.

Blueprint B4.2.9, steps (2)–(4).

## What is proved (one bin; any adapted family of visit events)

`vis t ω` is an adapted event ("`t` is a visit"), with `vis t ω → t < T`. Put
`N_t = #{visits in [t, T)}` (`vN`), `n_t = E[N_t | ℱ_t]` (`vn`), and call a visit `z`-eligible if
`n_t ≤ z` (`velig`).

* `velig_rem`: from every time `t`, the predicted number of remaining `z`-eligible visits is `≤ z`
  (test-function form). This replaces the explicit restarts: with it, Khasminskii's bound
  (`FinFilt.khas_tail`) gives `P(#eligible > 2kz) ≤ 2^{−k}` (`velig_tail`) — the same geometric tail
  as "conditional chance `≤ 1/2` per round".
* `count_of_good`: deterministically, if `#(2^j-eligible) ≤ 2k·2^j` for all `j ≤ log₂ T`, then
  `N² ≤ 16k Σ_t 1[visit t] n_t`.
* `visits_predict`: `P(N² > 16k Σ_t 1[visit t] n_t) ≤ (⌊log₂ T⌋ + 1) 2^{−k}`.

## Deviations

* `k` (an integer, `= L⁴` in the paper) is a free parameter; the exceptional probability is
  `(⌊log₂ T⌋ + 1)·2^{−k}` for one bin, the paper's "`CL⁴z` eligible visits" is `2kz`, and its `C'L⁴`
  is `8k`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Predict

namespace FinFilt

variable {Ω : Type*} [Fintype Ω] (F : FinFilt Ω) (T : ℕ) (vis : ℕ → Ω → Prop)

open Classical in
/-- `1[t is a visit]`. -/
def vind (t : ℕ) (ω : Ω) : ℝ := if vis t ω then 1 else 0

/-- `N_t`: the number of visits in `[t, T)`. -/
def vN (t : ℕ) (ω : Ω) : ℝ := rem (vind vis) T t ω

/-- `n_t = E[N_t | ℱ_t]`: the predicted remaining number of visits, including `t`. -/
def vn (t : ℕ) (ω : Ω) : ℝ := F.condE t (vN T vis t) ω

open Classical in
/-- `1[t is a z-eligible visit]` (`n_t ≤ z`). -/
def velig (z : ℝ) (t : ℕ) (ω : Ω) : ℝ := if vis t ω ∧ F.vn T vis t ω ≤ z then 1 else 0

variable {F T vis}

lemma vind_nonneg (t : ℕ) (ω : Ω) : 0 ≤ vind vis t ω := by
  unfold vind; split_ifs <;> norm_num

lemma vind_le_one (t : ℕ) (ω : Ω) : vind vis t ω ≤ 1 := by
  unfold vind; split_ifs <;> norm_num

lemma velig_nonneg (z : ℝ) (t : ℕ) (ω : Ω) : 0 ≤ F.velig T vis z t ω := by
  unfold velig; split_ifs <;> norm_num

lemma velig_le_vind (z : ℝ) (t : ℕ) (ω : Ω) : F.velig T vis z t ω ≤ vind vis t ω := by
  unfold velig vind
  by_cases h : vis t ω ∧ F.vn T vis t ω ≤ z
  · rw [if_pos h, if_pos h.1]
  · rw [if_neg h]; split_ifs <;> norm_num

lemma vN_nonneg (t : ℕ) (ω : Ω) : 0 ≤ vN T vis t ω := rem_nonneg vind_nonneg T t ω

/-- The visit events are adapted. -/
def Adapted (F : FinFilt Ω) (vis : ℕ → Ω → Prop) : Prop :=
  ∀ t ω ω', F.same t ω ω' → (vis t ω ↔ vis t ω')

lemma vind_meas (hvis : Adapted F vis) (t : ℕ) : F.Meas t (vind vis t) := by
  classical
  exact meas_ite (hvis t) (meas_const _ _) (meas_const _ _)

lemma velig_meas (hvis : Adapted F vis) (z : ℝ) (t : ℕ) : F.Meas t (F.velig T vis z t) := by
  classical
  refine meas_ite (fun ω ω' h => ?_) (meas_const _ _) (meas_const _ _)
  have hv : F.vn T vis t ω = F.vn T vis t ω' := condE_meas t _ ω ω' h
  rw [hvis t ω ω' h, hv]

/-- At a visit, `n_t ≥ 1`. -/
lemma one_le_vn (hvis : Adapted F vis) (hT : ∀ t ω, vis t ω → t < T) {t : ℕ} {ω : Ω}
    (h : vis t ω) : 1 ≤ F.vn T vis t ω := by
  refine le_condE_of_fiber fun ω' h' => ?_
  have hv : vis t ω' := (hvis t ω ω' h').1 h
  unfold vN rem
  rw [sum_eq_sum_Ico_succ_bot (hT t ω' hv)]
  have : vind vis t ω' = 1 := by unfold vind; rw [if_pos hv]
  rw [this]
  have h0 := rem_nonneg (c := vind vis) vind_nonneg T (t + 1) ω'
  unfold rem at h0
  linarith

/-- **From every time the predicted number of remaining `z`-eligible visits is at most `z`.** -/
theorem velig_rem (hvis : Adapted F vis) {z : ℝ} (hz : 0 ≤ z) :
    ∀ t (g : Ω → ℝ), (∀ ω, 0 ≤ g ω) → F.Meas t g →
      F.E (fun ω => g ω * rem (F.velig T vis z) T t ω) ≤ z * F.E g := by
  suffices h : ∀ m t, T - t = m → ∀ (g : Ω → ℝ), (∀ ω, 0 ≤ g ω) → F.Meas t g →
      F.E (fun ω => g ω * rem (F.velig T vis z) T t ω) ≤ z * F.E g from
    fun t => h _ t rfl
  intro m
  induction m with
  | zero =>
    intro t ht g hg _
    have : T ≤ t := by omega
    simp only [rem, Ico_eq_empty_of_le this, sum_empty, mul_zero]
    rw [show F.E (fun _ => (0 : ℝ)) = 0 by simp [E]]
    exact mul_nonneg hz (E_nonneg hg)
  | succ m ih =>
    intro t ht g hg hgm
    have htT : t < T := by omega
    set c := F.velig T vis z t
    have hc0 : ∀ ω, 0 ≤ c ω := velig_nonneg z t
    have hc1 : ∀ ω, c ω ≤ 1 := fun ω => (velig_le_vind z t ω).trans (vind_le_one t ω)
    have hcm : F.Meas t c := velig_meas hvis z t
    -- pointwise: remaining eligible ≤ c·N_t + (1 − c)·(remaining eligible from t+1)
    have hpt : ∀ ω, rem (F.velig T vis z) T t ω ≤
        c ω * vN T vis t ω + (1 - c ω) * rem (F.velig T vis z) T (t + 1) ω := by
      intro ω
      have hr : rem (F.velig T vis z) T t ω = c ω + rem (F.velig T vis z) T (t + 1) ω :=
        sum_eq_sum_Ico_succ_bot htT _
      have hN : vN T vis t ω = vind vis t ω + vN T vis (t + 1) ω :=
        sum_eq_sum_Ico_succ_bot htT _
      have hle : rem (F.velig T vis z) T (t + 1) ω ≤ vN T vis (t + 1) ω :=
        sum_le_sum fun t' _ => velig_le_vind z t' ω
      by_cases hc : c ω = 0
      · rw [hr, hc]; ring_nf; exact le_rfl
      · have hc' : c ω = 1 := by
          simp only [c, velig] at hc ⊢; split_ifs at hc ⊢ <;> simp_all
        have hv : vind vis t ω = 1 := le_antisymm (vind_le_one t ω) (hc' ▸ velig_le_vind z t ω)
        rw [hr, hN, hc', hv]; linarith
    calc F.E (fun ω => g ω * rem (F.velig T vis z) T t ω)
        ≤ F.E (fun ω => (g ω * c ω) * vN T vis t ω) +
            F.E (fun ω => (g ω * (1 - c ω)) * rem (F.velig T vis z) T (t + 1) ω) := by
          rw [← E_add]
          refine E_mono fun ω => ?_
          have := mul_le_mul_of_nonneg_left (hpt ω) (hg ω)
          linarith
      _ = F.E (fun ω => (g ω * c ω) * F.vn T vis t ω) +
            F.E (fun ω => (g ω * (1 - c ω)) * rem (F.velig T vis z) T (t + 1) ω) := by
          congr 1
          exact (E_mul_condE (hgm.mul hcm) (vN T vis t)).symm
      _ ≤ F.E (fun ω => z * (g ω * c ω)) + z * F.E (fun ω => g ω * (1 - c ω)) := by
          refine add_le_add (E_mono fun ω => ?_) (ih (t + 1) (by omega) _
            (fun ω => mul_nonneg (hg ω) (by linarith [hc1 ω]))
            ((hgm.mul (hcm.comp (fun x => 1 - x))).mono (Nat.le_succ t)))
          by_cases hc : c ω = 0
          · rw [hc]; simp
          · have hle : F.vn T vis t ω ≤ z := by
              simp only [c, velig] at hc; split_ifs at hc with h
              · exact h.2
              · exact absurd rfl hc
            rw [mul_comm z]
            exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hg ω) (hc0 ω))
      _ = z * F.E g := by
          rw [E_const_mul, ← mul_add, ← E_add]
          congr 2; funext ω; ring

/-- `P(#{z-eligible visits} > 2kz) ≤ 2^{−k}`. -/
theorem velig_tail (hvis : Adapted F vis) {z : ℝ} (hz : 0 < z) {k : ℕ} (hk : 1 ≤ k) :
    F.prob (fun ω => 2 * k * z < rem (F.velig T vis z) T 0 ω) ≤ (1 / 2 : ℝ) ^ k :=
  khas_tail (velig_nonneg z) (velig_meas hvis z) hz (velig_rem hvis hz.le) hk 0

/-- **The deterministic counting step.** If for every `j ≤ log₂ T` there are at most `2k·2^j`
`2^j`-eligible visits, then `N² ≤ 16k Σ_t 1[visit t] n_t`. -/
theorem count_of_good (hvis : Adapted F vis) (hT : ∀ t ω, vis t ω → t < T) {k : ℕ}
    (hk : 1 ≤ k) (ω : Ω)
    (hgood : ∀ j ∈ range (Nat.log 2 T + 1),
      rem (F.velig T vis ((2 : ℝ) ^ j)) T 0 ω ≤ 2 * k * (2 : ℝ) ^ j) :
    vN T vis 0 ω ^ 2 ≤ 16 * k * ∑ t ∈ range T, vind vis t ω * F.vn T vis t ω := by
  set N := vN T vis 0 ω with hNdef
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hNsum : N = ∑ t ∈ range T, vind vis t ω := by rw [hNdef, vN, rem, range_eq_Ico]
  have hN0 : 0 ≤ N := vN_nonneg 0 ω
  have hNT : N ≤ T := by
    rw [hNsum]
    calc ∑ t ∈ range T, vind vis t ω ≤ ∑ _t ∈ range T, (1 : ℝ) :=
          sum_le_sum fun t _ => vind_le_one t ω
      _ = T := by simp
  -- each visit contributes `n_t ≥ 1`
  have hvn : ∀ t, vind vis t ω ≤ vind vis t ω * F.vn T vis t ω := by
    intro t
    unfold vind
    split_ifs with h
    · rw [one_mul]; exact one_le_vn hvis hT h
    · simp
  have hsum_ge : N ≤ ∑ t ∈ range T, vind vis t ω * F.vn T vis t ω := by
    rw [hNsum]; exact sum_le_sum fun t _ => hvn t
  rcases le_or_gt N (8 * k) with hsmall | hlarge
  · -- few visits: `n_t ≥ 1` suffices
    calc N ^ 2 = N * N := sq N
      _ ≤ (8 * k) * N := mul_le_mul_of_nonneg_right hsmall hN0
      _ ≤ 16 * k * N := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  · -- many visits: choose `z = 2^{j+1}` with `N/(8k) < z ≤ N/(4k)`
    set x := N / (8 * k) with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
    set q := ⌊x⌋₊ with hq
    have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast hx1)
    set j := Nat.log 2 q
    have h2j : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq2 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    set z : ℝ := (2 : ℝ) ^ (j + 1)
    have hxz : x < z := by
      have h1 : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ((q : ℝ) + 1) ≤ z := by
        have : q + 1 ≤ 2 ^ (j + 1) := hq2
        have : ((q + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
        simp only [z]; push_cast at this; exact this
      linarith
    have hzx : z ≤ 2 * x := by
      have h1 : ((2 ^ j : ℕ) : ℝ) ≤ q := by exact_mod_cast h2j
      have h2 : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
      simp only [z, pow_succ]
      push_cast at h1
      linarith
    have hzT : z ≤ T := by
      have : 2 * x ≤ N := by
        rw [hx, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hjT : j + 1 ∈ range (Nat.log 2 T + 1) := by
      refine mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ?_))
      have : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (T : ℝ) := by push_cast; exact hzT
      exact_mod_cast this
    have hE := hgood (j + 1) hjT
    -- at most `N/2` visits are `z`-eligible
    have hEN : rem (F.velig T vis z) T 0 ω ≤ N / 2 := by
      refine hE.trans ?_
      have : 2 * k * z ≤ 2 * k * (2 * x) := mul_le_mul_of_nonneg_left hzx (by positivity)
      rw [hx] at this
      have e : 2 * (k : ℝ) * (2 * (N / (8 * k))) = N / 2 := by field_simp; ring
      linarith
    -- non-eligible visits have `n_t > z > x`
    have hpt : ∀ t, (vind vis t ω - F.velig T vis z t ω) * x ≤ vind vis t ω * F.vn T vis t ω := by
      intro t
      unfold vind velig
      by_cases hv : vis t ω
      · by_cases hz : F.vn T vis t ω ≤ z
        · rw [if_pos hv, if_pos ⟨hv, hz⟩]
          simp only [sub_self, zero_mul, one_mul]
          linarith [one_le_vn hvis hT hv]
        · rw [if_pos hv, if_neg (fun h => hz h.2)]
          push Not at hz
          linarith
      · rw [if_neg hv, if_neg (fun h => hv h.1)]; simp
    have hsumE : rem (F.velig T vis z) T 0 ω = ∑ t ∈ range T, F.velig T vis z t ω := by
      rw [rem, range_eq_Ico]
    calc N ^ 2 = 16 * k * ((N - N / 2) * x) := by rw [hx]; field_simp; ring
      _ ≤ 16 * k * ((N - rem (F.velig T vis z) T 0 ω) * x) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith))
            (by positivity)
          linarith
      _ = 16 * k * ∑ t ∈ range T, (vind vis t ω - F.velig T vis z t ω) * x := by
          rw [hsumE, hNsum, ← sum_sub_distrib, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hpt t) (by positivity)

/-- **Predicted visits**: `P(N² > 16k Σ_t 1[visit t] n_t) ≤ (⌊log₂ T⌋ + 1) 2^{−k}`. -/
theorem visits_predict (hvis : Adapted F vis) (hT : ∀ t ω, vis t ω → t < T) {k : ℕ}
    (hk : 1 ≤ k) :
    F.prob (fun ω => 16 * k * ∑ t ∈ range T, vind vis t ω * F.vn T vis t ω < vN T vis 0 ω ^ 2)
      ≤ (Nat.log 2 T + 1) * (1 / 2 : ℝ) ^ k := by
  calc F.prob (fun ω => 16 * k * ∑ t ∈ range T, vind vis t ω * F.vn T vis t ω <
          vN T vis 0 ω ^ 2)
      ≤ F.prob (fun ω => ∃ j ∈ range (Nat.log 2 T + 1),
          2 * k * (2 : ℝ) ^ j < rem (F.velig T vis ((2 : ℝ) ^ j)) T 0 ω) := by
        refine prob_mono fun ω h => ?_
        by_contra hc
        push Not at hc
        exact absurd (count_of_good hvis hT hk ω hc) (not_le.2 h)
    _ ≤ ∑ j ∈ range (Nat.log 2 T + 1),
          F.prob (fun ω => 2 * k * (2 : ℝ) ^ j < rem (F.velig T vis ((2 : ℝ) ^ j)) T 0 ω) :=
        prob_exists_le _ _
    _ ≤ ∑ _j ∈ range (Nat.log 2 T + 1), (1 / 2 : ℝ) ^ k :=
        sum_le_sum fun j _ => velig_tail hvis (by positivity) hk
    _ = (Nat.log 2 T + 1) * (1 / 2 : ℝ) ^ k := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
