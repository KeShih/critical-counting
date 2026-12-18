import CriticalCounting.Walks.HardCore.CompleteMain

/-!
# Walks/HardCore/CompleteWitness: the hypotheses of `small_trial_succeeds` are satisfiable

Non-vacuity certificate for `CompleteMain.lean`: for every directed query, every `ε` and every
pair of orders `h ≤ l`, all hypotheses of `small_trial_succeeds` other than the size conditions on
`h, l` can be met simultaneously:

* `exists_isRidgeMin`: the ridge objective (3.4) has an exact minimiser among coefficient vectors
  of order `≤ h`, for every nonnegative sample and responses (bridge to `Fit.lean`: the kernel
  solution of `(K + 2^{-2h} W⁻¹) b = r` on the positive-weight part of the sample).
* `exactFits_exists`: with the exact samples `ν_t = µ_t` (which match all moments), exact responses
  `r_t = F(pulls of Ŷ_{t+1})` and `Ŷ_t` the exact ridge fit (defined backwards, `Ŷ_H = 0`),
  `ExactFits` holds for every `τ, ζ ≥ 0`.
* `exists_least_order`: the least truncation order `m` exists for every `τ > 0`.
* `small_trial_hyps_satisfiable`: combined, for every instance, `ε > 0` and orders `h, l` there
  are `m`, `b₀ = √λ` and fits satisfying all remaining hypotheses of `small_trial_succeeds`.

(For the exact samples the moment tolerance is `0`; the theorem allows any `ζ ≥ 0`.)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

lemma fitted_cylFeat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) (w : Word d t) :
    fitted (cylFeat P s t h) c w = linCyl P s (coefPat c) w := by
  unfold fitted cylFeat linCyl
  rw [← sum_subset (subset_univ ({p : Pat V d t | order p ≤ h} : Finset _))
    (fun p _ hp => by simp only [mem_filter, mem_univ, true_and] at hp; simp [coefPat, hp])]
  rw [sum_subtype _ (p := fun c => order c ≤ h) (by simp)]
  exact sum_congr rfl fun q _ => by simp [coefPat, q.2]

/-- The ridge objective of `Fit.lean` on the positive part of a sample is `ridgeW`. -/
lemma ridgeObj_eq_ridgeW {t h : ℕ} {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (r : Word d t → ℝ)
    (c : {c : Pat V d t // order c ≤ h} → ℝ) :
    ridgeObj (cylFeat P s t h) (fun k : {w : Word d t // 0 < ν w} => k.1) (fun k => ν k.1)
        (fun k => r k.1) ((2⁻¹ : ℝ) ^ (2 * h)) c
      = ridgeW P s h ν r (coefPat c) := by
  unfold ridgeObj ridgeW
  congr 1
  · simp_rw [fitted_cylFeat]
    rw [← sum_subtype (univ.filter fun w => 0 < ν w) (p := fun w => 0 < ν w) (by simp)
      (fun w => ν w * (linCyl P s (coefPat c) w - r w) ^ 2)]
    apply sum_subset (subset_univ _)
    intro w _ hw
    simp only [mem_filter, mem_univ, true_and, not_lt] at hw
    rw [le_antisymm hw (hν w), zero_mul]
  · rw [show ∑ j, c j ^ 2 = l2sq c from rfl, ← l2sq_coefPat]

/-- **Exact ridge minimisers exist.** -/
theorem exists_isRidgeMin {t h : ℕ} {ν : Word d t → ℝ} (hν : ∀ w, 0 ≤ ν w) (r : Word d t → ℝ) :
    ∃ c, IsRidgeMin P s h ν r c := by
  set pts : {w : Word d t // 0 < ν w} → Word d t := fun k => k.1
  set W : {w : Word d t // 0 < ν w} → ℝ := fun k => ν k.1
  have hW : ∀ k, 0 < W k := fun k => k.2
  have hρ : (0 : ℝ) < (2⁻¹ : ℝ) ^ (2 * h) := by positivity
  obtain ⟨b, hb⟩ := kernel_solvable (cylFeat P s t h) pts hW hρ (fun k => r k.1)
  set cst := coefOf (cylFeat P s t h) pts b
  have hn := normal_eq (cylFeat P s t h) pts (fun k => (hW k).ne') hb
  refine ⟨coefPat cst, orderLE_coefPat _, fun c' hc' => ?_⟩
  have hc'e : c' = coefPat (fun q : {c : Pat V d t // order c ≤ h} => c' q.1) := by
    funext p
    unfold coefPat
    split_ifs with hp
    · rfl
    · exact hc' p (not_le.mp hp)
  have hle := ridgeObj_le (cylFeat P s t h) pts (fun k => (hW k).le) hρ.le cst hn
    (fun q => c' q.1)
  rw [ridgeObj_eq_ridgeW P s hν, ridgeObj_eq_ridgeW P s hν, ← hc'e] at hle
  exact hle

/-- The exact ridge fit (chosen). -/
def ridgeFit {t : ℕ} (h : ℕ) (r : Word d t → ℝ) : Pat V d t → ℝ :=
  Classical.choose (exists_isRidgeMin P s (h := h) (Hist.mu_nonneg P s t) r)

lemma ridgeFit_spec {t : ℕ} (h : ℕ) (r : Word d t → ℝ) :
    IsRidgeMin P s h (Hist.mu P s t) r (ridgeFit P s h r) :=
  Classical.choose_spec (exists_isRidgeMin P s (h := h) (Hist.mu_nonneg P s t) r)

/-- The exact responses `r_t = F(pulls of Ŷ_{t+1})`. -/
def exactResp {t : ℕ} (cn : Pat V d (t + 1) → ℝ) (w : Word d t) : ℝ :=
  angF (lamC d) (fun i => Hist.pull P s i (linCyl P s cn) w)

/-- The exact-sample fits, defined backwards from `Ŷ_H = 0`. -/
def exactCp (h H : ℕ) : (t : ℕ) → Pat V d t → ℝ
  | t => if t < H then ridgeFit P s h (exactResp P s (exactCp h H (t + 1))) else 0
termination_by t => H - t
decreasing_by omega

lemma exactCp_eq (h H t : ℕ) :
    exactCp P s h H t
      = if t < H then ridgeFit P s h (exactResp P s (exactCp P s h H (t + 1))) else 0 := by
  rw [exactCp]

/-- **`ExactFits` is satisfiable**: exact samples, exact responses, exact ridge fits. -/
theorem exactFits_exists (h l : ℕ) {τ ζ : ℝ} (hτ : 0 ≤ τ) (hζ : 0 ≤ ζ) :
    ExactFits P s h l τ ζ (Fintype.card V + 1) (exactCp P s h (Fintype.card V + 1))
      (fun t => Hist.mu P s t) (fun t => exactResp P s (exactCp P s h (Fintype.card V + 1) (t + 1))) := by
  have hd0 : (0 : ℝ) ≤ 0 := le_rfl
  refine ⟨fun t _ w => Hist.mu_nonneg P s t w, fun t _ => ?_, fun t _ => ?_, fun t _ w _ => ?_,
    fun t ht => ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      -- `d = 0`: the only word of positive length is dead
      calc ∑ w, Hist.mu P s t w ≤ ∑ _w : Word 0 t, (1 : ℝ) := sum_le_sum fun w _ => by
            unfold Hist.mu; split_ifs
            · rcases t with _ | t
              · simp
              · exact (Fin.elim0 (w 0))
            · norm_num
        _ ≤ 1 := by
            rcases t with _ | t
            · simp
            · simp
    · exact Hist.sum_mu_le_one P s hd t
  · intro a b a' b'; simp [hζ]
  · simp [exactResp, hτ]
  · rw [exactCp_eq P s h _ t, if_pos ht]; exact ridgeFit_spec P s h _
  · rw [exactCp_eq P s h _ (Fintype.card V + 1), if_neg (lt_irrefl _)]; exact fun _ _ => rfl
  · rw [exactCp_eq P s h _ (Fintype.card V + 1), if_neg (lt_irrefl _)]
    simp only [l1, Pi.zero_apply, abs_zero, sum_const_zero]
    exact (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_Acoef d _ h)

/-- The least truncation order exists. -/
theorem exists_least_order {τ : ℝ} (hτ : 0 < τ) :
    ∃ m : ℕ, OrderOK m τ ∧ (m = 4 ∨ τ < 4 * (2 / 3 : ℝ) ^ (m - 1)) := by
  classical
  have hex : ∃ m : ℕ, 4 ≤ m ∧ 4 * (2 / 3 : ℝ) ^ m ≤ τ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < τ / 4 by positivity)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    refine ⟨k + 4, by omega, ?_⟩
    have : (2 / 3 : ℝ) ^ (k + 4) ≤ (2 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  by_cases h4 : Nat.find hex = 4
  · exact Or.inl h4
  · right
    have hge := (Nat.find_spec hex).1
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    exact hmin (by omega)

/-- **The hypotheses of `small_trial_succeeds` are satisfiable** (except the size conditions on
`h, l`, which are explicit inequalities): for every instance, `ε ∈ (0,1]` and orders `h, l`, there
are a least truncation order `m`, a constant `b₀` and fits with `ExactFits`. -/
theorem small_trial_hyps_satisfiable {d : ℕ} (P : PortNumbering G d) (s : HState V d)
    {ε : ℝ} (hε0 : 0 < ε) (h l : ℕ) :
    ∃ m : ℕ, OrderOK m (tauOf d (Fintype.card V) ε h) ∧
      (m = 4 ∨ tauOf d (Fintype.card V) ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) ∧
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ b₀ ≤ √(lamC d) ∧ √(lamC d) - b₀ ≤ tauOf d (Fintype.card V) ε h ∧
    ∃ (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ),
      ExactFits P s h l (tauOf d (Fintype.card V) ε h)
        (zetaPar (tauOf d (Fintype.card V) ε h) (Rpar d (Fintype.card V) l))
        (Fintype.card V + 1) cp ν r := by
  have hτ := tauOf_pos (n := Fintype.card V) d hε0 h
  obtain ⟨m, hm, hmin⟩ := exists_least_order hτ
  refine ⟨m, hm, hmin, √(lamC d), sqrt_nonneg _, le_rfl, by simp [hτ.le], _, _, _,
    exactFits_exists P s h l hτ.le (by unfold zetaPar; positivity)⟩

end CriticalCounting.Walks.HardCore
