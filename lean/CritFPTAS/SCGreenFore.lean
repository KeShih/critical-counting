import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN, FORECAST: bounded successes, fixed-lag forecasts, the residue-class inequality

Design report: `formalization/reports/SCGREEN-design.md` (node ids in brackets).

Source, `proof/forest.md` §1 lines 7–14: "Let `T` be the first failed attempted step, recording
also the earlier index `I<T` of the repeated vertex on a repeat. The event mentioning `I` is empty
at a missing slot. For a fixed integer `a≥0`, the sums over `j` of `Pr(j<T, I=j+a | 𝓕_j)`,
`Pr(T=j+a+1 | 𝓕_j)` are charged by the cost norm of clocks §1. Indeed on each realized path each
event can occur for at most one `j`, so both norms are at most one. The analogous sum for
`j<T≤j+h` has norm at most `h`. These bounds also work for the probabilities of selected events
with a common uniform bound on the number of successes on one trajectory."
`proof/clocks.md` lines 33–36 (the cost norm `‖X‖_* = sup_{live prefixes} E[Σ_{j≥h} X_j | 𝓕_h]`;
"the `k`-th moment of the sum is bounded by `k!‖X‖_*^k`. Hence the sum has an exponential moment on
the scale of this norm").
`proof/forest.md` lines 76–82 (the residue-class inequality).

**Layout since the statement review (v2).** This module is sorry-free. The residue-class
inequality [FC-RES] `residue_class_ineq` (statement unchanged) moved to `SCGreenNodes.lean`, where
it is now derived from the compensator form [FC-COMP] `residue_comp_ineq`, which also yields the
opposite-direction form [FC-RES-LOW] `residue_class_lower` needed by static (Y1).

## Conventions (letter model, `ScaleDefs.lean`)

* The cost norm `‖X‖_* ≤ K` is `UnifRem live X K` (remaining sums over live rows from every
  history, every horizon); the exponential moment is `ordered_moments` (Khas'minskii, formal).
* Conditional probabilities are `condE` under the nominal law (uniform independent letters; dead
  words keep their mass). For the bare walk of a directed problem, `S_j = bareSurv j` is
  `Pr(bare-live after j more moves | 𝓕_t)`.
* "A common uniform bound on the number of successes on one trajectory" is the pointwise bound
  `Σ_{s<n} Y_s(w) ≤ K` on words of the final horizon `n` ([FC-COUNT] allows rewards `Y_s ≥ 0`,
  indicators being the case used in the source).

Formal inputs reused: `en_remSum_le_condE` pattern, `s1_condE_add`, `s1_condE_mono_at`,
`s1_condE_const`, `en_condE_nonneg`, `s1_remSum_le`, `s1_condE_mono`, `s1_condE_zero`,
`ordered_moments`, `DirectedProblem.bareSurv`, `bareSurv_bounds`, `bareSurv_dead`,
`bareLive_closed`, `barePsi_step` and the potential argument inside `bareClose_sum`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset DeletionTree

section generic

variable {d : ℕ}

lemma fcast_nonneg (n : ℕ) (Y : ℕ → Fn d) (hY : ∀ s t w, 0 ≤ Y s t w) (s : ℕ) (w : Word d s) :
    0 ≤ fcast n Y s w := by
  unfold fcast
  split_ifs
  · exact DirectedProblem.en_condE_nonneg (hY s) _ _ _
  · exact le_rfl

lemma avgL_zero : avgL (fun _ : Letter d => (0 : ℝ)) = 0 := by
  unfold avgL; simp

/-- Past the horizon the forecasts vanish. -/
lemma fcast_remSum_zero (live : LiveP d) (n : ℕ) (Y : ℕ → Fn d) :
    ∀ (k t : ℕ) (w : Word d t), n ≤ t → remSum live (fcast n Y) k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, ht => by
    simp only [remSum]
    split_ifs
    · have h0 : fcast n Y t w = 0 := if_neg (by omega)
      have h1 : ∀ ℓ, remSum live (fcast n Y) k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => fcast_remSum_zero live n Y k (t + 1) _ (by omega)
      simp only [h0, h1, avgL_zero, add_zero]
    · rfl

/-- The remaining forecast sum is at most the conditional expectation of the remaining rewards. -/
lemma fcast_remSum_le (live : LiveP d) (n : ℕ) (Y : ℕ → Fn d) (hY : ∀ s t w, 0 ≤ Y s t w) :
    ∀ (k t : ℕ) (w : Word d t), t ≤ n →
      remSum live (fcast n Y) k t w ≤
        condE (fun t' w' => ∑ s ∈ Finset.Ico t n, Y s t' w') (n - t) t w
  | 0, t, w, _ => DirectedProblem.en_condE_nonneg (fun t' w' => Finset.sum_nonneg fun s _ => hY s t' w') _ _ _
  | k + 1, t, w, ht => by
    have hnn : 0 ≤ condE (fun t' w' => ∑ s ∈ Finset.Ico t n, Y s t' w') (n - t) t w :=
      DirectedProblem.en_condE_nonneg (fun t' w' => Finset.sum_nonneg fun s _ => hY s t' w') _ _ _
    rcases Nat.eq_or_lt_of_le ht with heq | hlt
    · rw [fcast_remSum_zero live n Y (k + 1) t w (le_of_eq heq.symm)]
      exact hnn
    · simp only [remSum]
      split_ifs with hw
      · have h1 : fcast n Y t w = condE (Y t) (n - t) t w := if_pos hlt
        have ih : ∀ ℓ, remSum live (fcast n Y) k (t + 1) (ext w ℓ) ≤
            condE (fun t' w' => ∑ s ∈ Finset.Ico (t + 1) n, Y s t' w') (n - (t + 1)) (t + 1)
              (ext w ℓ) :=
          fun ℓ => fcast_remSum_le live n Y hY k (t + 1) _ hlt
        have h2 := am_avgL_mono ih
        obtain ⟨m, hm⟩ : ∃ m, n - t = m + 1 := ⟨n - t - 1, by omega⟩
        have e : condE (fun t' w' => ∑ s ∈ Finset.Ico t n, Y s t' w') (n - t) t w =
            condE (Y t) (n - t) t w +
              condE (fun t' w' => ∑ s ∈ Finset.Ico (t + 1) n, Y s t' w') (n - t) t w := by
          rw [← s1_condE_add]
          congr 1
          funext t' w'
          rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
        have e2 : condE (fun t' w' => ∑ s ∈ Finset.Ico (t + 1) n, Y s t' w') (n - t) t w =
            avgL (fun ℓ => condE (fun t' w' => ∑ s ∈ Finset.Ico (t + 1) n, Y s t' w')
              (n - (t + 1)) (t + 1) (ext w ℓ)) := by
          rw [hm, show n - (t + 1) = m by omega]
          rfl
        rw [e, h1, e2]
        linarith
      · exact hnn

/-- **[FC-COUNT] Bounded successes ⇒ cost norm** (forest.md §1: "These bounds also work for the
probabilities of selected events with a common uniform bound on the number of successes on one
trajectory"; clocks.md line 34, the cost norm). If on every word of the final horizon `n` the
rewards of the departures `s < n` add up to at most `K`, then from every history the expected
remaining sum of their forecasts is at most `K`. -/
theorem fcast_unifRem (hd : 2 ≤ d) (live : LiveP d) (n : ℕ) (Y : ℕ → Fn d)
    (hY : ∀ s t w, 0 ≤ Y s t w) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ w : Word d n, ∑ s ∈ Finset.range n, Y s n w ≤ K) :
    UnifRem live (fcast n Y) K := by
  intro k t w
  by_cases ht : t ≤ n
  · refine le_trans (fcast_remSum_le live n Y hY k t w ht) ?_
    have hm := s1_condE_mono_at (F := fun t' w' => ∑ s ∈ Finset.Ico t n, Y s t' w')
      (G := fun _ _ => K) (n - t) t w (by
        intro t' ht' w'
        have e : t' = n := by omega
        subst e
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => hY s _ w') (hK w')
        intro s hs
        rw [Finset.mem_Ico] at hs
        exact Finset.mem_range.2 hs.2)
    rwa [s1_condE_const hd K] at hm
  · rw [fcast_remSum_zero live n Y k t w (by omega)]
    exact hK0

/-- **[FC-EXP] Bounded successes ⇒ exponential moment** (clocks.md line 34: "Hence the sum has an
exponential moment on the scale of this norm"): [FC-COUNT] and `ordered_moments`. -/
theorem fcast_expMoment (hd : 2 ≤ d) (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (n : ℕ) (Y : ℕ → Fn d)
    (hY : ∀ s t w, 0 ≤ Y s t w) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ w : Word d n, ∑ s ∈ Finset.range n, Y s n w ≤ K) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθK : θ * K < 1) (n' : ℕ) :
    nomE (fun t w => Real.exp (θ * cumSum live (fcast n Y) t w)) n' ≤ 1 / (1 - θ * K) :=
  ordered_moments live hclosed (fcast n Y) (fun t w => fcast_nonneg n Y hY t w)
    (fcast_unifRem hd live n Y hY hK0 hK) hθ hθK n'

end generic

/-! ### Instances on the bare walk of a directed problem -/

section bare

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **[FC-WIN] Window forecasts** (forest.md §1: "The analogous sum for `j<T≤j+h` has norm at most
`h`"): from every history, the expected remaining sum over bare-live rows of
`Pr(T ≤ t + r | 𝓕_t) = 1 - S_r` is at most `r`. (Extracted from the potential argument in the proof
of `DirectedProblem.bareClose_sum`.) -/
theorem bare_window_unifRem (hd : 2 ≤ d) (r : ℕ) :
    UnifRem P.bareLiveP (bareWindow P r) r := by
  intro k t w
  have hl : ∀ t, 0 ≤ t → ∀ w : Word d t, P.bareLiveP t w →
      (fun t w => -P.barePsi r t w) t w + bareWindow P r t w ≤
        avgL (fun ℓ => (fun t w => -P.barePsi r t w) (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    try dsimp only
    rw [show (fun ℓ => -P.barePsi r (t + 1) (ext w ℓ)) =
        fun ℓ => (-1) * P.barePsi r (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul,
      P.barePsi_step]
    have h0 : P.bareSurv 0 t w = 1 := by
      show P.bareInd t w = 1; unfold DirectedProblem.bareInd; rw [if_pos hw]
    have tel := Finset.sum_range_sub' (fun j => P.bareSurv j t w) r
    unfold DirectedProblem.barePsi bareWindow
    rw [Finset.sum_sub_distrib] at tel
    linarith
  have hdd : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ P.bareLiveP t w →
      (fun t w => -P.barePsi r t w) t w ≤
        avgL (fun ℓ => (fun t w => -P.barePsi r t w) (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    try dsimp only
    rw [show (fun ℓ => -P.barePsi r (t + 1) (ext w ℓ)) =
        fun ℓ => (-1) * P.barePsi r (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul,
      P.barePsi_step]
    unfold DirectedProblem.barePsi
    simp only [P.bareSurv_dead _ t w hw, Finset.sum_const_zero]
    norm_num
  have h := s1_remSum_le P.bareLiveP P.bareLive_closed (fun t w => -P.barePsi r t w)
    (bareWindow P r) 0 hl hdd k t w (Nat.zero_le _)
  have hc : condE (fun t w => -P.barePsi r t w) k t w ≤ 0 := by
    have := s1_condE_mono (F := fun t w => -P.barePsi r t w) (G := fun _ _ => (0 : ℝ)) 0
      (fun t _ w => by
        try dsimp only
        have : 0 ≤ P.barePsi r t w :=
          Finset.sum_nonneg fun j _ => (P.bareSurv_bounds hd j t w).1
        linarith) k t w (Nat.zero_le _)
    rwa [s1_condE_zero] at this
  have hΨ : P.barePsi r t w ≤ r := by
    unfold DirectedProblem.barePsi
    calc ∑ j ∈ Finset.range r, P.bareSurv j t w ≤ ∑ _j ∈ Finset.range r, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (P.bareSurv_bounds hd j t w).2
      _ = r := by simp
  try dsimp only at h
  linarith

/-- **[FC-LAG-T] Fixed-lag first-failure forecasts** (forest.md §1, `Pr(T=j+a+1 | 𝓕_j)`, "norm at
most one"): `S_a - S_{a+1}` has cost norm at most `1` (potential `-S_a`). -/
theorem bare_lagT_unifRem (hd : 2 ≤ d) (a : ℕ) :
    UnifRem P.bareLiveP (bareLagT P a) 1 := by
  intro k t w
  have hstep : ∀ t (w : Word d t),
      avgL (fun ℓ => P.bareSurv a (t + 1) (ext w ℓ)) = P.bareSurv (a + 1) t w := fun t w => rfl
  have hl : ∀ t, 0 ≤ t → ∀ w : Word d t, P.bareLiveP t w →
      (fun t w => -P.bareSurv a t w) t w + bareLagT P a t w ≤
        avgL (fun ℓ => (fun t w => -P.bareSurv a t w) (t + 1) (ext w ℓ)) := by
    intro t _ w _
    try dsimp only
    rw [show (fun ℓ => -P.bareSurv a (t + 1) (ext w ℓ)) =
        fun ℓ => (-1) * P.bareSurv a (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul, hstep]
    unfold bareLagT
    linarith
  have hdd : ∀ t, 0 ≤ t → ∀ w : Word d t, ¬ P.bareLiveP t w →
      (fun t w => -P.bareSurv a t w) t w ≤
        avgL (fun ℓ => (fun t w => -P.bareSurv a t w) (t + 1) (ext w ℓ)) := by
    intro t _ w hw
    try dsimp only
    rw [show (fun ℓ => -P.bareSurv a (t + 1) (ext w ℓ)) =
        fun ℓ => (-1) * P.bareSurv a (t + 1) (ext w ℓ) by funext ℓ; ring, am_avgL_smul, hstep,
      P.bareSurv_dead _ t w hw, P.bareSurv_dead _ t w hw]
    norm_num
  have h := s1_remSum_le P.bareLiveP P.bareLive_closed (fun t w => -P.bareSurv a t w)
    (bareLagT P a) 0 hl hdd k t w (Nat.zero_le _)
  have hc : condE (fun t w => -P.bareSurv a t w) k t w ≤ 0 := by
    have := s1_condE_mono (F := fun t w => -P.bareSurv a t w) (G := fun _ _ => (0 : ℝ)) 0
      (fun t _ w => by
        try dsimp only
        linarith [(P.bareSurv_bounds hd a t w).1]) k t w (Nat.zero_le _)
    rwa [s1_condE_zero] at this
  have h1 := (P.bareSurv_bounds hd a t w).2
  try dsimp only at h
  linarith

/-- **[FC-LAG-I-COUNT]** On each word at most one departure `j` has `I = j + a` ("on each
realized path each event can occur for at most one `j`"). -/
theorem lagI_count (a n : ℕ) (w : Word d n) :
    ∑ j ∈ Finset.range n, lagIInd P a j n w ≤ 1 := by
  unfold lagIInd
  rcases h : bareFail P w with _ | ⟨T, _ | i⟩
  · simp
  · simp
  · simp only
    rw [Finset.sum_boole]
    have hc : (Finset.filter (fun j => i = j + a) (Finset.range n)).card ≤ 1 :=
      Finset.card_le_one.2 fun x hx y hy => by
        simp only [Finset.mem_filter] at hx hy
        omega
    exact_mod_cast hc

/-- **[FC-LAG-I] Fixed-lag repeat-index forecasts** (forest.md §1, `Pr(j<T, I=j+a | 𝓕_j)`, "norm at
most one"), at any final horizon `n` (take `n ≥ |S|`, after which the bare walk has stopped). -/
theorem bare_lagI_unifRem (hd : 2 ≤ d) (a n : ℕ) :
    UnifRem P.bareLiveP (fcast n (lagIInd P a)) 1 := by
  refine fcast_unifRem hd P.bareLiveP n (lagIInd P a) (fun j t w => ?_) zero_le_one
    (lagI_count P a n)
  unfold lagIInd
  split
  · split_ifs <;> norm_num
  · exact le_rfl

end bare

end SCGreen
end CritFPTAS
