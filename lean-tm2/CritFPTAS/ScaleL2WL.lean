import CritFPTAS.ScaleL2Row

/-!
# Lemma 2 (round 6): replacing `W` by `L` in the arrival weights (L2-WL)

Source: `proof/scale.md` §4 lines 108–110. "In (5) replace `W` by `L` for an upper bound with added
error having arbitrarily small expected remaining sum. Indeed after arrival one more step back to
`v` forces failure with probability `1/d`, identifying the unique launch."

* `arr_wl`: pathwise comparison `S_W · arrWeight_W ≤ S_L · arrWeight_L + arrH((S_W - S_L)_+)` with
  the products `S_g = stepProd g · (t+1)` accumulated since the launch;
* `errWL`: the error at a launch (`arrH` of the positive part of `W_{t+1,j} - L_{t+1,j}`);
* `errWL_le`: the forced step back to the launch vertex bounds it by `d!d` times the labelled
  failure payoff `failPay` (`arrH_le_failPay`);
* `l2_wl_sum`: the remaining sum over launches is at most `d · d!d · η`, `η` from `scale_lemma1`.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem occ_mem (hd : 2 ≤ d) {t : ℕ} (w : Word d t) :
    0 ≤ (P.toTree hd).occ w ∧ (P.toTree hd).occ w ≤ 1 := by
  have h1 := P.zw_pos (lamc_pos hd).le w
  have h2 := P.zw_le_one (lamc_pos hd).le w
  change 0 ≤ 1 - P.zw (lamc d) w ∧ 1 - P.zw (lamc d) w ≤ 1
  constructor <;> linarith

/-- Pathwise comparison of the `g₁`- and `g₂`-weighted first arrivals, with the products
accumulated since time `s`. -/
theorem arr_wl (hd : 2 ≤ d) (g₁ g₂ : Factor d) (z : V) (s : ℕ) :
    ∀ (k t' : ℕ) (w' : Word d t'), s ≤ t' →
      stepProd g₁ t' w' s * P.arrWeight hd g₁ z k t' w' ≤
        stepProd g₂ t' w' s * P.arrWeight hd g₂ z k t' w' +
          P.arrH (fun t'' w'' => max 0 (stepProd g₁ t'' w'' s - stepProd g₂ t'' w'' s)) z k t' w'
  | 0, t', w', _ => by simp [arrWeight, arrH]
  | k + 1, t', w', hs => by
    simp only [arrWeight, arrH]
    cases hr : P.run w' with
    | none => simp
    | some st =>
      simp only
      split_ifs with hz
      · obtain ⟨h0, h1⟩ := P.occ_mem hd w'
        have hs0 := Real.sqrt_nonneg ((P.toTree hd).occ w')
        have hs1 : Real.sqrt ((P.toTree hd).occ w') ≤ 1 := Real.sqrt_le_one.mpr h1
        set a := stepProd g₁ t' w' s
        set b := stepProd g₂ t' w' s
        have : (a - b) * Real.sqrt ((P.toTree hd).occ w') ≤ max 0 (a - b) := by
          rcases le_total 0 (a - b) with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
        linarith
      · rw [← am_avgL_smul, ← am_avgL_smul, ← am_avgL_add]
        refine am_avgL_mono fun ℓ => ?_
        have ih := arr_wl hd g₁ g₂ z s k (t' + 1) (ext w' ℓ) (by omega)
        rw [s1_stepProd_succ, if_pos hs, s1_stepProd_succ, if_pos hs] at ih
        calc stepProd g₁ t' w' s * (g₁ t' w' ℓ * P.arrWeight hd g₁ z k (t' + 1) (ext w' ℓ))
            = stepProd g₁ t' w' s * g₁ t' w' ℓ * P.arrWeight hd g₁ z k (t' + 1) (ext w' ℓ) := by ring
          _ ≤ _ := ih
          _ = _ := by ring

/-- The `W → L` error at a launch row `w` for the letter `ℓ` and the target slot `b`: the
unweighted first arrival at the target of `b` from the child, with payoff
`(W_{t+1,j} - L_{t+1,j})_+` at the arrival row. -/
noncomputable def errWL (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d) : ℝ :=
  match P.tgt w b with
  | some z => P.arrH (fun t' w' => max 0 (stepProd (P.toTree hd).wFac t' w' (t + 1) -
      stepProd ((P.toTree hd).lFac R M) t' w' (t + 1))) z P.S.card (t + 1) (ext w ℓ)
  | none => 0

/-- **L2-WL, pointwise.** -/
theorem wl_pointwise (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d)
    {z : V} (hz : P.tgt w b = some z) :
    P.arrWeight hd (P.toTree hd).wFac z P.S.card (t + 1) (ext w ℓ) ≤
      P.arrWeight hd ((P.toTree hd).lFac R M) z P.S.card (t + 1) (ext w ℓ) + P.errWL hd R M w ℓ b := by
  have h := P.arr_wl hd (P.toTree hd).wFac ((P.toTree hd).lFac R M) z (t + 1) P.S.card (t + 1)
    (ext w ℓ) le_rfl
  rw [s1_stepProd_self, s1_stepProd_self, one_mul, one_mul] at h
  unfold errWL; rw [hz]; exact h

/-- The payoff of the `W → L` comparison. -/
noncomputable def fWL (hd : 2 ≤ d) (R M : ℕ) : ∀ t : ℕ, Word d t → ℕ → ℝ := fun t w s =>
  stepProd (P.toTree hd).wFac t w s - stepProd ((P.toTree hd).lFac R M) t w s

theorem errWL_nonneg (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d) :
    0 ≤ P.errWL hd R M w ℓ b := by
  unfold errWL
  split
  · -- arrH of a nonnegative payoff
    rename_i z _
    have key : ∀ (F : Fn d), (∀ t w, 0 ≤ F t w) → ∀ (k t' : ℕ) (w' : Word d t'),
        0 ≤ P.arrH F z k t' w' := by
      intro F hF k
      induction k with
      | zero => intro t' w'; exact le_rfl
      | succ k ih =>
        intro t' w'
        simp only [arrH]
        split
        · exact le_rfl
        · split_ifs
          · exact hF _ _
          · exact am_avgL_nonneg fun ℓ => ih _ _
    exact key _ (fun _ _ => le_max_left _ _) _ _ _
  · exact le_rfl

theorem arrH_arrive (F : Fn d) (z : V) {k t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hr : P.run w' = some st') (hz : st'.cur = z) (hk : 1 ≤ k) : P.arrH F z k t' w' = F t' w' := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [arrH, hr, if_pos hz]

theorem arrH_dead (F : Fn d) (z : V) (k : ℕ) {t' : ℕ} (w' : Word d t') (h : ¬ P.live w') :
    P.arrH F z k t' w' = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [arrH, P.l2_run_none _ h]

/-- **The forced step for the `W → L` error.** -/
theorem errWL_le (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) (ℓ : Letter d)
    (b : Fin d) :
    P.errWL hd R M w ℓ b ≤ ((d.factorial * d : ℕ) : ℝ) *
      P.failPay (P.fWL hd R M) t P.S.card (t + 1) (ext w ℓ) := by
  have hK := l2_card_pos hd
  obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
  unfold errWL
  cases hz : P.tgt w b with
  | none => exact mul_nonneg hK.le (P.failPay_nonneg _ _ _ _ _)
  | some z =>
    simp only
    have hz' : P.slots st.cur st.pred b = some z := by unfold tgt at hz; rw [hst] at hz; exact hz
    by_cases hl : P.live (ext w ℓ)
    · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
      by_cases hzu : st₁.cur = z
      · -- arrival at once: the payoff is `(1 - 1)_+ = 0`
        have hcard : 1 ≤ P.S.card := by
          have I := P.run_inv w st hst
          exact Finset.card_pos.2 ⟨_, I.sub I.cur_mem⟩
        rw [P.arrH_arrive _ z hst₁ hzu hcard]
        simp only [s1_stepProd_self, sub_self, max_self]
        exact mul_nonneg hK.le (P.failPay_nonneg _ _ _ _ _)
      · exact P.arrH_le_failPay hd _ (P.fWL hd R M) (fun _ _ => le_rfl) P.S.card (t + 1) (ext w ℓ)
          st₁ (P.finv_launch w st hst ℓ st₁ hstep hz' hzu)
    · rw [P.arrH_dead _ z _ _ hl]
      exact mul_nonneg hK.le (P.failPay_nonneg _ _ _ _ _)

/-- The row error of the `W → L` comparison, summed over all target slots. -/
noncomputable def errRowWL (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun t w =>
  avgL (fun ℓ => ∑ b : Fin d, P.errWL hd R M w ℓ b)

theorem errRowWL_nonneg (hd : 2 ≤ d) (R M : ℕ) (t : ℕ) (w : Word d t) : 0 ≤ P.errRowWL hd R M t w :=
  am_avgL_nonneg fun ℓ => Finset.sum_nonneg fun b _ => P.errWL_nonneg hd R M w ℓ b

theorem errRowWL_le (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    P.errRowWL hd R M t w ≤ ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ)) * P.payY (P.fWL hd R M) t w := by
  unfold errRowWL payY
  rw [← am_avgL_smul]
  refine am_avgL_mono fun ℓ => ?_
  calc ∑ b : Fin d, P.errWL hd R M w ℓ b
      ≤ ∑ _b : Fin d, ((d.factorial * d : ℕ) : ℝ) * P.failPay (P.fWL hd R M) t P.S.card (t + 1) (ext w ℓ) :=
        Finset.sum_le_sum fun b _ => P.errWL_le hd R M w hw ℓ b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **L2-WL.** For every `η > 0`, with `R` and then `M` large, the remaining sum of the `W → L`
row errors from any prefix is at most `d · d!d · η`. -/
theorem l2_wl_sum (hd : 2 ≤ d) : ∀ η : ℝ, 0 < η → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.liveP (P.errRowWL hd R M) ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ) * η) := by
  intro η hη
  obtain ⟨R₀, hR₀⟩ := scale_lemma1 hd η hη
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hR₀ R hR
  refine ⟨M₀, fun M hM V _ P => ?_⟩
  intro k t0 w0
  have hK : (0 : ℝ) ≤ (d : ℝ) * ((d.factorial * d : ℕ) : ℝ) := by positivity
  by_cases hw0 : P.live w0
  · have h1 := s1_remSum_mono P.liveP (Y := P.errRowWL hd R M)
      (Y' := fun t w => ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ)) * P.payY (P.fWL hd R M) t w) 0
      (fun t _ w hw => P.errRowWL_le hd R M w hw) k t0 w0 (Nat.zero_le _)
    rw [s1_remSum_smul] at h1
    have h2 := P.remSum_payY_le hd (P.fWL hd R M) k t0 w0
    have h3 := hM₀ M hM P.S.card (P.toTree hd) t0 w0 hw0 (k + P.S.card + 1)
    have h3' : condE (pairMaxFrom P.liveP t0 (P.fWL hd R M)) (k + P.S.card + 1) t0 w0 ≤ η := h3
    calc remSum P.liveP (P.errRowWL hd R M) k t0 w0
        ≤ ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ)) * remSum P.liveP (P.payY (P.fWL hd R M)) k t0 w0 := h1
      _ ≤ ((d : ℝ) * ((d.factorial * d : ℕ) : ℝ)) * η :=
          mul_le_mul_of_nonneg_left (le_trans h2 h3') hK
  · rw [om_remSum_dead P.liveP _ k t0 w0 hw0]
    positivity

end DirectedProblem

end CritFPTAS
