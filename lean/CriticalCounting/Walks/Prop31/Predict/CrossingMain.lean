import CriticalCounting.Walks.Prop31.Predict.Crossing

/-!
# Walks paper §9.2: the martingale crossing bound (blueprint B4.2.10)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> The centered corrected summands are martingale differences of norm `O(M_t)`. Stop before their
> predictable sum `Σ M_t²` would exceed `K`. From every surviving prefix, orthogonality gives
> expected squared displacement at any further stop at most `CK`. A crossing of `C'√K` therefore
> costs probability at most `1/2` and overshoots by `O(√K)`. Restart and take a union over dyadic
> `δ² ≤ K ≤ CH`. The squared centered sum is `⪯ Σ M_t² + δ` off the same exceptional mass.

Blueprint B4.2.10 (A-mart): outside probability `≤ C L² 2^{−L⁴}`,
`‖Σ_{t=k_0}^{τ−1} ξ_t‖² ≤ C L⁸ (Σ_{t=k_0}^{τ−1} μ_t² + δ²)`.

## What is proved

For `CrossData 𝕜 F T τ k₀ ξ μ C C_M` (stopping time `τ ≤ T`; `ξ_t` a martingale difference at every
`t < T`, vectors in an inner product space over `𝕜 = ℝ` or `ℂ`; `μ` adapted with `0 ≤ μ ≤ C_M` and
`‖ξ_t‖ ≤ C μ_t` on `[k₀, τ)`; `C > 0`):

* `X_step`, `E_Xp_le`: the crossing-weighted process `X_t` is a supermartingale, `E[X_t] ≤ 2C²K`.
* `crossings_tail`: `P(N_T ≥ j) ≤ 2·2^{−j}` (number of crossings of `2C√K`).
* `cross_fixed`: `P(Σ_{[k₀,τ)} μ² ≤ K ∧ 9C²j²K < ‖Σ_{[k₀,τ)} ξ‖²) ≤ 2·2^{−j}` (`K > 0`).
* `crossing`: for every `η > 0` (the paper's `δ²`) and `j`,
  `P(18C²j²(Σ_{[k₀,τ)} μ_t² + η) < ‖Σ_{[k₀,τ)} ξ_t‖²) ≤ (m + 1)·2·2^{−j}`, `m = lev(T C_M²/η) + 1`
  (`crossLevels`; `m ≤ log₂(T C_M²/η) + 1`), by a union over the levels `K = η 2^i`, `i ≤ m`.
* `crossing_union`: simultaneously for all deterministic starts `k₀ < T`.

With `j = ⌈L⁴⌉`, `η = δ²`: `18C²j² = O(L⁸)`, `m = O(L²)` and the exceptional mass is
`O(L²)·2^{−L⁴}` per start, the blueprint's statement.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real RCLike

namespace CriticalCounting.Walks.Prop31.Predict

namespace FinFilt

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [Fintype Ω] {F : FinFilt Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {T : ℕ} {τ : Ω → ℕ} {k₀ : ℕ} {ξ : ℕ → Ω → E} {μ : ℕ → Ω → ℝ} {C CM K : ℝ}

/-- The pointwise supermartingale step:
`X_{t+1} ≤ X_t + 2^{N_t} · 2 re⟪S_t − A_t, ξ'_t⟫`. -/
lemma Xp_succ_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t : ℕ) (ω : Ω) :
    Xp τ k₀ ξ μ C K (t + 1) ω ≤ Xp τ k₀ ξ μ C K t ω +
      2 ^ (anc τ k₀ ξ μ C K t ω).2 *
        (2 * re (inner 𝕜 (Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1) (xs τ k₀ ξ μ K t ω))) := by
  have hC := D.C_pos
  have hsq : (2 * C * √K) ^ 2 = 4 * (C ^ 2 * K) := by
    rw [mul_pow, mul_pow, sq_sqrt hK.le]; ring
  have hx2 := xs_sq_le (K := K) D t ω
  have hb := bud_succ (τ := τ) (k₀ := k₀) (μ := μ) (C := C) (K := K) t ω
  have hb0 := bud_nonneg (τ := τ) (k₀ := k₀) (μ := μ) (C := C) hK.le (t + 1) ω
  have hbl := bud_le (τ := τ) (k₀ := k₀) (μ := μ) (C := C) (K := K) (t + 1) ω
  have hS : Ss τ k₀ ξ μ K (t + 1) ω - (anc τ k₀ ξ μ C K t ω).1 =
      (Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1) + xs τ k₀ ξ μ K t ω := by
    rw [Ss_succ]; abel
  have hnorm := norm_add_sq (𝕜 := 𝕜) (Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1)
    (xs τ k₀ ξ μ K t ω)
  have h2n : (0 : ℝ) < 2 ^ (anc τ k₀ ξ μ C K t ω).2 := by positivity
  -- both cases are bounded by the no-crossing expression
  have hY : Xp τ k₀ ξ μ C K (t + 1) ω ≤ 2 ^ (anc τ k₀ ξ μ C K t ω).2 *
      (‖Ss τ k₀ ξ μ K (t + 1) ω - (anc τ k₀ ξ μ C K t ω).1‖ ^ 2 + bud τ k₀ μ C K (t + 1) ω +
        C ^ 2 * K) := by
    unfold Xp
    simp only [anc]
    split_ifs with hc
    · simp only [sub_self, norm_zero, pow_succ]
      have hcs : 4 * (C ^ 2 * K) ≤
          ‖Ss τ k₀ ξ μ K (t + 1) ω - (anc τ k₀ ξ μ C K t ω).1‖ ^ 2 := by
        rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hc 2
      nlinarith
    · exact le_rfl
  refine hY.trans ?_
  rw [hS, hnorm, hb]
  unfold Xp
  nlinarith

/-- **The supermartingale step**: `E[g X_{t+1}] ≤ E[g X_t]` for `ℱ_t`-measurable `g ≥ 0`. -/
theorem X_step (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t : ℕ) {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hgm : F.Meas t g) :
    F.E (fun ω => g ω * Xp τ k₀ ξ μ C K (t + 1) ω) ≤ F.E (fun ω => g ω * Xp τ k₀ ξ μ C K t ω) := by
  classical
  set n : Ω → ℕ := fun ω => (anc τ k₀ ξ μ C K t ω).2
  set v : Ω → E := fun ω => Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1
  have hzero : F.E (fun ω => g ω * (2 ^ n ω * (2 * re (inner 𝕜 (v ω) (xs τ k₀ ξ μ K t ω))))) = 0 := by
    unfold FinFilt.E
    by_cases ht : t < T
    · have hvm : F.Meas t v := (Ss_meas D t).comp₂ (anc_meas D t) (fun a b => a - b.1)
      have hhm : F.Meas t (fun ω => g ω * (2 ^ n ω * 2) *
          (if Act τ k₀ μ K t ω then (1 : ℝ) else 0)) :=
        (hgm.mul (((anc_meas D t).comp fun b => (2 : ℝ) ^ b.2 * 2))).mul
          (meas_ite (fun ω ω' h => act_iff D h) (meas_const _ _) (meas_const _ _))
      rw [← sum_re_inner_eq_zero (D.mart t ht) hhm hvm]
      refine sum_congr rfl fun ω _ => ?_
      by_cases ha : Act τ k₀ μ K t ω
      · simp only [xs, ha, if_true, mul_one]; ring
      · simp [xs, ha]
    · refine sum_eq_zero fun ω _ => ?_
      have : ¬ Act τ k₀ μ K t ω := fun ha => ht (act_lt D ha)
      simp [xs, this]
  calc F.E (fun ω => g ω * Xp τ k₀ ξ μ C K (t + 1) ω)
      ≤ F.E (fun ω => g ω * Xp τ k₀ ξ μ C K t ω +
          g ω * (2 ^ n ω * (2 * re (inner 𝕜 (v ω) (xs τ k₀ ξ μ K t ω))))) :=
        E_mono (fun ω => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (Xp_succ_le D hK t ω) (hg ω))
    _ = _ := by rw [E_add, hzero, add_zero]

lemma Xp_zero (ω : Ω) : Xp τ k₀ ξ μ C K 0 ω = 2 * (C ^ 2 * K) := by
  simp [Xp, anc, Ss, bud]; ring

/-- `E[X_t] ≤ 2C²K` for every `t`. -/
theorem E_Xp_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t : ℕ) :
    F.E (Xp τ k₀ ξ μ C K t) ≤ 2 * (C ^ 2 * K) := by
  induction t with
  | zero =>
    have : Xp τ k₀ ξ μ C K 0 = fun _ => 2 * (C ^ 2 * K) := funext Xp_zero
    rw [this, E_const]
  | succ t ih =>
    have h := X_step D hK t (g := fun _ => 1) (fun _ => zero_le_one) (meas_const _ _)
    simp only [one_mul] at h
    exact h.trans ih

/-- `E[2^{N_T}] ≤ 2`. -/
theorem E_two_pow_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t : ℕ) :
    F.E (fun ω => (2 : ℝ) ^ (anc τ k₀ ξ μ C K t ω).2) ≤ 2 := by
  have hC := D.C_pos
  have hc : 0 < C ^ 2 * K := by positivity
  have hpt : ∀ ω, C ^ 2 * K * (2 : ℝ) ^ (anc τ k₀ ξ μ C K t ω).2 ≤ Xp τ k₀ ξ μ C K t ω := by
    intro ω
    unfold Xp
    have := bud_nonneg (τ := τ) (k₀ := k₀) (μ := μ) (C := C) hK.le t ω
    have : 0 ≤ ‖Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1‖ ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) < 2 ^ (anc τ k₀ ξ μ C K t ω).2 := by positivity
    nlinarith
  have h := (E_mono hpt).trans (E_Xp_le D hK t)
  rw [E_const_mul] at h
  nlinarith

/-- **Crossings are rare**: `P(N_t ≥ j) ≤ 2 · 2^{−j}`. -/
theorem crossings_tail (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t j : ℕ) :
    F.prob (fun ω => j ≤ (anc τ k₀ ξ μ C K t ω).2) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  calc F.prob (fun ω => j ≤ (anc τ k₀ ξ μ C K t ω).2)
      ≤ F.prob (fun ω => (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (anc τ k₀ ξ μ C K t ω).2) :=
        prob_mono fun ω h => pow_le_pow_right₀ (by norm_num) h
    _ ≤ F.E (fun ω => (2 : ℝ) ^ (anc τ k₀ ξ μ C K t ω).2) / 2 ^ j :=
        markov_le (fun ω => by positivity) (by positivity)
    _ ≤ 2 / 2 ^ j := div_le_div_of_nonneg_right (E_two_pow_le D hK t) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ j := by rw [div_pow, one_pow]; ring

/-- Off `{N_t ≥ j}`: `‖S_t‖ ≤ 3Cj√K`. -/
lemma norm_Ss_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) {t j : ℕ} {ω : Ω}
    (hj : (anc τ k₀ ξ μ C K t ω).2 < j) : ‖Ss τ k₀ ξ μ K t ω‖ ≤ 3 * C * j * √K := by
  obtain ⟨h1, h2⟩ := anc_inv D hK t ω
  have hC := D.C_pos
  have hs := sqrt_nonneg K
  have hj' : ((anc τ k₀ ξ μ C K t ω).2 : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have := norm_le_norm_add_norm_sub' (Ss τ k₀ ξ μ K t ω) (anc τ k₀ ξ μ C K t ω).1
  have h3 : 3 * C * √K * ((anc τ k₀ ξ μ C K t ω).2 : ℝ) + 3 * C * √K ≤ 3 * C * j * √K := by
    have : 0 ≤ 3 * C * √K := by positivity
    nlinarith
  have : 0 ≤ C * √K := by positivity
  linarith

/-- If `Σ_{[k₀,τ)} μ² ≤ K`, nothing is stopped: `S_T = Σ_{[k₀,τ)} ξ_t`. -/
lemma Ss_eq_sum (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) {ω : Ω}
    (hs : ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2 ≤ K) :
    Ss τ k₀ ξ μ K T ω = ∑ t ∈ Ico k₀ (τ ω), ξ t ω := by
  classical
  have hsub : Ico k₀ (τ ω) ⊆ range T := fun t ht =>
    mem_range.2 (lt_of_lt_of_le (mem_Ico.1 ht).2 (D.le_T ω))
  have hact : ∀ t, Act τ k₀ μ K t ω ↔ t ∈ Ico k₀ (τ ω) := by
    intro t
    constructor
    · intro h; exact mem_Ico.2 ⟨h.1, h.2.1⟩
    · intro h
      obtain ⟨h1, h2⟩ := mem_Ico.1 h
      refine ⟨h1, h2, le_trans ?_ hs⟩
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h2) fun _ _ _ => sq_nonneg _
  unfold Ss
  rw [← inter_eq_right.2 hsub, ← sum_ite_mem]
  refine sum_congr rfl fun t _ => ?_
  unfold xs
  by_cases h : t ∈ Ico k₀ (τ ω)
  · rw [if_pos ((hact t).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((hact t).1 h')), if_neg h]

/-- **One level `K`**: `P(Σ_{[k₀,τ)} μ² ≤ K ∧ 9C²j²K < ‖Σ_{[k₀,τ)} ξ‖²) ≤ 2 · 2^{−j}`. -/
theorem cross_fixed (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (j : ℕ) :
    F.prob (fun ω => ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2 ≤ K ∧
      9 * C ^ 2 * j ^ 2 * K < ‖∑ t ∈ Ico k₀ (τ ω), ξ t ω‖ ^ 2) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  refine le_trans (prob_mono fun ω h => ?_) (crossings_tail D hK T j)
  by_contra hc
  push Not at hc
  obtain ⟨hs, hbig⟩ := h
  have hn := norm_Ss_le D hK hc
  rw [Ss_eq_sum D hs] at hn
  have hC := D.C_pos
  have h0 : 0 ≤ 3 * C * j * √K := by positivity
  have := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow, sq_sqrt hK.le] at this
  linarith

/-! ### The union over levels -/

/-- The number of levels `K = η 2^i` used: `m = lev(T C_M²/η) + 1`. -/
def crossLevels (η CM : ℝ) (T : ℕ) : ℕ := lev (T * CM ^ 2 / η) + 1

/-- **(B4.2.10)**: `P(18C²j²(Σ_{[k₀,τ)} μ² + η) < ‖Σ_{[k₀,τ)} ξ‖²) ≤ (m+1) · 2 · 2^{−j}`. -/
theorem crossing (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) {η : ℝ} (hη : 0 < η) (j : ℕ) :
    F.prob (fun ω => 18 * C ^ 2 * j ^ 2 * (∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2 + η) <
      ‖∑ t ∈ Ico k₀ (τ ω), ξ t ω‖ ^ 2) ≤
        (crossLevels η CM T + 1) * (2 * (1 / 2 : ℝ) ^ j) := by
  classical
  set m := crossLevels η CM T
  calc _ ≤ F.prob (fun ω => ∃ i ∈ range (m + 1), ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2 ≤ η * 2 ^ i ∧
          9 * C ^ 2 * j ^ 2 * (η * 2 ^ i) < ‖∑ t ∈ Ico k₀ (τ ω), ξ t ω‖ ^ 2) := by
        refine prob_mono fun ω h => ?_
        set s := ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2
        have hs0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
        have hsT : s ≤ T * CM ^ 2 := by
          calc s ≤ ∑ _t ∈ Ico k₀ (τ ω), CM ^ 2 := sum_le_sum fun t ht => by
                obtain ⟨h1, h2⟩ := mem_Ico.1 ht
                exact pow_le_pow_left₀ (D.μ_nonneg t ω h1 h2) (D.μ_le t ω h1 h2) 2
            _ = ((Ico k₀ (τ ω)).card : ℝ) * CM ^ 2 := by rw [sum_const, nsmul_eq_mul]
            _ ≤ T * CM ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have : (Ico k₀ (τ ω)).card ≤ T := by
                  rw [Nat.card_Ico]; have := D.le_T ω; omega
                exact_mod_cast this
        have hex : ∃ i, s ≤ η * 2 ^ i := by
          refine ⟨m, hsT.trans ?_⟩
          have h1 := lt_two_pow_lev_succ (T * CM ^ 2 / η)
          rw [div_lt_iff₀ hη] at h1
          simp only [m, crossLevels]
          linarith
        have hmin := Nat.find_spec hex
        have hle : Nat.find hex ≤ m := Nat.find_min' hex (by
          have h1 := lt_two_pow_lev_succ (T * CM ^ 2 / η)
          rw [div_lt_iff₀ hη] at h1
          simp only [m, crossLevels]
          linarith)
        refine ⟨Nat.find hex, mem_range.2 (Nat.lt_succ_of_le hle), hmin, lt_of_le_of_lt ?_ h⟩
        have hC2 : 0 ≤ C ^ 2 * (j : ℝ) ^ 2 := by positivity
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
        · rw [h0, pow_zero, mul_one]
          nlinarith
        · have hlt : ¬ s ≤ η * 2 ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
          push Not at hlt
          have e : η * (2 : ℝ) ^ Nat.find hex = 2 * (η * 2 ^ (Nat.find hex - 1)) := by
            rw [← mul_assoc, mul_comm 2 η, mul_assoc, ← pow_succ']
            congr 2; omega
          rw [e]
          nlinarith
    _ ≤ ∑ i ∈ range (m + 1), F.prob (fun ω => ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ 2 ≤ η * 2 ^ i ∧
          9 * C ^ 2 * j ^ 2 * (η * 2 ^ i) < ‖∑ t ∈ Ico k₀ (τ ω), ξ t ω‖ ^ 2) :=
        prob_exists_le _ _
    _ ≤ ∑ _i ∈ range (m + 1), 2 * (1 / 2 : ℝ) ^ j :=
        sum_le_sum fun i _ => cross_fixed D (by positivity) j
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **(B4.2.10) for all deterministic starts at once**. -/
theorem crossing_union {τ : ℕ → Ω → ℕ} (D : ∀ k₀, CrossData 𝕜 F T (τ k₀) k₀ ξ μ C CM) {η : ℝ}
    (hη : 0 < η) (j : ℕ) :
    F.prob (fun ω => ∃ k₀ ∈ range T,
      18 * C ^ 2 * j ^ 2 * (∑ t ∈ Ico k₀ (τ k₀ ω), μ t ω ^ 2 + η) <
        ‖∑ t ∈ Ico k₀ (τ k₀ ω), ξ t ω‖ ^ 2) ≤
      T * ((crossLevels η CM T + 1) * (2 * (1 / 2 : ℝ) ^ j)) := by
  refine (prob_exists_le _ _).trans ?_
  refine (sum_le_sum fun k₀ _ => crossing (D k₀) hη j).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- `m ≤ log₂(T C_M²/η) + 1`. -/
lemma crossLevels_le {η CM : ℝ} {T : ℕ} (h : 1 ≤ T * CM ^ 2 / η) :
    (crossLevels η CM T : ℝ) ≤ logb 2 (T * CM ^ 2 / η) + 1 := by
  unfold crossLevels; push_cast; linarith [lev_le_logb h]

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
