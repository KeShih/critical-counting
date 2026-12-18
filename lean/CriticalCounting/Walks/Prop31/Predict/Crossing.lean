import CriticalCounting.Walks.Prop31.Predict.RawWords
import CriticalCounting.Walks.Prop31.Predict.Predict
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Walks paper §9.2: crossings of the centred corrected sum (blueprint B4.2.10, fixed level)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> The centered corrected summands are martingale differences of norm `O(M_t)`. Stop before their
> predictable sum `Σ M_t²` would exceed `K`. From every surviving prefix, orthogonality gives
> expected squared displacement at any further stop at most `CK`. A crossing of `C'√K` therefore
> costs probability at most `1/2` and overshoots by `O(√K)`. Restart and take a union over dyadic
> `δ² ≤ K ≤ CH`. The squared centered sum is `⪯ Σ M_t² + δ` off the same exceptional mass.

Blueprint B4.2.10 (A-mart): `ξ_t` (`k_0 ≤ t < τ`) `ℱ_{t+1}`-measurable vectors in a Hilbert space with
`E[ξ_t | ℱ_t] = 0`, `‖ξ_t‖ ≤ C μ_t`, `μ_t ≤ C_M` `ℱ_t`-measurable. Outside probability `≤ CL²2^{−L⁴}`:
`‖Σ_{t=k_0}^{τ−1} ξ_t‖² ≤ CL⁸(Σ_{t=k_0}^{τ−1} μ_t² + δ²)`. Proof: `ρ_K` = first `t` with
`Σ_{k_0 ≤ t' ≤ t} μ_{t'}² > K`; stopped sum `S_t`; crossings of `2C√K` from the last anchor have
conditional probability `≤ 1/4`; overshoot `≤ C√K`; union over dyadic `K`.

## This file: definitions and pointwise facts for one level `K`

(The supermartingale argument and the theorems `cross_fixed`, `crossing` are in `CrossingMain.lean`.)

For the stopped increments `ξ'_t = 1[t active] ξ_t` (`active`: `k₀ ≤ t < τ` and
`Σ_{k₀ ≤ t' ≤ t} μ_{t'}² ≤ K`), partial sums `S_t`, anchors `A_t` and crossing counts `N_t`
(`anc`: a crossing at `t+1` when `‖S_{t+1} − A_t‖ ≥ 2C√K`; then `A_{t+1} = S_{t+1}`), the process
`X_t = 2^{N_t} (‖S_t − A_t‖² + C²(K − Σ_{t'<t} μ'_{t'}²) + C²K)` is a nonnegative supermartingale
(`X_step`), with `X_0 = 2C²K` and `X_T ≥ 2^{N_T} C²K`. Hence `E[2^{N_T}] ≤ 2` and
`P(N_T ≥ j) ≤ 2·2^{−j}` (`crossings_tail`). Off that event `‖S_T‖ ≤ 3Cj√K` (`norm_Ss_le`), and
`S_T = Σ_{[k₀,τ)} ξ_t` whenever `Σ_{[k₀,τ)} μ_t² ≤ K`:

* `cross_fixed` (in `CrossingMain.lean`): `P(Σ_{[k₀,τ)} μ² ≤ K ∧ 9C²j²K < ‖Σ_{[k₀,τ)} ξ‖²) ≤ 2·2^{−j}`.

Here: `sum_re_inner_eq_zero` (orthogonality of martingale differences to `ℱ_t`-measurable vectors),
`markov_le`, the definitions `cum`, `Act`, `xs`, `ms`, `Ss`, `anc`, `bud`, `Xp`, the hypotheses
`CrossData`, measurability, and the invariants `anc_inv` (`‖S_t − A_t‖ < 2C√K`,
`‖A_t‖ ≤ 3C√K N_t`). This replaces the paper's restarts by an exponential supermartingale in the number of crossings
(same geometric tail: each crossing costs a factor `1/2`). The union over `K` is `CrossingMain.lean`.

## Deviations

* Vectors in any inner product space over `ℝ` or `ℂ` (`RCLike 𝕜`); martingale differences in the
  test-function sense (`IsMartDiff`), required for `t < T` only.
* Threshold `2C√K`, crossing factor `1/2` (instead of `1/4` per restart), explicit constants.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real RCLike

namespace CriticalCounting.Walks.Prop31.Predict

namespace FinFilt

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [Fintype Ω] {F : FinFilt Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ### Orthogonality and Markov -/

/-- **Orthogonality**: a martingale difference at `t` is orthogonal to every `ℱ_t`-measurable vector,
`E[h · re⟪v, ξ⟫] = 0` for `ℱ_t`-measurable `h, v`. -/
theorem sum_re_inner_eq_zero {t : ℕ} {ξ : Ω → E} (hξ : IsMartDiff 𝕜 F t ξ) {h : Ω → ℝ}
    (hh : F.Meas t h) {v : Ω → E} (hv : F.Meas t v) :
    ∑ ω, F.p ω * h ω * re (inner 𝕜 (v ω) (ξ ω)) = 0 := by
  classical
  set I := univ.image v
  have hsplit : ∀ ω, F.p ω * h ω * re (inner 𝕜 (v ω) (ξ ω)) =
      ∑ u ∈ I, (if v ω = u then F.p ω * h ω * re (inner 𝕜 u (ξ ω)) else 0) := by
    intro ω
    rw [sum_ite_eq I (v ω) (fun u => F.p ω * h ω * re (inner 𝕜 u (ξ ω))),
      if_pos (mem_image_of_mem v (mem_univ ω))]
  rw [sum_congr rfl fun ω _ => hsplit ω, sum_comm]
  refine sum_eq_zero fun u _ => ?_
  have hz := hξ.2 (fun ω => h ω * if v ω = u then 1 else 0)
    (hh.mul (hv.comp fun x => if x = u then (1 : ℝ) else 0))
  have : ∑ ω, (if v ω = u then F.p ω * h ω * re (inner 𝕜 u (ξ ω)) else 0) =
      re (inner 𝕜 u (∑ ω, ((F.p ω * (h ω * if v ω = u then 1 else 0) : ℝ) : 𝕜) • ξ ω)) := by
    rw [inner_sum, map_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [inner_smul_right, re_ofReal_mul]
    split_ifs <;> ring
  rw [this, hz, inner_zero_right, map_zero]

/-- Markov's inequality, non-strict form. -/
lemma markov_le {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {x : ℝ} (hx : 0 < x) :
    F.prob (fun ω => x ≤ f ω) ≤ F.E f / x := by
  classical
  rw [prob_eq_E, le_div_iff₀ hx, mul_comm, ← E_const_mul]
  refine E_mono fun ω => ?_
  split_ifs with h
  · linarith
  · rw [mul_zero]; exact hf ω

/-! ### The stopped process at level `K` -/

section Defs

variable (τ : Ω → ℕ) (k₀ : ℕ) (ξ : ℕ → Ω → E) (μ : ℕ → Ω → ℝ) (C K : ℝ)

/-- `Σ_{k₀ ≤ t' ≤ t} μ_{t'}²`. -/
def cum (t : ℕ) (ω : Ω) : ℝ := ∑ t' ∈ Ico k₀ (t + 1), μ t' ω ^ 2

/-- `t` is active: `k₀ ≤ t < τ` and the cumulative `μ²` through `t` is `≤ K` (`t < ρ_K`). -/
def Act (t : ℕ) (ω : Ω) : Prop := k₀ ≤ t ∧ t < τ ω ∧ cum k₀ μ t ω ≤ K

open Classical in
/-- The stopped increment `ξ'_t`. -/
def xs (t : ℕ) (ω : Ω) : E := if Act τ k₀ μ K t ω then ξ t ω else 0

open Classical in
/-- The stopped `μ'_t`. -/
def ms (t : ℕ) (ω : Ω) : ℝ := if Act τ k₀ μ K t ω then μ t ω else 0

/-- The stopped partial sum `S_t = Σ_{t' < t} ξ'_{t'}`. -/
def Ss (t : ℕ) (ω : Ω) : E := ∑ t' ∈ range t, xs τ k₀ ξ μ K t' ω

open Classical in
/-- Anchor and number of crossings: a crossing at `t + 1` if `‖S_{t+1} − A_t‖ ≥ 2C√K`. -/
def anc : ℕ → Ω → E × ℕ
  | 0, _ => (0, 0)
  | t + 1, ω =>
    if 2 * C * √K ≤ ‖Ss τ k₀ ξ μ K (t + 1) ω - (anc t ω).1‖ then
      (Ss τ k₀ ξ μ K (t + 1) ω, (anc t ω).2 + 1)
    else anc t ω

/-- The remaining budget `C²(K − Σ_{t'<t} μ'_{t'}²)`. -/
def bud (t : ℕ) (ω : Ω) : ℝ := C ^ 2 * (K - ∑ t' ∈ range t, ms τ k₀ μ K t' ω ^ 2)

/-- The supermartingale `X_t = 2^{N_t}(‖S_t − A_t‖² + budget + C²K)`. -/
def Xp (t : ℕ) (ω : Ω) : ℝ :=
  2 ^ (anc τ k₀ ξ μ C K t ω).2 *
    (‖Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1‖ ^ 2 + bud τ k₀ μ C K t ω + C ^ 2 * K)

end Defs

variable (𝕜) in
/-- The hypotheses of the crossing lemma. -/
structure CrossData (F : FinFilt Ω) (T : ℕ) (τ : Ω → ℕ) (k₀ : ℕ) (ξ : ℕ → Ω → E)
    (μ : ℕ → Ω → ℝ) (C CM : ℝ) : Prop where
  stop : F.IsStop τ
  le_T : ∀ ω, τ ω ≤ T
  mart : ∀ t, t < T → IsMartDiff 𝕜 F t (ξ t)
  μ_meas : ∀ t, F.Meas t (μ t)
  μ_nonneg : ∀ t ω, k₀ ≤ t → t < τ ω → 0 ≤ μ t ω
  μ_le : ∀ t ω, k₀ ≤ t → t < τ ω → μ t ω ≤ CM
  ξ_le : ∀ t ω, k₀ ≤ t → t < τ ω → ‖ξ t ω‖ ≤ C * μ t ω
  C_pos : 0 < C

variable {T : ℕ} {τ : Ω → ℕ} {k₀ : ℕ} {ξ : ℕ → Ω → E} {μ : ℕ → Ω → ℝ} {C CM K : ℝ}

/-! ### Measurability -/

lemma cum_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) : F.Meas t (cum k₀ μ t) :=
  meas_sum _ fun t' ht' => ((D.μ_meas t').mono (t := t)
    (by have := (mem_Ico.1 ht').2; omega)).comp (fun x => x ^ 2)

lemma act_iff (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) {t : ℕ} {ω ω' : Ω} (h : F.same t ω ω') :
    Act τ k₀ μ K t ω ↔ Act τ k₀ μ K t ω' := by
  unfold Act
  rw [D.stop.lt_iff h, cum_meas D t ω ω' h]

lemma act_lt (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) {t : ℕ} {ω : Ω} (h : Act τ k₀ μ K t ω) :
    t < T := lt_of_lt_of_le h.2.1 (D.le_T ω)

lemma xs_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) :
    F.Meas (t + 1) (xs τ k₀ ξ μ K t) := by
  classical
  intro ω ω' h
  have h' : F.same t ω ω' := F.same_mono t (t + 1) ω ω' (Nat.le_succ t) h
  unfold xs
  by_cases ha : Act τ k₀ μ K t ω
  · rw [if_pos ha, if_pos ((act_iff D h').1 ha)]
    exact (D.mart t (act_lt D ha)).1 ω ω' h
  · rw [if_neg ha, if_neg (fun ha' => ha ((act_iff D h').2 ha'))]

lemma ms_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) : F.Meas t (ms τ k₀ μ K t) := by
  classical
  exact meas_ite (fun ω ω' h => act_iff D h) (D.μ_meas t) (meas_const _ _)

lemma Ss_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) : F.Meas t (Ss τ k₀ ξ μ K t) :=
  meas_sum (range t) fun t' ht' => (xs_meas (K := K) D t').mono (t := t)
    (by have := mem_range.1 ht'; omega)

lemma anc_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) :
    F.Meas t (anc τ k₀ ξ μ C K t) := by
  induction t with
  | zero => intro ω ω' _; rfl
  | succ t ih =>
    intro ω ω' h
    have h' : F.same t ω ω' := F.same_mono t (t + 1) ω ω' (Nat.le_succ t) h
    simp only [anc]
    rw [Ss_meas D (t + 1) ω ω' h, ih ω ω' h']

lemma bud_meas (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) : F.Meas t (bud τ k₀ μ C K t) :=
  (meas_sum (range t) fun t' ht' => ((ms_meas (K := K) D t').mono (t := t)
    (by have := mem_range.1 ht'; omega)).comp (fun x => x ^ 2)).comp (fun x => C ^ 2 * (K - x))

/-! ### Pointwise facts -/

lemma Ss_succ (t : ℕ) (ω : Ω) :
    Ss τ k₀ ξ μ K (t + 1) ω = Ss τ k₀ ξ μ K t ω + xs τ k₀ ξ μ K t ω := sum_range_succ _ _

lemma sum_ms_sq_le (hK : 0 ≤ K) (t : ℕ) (ω : Ω) :
    ∑ t' ∈ range t, ms τ k₀ μ K t' ω ^ 2 ≤ K := by
  classical
  induction t with
  | zero => simpa using hK
  | succ t ih =>
    by_cases ha : Act τ k₀ μ K t ω
    · calc ∑ t' ∈ range (t + 1), ms τ k₀ μ K t' ω ^ 2
          ≤ ∑ t' ∈ range (t + 1), (if k₀ ≤ t' then μ t' ω ^ 2 else 0) :=
            sum_le_sum fun t' _ => by
              unfold ms
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd h1.1 h2
              · rw [zero_pow two_ne_zero]; exact sq_nonneg _
              · simp
        _ = cum k₀ μ t ω := by
            rw [← sum_filter]
            unfold cum
            congr 1
            ext t'; simp only [mem_filter, mem_range, mem_Ico]; omega
        _ ≤ K := ha.2.2
    · rw [sum_range_succ]
      have h0 : ms τ k₀ μ K t ω = 0 := by unfold ms; rw [if_neg ha]
      rw [h0]
      simpa using ih

lemma bud_nonneg (hK : 0 ≤ K) (t : ℕ) (ω : Ω) : 0 ≤ bud τ k₀ μ C K t ω :=
  mul_nonneg (sq_nonneg C) (by linarith [sum_ms_sq_le (τ := τ) (k₀ := k₀) (μ := μ) hK t ω])

lemma bud_le (t : ℕ) (ω : Ω) : bud τ k₀ μ C K t ω ≤ C ^ 2 * K := by
  unfold bud
  have : 0 ≤ ∑ t' ∈ range t, ms τ k₀ μ K t' ω ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg C]

lemma bud_succ (t : ℕ) (ω : Ω) :
    bud τ k₀ μ C K (t + 1) ω = bud τ k₀ μ C K t ω - C ^ 2 * ms τ k₀ μ K t ω ^ 2 := by
  unfold bud; rw [sum_range_succ]; ring

lemma xs_sq_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) (ω : Ω) :
    ‖xs τ k₀ ξ μ K t ω‖ ^ 2 ≤ C ^ 2 * ms τ k₀ μ K t ω ^ 2 := by
  classical
  unfold xs ms
  split_ifs with ha
  · have h0 := D.μ_nonneg t ω ha.1 ha.2.1
    have h1 := D.ξ_le t ω ha.1 ha.2.1
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · simp

lemma ms_le_sqrt (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) (ω : Ω) :
    ms τ k₀ μ K t ω ≤ √K ∧ 0 ≤ ms τ k₀ μ K t ω := by
  classical
  unfold ms
  split_ifs with ha
  · have h0 := D.μ_nonneg t ω ha.1 ha.2.1
    refine ⟨?_, h0⟩
    rw [show μ t ω = √(μ t ω ^ 2) by rw [sqrt_sq h0]]
    refine sqrt_le_sqrt (le_trans ?_ ha.2.2)
    unfold cum
    exact single_le_sum (f := fun t' => μ t' ω ^ 2) (fun _ _ => sq_nonneg _)
      (mem_Ico.2 ⟨ha.1, Nat.lt_succ_self t⟩)
  · exact ⟨sqrt_nonneg _, le_rfl⟩

lemma norm_xs_le (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (t : ℕ) (ω : Ω) :
    ‖xs τ k₀ ξ μ K t ω‖ ≤ C * √K := by
  have h := xs_sq_le (K := K) D t ω
  obtain ⟨h1, h2⟩ := ms_le_sqrt (K := K) D t ω
  have hC := D.C_pos
  have : ‖xs τ k₀ ξ μ K t ω‖ ^ 2 ≤ (C * √K) ^ 2 := by
    refine h.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) (sq_nonneg C)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- Invariant: `‖S_t − A_t‖ < 2C√K` and `‖A_t‖ ≤ 3C√K · N_t`. -/
lemma anc_inv (D : CrossData 𝕜 F T τ k₀ ξ μ C CM) (hK : 0 < K) (t : ℕ) (ω : Ω) :
    ‖Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1‖ < 2 * C * √K ∧
      ‖(anc τ k₀ ξ μ C K t ω).1‖ ≤ 3 * C * √K * (anc τ k₀ ξ μ C K t ω).2 := by
  classical
  have hC := D.C_pos
  have hs : 0 < √K := sqrt_pos.2 hK
  induction t with
  | zero =>
    simp only [anc, Ss, range_zero, sum_empty, sub_zero, norm_zero, Nat.cast_zero, mul_zero]
    exact ⟨by positivity, le_rfl⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [anc]
    split_ifs with hc
    · refine ⟨by simp; positivity, ?_⟩
      rw [Ss_succ]
      have hx := norm_xs_le (K := K) D t ω
      calc ‖Ss τ k₀ ξ μ K t ω + xs τ k₀ ξ μ K t ω‖
          ≤ ‖(anc τ k₀ ξ μ C K t ω).1‖ + ‖Ss τ k₀ ξ μ K t ω - (anc τ k₀ ξ μ C K t ω).1‖ +
              ‖xs τ k₀ ξ μ K t ω‖ := by
            have := norm_add_le (Ss τ k₀ ξ μ K t ω) (xs τ k₀ ξ μ K t ω)
            have := norm_le_norm_add_norm_sub' (Ss τ k₀ ξ μ K t ω) (anc τ k₀ ξ μ C K t ω).1
            linarith
        _ ≤ _ := by push_cast; nlinarith
    · exact ⟨not_le.1 hc, ih2⟩

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
