import CritFPTAS.citnDefsNodes

/-!
# citn node `clip_tail` (Node CN-C1: contact.md Lemma 6, clipping tail)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.clip_tail` (v1); its
type is `P_clip_tail` (`citnDefsNodes.lean`).  Proved here as `N.clip_tail : P_clip_tail` and, with
the frozen binders written out verbatim, as `N.clip_tail_proof`.  `may_assume` is empty; no other
node is used.

Source (contact.md Lemma 6): "Suppose `4 log(1+θ) ≤ c`, where `(c, C)` are the constants of
`intersection_exp_moment` / `hs_bound` … Then `‖K − K₀‖²_HS ≤ C(n+1)^C e^{−cJ₀/2}` and
`‖K‖²_HS ≤ C(n+1)^C`" (per dart; "Sum over darts for the global statement", contact.check.md §2).

## Proof

The constants `(c, C)` are those of the root theorem (I12) `CritFPTAS.intersection_exp_moment`.
Write `N = |D(q) ∩ D(q')|` and `M = |sites(q) ∩ sites(q')|`, so `N ≤ M`
(`I4.card_typeSet_inter_le`).  Since `4 log(1+θ) ≤ c`, `(1+θ)^{2N} = e^{2N log(1+θ)} ≤ e^{cN/2}`;
if moreover `J ≤ N` then `cN/2 ≤ cM − cJ/2`, so `(1+θ)^{2N} ≤ e^{cM} e^{−cJ/2}`
(`clip_tail_pow_le`).  `(K − K₀)(q,q')` vanishes unless `N > J` and is then `K(q,q')`, which is
`(1+θ)^N` or `0`; `K(q,q')²  ≤ e^{cM}` always (`clip_tail_diff_sq`, `clip_tail_kf_sq`).  Since
`lm q · lm q' = 1{q, q' live} mass²`, the Hilbert–Schmidt sum is at most `e^{−cJ/2}` (resp. `1`)
times the (I12) sum, which is `≤ C(n+1)^C` (`clip_tail_sum_le`, `clip_tail_term`).  The factor
`N_D = |Option V × V|` is `≥ 1` when `V` is nonempty; when `V` is empty no word is live (a live run
has a current vertex), so both sides are `0`.  The proof does not use the block-diagonal
structure over end darts: the global bound is obtained directly (it is stronger by the factor
`N_D`).

## Reuse

`CritFPTAS.intersection_exp_moment` (root `IntegI12`, its `(c, C)`), `CritFPTAS.I4.card_typeSet_inter_le`
(`IntegT4Sub`); the exponential/log steps copied from the proof of `CritFPTAS.I4.hs_bound`
(`Real.exp_log`, `Real.exp_nat_mul`, `Real.exp_le_exp`, `Real.log_nonneg`); Mathlib
`Finset.sum_le_sum`, `Finset.sum_mul`, `mul_le_mul_of_nonneg_left/right`, `Real.exp_add`,
`isEmpty_or_nonempty`, `Fintype.card_pos`, `Nat.one_le_cast`, `le_mul_of_one_le_left`.
-/

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN

variable {d : ℕ}

/-- The exponential bound on one kernel entry: if `4 log(1+θ) ≤ c`, `N ≤ M` and `J ≤ N`, then
`((1+θ)^N)² ≤ e^{cM} e^{−cJ/2}`. -/
theorem clip_tail_pow_le {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hθc : 4 * Real.log (1 + θ) ≤ c)
    {N M J : ℕ} (hNM : N ≤ M) (hJN : J ≤ N) :
    ((1 + θ) ^ N) ^ 2 ≤ Real.exp (c * (M : ℝ)) * Real.exp (-(c * (J : ℝ) / 2)) := by
  rw [← Real.exp_add, ← pow_mul, ← Real.exp_log (show (0 : ℝ) < 1 + θ by linarith),
    ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hlog : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hJN' : (J : ℝ) ≤ (N : ℝ) := by exact_mod_cast hJN
  have h1 : (N : ℝ) * (4 * Real.log (1 + θ)) ≤ (N : ℝ) * c :=
    mul_le_mul_of_nonneg_left hθc (Nat.cast_nonneg N)
  have h2 : c * (J : ℝ) ≤ c * (N : ℝ) := mul_le_mul_of_nonneg_left hJN' hc.le
  have h3 : c * (N : ℝ) ≤ c * (M : ℝ) := mul_le_mul_of_nonneg_left hNM' hc.le
  push_cast
  linarith

/-- The case `J = 0` of `clip_tail_pow_le`: `((1+θ)^N)² ≤ e^{cM} · 1`. -/
theorem clip_tail_pow_le_one {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c)
    (hθc : 4 * Real.log (1 + θ) ≤ c) {N M : ℕ} (hNM : N ≤ M) :
    ((1 + θ) ^ N) ^ 2 ≤ Real.exp (c * (M : ℝ)) * 1 := by
  have h := clip_tail_pow_le (J := 0) hθ hc hθc hNM (Nat.zero_le N)
  rwa [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero] at h

section Walk

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `(K − K₀)(q,q')² ≤ e^{c|sites(q) ∩ sites(q')|} e^{−cJ/2}`. -/
theorem clip_tail_diff_sq (P : DirectedProblem V d) {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c)
    (hθc : 4 * Real.log (1 + θ) ≤ c) (J : ℕ) {s : ℕ} (q q' : Word d s) :
    (Kf P θ q q' - K0 P θ J q q') ^ 2 ≤
      Real.exp (c * ((P.departSites q ∩ P.departSites q').card : ℝ)) *
        Real.exp (-(c * (J : ℝ) / 2)) := by
  have hk := I4.card_typeSet_inter_le P q q'
  unfold K0
  split_ifs with hN
  · rw [sub_self, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero]
    unfold Kf
    split_ifs
    · exact clip_tail_pow_le hθ hc hθc hk (by omega)
    · rw [zero_pow two_ne_zero]
      positivity

/-- `K(q,q')² ≤ e^{c|sites(q) ∩ sites(q')|} · 1`. -/
theorem clip_tail_kf_sq (P : DirectedProblem V d) {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c)
    (hθc : 4 * Real.log (1 + θ) ≤ c) {s : ℕ} (q q' : Word d s) :
    Kf P θ q q' ^ 2 ≤ Real.exp (c * ((P.departSites q ∩ P.departSites q').card : ℝ)) * 1 := by
  have hk := I4.card_typeSet_inter_le P q q'
  unfold Kf
  split_ifs
  · exact clip_tail_pow_le_one hθ hc hθc hk
  · rw [zero_pow two_ne_zero]
    positivity

omit [Fintype V] in
/-- One term of the Hilbert–Schmidt sum against one term of the (I12) sum (the latter given by
its two branches, so that no decidability instance is fixed here). -/
theorem clip_tail_term (P : DirectedProblem V d) {s : ℕ} (q q' : Word d s) {A E X F : ℝ}
    (hA : A ^ 2 ≤ X * E) (hF : P.live q ∧ P.live q' → F = mass d s * mass d s * X)
    (hF0 : ¬(P.live q ∧ P.live q') → F = 0) :
    lm P q * lm P q' * A ^ 2 ≤ F * E := by
  have hm : 0 ≤ mass d s := by unfold mass; positivity
  unfold lm
  by_cases h1 : P.live q
  · by_cases h2 : P.live q'
    · rw [if_pos h1, if_pos h2, hF ⟨h1, h2⟩]
      calc mass d s * mass d s * A ^ 2 ≤ mass d s * mass d s * (X * E) :=
            mul_le_mul_of_nonneg_left hA (mul_nonneg hm hm)
        _ = mass d s * mass d s * X * E := by ring
    · rw [if_neg h2, hF0 (fun h => h2 h.2)]
      simp
  · rw [if_neg h1, hF0 (fun h => h1 h.1)]
    simp

omit [Fintype V] in
/-- With `V` empty no word is live, so the live measure vanishes. -/
theorem clip_tail_lm_eq_zero [IsEmpty V] (P : DirectedProblem V d) {s : ℕ} (w : Word d s) :
    lm P w = 0 := by
  unfold lm
  split_ifs with hw
  · exfalso
    unfold DirectedProblem.live at hw
    cases hr : P.run w with
    | none => rw [hr] at hw; simp at hw
    | some st => exact IsEmpty.false st.cur
  · rfl

end Walk

/-- Termwise comparison of a Hilbert–Schmidt sum with a double sum. -/
theorem clip_tail_sum_le {ι : Type*} [Fintype ι] (μ : ι → ℝ) (A F : ι → ι → ℝ) {E B : ℝ}
    (hE : 0 ≤ E) (hF : ∑ p, ∑ q, F p q ≤ B) (h : ∀ p q, μ p * μ q * A p q ^ 2 ≤ F p q * E) :
    hsSq μ A ≤ B * E := by
  unfold hsSq
  calc ∑ p, ∑ q, μ p * μ q * A p q ^ 2 ≤ ∑ p, ∑ q, F p q * E :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q
    _ = (∑ p, ∑ q, F p q) * E := by simp only [Finset.sum_mul]
    _ ≤ B * E := mul_le_mul_of_nonneg_right hF hE

/-- **Node CN-C1 (contact.md Lemma 6, clipping tail), global form**, with the frozen binders
written out verbatim.  Source: "Suppose `4 log(1+θ) ≤ c`, where `(c, C)` are the constants of
`intersection_exp_moment` / `hs_bound` … Then `‖K − K₀‖²_HS ≤ C(n+1)^C e^{−cJ₀/2}` and
`‖K‖²_HS ≤ C(n+1)^C`" (per dart; "Sum over darts for the global statement", contact.check.md §2). -/
theorem clip_tail_proof {d : ℕ} (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (θ : ℝ), 0 ≤ θ →
      4 * Real.log (1 + θ) ≤ c → ∀ (s J : ℕ),
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C *
              Real.exp (-(c * J / 2)) ∧
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C := by
  obtain ⟨c, C, hc, hC, h12⟩ := intersection_exp_moment hd
  refine ⟨c, C, hc, hC, fun V _ _ P θ hθ hθc s J => ?_⟩
  have hS := h12 V P (Fintype.card V) le_rfl s s
  -- the two bounds without the factor `N_D`
  have hT : hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') ≤
      C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-(c * J / 2)) :=
    clip_tail_sum_le (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') _
      (Real.exp_pos _).le hS fun q q' =>
        clip_tail_term P q q' (clip_tail_diff_sq P hθ hc hθc J q q')
          (fun h => if_pos h) (fun h => if_neg h)
  have hK : hsSq (lm P) (fun q q' : Word d s => Kf P θ q q') ≤
      C * ((Fintype.card V : ℝ) + 1) ^ C * 1 :=
    clip_tail_sum_le (lm P) (fun q q' : Word d s => Kf P θ q q') _ zero_le_one hS fun q q' =>
      clip_tail_term P q q' (clip_tail_kf_sq P hθ hc hθc q q')
        (fun h => if_pos h) (fun h => if_neg h)
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : ∀ A : Word d s → Word d s → ℝ, hsSq (lm P) A = 0 := fun A => by
      simp [hsSq, clip_tail_lm_eq_zero P]
    rw [h0, h0]
    exact ⟨by positivity, by positivity⟩
  · have h1 : (1 : ℝ) ≤ (Fintype.card (Option V × V) : ℝ) := Nat.one_le_cast.2 Fintype.card_pos
    refine ⟨?_, ?_⟩
    · calc hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q')
          ≤ C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-(c * J / 2)) := hT
        _ ≤ (Fintype.card (Option V × V) : ℝ) *
              (C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-(c * J / 2))) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = _ := by ring
    · calc hsSq (lm P) (fun q q' : Word d s => Kf P θ q q')
          ≤ C * ((Fintype.card V : ℝ) + 1) ^ C * 1 := hK
        _ ≤ (Fintype.card (Option V × V) : ℝ) * (C * ((Fintype.card V : ℝ) + 1) ^ C * 1) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = _ := by ring

/-- **Node CN-C1 `clip_tail`** in the node-file convention (design report §12.5.2):
`P_clip_tail` is literally the frozen type. -/
theorem clip_tail : P_clip_tail := @clip_tail_proof

end CritFPTAS.CITN.N
