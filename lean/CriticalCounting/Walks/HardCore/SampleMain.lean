import CriticalCounting.Walks.HardCore.SampleStep

/-!
# Walks/HardCore/SampleMain: the sample matches the moments of `µ_t`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Which moments suffice" and "Computing the sample" (`paper/critical-counting-walks.tex`
l. 238–241, 252–270):

> Use as tests the current cylinders of order at most `l` and the corresponding pulls from the
> next level, including the constant and its pulls. Match the expectation of every product of up
> to four tests under `µ_t` to within `ζ`.

> For any test product including liveness, take `R` to be its prescribed prefix positions. …
> Thus the product is a single coordinate of the indicated vector times a common function of the
> suffix of modulus at most one. Each compression changes its integral by at most `√(J_0/M)` by
> Cauchy–Schwarz. Compare the laws with successively longer compressed prefixes and exact
> continuations, averaging with the exact current dart masses. Thus `M ≥ (H+2)² J_0/ζ²`
> suffices. At the end discard dead paths without renormalizing.

## Main results

Write `R_s` for the rows after `s` steps (`runRows`), `ν_t = wfun (sample …).1` for the output
weights, and `µ_t = Hist.mu P s0 t`.

* `rowInv_runRows`, `mass_runRows_le`: positive weights, rows keyed by the current dart, total
  mass `≤ 1` at every step.
* **The hybrid argument** (`hybrid_le`): for a function `F` of the final word vanishing on dead
  words and, at every step, a coordinate functional of the prefix vectors (in the sense of
  `SampleFactor.lean`), `H_s = Phi R_s (E_suffix F)` satisfies `|H_s − H_0| ≤ s √J₀/√M`.
  (`H_0` integrates `F` against the exact law, `H_t` against the sample before discarding dead
  paths.)
* `sampleK_momentMatch`: for `4l ≤ k`, `0 < J₀`, `B_k(t+1) 2^d ≤ J₀` and `1 ≤ M`, every product of
  four tests has `|E_µ − E_ν| ≤ t √J₀/√M`.
* **`sample_momentMatch` (main theorem)**: with `k = 4l`, `J₀ = 2^d B_k(H+1)`, `t ≤ H`, `ζ > 0` and
  `M ≥ (H+2)² J₀/ζ²`: `MomentMatch P s0 t l µ_t ν_t ζ`.
* `sample_nonneg`, `sample_live` (`ν_t(w) ≠ 0 ⇒ w` live), `sample_mass_le_one`
  (`∑_w ν_t(w) ≤ 1`), `sample_pos` (every output weight is positive), `sample_out_live`.
* **`sample_exact`**: if the flag `unchanged` is `true` then `ν_t = µ_t` exactly.

## Deviations

* The bound actually proved is `t √(J₀/M)` (one compression per step `1, …, t`); the paper's
  `(H+2)` is an upper bound for `t` (we assume `t ≤ H`).  No `Good` hypothesis on the start state
  is needed.
* Hypotheses: `PortInj P` (to identify the computable process with `runF`), `0 < d`, `0 < ζ`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

variable (P : PortNumbering G d)

/-! ### Suffix expectations at the two ends -/

lemma sufE_self {t r : ℕ} (h : t + r = t) (F : Word d t → ℝ) (w : Word d t) :
    sufE h F w = F w := by
  have hr : r = 0 := by omega
  subst hr
  exact sufE_zero F w

lemma sufE_root {r t : ℕ} (h : 0 + r = t) (F : Word d t → ℝ) (w0 : Word d 0) :
    sufE h F w0 = ∑ x : Word d t, ((d : ℝ)⁻¹) ^ t * F x := by
  have hr : r = t := by omega
  subst hr
  exact sufE_of_zero F w0

lemma sufE_dead (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (G : Word d t → ℝ) {w : Word d s}
    (hw : P.runF s0 s w = none) :
    sufE h (fun x => liveR (P.runF s0 t x) * G x) w = 0 := by
  unfold sufE
  refine sum_eq_zero fun ω _ => ?_
  dsimp only
  rw [runF_cat, hw]
  simp [liveR]

/-! ### Invariants along the run -/

lemma runRows_succ (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M s : ℕ) :
    (runRows P s0 t k J0 M (s + 1)).1 = (stepRows P s0 t k J0 M (runRows P s0 t k J0 M s).1).1 :=
  rfl

lemma rowInv_init (s0 : HState V d) : RowInv P s0 (initRows s0) := by
  intro bL hbL wc hwc
  simp only [initRows, List.mem_singleton] at hbL
  subst hbL
  simp only [List.mem_singleton] at hwc
  subst hwc
  refine ⟨by norm_num, fun st h => ?_⟩
  simp only [PortNumbering.runF, Option.some.injEq] at h
  subst h
  rfl

theorem rowInv_runRows (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) : ∀ s, RowInv P s0 (runRows P s0 t k J0 M s).1
  | 0 => rowInv_init P s0
  | s + 1 => by
    rw [runRows_succ]
    exact rowInv_stepRows P hP hd s0 t k J0 hM (rowInv_runRows hP hd s0 t k J0 hM s)

lemma Phi_init (s0 : HState V d) (F : Word d 0 → ℝ) :
    Phi (initRows s0) F = F Fin.elim0 := by
  simp [Phi, Lsum, initRows]

theorem mass_runRows_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) : ∀ s, Phi (runRows P s0 t k J0 M s).1 (fun _ => 1) ≤ 1
  | 0 => by simp [runRows, Phi_init]
  | s + 1 => by
    rw [runRows_succ, Phi_stepRows_one P s0 t k J0 hM]
    exact (Phi_advance_one_le P hd s0 (rowInv_runRows P hP hd s0 t k J0 hM s)).trans
      (mass_runRows_le hP hd s0 t k J0 hM s)

/-! ### The hybrid argument -/

/-- **The hybrid argument.** Compare the laws with successively longer compressed prefixes and
exact continuations. -/
theorem hybrid_le (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t k : ℕ} {J0 : ℚ}
    (hJ : 0 < J0) (hkJ : (Bker k (t + 1) : ℝ) * 2 ^ d ≤ J0) {M : ℕ} (hM : 1 ≤ M)
    (T : Word d t → ℝ)
    (hT : ∀ (s : ℕ) (hs : s ≤ t) (β : Dart V d), ∃ u : EuclideanSpace ℝ (Idx V d s (t - s)),
      ‖u‖ ≤ 1 ∧ ∀ w : Word d s, (∀ st, P.runF s0 s w = some st → (st.x, st.inc) = β) →
        sufE (by omega : s + (t - s) = t) (fun x => liveR (P.runF s0 t x) * T x) w
          = √(J0 : ℝ) * ⟪vec P s0 k J0 β (t - s) w, u⟫) :
    ∀ s (hs : s ≤ t),
      |Phi (runRows P s0 t k J0 M s).1
          (sufE (by omega : s + (t - s) = t) (fun x => liveR (P.runF s0 t x) * T x))
        - Phi (runRows P s0 t k J0 M 0).1
          (sufE (by omega : 0 + (t - 0) = t) (fun x => liveR (P.runF s0 t x) * T x))|
      ≤ s * (√(J0 : ℝ) / √(M : ℝ))
  | 0, _ => by simp
  | s + 1, hs => by
    set F : Word d t → ℝ := fun x => liveR (P.runF s0 t x) * T x with hF
    have ih := hybrid_le hP hd s0 hJ hkJ hM T hT s (by omega)
    set R := (runRows P s0 t k J0 M s).1 with hR
    have hRinv : RowInv P s0 R := rowInv_runRows P hP hd s0 t k J0 hM s
    -- exact advance
    have hadv : Phi R (sufE (by omega : s + (t - s) = t) F)
        = Phi (advance P R) (sufE (by omega : (s + 1) + (t - (s + 1)) = t) F) := by
      rw [Phi_advance P hP s0 hRinv _ (fun w hw => sufE_dead P s0 _ T hw)]
      unfold Phi
      congr 1
      refine List.map_congr_left fun bL _ => ?_
      unfold Lsum
      congr 1
      refine List.map_congr_left fun wc _ => ?_
      rw [sufE_eq (by omega : s + (t - s) = t) (by omega : (s + 1) + (t - (s + 1)) = t)
        (by omega : t - s = t - (s + 1) + 1)]
    -- one compression step
    have hstep := stepRows_err P hP hd s0 t k hJ hM
      (hsJ := le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Bker_mono k (by omega : s + 2 ≤ t + 1)) (by positivity)) hkJ)
      hRinv (sufE (by omega : (s + 1) + (t - (s + 1)) = t) F) (hT (s + 1) hs)
    have hmass : Phi (advance P R) (fun _ => 1) ≤ 1 :=
      (Phi_advance_one_le P hd s0 hRinv).trans (mass_runRows_le P hP hd s0 t k J0 hM s)
    have hpos : 0 ≤ √(J0 : ℝ) / √(M : ℝ) := by positivity
    rw [runRows_succ]
    calc |Phi (stepRows P s0 t k J0 M R).1 (sufE _ F) - Phi (runRows P s0 t k J0 M 0).1 (sufE _ F)|
        ≤ |Phi (stepRows P s0 t k J0 M R).1 (sufE _ F) - Phi (advance P R) (sufE _ F)|
          + |Phi R (sufE _ F) - Phi (runRows P s0 t k J0 M 0).1 (sufE _ F)| := by
          rw [hadv]; exact abs_sub_le _ _ _
      _ ≤ 1 * (√(J0 : ℝ) / √(M : ℝ)) + s * (√(J0 : ℝ) / √(M : ℝ)) := by
          refine add_le_add (hstep.trans ?_) ih
          exact mul_le_mul_of_nonneg_right hmass hpos
      _ = ((s + 1 : ℕ) : ℝ) * (√(J0 : ℝ) / √(M : ℝ)) := by push_cast; ring

/-! ### The two ends -/

lemma sum_wfun {t : ℕ} (out : List (Word d t × ℚ)) (f : Word d t → ℝ) :
    ∑ w, wfun out w * f w = (out.map fun p => (p.2 : ℝ) * f p.1).sum := by
  induction out with
  | nil => simp [wfun]
  | cons q out ih =>
    have e : ∀ w, wfun (q :: out) w = (if q.1 = w then (q.2 : ℝ) else 0) + wfun out w := by
      intro w
      unfold wfun
      by_cases h : q.1 = w <;> simp [h]
    simp only [e, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp

lemma Lsum_filter_live (hP : PortInj P) (s0 : HState V d) {t : ℕ} (L : List (Item d t))
    (f : Word d t → ℝ) :
    ((L.filter fun wc => (runC P s0 t wc.1).isSome).map fun p => (p.2 : ℝ) * f p.1).sum
      = Lsum L (fun w => liveR (P.runF s0 t w) * f w) := by
  unfold Lsum
  induction L with
  | nil => simp
  | cons wc L ih =>
    rw [List.filter_cons, runC_eq P hP]
    by_cases h : (P.runF s0 t wc.1).isSome
    · simp [h, ih, liveR]
    · simp [h, ih, liveR]

/-- The output integrates `f` like the final rows integrate `liveR · f`. -/
theorem sum_sampleK (hP : PortInj P) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ)
    (f : Word d t → ℝ) :
    ∑ w, wfun (sampleK P s0 t k J0 M).1 w * f w
      = Phi (runRows P s0 t k J0 M t).1 (fun w => liveR (P.runF s0 t w) * f w) := by
  rw [sum_wfun]
  unfold sampleK Phi
  dsimp only
  rw [sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun bL _ => ?_
  exact Lsum_filter_live P hP s0 bL.2 f

lemma sum_mu_mul (s0 : HState V d) (t : ℕ) (f : Word d t → ℝ) :
    ∑ w, Hist.mu P s0 t w * f w = ∑ w, ((d : ℝ)⁻¹) ^ t * (liveR (P.runF s0 t w) * f w) := by
  refine sum_congr rfl fun w _ => ?_
  unfold Hist.mu liveR
  split_ifs <;> ring

/-! ### Moment matching -/

/-- **Moment matching, general parameters**: every product of four tests has
`|E_µ − E_ν| ≤ t √J₀ / √M`. -/
theorem sampleK_test4 (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l k : ℕ}
    (hlk : 4 * l ≤ k) {J0 : ℚ} (hJ : 0 < J0) (hkJ : (Bker k (t + 1) : ℝ) * 2 ^ d ≤ J0) {M : ℕ}
    (hM : 1 ≤ M) (a b a' b' : Test V d t l) :
    |∑ w, Hist.mu P s0 t w * (testVal P s0 a w * testVal P s0 b w
        * (testVal P s0 a' w * testVal P s0 b' w))
      - ∑ w, wfun (sampleK P s0 t k J0 M).1 w * (testVal P s0 a w * testVal P s0 b w
        * (testVal P s0 a' w * testVal P s0 b' w))|
      ≤ t * (√(J0 : ℝ) / √(M : ℝ)) := by
  set T : Word d t → ℝ := fun w => testVal P s0 a w * testVal P s0 b w
    * (testVal P s0 a' w * testVal P s0 b' w) with hT
  have hJ' : (0 : ℝ) < J0 := by exact_mod_cast hJ
  have hrep : ∀ (s : ℕ) (hs : s ≤ t) (β : Dart V d),
      ∃ u : EuclideanSpace ℝ (Idx V d s (t - s)), ‖u‖ ≤ 1 ∧ ∀ w : Word d s,
        (∀ st, P.runF s0 s w = some st → (st.x, st.inc) = β) →
          sufE (by omega : s + (t - s) = t) (fun x => liveR (P.runF s0 t x) * T x) w
            = √(J0 : ℝ) * ⟪vec P s0 k J0 β (t - s) w, u⟫ := by
    intro s hs β
    exact sufE_eq_inner P s0 (by omega : s + (t - s) = t) β hlk
      (fac_test4 P s0 (by omega : s + (t - s) = t) β a b a' b') hJ'
  have H := hybrid_le P hP hd s0 hJ hkJ hM T hrep t le_rfl
  have h0 : Phi (runRows P s0 t k J0 M 0).1
      (sufE (by omega : 0 + (t - 0) = t) (fun x => liveR (P.runF s0 t x) * T x))
      = ∑ w, Hist.mu P s0 t w * T w := by
    simp only [runRows]
    rw [Phi_init, sufE_root, sum_mu_mul]
  have ht : Phi (runRows P s0 t k J0 M t).1
      (sufE (by omega : t + (t - t) = t) (fun x => liveR (P.runF s0 t x) * T x))
      = ∑ w, wfun (sampleK P s0 t k J0 M).1 w * T w := by
    rw [sum_sampleK P hP]
    unfold Phi Lsum
    congr 1
    refine List.map_congr_left fun bL _ => ?_
    congr 1
    refine List.map_congr_left fun wc _ => ?_
    rw [sufE_self]
  rw [h0, ht, abs_sub_comm] at H
  exact H

/-- Moment matching for `sampleK` with general parameters. -/
theorem sampleK_momentMatch (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l k : ℕ}
    (hlk : 4 * l ≤ k) {J0 : ℚ} (hJ : 0 < J0) (hkJ : (Bker k (t + 1) : ℝ) * 2 ^ d ≤ J0) {M : ℕ}
    (hM : 1 ≤ M) {ζ : ℝ} (hζ : t * (√(J0 : ℝ) / √(M : ℝ)) ≤ ζ) :
    MomentMatch P s0 t l (Hist.mu P s0 t) (wfun (sampleK P s0 t k J0 M).1) ζ := by
  intro a b a' b'
  exact (sampleK_test4 P hP hd s0 hlk hJ hkJ hM a b a' b').trans hζ

/-- The paper's parameters suffice: `t √(J₀/M) ≤ ζ` for `M ≥ (H+2)² J₀/ζ²` and `t ≤ H`. -/
lemma param_ok {t H : ℕ} (htH : t ≤ H) {J0 : ℝ} (hJ : 0 < J0) {ζ : ℝ} (hζ : 0 < ζ) {M : ℕ}
    (hM : ((H : ℝ) + 2) ^ 2 * J0 / ζ ^ 2 ≤ M) : (t : ℝ) * (√J0 / √(M : ℝ)) ≤ ζ := by
  have hA : 0 < ((H : ℝ) + 2) ^ 2 * J0 / ζ ^ 2 := by positivity
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hA hM
  have hsq : ((H : ℝ) + 2) * √J0 / ζ ≤ √(M : ℝ) := by
    rw [show ((H : ℝ) + 2) * √J0 / ζ = √(((H : ℝ) + 2) ^ 2 * J0 / ζ ^ 2) by
      rw [Real.sqrt_div' _ (sq_nonneg ζ), Real.sqrt_sq hζ.le, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hM
  have hJs : 0 < √J0 := Real.sqrt_pos.mpr hJ
  have hMs : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hMpos
  have ht : (t : ℝ) ≤ H + 2 := by exact_mod_cast (by omega : t ≤ H + 2)
  rw [mul_div_assoc', div_le_iff₀ hMs]
  calc (t : ℝ) * √J0 ≤ ((H : ℝ) + 2) * √J0 := mul_le_mul_of_nonneg_right ht hJs.le
    _ = ζ * (((H : ℝ) + 2) * √J0 / ζ) := by field_simp
    _ ≤ ζ * √(M : ℝ) := mul_le_mul_of_nonneg_left hsq hζ.le

lemma one_le_M {H : ℕ} {J0 : ℝ} (hJ : 0 < J0) {ζ : ℝ} (hζ : 0 < ζ) {M : ℕ}
    (hM : ((H : ℝ) + 2) ^ 2 * J0 / ζ ^ 2 ≤ M) : 1 ≤ M := by
  have hA : 0 < ((H : ℝ) + 2) ^ 2 * J0 / ζ ^ 2 := by positivity
  have : (0 : ℝ) < M := lt_of_lt_of_le hA hM
  exact_mod_cast this

lemma Bker_le_J0 (k H t : ℕ) (htH : t ≤ H) :
    (Bker k (t + 1) : ℝ) * 2 ^ d ≤ ((J0 d k H : ℕ) : ℚ) := by
  unfold J0
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Bker_mono k (by omega)) (by positivity)

/-- **Main theorem (moment matching).** For tests of order `l` (`k = 4l`),
`J₀ = 2^d B_k(H + 1)`, `t ≤ H`, `ζ > 0` and `M ≥ (H + 2)² J₀/ζ²`, the sample `ν_t` matches the
expectation of every product of four tests under `µ_t` to within `ζ`. -/
theorem sample_momentMatch (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l H M : ℕ}
    (htH : t ≤ H) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((H : ℝ) + 2) ^ 2 * (J0 d (4 * l) H : ℝ) / ζ ^ 2 ≤ M) :
    MomentMatch P s0 t l (Hist.mu P s0 t) (wfun (sample P s0 t l H M).1) ζ := by
  have hJ : (0 : ℝ) < (J0 d (4 * l) H : ℝ) := by exact_mod_cast J0_pos d (4 * l) H
  unfold sample
  apply sampleK_momentMatch P hP hd s0 le_rfl (by exact_mod_cast J0_pos d (4 * l) H)
    (Bker_le_J0 (4 * l) H t htH) (one_le_M hJ hζ hM)
  have := param_ok htH hJ hζ hM
  simpa using this

/-! ### Basic properties of the output -/

lemma mem_sampleK {s0 : HState V d} {t k : ℕ} {J0 : ℚ} {M : ℕ} {p : Word d t × ℚ}
    (h : p ∈ (sampleK P s0 t k J0 M).1) :
    (runC P s0 t p.1).isSome ∧ ∃ bL ∈ (runRows P s0 t k J0 M t).1, p ∈ bL.2 := by
  unfold sampleK at h
  obtain ⟨bL, hbL, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_filter] at h
  exact ⟨by simpa using h.2, bL, hbL, h.1⟩

/-- Every output weight is positive. -/
theorem sample_pos (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ}
    (hM : 1 ≤ M) {p : Word d t × ℚ} (h : p ∈ (sampleK P s0 t k J0 M).1) : 0 < p.2 := by
  obtain ⟨-, bL, hbL, hp⟩ := mem_sampleK P h
  exact (rowInv_runRows P hP hd s0 t k J0 hM t bL hbL p hp).1

/-- Every output word is live. -/
theorem sample_out_live (hP : PortInj P) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ)
    {p : Word d t × ℚ} (h : p ∈ (sampleK P s0 t k J0 M).1) : (P.runF s0 t p.1).isSome := by
  rw [← runC_eq P hP]
  exact (mem_sampleK P h).1

theorem sample_nonneg (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) (w : Word d t) : 0 ≤ wfun (sampleK P s0 t k J0 M).1 w := by
  unfold wfun
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact_mod_cast (sample_pos P hP hd s0 t k J0 hM (List.mem_filter.mp hp).1).le

/-- The sample is supported on live words. -/
theorem sample_live (hP : PortInj P) (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ)
    {w : Word d t} (hw : wfun (sampleK P s0 t k J0 M).1 w ≠ 0) : (P.runF s0 t w).isSome := by
  by_contra hl
  apply hw
  unfold wfun
  rw [List.filter_eq_nil_iff.mpr, List.map_nil, List.sum_nil]
  intro p hp hpw
  simp only [decide_eq_true_eq] at hpw
  exact hl (hpw ▸ sample_out_live P hP s0 t k J0 M hp)

/-- The sample has total mass at most one. -/
theorem sample_mass_le_one (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) : ∑ w, wfun (sampleK P s0 t k J0 M).1 w ≤ 1 := by
  have := sum_sampleK P hP s0 t k J0 M (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  refine le_trans ?_ (mass_runRows_le P hP hd s0 t k J0 hM t)
  unfold Phi
  apply List.sum_le_sum
  intro bL hbL
  unfold Lsum
  apply List.sum_le_sum
  intro wc hwc
  have h0 : (0 : ℝ) ≤ wc.2 := by
    exact_mod_cast (rowInv_runRows P hP hd s0 t k J0 hM t bL hbL wc hwc).1.le
  exact mul_le_mul_of_nonneg_left (liveR_le_one _) h0

/-! ### Exactness without compression -/

lemma stepRows_unchanged (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) {s : ℕ}
    (R : Rows V d s) (h : (stepRows P s0 t k J0 M R).2 = true) :
    (stepRows P s0 t k J0 M R).1 = advance P R := by
  rw [stepRows_fst]
  unfold stepRows at h
  simp only [List.all_eq_true, List.mem_map] at h
  conv_rhs => rw [← List.map_id (advance P R)]
  refine List.map_congr_left fun bL hbL => ?_
  have := h _ ⟨bL, hbL, rfl⟩
  simp only at this
  rw [compressRow_of_snd this]
  rfl

/-- Without compression the rows hold the exact law (on functions vanishing on dead words). -/
theorem Phi_runRows_exact (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) : ∀ s, (runRows P s0 t k J0 M s).2 = true →
      ∀ F : Word d s → ℝ, (∀ w, P.runF s0 s w = none → F w = 0) →
        Phi (runRows P s0 t k J0 M s).1 F = ∑ w, ((d : ℝ)⁻¹) ^ s * F w
  | 0, _, F, _ => by
    simp only [runRows, Phi_init]
    rw [Fintype.sum_unique, pow_zero, one_mul]
    congr 1
  | s + 1, hu, F, hF => by
    simp only [runRows, Bool.and_eq_true] at hu
    rw [runRows_succ, stepRows_unchanged P s0 t k J0 M _ hu.2,
      Phi_advance P hP s0 (rowInv_runRows P hP hd s0 t k J0 hM s) F hF,
      Phi_runRows_exact hP hd s0 t k J0 hM s hu.1]
    · rw [← sum_snoc]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum, mul_sum, pow_succ]
      refine sum_congr rfl fun i _ => ?_
      ring
    · intro w hw
      have : ∀ i : Fin d, F (Fin.snoc w i) = 0 := fun i => hF _ (by
        rw [PortNumbering.runF_snoc, hw]; rfl)
      simp [this]

/-- **No compression means no error**: if the flag `unchanged` is `true`, then `ν_t = µ_t`. -/
theorem sampleK_exact (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) (hu : (sampleK P s0 t k J0 M).2 = true) (w0 : Word d t) :
    wfun (sampleK P s0 t k J0 M).1 w0 = Hist.mu P s0 t w0 := by
  have e1 : wfun (sampleK P s0 t k J0 M).1 w0
      = ∑ w, wfun (sampleK P s0 t k J0 M).1 w * (if w = w0 then 1 else 0) := by
    simp
  rw [e1, sum_sampleK P hP]
  rw [Phi_runRows_exact P hP hd s0 t k J0 hM t hu]
  · simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    unfold Hist.mu liveR
    split_ifs <;> simp
  · intro w hw
    simp [liveR, hw]

theorem sample_exact (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {t l H M : ℕ}
    (hM : 1 ≤ M) (hu : (sample P s0 t l H M).2 = true) :
    wfun (sample P s0 t l H M).1 = Hist.mu P s0 t :=
  funext fun w0 => sampleK_exact P hP hd s0 t _ _ hM hu w0

end Sample

end CriticalCounting.Walks.HardCore
