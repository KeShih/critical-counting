import CriticalCounting.Ising.WalkNorm.FirstReturn

/-!
# The raw walk and the exponential moment of two successive epochs

Part of step (iv) of the proof of the walk-norm estimate (3) (Section 1.3 of *Critical Ising and
Hard-Core Counting: compact self-contained proof*):

> [...] number the positions in the raw walk [...] The weighted witnessing cycle lies within the
> first and next fresh simple epochs; their exponential moment pays its exponential factor.
> [...] Two successive fresh epochs thus cost at most `(1 − M(R))^{−2}`.

For an abstract killed walk (`Chain`):

* `rawE n p F`: the expectation of `F (raw word)` for the walk run (ignoring repeats) for at most
  `n` steps from `p` (killed earlier with the kill probability).  `rawE_eq_sum`: it is the sum over
  words of length `≤ n` of `pathProb · omega · F`, `omega` being the kill probability at the end
  (or `1` at the horizon); `rawE_const`: the total mass is `1`.
* `psiF R A p u = exp(R-sum over the epoch of the raw word u from the state (A, p))`.
* `twoF R A p u = exp(R-sum over the first epoch + R-sum over the next fresh epoch)`, the second
  epoch starting afresh (no exclusions) at the repeating dart.

## Main results

* `val_le_val_card`: the fuel `Fintype.card W` is never exhausted: `val R k A p ≤ val R N ∅ p`.
* `rawE_psiF_le`: `E e^{S} ≤ 1 + E S/(1 − m)` for the raw walk at any horizon (as in step (iii)).
* `rawE_twoF_le_sq`: **two successive fresh epochs cost at most `(1 − M(R))^{−2}`**.
* `psiF_append_ge`, `twoF_append`: lower bounds of the functionals along alive words.

No deviation from the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

namespace Chain

variable {D W : Type*} [Fintype D] [DecidableEq D] [DecidableEq W] (K : Chain D W)

/-! ### The raw walk -/

/-- The expectation of `F (raw word)` for the walk run for at most `n` steps from `p` (repeats
ignored, killing kept). -/
def rawE : ℕ → W ⊕ D → (List D → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, p, F => K.kill p * F [] + ∑ f, K.law p f * rawE n (Sum.inr f) (fun u => F (f :: u))

/-- The end factor of a raw word: killed at its end (length `< n`) or stopped at the horizon. -/
def omega (n : ℕ) (p : W ⊕ D) (u : List D) : ℝ :=
  if u.length < n then K.kill (endPos p u) else 1

lemma omega_nonneg (n : ℕ) (p : W ⊕ D) (u : List D) : 0 ≤ K.omega n p u := by
  unfold omega; split_ifs
  · exact K.kill_nonneg _
  · exact zero_le_one

/-- **Explicit form of the raw expectation.** -/
theorem rawE_eq_sum (n : ℕ) (p : W ⊕ D) (F : List D → ℝ) :
    K.rawE n p F = ∑ u ∈ words D n, K.pathProb p u * K.omega n p u * F u := by
  induction n generalizing p F with
  | zero => simp [rawE, words_zero, omega]
  | succ n ih =>
    rw [rawE, sum_words_succ]
    congr 1
    · simp [omega]
    · refine sum_congr rfl fun f _ => ?_
      rw [ih, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [pathProb_cons, omega, List.length_cons, endPos_cons]
      have : (u.length + 1 < n + 1) ↔ u.length < n := by omega
      simp only [this]
      ring

lemma rawE_const (n : ℕ) (p : W ⊕ D) (c : ℝ) : K.rawE n p (fun _ => c) = c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [rawE, ih, ← sum_mul, kill]
    ring

lemma rawE_mono (n : ℕ) (p : W ⊕ D) {F G : List D → ℝ} (h : ∀ u, F u ≤ G u) :
    K.rawE n p F ≤ K.rawE n p G := by
  induction n generalizing p F G with
  | zero => exact h []
  | succ n ih =>
    simp only [rawE]
    exact add_le_add (mul_le_mul_of_nonneg_left (h []) (K.kill_nonneg p))
      (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (ih _ fun u => h (f :: u))
        (K.law_nonneg p f))

lemma rawE_smul (n : ℕ) (p : W ⊕ D) (c : ℝ) (F : List D → ℝ) :
    K.rawE n p (fun u => c * F u) = c * K.rawE n p F := by
  induction n generalizing p F with
  | zero => rfl
  | succ n ih =>
    simp only [rawE, ih, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun f _ => by ring

/-! ### Fuel stabilization -/

/-- The fuel `Fintype.card W` is never exhausted: more fuel does not change the expected sum. -/
theorem val_le_val_card [Fintype W] {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (k : ℕ) (A : Finset W)
    (p : W ⊕ D) : K.val R k A p ≤ K.val R (Fintype.card W) ∅ p := by
  refine (K.val_antitone hR k (empty_subset A) p).trans ?_
  rcases le_or_gt k (Fintype.card W) with hk | hk
  · exact K.val_mono_fuel hR hk ∅ p
  · rw [K.val_eq_sum, K.val_eq_sum]
    refine (sum_subset (fun fs hfs => mem_words.mpr ((mem_words.mp hfs).trans hk.le))
      fun fs _ hfs => ?_).symm.le
    rw [if_neg]
    intro ha
    have := K.length_lt_of_alive ha
    simp only [card_empty, Nat.sub_zero] at this
    exact hfs (mem_words.mpr (by omega))

/-! ### Exponential functionals of one and two epochs -/

/-- `exp` of the `R`-sum over the epoch of the raw word `u` from the state `(A, p)`. -/
def psiF (R : W → ℝ) : Finset W → W ⊕ D → List D → ℝ
  | _, p, [] => Real.exp (R (K.vert p))
  | A, p, f :: u => Real.exp (R (K.vert p)) *
      (if K.head f ∈ insert (K.vert p) A then 1 else psiF R (insert (K.vert p) A) (Sum.inr f) u)

/-- `exp` of the `R`-sum over the first epoch plus the next fresh epoch, which starts afresh at the
repeating dart. -/
def twoF (R : W → ℝ) : Finset W → W ⊕ D → List D → ℝ
  | _, p, [] => Real.exp (R (K.vert p))
  | A, p, f :: u => Real.exp (R (K.vert p)) *
      (if K.head f ∈ insert (K.vert p) A then K.psiF R ∅ (Sum.inr f) u
        else twoF R (insert (K.vert p) A) (Sum.inr f) u)

variable {K}

lemma one_le_psiF {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (A : Finset W) (p : W ⊕ D) (u : List D) :
    1 ≤ K.psiF R A p u := by
  induction u generalizing A p with
  | nil => exact Real.one_le_exp (hR _)
  | cons f u ih =>
    simp only [psiF]
    have h1 := Real.one_le_exp (hR (K.vert p))
    split_ifs
    · linarith
    · nlinarith [ih (insert (K.vert p) A) (Sum.inr f)]

lemma exp_le_psiF {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (A : Finset W) (p : W ⊕ D) (u : List D) :
    Real.exp (R (K.vert p)) ≤ K.psiF R A p u := by
  cases u with
  | nil => exact le_rfl
  | cons f u =>
    simp only [psiF]
    have h0 := Real.exp_pos (R (K.vert p))
    split_ifs
    · linarith
    · nlinarith [one_le_psiF (K := K) hR (insert (K.vert p) A) (Sum.inr f) u]

lemma twoF_pos {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) :
    ∀ (A : Finset W) (p : W ⊕ D) (u : List D), 0 < K.twoF R A p u
  | _, _, [] => Real.exp_pos _
  | A, p, f :: u => by
    simp only [twoF]
    split_ifs
    · exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos (one_le_psiF hR _ _ _))
    · exact mul_pos (Real.exp_pos _) (twoF_pos hR _ _ u)

/-- Along an alive word, `psiF` dominates the exponential of the `R`-sum of its trace. -/
lemma psiF_append_ge {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) :
    ∀ (A : Finset W) (p : W ⊕ D) (ws rest : List D), K.Alive A p ws →
      Real.exp ((K.trace p ws).map R).sum ≤ K.psiF R A p (ws ++ rest)
  | A, p, [], rest, _ => by
    simpa [trace] using exp_le_psiF hR A p rest
  | A, p, f :: ws, rest, ha => by
    rw [alive_cons] at ha
    rw [List.cons_append, psiF, if_neg ha.1, trace_cons, List.map_cons, List.sum_cons,
      Real.exp_add]
    exact mul_le_mul_of_nonneg_left (psiF_append_ge hR _ _ ws rest ha.2) (Real.exp_pos _).le

lemma vis_nil (A : Finset W) (p : W ⊕ D) : K.vis A p [] = insert (K.vert p) A := by
  ext v; simp [vis, trace, or_comm]

/-- `twoF` along an alive word ending with a repeating dart `g` splits into the first epoch and a
fresh second epoch started at `g`. -/
lemma twoF_append (R : W → ℝ) :
    ∀ (A : Finset W) (p : W ⊕ D) (fs : List D) (g : D) (rest : List D), K.Alive A p fs →
      K.head g ∈ K.vis A p fs →
      K.twoF R A p (fs ++ g :: rest) =
        Real.exp ((K.trace p fs).map R).sum * K.psiF R ∅ (Sum.inr g) rest
  | A, p, [], g, rest, _, hg => by
    rw [vis_nil] at hg
    rw [List.nil_append, twoF, if_pos hg]
    simp [trace]
  | A, p, f :: fs, g, rest, ha, hg => by
    rw [alive_cons] at ha
    rw [vis_cons] at hg
    rw [List.cons_append, twoF, if_neg ha.1, twoF_append R _ _ fs g rest ha.2 hg, trace_cons,
      List.map_cons, List.sum_cons, Real.exp_add]
    ring

/-! ### Bounds -/

variable (K)

/-- **One epoch of the raw walk** (any horizon): `E e^{S} ≤ 1 + E S/(1 − m)` when every valid
position has expected remaining `R`-sum at most `m < 1` at every fuel level. -/
theorem rawE_psiF_le {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {m : ℝ} (hm : m < 1)
    (hval : ∀ (k : ℕ) (A : Finset W) (p : W ⊕ D), K.valid p → K.val R k A p ≤ m) :
    ∀ (n : ℕ) (A : Finset W) (p : W ⊕ D), K.valid p →
      K.rawE n p (K.psiF R A p) ≤ 1 + K.val R n A p / (1 - m) := by
  intro n
  induction n with
  | zero =>
    intro A p hp
    have h0 := exp_step_ineq (hR (K.vert p)) le_rfl hm
      (by have := hval 0 A p hp; rw [val_zero] at this; linarith)
    rw [zero_div, add_zero, add_zero] at h0
    simpa [rawE, psiF, val_zero] using h0
  | succ n ih =>
    intro A p hp
    set r := R (K.vert p)
    set A' := insert (K.vert p) A
    set V' := ∑ f, if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f)
    have hvs : K.val R (n + 1) A p = r + V' := K.val_succ R n A p
    have hV0 : 0 ≤ V' := sum_nonneg fun f _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (K.law_nonneg p f) (K.val_nonneg hR _ _ _)
    have hstep : ∀ f, K.law p f * K.rawE n (Sum.inr f) (fun u => K.psiF R A p (f :: u)) ≤
        Real.exp r * (K.law p f + (if K.head f ∈ A' then 0
          else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m)) := by
      intro f
      have hl := K.law_nonneg p f
      simp only [psiF]
      split_ifs with hf
      · rw [K.rawE_smul, K.rawE_const, zero_div, add_zero]
        exact le_of_eq (by ring)
      · rw [K.rawE_smul]
        by_cases hl0 : K.law p f = 0
        · simp [hl0]
        · have := ih A' (Sum.inr f) (K.valid_step p f hl0)
          have he := (Real.exp_pos r).le
          calc K.law p f * (Real.exp r * K.rawE n (Sum.inr f) (K.psiF R A' (Sum.inr f)))
              ≤ K.law p f * (Real.exp r * (1 + K.val R n A' (Sum.inr f) / (1 - m))) := by gcongr
            _ = _ := by ring
    calc K.rawE (n + 1) p (K.psiF R A p)
        = K.kill p * Real.exp r + ∑ f, K.law p f *
            K.rawE n (Sum.inr f) (fun u => K.psiF R A p (f :: u)) := rfl
      _ ≤ K.kill p * Real.exp r + ∑ f, Real.exp r * (K.law p f + (if K.head f ∈ A' then 0
            else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m)) :=
          add_le_add le_rfl (sum_le_sum fun f _ => hstep f)
      _ = Real.exp r * (1 + V' / (1 - m)) := by
          rw [← mul_sum, sum_add_distrib, ← sum_div, kill]; ring
      _ ≤ 1 + (r + V') / (1 - m) := exp_step_ineq (hR _) hV0 hm (by
          have := hval (n + 1) A p hp; rw [hvs] at this; exact this)
      _ = 1 + K.val R (n + 1) A p / (1 - m) := by rw [hvs]

/-- **Two epochs of the raw walk**: `E e^{S₁ + S₂} ≤ (1 − m)⁻¹ (1 + E S₁/(1 − m))`. -/
theorem rawE_twoF_le {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) {m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1)
    (hval : ∀ (k : ℕ) (A : Finset W) (p : W ⊕ D), K.valid p → K.val R k A p ≤ m) :
    ∀ (n : ℕ) (A : Finset W) (p : W ⊕ D), K.valid p →
      K.rawE n p (K.twoF R A p) ≤ (1 - m)⁻¹ * (1 + K.val R n A p / (1 - m)) := by
  have ha : 0 < 1 - m := sub_pos.mpr hm
  set Φ := (1 - m)⁻¹ with hΦ
  have hΦ1 : 1 ≤ Φ := one_le_inv₀ ha |>.mpr (by linarith)
  have hΦm : 1 + m / (1 - m) = Φ := by rw [hΦ]; field_simp; ring
  intro n
  induction n with
  | zero =>
    intro A p hp
    have h0 := exp_step_ineq (hR (K.vert p)) le_rfl hm
      (by have := hval 0 A p hp; rw [val_zero] at this; linarith)
    rw [zero_div, add_zero, add_zero] at h0
    have hnn : 0 ≤ 1 + R (K.vert p) / (1 - m) := by
      have := div_nonneg (hR (K.vert p)) ha.le; linarith
    show Real.exp (R (K.vert p)) ≤ Φ * (1 + R (K.vert p) / (1 - m))
    nlinarith
  | succ n ih =>
    intro A p hp
    set r := R (K.vert p)
    set A' := insert (K.vert p) A
    set V' := ∑ f, if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f)
    have hvs : K.val R (n + 1) A p = r + V' := K.val_succ R n A p
    have hV0 : 0 ≤ V' := sum_nonneg fun f _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (K.law_nonneg p f) (K.val_nonneg hR _ _ _)
    have he := (Real.exp_pos r).le
    have hstep : ∀ f, K.law p f * K.rawE n (Sum.inr f) (fun u => K.twoF R A p (f :: u)) ≤
        Φ * Real.exp r * (K.law p f + (if K.head f ∈ A' then 0
          else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m)) := by
      intro f
      have hl := K.law_nonneg p f
      simp only [twoF]
      rw [K.rawE_smul]
      by_cases hl0 : K.law p f = 0
      · simp [hl0]
      have hvf := K.valid_step p f hl0
      split_ifs with hf
      · have h1 := rawE_psiF_le K hR hm hval n ∅ (Sum.inr f) hvf
        have h2 : 1 + K.val R n ∅ (Sum.inr f) / (1 - m) ≤ Φ := by
          rw [← hΦm]; gcongr; exact hval n ∅ _ hvf
        calc K.law p f * (Real.exp r * K.rawE n (Sum.inr f) (K.psiF R ∅ (Sum.inr f)))
            ≤ K.law p f * (Real.exp r * Φ) := by gcongr; exact h1.trans h2
          _ = _ := by ring
      · have := ih A' (Sum.inr f) hvf
        calc K.law p f * (Real.exp r * K.rawE n (Sum.inr f) (K.twoF R A' (Sum.inr f)))
            ≤ K.law p f * (Real.exp r * (Φ * (1 + K.val R n A' (Sum.inr f) / (1 - m)))) := by
              gcongr
          _ = _ := by ring
    calc K.rawE (n + 1) p (K.twoF R A p)
        = K.kill p * Real.exp r + ∑ f, K.law p f *
            K.rawE n (Sum.inr f) (fun u => K.twoF R A p (f :: u)) := rfl
      _ ≤ Φ * Real.exp r * K.kill p + ∑ f, Φ * Real.exp r * (K.law p f +
            (if K.head f ∈ A' then 0 else K.law p f * K.val R n A' (Sum.inr f)) / (1 - m)) := by
          refine add_le_add ?_ (sum_le_sum fun f _ => hstep f)
          have := K.kill_nonneg p
          calc K.kill p * Real.exp r = 1 * Real.exp r * K.kill p := by ring
            _ ≤ Φ * Real.exp r * K.kill p := by gcongr
      _ = Φ * (Real.exp r * (1 + V' / (1 - m))) := by
          rw [← mul_sum, sum_add_distrib, ← sum_div, kill]; ring
      _ ≤ Φ * (1 + (r + V') / (1 - m)) := by
          gcongr
          exact exp_step_ineq (hR _) hV0 hm (by
            have := hval (n + 1) A p hp; rw [hvs] at this; exact this)
      _ = Φ * (1 + K.val R (n + 1) A p / (1 - m)) := by rw [hvs]

/-- **Two successive fresh epochs cost at most `(1 − M(R))^{−2}`.** -/
theorem rawE_twoF_le_sq [Fintype W] {R : W → ℝ} (hR : ∀ v, 0 ≤ R v) (hM : K.M R < 1) (n : ℕ)
    {p : W ⊕ D} (hp : K.valid p) : K.rawE n p (K.twoF R ∅ p) ≤ ((1 - K.M R)⁻¹) ^ 2 := by
  have ha : 0 < 1 - K.M R := sub_pos.mpr hM
  have hval : ∀ (k : ℕ) (A : Finset W) (q : W ⊕ D), K.valid q → K.val R k A q ≤ K.M R :=
    fun k A q hq => (K.val_le_val_card hR k A q).trans (K.val_le_M R hq)
  have h := K.rawE_twoF_le hR (K.M_nonneg hR) hM hval n ∅ p hp
  have hv := hval n ∅ p hp
  calc K.rawE n p (K.twoF R ∅ p) ≤ (1 - K.M R)⁻¹ * (1 + K.val R n ∅ p / (1 - K.M R)) := h
    _ ≤ (1 - K.M R)⁻¹ * (1 + K.M R / (1 - K.M R)) := by gcongr
    _ = ((1 - K.M R)⁻¹) ^ 2 := by field_simp; ring

end Chain

end CriticalCounting.Ising.WalkNorm
