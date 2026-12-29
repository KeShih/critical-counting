import CritFPTAS.SCChainN_stat_chain_cov

/-!
# SC-CHAIN node `tilted_chain_mix` (`proof/chain.md:55–61`), proved sorry-free

Forward-filter proof: `E e^L = ∏_k e^{-p₀ h_k} (1 - τ_k + τ_k e^{h_k})` where `τ_k` is the
conditional probability of a one given the tilted past (`dseq`), then a cubic cumulant bound.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-! ### Bernoulli cumulant generating function -/

/-- Bernoulli(`τ`) cumulant generating function `log (1 - τ + τ e^h)`. -/
def cgf (τ h : ℝ) : ℝ := Real.log (1 - τ + τ * Real.exp h)

/-- Exponentially tilted Bernoulli(`τ`) success probability. -/
def tilt (τ h : ℝ) : ℝ := τ * Real.exp h / (1 - τ + τ * Real.exp h)

private lemma den_pos {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) : 0 < 1 - τ + τ * Real.exp h := by
  rcases h0.eq_or_lt with rfl | hp
  · simp
  · have := Real.exp_pos h
    have : 0 < τ * Real.exp h := by positivity
    linarith

private lemma tilt_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) :
    0 ≤ tilt τ h ∧ tilt τ h ≤ 1 := by
  have hD := den_pos h0 h1 h
  have he := Real.exp_pos h
  unfold tilt
  refine ⟨by positivity, (div_le_one hD).2 (by linarith)⟩

private lemma hasDerivAt_cgf {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) :
    HasDerivAt (cgf τ) (tilt τ h) h := by
  have hD := den_pos h0 h1 h
  have : HasDerivAt (fun y => 1 - τ + τ * Real.exp y) (τ * Real.exp h) h := by
    simpa using ((Real.hasDerivAt_exp h).const_mul τ).const_add (1 - τ)
  exact this.log hD.ne'

private lemma hasDerivAt_tilt {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) :
    HasDerivAt (tilt τ) (tilt τ h * (1 - tilt τ h)) h := by
  have hD := den_pos h0 h1 h
  have hn : HasDerivAt (fun y => τ * Real.exp y) (τ * Real.exp h) h := by
    simpa using (Real.hasDerivAt_exp h).const_mul τ
  have hd : HasDerivAt (fun y => 1 - τ + τ * Real.exp y) (τ * Real.exp h) h := by
    simpa using hn.const_add (1 - τ)
  exact (hn.div hd hD.ne').congr_deriv (by unfold tilt; field_simp)

/-- Mean value bound on a symmetric segment. -/
private lemma abs_sub_le_of_deriv {f f' : ℝ → ℝ} {C r : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hC : ∀ y, |y| ≤ r → |f' y| ≤ C) {x : ℝ} (hx : |x| ≤ r) : |f x - f 0| ≤ C * |x| := by
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-r) r) (f := f)
    (f' := f') (fun y _ => (hf y).hasDerivWithinAt)
    (fun y hy => by simpa [Real.norm_eq_abs] using hC y (abs_le.2 hy)) (convex_Icc _ _)
    (x := 0) (y := x) ⟨by linarith, hr⟩ (abs_le.1 hx)
  simpa [Real.norm_eq_abs] using this

private lemma sq_le_quarter (s : ℝ) : s * (1 - s) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (s - 1 / 2)]

private lemma tilt_zero (τ : ℝ) : tilt τ 0 = τ := by simp [tilt]

private lemma cgf_zero (τ : ℝ) : cgf τ 0 = 0 := by simp [cgf]

/-- `|tilt τ h - τ| ≤ |h|/4`. -/
lemma tilt_sub_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) : |tilt τ h - τ| ≤ |h| / 4 := by
  have := abs_sub_le_of_deriv (f := tilt τ) (f' := fun y => tilt τ y * (1 - tilt τ y)) (C := 1 / 4)
    (r := |h|) (fun y => hasDerivAt_tilt h0 h1 y)
    (fun y _ => by
      obtain ⟨a, b⟩ := tilt_mem h0 h1 y
      rw [abs_of_nonneg (mul_nonneg a (by linarith))]
      exact sq_le_quarter _) (x := h) le_rfl
  rw [tilt_zero] at this
  linarith

/-- `|s(1-s)` derivative of the variance: `|σ(1-σ)(y) - τ(1-τ)| ≤ |y|/4`. -/
private lemma var_lip {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (y : ℝ) :
    |tilt τ y * (1 - tilt τ y) - τ * (1 - τ)| ≤ |y| / 4 := by
  have := abs_sub_le_of_deriv (f := fun y => tilt τ y * (1 - tilt τ y))
    (f' := fun y => tilt τ y * (1 - tilt τ y) * (1 - 2 * tilt τ y)) (C := 1 / 4) (r := |y|)
    (fun y => by
      have := (hasDerivAt_tilt h0 h1 y)
      exact (this.mul (this.const_sub 1)).congr_deriv (by ring)) (fun z _ => by
      obtain ⟨a, b⟩ := tilt_mem h0 h1 z
      rw [abs_mul, abs_of_nonneg (mul_nonneg a (by linarith))]
      have : |1 - 2 * tilt τ z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h3 := sq_le_quarter (tilt τ z)
      calc _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul h3 this (abs_nonneg _) (by norm_num)
        _ = _ := by ring) (x := y) le_rfl
  simp only [tilt_zero] at this
  linarith

/-- Second-order bound for the tilted probability. -/
lemma tilt_second {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) :
    |tilt τ h - τ - τ * (1 - τ) * h| ≤ h ^ 2 / 4 := by
  have := abs_sub_le_of_deriv (f := fun y => tilt τ y - τ * (1 - τ) * y)
    (f' := fun y => tilt τ y * (1 - tilt τ y) - τ * (1 - τ)) (C := |h| / 4) (r := |h|)
    (fun y => by
      exact ((hasDerivAt_tilt h0 h1 y).sub ((hasDerivAt_id y).const_mul (τ * (1 - τ)))).congr_deriv
        (by simp))
    (fun y hy => (var_lip h0 h1 y).trans (by linarith)) (x := h) le_rfl
  have e : |h| / 4 * |h| = h ^ 2 / 4 := by rw [← sq_abs h]; ring
  have key : |tilt τ h - τ - τ * (1 - τ) * h| =
      |(tilt τ h - τ * (1 - τ) * h) - (tilt τ 0 - τ * (1 - τ) * 0)| := by
    rw [tilt_zero]; congr 1; ring
  rw [key]
  exact this.trans (le_of_eq e)

/-- Third-order cumulant bound `|cgf - τ h - τ(1-τ)h²/2| ≤ |h|³/4`. -/
lemma cgf_third {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ℝ) :
    |cgf τ h - τ * h - τ * (1 - τ) * h ^ 2 / 2| ≤ |h| ^ 3 / 4 := by
  have := abs_sub_le_of_deriv
    (f := fun y => cgf τ y - τ * y - τ * (1 - τ) * y ^ 2 / 2)
    (f' := fun y => tilt τ y - τ - τ * (1 - τ) * y) (C := h ^ 2 / 4) (r := |h|)
    (fun y => by
      have h2 := ((hasDerivAt_cgf h0 h1 y).sub ((hasDerivAt_id y).const_mul τ)).sub
        (((hasDerivAt_pow 2 y).const_mul (τ * (1 - τ))).div_const 2)
      exact h2.congr_deriv (by norm_num; ring))
    (fun y hy => by
      refine (tilt_second h0 h1 y |> fun t => ?_)
      have e : tilt τ y - τ - τ * (1 - τ) * y = tilt τ y - τ - τ * (1 - τ) * y := rfl
      refine t.trans ?_
      have : y ^ 2 ≤ h ^ 2 := by rw [← sq_abs y, ← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      linarith) (x := h) le_rfl
  simp only [cgf_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at this
  have e : h ^ 2 / 4 * |h| = |h| ^ 3 / 4 := by rw [← sq_abs h]; ring
  rw [e] at this
  exact this


/-! ### Forward filter -/

section filter

variable {d : ℕ}

private lemma pd_pos' (hd : 2 ≤ d) : 0 < pd d := by
  unfold pd
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

private lemma pd_le_half (hd : 2 ≤ d) : pd d ≤ 1 / 2 := by
  unfold pd
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma qd_eq (hd : 2 ≤ d) : qd d = 1 - pd d := by
  have := pd_add_qd (d := d) (by omega); linarith

private lemma p0_eq (hd : 2 ≤ d) : p0 d = pd d * (1 - p0 d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold p0 pd; field_simp; ring

/-- Filter bias `δ_k = s_k - p₀`, `s_k` the tilted probability that the last bit is one. -/
def dseq (d : ℕ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => tilt (p0 d - pd d * dseq d h k) (h k) - p0 d

/-- Conditional probability of a one at step `k` given the tilted filter. -/
def tau (d : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ := p0 d - pd d * dseq d h k

private lemma dseq_succ (h : ℕ → ℝ) (k : ℕ) :
    dseq d h (k + 1) = tilt (tau d h k) (h k) - p0 d := rfl

private lemma dseq_mem (hd : 2 ≤ d) (h : ℕ → ℝ) (k : ℕ) :
    0 ≤ p0 d + dseq d h k ∧ p0 d + dseq d h k ≤ 1 := by
  induction k with
  | zero => have := p0_pos d; have := p0_lt_one (d := d) (by omega); simp [dseq]; constructor <;> linarith
  | succ k ih =>
    have hp := pd_pos' hd
    have hp2 := pd_le_half hd
    have h0e := p0_eq hd
    have ht0 : 0 ≤ tau d h k := by unfold tau; nlinarith
    have ht1 : tau d h k ≤ 1 := by unfold tau; nlinarith
    have := tilt_mem ht0 ht1 (h k)
    rw [dseq_succ]; constructor <;> linarith [this.1, this.2]

private lemma tau_mem (hd : 2 ≤ d) (h : ℕ → ℝ) (k : ℕ) : 0 ≤ tau d h k ∧ tau d h k ≤ 1 := by
  have hp := pd_pos' hd
  have hp2 := pd_le_half hd
  have h0e := p0_eq hd
  have := dseq_mem hd h k
  unfold tau
  constructor <;> nlinarith [this.1, this.2]

/-- Normalising product `∏_k e^{-p₀ h_k} (1 - τ_k + τ_k e^{h_k})`. -/
def Np (d : ℕ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, Real.exp (-(p0 d) * h k) * (1 - tau d h k + tau d h k * Real.exp (h k))

/-- Joint weight of the tilted chain on `t + 1` sites with last bit `x`. -/
def Zf (d : ℕ) (h : ℕ → ℝ) (t : ℕ) (x : Bool) : ℝ :=
  ∑ I : Fin (t + 1) → Bool, (if I (Fin.last t) = x then 1 else 0) * statLaw d (t + 1) I *
    Real.exp (∑ k ∈ range (t + 1), h k * (boolSeq I k - p0 d))

private lemma boolSeq_snoc_lt {t k : ℕ} (hk : k < t + 1) (a : Fin (t + 1) → Bool) (y : Bool) :
    boolSeq (Fin.snoc (α := fun _ => Bool) a y : Fin (t + 2) → Bool) k = boolSeq a k := by
  unfold boolSeq
  rw [dif_pos (by omega), dif_pos hk]
  have : (⟨k, by omega⟩ : Fin (t + 2)) = (⟨k, hk⟩ : Fin (t + 1)).castSucc := rfl
  rw [this, Fin.snoc_castSucc]

private lemma boolSeq_snoc_last {t : ℕ} (a : Fin (t + 1) → Bool) (y : Bool) :
    boolSeq (Fin.snoc (α := fun _ => Bool) a y : Fin (t + 2) → Bool) (t + 1) = b2r y := by
  unfold boolSeq
  rw [dif_pos (by omega)]
  have : (⟨t + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) := rfl
  rw [this, Fin.snoc_last]
  cases y <;> simp [b2r]

private lemma group_last {t : ℕ} (φ : Bool → ℝ) (w v : (Fin (t + 1) → Bool) → ℝ) :
    ∑ x : Bool, φ x * ∑ a : Fin (t + 1) → Bool, (if a (Fin.last t) = x then 1 else 0) * w a * v a =
      ∑ a : Fin (t + 1) → Bool, φ (a (Fin.last t)) * (w a * v a) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : a (Fin.last t) <;> simp [Fintype.sum_bool, h, mul_assoc]

private lemma Zf_step (t : ℕ) (h : ℕ → ℝ) (y : Bool) :
    Zf d h (t + 1) y = Real.exp (h (t + 1) * (b2r y - p0 d)) *
      ∑ x : Bool, chainTrans d x y * Zf d h t x := by
  have key : ∀ (a : Fin (t + 1) → Bool) (y' : Bool),
      (if (Fin.snoc (α := fun _ => Bool) a y' : Fin (t + 2) → Bool) (Fin.last (t + 1)) = y
        then (1 : ℝ) else 0) *
        statLaw d (t + 2) (Fin.snoc (α := fun _ => Bool) a y') *
        Real.exp (∑ k ∈ range (t + 2), h k * (boolSeq (Fin.snoc (α := fun _ => Bool) a y' :
          Fin (t + 2) → Bool) k - p0 d)) =
      (if y' = y then 1 else 0) * (chainTrans d (a (Fin.last t)) y' *
        (statLaw d (t + 1) a * Real.exp (∑ k ∈ range (t + 1), h k * (boolSeq a k - p0 d)))) *
        Real.exp (h (t + 1) * (b2r y' - p0 d)) := by
    intro a y'
    rw [statLaw_snoc, Fin.snoc_last, Finset.sum_range_succ, boolSeq_snoc_last,
      Finset.sum_congr rfl (fun k hk => by rw [boolSeq_snoc_lt (mem_range.1 hk) a y']), Real.exp_add]
    ring
  unfold Zf
  rw [group_last (fun x => chainTrans d x y) (fun a => statLaw d (t + 1) a)
    (fun a => Real.exp (∑ k ∈ range (t + 1), h k * (boolSeq a k - p0 d)))]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (t + 2) => Bool)
    (fun p : Bool × (Fin (t + 1) → Bool) => (if (Fin.snoc (α := fun _ => Bool) p.2 p.1 :
      Fin (t + 2) → Bool) (Fin.last (t + 1)) = y then (1 : ℝ) else 0) *
      statLaw d (t + 2) (Fin.snoc (α := fun _ => Bool) p.2 p.1) *
      Real.exp (∑ k ∈ range (t + 2), h k * (boolSeq (Fin.snoc (α := fun _ => Bool) p.2 p.1 :
        Fin (t + 2) → Bool) k - p0 d))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [key]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [if_true]
  ring

private lemma exp_split (h c : ℝ) : Real.exp (h * (1 - c)) = Real.exp (-c * h) * Real.exp h := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_split0 (h c : ℝ) : Real.exp (h * (0 - c)) = Real.exp (-c * h) := by
  congr 1; ring

private lemma Zf_base (hd : 2 ≤ d) (h : ℕ → ℝ) :
    Zf d h 0 true = Np d h 1 * (p0 d + dseq d h 1) ∧
    Zf d h 0 false = Np d h 1 * (1 - p0 d - dseq d h 1) := by
  have hq0 := p0_pos d
  have hq1 := p0_lt_one (d := d) (by omega)
  have hD := den_pos hq0.le hq1.le (h 0)
  have e1 := exp_split (h 0) (p0 d)
  have e0 := exp_split0 (h 0) (p0 d)
  have hZ : ∀ x : Bool, Zf d h 0 x = chainInit d x * Real.exp (h 0 * (b2r x - p0 d)) := by
    intro x
    unfold Zf
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
    cases x <;> simp [Fintype.sum_bool, statLaw, boolSeq, b2r, chainInit]
  have hd1 : dseq d h 1 = tilt (p0 d) (h 0) - p0 d := by
    simp [dseq, tau]
  have ht : tau d h 0 = p0 d := by simp [tau, dseq]
  unfold Np
  simp only [Finset.prod_range_one, ht, hd1]
  refine ⟨?_, ?_⟩
  · rw [hZ]; simp only [chainInit, b2r, if_true]
    unfold tilt; rw [e1]; field_simp; ring
  · rw [hZ]; simp only [chainInit, b2r, Bool.false_eq_true, if_false]
    unfold tilt; rw [e0]; field_simp; ring

private lemma alg_t (e0 E N P A X p0 τ D : ℝ) (hD : D ≠ 0) (hτ : τ = P * A) :
    e0 * E * (0 * X + P * (N * A)) = N * (e0 * D) * (p0 + (τ * E / D - p0)) := by
  have h1 : D * (τ * E / D) = τ * E := mul_div_cancel₀ _ hD
  have : N * (e0 * D) * (p0 + (τ * E / D - p0)) = N * e0 * (D * (τ * E / D)) := by ring
  rw [this, h1, hτ]; ring

private lemma alg_f (e0 E N P p0 δ τ D : ℝ) (hD : D ≠ 0) (hDe : D = 1 - τ + τ * E)
    (hτ : τ = P * (1 - p0 - δ)) :
    e0 * (1 * (N * (p0 + δ)) + (1 - P) * (N * (1 - p0 - δ))) =
      N * (e0 * D) * (1 - p0 - (τ * E / D - p0)) := by
  have h1 : D * (τ * E / D) = τ * E := mul_div_cancel₀ _ hD
  have : N * (e0 * D) * (1 - p0 - (τ * E / D - p0)) = N * e0 * (D - D * (τ * E / D)) := by ring
  rw [this, h1, hDe, hτ]; ring

private lemma Zf_inv (hd : 2 ≤ d) (h : ℕ → ℝ) (t : ℕ) :
    Zf d h t true = Np d h (t + 1) * (p0 d + dseq d h (t + 1)) ∧
    Zf d h t false = Np d h (t + 1) * (1 - p0 d - dseq d h (t + 1)) := by
  induction t with
  | zero => exact Zf_base hd h
  | succ t ih =>
    obtain ⟨ihT, ihF⟩ := ih
    have hp0 := p0_eq hd
    have hqd := qd_eq hd
    have ht := tau_mem hd h (t + 1)
    have hD := den_pos ht.1 ht.2 (h (t + 1))
    have e1 := exp_split (h (t + 1)) (p0 d)
    have e0 := exp_split0 (h (t + 1)) (p0 d)
    have hNp : Np d h (t + 1 + 1) = Np d h (t + 1) *
        (Real.exp (-(p0 d) * h (t + 1)) * (1 - tau d h (t + 1) + tau d h (t + 1) *
          Real.exp (h (t + 1)))) := by
      unfold Np; rw [Finset.prod_range_succ]
    have hds : dseq d h (t + 1 + 1) = tilt (tau d h (t + 1)) (h (t + 1)) - p0 d := rfl
    have htau : tau d h (t + 1) = pd d * (1 - p0 d - dseq d h (t + 1)) := by
      have : tau d h (t + 1) = p0 d - pd d * dseq d h (t + 1) := rfl
      rw [this]; linarith [hp0]
    refine ⟨?_, ?_⟩
    · rw [Zf_step, Fintype.sum_bool, ihT, ihF, hNp, hds]
      simp only [chainTrans, b2r, if_true, if_false, Bool.false_eq_true]
      rw [e1]
      unfold tilt
      exact alg_t _ _ _ _ _ _ _ _ _ hD.ne' htau
    · rw [Zf_step, Fintype.sum_bool, ihT, ihF, hNp, hds]
      simp only [chainTrans, b2r, if_true, if_false, Bool.false_eq_true]
      rw [e0]
      unfold tilt
      rw [hqd]
      exact alg_f _ _ _ _ _ _ _ _ hD.ne' rfl htau

private lemma statExp_exp_eq (hd : 2 ≤ d) (h : ℕ → ℝ) (t : ℕ) :
    statExp d (t + 1) (fun I => Real.exp (∑ k ∈ range (t + 1), h k * (boolSeq I k - p0 d))) =
      Np d h (t + 1) := by
  obtain ⟨h1, h2⟩ := Zf_inv hd h t
  have : statExp d (t + 1) (fun I => Real.exp (∑ k ∈ range (t + 1), h k * (boolSeq I k - p0 d))) =
      Zf d h t true + Zf d h t false := by
    unfold statExp Zf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    cases hI : I (Fin.last t) <;> simp [hI]
  rw [this, h1, h2]; ring

private lemma log_Np (hd : 2 ≤ d) (h : ℕ → ℝ) (n : ℕ) :
    Real.log (Np d h n) = ∑ k ∈ range n, (-(p0 d) * h k + cgf (tau d h k) (h k)) := by
  induction n with
  | zero => simp [Np]
  | succ n ih =>
    have ht := tau_mem hd h n
    have hD := den_pos ht.1 ht.2 (h n)
    have hN : 0 < Np d h n := Finset.prod_pos fun k _ =>
      mul_pos (Real.exp_pos _) (den_pos (tau_mem hd h k).1 (tau_mem hd h k).2 _)
    have hs : Np d h (n + 1) = Np d h n *
        (Real.exp (-(p0 d) * h n) * (1 - tau d h n + tau d h n * Real.exp (h n))) := by
      unfold Np; rw [Finset.prod_range_succ]
    rw [Finset.sum_range_succ, ← ih, hs, Real.log_mul hN.ne' (mul_pos (Real.exp_pos _) hD).ne',
      Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp]
    unfold cgf
    ring

/-! ### Quantitative analysis of the filter -/

/-- Linear response `u_k = ∑_{j<k} h_j (-p)^{k-1-j}`. -/
def useq (d : ℕ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => h k + (-(pd d)) * useq d h k

/-- Nonlinear correction `ε_k = δ_k - p₀(1-p₀) u_k`. -/
def eps (d : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ := dseq d h k - p0 d * (1 - p0 d) * useq d h k

/-- One-step remainder of the filter bias. -/
def Rr (d : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  tilt (tau d h k) (h k) - tau d h k - p0 d * (1 - p0 d) * h k

private lemma dseq_succ_abs (hd : 2 ≤ d) (h : ℕ → ℝ) (k : ℕ) :
    |dseq d h (k + 1)| ≤ pd d * |dseq d h k| + |h k| / 4 := by
  have ht := tau_mem hd h k
  have h1 := tilt_sub_le ht.1 ht.2 (h k)
  have e : dseq d h (k + 1) = (tilt (tau d h k) (h k) - tau d h k) + (-(pd d) * dseq d h k) := by
    rw [dseq_succ]; unfold tau; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos (pd_pos' hd)]
  linarith

private lemma dseq_abs_le (hd : 2 ≤ d) (h : ℕ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hh : ∀ k, |h k| ≤ ξ)
    (k : ℕ) : |dseq d h k| ≤ ξ / 2 := by
  induction k with
  | zero => simp [dseq]; linarith
  | succ k ih =>
    have := dseq_succ_abs hd h k
    have := pd_le_half hd
    have := hh k
    have := pd_pos' hd
    nlinarith [abs_nonneg (dseq d h k)]

private lemma dseq_sq_step (hd : 2 ≤ d) (h : ℕ → ℝ) (k : ℕ) :
    dseq d h (k + 1) ^ 2 ≤ dseq d h k ^ 2 / 2 + h k ^ 2 / 8 := by
  have h1 := dseq_succ_abs hd h k
  have hp := pd_le_half hd
  have hp0 := pd_pos' hd
  have a0 := abs_nonneg (dseq d h k)
  have b0 := abs_nonneg (h k)
  have h2 : |dseq d h (k + 1)| ≤ |dseq d h k| / 2 + |h k| / 4 := by nlinarith
  have h3 : dseq d h (k + 1) ^ 2 ≤ (|dseq d h k| / 2 + |h k| / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have e1 := sq_abs (dseq d h k)
  have e2 := sq_abs (h k)
  nlinarith [sq_nonneg (|dseq d h k| / 2 - |h k| / 4)]

private lemma sum_dseq_sq (hd : 2 ≤ d) (h : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ range t, dseq d h k ^ 2 + 2 * dseq d h t ^ 2 ≤ (∑ k ∈ range t, h k ^ 2) / 4 := by
  induction t with
  | zero => simp [dseq]
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := dseq_sq_step hd h t
    linarith

private lemma eps_succ (h : ℕ → ℝ) (k : ℕ) :
    eps d h (k + 1) = -(pd d) * eps d h k + Rr d h k := by
  have hu : useq d h (k + 1) = h k + (-(pd d)) * useq d h k := rfl
  unfold eps Rr
  rw [hu, dseq_succ]
  unfold tau
  ring

private lemma Rr_abs (hd : 2 ≤ d) (h : ℕ → ℝ) (k : ℕ) :
    |Rr d h k| ≤ h k ^ 2 / 2 + dseq d h k ^ 2 / 4 := by
  have ht := tau_mem hd h k
  have h1 := tilt_second ht.1 ht.2 (h k)
  have hp := pd_le_half hd
  have hp0 := pd_pos' hd
  have hz0 := p0_pos d
  have hz1 := p0_lt_one (d := d) (by omega)
  have e : Rr d h k = (tilt (tau d h k) (h k) - tau d h k - tau d h k * (1 - tau d h k) * h k) +
      (-(pd d) * dseq d h k) * (1 - tau d h k - p0 d) * h k := by
    unfold Rr tau; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2 : |(-(pd d) * dseq d h k) * (1 - tau d h k - p0 d) * h k| ≤
      |dseq d h k| * |h k| / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hp0]
    have : |1 - tau d h k - p0 d| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have a0 := abs_nonneg (dseq d h k)
    have b0 := abs_nonneg (h k)
    calc pd d * |dseq d h k| * |1 - tau d h k - p0 d| * |h k|
        ≤ (1 / 2) * |dseq d h k| * 1 * |h k| := by gcongr
      _ = _ := by ring
  have a0 := sq_abs (dseq d h k)
  have b0 := sq_abs (h k)
  nlinarith [sq_nonneg (|dseq d h k| - |h k|)]

private lemma sum_abs_eps (hd : 2 ≤ d) (h : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ range t, |eps d h k| + 2 * |eps d h t| ≤ 2 * ∑ k ∈ range t, |Rr d h k| := by
  induction t with
  | zero => simp [eps, dseq, useq]
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : |eps d h (t + 1)| ≤ |eps d h t| / 2 + |Rr d h t| := by
      rw [eps_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos (pd_pos' hd)]
      have := pd_le_half hd
      nlinarith [abs_nonneg (eps d h t)]
    linarith

private lemma term_err (hd : 2 ≤ d) (h : ℕ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hh : ∀ k, |h k| ≤ ξ)
    (k : ℕ) :
    |(-(p0 d) * h k + cgf (tau d h k) (h k)) -
        1 / 2 * (p0 d * (1 - p0 d)) * (h k ^ 2 + 2 * (-(pd d)) * h k * useq d h k)| ≤
      ξ / 2 * |eps d h k| + 3 * ξ / 8 * h k ^ 2 := by
  have ht := tau_mem hd h k
  have hE := cgf_third ht.1 ht.2 (h k)
  have hδ := dseq_abs_le hd h hξ hh k
  have hp := pd_le_half hd
  have hp0 := pd_pos' hd
  have hz0 := p0_pos d
  have hz1 := p0_lt_one (d := d) (by omega)
  have hk := hh k
  have e : (-(p0 d) * h k + cgf (tau d h k) (h k)) -
        1 / 2 * (p0 d * (1 - p0 d)) * (h k ^ 2 + 2 * (-(pd d)) * h k * useq d h k) =
      (cgf (tau d h k) (h k) - tau d h k * h k - tau d h k * (1 - tau d h k) * h k ^ 2 / 2) -
        pd d * eps d h k * h k -
        1 / 2 * (pd d * dseq d h k * (1 - tau d h k - p0 d)) * h k ^ 2 := by
    unfold eps tau; ring
  rw [e]
  have hh2 : |h k| ^ 3 ≤ ξ * h k ^ 2 := by
    have : |h k| ^ 3 = |h k| * h k ^ 2 := by rw [← sq_abs (h k)]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hA : |pd d * eps d h k * h k| ≤ ξ / 2 * |eps d h k| := by
    rw [abs_mul, abs_mul, abs_of_pos hp0]
    have := abs_nonneg (eps d h k)
    have := abs_nonneg (h k)
    calc pd d * |eps d h k| * |h k| ≤ (1 / 2) * |eps d h k| * ξ := by gcongr
      _ = _ := by ring
  have hB : |1 / 2 * (pd d * dseq d h k * (1 - tau d h k - p0 d)) * h k ^ 2| ≤ ξ / 8 * h k ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg (h k))]
    have h1 : |1 - tau d h k - p0 d| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := abs_nonneg (dseq d h k)
    have := abs_nonneg (1 - tau d h k - p0 d)
    have h3 : pd d * |dseq d h k| * |1 - tau d h k - p0 d| ≤ (1 / 2) * (ξ / 2) * 1 := by
      gcongr
    nlinarith [sq_nonneg (h k)]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add hE hA)) hB).trans ?_
  nlinarith [sq_nonneg (h k)]

private lemma main_seq (hd : 2 ≤ d) (h : ℕ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hh : ∀ k, |h k| ≤ ξ)
    (t : ℕ) :
    |Real.log (Np d h t) - 1 / 2 * (p0 d * (1 - p0 d)) *
        ∑ k ∈ range t, (h k ^ 2 + 2 * (-(pd d)) * h k * useq d h k)| ≤
      ξ * ∑ k ∈ range t, h k ^ 2 := by
  rw [log_Np hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => term_err hd h hξ hh k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hR : ∑ k ∈ range t, |Rr d h k| ≤
      (∑ k ∈ range t, h k ^ 2) / 2 + (∑ k ∈ range t, dseq d h k ^ 2) / 4 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => Rr_abs hd h k
  have hA := sum_dseq_sq hd h t
  have hB := sum_abs_eps hd h t
  have hB0 := abs_nonneg (eps d h t)
  have hd0 : 0 ≤ dseq d h t ^ 2 := sq_nonneg _
  have hBH : ∑ k ∈ range t, |eps d h k| ≤ 9 * (∑ k ∈ range t, h k ^ 2) / 8 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hBH hξ
  have h2 := mul_nonneg hξ (Finset.sum_nonneg fun k (_ : k ∈ range t) => sq_nonneg (h k))
  linarith

private lemma conv_u (h : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ range t, h j * (-(pd d)) ^ (t - j) = -(pd d) * useq d h t := by
  induction t with
  | zero => simp [useq]
  | succ t ih =>
    have hs : ∑ j ∈ range t, h j * (-(pd d)) ^ (t + 1 - j) =
        (-(pd d)) * ∑ j ∈ range t, h j * (-(pd d)) ^ (t - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : t + 1 - j = (t - j) + 1 := by have := mem_range.1 hj; omega
      rw [this, pow_succ]; ring
    have hu : useq d h (t + 1) = h t + (-(pd d)) * useq d h t := rfl
    rw [Finset.sum_range_succ, hs, ih, hu]
    simp
    ring

private lemma sum_sq_succ (F : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ range (t + 1), ∑ k ∈ range (t + 1), F j k =
      ∑ j ∈ range t, ∑ k ∈ range t, F j k + ∑ j ∈ range t, F j t + ∑ k ∈ range t, F t k +
        F t t := by
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

private lemma Qd_eq (h : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ range t, ∑ k ∈ range t, h j * h k * (-(pd d)) ^ idxDist j k =
      ∑ k ∈ range t, (h k ^ 2 + 2 * (-(pd d)) * h k * useq d h k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_sq_succ (fun j k => h j * h k * (-(pd d)) ^ idxDist j k), ih,
      Finset.sum_range_succ (fun k => h k ^ 2 + 2 * (-(pd d)) * h k * useq d h k)]
    have e1 : ∑ j ∈ range t, h j * h t * (-(pd d)) ^ idxDist j t =
        h t * (-(pd d) * useq d h t) := by
      rw [← conv_u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : idxDist j t = t - j := by unfold idxDist; have := mem_range.1 hj; omega
      rw [this]; ring
    have e2 : ∑ k ∈ range t, h t * h k * (-(pd d)) ^ idxDist t k =
        h t * (-(pd d) * useq d h t) := by
      rw [← conv_u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : idxDist t j = t - j := by unfold idxDist; have := mem_range.1 hj; omega
      rw [this]; ring
    have e3 : idxDist t t = 0 := by unfold idxDist; omega
    simp only [e1, e2, e3, pow_zero]
    ring

private lemma statExp_sq (hd : 2 ≤ d) (t : ℕ) (h : ℕ → ℝ) :
    statExp d t (fun I => (∑ k ∈ range t, h k * (boolSeq I k - p0 d)) ^ 2) =
      p0 d * (1 - p0 d) *
        ∑ j ∈ range t, ∑ k ∈ range t, h j * h k * (-(pd d)) ^ idxDist j k := by
  have e : ∀ I : Fin t → Bool, (∑ k ∈ range t, h k * (boolSeq I k - p0 d)) ^ 2 =
      ∑ j : Fin t, ∑ k : Fin t, (h j * h k) *
        ((boolSeq I j.val - p0 d) * (boolSeq I k.val - p0 d)) := by
    intro I
    rw [← Fin.sum_univ_eq_sum_range (fun k => h k * (boolSeq I k - p0 d)) t, sq,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ I : Fin t → Bool, statLaw d t I * ∑ j : Fin t, ∑ k : Fin t, (h j * h k) *
      ((boolSeq I j.val - p0 d) * (boolSeq I k.val - p0 d)) =
      ∑ j : Fin t, ∑ k : Fin t, (h j * h k) * (statLaw d t I *
      ((boolSeq I j.val - p0 d) * (boolSeq I k.val - p0 d))) := by
    intro I
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  unfold statExp
  simp only [e, e2]
  rw [Finset.sum_comm]
  have e3 : ∀ j : Fin t, ∑ I : Fin t → Bool, ∑ k : Fin t, (h j * h k) * (statLaw d t I *
      ((boolSeq I j.val - p0 d) * (boolSeq I k.val - p0 d))) =
      ∑ k : Fin t, (h j * h k) * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist j.val k.val) := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (stat_chain_cov_proof hd t j k).2
  rw [Finset.sum_congr rfl fun j _ => e3 j,
    Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range
      (fun k => (h j.val * h k) * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist j.val k)) t,
    Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range t,
      (h j * h k) * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist j k)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end filter

/-- Node 9 (`proof/chain.md:55–61`): third-order cumulant bound for the tilted 2-state chain. -/
theorem tilted_chain_mix_proof {d : ℕ} (hd : 2 ≤ d) : TiltedChainMixStmt d := by
  refine ⟨1, zero_le_one, ?_⟩
  intro t hF ξ hξ0 hξ1 hb
  dsimp only
  set h' : ℕ → ℝ := fun k => if hk : k < t then hF ⟨k, hk⟩ else 0 with hh'
  have hbd : ∀ k, |h' k| ≤ ξ := by
    intro k
    simp only [hh']
    split_ifs with hk
    · exact hb _
    · simpa using hξ0
  have hL : ∀ I : Fin t → Bool, ∑ k : Fin t, hF k * (boolSeq I k.val - p0 d) =
      ∑ k ∈ range t, h' k * (boolSeq I k - p0 d) := by
    intro I
    rw [← Fin.sum_univ_eq_sum_range (fun k => h' k * (boolSeq I k - p0 d)) t]
    exact Finset.sum_congr rfl fun k _ => by simp [hh', k.2]
  have hH : ∑ k : Fin t, hF k ^ 2 = ∑ k ∈ range t, h' k ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => h' k ^ 2) t]
    exact Finset.sum_congr rfl fun k _ => by simp [hh', k.2]
  simp only [hL, hH]
  rcases t with _ | t
  · simp [statExp, statLaw]
  · rw [statExp_exp_eq hd h' t, statExp_sq hd, Qd_eq]
    have := main_seq hd h' hξ0 hbd (t + 1)
    simpa [mul_assoc] using this

end N
end SCChain
end CritFPTAS
