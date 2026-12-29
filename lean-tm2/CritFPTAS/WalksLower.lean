import CritFPTAS.WalksDisp

/-!
# Ingredients of Lemma `lem:lowerflow` (green.tex §`sec:greenrows`)

Proved here:
* `scaleIdx_bounds`: on class `R = 2^k`, `e^{-2R} < h ≤ e^{1-R}`;
* `CJg_ge`: `C J g ≥ g - s` (from `mean_flow`), and the iterate
  `KK_iterate`: `K_l g ≥ J g - Σ_{i=1}^{l-1} K_i s` (entrywise);
* `pair_KK_iterate`: `⟨x, K_l g⟩ ≥ ⟨x, J g⟩ - (l-1)(d+1) max x` for `0 ≤ x ≤ M`;
* `Qop_lower`: `⟨y, Q_R y⟩ ≥ -δ ‖y‖²` with `δ = (1/r) Σ_{j=r}^{2r-1} E_j` from (T3).
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Class bounds: if `0 < x ≤ 1` has class `k` (`R = 2^k`) then `e^{-2R} < x ≤ e^{1-R}`. -/
lemma scaleIdx_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.exp (-(2 * 2 ^ scaleIdx x : ℝ)) < x ∧ x ≤ Real.exp (1 - 2 ^ scaleIdx x) := by
  set y := max 1 (Real.log (1 / x)) with hy
  have hy1 : 1 ≤ y := le_max_left _ _
  set n := ⌊y⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hy1)
  have hk1 : 2 ^ scaleIdx x ≤ n := by
    unfold scaleIdx; rw [← hy, ← hn]; exact Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (scaleIdx x + 1) := by
    unfold scaleIdx; rw [← hy, ← hn]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y < n + 1 := Nat.lt_floor_add_one y
  have hR1 : ((2 ^ scaleIdx x : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast hk1) hny
  have hR2 : y < 2 * ((2 ^ scaleIdx x : ℕ) : ℝ) := by
    have : ((n : ℝ) + 1) ≤ ((2 ^ (scaleIdx x + 1) : ℕ) : ℝ) := by exact_mod_cast hk2
    push_cast at this ⊢; rw [pow_succ] at this; linarith
  push_cast at hR1 hR2
  have hlx : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  constructor
  · rw [← Real.lt_log_iff_exp_lt hx0]
    have : Real.log (1 / x) ≤ y := le_max_right _ _
    linarith
  · rw [← Real.log_le_iff_le_exp hx0]
    rcases le_total 1 (Real.log (1 / x)) with h | h
    · have : y = Real.log (1 / x) := max_eq_right h
      linarith
    · have : y = 1 := max_eq_left h
      linarith

/-- `C J g ≥ g - s` entrywise (green.tex `eq:meanflow`). -/
lemma CJg_ge (hd : 1 ≤ d) (q : V × Fin (d + 1)) :
    gvec σ a q - svec a q ≤ ((Cd V d * σ.Jm) *ᵥ gvec σ a) q := by
  have hmf := congrFun (mean_flow σ a hd) q
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmf
  rw [hmf]
  have h1 := Cd_mulVec_nonneg (V := V) hd (fvec_nonneg σ a hd) q
  have h2 : 0 ≤ ((Cd V d * σ.Jm) *ᵥ svec a) q := by
    rw [← Matrix.mulVec_mulVec]
    exact Cd_mulVec_nonneg hd (fun p => by rw [σ.Jm_mulVec]; exact svec_nonneg a _) q
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg h3 h1, mul_nonneg h4 h2]

omit [DecidableRel G.Adj] in
lemma mulVec_mono {M : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x y : V × Fin (d + 1) → ℝ} (hxy : ∀ i, x i ≤ y i) (q : V × Fin (d + 1)) :
    (M *ᵥ x) q ≤ (M *ᵥ y) q :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hxy p) (hM q p)

lemma KK_succ {l : ℕ} (hl : 1 ≤ l) : KK σ (l + 1) = KK σ l * (Cd V d * σ.Jm) := by
  unfold KK Kop
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [show 1 + m + 1 - 1 = m + 1 by omega, show 1 + m - 1 = m by omega, pow_succ,
    Matrix.mul_assoc]

/-- The iterate (green.tex proof of `lem:lowerflow`): `K_l g ≥ J g - Σ_{i=1}^{l-1} K_i s`. -/
lemma KK_iterate (hd : 1 ≤ d) {l : ℕ} (hl : 1 ≤ l) (q : V × Fin (d + 1)) :
    (σ.Jm *ᵥ gvec σ a) q - ∑ i ∈ Finset.Ico 1 l, (KK σ i *ᵥ svec a) q ≤
      (KK σ l *ᵥ gvec σ a) q := by
  induction l, hl using Nat.le_induction generalizing q with
  | base => simp [KK_one]
  | succ l hl ih =>
    rw [KK_succ σ hl, ← Matrix.mulVec_mulVec, Finset.sum_Ico_succ_top hl]
    have hmono := mulVec_mono (KK_nonneg σ hd l) (fun p => CJg_ge σ a hd p) q
    rw [show (fun p => gvec σ a p - svec a p) = gvec σ a - svec a from rfl, Matrix.mulVec_sub,
      Pi.sub_apply] at hmono
    linarith [ih q]

lemma sum_KK_mulVec (hd : 1 ≤ d) (t : ℕ) (x : V × Fin (d + 1) → ℝ) :
    ∑ q, (KK σ t *ᵥ x) q = ∑ p, x p := by
  have hcol := vecMul_one_KK σ hd t
  have : ∑ q, (KK σ t *ᵥ x) q = ((fun _ => (1 : ℝ)) ᵥ* KK σ t) ⬝ᵥ x := by
    rw [← Matrix.dotProduct_mulVec]; simp [dotProduct]
  rw [this, hcol]; simp [dotProduct]

/-- Pairing form of the iterate: for `0 ≤ x ≤ M`,
`⟨x, K_l g⟩ ≥ ⟨x, J g⟩ - (l-1)(d+1) M`. -/
lemma pair_KK_iterate (hd : 1 ≤ d) {l : ℕ} (hl : 1 ≤ l) (x : V × Fin (d + 1) → ℝ) (M : ℝ)
    (hx0 : ∀ q, 0 ≤ x q) (hxM : ∀ q, x q ≤ M) :
    x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - ((l : ℝ) - 1) * ((d : ℝ) + 1) * M ≤
      x ⬝ᵥ (KK σ l *ᵥ gvec σ a) := by
  have h1 : x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - ∑ i ∈ Finset.Ico 1 l, x ⬝ᵥ (KK σ i *ᵥ svec a) ≤
      x ⬝ᵥ (KK σ l *ᵥ gvec σ a) := by
    have : x ⬝ᵥ (σ.Jm *ᵥ gvec σ a) - ∑ i ∈ Finset.Ico 1 l, x ⬝ᵥ (KK σ i *ᵥ svec a) =
        ∑ q, x q * ((σ.Jm *ᵥ gvec σ a) q - ∑ i ∈ Finset.Ico 1 l, (KK σ i *ᵥ svec a) q) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.Ico 1 l)]
    rw [this]
    exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (KK_iterate σ a hd hl q) (hx0 q)
  have h2 : ∀ i, x ⬝ᵥ (KK σ i *ᵥ svec a) ≤ ((d : ℝ) + 1) * M := by
    intro i
    have hs : ∀ q, 0 ≤ (KK σ i *ᵥ svec a) q := fun q =>
      Finset.sum_nonneg fun p _ => mul_nonneg (KK_nonneg σ hd i q p) (svec_nonneg a p)
    calc x ⬝ᵥ (KK σ i *ᵥ svec a) ≤ ∑ q, M * (KK σ i *ᵥ svec a) q :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hxM q) (hs q)
      _ = ((d : ℝ) + 1) * M := by rw [← Finset.mul_sum, sum_KK_mulVec σ hd, svec_sum]; ring
  have h3 : ∑ i ∈ Finset.Ico 1 l, x ⬝ᵥ (KK σ i *ᵥ svec a) ≤ ((l : ℝ) - 1) * ((d : ℝ) + 1) * M := by
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [Nat.cast_sub hl]; ring_nf; rfl
  linarith

/-- The error term of (T3) for `K_{2j+2}`. -/
noncomputable def evenErr (d j : ℕ) : ℝ :=
  (1 / (d : ℝ)) ^ (2 * j + 1) + 6 * (1 + 1 / (d : ℝ)) / (1 / (d : ℝ)) *
    ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 / (d : ℝ)) ^ (2 * j)

/-- `Q_R ⪰ -δ` with `δ = (1/r) Σ_{j=r}^{2r-1} evenErr (j-1)` (from (T3)). -/
lemma Qop_lower (hd : 2 ≤ d) (D₀ k : ℕ) (y : V × Fin (d + 1) → ℝ) :
    -((1 / (rr D₀ k : ℝ)) * (∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), evenErr d (j - 1)) *
      (y ⬝ᵥ y)) ≤ y ⬝ᵥ (Qop σ D₀ k *ᵥ y) := by
  unfold Qop
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hr : (0 : ℝ) ≤ 1 / (rr D₀ k : ℝ) := by positivity
  have hsum : -((∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), evenErr d (j - 1)) * (y ⬝ᵥ y)) ≤
      ∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), y ⬝ᵥ (KK σ (2 * j) *ᵥ y) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := by
      rw [Finset.mem_Ico] at hj; omega
    have := graph_even_nb_lower σ hd (j - 1) y
    simp only [KK, show 2 * j - 1 = 2 * (j - 1) + 1 by omega]
    unfold evenErr; exact this
  have := mul_le_mul_of_nonneg_left hsum hr
  linarith

/-- **Jensen** for a nonnegative quadratic form and sub-probability weights:
`Q(Σ w_i b_i) ≤ Σ w_i Q(b_i)` when `Q(z) = z ⬝ M z ≥ 0` for all `z`. -/
lemma jensen_quad {ι P : Type*} [Fintype P] (s : Finset ι) (M : Matrix P P ℝ)
    (hM : ∀ z : P → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z)) (w : ι → ℝ) (b : ι → P → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i • b i) ⬝ᵥ (M *ᵥ ∑ i ∈ s, w i • b i) ≤
      ∑ i ∈ s, w i * (b i ⬝ᵥ (M *ᵥ b i)) := by
  set m := ∑ i ∈ s, w i • b i
  have hid : ∑ i ∈ s, w i * ((b i - m) ⬝ᵥ (M *ᵥ (b i - m))) + (1 - ∑ i ∈ s, w i) * (m ⬝ᵥ (M *ᵥ m))
      = ∑ i ∈ s, w i * (b i ⬝ᵥ (M *ᵥ b i)) - m ⬝ᵥ (M *ᵥ m) := by
    have e1 : ∀ i, (b i - m) ⬝ᵥ (M *ᵥ (b i - m)) = b i ⬝ᵥ (M *ᵥ b i) - b i ⬝ᵥ (M *ᵥ m) -
        m ⬝ᵥ (M *ᵥ b i) + m ⬝ᵥ (M *ᵥ m) := by
      intro i; rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
    have e2 : ∑ i ∈ s, w i * (b i ⬝ᵥ (M *ᵥ m)) = m ⬝ᵥ (M *ᵥ m) := by
      simp only [m, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have e3 : ∑ i ∈ s, w i * (m ⬝ᵥ (M *ᵥ b i)) = m ⬝ᵥ (M *ᵥ m) := by
      conv_rhs => rw [show M *ᵥ m = ∑ i ∈ s, w i • (M *ᵥ b i) by
        simp only [m, Matrix.mulVec_sum, Matrix.mulVec_smul]]
      rw [dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
    simp only [e1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e3,
      ← Finset.sum_mul]
    ring
  have h0 : 0 ≤ ∑ i ∈ s, w i * ((b i - m) ⬝ᵥ (M *ᵥ (b i - m))) + (1 - ∑ i ∈ s, w i) *
      (m ⬝ᵥ (M *ᵥ m)) :=
    add_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hM _))
      (mul_nonneg (by linarith) (hM _))
  linarith

lemma KK_mulVec_one (hd : 1 ≤ d) (t : ℕ) : KK σ t *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  have hJ : σ.Jm *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by funext p; simp [σ.Jm_mulVec]
  have hC : Cd V d *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext q; rw [Cd_mulVec_eq hd]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [Finset.card_erase_of_mem, hd0]
  have hCJ : (Cd V d * σ.Jm) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    rw [← Matrix.mulVec_mulVec, hJ, hC]
  have hpow : ∀ m : ℕ, ((Cd V d * σ.Jm) ^ m) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hCJ, ih]
  unfold KK Kop
  rw [← Matrix.mulVec_mulVec, hpow, hJ]

lemma KK_transpose (t : ℕ) : (KK σ t)ᵀ = KK σ t := by
  have hCT : (Cd V d)ᵀ = Cd V d := by
    simp [Cop, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  have hcomm : ∀ m : ℕ, (σ.Jm * Cd V d) ^ m * σ.Jm = σ.Jm * (Cd V d * σ.Jm) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_assoc, show σ.Jm * Cd V d * σ.Jm = σ.Jm * (Cd V d * σ.Jm) by
        rw [Matrix.mul_assoc], ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]
  unfold KK Kop
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, hCT, σ.Jm_transpose,
    hcomm]

lemma Qop_transpose (D₀ k : ℕ) : (Qop σ D₀ k)ᵀ = Qop σ D₀ k := by
  unfold Qop
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  simp only [KK_transpose]

lemma Qop_mulVec_one (hd : 1 ≤ d) (D₀ k : ℕ) (q : V × Fin (d + 1)) :
    (Qop σ D₀ k *ᵥ (fun _ => (1 : ℝ))) q ≤ 1 := by
  unfold Qop
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [KK_mulVec_one σ hd, Pi.smul_apply, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    nsmul_eq_mul]
  rw [show 2 * rr D₀ k - rr D₀ k = rr D₀ k by omega]
  simp only [Pi.mul_apply, Pi.natCast_apply, mul_one]
  by_cases h : (rr D₀ k : ℝ) = 0
  · rw [h]; simp
  · rw [one_div_mul_cancel h]

omit [DecidableRel G.Adj] in
/-- A nonnegative matrix with row and column sums `≤ 1` is a contraction for the quadratic
form: `y ⬝ M y ≤ y ⬝ y`. -/
lemma quad_le_of_substoch {M : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) (hcol : ∀ j, ∑ i, M i j ≤ 1)
    (y : V × Fin (d + 1) → ℝ) : y ⬝ᵥ (M *ᵥ y) ≤ y ⬝ᵥ y := by
  have hpt : ∀ i j, y i * (M i j * y j) ≤ M i j * (y i ^ 2 + y j ^ 2) / 2 := by
    intro i j; nlinarith [mul_nonneg (h0 i j) (sq_nonneg (y i - y j))]
  have e1 : ∑ i, ∑ j, M i j * y i ^ 2 ≤ y ⬝ᵥ y := by
    calc ∑ i, ∑ j, M i j * y i ^ 2 = ∑ i, y i ^ 2 * ∑ j, M i j := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, y i ^ 2 * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = y ⬝ᵥ y := by simp [dotProduct, sq]
  have e2 : ∑ i, ∑ j, M i j * y j ^ 2 ≤ y ⬝ᵥ y := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, M i j * y j ^ 2 = ∑ j, y j ^ 2 * ∑ i, M i j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j, y j ^ 2 * 1 := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
      _ = y ⬝ᵥ y := by simp [dotProduct, sq]
  have e0 : y ⬝ᵥ (M *ᵥ y) ≤ (∑ i, ∑ j, M i j * y i ^ 2 + ∑ i, ∑ j, M i j * y j ^ 2) / 2 := by
    calc y ⬝ᵥ (M *ᵥ y) = ∑ i, ∑ j, y i * (M i j * y j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, M i j * (y i ^ 2 + y j ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = _ := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma Qop_quad_le (hd : 1 ≤ d) (D₀ k : ℕ) (y : V × Fin (d + 1) → ℝ) :
    y ⬝ᵥ (Qop σ D₀ k *ᵥ y) ≤ y ⬝ᵥ y := by
  have hrow : ∀ i, ∑ j, Qop σ D₀ k i j ≤ 1 := fun i => by
    have := Qop_mulVec_one σ hd D₀ k i
    simpa [Matrix.mulVec, dotProduct] using this
  refine quad_le_of_substoch (Qop_nonneg σ hd D₀ k) hrow (fun j => ?_) y
  have := hrow j
  rw [← Qop_transpose σ D₀ k] at this
  simpa [Matrix.transpose_apply] using this

omit [DecidableRel G.Adj] in
/-- Cauchy–Schwarz without square roots for a symmetric nonnegative form:
`2 x⬝My ≤ ε x⬝Mx + ε⁻¹ y⬝My`. -/
lemma two_bilin_le {M : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ} (hMT : Mᵀ = M)
    (hM : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z)) (x y : V × Fin (d + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    2 * (x ⬝ᵥ (M *ᵥ y)) ≤ ε * (x ⬝ᵥ (M *ᵥ x)) + ε⁻¹ * (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have h := hM (ε • x - y)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym] at h
  rw [← mul_le_mul_iff_of_pos_left hε]
  have e : ε * (ε * (x ⬝ᵥ (M *ᵥ x)) + ε⁻¹ * (y ⬝ᵥ (M *ᵥ y))) =
      ε * (ε * (x ⬝ᵥ (M *ᵥ x))) + y ⬝ᵥ (M *ᵥ y) := by field_simp
  rw [e]; nlinarith [h]

end Walks
end CritFPTAS
