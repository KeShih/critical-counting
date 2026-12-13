import CriticalCounting.HardCore.Contraction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Backward ridge regression: the deterministic error recursion of §2

Paper, §2 ("Backward regression"): "Starting at `p̂_H = 0`, evaluate the response
`r_t = F(C(q̂))` on the records at time `t` ... Regress `r_t` on current base tests by squared
error under `ν_t` plus `τ` times squared Euclidean coefficient norm, obtaining `p̂_t`. ...
Set `a_t = ‖p̂_t − p_t‖_{2,μ_t}`. Orthogonal projection in the augmented space of records and
penalized coefficients gives
`a_t ≤ ‖r_t − p_t‖_{2,ν_t} + O(δ) ≤ ((1/d) Σ_i ‖q̂_i − q_i‖²_{2,ν_t})^{1/2} + O(δ^{1/4})
 ≤ a_{t+1} + O(δ^{1/4})`. The middle inequality uses the empirical nonlinear identity,
nonexpansive clipping and the root-mean-square contraction of `F`; the last uses Gram matching
and the true pushforward. Since `a_H = 0`, the deterministic initial prediction has error
`O((H + 1) δ^{1/4})`."

This file proves the deterministic parts of that chain:

* `pythag_of_min`: a minimiser of `‖r − x‖` along all lines through `x` satisfies Pythagoras
  (the projection step, abstractly).
* `ridge_error` ("orthogonal projection in the augmented space"): for the exact ridge objective
  on a finite weighted record set, any minimiser `ĉ` and any comparator `c`, target `p`:
  `‖fit ĉ − p‖_ν ≤ ‖r − p‖_ν + 2‖p − fit c‖_ν + √τ ‖c‖₂`.
* `wnorm_angF_clip_le` (middle inequality): with clipping `C` to `[0,2]` and `F = F_{λ_c}`,
  `‖F(C q̂) − F(C q)‖_ν ≤ ((1/d) Σ_i ‖q̂_i − q_i‖²_ν)^{1/2}`.
* `backward_chain`: assembling the three inequalities with the analytic inputs as explicit
  hypotheses (`h_proj`, `h_ident`, `h_pull`), `a_0 ≤ H (κ₁ + κ₂ + κ₃)` when `a_H = 0`.

The analytic inputs themselves (the forecast estimate of Appendices D–E, the Gram-matching
measures of §2/Appendix A and the empirical nonlinear identity) are **not** proved here; they
are the hypotheses `h_proj`, `h_ident`, `h_pull` of `backward_chain`.
-/

noncomputable section

namespace CriticalCounting

open Real Finset

/-! ### Weighted L² seminorm on a finite record set -/

section WNorm

variable {Ω : Type*} [Fintype Ω]

/-- The weighted `L²` seminorm `‖f‖_ν = (Σ_x ν(x) f(x)²)^{1/2}` on finitely many records. -/
def wnorm (ν : Ω → ℝ) (f : Ω → ℝ) : ℝ := √(∑ x, ν x * f x ^ 2)

/-- The isometric embedding `f ↦ (√ν(x) f(x))_x` into Euclidean space. -/
def wemb (ν : Ω → ℝ) (f : Ω → ℝ) : EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 (fun x => √(ν x) * f x)

lemma wnorm_eq_norm {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (f : Ω → ℝ) :
    wnorm ν f = ‖wemb ν f‖ := by
  rw [EuclideanSpace.norm_eq, wnorm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [wemb, Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt (hν x)]

lemma wnorm_nonneg (ν : Ω → ℝ) (f : Ω → ℝ) : 0 ≤ wnorm ν f := sqrt_nonneg _

lemma wnorm_sq {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (f : Ω → ℝ) :
    wnorm ν f ^ 2 = ∑ x, ν x * f x ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _))

/-- Triangle inequality for `‖·‖_ν`. -/
lemma wnorm_sub_le {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (f g h : Ω → ℝ) :
    wnorm ν (fun x => f x - h x) ≤ wnorm ν (fun x => f x - g x) + wnorm ν (fun x => g x - h x) := by
  rw [wnorm_eq_norm hν, wnorm_eq_norm hν, wnorm_eq_norm hν]
  have : wemb ν (fun x => f x - h x) = wemb ν (fun x => f x - g x) + wemb ν (fun x => g x - h x) := by
    simp only [wemb, ← WithLp.toLp_add]
    congr 1; funext x; simp only [Pi.add_apply]; ring
  rw [this]; exact norm_add_le _ _

lemma wnorm_comm (ν : Ω → ℝ) (f g : Ω → ℝ) :
    wnorm ν (fun x => f x - g x) = wnorm ν (fun x => g x - f x) := by
  unfold wnorm; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma wnorm_mono {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) {f g : Ω → ℝ} (h : ∀ x, |f x| ≤ |g x|) :
    wnorm ν f ≤ wnorm ν g := by
  unfold wnorm
  apply sqrt_le_sqrt
  apply Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν x)
  rw [← sq_abs (f x), ← sq_abs (g x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

end WNorm

/-! ### The projection step -/

/-- If `x` minimises `‖r − ·‖` on every line through `x` towards `u`, then
`‖u − x‖² + ‖r − x‖² = ‖r − u‖²`. -/
theorem pythag_of_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r x u : E)
    (hmin : ∀ s : ℝ, ‖r - x‖ ≤ ‖r - (x + s • (u - x))‖) :
    ‖u - x‖ ^ 2 + ‖r - x‖ ^ 2 = ‖r - u‖ ^ 2 := by
  set w := u - x
  set a := inner ℝ (r - x) w
  set b := ‖w‖ ^ 2
  have hexp : ∀ s : ℝ, ‖r - (x + s • w)‖ ^ 2 = ‖r - x‖ ^ 2 - 2 * s * a + s ^ 2 * b := by
    intro s
    rw [show r - (x + s • w) = (r - x) - s • w by abel, norm_sub_sq_real, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hle : ∀ s : ℝ, 2 * s * a ≤ s ^ 2 * b := by
    intro s
    have h1 := hmin s
    have h2 : ‖r - x‖ ^ 2 ≤ ‖r - (x + s • w)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hexp s] at h2
    linarith
  have hb : 0 ≤ b := sq_nonneg _
  have ha : a = 0 := by
    have h := hle (a / (b + 1))
    have hb1 : 0 < b + 1 := by linarith
    have : a ^ 2 * (b + 2) ≤ 0 := by
      have h' : 2 * a * a * (b + 1) ≤ a ^ 2 * b := by
        have := mul_le_mul_of_nonneg_right h (sq_nonneg (b + 1))
        field_simp at this
        nlinarith [this]
      nlinarith
    have : a ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith [sq_nonneg a]
  have := hexp 1
  rw [one_smul, add_sub_cancel] at this
  rw [this, ha]
  ring

/-! ### Ridge regression on a finite weighted record set -/

section Ridge

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- The fitted function `Σ_k c_k φ_k` of coefficients `c` on the base tests `φ`. -/
def fit (φ : ι → Ω → ℝ) (c : ι → ℝ) : Ω → ℝ := fun x => ∑ k, c k * φ k x

/-- Ridge objective: weighted squared error plus `τ` times squared Euclidean coefficient norm. -/
def ridgeObj (ν : Ω → ℝ) (φ : ι → Ω → ℝ) (τ : ℝ) (r : Ω → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ x, ν x * (r x - fit φ c x) ^ 2 + τ * ∑ k, c k ^ 2

/-- The augmented embedding (records ⊕ penalised coefficients). -/
def augEmb (ν : Ω → ℝ) (φ : ι → Ω → ℝ) (τ : ℝ) (c : ι → ℝ) : EuclideanSpace ℝ (Ω ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun x => √(ν x) * fit φ c x) (fun k => √τ * c k))

/-- The augmented response `(√ν r, 0)`. -/
def augResp (ν : Ω → ℝ) (r : Ω → ℝ) : EuclideanSpace ℝ (Ω ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun x => √(ν x) * r x) (fun _ => 0))

lemma norm_augResp_sub_sq {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (φ : ι → Ω → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (r : Ω → ℝ) (c : ι → ℝ) :
    ‖augResp (ι := ι) ν r - augEmb ν φ τ c‖ ^ 2 = ridgeObj ν φ τ r c := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ridgeObj, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [augResp, augEmb, PiLp.sub_apply, Sum.elim_inl, Real.norm_eq_abs, sq_abs]
    rw [← mul_sub, mul_pow, sq_sqrt (hν x)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [augResp, augEmb, PiLp.sub_apply, Sum.elim_inr, Real.norm_eq_abs, sq_abs,
      zero_sub, neg_sq, mul_pow, sq_sqrt hτ]

omit [Fintype Ω] in
lemma augEmb_line (ν : Ω → ℝ) (φ : ι → Ω → ℝ) (τ : ℝ) (c₀ c : ι → ℝ) (s : ℝ) :
    augEmb ν φ τ (fun k => c₀ k + s * (c k - c₀ k))
      = augEmb ν φ τ c₀ + s • (augEmb ν φ τ c - augEmb ν φ τ c₀) := by
  ext i
  rcases i with x | k
  · simp only [augEmb, fit, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Sum.elim_inl,
      smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp only [augEmb, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Sum.elim_inr,
      smul_eq_mul]
    ring

lemma wnorm_fit_sub_le_aug {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (φ : ι → Ω → ℝ) {τ : ℝ}
    (c c' : ι → ℝ) :
    wnorm ν (fun x => fit φ c x - fit φ c' x) ≤ ‖augEmb ν φ τ c - augEmb ν φ τ c'‖ := by
  rw [wnorm, EuclideanSpace.norm_eq]
  apply sqrt_le_sqrt
  rw [Fintype.sum_sum_type]
  have h2 : 0 ≤ ∑ k, ‖(augEmb ν φ τ c - augEmb ν φ τ c') (Sum.inr k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ x, ν x * (fit φ c x - fit φ c' x) ^ 2
      = ∑ x, ‖(augEmb ν φ τ c - augEmb ν φ τ c') (Sum.inl x)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [augEmb, PiLp.sub_apply, Sum.elim_inl, Real.norm_eq_abs, sq_abs]
    rw [← mul_sub, mul_pow, sq_sqrt (hν x)]
  linarith

/-- **Ridge regression error bound** ("orthogonal projection in the augmented space").  If `ĉ`
minimises the ridge objective, then for every comparator `c` and every target `p`,
`‖fit ĉ − p‖_ν ≤ ‖r − p‖_ν + 2 ‖p − fit c‖_ν + √τ ‖c‖₂`. -/
theorem ridge_error {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (φ : ι → Ω → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (r : Ω → ℝ) (ĉ : ι → ℝ) (hmin : ∀ c, ridgeObj ν φ τ r ĉ ≤ ridgeObj ν φ τ r c)
    (c : ι → ℝ) (p : Ω → ℝ) :
    wnorm ν (fun x => fit φ ĉ x - p x)
      ≤ wnorm ν (fun x => r x - p x) + 2 * wnorm ν (fun x => p x - fit φ c x)
        + √τ * √(∑ k, c k ^ 2) := by
  set R := augResp (ι := ι) ν r
  set X := augEmb ν φ τ ĉ
  set U := augEmb ν φ τ c
  have hpy : ‖U - X‖ ^ 2 + ‖R - X‖ ^ 2 = ‖R - U‖ ^ 2 := by
    apply pythag_of_min
    intro s
    rw [← augEmb_line]
    have h1 := hmin (fun k => ĉ k + s * (c k - ĉ k))
    rw [← norm_augResp_sub_sq hν φ hτ, ← norm_augResp_sub_sq hν φ hτ] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1
  have hUX : ‖U - X‖ ≤ ‖R - U‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (two_ne_zero)).mp
    nlinarith [sq_nonneg ‖R - X‖]
  -- ‖R − U‖ = √(‖r − fit c‖²_ν + τ‖c‖²) ≤ ‖r − fit c‖_ν + √τ ‖c‖
  have hRU : ‖R - U‖ ≤ wnorm ν (fun x => r x - fit φ c x) + √τ * √(∑ k, c k ^ 2) := by
    have hsq := norm_augResp_sub_sq hν φ hτ r c
    rw [ridgeObj] at hsq
    have hA := wnorm_sq hν (fun x => r x - fit φ c x)
    have hB : (√τ * √(∑ k, c k ^ 2)) ^ 2 = τ * ∑ k, c k ^ 2 := by
      rw [mul_pow, sq_sqrt hτ, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hnn : 0 ≤ wnorm ν (fun x => r x - fit φ c x) + √τ * √(∑ k, c k ^ 2) :=
      add_nonneg (wnorm_nonneg _ _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).mp
    rw [hsq, add_sq, ← hA, hB]
    nlinarith [mul_nonneg (wnorm_nonneg ν (fun x => r x - fit φ c x))
      (mul_nonneg (sqrt_nonneg τ) (sqrt_nonneg (∑ k, c k ^ 2)))]
  have hfit := wnorm_fit_sub_le_aug hν φ (τ := τ) c ĉ
  have t1 := wnorm_sub_le hν (fit φ ĉ) (fit φ c) p
  have t2 := wnorm_sub_le hν r p (fit φ c)
  rw [wnorm_comm ν (fit φ ĉ) (fit φ c)] at t1
  rw [wnorm_comm ν (fit φ c) p] at t1
  linarith

end Ridge

/-! ### The contraction step in `L²(ν)`, with clipping -/

/-- Clipping to `[0, 2]`. -/
def clip02 (x : ℝ) : ℝ := max 0 (min x 2)

lemma abs_clip02_sub_le (x y : ℝ) : |clip02 x - clip02 y| ≤ |x - y| := by
  unfold clip02
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  -- min is 1-Lipschitz: write min a 2 = -max (-a) (-2)
  have e : ∀ a : ℝ, min a 2 = -max (-a) (-2) := fun a => by
    rw [max_neg_neg, neg_neg]
  rw [e, e, show -max (-x) (-2) - -max (-y) (-2) = -(max (-x) (-2) - max (-y) (-2)) by ring,
    abs_neg]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show -x - -y = -(x - y) by ring, abs_neg]

section Contraction

variable {Ω : Type*} [Fintype Ω]

/-- **Contraction in `L²(ν)`**: `‖F(a) − F(b)‖_ν² ≤ (1/d) Σ_i ‖a_i − b_i‖_ν²`. -/
theorem wnorm_angF_le {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (a b : Fin d → Ω → ℝ) :
    wnorm ν (fun x => angF (lamC d) (fun i => a i x) - angF (lamC d) (fun i => b i x))
      ≤ √((∑ i, wnorm ν (fun x => a i x - b i x) ^ 2) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold wnorm
  apply sqrt_le_sqrt
  simp_rw [sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _))]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  have h := angF_sq_sub_le hd (fun i => b i x) (fun i => a i x)
  calc ν x * (angF (lamC d) (fun i => a i x) - angF (lamC d) (fun i => b i x)) ^ 2
      ≤ ν x * ((∑ i, (a i x - b i x) ^ 2) / d) := mul_le_mul_of_nonneg_left h (hν x)
    _ = (∑ i, ν x * (a i x - b i x) ^ 2) / d := by rw [mul_div_assoc', Finset.mul_sum]

/-- The middle inequality of the backward chain: clipping is nonexpansive and `F` contracts
root-mean-square distance, so `‖F(C q̂) − F(C q)‖_ν ≤ ((1/d) Σ_i ‖q̂_i − q_i‖²_ν)^{1/2}`. -/
theorem wnorm_angF_clip_le {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (qh q : Fin d → Ω → ℝ) :
    wnorm ν (fun x => angF (lamC d) (fun i => clip02 (qh i x))
        - angF (lamC d) (fun i => clip02 (q i x)))
      ≤ √((∑ i, wnorm ν (fun x => qh i x - q i x) ^ 2) / d) := by
  refine (wnorm_angF_le hd hν (fun i x => clip02 (qh i x)) (fun i x => clip02 (q i x))).trans ?_
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum fun i _ => ?_
  exact pow_le_pow_left₀ (wnorm_nonneg _ _)
    (wnorm_mono hν fun x => abs_clip02_sub_le _ _) 2

end Contraction

/-! ### The backward recursion -/

/-- `a_t ≤ a_{t+1} + η` for `t < H` gives `a_0 ≤ a_H + H η`. -/
theorem backward_recursion (a : ℕ → ℝ) (η : ℝ) (H : ℕ) (h : ∀ t < H, a t ≤ a (t + 1) + η) :
    a 0 ≤ a H + H * η := by
  -- prove a (H - k) ≤ a H + k η by induction on k
  have key : ∀ k ≤ H, a (H - k) ≤ a H + k * η := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := h (H - (k + 1)) (by omega)
      rw [show H - (k + 1) + 1 = H - k by omega] at h1
      have := ih (by omega)
      push_cast
      linarith
  simpa using key H le_rfl

/-- **The backward regression chain of §2**, with its analytic inputs as hypotheses.
For each time `t < H` (records `Ω`, empirical weights `ν t`, `d` slots):
* `h_proj`: the projection step, `a_t ≤ ‖r_t − p_t‖_{ν_t} + κ₁` (e.g. from `ridge_error`);
* `r_t = F(C(q̂_t))` is the response on the records;
* `h_ident`: the empirical nonlinear identity `‖p_t − F(C(q_t))‖_{ν_t} ≤ κ₂`;
* `h_pull`: Gram matching and the true pushforward,
  `((1/d) Σ_i ‖q̂_{t,i} − q_{t,i}‖²_{ν_t})^{1/2} ≤ a_{t+1} + κ₃`.
Then `a_0 ≤ a_H + H(κ₁ + κ₂ + κ₃)`. -/
theorem backward_chain {Ω : Type*} [Fintype Ω] {d : ℕ} (hd : 2 ≤ d) (H : ℕ)
    (ν : ℕ → Ω → ℝ) (hν : ∀ t x, 0 ≤ ν t x)
    (a : ℕ → ℝ) (p : ℕ → Ω → ℝ) (qh q : ℕ → Fin d → Ω → ℝ) (κ₁ κ₂ κ₃ : ℝ)
    (h_proj : ∀ t < H, a t ≤ wnorm (ν t) (fun x =>
        angF (lamC d) (fun i => clip02 (qh t i x)) - p t x) + κ₁)
    (h_ident : ∀ t < H, wnorm (ν t) (fun x =>
        p t x - angF (lamC d) (fun i => clip02 (q t i x))) ≤ κ₂)
    (h_pull : ∀ t < H, √((∑ i, wnorm (ν t) (fun x => qh t i x - q t i x) ^ 2) / d)
        ≤ a (t + 1) + κ₃) :
    a 0 ≤ a H + H * (κ₁ + κ₂ + κ₃) := by
  apply backward_recursion
  intro t ht
  have e1 := wnorm_sub_le (hν t) (fun x => angF (lamC d) (fun i => clip02 (qh t i x)))
    (fun x => angF (lamC d) (fun i => clip02 (q t i x))) (p t)
  have e2 := wnorm_angF_clip_le hd (hν t) (qh t) (q t)
  rw [wnorm_comm (ν t) (fun x => angF (lamC d) (fun i => clip02 (q t i x))) (p t)] at e1
  linarith [h_proj t ht, h_ident t ht, h_pull t ht]

end CriticalCounting
