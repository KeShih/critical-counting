import CritFPTAS.InterSpectral

/-!
# `intersection.md` §4, eq. (11): products of the kernels `C R_±` and the sum over sign sequences

Abstract (kernel-independent) parts of the proof of `few_changes`:

* `norm_app_le`: a nonnegative kernel with row and column sums `≤ 1` is an `ℓ²` contraction;
* `spectral_norm`: the norm form of `spectral_estimate`, `(2d+1) ‖M C M x‖² ≤ 2d ‖x‖²`;
* `chain_bound`: for contractions `C`, `R_true`, `R_false` with `‖R_s C R_s y‖² ≤ θ ‖y‖²`, the
  vector `v_σ = C R_{σ₁} C R_{σ₂} ⋯ C R_{σ_r} 1` has `‖v_σ‖² ≤ |ι| θ^{pairs σ}`, where
  `pairs σ` counts disjoint pairs of consecutive equal signs (greedy), and
  `σ.length ≤ 2 pairs σ + changes σ + 1` (`length_le_pairs`);
* `ip_sq_le_of_subprob`: `⟨μ, v⟩² ≤ ‖v‖²` for a subprobability `μ`;
* `sum_changes_pow`, `card_changes_le`, `sum_pairs_le`: the sum over sign sequences with at most
  `u` direction changes (generating function `Σ_σ t^{changes σ} = 2 (1+t)^{r}`).
-/

namespace CritFPTAS.InterSpectral

open Finset

variable {ι : Type*} [Fintype ι]

/-- A nonnegative kernel with row and column sums at most one is an `ℓ²` contraction. -/
theorem norm_app_le (R : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ R i j) (hrow : ∀ i, ∑ j, R i j ≤ 1)
    (hcol : ∀ j, ∑ i, R i j ≤ 1) (y : ι → ℝ) : ip (app R y) (app R y) ≤ ip y y := by
  have hpt : ∀ i, app R y i * app R y i ≤ ∑ j, R i j * y j ^ 2 := by
    intro i
    have h := sq_sum_le_of_sq_le univ (fun j => R i j * y j) (fun j => R i j)
      (fun j => R i j * y j ^ 2) (fun j => h0 i j) (fun j => mul_nonneg (h0 i j) (sq_nonneg _))
      (fun j => le_of_eq (by ring))
    have hs : 0 ≤ ∑ j, R i j * y j ^ 2 := sum_nonneg fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)
    rw [← sq]
    exact h.trans (mul_le_of_le_one_left hs (hrow i))
  calc ip (app R y) (app R y) ≤ ∑ i, ∑ j, R i j * y j ^ 2 := sum_le_sum fun i _ => hpt i
    _ = ∑ j, (∑ i, R i j) * y j ^ 2 := by rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ ∑ j, y j * y j := sum_le_sum fun j _ => by
        rw [← sq]; exact mul_le_of_le_one_left (sq_nonneg _) (hcol j)

/-- Norm form of the spectral estimate (10). -/
theorem spectral_norm (d m : ℕ) (hd : 2 ≤ d)
    (M : (Fin m × Fin (d - 1)) → (Fin m × Fin (d - 1)) → ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hab : ∀ i, ∑ j, M i j + ∑ j, M j i ≤ 1) (x : Fin m × Fin (d - 1) → ℝ) :
    (2 * d + 1) * ip (app M (app (segC d m (d - 1)) (app M x)))
      (app M (app (segC d m (d - 1)) (app M x))) ≤ 2 * d * ip x x := by
  set z := app M (app (segC d m (d - 1)) (app M x))
  have h := spectral_estimate d m hd M hM0 hab x z
  have hz := ip_self_nonneg z
  have hx := ip_self_nonneg x
  rcases hz.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · have : (2 * (d : ℝ) + 1) * ip z z * ip z z ≤ 2 * d * ip x x * ip z z := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) h0

/-- The vector `C R_{σ₁} C R_{σ₂} ⋯ C R_{σ_r} 1`. -/
def chainVal (C : ι → ι → ℝ) (R : Bool → ι → ι → ℝ) : List Bool → ι → ℝ
  | [] => fun _ => 1
  | s :: σ => app C (app (R s) (chainVal C R σ))

/-- Greedy count of disjoint pairs of consecutive equal signs. -/
def pairs : List Bool → ℕ
  | s :: s' :: σ => if s = s' then 1 + pairs σ else pairs (s' :: σ)
  | _ => 0

/-- Number of direction changes of a sign sequence. -/
def changes : List Bool → ℕ
  | s :: s' :: σ => (if s = s' then 0 else 1) + changes (s' :: σ)
  | _ => 0

theorem changes_cons_ge (a : Bool) (σ : List Bool) : changes σ ≤ changes (a :: σ) := by
  cases σ with
  | nil => simp [changes]
  | cons b σ => simp only [changes]; omega

theorem length_le_pairs : ∀ σ : List Bool, σ.length ≤ 2 * pairs σ + changes σ + 1
  | [] => by simp
  | [_] => by simp [pairs, changes]
  | s :: s' :: σ => by
    have ih1 := length_le_pairs σ
    have ih2 := length_le_pairs (s' :: σ)
    have hc := changes_cons_ge s' σ
    simp only [pairs, changes, List.length_cons] at ih2 ⊢
    split_ifs <;> omega

theorem ip_ones : ip (fun _ : ι => (1 : ℝ)) (fun _ => 1) = Fintype.card ι := by
  simp [ip]

/-- **The product bound** behind (11): `‖C R_{σ₁} ⋯ C R_{σ_r} 1‖² ≤ |ι| θ^{pairs σ}`. -/
theorem chain_bound (C : ι → ι → ℝ) (R : Bool → ι → ι → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hC : ∀ y, ip (app C y) (app C y) ≤ ip y y)
    (hR : ∀ s y, ip (app (R s) y) (app (R s) y) ≤ ip y y)
    (hRCR : ∀ s y, ip (app (R s) (app C (app (R s) y))) (app (R s) (app C (app (R s) y))) ≤
      θ * ip y y) :
    ∀ σ : List Bool, ip (chainVal C R σ) (chainVal C R σ) ≤ Fintype.card ι * θ ^ pairs σ
  | [] => by simp [chainVal, ip_ones, pairs]
  | [s] => by
    simp only [chainVal, pairs, pow_zero, mul_one]
    exact (hC _).trans ((hR s _).trans (le_of_eq ip_ones))
  | s :: s' :: σ => by
    by_cases hs : s = s'
    · subst hs
      have ih := chain_bound C R θ hθ hC hR hRCR σ
      simp only [chainVal, pairs, if_true]
      calc _ ≤ ip (app (R s) (app C (app (R s) (chainVal C R σ))))
            (app (R s) (app C (app (R s) (chainVal C R σ)))) := hC _
        _ ≤ θ * ip (chainVal C R σ) (chainVal C R σ) := hRCR s _
        _ ≤ θ * (Fintype.card ι * θ ^ pairs σ) := mul_le_mul_of_nonneg_left ih hθ
        _ = Fintype.card ι * θ ^ (1 + pairs σ) := by ring
    · have ih := chain_bound C R θ hθ hC hR hRCR (s' :: σ)
      have e : chainVal C R (s :: s' :: σ) = app C (app (R s) (chainVal C R (s' :: σ))) := rfl
      rw [e]
      simp only [pairs, hs, if_false]
      exact (hC _).trans ((hR s _).trans ih)

/-- `⟨μ, v⟩² ≤ ‖v‖²` for a subprobability vector `μ`. -/
theorem ip_sq_le_of_subprob (μ v : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i ≤ 1) :
    ip μ v ^ 2 ≤ ip v v := by
  have hμi : ∀ i, μ i ≤ 1 := fun i =>
    (single_le_sum (fun j _ => hμ0 j) (mem_univ i)).trans hμ1
  have h := sq_sum_le_of_sq_le univ (fun i => μ i * v i) μ (fun i => μ i * v i ^ 2) hμ0
    (fun i => mul_nonneg (hμ0 i) (sq_nonneg _)) (fun i => le_of_eq (by ring))
  have hs : 0 ≤ ∑ i, μ i * v i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hμ0 i) (sq_nonneg _)
  calc ip μ v ^ 2 ≤ (∑ i, μ i) * ∑ i, μ i * v i ^ 2 := h
    _ ≤ ∑ i, μ i * v i ^ 2 := mul_le_of_le_one_left hs hμ1
    _ ≤ ip v v := sum_le_sum fun i _ => by
        rw [← sq]; exact mul_le_of_le_one_left (sq_nonneg _) (hμi i)

/-! ## Sign sequences -/

/-- All sign sequences of length `r`. -/
def bseqs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | r + 1 => ((univ : Finset Bool) ×ˢ bseqs r).image (fun p => p.1 :: p.2)

theorem mem_bseqs : ∀ (r : ℕ) (σ : List Bool), σ ∈ bseqs r ↔ σ.length = r
  | 0, σ => by simp [bseqs, List.length_eq_zero_iff]
  | r + 1, σ => by
    simp only [bseqs, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨b, τ, hτ, rfl⟩
      rw [mem_bseqs r] at hτ; simp [hτ]
    · intro h
      match σ, h with
      | b :: τ, h => exact ⟨b, τ, (mem_bseqs r τ).2 (by simpa using h), rfl⟩

theorem sum_bseqs_succ (r : ℕ) (f : List Bool → ℝ) :
    ∑ σ ∈ bseqs (r + 1), f σ = ∑ b : Bool, ∑ τ ∈ bseqs r, f (b :: τ) := by
  rw [bseqs, sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), sum_product]

/-- Generating function of the number of direction changes. -/
theorem sum_changes_pow (t : ℝ) : ∀ r : ℕ,
    ∑ σ ∈ bseqs (r + 1), t ^ changes σ = 2 * (1 + t) ^ r
  | 0 => by
    rw [sum_bseqs_succ]; simp [bseqs, changes]
  | r + 1 => by
    have ih := sum_changes_pow t r
    rw [sum_bseqs_succ]
    have h : ∀ b : Bool, ∑ τ ∈ bseqs (r + 1), t ^ changes (b :: τ) =
        ∑ c : Bool, ∑ τ ∈ bseqs r, t ^ ((if b = c then 0 else 1) + changes (c :: τ)) := by
      intro b; rw [sum_bseqs_succ]; rfl
    simp_rw [h, pow_add]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, pow_zero, pow_one,
      one_mul]
    rw [← mul_sum, ← mul_sum]
    have h2 : ∑ τ ∈ bseqs r, t ^ changes (true :: τ) + ∑ τ ∈ bseqs r, t ^ changes (false :: τ) =
        2 * (1 + t) ^ r := by
      rw [← ih, sum_bseqs_succ, Fintype.sum_bool]
    linear_combination (1 + t) * h2

/-- Sign sequences with at most `u` direction changes. -/
theorem card_changes_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (r u : ℕ) :
    (((bseqs (r + 1)).filter (fun σ => changes σ ≤ u)).card : ℝ) ≤ 2 * (1 + t) ^ r / t ^ u := by
  rw [le_div_iff₀ (by positivity), ← sum_changes_pow t r, card_eq_sum_ones, Nat.cast_sum,
    sum_filter, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  split_ifs with h
  · rw [Nat.cast_one, one_mul]
    exact pow_le_pow_of_le_one ht0.le ht1 h
  · rw [zero_mul]; positivity

/-- The sum over sign sequences with at most `u` changes of `(ψ²)^{pairs σ}`. -/
theorem sum_pairs_le (ψ : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (r u : ℕ) :
    ∑ σ ∈ (bseqs (r + 1)).filter (fun σ => changes σ ≤ u), (ψ ^ 2) ^ pairs σ ≤
      2 * (1 + t) ^ r / t ^ u * ψ ^ (r - u) := by
  have hpt : ∀ σ ∈ (bseqs (r + 1)).filter (fun σ => changes σ ≤ u),
      (ψ ^ 2) ^ pairs σ ≤ ψ ^ (r - u) := by
    intro σ hσ
    obtain ⟨hσ1, hσ2⟩ := mem_filter.1 hσ
    have hl := (mem_bseqs _ _).1 hσ1
    have := length_le_pairs σ
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hψ0 hψ1 (by omega)
  calc _ ≤ ∑ σ ∈ (bseqs (r + 1)).filter (fun σ => changes σ ≤ u), ψ ^ (r - u) := sum_le_sum hpt
    _ = ((bseqs (r + 1)).filter (fun σ => changes σ ≤ u)).card * ψ ^ (r - u) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 + t) ^ r / t ^ u * ψ ^ (r - u) :=
        mul_le_mul_of_nonneg_right (card_changes_le t ht0 ht1 r u) (pow_nonneg hψ0 _)

end CritFPTAS.InterSpectral
