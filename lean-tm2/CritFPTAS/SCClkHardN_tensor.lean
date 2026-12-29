import CritFPTAS.SCClkHardDefs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum

/-!
# CLOCKS-HARD node `tensor` (proof; obligation `scclkhard`)

Proves the frozen statement `SCClkHard.TensorStmt` (`SCClkHardNodes.lean:65`,
`proof/clocks.md:534–541`, `paper/parts/hard.tex:116–128`). Imports only sorry-free modules.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset

/-! ## Scalar binomial step -/

/-- Each positive-index binomial term `(y²)ʲ (a²)^{m−j}` is at most `(a² + y²)ᵐ − (a²)ᵐ`. -/
theorem tensor_pow_le_diff (m : ℕ) {a y : ℝ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (y ^ 2) ^ j * (a ^ 2) ^ (m - j) ≤ (a ^ 2 + y ^ 2) ^ m - (a ^ 2) ^ m := by
  have hadd : (a ^ 2 + y ^ 2) ^ m - (a ^ 2) ^ m =
      ∑ i ∈ range m, (y ^ 2) ^ (i + 1) * (a ^ 2) ^ (m - (i + 1)) * (m.choose (i + 1) : ℝ) := by
    rw [add_comm (a ^ 2) (y ^ 2), add_pow, sum_range_succ']
    simp
  rw [hadd]
  have hmem : j - 1 ∈ range m := mem_range.2 (by omega)
  have hj_eq : j - 1 + 1 = j := by omega
  have hchoose : (1 : ℝ) ≤ (m.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos hjm
  have hterm : (y ^ 2) ^ j * (a ^ 2) ^ (m - j) ≤
      (y ^ 2) ^ (j - 1 + 1) * (a ^ 2) ^ (m - (j - 1 + 1)) * (m.choose (j - 1 + 1) : ℝ) := by
    rw [hj_eq]
    have hnn : 0 ≤ (y ^ 2) ^ j * (a ^ 2) ^ (m - j) := by positivity
    nlinarith
  exact hterm.trans
    (single_le_sum (f := fun i => (y ^ 2) ^ (i + 1) * (a ^ 2) ^ (m - (i + 1)) * (m.choose (i + 1) : ℝ))
      (fun i _ => by positivity) hmem)

/-- Every degree-`2m` monomial `yᵏ a^{2m−k}` with `2 ≤ k ≤ 2m` is at most `(a² + y²)ᵐ − (a²)ᵐ`. -/
theorem tensor_monomial_le_diff (m : ℕ) {a y : ℝ} {k : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ 2 * m) :
    y ^ k * a ^ (2 * m - k) ≤ (a ^ 2 + y ^ 2) ^ m - (a ^ 2) ^ m := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m := by omega
    have hk : j + j = 2 * j := by omega
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    rw [hk, hsub, pow_mul, pow_mul]
    exact tensor_pow_le_diff m hj1 hjm
  · have hj1 : 1 ≤ j := by omega
    have hjm : j + 1 ≤ m := by omega
    set p : ℝ := y ^ j * a ^ (m - j)
    set q : ℝ := y ^ (j + 1) * a ^ (m - (j + 1))
    have hpq : y ^ (2 * j + 1) * a ^ (2 * m - (2 * j + 1)) = p * q := by
      have h1 : j + (j + 1) = 2 * j + 1 := by omega
      have h2 : (m - j) + (m - (j + 1)) = 2 * m - (2 * j + 1) := by omega
      dsimp [p, q]
      calc y ^ (2 * j + 1) * a ^ (2 * m - (2 * j + 1))
          = (y ^ j * y ^ (j + 1)) * (a ^ (m - j) * a ^ (m - (j + 1))) := by
            rw [← pow_add, ← pow_add, h1, h2]
        _ = (y ^ j * a ^ (m - j)) * (y ^ (j + 1) * a ^ (m - (j + 1))) := by ring
    have hp2 : p ^ 2 = (y ^ 2) ^ j * (a ^ 2) ^ (m - j) := by
      dsimp [p]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm (m - j) 2,
        pow_mul, pow_mul]
    have hq2 : q ^ 2 = (y ^ 2) ^ (j + 1) * (a ^ 2) ^ (m - (j + 1)) := by
      dsimp [q]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) 2,
        mul_comm (m - (j + 1)) 2, pow_mul, pow_mul]
    have hle1 : p ^ 2 ≤ (a ^ 2 + y ^ 2) ^ m - (a ^ 2) ^ m := by
      rw [hp2]; exact tensor_pow_le_diff m hj1 (by omega)
    have hle2 : q ^ 2 ≤ (a ^ 2 + y ^ 2) ^ m - (a ^ 2) ^ m := by
      rw [hq2]; exact tensor_pow_le_diff m (by omega) hjm
    rw [hpq]
    nlinarith [sq_nonneg (p - q)]

/-- Scaling the non-constant binomial part by `C ≥ 1` is bounded by `(u + Cv)ᵐ`. -/
theorem tensor_add_scale_pow (m : ℕ) {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 1 ≤ C) :
    u ^ m + C * ((u + v) ^ m - u ^ m) ≤ (u + C * v) ^ m := by
  have h1 : (u + v) ^ m - u ^ m =
      ∑ j ∈ range m, v ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) := by
    rw [add_comm u v, add_pow, sum_range_succ']
    simp
  have h2 : (u + C * v) ^ m =
      (∑ j ∈ range m, (C * v) ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ)) + u ^ m := by
    rw [add_comm u (C * v), add_pow, sum_range_succ']
    simp
  rw [h1, h2, mul_sum, add_comm (u ^ m)]
  refine add_le_add (sum_le_sum fun j _ => ?_) le_rfl
  have hCj : C ≤ C ^ (j + 1) := le_self_pow₀ hC (Nat.succ_ne_zero j)
  rw [mul_pow]
  have hnn : 0 ≤ v ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) := by positivity
  calc C * (v ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ))
      ≤ C ^ (j + 1) * (v ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hCj hnn
    _ = C ^ (j + 1) * v ^ (j + 1) * u ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) := by ring

/-- Centered even-moment bound (`paper/parts/hard.tex:117`). -/
theorem tensor_centered_scalar (m : ℕ) (hm : 1 ≤ m) {β : Type*} (S : Finset β) (p g : β → ℝ)
    (M : ℝ) (hp0 : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1) (hg0 : ∑ s ∈ S, p s * g s = 0)
    (hgM : ∀ s ∈ S, |g s| ≤ M) (hM : 0 ≤ M) (A' B : ℝ) :
    ∑ s ∈ S, p s * (A' + g s * B) ^ (2 * m) ≤
      (A' ^ 2 + (2 : ℝ) ^ (2 * m) * M ^ 2 * B ^ 2) ^ m := by
  set n : ℕ := 2 * m - 2
  set Y : ℝ := M * |B|
  have hY : 0 ≤ Y := by positivity
  have hdiff_nn : 0 ≤ (A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m := by
    have : A' ^ 2 ≤ A' ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg Y]
    linarith [pow_le_pow_left₀ (sq_nonneg A') this m]
  have h2m : 2 * m + 1 = n + 1 + 1 + 1 := by omega
  have hsum_choose :
      ∑ k ∈ range (n + 1), ((2 * m).choose (k + 2) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    have htot : ∑ k ∈ range (2 * m + 1), ((2 * m).choose k : ℝ) = (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.sum_range_choose (2 * m)
    have hsplit_c : ∑ k ∈ range (2 * m + 1), ((2 * m).choose k : ℝ) =
        (∑ k ∈ range (n + 1), ((2 * m).choose (k + 2) : ℝ)) +
          ((2 * m).choose 1 : ℝ) + ((2 * m).choose 0 : ℝ) := by
      rw [h2m, sum_range_succ', sum_range_succ']
    have h0 : (0 : ℝ) ≤ ((2 * m).choose 0 : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ ((2 * m).choose 1 : ℝ) := by positivity
    linarith
  have hsplit : ∀ s ∈ S, (A' + g s * B) ^ (2 * m) =
      (∑ k ∈ range (n + 1),
          (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ)) +
        (g s * B) * A' ^ (2 * m - 1) * ((2 * m).choose 1 : ℝ) + (A' ^ 2) ^ m := by
    intro s _
    rw [add_comm A' (g s * B), add_pow, h2m, sum_range_succ', sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add, pow_one]
    rw [pow_mul]
  have hterm_le : ∀ s ∈ S,
      ∑ k ∈ range (n + 1),
          (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ) ≤
        (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by
    intro s hs
    have hX : |g s * B| ≤ Y := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hgM s hs) (abs_nonneg B)
    have hk_le : ∀ k ∈ range (n + 1),
        (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ) ≤
          ((2 * m).choose (k + 2) : ℝ) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by
      intro k hk
      have hk' : k + 2 ≤ 2 * m := by rw [mem_range] at hk; omega
      have h1 : (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) ≤
          Y ^ (k + 2) * |A'| ^ (2 * m - (k + 2)) := by
        calc (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2))
            ≤ |(g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2))| := le_abs_self _
          _ = |g s * B| ^ (k + 2) * |A'| ^ (2 * m - (k + 2)) := by rw [abs_mul, abs_pow, abs_pow]
          _ ≤ Y ^ (k + 2) * |A'| ^ (2 * m - (k + 2)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hX _) (by positivity)
      have h2 := tensor_monomial_le_diff m (a := |A'|) (y := Y) (by omega : 2 ≤ k + 2) hk'
      rw [sq_abs] at h2
      have h3 := h1.trans h2
      rw [mul_comm (((2 * m).choose (k + 2) : ℝ))]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    calc ∑ k ∈ range (n + 1),
            (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ)
        ≤ ∑ k ∈ range (n + 1),
            ((2 * m).choose (k + 2) : ℝ) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) :=
          sum_le_sum hk_le
      _ = (∑ k ∈ range (n + 1), ((2 * m).choose (k + 2) : ℝ)) *
            ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by rw [sum_mul]
      _ ≤ (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_right hsum_choose hdiff_nn
  have hlin : ∑ s ∈ S, p s * ((g s * B) * A' ^ (2 * m - 1) * ((2 * m).choose 1 : ℝ)) = 0 := by
    have : ∀ s, p s * ((g s * B) * A' ^ (2 * m - 1) * ((2 * m).choose 1 : ℝ)) =
        (p s * g s) * (B * A' ^ (2 * m - 1) * ((2 * m).choose 1 : ℝ)) := fun s => by ring
    simp_rw [this, ← sum_mul, hg0, zero_mul]
  have hmain : ∑ s ∈ S, p s * (A' + g s * B) ^ (2 * m) ≤
      (A' ^ 2) ^ m + (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by
    rw [sum_congr rfl fun s hs => by rw [hsplit s hs]]
    simp_rw [mul_add, sum_add_distrib, hlin, add_zero, ← sum_mul, hp1, one_mul]
    have htail : ∑ s ∈ S, p s * ∑ k ∈ range (n + 1),
          (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ) ≤
        (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by
      calc ∑ s ∈ S, p s * ∑ k ∈ range (n + 1),
              (g s * B) ^ (k + 2) * A' ^ (2 * m - (k + 2)) * ((2 * m).choose (k + 2) : ℝ)
          ≤ ∑ s ∈ S, p s * ((2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m)) :=
            sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hterm_le s hs) (hp0 s hs)
        _ = (∑ s ∈ S, p s) * ((2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m)) := by
            rw [← sum_mul]
        _ = (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := by rw [hp1, one_mul]
    linarith
  have hscale := tensor_add_scale_pow m (sq_nonneg A') (sq_nonneg Y)
    (one_le_pow₀ (n := 2 * m) (by norm_num : (1 : ℝ) ≤ 2))
  have hY2 : Y ^ 2 = M ^ 2 * B ^ 2 := by dsimp [Y]; rw [mul_pow, sq_abs]
  calc ∑ s ∈ S, p s * (A' + g s * B) ^ (2 * m)
      ≤ (A' ^ 2) ^ m + (2 : ℝ) ^ (2 * m) * ((A' ^ 2 + Y ^ 2) ^ m - (A' ^ 2) ^ m) := hmain
    _ ≤ (A' ^ 2 + (2 : ℝ) ^ (2 * m) * Y ^ 2) ^ m := hscale
    _ = (A' ^ 2 + (2 : ℝ) ^ (2 * m) * M ^ 2 * B ^ 2) ^ m := by rw [hY2, mul_assoc]

/-- Small-parameter threshold `θ₀(b/2, K)` for `tensor`. -/
def tensor_theta0 (m : ℕ) (K : ℝ) : ℝ :=
  1 / (2 * (K ^ 2 + (2 : ℝ) ^ (2 * m) * (2 * K) ^ 2 + 1))

theorem tensor_theta0_pos (m : ℕ) (K : ℝ) : 0 < tensor_theta0 m K := by
  unfold tensor_theta0
  positivity

/-- One-block scalar inequality (`proof/clocks.md:538–541`, `paper/parts/hard.tex:116–123`). -/
theorem tensor_scalar_step (m : ℕ) (hm : 1 ≤ m) {β : Type*} (S : Finset β) (p φ : β → ℝ)
    (K θ : ℝ) (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ : θ ≤ tensor_theta0 m K)
    (hp0 : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1) (hφ : ∀ s ∈ S, |φ s| ≤ K) (A B : ℝ) :
    ∑ s ∈ S, p s * (A + Real.sqrt θ * φ s * B) ^ (2 * m) ≤
      Real.exp (2 * θ * (∑ s ∈ S, p s * φ s) ^ 2) ^ m * (A ^ 2 + B ^ 2) ^ m := by
  set z : ℝ := ∑ s ∈ S, p s * φ s
  set g : β → ℝ := fun s => φ s - z
  have hzK : |z| ≤ K := by
    calc |∑ s ∈ S, p s * φ s| ≤ ∑ s ∈ S, |p s * φ s| := abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ S, p s * |φ s| :=
          sum_congr rfl fun s hs => by rw [abs_mul, abs_of_nonneg (hp0 s hs)]
      _ ≤ ∑ s ∈ S, p s * K :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hφ s hs) (hp0 s hs)
      _ = K := by rw [← sum_mul, hp1, one_mul]
  have hz2 : z ^ 2 ≤ K ^ 2 := by
    nlinarith [sq_abs z, abs_nonneg z, hzK]
  have hg0 : ∑ s ∈ S, p s * g s = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    exact sub_self z
  have hgM : ∀ s ∈ S, |g s| ≤ 2 * K := fun s hs => by
    dsimp [g]
    calc |φ s - z| ≤ |φ s| + |z| := abs_sub _ _
      _ ≤ K + K := add_le_add (hφ s hs) hzK
      _ = 2 * K := by ring
  have hrew : ∀ s, A + Real.sqrt θ * φ s * B =
      (A + Real.sqrt θ * z * B) + g s * (Real.sqrt θ * B) := fun s => by dsimp [g]; ring
  simp_rw [hrew]
  have hcent := tensor_centered_scalar m hm S p g (2 * K) hp0 hp1 hg0 hgM (by linarith)
    (A + Real.sqrt θ * z * B) (Real.sqrt θ * B)
  set C1 : ℝ := (2 : ℝ) ^ (2 * m) * (2 * K) ^ 2
  have hC1 : 0 ≤ C1 := by positivity
  have hA' : (A + Real.sqrt θ * z * B) ^ 2 ≤
      (1 + 2 * θ * z ^ 2) * A ^ 2 + (1 / 2 + θ * z ^ 2) * B ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.sqrt θ * z * A - B), Real.sq_sqrt hθ0.le]
  have hB' : (Real.sqrt θ * B) ^ 2 = θ * B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hθ0.le]
  have hcoefB : 1 / 2 + θ * z ^ 2 + C1 * θ ≤ 1 := by
    have hden : (0 : ℝ) < K ^ 2 + C1 + 1 := by positivity
    have h1 : θ * (z ^ 2 + C1) ≤ tensor_theta0 m K * (K ^ 2 + C1 + 1) := by
      calc θ * (z ^ 2 + C1) ≤ θ * (K ^ 2 + C1 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hθ0.le
        _ ≤ tensor_theta0 m K * (K ^ 2 + C1 + 1) :=
            mul_le_mul_of_nonneg_right hθ hden.le
    have h2 : tensor_theta0 m K * (K ^ 2 + C1 + 1) = 1 / 2 := by
      unfold tensor_theta0
      change 1 / (2 * (K ^ 2 + C1 + 1)) * (K ^ 2 + C1 + 1) = 1 / 2
      field_simp
    linarith
  have hexpA : 1 + 2 * θ * z ^ 2 ≤ Real.exp (2 * θ * z ^ 2) := by
    linarith [Real.add_one_le_exp (2 * θ * z ^ 2)]
  have hexp1 : 1 ≤ Real.exp (2 * θ * z ^ 2) := Real.one_le_exp (by positivity)
  have hbase : (A + Real.sqrt θ * z * B) ^ 2 + C1 * (Real.sqrt θ * B) ^ 2 ≤
      Real.exp (2 * θ * z ^ 2) * (A ^ 2 + B ^ 2) := by
    rw [hB']
    calc (A + Real.sqrt θ * z * B) ^ 2 + C1 * (θ * B ^ 2)
        ≤ (1 + 2 * θ * z ^ 2) * A ^ 2 + (1 / 2 + θ * z ^ 2 + C1 * θ) * B ^ 2 := by linarith
      _ ≤ Real.exp (2 * θ * z ^ 2) * A ^ 2 + 1 * B ^ 2 := by
          gcongr
      _ ≤ Real.exp (2 * θ * z ^ 2) * A ^ 2 + Real.exp (2 * θ * z ^ 2) * B ^ 2 := by
          gcongr
      _ = Real.exp (2 * θ * z ^ 2) * (A ^ 2 + B ^ 2) := by ring
  calc ∑ s ∈ S, p s * ((A + Real.sqrt θ * z * B) + g s * (Real.sqrt θ * B)) ^ (2 * m)
      ≤ ((A + Real.sqrt θ * z * B) ^ 2 + C1 * (Real.sqrt θ * B) ^ 2) ^ m := by
        simpa only [C1, mul_assoc] using hcent
    _ ≤ (Real.exp (2 * θ * z ^ 2) * (A ^ 2 + B ^ 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
    _ = Real.exp (2 * θ * z ^ 2) ^ m * (A ^ 2 + B ^ 2) ^ m := mul_pow _ _ _

/-! ## Weighted Minkowski in `Lᵐ` -/

/-- Weighted Minkowski inequality in `Lᵐ` (`m ≥ 1`) on a finite set (`MeanInequalities.lean:1048`). -/
theorem tensor_minkowski {α : Type*} (R : Finset α) (π f g : α → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hπ : ∀ r ∈ R, 0 ≤ π r) (hf : ∀ r ∈ R, 0 ≤ f r) (hg : ∀ r ∈ R, 0 ≤ g r) :
    ∑ r ∈ R, π r * (f r + g r) ^ m ≤
      ((∑ r ∈ R, π r * f r ^ m) ^ (1 / (m : ℝ)) +
        (∑ r ∈ R, π r * g r ^ m) ^ (1 / (m : ℝ))) ^ m := by
  set p : ℝ := (m : ℝ)
  have hp1 : 1 ≤ p := by dsimp [p]; exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have hw : ∀ r ∈ R, ∀ x : ℝ, 0 ≤ x → (π r ^ (1 / p) * x) ^ p = π r * x ^ m := by
    intro r hr x hx
    rw [Real.mul_rpow (Real.rpow_nonneg (hπ r hr) _) hx, one_div,
      Real.rpow_inv_rpow (hπ r hr) hp0.ne', Real.rpow_natCast]
  have hLp := Real.Lp_add_le_of_nonneg (s := R)
    (f := fun r => π r ^ (1 / p) * f r) (g := fun r => π r ^ (1 / p) * g r) hp1
    (fun r hr => mul_nonneg (Real.rpow_nonneg (hπ r hr) _) (hf r hr))
    (fun r hr => mul_nonneg (Real.rpow_nonneg (hπ r hr) _) (hg r hr))
  have e1 : ∑ r ∈ R, (π r ^ (1 / p) * f r + π r ^ (1 / p) * g r) ^ p =
      ∑ r ∈ R, π r * (f r + g r) ^ m :=
    sum_congr rfl fun r hr => by
      rw [← mul_add, hw r hr (f r + g r) (add_nonneg (hf r hr) (hg r hr))]
  have e2 : ∑ r ∈ R, (π r ^ (1 / p) * f r) ^ p = ∑ r ∈ R, π r * f r ^ m :=
    sum_congr rfl fun r hr => hw r hr (f r) (hf r hr)
  have e3 : ∑ r ∈ R, (π r ^ (1 / p) * g r) ^ p = ∑ r ∈ R, π r * g r ^ m :=
    sum_congr rfl fun r hr => hw r hr (g r) (hg r hr)
  rw [e1, e2, e3] at hLp
  have hS0 : 0 ≤ ∑ r ∈ R, π r * (f r + g r) ^ m :=
    sum_nonneg fun r hr => mul_nonneg (hπ r hr) (pow_nonneg (add_nonneg (hf r hr) (hg r hr)) m)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) hLp m
  calc ∑ r ∈ R, π r * (f r + g r) ^ m
      = ((∑ r ∈ R, π r * (f r + g r) ^ m) ^ (1 / p)) ^ p := by
        rw [one_div, Real.rpow_inv_rpow hS0 hp0.ne']
    _ = ((∑ r ∈ R, π r * (f r + g r) ^ m) ^ (1 / p)) ^ m := Real.rpow_natCast _ m
    _ ≤ ((∑ r ∈ R, π r * f r ^ m) ^ (1 / p) + (∑ r ∈ R, π r * g r ^ m) ^ (1 / p)) ^ m := hpow

/-! ## Factorization of polynomials in remaining blocks -/

/-- Linear span of product functions `∏_{i ∈ J} g i (proj i r)`. -/
inductive tensor_ProdPoly {α β ι : Type} (J : Finset ι) (proj : ι → α → β) : (α → ℝ) → Prop
  | of_prod (g : ι → β → ℝ) :
      tensor_ProdPoly J proj (fun r => ∏ i ∈ J, g i (proj i r))
  | const_mul (c : ℝ) {Q : α → ℝ} :
      tensor_ProdPoly J proj Q → tensor_ProdPoly J proj (fun r => c * Q r)
  | add {Q₁ Q₂ : α → ℝ} :
      tensor_ProdPoly J proj Q₁ → tensor_ProdPoly J proj Q₂ →
        tensor_ProdPoly J proj (fun r => Q₁ r + Q₂ r)

theorem tensor_ProdPoly_zero {α β ι : Type} (J : Finset ι) (proj : ι → α → β) :
    tensor_ProdPoly J proj (fun _ => 0) := by
  have h := tensor_ProdPoly.const_mul 0 (tensor_ProdPoly.of_prod (J := J) (proj := proj)
    (fun _ _ => 1))
  simpa using h

theorem tensor_ProdPoly_one {α β ι : Type} (J : Finset ι) (proj : ι → α → β) :
    tensor_ProdPoly J proj (fun _ => 1) := by
  have h := tensor_ProdPoly.of_prod (J := J) (proj := proj) (fun _ _ => 1)
  simpa using h

theorem tensor_ProdPoly_sum {α β ι κ : Type} (J : Finset ι) (proj : ι → α → β)
    (s : Finset κ) (F : κ → α → ℝ) (hF : ∀ k ∈ s, tensor_ProdPoly J proj (F k)) :
    tensor_ProdPoly J proj (fun r => ∑ k ∈ s, F k r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tensor_ProdPoly_zero J proj
  | @insert k s hk ih =>
    have h1 : (fun r => ∑ x ∈ insert k s, F x r) = fun r => F k r + ∑ x ∈ s, F x r := by
      funext r; exact sum_insert hk
    rw [h1]
    exact tensor_ProdPoly.add (hF k (mem_insert_self k s))
      (ih fun x hx => hF x (mem_insert_of_mem hx))

theorem tensor_ProdPoly_mul {α β ι : Type} {J : Finset ι} {proj : ι → α → β} {Q₁ Q₂ : α → ℝ}
    (h₁ : tensor_ProdPoly J proj Q₁) (h₂ : tensor_ProdPoly J proj Q₂) :
    tensor_ProdPoly J proj (fun r => Q₁ r * Q₂ r) := by
  induction h₁ with
  | of_prod g₁ =>
    induction h₂ with
    | of_prod g₂ =>
      have h : (fun r => (∏ i ∈ J, g₁ i (proj i r)) * ∏ i ∈ J, g₂ i (proj i r)) =
          fun r => ∏ i ∈ J, (g₁ i (proj i r) * g₂ i (proj i r)) := by
        funext r; exact (prod_mul_distrib).symm
      rw [h]
      exact tensor_ProdPoly.of_prod (fun i s => g₁ i s * g₂ i s)
    | @const_mul c Q₂' _ ih =>
      have h : (fun r => (∏ i ∈ J, g₁ i (proj i r)) * (c * Q₂' r)) =
          fun r => c * ((∏ i ∈ J, g₁ i (proj i r)) * Q₂' r) := by
        funext r; ring
      rw [h]
      exact tensor_ProdPoly.const_mul c ih
    | @add Q₂a Q₂b _ _ iha ihb =>
      have h : (fun r => (∏ i ∈ J, g₁ i (proj i r)) * (Q₂a r + Q₂b r)) =
          fun r => (∏ i ∈ J, g₁ i (proj i r)) * Q₂a r + (∏ i ∈ J, g₁ i (proj i r)) * Q₂b r := by
        funext r; ring
      rw [h]
      exact tensor_ProdPoly.add iha ihb
  | @const_mul c Q₁' _ ih =>
    have h : (fun r => c * Q₁' r * Q₂ r) = fun r => c * (Q₁' r * Q₂ r) := by
      funext r; ring
    rw [h]
    exact tensor_ProdPoly.const_mul c ih
  | @add Q₁a Q₁b _ _ iha ihb =>
    have h : (fun r => (Q₁a r + Q₁b r) * Q₂ r) = fun r => Q₁a r * Q₂ r + Q₁b r * Q₂ r := by
      funext r; ring
    rw [h]
    exact tensor_ProdPoly.add iha ihb

theorem tensor_ProdPoly_pow {α β ι : Type} {J : Finset ι} {proj : ι → α → β} {Q : α → ℝ}
    (hQ : tensor_ProdPoly J proj Q) (k : ℕ) :
    tensor_ProdPoly J proj (fun r => Q r ^ k) := by
  induction k with
  | zero => simpa using tensor_ProdPoly_one J proj
  | succ k ih =>
    have h : (fun r => Q r ^ (k + 1)) = fun r => Q r ^ k * Q r := by funext r; ring
    rw [h]
    exact tensor_ProdPoly_mul ih hQ

theorem tensor_ProdPoly_subset_prod {α β ι : Type} [DecidableEq ι] {J D : Finset ι}
    (hD : D ⊆ J) (proj : ι → α → β) (φ : ι → β → ℝ) :
    tensor_ProdPoly J proj (fun r => ∏ i ∈ D, φ i (proj i r)) := by
  have h : (fun r => ∏ i ∈ D, φ i (proj i r)) =
      fun r => ∏ i ∈ J, (if i ∈ D then φ i (proj i r) else 1) := by
    funext r
    rw [prod_ite_mem, inter_eq_right.2 hD]
  rw [h]
  exact tensor_ProdPoly.of_prod (fun i s => if i ∈ D then φ i s else 1)

theorem tensor_ProdPoly_poly {α β ι : Type} [DecidableEq ι] (J : Finset ι)
    (proj : ι → α → β) (φ : ι → β → ℝ) (θ : ℝ) (c : Finset ι → ℝ) :
    tensor_ProdPoly J proj
      (fun r => ∑ D ∈ J.powerset, c D * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r)) := by
  refine tensor_ProdPoly_sum J proj J.powerset _ fun D hD => ?_
  have h : (fun r => c D * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r)) =
      fun r => (c D * Real.sqrt θ ^ D.card) * ∏ i ∈ D, φ i (proj i r) := rfl
  rw [h]
  exact tensor_ProdPoly.const_mul _ (tensor_ProdPoly_subset_prod (mem_powerset.1 hD) proj φ)

/-- Dropping one block `i₀` preserves the product-factorization hypothesis. -/
theorem tensor_hfac_erase {α β ι : Type} [DecidableEq ι] (R : Finset α) (π : α → ℝ)
    {i₀ : ι} {J' : Finset ι} (hi₀ : i₀ ∉ J') (Rs : ι → Finset β) (πs : ι → β → ℝ)
    (proj : ι → α → β) (hπs1 : ∑ s ∈ Rs i₀, πs i₀ s = 1)
    (hfac : ∀ g : ι → β → ℝ,
      ∑ r ∈ R, π r * ∏ i ∈ insert i₀ J', g i (proj i r) =
        ∏ i ∈ insert i₀ J', ∑ s ∈ Rs i, πs i s * g i s) :
    ∀ g : ι → β → ℝ,
      ∑ r ∈ R, π r * ∏ i ∈ J', g i (proj i r) = ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g i s := by
  intro g
  let g' : ι → β → ℝ := fun i s => if i = i₀ then 1 else g i s
  have h := hfac g'
  have hL : ∀ r, ∏ i ∈ insert i₀ J', g' i (proj i r) = ∏ i ∈ J', g i (proj i r) := by
    intro r
    rw [prod_insert hi₀]
    have h1 : g' i₀ (proj i₀ r) = 1 := if_pos rfl
    have h2 : ∏ i ∈ J', g' i (proj i r) = ∏ i ∈ J', g i (proj i r) :=
      prod_congr rfl fun i hi => by
        have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        simp [g', hne]
    rw [h1, one_mul, h2]
  have hR : ∏ i ∈ insert i₀ J', ∑ s ∈ Rs i, πs i s * g' i s =
      ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g i s := by
    rw [prod_insert hi₀]
    have h1 : ∑ s ∈ Rs i₀, πs i₀ s * g' i₀ s = 1 := by
      simpa [g'] using hπs1
    have h2 : ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g' i s =
        ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g i s :=
      prod_congr rfl fun i hi => sum_congr rfl fun s _ => by
        have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
        simp [g', hne]
    rw [h1, one_mul, h2]
  simp_rw [hL] at h
  rw [hR] at h
  exact h

/-- Any `tensor_ProdPoly J'` decouples from block `i₀` under `π`. -/
theorem tensor_decouples {α β ι : Type} [DecidableEq ι] (R : Finset α) (π : α → ℝ)
    {i₀ : ι} {J' : Finset ι} (hi₀ : i₀ ∉ J') (Rs : ι → Finset β) (πs : ι → β → ℝ)
    (proj : ι → α → β) (hπs1 : ∑ s ∈ Rs i₀, πs i₀ s = 1)
    (hfac : ∀ g : ι → β → ℝ,
      ∑ r ∈ R, π r * ∏ i ∈ insert i₀ J', g i (proj i r) =
        ∏ i ∈ insert i₀ J', ∑ s ∈ Rs i, πs i s * g i s)
    {Q : α → ℝ} (hQ : tensor_ProdPoly J' proj Q) (f : β → ℝ) :
    ∑ r ∈ R, π r * (f (proj i₀ r) * Q r) =
      (∑ s ∈ Rs i₀, πs i₀ s * f s) * (∑ r ∈ R, π r * Q r) := by
  have hfac' := tensor_hfac_erase R π hi₀ Rs πs proj hπs1 hfac
  induction hQ with
  | of_prod g =>
    let g' : ι → β → ℝ := fun i s => if i = i₀ then f s else g i s
    have h := hfac g'
    have hL : ∀ r, ∏ i ∈ insert i₀ J', g' i (proj i r) =
        f (proj i₀ r) * ∏ i ∈ J', g i (proj i r) := by
      intro r
      rw [prod_insert hi₀]
      have h1 : g' i₀ (proj i₀ r) = f (proj i₀ r) := if_pos rfl
      have h2 : ∏ i ∈ J', g' i (proj i r) = ∏ i ∈ J', g i (proj i r) :=
        prod_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
          simp [g', hne]
      rw [h1, h2]
    have hR : ∏ i ∈ insert i₀ J', ∑ s ∈ Rs i, πs i s * g' i s =
        (∑ s ∈ Rs i₀, πs i₀ s * f s) * ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g i s := by
      rw [prod_insert hi₀]
      have h1 : ∑ s ∈ Rs i₀, πs i₀ s * g' i₀ s = ∑ s ∈ Rs i₀, πs i₀ s * f s :=
        sum_congr rfl fun s _ => by rw [show g' i₀ s = f s from if_pos rfl]
      have h2 : ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g' i s =
          ∏ i ∈ J', ∑ s ∈ Rs i, πs i s * g i s :=
        prod_congr rfl fun i hi => sum_congr rfl fun s _ => by
          have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
          simp [g', hne]
      rw [h1, h2]
    simp_rw [hL] at h
    rw [hR, ← hfac' g] at h
    exact h
  | @const_mul c Q' _ ih =>
    have e1 : ∀ r, π r * (f (proj i₀ r) * (c * Q' r)) = c * (π r * (f (proj i₀ r) * Q' r)) :=
      fun r => by ring
    have e2 : ∀ r, π r * (c * Q' r) = c * (π r * Q' r) := fun r => by ring
    simp_rw [e1, e2, ← mul_sum, ih]
    ring
  | @add Qa Qb _ _ iha ihb =>
    have e1 : ∀ r, π r * (f (proj i₀ r) * (Qa r + Qb r)) =
        π r * (f (proj i₀ r) * Qa r) + π r * (f (proj i₀ r) * Qb r) := fun r => by ring
    have e2 : ∀ r, π r * (Qa r + Qb r) = π r * Qa r + π r * Qb r := fun r => by ring
    simp_rw [e1, e2, sum_add_distrib, iha, ihb]
    ring

/-- Integrating out block `i₀` in `(A + c φ₀ B)ⁿ` when `A, B` lie in `tensor_ProdPoly J'`. -/
theorem tensor_fubini_pow {α β ι : Type} [DecidableEq ι] (R : Finset α) (π : α → ℝ)
    {i₀ : ι} {J' : Finset ι} (hi₀ : i₀ ∉ J') (Rs : ι → Finset β) (πs : ι → β → ℝ)
    (proj : ι → α → β) (hπs1 : ∑ s ∈ Rs i₀, πs i₀ s = 1)
    (hfac : ∀ g : ι → β → ℝ,
      ∑ r ∈ R, π r * ∏ i ∈ insert i₀ J', g i (proj i r) =
        ∏ i ∈ insert i₀ J', ∑ s ∈ Rs i, πs i s * g i s)
    {A B : α → ℝ} (hA : tensor_ProdPoly J' proj A) (hB : tensor_ProdPoly J' proj B)
    (φ₀ : β → ℝ) (c : ℝ) (n : ℕ) :
    ∑ r ∈ R, π r * (A r + c * φ₀ (proj i₀ r) * B r) ^ n =
      ∑ r ∈ R, π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + c * φ₀ s * B r) ^ n := by
  have hL : ∑ r ∈ R, π r * (A r + c * φ₀ (proj i₀ r) * B r) ^ n =
      ∑ k ∈ range (n + 1), (c ^ (n - k) * (n.choose k : ℝ)) *
        ((∑ s ∈ Rs i₀, πs i₀ s * φ₀ s ^ (n - k)) *
          (∑ r ∈ R, π r * (A r ^ k * B r ^ (n - k)))) := by
    have e : ∀ r, π r * (A r + c * φ₀ (proj i₀ r) * B r) ^ n =
        ∑ k ∈ range (n + 1), (c ^ (n - k) * (n.choose k : ℝ)) *
          (π r * (φ₀ (proj i₀ r) ^ (n - k) * (A r ^ k * B r ^ (n - k)))) := by
      intro r
      rw [add_pow, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    exact tensor_decouples R π hi₀ Rs πs proj hπs1 hfac
      (tensor_ProdPoly_mul (tensor_ProdPoly_pow hA k) (tensor_ProdPoly_pow hB (n - k)))
      (fun s => φ₀ s ^ (n - k))
  have hR : ∑ r ∈ R, π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + c * φ₀ s * B r) ^ n =
      ∑ k ∈ range (n + 1), (c ^ (n - k) * (n.choose k : ℝ)) *
        ((∑ s ∈ Rs i₀, πs i₀ s * φ₀ s ^ (n - k)) *
          (∑ r ∈ R, π r * (A r ^ k * B r ^ (n - k)))) := by
    have e : ∀ r, π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + c * φ₀ s * B r) ^ n =
        ∑ k ∈ range (n + 1), (c ^ (n - k) * (n.choose k : ℝ)) *
          ((∑ s ∈ Rs i₀, πs i₀ s * φ₀ s ^ (n - k)) * (π r * (A r ^ k * B r ^ (n - k)))) := by
      intro r
      have e1 : ∀ s, πs i₀ s * (A r + c * φ₀ s * B r) ^ n =
          ∑ k ∈ range (n + 1),
            (c ^ (n - k) * (n.choose k : ℝ)) *
              ((πs i₀ s * φ₀ s ^ (n - k)) * (A r ^ k * B r ^ (n - k))) := by
        intro s
        rw [add_pow, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_pow, mul_pow]
        ring
      simp_rw [e1]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, ← sum_mul]
      ring
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← mul_sum]
  rw [hL, hR]

/-- Splitting a powerset sum at `insert i₀ J'` (`i₀ ∉ J'`). -/
theorem tensor_sum_powerset_insert {ι : Type*} [DecidableEq ι] {i₀ : ι} {J' : Finset ι}
    (hi₀ : i₀ ∉ J') (F : Finset ι → ℝ) :
    ∑ D ∈ (insert i₀ J').powerset, F D =
      ∑ D ∈ J'.powerset, F D + ∑ D ∈ J'.powerset, F (insert i₀ D) := by
  rw [powerset_insert]
  have hdisj : Disjoint J'.powerset (J'.powerset.image (insert i₀)) := by
    rw [disjoint_left]
    intro D hD1 hD2
    rw [mem_image] at hD2
    obtain ⟨E, _, rfl⟩ := hD2
    exact hi₀ (mem_powerset.1 hD1 (mem_insert_self i₀ E))
  have hinj : Set.InjOn (insert i₀) (J'.powerset : Set (Finset ι)) := by
    intro D₁ hD₁ D₂ hD₂ heq
    have h1 : i₀ ∉ D₁ := fun h => hi₀ (mem_powerset.1 hD₁ h)
    have h2 : i₀ ∉ D₂ := fun h => hi₀ (mem_powerset.1 hD₂ h)
    have := congrArg (fun s => s.erase i₀) heq
    simpa [erase_insert h1, erase_insert h2] using this
  rw [sum_union hdisj, sum_image hinj]

/-! ## Induction over blocks and main theorem -/

theorem tensor_ind (m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 ≤ K) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ : θ ≤ tensor_theta0 m K) {α β ι : Type} [DecidableEq ι]
    (R : Finset α) (π : α → ℝ) (Rs : ι → Finset β) (πs : ι → β → ℝ)
    (proj : ι → α → β) (φ : ι → β → ℝ) (hπ : ∀ r ∈ R, 0 ≤ π r) :
    ∀ J : Finset ι,
      (∀ i ∈ J, ∀ s ∈ Rs i, 0 ≤ πs i s) →
      (∀ i ∈ J, ∑ s ∈ Rs i, πs i s = 1) →
      (∀ g : ι → β → ℝ,
        ∑ r ∈ R, π r * ∏ i ∈ J, g i (proj i r) = ∏ i ∈ J, ∑ s ∈ Rs i, πs i s * g i s) →
      (∀ i ∈ J, ∀ s ∈ Rs i, |φ i s| ≤ K) →
      ∀ a : Finset ι → ℝ,
        ∑ r ∈ R, π r * (∑ D ∈ J.powerset, a D * Real.sqrt θ ^ D.card *
            ∏ i ∈ D, φ i (proj i r)) ^ (2 * m) ≤
          (Real.exp (2 * θ * ∑ i ∈ J, (∑ s ∈ Rs i, πs i s * φ i s) ^ 2) *
            ∑ D ∈ J.powerset, a D ^ 2) ^ m := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _ _ hfac _ a
    have hπ1 : ∑ r ∈ R, π r = 1 := by
      have h := hfac (fun _ _ => 1)
      simpa using h
    simp only [powerset_empty, sum_singleton, card_empty, pow_zero, mul_one, prod_empty,
      sum_empty, mul_zero, Real.exp_zero, one_mul]
    rw [← sum_mul, hπ1, one_mul, pow_mul]
  | @insert i₀ J' hi₀ ih =>
    intro hπs0 hπs1 hfac hφ a
    have hπs0_i₀ := hπs0 i₀ (mem_insert_self i₀ J')
    have hπs1_i₀ := hπs1 i₀ (mem_insert_self i₀ J')
    have hφ_i₀ := hφ i₀ (mem_insert_self i₀ J')
    have hfac' := tensor_hfac_erase R π hi₀ Rs πs proj hπs1_i₀ hfac
    have hπs0' : ∀ i ∈ J', ∀ s ∈ Rs i, 0 ≤ πs i s :=
      fun i hi => hπs0 i (mem_insert_of_mem hi)
    have hπs1' : ∀ i ∈ J', ∑ s ∈ Rs i, πs i s = 1 :=
      fun i hi => hπs1 i (mem_insert_of_mem hi)
    have hφ' : ∀ i ∈ J', ∀ s ∈ Rs i, |φ i s| ≤ K :=
      fun i hi => hφ i (mem_insert_of_mem hi)
    let A : α → ℝ := fun r =>
      ∑ D ∈ J'.powerset, a D * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r)
    let B : α → ℝ := fun r =>
      ∑ D ∈ J'.powerset, a (insert i₀ D) * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r)
    have hpoly : ∀ r,
        ∑ D ∈ (insert i₀ J').powerset, a D * Real.sqrt θ ^ D.card * ∏ i ∈ D, φ i (proj i r) =
          A r + Real.sqrt θ * φ i₀ (proj i₀ r) * B r := by
      intro r
      rw [tensor_sum_powerset_insert hi₀]
      congr 1
      dsimp [B]
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      have hi₀D : i₀ ∉ D := fun h => hi₀ (mem_powerset.1 hD h)
      rw [card_insert_of_notMem hi₀D, pow_succ, prod_insert hi₀D]
      ring
    simp_rw [hpoly]
    have hA_poly : tensor_ProdPoly J' proj A := tensor_ProdPoly_poly J' proj φ θ a
    have hB_poly : tensor_ProdPoly J' proj B :=
      tensor_ProdPoly_poly J' proj φ θ (fun D => a (insert i₀ D))
    rw [tensor_fubini_pow R π hi₀ Rs πs proj hπs1_i₀ hfac hA_poly hB_poly (φ i₀) (Real.sqrt θ)
      (2 * m)]
    set z₀ : ℝ := ∑ s ∈ Rs i₀, πs i₀ s * φ i₀ s
    have hstep : ∑ r ∈ R, π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + Real.sqrt θ * φ i₀ s * B r) ^ (2 * m) ≤
        Real.exp (2 * θ * z₀ ^ 2) ^ m * ∑ r ∈ R, π r * (A r ^ 2 + B r ^ 2) ^ m := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hsc := tensor_scalar_step m hm (Rs i₀) (πs i₀) (φ i₀) K θ hK hθ0 hθ
        hπs0_i₀ hπs1_i₀ hφ_i₀ (A r) (B r)
      calc π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + Real.sqrt θ * φ i₀ s * B r) ^ (2 * m)
          ≤ π r * (Real.exp (2 * θ * z₀ ^ 2) ^ m * (A r ^ 2 + B r ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_left hsc (hπ r hr)
        _ = Real.exp (2 * θ * z₀ ^ 2) ^ m * (π r * (A r ^ 2 + B r ^ 2) ^ m) := by ring
    have hmink := tensor_minkowski R π (fun r => A r ^ 2) (fun r => B r ^ 2) m hm hπ
      (fun r _ => sq_nonneg (A r)) (fun r _ => sq_nonneg (B r))
    set E' : ℝ := Real.exp (2 * θ * ∑ i ∈ J', (∑ s ∈ Rs i, πs i s * φ i s) ^ 2)
    set SA : ℝ := ∑ D ∈ J'.powerset, a D ^ 2
    set SB : ℝ := ∑ D ∈ J'.powerset, a (insert i₀ D) ^ 2
    have hIH_A : ∑ r ∈ R, π r * (A r ^ 2) ^ m ≤ (E' * SA) ^ m := by
      simpa only [← pow_mul] using ih hπs0' hπs1' hfac' hφ' a
    have hIH_B : ∑ r ∈ R, π r * (B r ^ 2) ^ m ≤ (E' * SB) ^ m := by
      simpa only [← pow_mul] using ih hπs0' hπs1' hfac' hφ' (fun D => a (insert i₀ D))
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hSA : 0 ≤ E' * SA := mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)
    have hSB : 0 ≤ E' * SB := mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)
    have hsumA0 : 0 ≤ ∑ r ∈ R, π r * (A r ^ 2) ^ m :=
      sum_nonneg fun r hr => mul_nonneg (hπ r hr) (by positivity)
    have hsumB0 : 0 ≤ ∑ r ∈ R, π r * (B r ^ 2) ^ m :=
      sum_nonneg fun r hr => mul_nonneg (hπ r hr) (by positivity)
    have hrootA : (∑ r ∈ R, π r * (A r ^ 2) ^ m) ^ (1 / (m : ℝ)) ≤ E' * SA := by
      calc (∑ r ∈ R, π r * (A r ^ 2) ^ m) ^ (1 / (m : ℝ))
          ≤ ((E' * SA) ^ m) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow hsumA0 hIH_A (by positivity)
        _ = ((E' * SA) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by rw [Real.rpow_natCast]
        _ = E' * SA := by rw [one_div, Real.rpow_rpow_inv hSA hm0.ne']
    have hrootB : (∑ r ∈ R, π r * (B r ^ 2) ^ m) ^ (1 / (m : ℝ)) ≤ E' * SB := by
      calc (∑ r ∈ R, π r * (B r ^ 2) ^ m) ^ (1 / (m : ℝ))
          ≤ ((E' * SB) ^ m) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow hsumB0 hIH_B (by positivity)
        _ = ((E' * SB) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by rw [Real.rpow_natCast]
        _ = E' * SB := by rw [one_div, Real.rpow_rpow_inv hSB hm0.ne']
    have hcomb : ∑ r ∈ R, π r * (A r ^ 2 + B r ^ 2) ^ m ≤ (E' * (SA + SB)) ^ m := by
      calc ∑ r ∈ R, π r * (A r ^ 2 + B r ^ 2) ^ m
          ≤ ((∑ r ∈ R, π r * (A r ^ 2) ^ m) ^ (1 / (m : ℝ)) +
              (∑ r ∈ R, π r * (B r ^ 2) ^ m) ^ (1 / (m : ℝ))) ^ m := hmink
        _ ≤ (E' * SA + E' * SB) ^ m :=
            pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg hsumA0 _) (Real.rpow_nonneg hsumB0 _))
              (add_le_add hrootA hrootB) m
        _ = (E' * (SA + SB)) ^ m := by rw [← mul_add]
    have hexp_eq : Real.exp (2 * θ * z₀ ^ 2) * E' =
        Real.exp (2 * θ * ∑ i ∈ insert i₀ J', (∑ s ∈ Rs i, πs i s * φ i s) ^ 2) := by
      dsimp [E', z₀]
      rw [← Real.exp_add, sum_insert hi₀, mul_add]
    have hS_eq : SA + SB = ∑ D ∈ (insert i₀ J').powerset, a D ^ 2 :=
      (tensor_sum_powerset_insert hi₀ (fun D => a D ^ 2)).symm
    calc ∑ r ∈ R, π r * ∑ s ∈ Rs i₀, πs i₀ s * (A r + Real.sqrt θ * φ i₀ s * B r) ^ (2 * m)
        ≤ Real.exp (2 * θ * z₀ ^ 2) ^ m * ∑ r ∈ R, π r * (A r ^ 2 + B r ^ 2) ^ m := hstep
      _ ≤ Real.exp (2 * θ * z₀ ^ 2) ^ m * (E' * (SA + SB)) ^ m :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (Real.exp (2 * θ * z₀ ^ 2) * E' * (SA + SB)) ^ m := by
          rw [← mul_pow]; congr 1; ring
      _ = (Real.exp (2 * θ * ∑ i ∈ insert i₀ J', (∑ s ∈ Rs i, πs i s * φ i s) ^ 2) *
            ∑ D ∈ (insert i₀ J').powerset, a D ^ 2) ^ m := by rw [hexp_eq, hS_eq]

/-- Frozen node `tensor` (`SCClkHardNodes.lean:65`, `proof/clocks.md:534–541`). -/
theorem tensor : TensorStmt := by
  intro b K hb_even hb2 hK
  set m : ℕ := b / 2
  have hm : 1 ≤ m := by omega
  have hb_eq : b = 2 * m := by
    obtain ⟨k, hk⟩ := hb_even
    omega
  refine ⟨tensor_theta0 m K, tensor_theta0_pos m K, fun θ hθ0 hθ => ?_⟩
  intro α β ι _ R π J Rs πs proj φ hπ hπs0 hπs1 hfac hφ a
  rw [hb_eq]
  exact tensor_ind m hm K hK θ hθ0 hθ R π Rs πs proj φ hπ J hπs0 hπs1 hfac hφ a

end N

/-- **tensor** (`SCClkHardNodes.lean:65`, `proof/clocks.md:534–541`). -/
theorem tensor_proof : TensorStmt :=
  N.tensor

end SCClkHard
end CritFPTAS
