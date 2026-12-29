import CritFPTAS.SCLargeBasic

/-!
# SC-LARGE node [COMB] (large.md §5.4, generic): PROVED

`comb_proof : RegCombStmt`. On a finite probability space: if `m' = m·f` coordinatewise with
`c₁ ≤ m ≤ C₁`, a nonempty finite net `𝒩` has `log|𝒩| ≤ C_N Z` and `log E exp(c_N dist(f,𝒩)²) ≤ C_N Z`,
and the scalar tests `log E e^{v·m'} ≤ C_s(Z+‖v‖²)` hold for every `v`, then
`log E exp(c‖f‖²) ≤ CZ`.

Source (large.md §5.4): "For a nearest `u∈𝒩`, (L2) implies `u·m' ≥ c‖f‖²−C‖u−f‖‖f‖`. Subtracting a
sufficiently small fixed multiple of `‖u‖²` still leaves a lower bound `c'‖f‖²−C'dist(f,𝒩)²`. Use
(L7) with `v` a sufficiently small fixed multiple of each `u`, so that the quadratic penalty absorbs
the scalar test cost. Sum over the net, and use (L8) with Cauchy–Schwarz."

Proof. Coordinatewise, with `g = u − f`, `K₁ = C₁²/(2c₁)`, `P = 2C_s't²`, `b = tK₁ + 2P`
(`C_s' = C_s + 1`, `t = min(1, c₁/(16C_s'), c_N/(2K₁+8C_s'))`):
`(tc₁/4) f² ≤ t u(mf) − Pu² + b(f−u)²` (from `(c₁f+mg)² ≥ 0`, `m² ≤ C₁²`, `8P ≤ tc₁`). At the nearest
`u`, `exp((tc₁/4)‖f‖²) ≤ X·Y` with `X = Σ_{u∈𝒩} exp(t u·m' − P‖u‖²)`, `Y = exp(b·dist²)`;
`log E(XY) ≤ ½ log E X² + ½ log E Y²` (`logE_add_half`); `X² ≤ |𝒩| Σ_u exp(2t u·m' − 2P‖u‖²)` and the
scalar test at `v = 2tu` gives `E X² ≤ |𝒩|² e^{C_s'Z}`; `2b ≤ c_N` gives `E Y² ≤ e^{C_NZ}`. Constants:
`c = tc₁/4`, `C = C_N + (C_s' + C_N)/2`.

Reused: `Finset.exists_min_image`, `Finset.inf'_le`, `Finset.le_inf'`, `sq_sum_le_card_mul_sum_sq`,
`Real.log_le_iff_le_exp`, `Real.add_pow_le_pow_mul_pow_of_add_eq_one` (not needed), and the
`SCLargeBasic` lemmas `logE_mono`, `logE_add_half`, `sum_mu_exp_pos`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCLarge

open Finset

lemma distSq_nonneg {ι : Type} [Fintype ι] (f : ι → ℝ) (N : Finset (ι → ℝ)) : 0 ≤ distSq f N := by
  unfold distSq
  split_ifs with h
  · exact Finset.le_inf' h _ fun u _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  · exact le_rfl

lemma distSq_eq_of_min {ι : Type} [Fintype ι] (f : ι → ℝ) {N : Finset (ι → ℝ)} (hN : N.Nonempty)
    {u : ι → ℝ} (hu : u ∈ N) (hmin : ∀ u' ∈ N, ∑ i, (f i - u i) ^ 2 ≤ ∑ i, (f i - u' i) ^ 2) :
    distSq f N = ∑ i, (f i - u i) ^ 2 := by
  unfold distSq
  rw [dif_pos hN]
  exact le_antisymm (Finset.inf'_le _ hu) (Finset.le_inf' hN _ hmin)

/-- `log E e^F ≤ log E e^{F'}` when `F ≤ F'` on the support of `μ`. -/
lemma logE_mono_supp {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ} (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | h0
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← h0, zero_mul, zero_mul]

private lemma exp_term_le_total {α : Type} (A : Finset α) (g : α → ℝ) (x : α) (hx : x ∈ A) :
    Real.exp (g x) ≤ ∑ y ∈ A, Real.exp (g y) :=
  Finset.single_le_sum (f := fun y => Real.exp (g y)) (fun y _ => (Real.exp_pos (g y)).le) hx

set_option maxHeartbeats 500000 in
/-- **[COMB] PROVED.** -/
theorem comb_proof : RegCombStmt := by
  intro c₁ C₁ Cs cN CN hc₁ hC₁ hCs hcN hCN
  set Cs' : ℝ := Cs + 1 with hCs'
  have hCs'0 : 0 < Cs' := by linarith
  set K₁ : ℝ := C₁ ^ 2 / (2 * c₁) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₁e : 2 * c₁ * K₁ = C₁ ^ 2 := by rw [hK₁]; field_simp
  set t : ℝ := min (min 1 (c₁ / (16 * Cs'))) (cN / (2 * K₁ + 8 * Cs')) with ht
  have ht0 : 0 < t := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ c₁ / (16 * Cs') := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ cN / (2 * K₁ + 8 * Cs') := min_le_right _ _
  set P : ℝ := 2 * Cs' * t ^ 2 with hP
  set b : ℝ := t * K₁ + 2 * P with hb
  have hP0 : 0 ≤ P := by positivity
  have h8P : 8 * P ≤ t * c₁ := by
    have : 16 * Cs' * t ≤ c₁ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Cs')).1 ht2
      linarith
    have : 16 * Cs' * t * t ≤ c₁ * t := mul_le_mul_of_nonneg_right this ht0.le
    rw [hP]; nlinarith
  have h2b : 2 * b ≤ cN := by
    have h1 : t * (2 * K₁ + 8 * Cs') ≤ cN := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₁ + 8 * Cs')).1 ht3
      linarith
    have htt : t ^ 2 ≤ t := by nlinarith
    rw [hb, hP]; nlinarith
  refine ⟨t * c₁ / 4, CN + (Cs' + CN) / 2, by positivity, by positivity, ?_⟩
  intro Ω _ ι _ μ hμ hμ1 f mv mult N Z hZ hN hfac hNc hNd hsc
  -- the coordinate inequality
  have coord : ∀ m x u : ℝ, c₁ ≤ m → m ≤ C₁ →
      t * c₁ / 4 * x ^ 2 ≤ t * (u * (m * x)) - P * u ^ 2 + b * (x - u) ^ 2 := by
    intro m x u hm1 hm2
    have hm2' : m ^ 2 ≤ C₁ ^ 2 := by nlinarith
    have h1 : 0 ≤ m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2 := by
      have e : 2 * c₁ * (m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2) =
          (c₁ * x + m * (u - x)) ^ 2 + (C₁ ^ 2 - m ^ 2) * (u - x) ^ 2 := by
        rw [← hK₁e]; ring
      have h2 : 0 ≤ 2 * c₁ * (m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2) := by
        rw [e]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      by_contra hneg
      have hlt := lt_of_not_ge hneg
      have : 2 * c₁ * (m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hlt
      linarith
    have A1 : 0 ≤ t * (m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2) :=
      mul_nonneg ht0.le h1
    have A2 : 0 ≤ t * (m - c₁) * x ^ 2 :=
      mul_nonneg (mul_nonneg ht0.le (by linarith)) (sq_nonneg _)
    have A3 : 0 ≤ P * (x - (u - x)) ^ 2 := mul_nonneg hP0 (sq_nonneg _)
    have A4 : 0 ≤ (t * c₁ / 4 - 2 * P) * x ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have e2 : t * (u * (m * x)) - P * u ^ 2 + b * (x - u) ^ 2 - t * c₁ / 4 * x ^ 2 =
        t * (m * x * (u - x) + c₁ / 2 * x ^ 2 + K₁ * (u - x) ^ 2) + t * (m - c₁) * x ^ 2 +
          P * (x - (u - x)) ^ 2 + (t * c₁ / 4 - 2 * P) * x ^ 2 := by
      rw [hb]; ring
    linarith
  -- the two random variables
  set X : Ω → ℝ := fun ω => ∑ u ∈ N, Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) with hX
  have hX0 : ∀ ω, 0 < X ω := fun ω => Finset.sum_pos (fun u _ => Real.exp_pos _) hN
  -- pointwise bound on the support
  have hpt : ∀ ω, 0 < μ ω → t * c₁ / 4 * ∑ i, f ω i ^ 2 ≤
      Real.log (X ω) + b * distSq (f ω) N := by
    intro ω hω
    obtain ⟨u, hu, humin⟩ := N.exists_min_image (fun u => ∑ i, (f ω i - u i) ^ 2) hN
    rw [distSq_eq_of_min (f ω) hN hu humin]
    have hsum : t * c₁ / 4 * ∑ i, f ω i ^ 2 ≤
        (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) + b * ∑ i, (f ω i - u i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hm1, hm2, hm3⟩ := hfac ω hω i
      rw [hm3]
      exact coord (mult ω i) (f ω i) (u i) hm1 hm2
    have hle : Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ≤ X ω :=
      exp_term_le_total N (fun v : ι → ℝ => t * ∑ i, v i * mv ω i - P * ∑ i, v i ^ 2) u hu
    have hlog : t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2 ≤ Real.log (X ω) := by
      rw [Real.le_log_iff_exp_le (hX0 ω)]; exact hle
    linarith
  -- E X² ≤ |N|² e^{Cs' Z}
  have hNpos : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  have hEX : ∑ ω, μ ω * Real.exp (2 * Real.log (X ω)) ≤
      (N.card : ℝ) * ((N.card : ℝ) * Real.exp (Cs' * Z)) := by
    have hsq : ∀ ω, Real.exp (2 * Real.log (X ω)) = X ω ^ 2 := fun ω => by
      rw [show 2 * Real.log (X ω) = (2 : ℕ) * Real.log (X ω) by norm_num, Real.exp_nat_mul,
        Real.exp_log (hX0 ω)]
    simp only [hsq]
    have hcs : ∀ ω, X ω ^ 2 ≤ (N.card : ℝ) *
        ∑ u ∈ N, Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ^ 2 := fun ω =>
      sq_sum_le_card_mul_sum_sq
    have hterm : ∀ u ∈ N, ∑ ω, μ ω * Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ^ 2 ≤
        Real.exp (Cs' * Z) := by
      intro u _
      have hs := hsc (fun i => 2 * t * u i)
      have hpos := sum_mu_exp_pos hμ hμ1 (fun ω => ∑ i, (2 * t * u i) * mv ω i)
      have hle : ∑ ω, μ ω * Real.exp (∑ i, (2 * t * u i) * mv ω i) ≤
          Real.exp (Cs * (Z + ∑ i, (2 * t * u i) ^ 2)) :=
        (Real.log_le_iff_le_exp hpos).1 hs
      have hu2 : ∑ i, (2 * t * u i) ^ 2 = 4 * t ^ 2 * ∑ i, u i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hU0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hZ0 : 0 ≤ Z := by linarith
      have e : ∀ ω, Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ^ 2 =
          Real.exp (∑ i, (2 * t * u i) * mv ω i) * Real.exp (-(2 * P * ∑ i, u i ^ 2)) := by
        intro ω
        have h2 : ∑ i, (2 * t * u i) * mv ω i = 2 * (t * ∑ i, u i * mv ω i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [sq, ← Real.exp_add, ← Real.exp_add, h2]
        congr 1
        ring
      simp only [e]
      have e2 : ∑ ω, μ ω * (Real.exp (∑ i, (2 * t * u i) * mv ω i) *
          Real.exp (-(2 * P * ∑ i, u i ^ 2))) =
          (∑ ω, μ ω * Real.exp (∑ i, (2 * t * u i) * mv ω i)) *
            Real.exp (-(2 * P * ∑ i, u i ^ 2)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e2]
      calc (∑ ω, μ ω * Real.exp (∑ i, (2 * t * u i) * mv ω i)) *
            Real.exp (-(2 * P * ∑ i, u i ^ 2))
          ≤ Real.exp (Cs * (Z + ∑ i, (2 * t * u i) ^ 2)) * Real.exp (-(2 * P * ∑ i, u i ^ 2)) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = Real.exp (Cs * Z + (4 * Cs * t ^ 2 - 2 * P) * ∑ i, u i ^ 2) := by
            rw [← Real.exp_add, hu2]; ring_nf
        _ ≤ Real.exp (Cs' * Z) := by
            rw [Real.exp_le_exp, hP]
            have : (4 * Cs * t ^ 2 - 2 * (2 * Cs' * t ^ 2)) * ∑ i, u i ^ 2 ≤ 0 := by
              apply mul_nonpos_of_nonpos_of_nonneg _ hU0
              rw [hCs']; nlinarith [sq_nonneg t]
            have : Cs * Z ≤ Cs' * Z := mul_le_mul_of_nonneg_right (by linarith) hZ0
            linarith
    calc ∑ ω, μ ω * X ω ^ 2
        ≤ ∑ ω, μ ω * ((N.card : ℝ) *
            ∑ u ∈ N, Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ^ 2) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hcs ω) (hμ ω)
      _ = (N.card : ℝ) * ∑ u ∈ N,
            ∑ ω, μ ω * Real.exp (t * ∑ i, u i * mv ω i - P * ∑ i, u i ^ 2) ^ 2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ (N.card : ℝ) * ∑ u ∈ N, Real.exp (Cs' * Z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hNpos.le
      _ = (N.card : ℝ) * ((N.card : ℝ) * Real.exp (Cs' * Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hEXlog : Real.log (∑ ω, μ ω * Real.exp (2 * Real.log (X ω))) ≤
      2 * Real.log N.card + Cs' * Z := by
    have hpos := sum_mu_exp_pos hμ hμ1 (fun ω => 2 * Real.log (X ω))
    refine (Real.log_le_log hpos hEX).trans (le_of_eq ?_)
    rw [Real.log_mul hNpos.ne' (by positivity), Real.log_mul hNpos.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  -- E Y² ≤ e^{CN Z}
  have hEY : Real.log (∑ ω, μ ω * Real.exp (2 * (b * distSq (f ω) N))) ≤ CN * Z := by
    refine (logE_mono hμ hμ1 fun ω => ?_).trans hNd
    have := distSq_nonneg (f ω) N
    nlinarith
  -- assemble
  have hmain := logE_add_half hμ hμ1 (fun ω => Real.log (X ω)) (fun ω => b * distSq (f ω) N)
  have h1 := logE_mono_supp hμ hμ1 (F := fun ω => t * c₁ / 4 * ∑ i, f ω i ^ 2)
    (F' := fun ω => Real.log (X ω) + b * distSq (f ω) N) hpt
  have hlogN : Real.log N.card ≤ CN * Z := hNc
  calc Real.log (∑ ω, μ ω * Real.exp (t * c₁ / 4 * ∑ i, f ω i ^ 2))
      ≤ Real.log (∑ ω, μ ω * Real.exp (Real.log (X ω) + b * distSq (f ω) N)) := h1
    _ ≤ (1 / 2) * (2 * Real.log N.card + Cs' * Z) + (1 / 2) * (CN * Z) := by
        refine hmain.trans ?_
        linarith
    _ ≤ (CN + (Cs' + CN) / 2) * Z := by nlinarith

end CritFPTAS.SCLarge
