import CriticalCounting.HardCore.Walk.Heat

/-!
# The `M`-bootstrap and (G1) (Appendix C.1, end of "Heat")

Paper, Appendix C.1 (continuing `Walk/Heat.lean`):

> Set `M = max_{j≤T,e} (j + 1)‖B_j(e, ·)‖₂ ≥ 1`. By reversal and the middle split,
> `B_j(e, f) ≤ C M²/(j + 1)²`. For `t ≥ 16` average `B_t ≤ B_j P^{t−j}` over even
> `j ∈ [t/4, t/2]`. Each initial partial sum of those rows has decreasing rearrangement bounded
> by `C min(M²/t, q^{−1/2}, t/q)` [...]. Summation by parts and the even-step power bound yield
> `(t + 1)‖B_t(e, ·)‖₂ ≤ C √(1 + log M)`. Small `t` cost a constant. Maximizing implies a uniform
> bound on `M`; split again and sum over the bounded first and last darts. This proves (G1).

## Main results

* `row_heat`: `(t + 1) ‖B_t(e, ·)‖₂ ≤ heatConst d K C` for all `t`, `e`, given expected
  restricted visits `RestrictedVisitsMean G d K` and the heat bound `HeatBound G d C`.
* `G1`: the three bounds of (G1) with explicit constants:
  `Σ_y G_j(x, y) ≤ (d + 1)/d`, `G_j(x, y) ≤ g1Const d K C / (1 + j)²` (pointwise, the reading
  used in Appendices C.2 and D), `Σ_y G(x, y)² ≤ 2 K² log(2n)`.

See `Walk/Heat.lean` for the deviations (strong induction instead of a maximum; the weaker
`O(√(1 + M))` in place of `√(1 + log M)`, which still closes the bootstrap).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk

/-- `c = (1 + κ²)/(16 κ⁴)` with `κ = d K`. -/
def bootC (d : ℕ) (K : ℝ) : ℝ := (1 + ((d : ℝ) * K) ^ 2) / (16 * ((d : ℝ) * K) ^ 4)

/-- `L = 2048 (1 + C/8)² κ²`. -/
def bootL (d : ℕ) (K C : ℝ) : ℝ := 2048 * (1 + C / 8) ^ 2 * ((d : ℝ) * K) ^ 2

/-- The bootstrap constant `A = 16 + L (5 + c)`. -/
def heatConst (d : ℕ) (K C : ℝ) : ℝ := 16 + bootL d K C * (5 + bootC d K)

/-- The pointwise constant of (G1): `1 + 16 (d + 1)² A² / d`. -/
def g1Const (d : ℕ) (K C : ℝ) : ℝ := 1 + 16 * ((d : ℝ) + 1) ^ 2 * heatConst d K C ^ 2 / d

lemma bootC_nonneg (d : ℕ) (K : ℝ) : 0 ≤ bootC d K := by unfold bootC; positivity

lemma bootL_nonneg (d : ℕ) (K C : ℝ) : 0 ≤ bootL d K C := by unfold bootL; positivity

lemma sixteen_le_heatConst (d : ℕ) (K C : ℝ) : 16 ≤ heatConst d K C := by
  unfold heatConst
  have := bootL_nonneg d K C
  have := bootC_nonneg d K
  nlinarith

/-- The closing inequality `L (1 + c + 4A) ≤ A²`. -/
lemma boot_close (d : ℕ) (K C : ℝ) :
    bootL d K C * (1 + bootC d K + 4 * heatConst d K C) ≤ heatConst d K C ^ 2 := by
  have hL := bootL_nonneg d K C
  have hc := bootC_nonneg d K
  have hA := sixteen_le_heatConst d K C
  have hdef : heatConst d K C = 16 + bootL d K C * (5 + bootC d K) := rfl
  -- `A² ≥ A · L (5 + c) ≥ 4 L A + L (1 + c)`
  have h1 : heatConst d K C * (bootL d K C * (5 + bootC d K)) ≤ heatConst d K C ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_nonneg hL hc]

/-- The numeric step: `1 + log(1 + (N²/κ² + 1)(4A²/t)²/κ²) ≤ 1 + c + 4A` for `16 ≤ t`,
`16 N ≤ t`, `A ≥ 1`. -/
lemma boot_log_le {κ A t N c : ℝ} (hκ : 0 < κ) (hA : 1 ≤ A) (ht : 16 ≤ t) (hN0 : 0 ≤ N)
    (hN : 16 * N ≤ t) (hc : c = (1 + κ ^ 2) / (16 * κ ^ 4)) :
    1 + log (1 + (N ^ 2 / κ ^ 2 + 1) * (4 * A ^ 2 / t) ^ 2 / κ ^ 2) ≤ 1 + c + 4 * A := by
  have ht0 : 0 < t := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hX : (N ^ 2 / κ ^ 2 + 1) * (4 * A ^ 2 / t) ^ 2 / κ ^ 2 ≤ c * A ^ 4 := by
    have e1 : (N ^ 2 / κ ^ 2 + 1) * (4 * A ^ 2 / t) ^ 2 / κ ^ 2 =
        16 * A ^ 4 * (N ^ 2 + κ ^ 2) / (t ^ 2 * κ ^ 4) := by
      field_simp; norm_num
    rw [e1, hc, div_le_iff₀ (by positivity)]
    have e2 : (1 + κ ^ 2) / (16 * κ ^ 4) * A ^ 4 * (t ^ 2 * κ ^ 4) =
        A ^ 4 * t ^ 2 * (1 + κ ^ 2) / 16 := by
      field_simp
    rw [e2]
    have hN2 : 256 * N ^ 2 ≤ t ^ 2 := by nlinarith
    have ht2 : 256 ≤ t ^ 2 := by nlinarith
    have hA4 : 0 ≤ A ^ 4 := by positivity
    have : 256 * (N ^ 2 + κ ^ 2) ≤ t ^ 2 * (1 + κ ^ 2) := by nlinarith [sq_nonneg κ]
    nlinarith [mul_le_mul_of_nonneg_left this hA4]
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hlog : log (1 + (N ^ 2 / κ ^ 2 + 1) * (4 * A ^ 2 / t) ^ 2 / κ ^ 2) ≤
      log ((1 + c) * A ^ 4) := by
    refine log_le_log (by positivity) ?_
    nlinarith
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have h1 : log (1 + c) ≤ c := by
    have := log_le_sub_one_of_pos (show 0 < 1 + c by positivity); linarith
  have h2 : log A ≤ A - 1 := log_le_sub_one_of_pos (by linarith)
  push_cast at hlog
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **The bootstrap.** Given expected restricted visits (`K`) and the heat bound (`C`),
`(t + 1) ‖B_t(e, ·)‖₂ ≤ heatConst d K C` for every `t` and every dart `e`. -/
theorem row_heat (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K C : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C) (hvis : RestrictedVisitsMean G d K) (hheat : HeatBound G d C) (t : ℕ)
    (e : G.Dart) : ((t : ℝ) + 1) * l2 (kerB G d t e) ≤ heatConst d K C := by
  induction t using Nat.strong_induction_on generalizing e with
  | _ t ih =>
  set A := heatConst d K C with hAdef
  have hA16 : 16 ≤ A := sixteen_le_heatConst d K C
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases ht : t < 16
  · have h1 : l2 (kerB G d t e) ≤ 1 :=
      (l2_le_sum (kerB_nonneg t e)).trans (sum_kerB_le_one hd hdeg t e)
    have h16 : (t : ℝ) + 1 ≤ 16 := by exact_mod_cast (by omega : t + 1 ≤ 16)
    nlinarith [l2_nonneg (kerB G d t e)]
  have ht16 : 16 ≤ t := by omega
  have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht16
  have ht0 : (0 : ℝ) < t := by linarith
  set κ : ℝ := d * K with hκdef
  have hκ : 0 < κ := mul_pos hd0 hK
  -- the averaging window
  set N := t / 16 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNR : 16 * (N : ℝ) ≤ t := by exact_mod_cast (by omega : 16 * N ≤ t)
  have ht32 : (t : ℝ) + 1 ≤ 32 * N := by exact_mod_cast (by omega : t + 1 ≤ 32 * N)
  let j : ℕ → ℕ := fun i => t / 4 + 2 * i
  let m : ℕ → ℕ := fun i => t - j i
  have hjm : ∀ i < N, j i + m i = t := fun i hi => by simp only [j, m]; omega
  have hjt : ∀ i < N, j i < t := fun i hi => by simp only [j]; omega
  have hm2 : ∀ i < N, 2 ≤ m i := fun i hi => by simp only [j, m]; omega
  have hmR : ∀ i < N, (t : ℝ) / 2 ≤ m i := fun i hi => by
    have : t ≤ 2 * m i := by simp only [j, m]; omega
    have : (t : ℝ) ≤ 2 * (m i : ℝ) := by exact_mod_cast this
    linarith
  have hmsucc : ∀ i, i + 1 < N → m (i + 1) = m i - 2 := fun i hi => by simp only [j, m]; omega
  have hjR : ∀ i < N, (t : ℝ) / 4 ≤ (j i : ℝ) + 1 := fun i hi => by
    have : t ≤ 4 * (j i + 1) := by simp only [j]; omega
    have : (t : ℝ) ≤ 4 * ((j i : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hjinj : Function.Injective j := fun a b h => by simp only [j] at h; omega
  -- entries of the averaged rows
  have hentry : ∀ i < N, ∀ f, kerB G d (j i) e f ≤ 64 * A ^ 2 / (t : ℝ) ^ 2 := by
    intro i hi f
    have h := kerB_entry_le (A := A) (fun s hs e' => ih s (lt_of_le_of_lt hs (hjt i hi)) e') e f
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hjR i hi
    have h2 : (t : ℝ) ^ 2 ≤ 16 * ((j i : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg A]
  -- partial sums
  let S : ℕ → G.Dart → ℝ := fun i => ∑ k ∈ range (i + 1), kerB G d (j k) e
  have hSapp : ∀ i f, S i f = ∑ k ∈ range (i + 1), kerB G d (j k) e f := fun i f => by
    simp only [S, Finset.sum_apply]
  set σ : ℝ := √(2 * κ ^ 2 * (1 + bootC d K + 4 * A)) with hσdef
  have hS : ∀ i < N, l2 (S i) ≤ σ := by
    intro i hi
    have hnn : ∀ f, 0 ≤ S i f := fun f => by
      rw [hSapp]; exact sum_nonneg fun k _ => kerB_nonneg _ _ _
    have hle : ∀ f, S i f ≤ 4 * A ^ 2 / t := by
      intro f
      rw [hSapp]
      calc ∑ k ∈ range (i + 1), kerB G d (j k) e f
          ≤ ∑ _k ∈ range (i + 1), 64 * A ^ 2 / (t : ℝ) ^ 2 :=
            sum_le_sum fun k hk => hentry k (by rw [mem_range] at hk; omega) f
        _ = ((i : ℝ) + 1) * (64 * A ^ 2 / (t : ℝ) ^ 2) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (N : ℝ) * (64 * A ^ 2 / (t : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by omega : i + 1 ≤ N)
        _ ≤ 4 * A ^ 2 / t := by
            rw [show (N : ℝ) * (64 * A ^ 2 / (t : ℝ) ^ 2) = (16 * N) * (4 * A ^ 2) / (t * t) by
              ring, div_le_div_iff₀ (by positivity) ht0]
            have : (16 * (N : ℝ)) * (4 * A ^ 2) ≤ t * (4 * A ^ 2) :=
              mul_le_mul_of_nonneg_right hNR (by positivity)
            nlinarith
    have hsub : ∀ T : Finset G.Dart, ∑ f ∈ T, S i f ≤ κ * √(T.card) := by
      intro T
      have := sum_sum_kerB_le hd hK.le hvis e T ((range (i + 1)).image j)
      simp_rw [hSapp]
      rw [hκdef]
      refine le_of_eq_of_le ?_ this
      refine sum_congr rfl fun f _ => ?_
      rw [sum_image fun a _ b _ h => hjinj h]
    have htot : ∑ f, S i f ≤ N := by
      simp_rw [hSapp]
      rw [sum_comm]
      calc ∑ k ∈ range (i + 1), ∑ f, kerB G d (j k) e f ≤ ∑ _k ∈ range (i + 1), (1 : ℝ) :=
            sum_le_sum fun k _ => sum_kerB_le_one hd hdeg _ e
        _ = (i : ℝ) + 1 := by simp
        _ ≤ N := by exact_mod_cast (by omega : i + 1 ≤ N)
    have h3 := sum_sq_le_of_three (S i) hnn (α := 4 * A ^ 2 / t) (κ := κ) (μ := N)
      (by positivity) hκ hle hsub htot
    have h4 := boot_log_le hκ (by linarith : (1 : ℝ) ≤ A) htR (by positivity) hNR
      (c := bootC d K) (by rw [bootC, hκdef])
    unfold l2
    refine sqrt_le_sqrt (h3.trans ?_)
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hσ0 : 0 ≤ σ := sqrt_nonneg _
  -- averaging: `N B_t ≤ Σ_i B_{j_i} P^{m_i}`
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let W : G.Dart → ℝ := ∑ i ∈ range N, Matrix.vecMul (kerB G d (j i) e) (nbK G d ^ m i)
  have hW : ∀ f, (N : ℝ) * kerB G d t e f ≤ W f := by
    intro f
    simp only [W, Finset.sum_apply]
    calc (N : ℝ) * kerB G d t e f = ∑ _i ∈ range N, kerB G d t e f := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => by
          have := kerB_add_le_vecMul hd (j i) (m i) e f
          rwa [hjm i (mem_range.1 hi)] at this
  have hlW : (N : ℝ) * l2 (kerB G d t e) ≤ l2 W := by
    have h0 : ∀ f, 0 ≤ ((N : ℝ) • kerB G d t e) f := fun f => by
      rw [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg N) (kerB_nonneg _ _ _)
    have h1 : ∀ f, ((N : ℝ) • kerB G d t e) f ≤ W f := fun f => by
      rw [Pi.smul_apply, smul_eq_mul]; exact hW f
    have := l2_mono h0 h1
    rwa [l2_smul, abs_of_nonneg (by positivity)] at this
  -- summation by parts
  have habel := abel_vecMul (fun i => kerB G d (j i) e) (fun i => nbK G d ^ m i) n
  have hWeq : W = Matrix.vecMul (S n) (nbK G d ^ m n) +
      ∑ i ∈ range n, Matrix.vecMul (S i) (nbK G d ^ m i - nbK G d ^ m (i + 1)) := by
    simp only [W, hn]; exact habel
  have hlW2 : l2 W ≤ σ * (1 + C / 8) := by
    rw [hWeq]
    refine (l2_add_le _ _).trans ?_
    have hfirst : l2 (Matrix.vecMul (S n) (nbK G d ^ m n)) ≤ σ :=
      (l2_vecMul_nbK_pow_le hd hdeg _ _).trans (hS n (by omega))
    have hsecond : l2 (∑ i ∈ range n, Matrix.vecMul (S i) (nbK G d ^ m i - nbK G d ^ m (i + 1)))
        ≤ σ * (C / 8) := by
      refine (l2_sum_le _ _).trans ?_
      calc ∑ i ∈ range n, l2 (Matrix.vecMul (S i) (nbK G d ^ m i - nbK G d ^ m (i + 1)))
          ≤ ∑ _i ∈ range n, 2 * C / t * σ := by
            refine sum_le_sum fun i hi => ?_
            have hi' : i + 1 < N := by rw [mem_range] at hi; omega
            rw [hmsucc i hi']
            refine (hheat (m i) (hm2 i (by omega)) (S i)).trans ?_
            have hmi := hmR i (by omega)
            have hmpos : (0 : ℝ) < m i := by linarith
            calc C / (m i) * l2 (S i) ≤ C / (m i) * σ :=
                  mul_le_mul_of_nonneg_left (hS i (by omega)) (by positivity)
              _ ≤ 2 * C / t * σ := by
                  refine mul_le_mul_of_nonneg_right ?_ hσ0
                  rw [div_le_div_iff₀ hmpos ht0]
                  nlinarith
        _ = (n : ℝ) * (2 * C / t * σ) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ σ * (C / 8) := by
            have hn16 : 16 * (n : ℝ) ≤ t := by
              have : 16 * n ≤ t := by omega
              exact_mod_cast this
            rw [show (n : ℝ) * (2 * C / t * σ) = σ * C * (2 * n) / t by ring,
              div_le_iff₀ ht0]
            nlinarith [mul_nonneg hσ0 hC]
    linarith
  -- combine
  have hfin : ((t : ℝ) + 1) * l2 (kerB G d t e) ≤ 32 * (σ * (1 + C / 8)) := by
    calc ((t : ℝ) + 1) * l2 (kerB G d t e) ≤ 32 * N * l2 (kerB G d t e) :=
          mul_le_mul_of_nonneg_right ht32 (l2_nonneg _)
      _ = 32 * ((N : ℝ) * l2 (kerB G d t e)) := by ring
      _ ≤ 32 * (σ * (1 + C / 8)) := by linarith [hlW.trans hlW2]
  refine hfin.trans ?_
  -- `32 σ (1 + C/8) ≤ A` by the closing inequality
  have hclose := boot_close d K C
  rw [← hAdef] at hclose
  have hsq : (32 * (σ * (1 + C / 8))) ^ 2 ≤ A ^ 2 := by
    have : (32 * (σ * (1 + C / 8))) ^ 2 = bootL d K C * (1 + bootC d K + 4 * A) := by
      rw [mul_pow, mul_pow, hσdef, sq_sqrt (by
        have := bootC_nonneg d K; positivity), bootL, hκdef]
      ring
    rw [this]; exact hclose
  have h0 : 0 ≤ 32 * (σ * (1 + C / 8)) := by positivity
  exact (pow_le_pow_iff_left₀ h0 (by linarith) two_ne_zero).1 hsq

/-- **(G1)** for a graph of maximum degree `≤ d + 1`, from expected restricted visits and the
heat bound: the row sums of `G_j` are at most `(d + 1)/d`, the entries satisfy
`G_j(x, y) ≤ g1Const d K C / (1 + j)²`, and `Σ_y G(x, y)² ≤ 2 K² log(2n)`. -/
theorem G1 (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hvis : RestrictedVisitsMean G d K) (hheat : HeatBound G d C) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤ g1Const d K C / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤ 2 * K ^ 2 * log (2 * Fintype.card V)) := by
  refine ⟨fun j x => sum_greenJ_le hd hdeg j x, ?_, fun x => bubble_log_two_mul G d hvis x⟩
  intro j x y
  set A := heatConst d K C with hAdef
  have hA16 := sixteen_le_heatConst d K C
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 ≤ 16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d := by positivity
  have hg1 : g1Const d K C = 1 + 16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d := rfl
  cases j with
  | zero =>
    have h0 : greenJ G d 0 x y ≤ 1 := by
      simp only [greenJ, spaths, ext_zero, sum_singleton, pow_zero, inv_one]
      split_ifs <;> norm_num
    rw [hg1]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    linarith
  | succ i =>
    rw [greenJ_succ_eq]
    have hentry : ∀ e f : G.Dart, kerB G d i e f ≤ 4 * A ^ 2 / ((i : ℝ) + 1) ^ 2 :=
      fun e f => kerB_entry_le (fun s _ e' => row_heat hd hdeg hK hC hvis hheat s e') e f
    have hc1 : ((univ.filter (fun e : G.Dart => e.fst = x)).card : ℝ) ≤ d + 1 := by
      rw [G.dart_fst_fiber_card_eq_degree]; exact_mod_cast hdeg x
    have hc2 : ((univ.filter (fun f : G.Dart => f.snd = y)).card : ℝ) ≤ d + 1 := by
      rw [card_filter_snd]; exact_mod_cast hdeg y
    have hq : (0 : ℝ) ≤ 4 * A ^ 2 / ((i : ℝ) + 1) ^ 2 := by positivity
    calc (d : ℝ)⁻¹ * ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = x),
          ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = y), kerB G d i e f
        ≤ (d : ℝ)⁻¹ * ∑ _e ∈ univ.filter (fun e : G.Dart => e.fst = x),
          ∑ _f ∈ univ.filter (fun f : G.Dart => f.snd = y), 4 * A ^ 2 / ((i : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => sum_le_sum fun f _ => hentry e f)
            (by positivity)
      _ = (d : ℝ)⁻¹ * ((univ.filter (fun e : G.Dart => e.fst = x)).card *
          ((univ.filter (fun f : G.Dart => f.snd = y)).card * (4 * A ^ 2 / ((i : ℝ) + 1) ^ 2))) := by
          simp only [sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ)⁻¹ * (((d : ℝ) + 1) * (((d : ℝ) + 1) * (4 * A ^ 2 / ((i : ℝ) + 1) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 hq) (by positivity) (by positivity)
      _ ≤ g1Const d K C / (((i + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          rw [hg1]
          push_cast
          have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hi2 : ((i : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by nlinarith
          rw [show (d : ℝ)⁻¹ * (((d : ℝ) + 1) * (((d : ℝ) + 1) * (4 * A ^ 2 / ((i : ℝ) + 1) ^ 2))) =
            (16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d) / (4 * ((i : ℝ) + 1) ^ 2) by
              field_simp; ring]
          calc (16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d) / (4 * ((i : ℝ) + 1) ^ 2)
              ≤ (16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d) / (((i : ℝ) + 1 + 1) ^ 2) :=
                div_le_div_of_nonneg_left hB (by positivity) hi2
            _ ≤ (1 + 16 * ((d : ℝ) + 1) ^ 2 * A ^ 2 / d) / (((i : ℝ) + 1 + 1) ^ 2) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)

end CriticalCounting.HardCore.Walk
