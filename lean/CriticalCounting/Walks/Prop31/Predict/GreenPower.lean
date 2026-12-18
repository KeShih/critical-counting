import CriticalCounting.Walks.Prop31.Geom.Green
import Mathlib.Analysis.MeanInequalities

/-!
# Walks paper §9.2: `G(G^{[q]}) ⪯ G` (blueprint B4.2.15)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, "Extending the
prediction", second term of (eq:remaining)):

> For the second, put `q = 2/r = 2 − 4/(P_1+2)` and write `[q]` for entrywise power. On a length
> range `I = [j, 2j)`, (eq:bubble) implies
>   `G(G_I^{[q]}) ≤ (Cℓ/j)^{q−1} G G_{≤2j} ≲ ℓ² j^{2−q} G`.
> Since `n^{2−q} = O(1)`, convexity over the dyadic ranges and length zero gives `G(G^{[q]}) ⪯ G`.

Blueprint B4.2.15: for `q = 2/r` and `L ≥ log(n+2)`, entrywise `Σ_z G(x,z) G(z,y)^q ≤ P G(x,y)`.

## What is proved

For every finite simple graph of maximum degree `≤ d + 1` (`d ≥ 2`; in particular for the current
graph `Geom.onSet G S`, which satisfies the same degree bound, `Geom.onSet_degree`), every
exponent `1 ≤ q ≤ 2` and every `A` with `(2n)^{2−q} ≤ A`:

* `green_powq_le`:
  `Σ_z G(x,z) G(z,y)^q ≤ greenPowConst d · A · (⌊log₂ n⌋ + 2)² · ℓ · G(x,y)`,
  with `greenPowConst d = 2 (1 + 2 H_d) K_d` (L3's `ptConst`, `bubbleConst`) and `ℓ = log(2n+2)`.
* `green_powq_le_paper`: the paper's `q = 2/r`, `r = 1 + 2/P₁` (`P₁ ≥ 2`), `log(2n) ≤ 2(P₁+2)`, `A = e⁸`.
* `green_powq_le_exp`: the same with `A = e^c` under `(2 − q) · log(2n) ≤ c`; for the paper's
  `q = 2 − 4/(P_1+2)` and `log(2n) ≤ 2(P_1+2)` this is `A = e^8` (`two_sub_q_mul_log_le`).

The factor `(⌊log₂ n⌋ + 2)² ℓ` is `O(ℓ³)`, a polynomial in `L` once `log n ≤ L`.

## Proof (as in the paper)

Split lengths into the dyadic blocks `I_0 = {0}`, `I_k = [2^{k−1}, 2^k)` (`bucket`), `k ≤ ⌊log₂ n⌋+1`,
and write `G = Σ_k G_{I_k}` (`green_eq_sum_blockG`). Convexity (power mean, `Real.rpow_sum_le_const_
mul_sum_rpow_of_nonneg`) gives `G^q ≤ (K+1)^{q−1} Σ_k G_{I_k}^q`. The tail bound `G_{≥r} ≤ H_d/r`
(L3's `greenGe_le`, stronger than the paper's `Cℓ/r`) gives `G_{I_k} ≤ 2H_d/2^k`, hence
`G_{I_k}^q ≤ (2H_d/2^k)^{q−1} G_{I_k}`; and `G G_{I_k} ≤ G G_{≤2^k} ≤ (2^k+1) K_d ℓ G` (L3's `conv`).
Finally `(2^k)^{−(q−1)}(2^k + 1) ≤ 2 (2^k)^{2−q} ≤ 2 (2n)^{2−q}`.

## Deviations

* The paper's `(Cℓ/j)^{q−1}` is replaced by the stronger `(2H_d/2^k)^{q−1}` (no `ℓ`); the bound is
  therefore `ℓ³` instead of the paper's `ℓ²·log n`-type factor, both polynomial in `L`.
* The hypothesis `n^{2−q} = O(1)` is made explicit as `(2n)^{2−q} ≤ A`.
-/

noncomputable section

open Finset Real

namespace CriticalCounting.Walks.Prop31.Predict

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry
  CriticalCounting.Walks.Prop31.Geom

/-- The dyadic block of a length: `0 ↦ 0`, `j ∈ [2^{k−1}, 2^k) ↦ k`. -/
def bucket (j : ℕ) : ℕ := if j = 0 then 0 else Nat.log 2 j + 1

lemma bucket_le {j n : ℕ} (hj : j < n) : bucket j ≤ Nat.log 2 n + 1 := by
  unfold bucket
  split_ifs
  · omega
  · have := Nat.log_mono_right (b := 2) hj.le; omega

lemma lt_two_pow_bucket (j : ℕ) : j < 2 ^ bucket j := by
  unfold bucket
  split_ifs with h
  · simp [h]
  · exact Nat.lt_pow_succ_log_self (by norm_num) j

lemma two_pow_bucket_sub_one_le {j : ℕ} (hj : j ≠ 0) : 2 ^ (bucket j - 1) ≤ j := by
  unfold bucket
  rw [if_neg hj, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 hj

lemma bucket_eq_zero {j : ℕ} : bucket j = 0 ↔ j = 0 := by
  unfold bucket; split_ifs with h <;> simp [h]

/-- The paper's final constant: `2 (1 + 2 H_d) K_d`. -/
def greenPowConst (d : ℕ) : ℝ := 2 * (1 + 2 * ptConst d) * bubbleConst d

lemma greenPowConst_pos (d : ℕ) : 0 < greenPowConst d := by
  unfold greenPowConst
  have := ptConst_pos d
  have := bubbleConst_pos d
  positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

variable (G d) in
/-- `G_{I_k}(z,y)`: the part of the path matrix with lengths in the `k`-th dyadic block. -/
def blockG (k : ℕ) (z y : V) : ℝ :=
  ∑ j ∈ (range (Fintype.card V)).filter (fun j => bucket j = k), greenJ G d j z y

lemma blockG_nonneg (k : ℕ) (z y : V) : 0 ≤ blockG G d k z y :=
  sum_nonneg fun _ _ => greenJ_nonneg _ _ _

/-- `G = Σ_k G_{I_k}`, `k ≤ ⌊log₂ n⌋ + 1`. -/
lemma green_eq_sum_blockG (z y : V) :
    green G d z y = ∑ k ∈ range (Nat.log 2 (Fintype.card V) + 2), blockG G d k z y := by
  unfold blockG green
  refine (Finset.sum_fiberwise_of_maps_to (fun j hj => ?_) _).symm
  have := bucket_le (mem_range.1 hj)
  exact mem_range.2 (by omega)

/-- `G_{I_k} ≤ G_{≤ 2^k}`. -/
lemma blockG_le_greenLe (k : ℕ) (z y : V) : blockG G d k z y ≤ greenLe G d (2 ^ k) z y := by
  unfold blockG greenLe greenS
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => greenJ_nonneg _ _ _
  obtain ⟨-, hjk⟩ := mem_filter.1 hj
  have := lt_two_pow_bucket j
  rw [hjk] at this
  exact mem_range.2 (by omega)

/-- `G_{I_k} ≤ 2 H_d / 2^k` (from `G_j ≤ H_d` and `G_{≥r} ≤ H_d/r`). -/
lemma blockG_le_pt (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (k : ℕ) (z y : V) :
    blockG G d k z y ≤ 2 * ptConst d / 2 ^ k := by
  have hH := ptConst_pos d
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- the length-zero block
    have hsub : (range (Fintype.card V)).filter (fun j => bucket j = 0) ⊆ {0} := by
      intro j hj
      exact mem_singleton.2 (bucket_eq_zero.1 (mem_filter.1 hj).2)
    calc blockG G d 0 z y ≤ ∑ j ∈ ({0} : Finset ℕ), greenJ G d j z y :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => greenJ_nonneg _ _ _
      _ = greenJ G d 0 z y := sum_singleton _ _
      _ ≤ ptConst d / ((0 : ℕ) + 1 : ℝ) ^ 2 := greenJ_le hd hdeg 0 z y
      _ ≤ 2 * ptConst d / 2 ^ 0 := by norm_num; linarith
  · have hsub : (range (Fintype.card V)).filter (fun j => bucket j = k) ⊆
        Ico (2 ^ (k - 1)) (Fintype.card V) := by
      intro j hj
      obtain ⟨hjn, hjk⟩ := mem_filter.1 hj
      have hj0 : j ≠ 0 := fun h => by rw [h] at hjk; simp [bucket] at hjk; omega
      have := two_pow_bucket_sub_one_le hj0
      rw [hjk] at this
      exact mem_Ico.2 ⟨this, mem_range.1 hjn⟩
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    calc blockG G d k z y ≤ greenGe G d (2 ^ (k - 1)) z y :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => greenJ_nonneg _ _ _
      _ ≤ ptConst d / ((2 ^ (k - 1) : ℕ) : ℝ) := greenGe_le hd hdeg h1 z y
      _ = 2 * ptConst d / 2 ^ k := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]
          push_cast
          field_simp

/-- `(2H)^{q−1} ≤ 1 + 2H` for `0 ≤ q − 1 ≤ 1`. -/
lemma rpow_le_one_add {a e : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1) : a ^ e ≤ 1 + a := by
  rcases le_total a 1 with h | h
  · have := rpow_le_one ha h he0; linarith
  · have := rpow_le_rpow_of_exponent_le h he1
    rw [rpow_one] at this; linarith

/-- The `k`-th block term: `(2H/2^k)^{q−1} (2^k + 1) ≤ 2 (1 + 2H) A`. -/
lemma block_factor_le {q A : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {n k : ℕ} (hn : n ≠ 0)
    (hk : k ≤ Nat.log 2 n + 1) (hA : (2 * (n : ℝ)) ^ (2 - q) ≤ A) (H : ℝ) (hH : 0 ≤ H) :
    (2 * H / 2 ^ k) ^ (q - 1) * ((2 : ℝ) ^ k + 1) ≤ 2 * (1 + 2 * H) * A := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hkn : (2 : ℝ) ^ k ≤ 2 * n := by
    have h := Nat.pow_log_le_self 2 hn
    have : 2 ^ k ≤ 2 * n := by
      calc 2 ^ k ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by norm_num) hk
        _ = 2 * 2 ^ Nat.log 2 n := by ring
        _ ≤ 2 * n := by omega
    exact_mod_cast this
  have hpow : ((2 : ℝ) ^ k) ^ (2 - q) ≤ A :=
    (rpow_le_rpow h2k.le hkn (by linarith)).trans hA
  have hA0 : 0 ≤ A := (rpow_nonneg h2k.le _).trans hpow
  rw [div_rpow (by positivity) h2k.le]
  have hsplit : ((2 : ℝ) ^ k + 1) / ((2 : ℝ) ^ k) ^ (q - 1) ≤ 2 * ((2 : ℝ) ^ k) ^ (2 - q) := by
    rw [div_le_iff₀ (rpow_pos_of_pos h2k _), mul_assoc, ← rpow_add h2k]
    rw [show 2 - q + (q - 1) = (1 : ℝ) by ring, rpow_one]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hH' := rpow_le_one_add (by positivity : 0 ≤ 2 * H) (by linarith : 0 ≤ q - 1)
    (by linarith : q - 1 ≤ 1)
  calc (2 * H) ^ (q - 1) / ((2 : ℝ) ^ k) ^ (q - 1) * ((2 : ℝ) ^ k + 1)
      = (2 * H) ^ (q - 1) * (((2 : ℝ) ^ k + 1) / ((2 : ℝ) ^ k) ^ (q - 1)) := by ring
    _ ≤ (1 + 2 * H) * (2 * A) := by
        apply mul_le_mul hH' (hsplit.trans (by linarith)) (by positivity) (by positivity)
    _ = 2 * (1 + 2 * H) * A := by ring

/-- **B4.2.15**: `Σ_z G(x,z) G(z,y)^q ≤ greenPowConst d · A · (⌊log₂ n⌋+2)² · ℓ · G(x,y)` for
`1 ≤ q ≤ 2` and `(2n)^{2−q} ≤ A`. -/
theorem green_powq_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : ℝ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ 2) {A : ℝ} (hA : (2 * (Fintype.card V : ℝ)) ^ (2 - q) ≤ A) (x y : V) :
    ∑ z, green G d x z * green G d z y ^ q ≤
      greenPowConst d * A * ((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ) ^ 2 *
        ell (Fintype.card V) * green G d x y := by
  set n := Fintype.card V with hn_def
  have hn : n ≠ 0 := by have : Nonempty V := ⟨x⟩; exact Fintype.card_ne_zero
  set K1 := Nat.log 2 n + 2
  set B := bubbleConst d * ell n
  have hB : 0 ≤ B := mul_nonneg (bubbleConst_pos d).le (ell_pos n).le
  have hH := (ptConst_pos d).le
  have hGxy := green_nonneg (G := G) (d := d) x y
  have hK1 : (1 : ℝ) ≤ K1 := by exact_mod_cast (by omega : 1 ≤ K1)
  have hcardK : ((range K1).card : ℝ) = K1 := by rw [card_range]
  -- the factor per block
  have hfac : ∀ k ∈ range K1, (2 * ptConst d / 2 ^ k) ^ (q - 1) * ((2 : ℝ) ^ k + 1) ≤
      2 * (1 + 2 * ptConst d) * A := fun k hk =>
    block_factor_le hq1 hq2 hn (by have := mem_range.1 hk; omega) hA _ hH
  have hA0 : 0 ≤ A := by
    have h := hfac 0 (mem_range.2 (by omega))
    have : 0 ≤ (2 * ptConst d / 2 ^ 0) ^ (q - 1) * ((2 : ℝ) ^ 0 + 1) := by positivity
    have h2 : 0 ≤ 2 * (1 + 2 * ptConst d) * A := this.trans h
    have : 0 < 2 * (1 + 2 * ptConst d) := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith) this
  -- pointwise convexity and the block tail bound
  have hpt : ∀ z, green G d z y ^ q ≤ (K1 : ℝ) ^ (q - 1) *
      ∑ k ∈ range K1, (2 * ptConst d / 2 ^ k) ^ (q - 1) * blockG G d k z y := by
    intro z
    rw [green_eq_sum_blockG]
    refine (rpow_sum_le_const_mul_sum_rpow_of_nonneg (range K1) hq1
      fun k _ => blockG_nonneg k z y).trans ?_
    rw [hcardK]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
    have hb := blockG_nonneg (G := G) (d := d) k z y
    rw [show q = 1 + (q - 1) by ring, rpow_add' hb (by linarith), rpow_one,
      show 1 + (q - 1) - 1 = q - 1 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow hb (blockG_le_pt hd hdeg k z y) (by linarith)) hb
  calc ∑ z, green G d x z * green G d z y ^ q
      ≤ ∑ z, green G d x z * ((K1 : ℝ) ^ (q - 1) *
          ∑ k ∈ range K1, (2 * ptConst d / 2 ^ k) ^ (q - 1) * blockG G d k z y) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (green_nonneg _ _)
    _ = (K1 : ℝ) ^ (q - 1) * ∑ k ∈ range K1, (2 * ptConst d / 2 ^ k) ^ (q - 1) *
          ∑ z, green G d x z * blockG G d k z y := by
        rw [mul_sum]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring
    _ ≤ (K1 : ℝ) ^ (q - 1) * ∑ k ∈ range K1, (2 * ptConst d / 2 ^ k) ^ (q - 1) *
          (((2 ^ k : ℕ) : ℝ) + 1) * B * green G d x y := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ z, green G d x z * blockG G d k z y
            ≤ ∑ z, green G d x z * greenLe G d (2 ^ k) z y :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (blockG_le_greenLe k z y)
                (green_nonneg _ _)
          _ ≤ _ := by rw [← mul_assoc]; exact conv hd hdeg (2 ^ k) x y
    _ ≤ (K1 : ℝ) ^ (q - 1) * ∑ _k ∈ range K1, 2 * (1 + 2 * ptConst d) * A * B *
          green G d x y := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by positivity)
        have := hfac k hk
        push_cast
        rw [show (2 * ptConst d / 2 ^ k) ^ (q - 1) * ((2 : ℝ) ^ k + 1) * B * green G d x y =
          ((2 * ptConst d / 2 ^ k) ^ (q - 1) * ((2 : ℝ) ^ k + 1)) * (B * green G d x y) by ring,
          show 2 * (1 + 2 * ptConst d) * A * B * green G d x y =
          (2 * (1 + 2 * ptConst d) * A) * (B * green G d x y) by ring]
        exact mul_le_mul_of_nonneg_right this (mul_nonneg hB hGxy)
    _ = (K1 : ℝ) ^ (q - 1) * K1 * (2 * (1 + 2 * ptConst d) * A * B * green G d x y) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (K1 : ℝ) ^ 2 * (2 * (1 + 2 * ptConst d) * A * B * green G d x y) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (K1 : ℝ) ^ (q - 1) * K1 = (K1 : ℝ) ^ q := by
              rw [← rpow_add_one (by positivity : (K1 : ℝ) ≠ 0)]; ring_nf
          _ ≤ (K1 : ℝ) ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hK1 hq2
          _ = (K1 : ℝ) ^ 2 := rpow_two _
    _ = greenPowConst d * A * ((K1 : ℕ) : ℝ) ^ 2 * ell n * green G d x y := by
        unfold greenPowConst; ring

/-- `(2n)^{2−q} ≤ e^c` from `(2 − q) log(2n) ≤ c`. -/
lemma rpow_le_exp_of_mul_log_le {n : ℕ} (hn : n ≠ 0) {e c : ℝ} (h : e * log (2 * n) ≤ c) :
    (2 * (n : ℝ)) ^ e ≤ exp c := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have : (0 : ℝ) < 2 * n := by linarith
  rw [rpow_def_of_pos this, mul_comm]
  exact exp_le_exp.2 h

/-- **B4.2.15 with `A = e^c`**: `(2 − q) log(2n) ≤ c` suffices. -/
theorem green_powq_le_exp (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : ℝ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ 2) {c : ℝ} (hc : (2 - q) * log (2 * (Fintype.card V : ℝ)) ≤ c) (x y : V) :
    ∑ z, green G d x z * green G d z y ^ q ≤
      greenPowConst d * exp c * ((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ) ^ 2 *
        ell (Fintype.card V) * green G d x y := by
  have : Nonempty V := ⟨x⟩
  exact green_powq_le hd hdeg hq1 hq2 (rpow_le_exp_of_mul_log_le Fintype.card_ne_zero hc) x y

/-- The paper's exponent: for `q = 2 − 4/(P_1+2)` and `log(2n) ≤ 2(P_1+2)`,
`(2 − q) log(2n) ≤ 8`. -/
lemma two_sub_q_mul_log_le {P₁ ℓ : ℝ} (hP : 0 < P₁ + 2) (hℓ : ℓ ≤ 2 * (P₁ + 2)) :
    (2 - (2 - 4 / (P₁ + 2))) * ℓ ≤ 8 := by
  rw [show 2 - (2 - 4 / (P₁ + 2)) = 4 / (P₁ + 2) by ring, div_mul_eq_mul_div,
    div_le_iff₀ hP]
  linarith

/-- **B4.2.15 with the paper's exponent** `q = 2/r`, `r = 1 + 2/P₁` (`P₁ ≥ 2`), assuming
`log(2n) ≤ 2(P₁ + 2)`: `Σ_z G(x,z) G(z,y)^q ≤ greenPowConst d · e⁸ · (⌊log₂ n⌋+2)² · ℓ · G(x,y)`. -/
theorem green_powq_le_paper (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P₁ : ℝ}
    (hP : 2 ≤ P₁) (hlog : log (2 * (Fintype.card V : ℝ)) ≤ 2 * (P₁ + 2)) (x y : V) :
    ∑ z, green G d x z * green G d z y ^ (2 / (1 + 2 / P₁)) ≤
      greenPowConst d * exp 8 * ((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ) ^ 2 *
        ell (Fintype.card V) * green G d x y := by
  have hP0 : 0 < P₁ := by linarith
  have hq : 2 / (1 + 2 / P₁) = 2 - 4 / (P₁ + 2) := by field_simp; ring
  have hq1 : 1 ≤ 2 - 4 / (P₁ + 2) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; linarith
  have hq2 : 2 - 4 / (P₁ + 2) ≤ 2 := by
    have : 0 ≤ 4 / (P₁ + 2) := by positivity
    linarith
  rw [hq]
  exact green_powq_le_exp hd hdeg hq1 hq2 (two_sub_q_mul_log_le (by linarith) hlog) x y

end CriticalCounting.Walks.Prop31.Predict
