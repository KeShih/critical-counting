import CriticalCounting.HardCore.Geometry.Defs
import CriticalCounting.HardCore.Walk.L2
import Mathlib.Analysis.Real.Sqrt

/-!
# The deterministic half of (G2) (Appendix C.2)

Paper, Appendix C.2:

> Let `b(D) = Σ_{z∈D} B(z)`. A simple path of length in `[j, 2j)` has at least `cj` cuts with both
> arm lengths in `[j/4, 2j]`. Drop cross-avoidance and use Cauchy–Schwarz to get
> `G_{≥j0}(x, z) ≤ C √(B(x)B(z))`. Thus `‖G_{DD}‖_{2→2} ≤ R = C(log(2n) + b(D)) ≥ 1`, by bounded
> short row/column sums and the long entrywise rank-one bound. The count `V` of live visits to
> `D` from `y` satisfies `E C(V, k) ≤ C G_{yD} G_{DD}^{k−1} 1 ≤ C n R^{k−1}`, by splitting at
> designated visits and forgetting cross-avoidance. Hence `E(1 + 1/(2R))^V ≤ 1 + Cn`; Jensen
> gives `G(y, D) ≤ C R log(2n)`. In particular [...]
> `sup_y G(y, D) ≤ C(log(2n) + b(D)) log(2n)`.  (G2, first part)

## Main results

* `greenIco_le_cut`: **cuts**, `(j/2) G_{[j,2j)}(x, z) ≤ Σ_w G_{[j/4,2j]}(x, w) G_{[j/4,2j]}(w, z)`
  for `j ≥ 4`.
* `greenIco_le_sqrt`: `G_{[j,2j)}(x, z) ≤ (2/j) √(B_j(x) B_j(z))` (Cauchy–Schwarz).
* `greenLong_le`: **`G_{≥j0}(x, z) ≤ 2 √(B(x) B(z))`** for `j0 = 2^{k0} ≥ 4`.
* `l2_opD_le`: **`‖G_{DD}‖_{2→2} ≤ R = j0 (d + 1)/d + 2 b(D)`** (Schur test on the short part,
  rank one on the long part).
* `pow_cnt_eq`, `Fmom_le`: splitting at designated visits, as the exact identity
  `(1 + s)^{V−1} = 1 + s Σ_p (1 + s)^{V_p − 2}` and the recursion
  `F_s(y) ≤ G(y, D) + s Σ_{w∈D} G(y, w) F_s(w)` for `F_s(y) = Σ_{y ⇝ D} d^{−|l|}(1 + s)^{V−1}`.
* `Fmom_bound`: `F_{1/(2R)}(y) ≤ 2 √β √|D|`.
* `greenN_le_explicit`: `G(y, D) ≤ ((d+1)/d)(4R max(0, log(2√β√|D|)) + 1) + 1`.
* `G2_det`: **(G2), deterministic half, paper form**
  `sup_y G(y, D) ≤ C (log(2n) + b(D)) log(2n)` when `j0 ≤ C_j log(2n)` and the (G1) bubble is
  `≤ C_b log(2n)`; `C` explicit in `d, C_j, C_b`.

## Deviations

* The paper's `E binom(V, k) ≤ C G_{yD} G_{DD}^{k−1} 1` (binomial moments, as printed; a
  text extraction shows `E V^k`) is used in its exact form for the binomial
  moments `E C(V − 1, k − 1)` (ordered designated visits), packaged as the exponential moment
  `F_s`; "Jensen" is replaced by Markov's inequality for `(1 + s)^{V−1}` on `{V > K}` and the
  Kraft bound `≤ (d + 1)/d` for each `{V = m}` (prefix-free paths). The run's loose-start factor
  `d/(d + 1)` is absorbed: everything is stated for the raw weights `d^{−|l|}` of `G`.
* `j0 = 2^{k0}` with `k0 ≥ 2` (so that `j/4` is exact); `B` sums dyadic `j ∈ [j0, 2^{n+3})`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Cuts -/

/-- `G_{[a,b]}` as a sum of the `G_j`. -/
lemma greenIcc_eq (a b : ℕ) (x z : V) :
    greenIcc G d a b x z = ∑ j ∈ Icc a b, greenJ G d j x z := rfl

/-- **Cuts.** For `j ≥ 4`, every simple path of length `ℓ ∈ [j, 2j)` has at least `j/2` cut
positions `k` with both arms in `[j/4, 2j]`; dropping cross-avoidance,
`(j/2) G_{[j,2j)}(x, z) ≤ Σ_w G_{[j/4,2j]}(x, w) G_{[j/4,2j]}(w, z)`. -/
theorem greenIco_le_cut {j : ℕ} (hj : 4 ≤ j) (x z : V) :
    (j : ℝ) / 2 * greenS G d (Ico j (2 * j)) x z ≤
      ∑ w, greenIcc G d (j / 4) (2 * j) x w * greenIcc G d (j / 4) (2 * j) w z := by
  set I := Icc (j / 4) (2 * j) with hI
  -- each length `ℓ` has many cuts
  have hcut : ∀ ℓ ∈ Ico j (2 * j), (j : ℝ) / 2 * greenJ G d ℓ x z ≤
      ∑ k ∈ Icc (j / 4) (ℓ - j / 4), ∑ w, greenJ G d k x w * greenJ G d (ℓ - k) w z := by
    intro ℓ hℓ
    rw [mem_Ico] at hℓ
    have hcard : (j : ℝ) / 2 ≤ (Icc (j / 4) (ℓ - j / 4)).card := by
      rw [Nat.card_Icc]
      have h1 : j / 2 ≤ ℓ - j / 4 + 1 - j / 4 := by omega
      have h2 : (j : ℝ) / 2 ≤ ((j / 2 : ℕ) : ℝ) + 1 := by
        have := Nat.lt_div_mul_add (a := j) (b := 2) (by norm_num)
        have h3 : (j : ℝ) < ((j / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast this
        linarith
      have h4 : ((j / 2 : ℕ) : ℝ) + 1 ≤ ((ℓ - j / 4 + 1 - j / 4 : ℕ) : ℝ) := by
        have : j / 2 + 1 ≤ ℓ - j / 4 + 1 - j / 4 := by omega
        exact_mod_cast this
      linarith
    calc (j : ℝ) / 2 * greenJ G d ℓ x z
        ≤ (Icc (j / 4) (ℓ - j / 4)).card * greenJ G d ℓ x z :=
          mul_le_mul_of_nonneg_right hcard (greenJ_nonneg _ _ _)
      _ = ∑ _k ∈ Icc (j / 4) (ℓ - j / 4), greenJ G d ℓ x z := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Icc (j / 4) (ℓ - j / 4), ∑ w, greenJ G d k x w * greenJ G d (ℓ - k) w z := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Icc] at hk
          have := greenJ_add_le (G := G) (d := d) k (ℓ - k) x z
          rwa [show k + (ℓ - k) = ℓ by omega] at this
  calc (j : ℝ) / 2 * greenS G d (Ico j (2 * j)) x z
      = ∑ ℓ ∈ Ico j (2 * j), (j : ℝ) / 2 * greenJ G d ℓ x z := by rw [greenS, mul_sum]
    _ ≤ ∑ ℓ ∈ Ico j (2 * j), ∑ k ∈ Icc (j / 4) (ℓ - j / 4),
          ∑ w, greenJ G d k x w * greenJ G d (ℓ - k) w z := sum_le_sum hcut
    _ = ∑ p ∈ (Ico j (2 * j)).sigma (fun ℓ => Icc (j / 4) (ℓ - j / 4)),
          ∑ w, greenJ G d p.2 x w * greenJ G d (p.1 - p.2) w z :=
        (sum_sigma (Ico j (2 * j)) (fun ℓ => Icc (j / 4) (ℓ - j / 4))
          (fun p => ∑ w, greenJ G d p.2 x w * greenJ G d (p.1 - p.2) w z)).symm
    _ ≤ ∑ q ∈ I ×ˢ I, ∑ w, greenJ G d q.1 x w * greenJ G d q.2 w z := by
        refine sum_le_sum_of_injOn' (fun p => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
        · intro p hp p' hp' h
          simp only [coe_sigma, Set.mem_sigma_iff, coe_Ico, coe_Icc, Set.mem_Ico,
            Set.mem_Icc] at hp hp'
          simp only [Prod.mk.injEq] at h
          have h1 : p.1 = p'.1 := by omega
          exact Sigma.ext h1 (heq_of_eq h.1)
        · intro p hp
          simp only [mem_sigma, mem_Ico, mem_Icc] at hp
          simp only [hI, mem_product, mem_Icc]
          omega
        · intro p _; exact le_rfl
        · intro q _; exact sum_nonneg fun w _ => mul_nonneg (greenJ_nonneg _ _ _)
            (greenJ_nonneg _ _ _)
    _ = ∑ w, greenIcc G d (j / 4) (2 * j) x w * greenIcc G d (j / 4) (2 * j) w z := by
        rw [sum_product]
        simp_rw [greenIcc_eq, sum_mul_sum]
        calc ∑ k ∈ I, ∑ k' ∈ I, ∑ w, greenJ G d k x w * greenJ G d k' w z
            = ∑ k ∈ I, ∑ w, ∑ k' ∈ I, greenJ G d k x w * greenJ G d k' w z :=
              sum_congr rfl fun k _ => sum_comm
          _ = _ := sum_comm

/-- **Cauchy–Schwarz on cuts**: `G_{[j,2j)}(x, z) ≤ (2/j) √(B_j(x)) √(B_j(z))` for `j ≥ 4`. -/
theorem greenIco_le_sqrt {j : ℕ} (hj : 4 ≤ j) (x z : V) :
    greenS G d (Ico j (2 * j)) x z ≤ 2 / j * (√(Bj G d j x) * √(Bj G d j z)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h := greenIco_le_cut (G := G) (d := d) hj x z
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun w => greenIcc G d (j / 4) (2 * j) x w) (fun w => greenIcc G d (j / 4) (2 * j) w z)
  have hsymm : ∑ w, greenIcc G d (j / 4) (2 * j) w z ^ 2 = Bj G d j z := by
    rw [Bj]; exact sum_congr rfl fun w _ => by rw [greenIcc, greenS_symm]
  rw [hsymm] at hcs
  have h2 := h.trans hcs
  rw [show (∑ w, greenIcc G d (j / 4) (2 * j) x w ^ 2) = Bj G d j x from rfl] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hj0]
  nlinarith [greenS_nonneg (G := G) (d := d) (Ico j (2 * j)) x z]

lemma Bj_nonneg (j : ℕ) (x : V) : 0 ≤ Bj G d j x := sum_nonneg fun _ _ => sq_nonneg _

lemma Bsc_nonneg (k0 : ℕ) (x : V) : 0 ≤ Bsc G d k0 x :=
  sum_nonneg fun _ _ => div_nonneg (Bj_nonneg _ _) (by positivity)

lemma bD_nonneg (k0 : ℕ) (D : Finset V) : 0 ≤ bD G d k0 D :=
  sum_nonneg fun _ _ => Bsc_nonneg _ _

/-- The dyadic blocks `[2^k, 2^{k+1})`, `k0 ≤ k < n + 3`, cover the lengths `[2^{k0}, n)`. -/
lemma Ico_subset_dyadic (k0 n : ℕ) :
    Ico (2 ^ k0) n ⊆ (Ico k0 (n + 3)).biUnion (fun k => Ico (2 ^ k) (2 * 2 ^ k)) := by
  intro ℓ hℓ
  rw [mem_Ico] at hℓ
  rw [mem_biUnion]
  have hℓ0 : ℓ ≠ 0 := by have := Nat.one_le_two_pow (n := k0); omega
  refine ⟨Nat.log 2 ℓ, mem_Ico.2 ⟨Nat.le_log_of_pow_le (by norm_num) hℓ.1, ?_⟩, mem_Ico.2
    ⟨Nat.pow_log_le_self 2 hℓ0, ?_⟩⟩
  · have := Nat.log_lt_self 2 hℓ0; omega
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ
    rw [pow_succ] at this; omega

lemma dyadic_disjoint (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun k => Ico (2 ^ k) (2 * 2 ^ k)) := by
  intro k _ k' _ hkk'
  rw [Function.onFun, disjoint_left]
  intro ℓ h1 h2
  rw [mem_Ico] at h1 h2
  exact hkk' (dyadic_unique ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩)

/-- **Long range, rank one**: `G_{≥j0}(x, z) ≤ 2 √(B(x)) √(B(z))` for `j0 = 2^{k0}`,
`k0 ≥ 2`. -/
theorem greenLong_le {k0 : ℕ} (hk0 : 2 ≤ k0) (x z : V) :
    greenS G d (Ico (2 ^ k0) (Fintype.card V)) x z ≤
      2 * (√(Bsc G d k0 x) * √(Bsc G d k0 z)) := by
  set K := Ico k0 (Fintype.card V + 3)
  calc greenS G d (Ico (2 ^ k0) (Fintype.card V)) x z
      ≤ greenS G d (K.biUnion (fun k => Ico (2 ^ k) (2 * 2 ^ k))) x z :=
        greenS_mono (Ico_subset_dyadic k0 _) x z
    _ = ∑ k ∈ K, greenS G d (Ico (2 ^ k) (2 * 2 ^ k)) x z := by
        rw [greenS, sum_biUnion (dyadic_disjoint K)]; rfl
    _ ≤ ∑ k ∈ K, 2 / (2 ^ k : ℕ) * (√(Bj G d (2 ^ k) x) * √(Bj G d (2 ^ k) z)) := by
        refine sum_le_sum fun k hk => ?_
        have h4 : 4 ≤ 2 ^ k := by
          rw [mem_Ico] at hk
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact greenIco_le_sqrt h4 x z
    _ = 2 * ∑ k ∈ K, √(Bj G d (2 ^ k) x / 2 ^ k) * √(Bj G d (2 ^ k) z / 2 ^ k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hp : (0 : ℝ) < 2 ^ k := by positivity
        rw [Real.sqrt_div' _ hp.le, Real.sqrt_div' _ hp.le, div_mul_div_comm,
          Real.mul_self_sqrt hp.le]
        push_cast; ring
    _ ≤ 2 * (√(Bsc G d k0 x) * √(Bsc G d k0 z)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.sum_sqrt_mul_sqrt_le K (fun k => div_nonneg (Bj_nonneg _ _) (by positivity))
          (fun k => div_nonneg (Bj_nonneg _ _) (by positivity))

/-! ### The operator bound `‖G_{DD}‖_{2→2} ≤ R` -/

/-- **Schur test.** A nonnegative kernel with row and column sums `≤ S` has `ℓ²` operator norm
`≤ S`. -/
theorem l2_schur {A : V → V → ℝ} (hA : ∀ x z, 0 ≤ A x z) {S : ℝ} (hS : 0 ≤ S)
    (hrow : ∀ x, ∑ z, A x z ≤ S) (hcol : ∀ z, ∑ x, A x z ≤ S) (v : V → ℝ) :
    l2 (fun x => ∑ z, A x z * v z) ≤ S * l2 v := by
  have hpt : ∀ x, (∑ z, A x z * v z) ^ 2 ≤ S * ∑ z, A x z * v z ^ 2 := by
    intro x
    have := sum_mul_sq_le_sq_mul_sq univ (fun z => √(A x z)) (fun z => √(A x z) * v z)
    have e1 : ∀ z, √(A x z) * (√(A x z) * v z) = A x z * v z := fun z => by
      rw [← mul_assoc, Real.mul_self_sqrt (hA x z)]
    have e2 : ∀ z, √(A x z) ^ 2 = A x z := fun z => Real.sq_sqrt (hA x z)
    have e3 : ∀ z, (√(A x z) * v z) ^ 2 = A x z * v z ^ 2 := fun z => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hrow x)
      (sum_nonneg fun z _ => mul_nonneg (hA x z) (sq_nonneg _)))
  have hsum : ∑ x, (∑ z, A x z * v z) ^ 2 ≤ S ^ 2 * ∑ z, v z ^ 2 := by
    calc ∑ x, (∑ z, A x z * v z) ^ 2 ≤ ∑ x, S * ∑ z, A x z * v z ^ 2 := sum_le_sum fun x _ => hpt x
      _ = S * ∑ z, v z ^ 2 * ∑ x, A x z := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ S * ∑ z, v z ^ 2 * S := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hS
          exact mul_le_mul_of_nonneg_left (hcol z) (sq_nonneg _)
      _ = S ^ 2 * ∑ z, v z ^ 2 := by rw [← sum_mul]; ring
  rw [l2, l2, ← Real.sqrt_sq hS, ← Real.sqrt_mul (sq_nonneg S)]
  exact Real.sqrt_le_sqrt hsum

/-- Short rows: `Σ_z G_{<j0}(x, z) ≤ j0 (d + 1)/d`. -/
lemma sum_greenShort_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j0 : ℕ) (x : V) :
    ∑ z, greenS G d (range j0) x z ≤ j0 * (((d : ℝ) + 1) / d) := by
  unfold greenS
  rw [sum_comm]
  calc ∑ j ∈ range j0, ∑ z, greenJ G d j x z ≤ ∑ _j ∈ range j0, ((d : ℝ) + 1) / d :=
        sum_le_sum fun j _ => sum_greenJ_le hd hdeg j x
    _ = j0 * (((d : ℝ) + 1) / d) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- `G ≤ G_{<j0} + G_{≥j0}`. -/
lemma green_le_short_long (j0 : ℕ) (x z : V) :
    green G d x z ≤ greenS G d (range j0) x z +
      greenS G d (Ico j0 (Fintype.card V)) x z := by
  rw [green_eq_greenS, greenS, greenS, greenS, ← sum_union]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => greenJ_nonneg _ _ _
    intro j hj
    rw [mem_range] at hj
    rw [mem_union, mem_range, mem_Ico]
    omega
  · rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega

/-- The restriction of `G` to `D × D`, applied to `v`. -/
def opD (D : Finset V) (v : V → ℝ) : V → ℝ := fun x => if x ∈ D then ∑ z, green G d x z * v z
  else 0

/-- **`‖G_{DD}‖_{2→2} ≤ R`**, `R = j0 (d + 1)/d + 2 b(D)` with `j0 = 2^{k0}`, `k0 ≥ 2`: bounded
short row/column sums (Schur) and the long entrywise rank-one bound. Stated for `v ≥ 0`
supported in `D`. -/
theorem l2_opD_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {k0 : ℕ} (hk0 : 2 ≤ k0)
    (D : Finset V) {v : V → ℝ} (hv0 : ∀ z, 0 ≤ v z) (hvD : ∀ z, z ∉ D → v z = 0) :
    l2 (opD (G := G) (d := d) D v) ≤
      ((2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D) * l2 v := by
  set S : ℝ := (2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) with hSdef
  have hS0 : 0 ≤ S := by positivity
  set A : V → V → ℝ := fun x z => greenS G d (range (2 ^ k0)) x z
  set Lv : V → ℝ := fun x => if x ∈ D then
    ∑ z, greenS G d (Ico (2 ^ k0) (Fintype.card V)) x z * v z else 0
  -- the short part
  have hshort : l2 (fun x => ∑ z, A x z * v z) ≤ S * l2 v := by
    refine l2_schur (fun x z => greenS_nonneg _ _ _) hS0 (fun x => ?_) (fun z => ?_) v
    · exact sum_greenShort_le hd hdeg _ x
    · show ∑ x, greenS G d (range (2 ^ k0)) x z ≤ S
      simp_rw [greenS_symm (G := G) (d := d) (range (2 ^ k0)) _ z]
      exact sum_greenShort_le hd hdeg _ z
  -- the long part
  have hK : ∑ z, √(Bsc G d k0 z) * v z ≤ √(bD G d k0 D) * l2 v := by
    have h1 : ∑ z, √(Bsc G d k0 z) * v z = ∑ z ∈ D, √(Bsc G d k0 z) * v z := by
      refine (sum_subset (subset_univ D) fun z _ hz => ?_).symm
      rw [hvD z hz, mul_zero]
    rw [h1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt D _ _).trans ?_
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [bD]
      exact Real.sqrt_le_sqrt (le_of_eq (sum_congr rfl fun z _ =>
        Real.sq_sqrt (Bsc_nonneg _ _)))
    · exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ D)
        fun _ _ _ => sq_nonneg _)
  have hlong : l2 Lv ≤ 2 * bD G d k0 D * l2 v := by
    have hpt : ∀ x, 0 ≤ Lv x := fun x => by
      simp only [Lv]; split_ifs
      · exact sum_nonneg fun z _ => mul_nonneg (greenS_nonneg _ _ _) (hv0 z)
      · exact le_rfl
    have hle : ∀ x, Lv x ≤ (fun x => if x ∈ D then
        2 * √(Bsc G d k0 x) * (√(bD G d k0 D) * l2 v) else 0) x := by
      intro x
      simp only [Lv]
      split_ifs
      · calc ∑ z, greenS G d (Ico (2 ^ k0) (Fintype.card V)) x z * v z
            ≤ ∑ z, 2 * (√(Bsc G d k0 x) * √(Bsc G d k0 z)) * v z :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (greenLong_le hk0 x z) (hv0 z)
          _ = 2 * √(Bsc G d k0 x) * ∑ z, √(Bsc G d k0 z) * v z := by
              rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
          _ ≤ 2 * √(Bsc G d k0 x) * (√(bD G d k0 D) * l2 v) :=
              mul_le_mul_of_nonneg_left hK (by positivity)
      · exact le_rfl
    refine (l2_mono hpt hle).trans (le_of_eq ?_)
    rw [l2]
    have : ∑ x, (if x ∈ D then 2 * √(Bsc G d k0 x) * (√(bD G d k0 D) * l2 v) else 0) ^ 2 =
        (2 * √(bD G d k0 D) * l2 v) ^ 2 * bD G d k0 D := by
      rw [bD, mul_sum, ← sum_subset (subset_univ D)]
      · refine sum_congr rfl fun x hx => ?_
        rw [if_pos hx, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Bsc_nonneg _ _)]
        ring
      · intro x _ hx; rw [if_neg hx]; ring
    have hb := bD_nonneg (G := G) (d := d) k0 D
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (l2_nonneg _))]
    have h2 := Real.mul_self_sqrt hb
    calc 2 * √(bD G d k0 D) * l2 v * √(bD G d k0 D)
        = 2 * (√(bD G d k0 D) * √(bD G d k0 D)) * l2 v := by ring
      _ = 2 * bD G d k0 D * l2 v := by rw [h2]
  -- combine
  have hpt0 : ∀ x, 0 ≤ opD (G := G) (d := d) D v x := fun x => by
    simp only [opD]; split_ifs
    · exact sum_nonneg fun z _ => mul_nonneg (green_nonneg _ _) (hv0 z)
    · exact le_rfl
  have hle : ∀ x, opD (G := G) (d := d) D v x ≤
      ((fun x => ∑ z, A x z * v z) + Lv) x := by
    intro x
    simp only [opD, Pi.add_apply, Lv, A]
    split_ifs
    · rw [← sum_add_distrib]
      exact sum_le_sum fun z _ => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (green_le_short_long _ x z) (hv0 z)
    · simp only [add_zero]
      exact sum_nonneg fun z _ => mul_nonneg (greenS_nonneg _ _ _) (hv0 z)
  calc l2 (opD (G := G) (d := d) D v) ≤ l2 ((fun x => ∑ z, A x z * v z) + Lv) := l2_mono hpt0 hle
    _ ≤ l2 (fun x => ∑ z, A x z * v z) + l2 Lv := l2_add_le _ _
    _ ≤ S * l2 v + 2 * bD G d k0 D * l2 v := add_le_add hshort hlong
    _ = (S + 2 * bD G d k0 D) * l2 v := by ring

/-! ### Exponential moments of the number of visits -/

/-- The number of sites of `D` on a path. -/
def cnt (D : Finset V) (l : List V) : ℕ := l.countP (fun v => decide (v ∈ D))

/-- The current end of the path lies in `D`. -/
def HeadIn (D : Finset V) (l : List V) : Prop := ∀ h ∈ l.head?, h ∈ D

instance (D : Finset V) : DecidablePred (HeadIn D) := fun l => by
  unfold HeadIn
  cases l.head? with
  | none => exact isTrue (by simp)
  | some y => exact decidable_of_iff (y ∈ D) (by simp)

/-- The `p`-th site of `l` lies in `D`. -/
def AtIn (D : Finset V) (l : List V) (p : ℕ) : Prop := ∀ h ∈ l[p]?, h ∈ D

instance (D : Finset V) (l : List V) : DecidablePred (AtIn D l) := fun p => by
  unfold AtIn
  cases l[p]? with
  | none => exact isTrue (by simp)
  | some y => exact decidable_of_iff (y ∈ D) (by simp)

lemma cnt_append_singleton (D : Finset V) (l : List V) (a : V) :
    cnt D (l ++ [a]) = cnt D l + if a ∈ D then 1 else 0 := by
  simp [cnt, List.countP_append]

lemma one_le_cnt {D : Finset V} {l : List V} (hne : l ≠ []) (hD : HeadIn D l) : 1 ≤ cnt D l := by
  obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have : v ∈ D := hD v (by simp)
  simp [cnt, this]

/-- **Splitting at designated visits** (the identity behind `E(1 + s)^V`): for a path whose end
lies in `D`, `(1 + s)^{V − 1} = 1 + s Σ_p (1 + s)^{V_p − 2}`, the sum over the earlier sites
`p` of `D` on the path, `V_p` the number of `D`-sites from `p` to the end. -/
theorem pow_cnt_eq (D : Finset V) (s : ℝ) (l : List V) (hne : l ≠ []) (hD : HeadIn D l) :
    (1 + s) ^ (cnt D l - 1) = 1 + s * ∑ p ∈ range l.length,
      (if 0 < p ∧ AtIn D l p then (1 + s) ^ (cnt D (l.take (p + 1)) - 2) else 0) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l a ih =>
    rcases eq_or_ne l [] with rfl | hl
    · have ha : a ∈ D := hD a (by simp)
      simp [cnt, ha]
    have hDl : HeadIn D l := by
      intro h hh
      apply hD h
      rw [List.head?_append]
      obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil hl
      simpa using hh
    have hc1 := one_le_cnt hl hDl
    have ih' := ih hl hDl
    rw [List.length_append, List.length_singleton, sum_range_succ]
    have hterms : ∑ p ∈ range l.length, (if 0 < p ∧ AtIn D (l ++ [a]) p then
        (1 + s) ^ (cnt D ((l ++ [a]).take (p + 1)) - 2) else 0) =
        ∑ p ∈ range l.length, (if 0 < p ∧ AtIn D l p then
          (1 + s) ^ (cnt D (l.take (p + 1)) - 2) else 0) := by
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      have h1 : AtIn D (l ++ [a]) p ↔ AtIn D l p := by
        unfold AtIn; rw [List.getElem?_append_left hp]
      have h2 : (l ++ [a]).take (p + 1) = l.take (p + 1) :=
        List.take_append_of_le_length (by omega)
      rw [h2]
      exact if_congr (and_congr_right fun _ => h1) rfl rfl
    have hlast : AtIn D (l ++ [a]) l.length ↔ a ∈ D := by
      unfold AtIn; simp
    have htake : (l ++ [a]).take (l.length + 1) = l ++ [a] := by
      rw [List.take_of_length_le]; simp
    rw [hterms, htake, cnt_append_singleton]
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
    by_cases ha : a ∈ D
    · have hA : 0 < l.length ∧ AtIn D (l ++ [a]) l.length := ⟨hpos, hlast.2 ha⟩
      simp only [ha, if_true, hA, and_self]
      rw [show cnt D l + 1 - 1 = (cnt D l - 1) + 1 by omega,
        show cnt D l + 1 - 2 = cnt D l - 1 by omega, pow_succ, ih']
      ring
    · have hA : ¬ (0 < l.length ∧ AtIn D (l ++ [a]) l.length) := fun h => ha (hlast.1 h.2)
      simp only [ha, if_false, hA, add_zero]
      exact ih'

variable (G d) in
/-- The exponential moment `F_s(y) = Σ_{paths y ⇝ D} d^{−|l|} (1 + s)^{V − 1}` (the paper's
`E(1 + s)^V` up to the loose-start factor). -/
def Fmom (s : ℝ) (D : Finset V) (y : V) : ℝ :=
  ∑ l ∈ SP G, if l.getLast? = some y ∧ HeadIn D l then wt d l * (1 + s) ^ (cnt D l - 1) else 0

lemma greenN_eq_sum_SP (y : V) (D : Finset V) :
    greenN G d y D = ∑ l ∈ SP G, if l.getLast? = some y ∧ HeadIn D l then wt d l else 0 := by
  rw [greenN]
  simp_rw [green_eq_sum_SP]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hl)
  have hH : HeadIn D (v :: l') ↔ v ∈ D := by simp [HeadIn]
  by_cases hv : v ∈ D
  · rw [sum_eq_single v]
    · simp only [List.head?_cons]
      exact if_congr (by rw [hH]; tauto) rfl rfl
    · intro b _ hb; rw [if_neg]; simp only [List.head?_cons, Option.some.injEq]
      exact fun h => hb h.2.symm
    · intro h; exact absurd hv h
  · rw [sum_eq_zero, if_neg]
    · rw [hH]; tauto
    · intro b hb; rw [if_neg]; simp only [List.head?_cons, Option.some.injEq]
      rintro ⟨-, rfl⟩; exact hv hb

/-- **The moment recursion** (splitting at the first designated visit):
`F_s(y) ≤ G(y, D) + s Σ_{w∈D} G(y, w) F_s(w)` for `s ≥ 0`. -/
theorem Fmom_le (s : ℝ) (hs : 0 ≤ s) (D : Finset V) (y : V) :
    Fmom G d s D y ≤ greenN G d y D + s * ∑ w ∈ D, green G d y w * Fmom G d s D w := by
  have hs1 : (1 : ℝ) ≤ 1 + s := by linarith
  set c : List V → Prop := fun l => l.getLast? = some y ∧ HeadIn D l
  -- expand with the identity
  have hexp : Fmom G d s D y = greenN G d y D + s * ∑ l ∈ SP G, if c l then wt d l *
      ∑ p ∈ range l.length, (if 0 < p ∧ AtIn D l p then
        (1 + s) ^ (cnt D (l.take (p + 1)) - 2) else 0) else 0 := by
    rw [Fmom, greenN_eq_sum_SP, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    by_cases h : c l
    · rw [if_pos h, if_pos h, if_pos h, pow_cnt_eq D s l (ne_nil_of_mem_SP hl) h.2]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  rw [hexp]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hs) _
  -- as a sum over cut pairs `(l, p)`
  have hpairs : ∑ l ∈ SP G, (if c l then wt d l *
      ∑ p ∈ range l.length, (if 0 < p ∧ AtIn D l p then
        (1 + s) ^ (cnt D (l.take (p + 1)) - 2) else 0) else 0) =
      ∑ lp ∈ (SP G ×ˢ range (Fintype.card V)).filter
        (fun lp => c lp.1 ∧ lp.2 < lp.1.length ∧ 0 < lp.2 ∧ AtIn D lp.1 lp.2),
        wt d lp.1 * (1 + s) ^ (cnt D (lp.1.take (lp.2 + 1)) - 2) := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun l hl => ?_
    have hlen : l.length ≤ Fintype.card V := (mem_SP.1 hl).2.1.length_le_card
    by_cases h : c l
    · rw [if_pos h, mul_sum, ← sum_subset (range_subset_range.2 hlen)]
      · refine sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp
        by_cases hq : 0 < p ∧ AtIn D l p
        · rw [if_pos hq, if_pos ⟨h, hp, hq⟩]
        · rw [if_neg hq, if_neg (fun h' => hq h'.2.2), mul_zero]
      · intro p _ hp
        rw [mem_range, not_lt] at hp
        rw [if_neg (fun h' => by have := h'.2.1; dsimp only at this; omega)]
    · rw [if_neg h]
      exact (sum_eq_zero fun p _ => if_neg fun h' => h h'.1).symm
  rw [hpairs]
  -- the target: triples `(w, y ⇝ w, w ⇝ D)`
  have htarget : ∑ w ∈ D, green G d y w * Fmom G d s D w =
      ∑ e ∈ D ×ˢ (SP G ×ˢ SP G), if e.2.1.getLast? = some y ∧ e.2.1.head? = some e.1 ∧
        e.2.2.getLast? = some e.1 ∧ HeadIn D e.2.2 then
        wt d e.2.1 * (wt d e.2.2 * (1 + s) ^ (cnt D e.2.2 - 1)) else 0 := by
    rw [sum_product]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_product, green_eq_sum_SP, Fmom, sum_mul_sum]
    refine sum_congr rfl fun l1 _ => sum_congr rfl fun l2 _ => ?_
    rw [ite_zero_mul_ite_zero]
    exact if_congr (by tauto) rfl rfl
  rw [htarget, ← sum_filter]
  refine sum_le_sum_of_injOn' (fun lp => (lp.1.getD lp.2 y, lp.1.drop lp.2, lp.1.take (lp.2 + 1)))
    ?_ ?_ ?_ ?_
  · intro lp hlp lp' hlp' heq
    rw [coe_filter] at hlp hlp'
    simp only [Set.mem_ofPred_eq, mem_product, mem_range] at hlp hlp'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, h1, h2⟩ := heq
    have hp : lp.2 = lp'.2 := by
      have := congrArg List.length h2
      simp only [List.length_take] at this
      omega
    have e1 := (split_spec (d := d) hlp.1.1 hlp.2.2.1).2.2.2.2.2.2.2.2.2
    have e2 := (split_spec (d := d) hlp'.1.1 hlp'.2.2.1).2.2.2.2.2.2.2.2.2
    refine Prod.ext ?_ hp
    rw [← e1, ← e2, h1, h2, hp]
  · intro lp hlp
    simp only [mem_filter, mem_product, mem_range] at hlp
    obtain ⟨⟨hSP, -⟩, ⟨hlast, hhead⟩, hp, hp0, hat⟩ := hlp
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -⟩ := split_spec (d := d) hSP hp
    have hget : lp.1[lp.2]? = some (lp.1.getD lp.2 y) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
    rw [mem_filter, mem_product, mem_product]
    refine ⟨⟨?_, h1, h2⟩, h3.trans hlast, h4.trans hget, h5.trans hget, ?_⟩
    · have := hat (lp.1.getD lp.2 y) hget; exact this
    · intro h hh; rw [h6] at hh; exact hhead h hh
  · intro lp hlp
    simp only [mem_filter, mem_product, mem_range] at hlp
    obtain ⟨⟨hSP, -⟩, -, hp, hp0, -⟩ := hlp
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := split_spec (d := d) hSP hp
    rw [h9, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _))
      (wt_nonneg _ _)
    exact pow_le_pow_right₀ hs1 (by dsimp only; omega)
  · intro e _
    exact mul_nonneg (wt_nonneg _ _) (mul_nonneg (wt_nonneg _ _) (by positivity))

lemma Fmom_nonneg (s : ℝ) (hs : 0 ≤ s) (D : Finset V) (y : V) : 0 ≤ Fmom G d s D y :=
  sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (wt_nonneg _ _) (pow_nonneg (by linarith) _)
    · exact le_rfl

lemma l2_indicator (D : Finset V) : l2 (fun z : V => if z ∈ D then (1 : ℝ) else 0) = √(D.card) := by
  rw [l2]
  congr 1
  rw [← sum_subset (subset_univ D)]
  · rw [sum_congr rfl fun z hz => by rw [if_pos hz], sum_const, nsmul_eq_mul]; simp
  · intro z _ hz; rw [if_neg hz]; ring

/-- The `D`-restricted row of `G` has `ℓ²` norm at most `√β`. -/
lemma l2_row_le {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (D : Finset V) (y : V) :
    l2 (fun w => if w ∈ D then green G d y w else 0) ≤ √β := by
  rw [l2]
  refine Real.sqrt_le_sqrt ((sum_le_sum fun w _ => ?_).trans (hβ y))
  split_ifs
  · exact le_rfl
  · rw [sq, zero_mul]; exact sq_nonneg _

/-- **The exponential moment bound**: with `R = j0 (d + 1)/d + 2 b(D)` and `s = 1/(2R)`,
`F_s(y) ≤ 2 √β √|D|` (`β` a bound on the row bubbles). -/
theorem Fmom_bound (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {k0 : ℕ} (hk0 : 2 ≤ k0)
    {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (D : Finset V) (y : V) :
    Fmom G d (1 / (2 * ((2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D))) D y ≤
      2 * √β * √(D.card) := by
  set R : ℝ := (2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D with hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : 0 < R := by
    have := bD_nonneg (G := G) (d := d) k0 D
    have : (0 : ℝ) < (2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) := by positivity
    linarith
  set s : ℝ := 1 / (2 * R) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsR : s * R = 1 / 2 := by rw [hsdef]; field_simp
  set v : V → ℝ := fun z => if z ∈ D then Fmom G d s D z else 0 with hv
  set one : V → ℝ := fun z => if z ∈ D then 1 else 0 with hone
  have hv0 : ∀ z, 0 ≤ v z := fun z => by
    simp only [hv]; split_ifs
    · exact Fmom_nonneg s hs0 D z
    · exact le_rfl
  have hvD : ∀ z, z ∉ D → v z = 0 := fun z hz => by simp only [hv]; rw [if_neg hz]
  have hone0 : ∀ z, 0 ≤ one z := fun z => by simp only [hone]; split_ifs <;> norm_num
  have honeD : ∀ z, z ∉ D → one z = 0 := fun z hz => by simp only [hone]; rw [if_neg hz]
  have hop := l2_opD_le (G := G) (d := d) hd hdeg hk0 D hv0 hvD
  have hop1 := l2_opD_le (G := G) (d := d) hd hdeg hk0 D hone0 honeD
  rw [← hR] at hop hop1
  -- `G_{yD}` paired with a vector supported in `D`
  have hpair : ∀ u : V → ℝ, (∀ z, z ∉ D → u z = 0) →
      ∑ w, green G d y w * u w ≤ √β * l2 u := by
    intro u hu
    calc ∑ w, green G d y w * u w = ∑ w, (if w ∈ D then green G d y w else 0) * u w :=
          sum_congr rfl fun w _ => by by_cases h : w ∈ D <;> simp [h, hu]
      _ ≤ l2 (fun w => if w ∈ D then green G d y w else 0) * l2 u := sum_mul_le_l2_mul_l2 _ _
      _ ≤ √β * l2 u := mul_le_mul_of_nonneg_right (l2_row_le hβ D y) (l2_nonneg _)
  -- the vector inequality `v ≤ g + s G_{DD} v`
  have e1 : ∀ z, ∑ w, green G d z w * one w = greenN G d z D := fun z => by
    rw [greenN, ← sum_subset (subset_univ D)]
    · exact sum_congr rfl fun w hw => by simp only [hone]; rw [if_pos hw, mul_one]
    · intro w _ hw; simp only [hone]; rw [if_neg hw, mul_zero]
  have e2 : ∀ z, ∑ w, green G d z w * v w = ∑ w ∈ D, green G d z w * Fmom G d s D w :=
    fun z => by
    rw [← sum_subset (subset_univ D)]
    · exact sum_congr rfl fun w hw => by simp only [hv]; rw [if_pos hw]
    · intro w _ hw; simp only [hv]; rw [if_neg hw, mul_zero]
  have hvle : ∀ z, v z ≤ (opD (G := G) (d := d) D one + s • opD (G := G) (d := d) D v) z := by
    intro z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, opD]
    by_cases hz : z ∈ D
    · rw [if_pos hz, if_pos hz, e1, e2]
      have : v z = Fmom G d s D z := by simp only [hv]; rw [if_pos hz]
      rw [this]
      exact Fmom_le (G := G) (d := d) s hs0 D z
    · rw [if_neg hz, if_neg hz, hvD z hz]; simp
  have hl2v : l2 v ≤ 2 * (R * √(D.card)) := by
    have h1 : l2 v ≤ l2 (opD (G := G) (d := d) D one + s • opD (G := G) (d := d) D v) :=
      l2_mono hv0 hvle
    have h2 := l2_add_le (opD (G := G) (d := d) D one) (s • opD (G := G) (d := d) D v)
    rw [l2_smul, abs_of_nonneg hs0] at h2
    rw [l2_indicator] at hop1
    have h3 : s * l2 (opD (G := G) (d := d) D v) ≤ s * (R * l2 v) :=
      mul_le_mul_of_nonneg_left hop hs0
    have h4 : s * (R * l2 v) = l2 v / 2 := by rw [← mul_assoc, hsR]; ring
    linarith
  -- conclude at `y`
  have hFy := Fmom_le (G := G) (d := d) s hs0 D y
  have hG : greenN G d y D ≤ √β * √(D.card) := by
    have := hpair one honeD
    rw [l2_indicator] at this
    refine le_trans (le_of_eq ?_) this
    rw [greenN, ← sum_subset (subset_univ D)]
    · exact sum_congr rfl fun w hw => by simp only [hone]; rw [if_pos hw, mul_one]
    · intro w _ hw; simp only [hone]; rw [if_neg hw, mul_zero]
  have hS : ∑ w ∈ D, green G d y w * Fmom G d s D w ≤ √β * (2 * (R * √(D.card))) := by
    have := hpair v hvD
    calc ∑ w ∈ D, green G d y w * Fmom G d s D w = ∑ w, green G d y w * v w := by
          rw [← sum_subset (subset_univ D)]
          · exact sum_congr rfl fun w hw => by simp only [hv]; rw [if_pos hw]
          · intro w _ hw; simp only [hv]; rw [if_neg hw, mul_zero]
      _ ≤ √β * l2 v := this
      _ ≤ √β * (2 * (R * √(D.card))) := mul_le_mul_of_nonneg_left hl2v (Real.sqrt_nonneg _)
  calc Fmom G d s D y ≤ greenN G d y D + s * ∑ w ∈ D, green G d y w * Fmom G d s D w := hFy
    _ ≤ √β * √(D.card) + s * (√β * (2 * (R * √(D.card)))) :=
        add_le_add hG (mul_le_mul_of_nonneg_left hS hs0)
    _ = √β * √(D.card) + (s * R) * (2 * √β * √(D.card)) := by ring
    _ = 2 * √β * √(D.card) := by rw [hsR]; ring

/-- Paths ending at their `m`-th site of `D` form a prefix-free family: Kraft gives total
weight `≤ (d + 1)/d` (the paper's probability of at least `m` visits). -/
lemma sum_cnt_eq_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (D : Finset V) (y : V)
    (m : ℕ) : ∑ l ∈ (SP G).filter (fun l => (l.getLast? = some y ∧ HeadIn D l) ∧ cnt D l = m),
      wt d l ≤ ((d : ℝ) + 1) / d := by
  refine sum_wt_le_of_prefixFree hd hdeg y _ (fun l hl => ?_) fun l hl l' hl' hs => ?_
  · rw [mem_filter] at hl; exact ⟨hl.1, hl.2.1.1⟩
  · rw [mem_filter] at hl hl'
    obtain ⟨t, rfl⟩ := hs
    cases t with
    | nil => rfl
    | cons a t =>
      exfalso
      have ha : a ∈ D := hl'.2.1.2 a (by simp)
      have h1 := hl'.2.2
      have h2 := hl.2.2
      simp only [cnt, List.cons_append, List.countP_cons, List.countP_append, ha,
        decide_true, if_true] at h1 h2
      omega

/-- **(G2), deterministic half, explicit form.** For `j0 = 2^{k0}`, `k0 ≥ 2`, row bubbles
`≤ β` and `R = j0 (d + 1)/d + 2 b(D)`:
`G(y, D) ≤ ((d + 1)/d) (4R max(0, log(2 √β √|D|)) + 1) + 1`. -/
theorem greenN_le_explicit (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {k0 : ℕ}
    (hk0 : 2 ≤ k0) {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (D : Finset V) (y : V) :
    greenN G d y D ≤ ((d : ℝ) + 1) / d *
      (4 * ((2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D) *
        max 0 (log (2 * √β * √(D.card))) + 1) + 1 := by
  set R : ℝ := (2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D with hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR4 : 4 ≤ R := by
    have hb := bD_nonneg (G := G) (d := d) k0 D
    have h1 : (4 : ℝ) ≤ (2 ^ k0 : ℕ) := by
      have : 4 ≤ 2 ^ k0 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k0 := Nat.pow_le_pow_right (by norm_num) hk0
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
    nlinarith
  set s : ℝ := 1 / (2 * R) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one (by positivity)]; linarith
  set Q : ℝ := 2 * √β * √(D.card) with hQ
  have hF := Fmom_bound (G := G) (d := d) hd hdeg hk0 hβ D y
  rw [← hR] at hF
  have hQ0 : 0 ≤ Q := by positivity
  -- for every `K`: `G(y, D) ≤ K (d + 1)/d + F/(1 + s)^K`
  have hK : ∀ K : ℕ, greenN G d y D ≤ K * (((d : ℝ) + 1) / d) + Q / (1 + s) ^ K := by
    intro K
    have hpos : (0 : ℝ) < (1 + s) ^ K := by positivity
    rw [greenN_eq_sum_SP, ← sum_filter,
      ← sum_filter_add_sum_filter_not _ (fun l => cnt D l ≤ K)]
    refine add_le_add ?_ ?_
    · -- at most `K` visits: Kraft for each count
      calc ∑ l ∈ ((SP G).filter (fun l => l.getLast? = some y ∧ HeadIn D l)).filter
            (fun l => cnt D l ≤ K), wt d l
          ≤ ∑ m ∈ range (K + 1), ∑ l ∈ (SP G).filter
              (fun l => (l.getLast? = some y ∧ HeadIn D l) ∧ cnt D l = m), wt d l := by
            rw [← sum_biUnion]
            · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wt_nonneg _ _
              intro l hl
              simp only [mem_filter] at hl
              simp only [mem_biUnion, mem_range, mem_filter]
              exact ⟨cnt D l, by omega, hl.1.1, hl.1.2, rfl⟩
            · intro m _ m' _ hmm'
              rw [Function.onFun, disjoint_left]
              intro l h1 h2
              simp only [mem_filter] at h1 h2
              exact hmm' (h1.2.2.symm.trans h2.2.2)
        _ = ∑ m ∈ range K, ∑ l ∈ (SP G).filter
              (fun l => (l.getLast? = some y ∧ HeadIn D l) ∧ cnt D l = m + 1), wt d l := by
            rw [sum_range_succ']
            have h0 : ∑ l ∈ (SP G).filter
                (fun l => (l.getLast? = some y ∧ HeadIn D l) ∧ cnt D l = 0), wt d l = 0 := by
              refine sum_eq_zero fun l hl => ?_
              rw [mem_filter] at hl
              have := one_le_cnt (ne_nil_of_mem_SP hl.1) hl.2.1.2
              omega
            rw [h0, add_zero]
        _ ≤ ∑ _m ∈ range K, ((d : ℝ) + 1) / d :=
            sum_le_sum fun m _ => sum_cnt_eq_le hd hdeg D y (m + 1)
        _ = K * (((d : ℝ) + 1) / d) := by rw [sum_const, card_range, nsmul_eq_mul]
    · -- more than `K` visits: Markov for `(1 + s)^{V − 1}`
      calc ∑ l ∈ ((SP G).filter (fun l => l.getLast? = some y ∧ HeadIn D l)).filter
            (fun l => ¬ cnt D l ≤ K), wt d l
          ≤ ∑ l ∈ ((SP G).filter (fun l => l.getLast? = some y ∧ HeadIn D l)).filter
            (fun l => ¬ cnt D l ≤ K), wt d l * (1 + s) ^ (cnt D l - 1) / (1 + s) ^ K := by
            refine sum_le_sum fun l hl => ?_
            rw [mem_filter] at hl
            rw [le_div_iff₀ hpos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
              (wt_nonneg _ _)
        _ ≤ Fmom G d s D y / (1 + s) ^ K := by
            rw [← sum_div]
            refine div_le_div_of_nonneg_right ?_ hpos.le
            rw [Fmom, ← sum_filter]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ =>
              mul_nonneg (wt_nonneg _ _) (by positivity)
        _ ≤ Q / (1 + s) ^ K := div_le_div_of_nonneg_right hF hpos.le
  -- choose `K` with `(1 + s)^K ≥ Q`
  set K := ⌈log Q / log (1 + s)⌉₊ with hKdef
  have hlog1s : s / 2 ≤ log (1 + s) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + s by linarith)
    have h2 : s / 2 ≤ 1 - (1 + s)⁻¹ := by
      rw [show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  have hlogpos : 0 < log (1 + s) := by linarith
  have hQK : Q / (1 + s) ^ K ≤ 1 := by
    rcases hQ0.lt_or_eq with hQp | hQz
    · rw [div_le_one (by positivity)]
      have h1 : log Q ≤ K * log (1 + s) := by
        rw [← div_le_iff₀ hlogpos]; exact Nat.le_ceil _
      calc Q = exp (log Q) := (exp_log hQp).symm
        _ ≤ exp (K * log (1 + s)) := exp_le_exp.2 h1
        _ = (1 + s) ^ K := by rw [← log_pow, exp_log (by positivity)]
    · rw [← hQz, zero_div]; norm_num
  have hKle : (K : ℝ) ≤ 4 * R * max 0 (log Q) + 1 := by
    rcases le_or_gt (log Q) 0 with hl | hl
    · have : K = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hl hlogpos.le)
      rw [this, Nat.cast_zero]; positivity
    · have h1 := Nat.ceil_lt_add_one (div_nonneg hl.le hlogpos.le)
      rw [← hKdef] at h1
      have h2 : log Q / log (1 + s) ≤ log Q / (s / 2) :=
        div_le_div_of_nonneg_left hl.le (by positivity) hlog1s
      have h3 : log Q / (s / 2) = 4 * R * log Q := by rw [hsdef]; field_simp; ring
      rw [max_eq_right hl.le]
      linarith
  calc greenN G d y D ≤ K * (((d : ℝ) + 1) / d) + Q / (1 + s) ^ K := hK K
    _ ≤ (4 * R * max 0 (log Q) + 1) * (((d : ℝ) + 1) / d) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hKle (by positivity)) hQK
    _ = _ := by ring

/-- **(G2), deterministic half, paper form**: if `j0 = 2^{k0} ≤ C_j log(2n)` (`k0 ≥ 2`) and the
row bubbles are `≤ C_b log(2n)` (the third bound of (G1)), then
`sup_y G(y, D) ≤ C (log(2n) + b(D)) log(2n)` with
`C = ((d+1)/d)(4 A₁ A₂ + 4) + 4`, `A₁ = C_j (d+1)/d + 2`, `A₂ = 2 log(2√(C_b + 1)) + 1`. -/
theorem G2_det (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {k0 : ℕ} (hk0 : 2 ≤ k0)
    {Cj Cb : ℝ} (hCj : 0 ≤ Cj) (hCb : 0 ≤ Cb)
    (hj0 : ((2 ^ k0 : ℕ) : ℝ) ≤ Cj * log (2 * Fintype.card V))
    (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ Cb * log (2 * Fintype.card V)) (D : Finset V) (y : V) :
    greenN G d y D ≤ (((d : ℝ) + 1) / d * (4 * (Cj * (((d : ℝ) + 1) / d) + 2) *
        (2 * log (2 * √(Cb + 1)) + 1) + 4) + 4) *
      ((log (2 * Fintype.card V) + bD G d k0 D) * log (2 * Fintype.card V)) := by
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨y⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Lg := log (2 * (n : ℝ)) with hLg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hLg2 : (1 / 2 : ℝ) ≤ Lg := by
    have h1 : log 2 ≤ Lg := log_le_log (by norm_num) (by linarith)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h2; linarith
  have hLgn : Lg ≤ 2 * n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * n by positivity); linarith
  have hb := bD_nonneg (G := G) (d := d) k0 D
  have hmain := greenN_le_explicit (G := G) (d := d) hd hdeg hk0 hβ D y
  set R : ℝ := (2 ^ k0 : ℕ) * (((d : ℝ) + 1) / d) + 2 * bD G d k0 D
  set A1 : ℝ := Cj * (((d : ℝ) + 1) / d) + 2
  set A2 : ℝ := 2 * log (2 * √(Cb + 1)) + 1
  set b := bD G d k0 D
  have hdd : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
  -- `R ≤ A₁ (Lg + b)`
  have hR : R ≤ A1 * (Lg + b) := by
    have h1 : ((2 ^ k0 : ℕ) : ℝ) * (((d : ℝ) + 1) / d) ≤ Cj * Lg * (((d : ℝ) + 1) / d) :=
      mul_le_mul_of_nonneg_right hj0 (by positivity)
    have h2 : 0 ≤ Cj * (((d : ℝ) + 1) / d) * b := by positivity
    have h3 : 0 ≤ 2 * Lg := by linarith
    nlinarith
  -- `max 0 (log Q) ≤ A₂ Lg`
  have hlogc : 0 < log (2 * √(Cb + 1)) := by
    apply Real.log_pos
    have : 1 ≤ √(Cb + 1) := by rw [Real.one_le_sqrt]; linarith
    linarith
  have hQ : max 0 (log (2 * √(Cb * Lg) * √(D.card))) ≤ A2 * Lg := by
    set c := 2 * √(Cb + 1)
    have hc1 : 0 < c := by positivity
    have hlogc' : log c ≤ 2 * log c * Lg := by nlinarith
    have hQle : 2 * √(Cb * Lg) * √(D.card) ≤ c * (2 * n) := by
      have h1 : √(Cb * Lg) ≤ √(Cb + 1) * √(2 * n) := by
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have h2 : √(D.card : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast card_le_univ D)
      have h3 : √(2 * (n : ℝ)) * √n ≤ 2 * n := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      calc 2 * √(Cb * Lg) * √(D.card) ≤ 2 * (√(Cb + 1) * √(2 * n)) * √n :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (Real.sqrt_nonneg _)
              (by positivity)
        _ = c * (√(2 * (n : ℝ)) * √n) := by ring
        _ ≤ c * (2 * n) := mul_le_mul_of_nonneg_left h3 hc1.le
    refine max_le (by nlinarith) ?_
    rcases (show 0 ≤ 2 * √(Cb * Lg) * √(D.card) by positivity).lt_or_eq with hpos | hzero
    · calc log (2 * √(Cb * Lg) * √(D.card)) ≤ log (c * (2 * n)) := log_le_log hpos hQle
        _ = log c + Lg := by rw [log_mul hc1.ne' (by positivity)]
        _ ≤ A2 * Lg := by simp only [A2]; nlinarith
    · rw [← hzero, log_zero]; nlinarith
  have hRM : R * max 0 (log (2 * √(Cb * Lg) * √(D.card))) ≤ A1 * (Lg + b) * (A2 * Lg) :=
    mul_le_mul hR hQ (le_max_left _ _) (by nlinarith)
  have h1 : (1 : ℝ) ≤ 4 * ((Lg + b) * Lg) := by nlinarith
  calc greenN G d y D ≤ ((d : ℝ) + 1) / d *
        (4 * R * max 0 (log (2 * √(Cb * Lg) * √(D.card))) + 1) + 1 := hmain
    _ ≤ ((d : ℝ) + 1) / d * (4 * (A1 * (Lg + b) * (A2 * Lg)) + 4 * ((Lg + b) * Lg)) +
          4 * ((Lg + b) * Lg) := by
        have := mul_le_mul_of_nonneg_left hRM (show (0 : ℝ) ≤ 4 by norm_num)
        have h2 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
        nlinarith
    _ = (((d : ℝ) + 1) / d * (4 * A1 * A2 + 4) + 4) * ((Lg + b) * Lg) := by ring

end CriticalCounting.HardCore.Geometry
