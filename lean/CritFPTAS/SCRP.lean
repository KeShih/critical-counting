import CritFPTAS.SCAngTree
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CriticalCounting.HardCore.Params

/-!
# RP: route products (shared spin-core node, merge M-4) — the proved generic layer

Obligation `scheat` (node **RP** of `reports/simplify/phase0/CORRECTED-DAG.md` §2.5, merge M-4 of
`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.2). Design log: `formalization/reports/SCHEAT-design.md`.

A **route product** is the product of edge weights along the root-first word `γ` of a rooted tree
whose nodes are words over a finite alphabet `α` (the frame of `SCAngTree`: `pathW w γ`). The
consumers (G3 §3.1, S4) are:
* heat (H12): "on a route to a level-`k` terminal take the product of absolute angular derivatives
  at the common assignment down to `k−C₀`, with a bounded final factor … The powered sum for the
  chosen products follows from (C5), allowing the bounded number of final completions";
* heat (H13): "all but boundedly many final steps have every input uniformly close to `p=1/d` …
  so their factors are at most `d^{−1+ε}`";
* overlap (D3) / C-3 Lemma F: "the entire angular derivative to the route child is bounded by
  `d^{−1}(1+C(1+s)^{−2})` … The normalized product is bounded through all passing rows";
* large (L2), §3, §5.3: through (H13).

This module holds the **definitions and the proved combinatorial lemmas** (no `sorry`):
* `truncRoute` (the truncated route product of (H12)) and `levelMass_le` (substochastic level
  masses with depth-dependent row bounds);
* `rp_level` (the powered level sum `Σ_{|γ|=k} d^{-k}(d^k ∏a)^b ≤ K` from the (C5) row condition),
  `rp_level_trunc` (the same for truncated products, "allowing the bounded number of final
  completions");
* `rp_sup`, `rp_sqrt`, `rp_eps` (sup bounds of route products: (H13) and (D3));
* the angle map `angA` on a general alphabet (`= CriticalCounting.angF` on `Fin k`, by `rfl`), the
  absolute angular derivative `angDer`, the occupancy recursion `parOcc`, and `tanh_sq_angA`
  (`tanh²(angA λ y) = parOcc λ (tanh² ∘ y)`).

The analytic core (the chain rule / mean-value form `rp_mvt`) is a frozen open node in
`SCRPNodes.lean`. The prefix-free powered sums (STOP-SUM, PSH) are reused from `SCAngTree`
(`stopMoment_le`, `psh`, `psh_uniform`) and are not restated.

Reused: `pathW`, `pathW_mul`, `pathW_rpow`, `pathW_const`, `pathW_nonneg`, `shift`,
`sum_ofFn_succ` (`SCAngTree`); Mathlib `Real.rpow_pow_comm`, `Real.mul_rpow`,
`Finset.prod_range_mul_prod_Ico`, `Finset.sum_range_reflect`, `Real.add_one_le_exp`,
`Real.sinh_arsinh`, `Real.cosh_arsinh`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCRP

open CritFPTAS.SCAng

section Comb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **truncated route product** of (H12): the product of the edge weights `w` along the first
`|γ| − C₀` edges of the route to `γ` (heat.md (H12): "take the product … down to `k−C₀`"). -/
def truncRoute (w : List α → α → ℝ) (C₀ : ℕ) (γ : List α) : ℝ :=
  pathW w (γ.take (γ.length - C₀))

lemma truncRoute_nonneg {w : List α → α → ℝ} (hw : ∀ γ i, 0 ≤ w γ i) (C₀ : ℕ) (γ : List α) :
    0 ≤ truncRoute w C₀ γ :=
  pathW_nonneg hw _

/-- Scaling the edge weights by `c` scales the route product by `c^|γ|`. -/
lemma pathW_smul (a : List α → α → ℝ) (c : ℝ) (γ : List α) :
    pathW (fun δ j => c * a δ j) γ = c ^ γ.length * pathW a γ := by
  rw [← pathW_const c γ, pathW_mul]

/-- The powered level weight as a route product. -/
lemma pathW_level {a : List α → α → ℝ} (ha : ∀ γ i, 0 ≤ a γ i) {d : ℝ} (hd : 0 ≤ d) (b : ℝ)
    (γ : List α) :
    pathW (fun δ j => d⁻¹ * (d * a δ j) ^ b) γ = d⁻¹ ^ γ.length * (d ^ γ.length * pathW a γ) ^ b := by
  have h1 : pathW (fun δ j => (d * a δ j) ^ b) γ = (pathW (fun δ j => d * a δ j) γ) ^ b :=
    (pathW_rpow (w := fun δ j => d * a δ j) (fun δ j => mul_nonneg hd (ha δ j)) b γ).symm
  have h2 : pathW (fun _ _ => d⁻¹) γ * pathW (fun δ j => (d * a δ j) ^ b) γ =
      pathW (fun δ j => d⁻¹ * (d * a δ j) ^ b) γ := pathW_mul _ _ γ
  rw [← h2, h1, pathW_smul, pathW_const]

/-- **Level masses** with depth-dependent row bounds: if every row of `ν ≥ 0` at depth `t` sums to
at most `r t`, the total `ν`-weight of the words of length `k` is at most `∏_{t<k} r t`. -/
theorem levelMass_le : ∀ (k : ℕ) (ν : List α → α → ℝ) (r : ℕ → ℝ), (∀ γ i, 0 ≤ ν γ i) →
    (∀ t, 0 ≤ r t) → (∀ γ, ∑ i, ν γ i ≤ r γ.length) →
      ∑ f : Fin k → α, pathW ν (List.ofFn f) ≤ ∏ t ∈ range k, r t := by
  intro k
  induction k with
  | zero => intro ν r _ _ _; simp
  | succ k ih =>
    intro ν r hν hr hrow
    rw [sum_ofFn_succ, prod_range_succ']
    calc ∑ i, ∑ g : Fin k → α, pathW ν (i :: List.ofFn g)
        = ∑ i, ν [] i * ∑ g : Fin k → α, pathW (shift ν i) (List.ofFn g) := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]; rfl
      _ ≤ ∑ i, ν [] i * ∏ t ∈ range k, r (t + 1) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _ (fun t => r (t + 1)) (fun δ j => hν _ j) (fun t => hr _)
            (fun δ => by simpa [shift] using hrow (i :: δ))) (hν [] i)
      _ = (∑ i, ν [] i) * ∏ t ∈ range k, r (t + 1) := by rw [sum_mul]
      _ ≤ r 0 * ∏ t ∈ range k, r (t + 1) :=
          mul_le_mul_of_nonneg_right (by simpa using hrow []) (prod_nonneg fun t _ => hr _)
      _ = (∏ t ∈ range k, r (t + 1)) * r 0 := mul_comm _ _

private lemma prod_root_le {K : ℝ} (hK : 1 ≤ K) (k : ℕ) :
    ∏ t ∈ range k, (if t = 0 then K else 1) ≤ K := by
  cases k with
  | zero => simpa using hK
  | succ k => rw [prod_range_succ']; simp

/-- **RP-LEVEL** (heat (H12), (H6): "By (C5) the norm with counting measure on level `h` is …").
If the edge factors `a ≥ 0` satisfy the (C5) row condition `d⁻¹ Σᵢ (d a_{γ i})^b ≤ 1` at every
noninitial node and `≤ K` at the root, then for every level `k`,
`Σ_{|γ|=k} d^{-k} (d^k ∏_γ a)^b ≤ K`. -/
theorem rp_level (a : List α → α → ℝ) (ha : ∀ γ i, 0 ≤ a γ i) {d b K : ℝ} (hd : 0 < d)
    (hK : 1 ≤ K) (hroot : d⁻¹ * ∑ i, (d * a [] i) ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → d⁻¹ * ∑ i, (d * a γ i) ^ b ≤ 1) (k : ℕ) :
    ∑ f : Fin k → α, d⁻¹ ^ k * (d ^ k * pathW a (List.ofFn f)) ^ b ≤ K := by
  have e : ∀ f : Fin k → α, d⁻¹ ^ k * (d ^ k * pathW a (List.ofFn f)) ^ b =
      pathW (fun δ j => d⁻¹ * (d * a δ j) ^ b) (List.ofFn f) := fun f => by
    rw [pathW_level ha hd.le, List.length_ofFn]
  rw [sum_congr rfl fun f _ => e f]
  refine (levelMass_le k _ (fun t => if t = 0 then K else 1)
    (fun δ j => mul_nonneg (inv_nonneg.2 hd.le) (Real.rpow_nonneg (mul_nonneg hd.le (ha δ j)) _))
    (fun t => by split_ifs <;> linarith) (fun γ => ?_)).trans (prod_root_le hK k)
  rw [← mul_sum]
  rcases γ with _ | ⟨i, γ⟩
  · simpa using hroot
  · simpa using hrow (i :: γ) (List.cons_ne_nil _ _)

/-- Depth split of a route product: weights `u` above depth `m`, the constant `v` below. -/
lemma pathW_depthSplit (u : List α → α → ℝ) (v : ℝ) : ∀ (m : ℕ) (γ : List α),
    pathW (fun δ j => if δ.length < m then u δ j else v) γ = pathW u (γ.take m) * v ^ (γ.length - m) := by
  intro m γ
  induction γ generalizing u m with
  | nil => simp
  | cons i γ ih =>
    cases m with
    | zero =>
      have : (fun (δ : List α) (j : α) => if δ.length < 0 then u δ j else v) = fun _ _ => v := by
        funext δ j; simp
      rw [this, pathW_const]; simp
    | succ m =>
      have hs : shift (fun (δ : List α) (j : α) => if δ.length < m + 1 then u δ j else v) i =
          fun δ j => if δ.length < m then shift u i δ j else v := by
        funext δ j; simp [shift]
      rw [pathW_cons, hs, ih (shift u i) m]
      simp only [List.length_nil, Nat.zero_lt_succ, if_true, List.take_succ_cons, pathW_cons,
        List.length_cons, Nat.add_sub_add_right]
      ring

/-- **RP-LEVEL, truncated** (heat (H12): "The powered sum for the chosen products follows from
(C5), allowing the bounded number of final completions"). Under the hypotheses of `rp_level` (with
`d ≥ 1`), the truncated route products `truncRoute a C₀` satisfy
`Σ_{|γ|=k} d^{-k} (d^k · truncRoute a C₀ γ)^b ≤ K (1 + |α| d^b)^{C₀}` at every level `k`. -/
theorem rp_level_trunc (a : List α → α → ℝ) (ha : ∀ γ i, 0 ≤ a γ i) {d b K : ℝ} (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hroot : d⁻¹ * ∑ i, (d * a [] i) ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → d⁻¹ * ∑ i, (d * a γ i) ^ b ≤ 1) (C₀ k : ℕ) :
    ∑ f : Fin k → α, d⁻¹ ^ k * (d ^ k * truncRoute a C₀ (List.ofFn f)) ^ b ≤
      K * (1 + (Fintype.card α : ℝ) * d ^ b) ^ C₀ := by
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  set m := k - C₀ with hm
  have hmk : m ≤ k := Nat.sub_le _ _
  set ν : List α → α → ℝ := fun δ j => if δ.length < m then d⁻¹ * (d * a δ j) ^ b else d⁻¹
    with hν
  have hν0 : ∀ δ j, 0 ≤ ν δ j := fun δ j => by
    simp only [hν]; split_ifs
    · exact mul_nonneg (inv_nonneg.2 hd0.le) (Real.rpow_nonneg (mul_nonneg hd0.le (ha δ j)) _)
    · exact inv_nonneg.2 hd0.le
  -- each term is `(d^{k-m})^b` times the `ν`-weight
  have hterm : ∀ f : Fin k → α, d⁻¹ ^ k * (d ^ k * truncRoute a C₀ (List.ofFn f)) ^ b =
      (d ^ (k - m)) ^ b * pathW ν (List.ofFn f) := fun f => by
    have hlen : (List.ofFn f).length = k := List.length_ofFn
    have hsplit := pathW_depthSplit (fun δ j => d⁻¹ * (d * a δ j) ^ b) d⁻¹ m (List.ofFn f)
    simp only [hν] at hsplit ⊢
    rw [hsplit, hlen, pathW_level ha hd0.le]
    have htk : ((List.ofFn f).take m).length = m := by rw [List.length_take, hlen]; omega
    rw [htk]
    unfold truncRoute
    rw [hlen, ← hm]
    set P := pathW a ((List.ofFn f).take m)
    have hP : 0 ≤ P := pathW_nonneg ha _
    have hk : d ^ k = d ^ (k - m) * d ^ m := by rw [← pow_add]; congr 1; omega
    have hk' : d⁻¹ ^ k = d⁻¹ ^ m * d⁻¹ ^ (k - m) := by rw [← pow_add]; congr 1; omega
    rw [hk, hk', show d ^ (k - m) * d ^ m * P = d ^ (k - m) * (d ^ m * P) by ring,
      Real.mul_rpow (pow_nonneg hd0.le _) (mul_nonneg (pow_nonneg hd0.le _) hP)]
    ring
  rw [sum_congr rfl fun f _ => hterm f, ← mul_sum]
  set r : ℕ → ℝ := fun t => if t < m then (if t = 0 then K else 1) else (Fintype.card α : ℝ) * d⁻¹
    with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t => by
    simp only [hr]; split_ifs <;> first | linarith | positivity
  have hmass := levelMass_le k ν r hν0 hr0 (fun γ => by
    by_cases hγ : γ.length < m
    · have e1 : ∑ i, ν γ i = d⁻¹ * ∑ i, (d * a γ i) ^ b := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hν, if_pos hγ]
      have e2 : r γ.length = if γ.length = 0 then K else 1 := by simp only [hr, if_pos hγ]
      rw [e1, e2]
      rcases γ with _ | ⟨i, γ⟩
      · simpa using hroot
      · simpa using hrow (i :: γ) (List.cons_ne_nil _ _)
    · have e1 : ∑ i, ν γ i = (Fintype.card α : ℝ) * d⁻¹ := by
        rw [sum_congr rfl fun i _ => (by simp only [hν, if_neg hγ] : ν γ i = d⁻¹)]
        simp [sum_const, card_univ, nsmul_eq_mul]
      have e2 : r γ.length = (Fintype.card α : ℝ) * d⁻¹ := by simp only [hr, if_neg hγ]
      rw [e1, e2])
  have hprod : ∏ t ∈ range k, r t ≤ K * ((Fintype.card α : ℝ) * d⁻¹) ^ (k - m) := by
    rw [← prod_range_mul_prod_Ico r hmk]
    have h1 : ∏ t ∈ range m, r t ≤ K := by
      have : ∏ t ∈ range m, r t = ∏ t ∈ range m, (if t = 0 then K else 1) :=
        prod_congr rfl fun t ht => by simp only [hr, if_pos (mem_range.1 ht)]
      rw [this]; exact prod_root_le hK m
    have h2 : ∏ t ∈ Ico m k, r t = ((Fintype.card α : ℝ) * d⁻¹) ^ (k - m) := by
      rw [prod_congr rfl fun t ht => (by
        simp only [hr, if_neg (not_lt.2 (mem_Ico.1 ht).1)] : r t = (Fintype.card α : ℝ) * d⁻¹),
        prod_const, Nat.card_Ico]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hdb : (d ^ (k - m)) ^ b = (d ^ b) ^ (k - m) := (Real.rpow_pow_comm hd0.le b _).symm
  have hkm : k - m ≤ C₀ := by omega
  have hbase : 1 ≤ 1 + (Fintype.card α : ℝ) * d ^ b := by
    have : 0 ≤ (Fintype.card α : ℝ) * d ^ b := by positivity
    linarith
  calc (d ^ (k - m)) ^ b * ∑ f : Fin k → α, pathW ν (List.ofFn f)
      ≤ (d ^ b) ^ (k - m) * (K * ((Fintype.card α : ℝ) * d⁻¹) ^ (k - m)) := by
        rw [hdb]
        exact mul_le_mul_of_nonneg_left (hmass.trans hprod) (by positivity)
    _ = K * ((Fintype.card α : ℝ) * (d ^ b * d⁻¹)) ^ (k - m) := by
        rw [← mul_assoc, mul_comm ((d ^ b) ^ (k - m)) K, mul_assoc, ← mul_pow]; ring_nf
    _ ≤ K * (1 + (Fintype.card α : ℝ) * d ^ b) ^ (k - m) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith)
        have hdi : d ^ b * d⁻¹ ≤ d ^ b :=
          mul_le_of_le_one_right (Real.rpow_nonneg hd0.le _) (inv_le_one_of_one_le₀ hd)
        have : (Fintype.card α : ℝ) * (d ^ b * d⁻¹) ≤ (Fintype.card α : ℝ) * d ^ b :=
          mul_le_mul_of_nonneg_left hdi (by positivity)
        linarith
    _ ≤ K * (1 + (Fintype.card α : ℝ) * d ^ b) ^ C₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hkm) (by linarith)

/-- **RP-SUP** (heat (H13), overlap (D3)): if every factor along the route to `γ` satisfies
`a_t ≤ d⁻¹ e^{θ_t}`, then `∏_γ a ≤ d^{-|γ|} exp(Σ_{t<|γ|} θ_t)`. -/
theorem rp_sup (a : List α → α → ℝ) (ha : ∀ γ i, 0 ≤ a γ i) {d : ℝ} (hd : 0 < d) :
    ∀ (θ : ℕ → ℝ) (γ : List α), (∀ t (ht : t < γ.length), a (γ.take t) γ[t] ≤ d⁻¹ * Real.exp (θ t)) →
      pathW a γ ≤ d⁻¹ ^ γ.length * Real.exp (∑ t ∈ range γ.length, θ t) := by
  intro θ γ
  induction γ generalizing a θ with
  | nil => intro _; simp
  | cons i γ ih =>
    intro h
    have h0 : a [] i ≤ d⁻¹ * Real.exp (θ 0) := h 0 (by simp)
    have h1 := ih (shift a i) (fun δ j => ha _ j) (fun t => θ (t + 1)) (fun t ht => by
      have := h (t + 1) (by simp; omega)
      simpa [shift, List.take_succ_cons] using this)
    rw [pathW_cons, List.length_cons, sum_range_succ', pow_succ]
    have hP : 0 ≤ pathW (shift a i) γ := pathW_nonneg (fun δ j => ha _ j) γ
    calc a [] i * pathW (shift a i) γ
        ≤ (d⁻¹ * Real.exp (θ 0)) * (d⁻¹ ^ γ.length * Real.exp (∑ t ∈ range γ.length, θ (t + 1))) :=
          mul_le_mul h0 h1 hP (by positivity)
      _ = d⁻¹ ^ γ.length * d⁻¹ * Real.exp (∑ t ∈ range γ.length, θ (t + 1) + θ 0) := by
          rw [Real.exp_add]; ring

/-- `Σ_{j<h} (j+1)^{-1/2} ≤ 2√h`. -/
theorem sum_inv_sqrt_le (h : ℕ) :
    ∑ j ∈ range h, 1 / Real.sqrt ((j : ℝ) + 1) ≤ 2 * Real.sqrt h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    have ha : 0 < Real.sqrt ((h : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hc : 0 ≤ Real.sqrt (h : ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt ((h : ℝ) + 1) ^ 2 = (h : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hc2 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((h : ℝ) + 1) ≤ 2 * Real.sqrt ((h : ℝ) + 1) - 2 * Real.sqrt h := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((h : ℝ) + 1) - Real.sqrt h)]
    push_cast
    linarith

/-- **RP-SQRT** (heat (H13) in the quantifier-free form of G3 S5, `T_γ ≤ C d^{-s} e^{C√s}`): if the
`t`-th factor along `γ` is at most `d⁻¹ (1 + c/√(|γ|−t))`, then
`∏_γ a ≤ d^{-|γ|} exp(2c√|γ|)`. -/
theorem rp_sqrt (a : List α → α → ℝ) (ha : ∀ γ i, 0 ≤ a γ i) {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (γ : List α)
    (h : ∀ t (ht : t < γ.length), a (γ.take t) γ[t] ≤
      d⁻¹ * (1 + c / Real.sqrt ((γ.length : ℝ) - t))) :
    pathW a γ ≤ d⁻¹ ^ γ.length * Real.exp (2 * c * Real.sqrt γ.length) := by
  set n := γ.length with hn
  have h1 := rp_sup a ha hd (fun t => c / Real.sqrt ((n : ℝ) - t)) γ (fun t ht =>
    (h t ht).trans (mul_le_mul_of_nonneg_left (by
      have := Real.add_one_le_exp (c / Real.sqrt ((n : ℝ) - t)); linarith) (by positivity)))
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have hre : ∑ t ∈ range n, c / Real.sqrt ((n : ℝ) - t) =
      c * ∑ j ∈ range n, 1 / Real.sqrt ((j : ℝ) + 1) := by
    rw [mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have : (n : ℝ) - ((n - 1 - j : ℕ) : ℝ) = (j : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, mul_one_div]
  rw [hre]
  have := sum_inv_sqrt_le n
  nlinarith

/-- **RP-EPS** (heat (H13), "for every `ε>0`, `C_ε d^{−(1−ε)s}`"): `exp(c√h) ≤ C_ε d^{εh}`. -/
theorem rp_eps {d c ε : ℝ} (hd : 1 < d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, Real.exp (c * Real.sqrt h) ≤ C * d ^ (ε * h) := by
  have hL : 0 < Real.log d := Real.log_pos hd
  have h4 : 0 < 4 * ε * Real.log d := by positivity
  refine ⟨Real.exp (c ^ 2 / (4 * ε * Real.log d)), Real.exp_pos _, fun h => ?_⟩
  set s := Real.sqrt (h : ℝ)
  have hs2 : s ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
  have key : c * s ≤ c ^ 2 / (4 * ε * Real.log d) + Real.log d * (ε * h) := by
    rw [← sub_nonneg]
    have : c ^ 2 / (4 * ε * Real.log d) + Real.log d * (ε * h) - c * s =
        (2 * ε * Real.log d * s - c) ^ 2 / (4 * ε * Real.log d) := by
      rw [← hs2]; field_simp; ring
    rw [this]; positivity
  rw [Real.rpow_def_of_pos (lt_trans one_pos hd), ← Real.exp_add]
  exact Real.exp_le_exp.2 key

end Comb

/-! ### The angle map on a general alphabet -/

section Angle

variable {α : Type*} [Fintype α]

/-- The hard-core **angle map** `F(y) = arsinh(√λ ∏ᵢ sech yᵢ)` on the slots `α` (the angle
`Y = artanh √p` of heat.md (H4); a missing slot has angle `0`). On `Fin k` it is
`CriticalCounting.angF` (`angA_eq_angF`, by `rfl`). -/
def angA (lam : ℝ) (y : α → ℝ) : ℝ := Real.arsinh (Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹)

/-- The **absolute angular derivative** of the edge `γ → γ ++ [i]` of an angle tree `y`:
`|∂F/∂y_i| = tanh(y_γ) tanh(y_{γi}) = √(p_γ p_{γi})` (C-3 Lemma F: "The angle chain rule gives
`∂Y_{v_t}/∂Y_{v_{t+1}} = −√(p_{v_t}p_{v_{t+1}})`"). -/
def angDer (y : List α → ℝ) (γ : List α) (i : α) : ℝ :=
  |Real.tanh (y γ) * Real.tanh (y (γ ++ [i]))|

lemma angDer_nonneg (y : List α → ℝ) (γ : List α) (i : α) : 0 ≤ angDer y γ i := abs_nonneg _

/-- The hard-core occupancy recursion with the predecessor vacant,
`p = λ∏(1−pᵢ)/(1+λ∏(1−pᵢ))` (well defined also when a child is occupied, `pᵢ = 1`). -/
def parOcc (lam : ℝ) (p : α → ℝ) : ℝ := lam * (∏ i, (1 - p i)) / (1 + lam * ∏ i, (1 - p i))

lemma angA_eq_angF {k : ℕ} (lam : ℝ) (y : Fin k → ℝ) : angA lam y = CriticalCounting.angF lam y :=
  rfl

private lemma one_sub_tanh_sq' (x : ℝ) : 1 - Real.tanh x ^ 2 = ((Real.cosh x)⁻¹) ^ 2 := by
  have hc := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow, Real.sinh_sq]
  field_simp
  ring

/-- The angle recursion is the occupancy recursion: `tanh²(angA λ y) = parOcc λ (tanh² ∘ y)`. -/
theorem tanh_sq_angA {lam : ℝ} (hlam : 0 ≤ lam) (y : α → ℝ) :
    Real.tanh (angA lam y) ^ 2 = parOcc lam (fun i => Real.tanh (y i) ^ 2) := by
  set x := Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹ with hx
  have hx2 : x ^ 2 = lam * ∏ i, (1 - Real.tanh (y i) ^ 2) := by
    rw [hx, mul_pow, Real.sq_sqrt hlam, ← prod_pow]
    congr 1
    exact prod_congr rfl fun i _ => (one_sub_tanh_sq' (y i)).symm
  unfold angA parOcc
  rw [← hx, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, div_pow,
    Real.sq_sqrt (by positivity), hx2]

end Angle

end CritFPTAS.SCRP
