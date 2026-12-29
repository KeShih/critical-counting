import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res
import CritFPTAS.WalksPaths

/-!
# SC-TRANSPORT-A node [Q3] `q3_node`: proof from [NB]

`q3_node_proof hd h_nbMat_walk : Q3Stmt d`, where `Q3Stmt d` is the Prop form of the frozen node
`SCTransport.q3_node` (`SCTransportNodes.lean:153`, sha `bc8fbc2d…`; Prop form in
`SCTransportStmts`, identity checked by `rfl` in `StmtCheck.lean` and again below) and the single
`may_assume` statement of report §14 is the explicit hypothesis `NBStmt.{0} d` (frozen node
`nbMat_walk`: `nbMat G d j v w = walkP σ j v w` for every slot labelling `σ`). It is used only for
`N_j ≥ 0` entrywise (`Walks.walkP_nonneg`). Source: transport.md (Q3), "For every fixed `B`,
`Σ_{j ≤ BR} N_j ≤ C_B R_{1/R}`."

## Proof (algebraic route of report §5 / §14.2, with a Dirichlet subsolution)

Write `z = (1+s)⁻¹`, `s = 1/R`, `n = BR`, `q = 1/(d+1) ≤ 1/3`, `p = 1 − q = d/(d+1)`.

* **Depth recurrence** (definition of `nbMat`): `P₀N₀ = N₁` and `P₀N_{i+1} = pN_{i+2} + qN_i`.
* **Subsolution** of the reflected depth chain (up `p`, down `q`, `0 → 1`), with a Dirichlet zero
  at `J = n + 2`: `h(0) = z²`, `h(j) = z^{3j+2} − λ2^j` (`j ≥ 1`), `λ = z^{3n+8}/2^{n+2}`.
  It satisfies `h(0) ≤ z + zq h(1)`, `h(1) ≤ z h(0) + zq h(2)`,
  `h(k) ≤ zp h(k−1) + zq h(k+1)` (`k ≥ 2`), `h(n+2) = 0`, `h ≥ 0` on `[0, n+2]` and
  `h ≥ z^{3n+2}/2` on `[0, n]`. The exponential part `z^{3j}` is a subsolution because
  `z² ≤ p + q z⁶ ⇔ (1−z²)(1 − q(1+z²+z⁴)) ≥ 0`; the part `−λ2^j` because `z(1+3q) ≤ 2`.
  (`r = z³` replaces the hint's `r = 1 − 3(1−z)`; the Dirichlet part removes the need for an
  infinite sum over depths, and the bound holds for every `R ≥ 1`, so no small-`R` case.)
* **Chain inequality** (`Q3N.chain_ineq`, scalars only): for every column `y` and row `x`,
  `M(x) := Σ_{j<n+2} h(j) N_j(x,y)` satisfies `(1+s) M ≤ 1_y + P₀M`; the resolvent satisfies
  `(1+s) R_s(·,y) = 1_y + P₀R_s(·,y)` (`resolv_basic_proof`).
* **Maximum principle** (`Q3N.max_le_zero`): `D = M − R_s(·,y)` has `(1+s) D ≤ P₀ D`, `P₀ ≥ 0`
  stochastic, so `D ≤ 0`.
* Hence `(z^{3n+2}/2) Σ_{j≤n} N_j ≤ M ≤ R_s`, and `z^{-(3n+2)} = (1+s)^{3n+2} ≤ e^{(3BR+2)/R}
  ≤ e^{3B+2}`: the constant is `C = 2 e^{3B+2}` (independent of `d`).

Reused (exact names): `SCTransport.resolv_basic_proof` (inverse identity, `R_s ≥ 0`),
`SCTransport.holdP0_nonneg`, `SCTransport.holdP0_rowsum` (`SCTransportN_res`),
`Walks.exists_slotLabel`, `Walks.walkP_nonneg` (root), Mathlib `Finset.exists_max_image`,
`Finset.sum_range_succ`, `Finset.sum_range_succ'`, `Real.add_one_le_exp`, `Real.exp_nat_mul`,
`pow_le_pow_of_le_one`, `pow_le_pow_left₀`, `pow_le_pow_right₀`. Imports only the sorry-free
`SCTransportStmts`, `SCTransportN_res` and the root module `WalksPaths`. AI work, not
human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

namespace Q3N

/-! ## 1. The chain inequality (scalars) -/

/-- **Chain inequality.** For a nonnegative sequence `e` and a subsolution `h` with a Dirichlet
zero at `n + 2`, `Σ_{j<n+2} h_j e_j ≤ z e_0 + z (h_0 e_1 + Σ_{i<n+1} h_{i+1}(p e_{i+2} + q e_i))`
(the right side is `z(e_0 + P₀M)` once `e_j = N_j(x,y)`). -/
lemma chain_ineq {z p q : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (h e : ℕ → ℝ) (n : ℕ)
    (he : ∀ j, 0 ≤ e j)
    (h0 : h 0 ≤ z + z * q * h 1) (h1 : h 1 ≤ z * h 0 + z * q * h 2)
    (hk : ∀ m, m < n → h (m + 2) ≤ z * p * h (m + 1) + z * q * h (m + 3))
    (hD : h (n + 2) = 0) (hpos : 0 ≤ h (n + 1)) :
    ∑ j ∈ range (n + 2), h j * e j ≤
      z * e 0 + z * (h 0 * e 1 + ∑ i ∈ range (n + 1), h (i + 1) * (p * e (i + 2) + q * e i)) := by
  have hL : ∑ j ∈ range (n + 2), h j * e j =
      ∑ i ∈ range n, h (i + 2) * e (i + 2) + h 1 * e 1 + h 0 * e 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have e1 : ∑ i ∈ range (n + 1), h (i + 1) * (p * e (i + 2) + q * e i) =
      p * ∑ i ∈ range (n + 1), h (i + 1) * e (i + 2) +
        q * ∑ i ∈ range (n + 1), h (i + 1) * e i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ range (n + 1), h (i + 1) * e (i + 2) =
      ∑ i ∈ range n, h (i + 1) * e (i + 2) + h (n + 1) * e (n + 2) :=
    Finset.sum_range_succ _ _
  have e3 : ∑ i ∈ range (n + 1), h (i + 1) * e i =
      ∑ i ∈ range n, h (i + 3) * e (i + 2) + h 2 * e 1 + h 1 * e 0 := by
    have : ∑ i ∈ range (n + 1), h (i + 1) * e i = ∑ i ∈ range (n + 2), h (i + 1) * e i := by
      rw [Finset.sum_range_succ _ (n + 1), hD, zero_mul, add_zero]
    rw [this, Finset.sum_range_succ', Finset.sum_range_succ']
  have hkey : ∑ i ∈ range n, h (i + 2) * e (i + 2) ≤
      z * p * ∑ i ∈ range n, h (i + 1) * e (i + 2) +
        z * q * ∑ i ∈ range n, h (i + 3) * e (i + 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := hk i (Finset.mem_range.1 hi)
    have := mul_le_mul_of_nonneg_right hi' (he (i + 2))
    linarith
  have t0 := mul_le_mul_of_nonneg_right h0 (he 0)
  have t1 := mul_le_mul_of_nonneg_right h1 (he 1)
  have tpos : 0 ≤ z * p * (h (n + 1) * e (n + 2)) :=
    mul_nonneg (mul_nonneg hz hp) (mul_nonneg hpos (he _))
  rw [hL, e1, e2, e3]
  nlinarith [hkey, t0, t1, tpos]

/-! ## 2. The Dirichlet subsolution -/

/-- `λ = z^{3n+8} / 2^{n+2}` (chosen so that `h(n+2) = 0`). -/
noncomputable def lam (z : ℝ) (n : ℕ) : ℝ := z ^ (3 * n + 8) / 2 ^ (n + 2)

/-- The subsolution `h(0) = z²`, `h(j) = z^{3j+2} − λ 2^j` (`j ≥ 1`). -/
noncomputable def subH (z : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then z ^ 2 else z ^ (3 * j + 2) - lam z n * 2 ^ j

lemma subH_zero (z : ℝ) (n : ℕ) : subH z n 0 = z ^ 2 := by simp [subH]

lemma subH_of_ne (z : ℝ) (n : ℕ) {j : ℕ} (hj : j ≠ 0) :
    subH z n j = z ^ (3 * j + 2) - lam z n * 2 ^ j := by simp [subH, hj]

section bounds

variable {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (n : ℕ)
include hz0

lemma lam_nonneg : 0 ≤ lam z n := by unfold lam; positivity

include hz1 in
lemma lam_mul_le {j : ℕ} (hj : j ≤ n + 2) : lam z n * 2 ^ j ≤ z ^ (3 * n + 8) := by
  unfold lam
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) hj
  have hz : 0 ≤ z ^ (3 * n + 8) := by positivity
  nlinarith

include hz1 in
lemma lam_mul_le4 {j : ℕ} (hj : j ≤ n) : 4 * (lam z n * 2 ^ j) ≤ z ^ (3 * n + 8) := by
  unfold lam
  have h2 : (2 : ℝ) ^ (n + 2) = 2 ^ n * 4 := by rw [pow_add]; norm_num
  have hj2 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hz : 0 ≤ z ^ (3 * n + 8) := by positivity
  have e : 4 * (z ^ (3 * n + 8) / 2 ^ (n + 2) * 2 ^ j) = z ^ (3 * n + 8) * (2 ^ j / 2 ^ n) := by
    rw [h2]; field_simp
  rw [e]
  have : (2 : ℝ) ^ j / 2 ^ n ≤ 1 := (div_le_one hpos).2 hj2
  nlinarith

lemma subH_dir : subH z n (n + 2) = 0 := by
  rw [subH_of_ne z n (by omega)]
  unfold lam
  rw [div_mul_cancel₀ _ (by positivity)]
  ring

include hz1 in
lemma subH_nonneg {j : ℕ} (hj : j ≤ n + 2) : 0 ≤ subH z n j := by
  by_cases h0 : j = 0
  · rw [h0, subH_zero]; positivity
  · rw [subH_of_ne z n h0]
    have h1 := lam_mul_le hz0 hz1 n hj
    have h2 : z ^ (3 * n + 8) ≤ z ^ (3 * j + 2) := pow_le_pow_of_le_one hz0.le hz1 (by omega)
    linarith

include hz1 in
lemma subH_low {j : ℕ} (hj : j ≤ n) : z ^ (3 * n + 2) / 2 ≤ subH z n j := by
  have hzn : 0 ≤ z ^ (3 * n + 2) := by positivity
  by_cases h0 : j = 0
  · rw [h0, subH_zero]
    have : z ^ (3 * n + 2) ≤ z ^ 2 := pow_le_pow_of_le_one hz0.le hz1 (by omega)
    linarith
  · rw [subH_of_ne z n h0]
    have h1 := lam_mul_le4 hz0 hz1 n hj
    have h2 : z ^ (3 * n + 8) ≤ z ^ (3 * j + 2) := pow_le_pow_of_le_one hz0.le hz1 (by omega)
    have h3 : z ^ (3 * n + 2) ≤ z ^ (3 * j + 2) := pow_le_pow_of_le_one hz0.le hz1 (by omega)
    linarith

include hz1 in
lemma subH_c0 {q : ℝ} (hq : 0 ≤ q) : subH z n 0 ≤ z + z * q * subH z n 1 := by
  rw [subH_zero]
  have h1 := subH_nonneg hz0 hz1 n (j := 1) (by omega)
  have h2 : z ^ 2 ≤ z := by nlinarith
  have h3 : 0 ≤ z * q * subH z n 1 := mul_nonneg (mul_nonneg hz0.le hq) h1
  linarith

include hz1 in
lemma subH_c1 {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 1 / 3) :
    subH z n 1 ≤ z * subH z n 0 + z * q * subH z n 2 := by
  rw [subH_zero, subH_of_ne z n (by omega), subH_of_ne z n (by omega)]
  have hl := lam_nonneg hz0 n
  have h53 : z ^ (3 * 1 + 2) ≤ z * z ^ 2 := by
    rw [show z * z ^ 2 = z ^ 3 by ring]
    exact pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
  have h8 : 0 ≤ z * q * z ^ (3 * 2 + 2) := by positivity
  have hzq : z * q ≤ 1 / 3 := by nlinarith
  have hlq : 0 ≤ (2 - 4 * (z * q)) * lam z n := mul_nonneg (by linarith) hl
  have e : z * q * (z ^ (3 * 2 + 2) - lam z n * 2 ^ 2) =
      z * q * z ^ (3 * 2 + 2) - 4 * (z * q) * lam z n := by ring
  rw [e]
  have e2 : lam z n * (2 : ℝ) ^ 1 = 2 * lam z n := by ring
  rw [e2]
  nlinarith

include hz1 in
lemma subH_ck {q : ℝ} (hq : 0 ≤ q) (hq3 : q ≤ 1 / 3) (m : ℕ) :
    subH z n (m + 2) ≤ z * (1 - q) * subH z n (m + 1) + z * q * subH z n (m + 3) := by
  rw [subH_of_ne z n (by omega), subH_of_ne z n (by omega), subH_of_ne z n (by omega)]
  have hl := lam_nonneg hz0 n
  have key : z * (1 - q) * (z ^ (3 * (m + 1) + 2) - lam z n * 2 ^ (m + 1)) +
      z * q * (z ^ (3 * (m + 3) + 2) - lam z n * 2 ^ (m + 3)) -
      (z ^ (3 * (m + 2) + 2) - lam z n * 2 ^ (m + 2)) =
      z ^ (3 * m + 6) * ((1 - z ^ 2) * (1 - q * (1 + z ^ 2 + z ^ 4))) +
        lam z n * 2 ^ (m + 1) * (2 - z * (1 + 3 * q)) := by ring
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz1
  have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ hz0.le hz1
  have hA : 0 ≤ z ^ (3 * m + 6) * ((1 - z ^ 2) * (1 - q * (1 + z ^ 2 + z ^ 4))) := by
    refine mul_nonneg (by positivity) (mul_nonneg (by linarith) ?_)
    have : q * (1 + z ^ 2 + z ^ 4) ≤ 1 / 3 * 3 := by
      have h0 : 0 ≤ 1 + z ^ 2 + z ^ 4 := by positivity
      calc q * (1 + z ^ 2 + z ^ 4) ≤ 1 / 3 * (1 + z ^ 2 + z ^ 4) :=
            mul_le_mul_of_nonneg_right hq3 h0
        _ ≤ 1 / 3 * 3 := by linarith
    linarith
  have hB : 0 ≤ lam z n * 2 ^ (m + 1) * (2 - z * (1 + 3 * q)) := by
    refine mul_nonneg (by positivity) ?_
    have : z * (1 + 3 * q) ≤ 1 * 2 :=
      mul_le_mul hz1 (by linarith) (by linarith) (by norm_num)
    linarith
  linarith

end bounds

/-! ## 3. The maximum principle and the comparison `M ≤ R_s` -/

section mat

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

lemma holdP0_mul_nbMat_zero (x y : V) :
    (SCGen.holdP0 G d * nbMat G d 0) x y = nbMat G d 1 x y := by
  simp [nbMat]

/-- The depth recurrence `P₀ N_{j+1} = p N_{j+2} + q N_j` (`p = 1 − q`, `q = 1/(d+1)`), from the
definition `d N_{j+2} = (d+1) P₀ N_{j+1} − N_j`. -/
lemma holdP0_mul_nbMat_succ (hd : 1 ≤ d) (j : ℕ) (x y : V) :
    (SCGen.holdP0 G d * nbMat G d (j + 1)) x y =
      (1 - 1 / ((d : ℝ) + 1)) * nbMat G d (j + 2) x y +
        1 / ((d : ℝ) + 1) * nbMat G d j x y := by
  have hN : nbMat G d (j + 2) x y = (d : ℝ)⁻¹ *
      (((d : ℝ) + 1) * (SCGen.holdP0 G d * nbMat G d (j + 1)) x y - nbMat G d j x y) := by
    simp only [nbMat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [hN]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp
  ring

/-- **Maximum principle.** If `a D ≤ P D` with `a > 1` and `P ≥ 0` stochastic, then `D ≤ 0`. -/
lemma max_le_zero (P : Matrix V V ℝ) (hP0 : ∀ x w, 0 ≤ P x w) (hP1 : ∀ x, ∑ w, P x w = 1)
    {a : ℝ} (ha : 1 < a) (D : V → ℝ) (hD : ∀ x, a * D x ≤ ∑ w, P x w * D w) (x : V) :
    D x ≤ 0 := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ D ⟨x, Finset.mem_univ x⟩
  have h1 : ∑ w, P x0 w * D w ≤ D x0 := by
    calc ∑ w, P x0 w * D w ≤ ∑ w, P x0 w * D x0 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hx0 w (Finset.mem_univ w)) (hP0 x0 w)
      _ = D x0 := by rw [← Finset.sum_mul, hP1, one_mul]
  have h2 := hD x0
  have : D x0 ≤ 0 := by nlinarith
  exact (hx0 x (Finset.mem_univ x)).trans this

/-- **Comparison.** `Σ_{j<n+2} h(j) N_j ≤ R_s` entrywise, for `h = subH z n`, `z = (1+s)⁻¹`. -/
theorem sub_le_resolv (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hN : ∀ j x y, 0 ≤ nbMat G d j x y) {s : ℝ} (hs : 0 < s) (n : ℕ) (x y : V) :
    ∑ j ∈ range (n + 2), subH (1 + s)⁻¹ n j * nbMat G d j x y ≤ resolv G d s x y := by
  set z : ℝ := (1 + s)⁻¹ with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hzs : (1 + s) * z = 1 := by rw [hz]; field_simp
  set q : ℝ := 1 / ((d : ℝ) + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq3 : q ≤ 1 / 3 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨-, -, -, -, -, hinv, -⟩ := resolv_basic_proof hd G hdeg hs
  have hR : ∀ x, (1 + s) * resolv G d s x y =
      (if x = y then 1 else 0) + ∑ w, SCGen.holdP0 G d x w * resolv G d s w y := by
    intro x
    have := congrFun (congrFun hinv x) y
    rw [sub_mul, smul_mul_assoc, one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.mul_apply] at this
    linarith
  set Mv : V → ℝ := fun x => ∑ j ∈ range (n + 2), subH z n j * nbMat G d j x y with hMv
  have hM : ∀ x, (1 + s) * Mv x ≤
      (if x = y then 1 else 0) + ∑ w, SCGen.holdP0 G d x w * Mv w := by
    intro x
    have hsw : ∑ w, SCGen.holdP0 G d x w * Mv w = subH z n 0 * nbMat G d 1 x y +
        ∑ i ∈ range (n + 1), subH z n (i + 1) *
          ((1 - q) * nbMat G d (i + 2) x y + q * nbMat G d i x y) := by
      have e : ∑ w, SCGen.holdP0 G d x w * Mv w =
          ∑ j ∈ range (n + 2), subH z n j * (SCGen.holdP0 G d * nbMat G d j) x y := by
        simp only [hMv, Finset.mul_sum, Matrix.mul_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
      rw [e, Finset.sum_range_succ', holdP0_mul_nbMat_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [holdP0_mul_nbMat_succ G (by omega)]
    have hc := chain_ineq hz0.le (by linarith : (0 : ℝ) ≤ 1 - q) (subH z n)
      (fun j => nbMat G d j x y) n (fun j => hN j x y) (subH_c0 hz0 hz1 n hq0)
      (subH_c1 hz0 hz1 n hq0 hq3) (fun m _ => subH_ck hz0 hz1 n hq0 hq3 m)
      (subH_dir hz0 n) (subH_nonneg hz0 hz1 n (by omega))
    have h0 : nbMat G d 0 x y = if x = y then 1 else 0 := by simp [nbMat, Matrix.one_apply]
    rw [hsw, ← h0]
    have h1 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 1 + s)
    rw [mul_add, ← mul_assoc, ← mul_assoc, hzs, one_mul, one_mul] at h1
    exact h1
  have hD : ∀ x, (1 + s) * (Mv x - resolv G d s x y) ≤
      ∑ w, SCGen.holdP0 G d x w * (Mv w - resolv G d s w y) := by
    intro x
    have e : ∑ w, SCGen.holdP0 G d x w * (Mv w - resolv G d s w y) =
        ∑ w, SCGen.holdP0 G d x w * Mv w - ∑ w, SCGen.holdP0 G d x w * resolv G d s w y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [e]
    have := hM x
    have := hR x
    nlinarith
  have hfin : Mv x - resolv G d s x y ≤ 0 :=
    max_le_zero (SCGen.holdP0 G d) (holdP0_nonneg G hdeg) (holdP0_rowsum G)
      (by linarith : (1 : ℝ) < 1 + s) (fun x => Mv x - resolv G d s x y) hD x
  have hMx : Mv x = ∑ j ∈ range (n + 2), subH z n j * nbMat G d j x y := rfl
  linarith

end mat

end Q3N

open Q3N in
/-- **[Q3]** (proof of the frozen node `q3_node` from the frozen node `nbMat_walk`). transport.md
(Q3): "For every fixed `B`, `Σ_{j ≤ BR} N_j ≤ C_B R_{1/R}`", with `C_B = 2 e^{3B+2}`. -/
theorem q3_node_proof {d : ℕ} (hd : 2 ≤ d) (h_nbMat_walk : NBStmt.{0} d) : Q3Stmt d := by
  intro B
  refine ⟨2 * Real.exp (3 * B + 2), by positivity, ?_⟩
  intro V _ _ G _ hdeg R hR x y
  obtain ⟨σ⟩ := exists_slotLabel G d hdeg
  have hN : ∀ j x y, 0 ≤ nbMat G d j x y := fun j x y => by
    rw [h_nbMat_walk hdeg σ j x y]; exact walkP_nonneg σ (by omega) j x y
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set s : ℝ := 1 / (R : ℝ) with hsdef
  have hs : 0 < s := by positivity
  set n : ℕ := B * R with hn
  set z : ℝ := (1 + s)⁻¹ with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcmp := sub_le_resolv G hd hdeg hN hs n x y
  have hlow : ∀ j ∈ range (n + 1), z ^ (3 * n + 2) / 2 * nbMat G d j x y ≤
      subH z n j * nbMat G d j x y := fun j hj =>
    mul_le_mul_of_nonneg_right (subH_low hz0 hz1 n (by simp at hj; omega)) (hN j x y)
  have h1 : z ^ (3 * n + 2) / 2 * ∑ j ∈ range (n + 1), nbMat G d j x y ≤
      ∑ j ∈ range (n + 2), subH z n j * nbMat G d j x y := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hlow).trans ?_
    rw [Finset.sum_range_succ _ (n + 1)]
    have := mul_nonneg (subH_nonneg hz0 hz1 n (j := n + 1) (by omega)) (hN (n + 1) x y)
    linarith
  have hpow : (1 + s) ^ (3 * n + 2) ≤ Real.exp (3 * B + 2) := by
    have h2 : (1 + s) ^ (3 * n + 2) ≤ Real.exp s ^ (3 * n + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp s]) _
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have e : ((3 * n + 2 : ℕ) : ℝ) * s = 3 * B + 2 / R := by
      rw [hn, hsdef]; push_cast; field_simp
    rw [e]
    have : 2 / (R : ℝ) ≤ 2 := div_le_self (by norm_num) hR1
    linarith
  have hzpow : (1 + s) ^ (3 * n + 2) * z ^ (3 * n + 2) = 1 := by
    rw [← mul_pow, hz, mul_inv_cancel₀ (by positivity), one_pow]
  have hR0 : 0 ≤ resolv G d s x y := (resolv_basic_proof hd G hdeg hs).2.1 x y
  calc ∑ j ∈ range (n + 1), nbMat G d j x y
      = 2 * (1 + s) ^ (3 * n + 2) *
          (z ^ (3 * n + 2) / 2 * ∑ j ∈ range (n + 1), nbMat G d j x y) := by
        rw [show 2 * (1 + s) ^ (3 * n + 2) *
            (z ^ (3 * n + 2) / 2 * ∑ j ∈ range (n + 1), nbMat G d j x y) =
            ((1 + s) ^ (3 * n + 2) * z ^ (3 * n + 2)) *
              ∑ j ∈ range (n + 1), nbMat G d j x y by ring, hzpow, one_mul]
    _ ≤ 2 * (1 + s) ^ (3 * n + 2) * resolv G d s x y :=
        mul_le_mul_of_nonneg_left (h1.trans hcmp) (by positivity)
    _ ≤ 2 * Real.exp (3 * B + 2) * resolv G d s x y := by gcongr

section verbatim

/-- The Prop forms are the frozen texts: `Q3Stmt d` unfolds to the statement of `q3_node`
(`SCTransportNodes.lean:153`, sha `bc8fbc2d…`) after `{d : ℕ} (hd : 2 ≤ d)`, and `NBStmt.{0} d` to
that of `nbMat_walk` (`:135`) with `Type*` written `Type`. -/
example {d : ℕ} : Q3Stmt d = ∀ (B : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ R : ℕ, 1 ≤ R → ∀ x y : V,
        ∑ j ∈ range (B * R + 1), nbMat G d j x y ≤ C * resolv G d (1 / (R : ℝ)) x y := rfl

set_option linter.unusedVariables false in
example {d : ℕ} : NBStmt.{0} d = ∀ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (j : ℕ) (v w : V), nbMat G d j v w = walkP σ j v w := rfl

end verbatim

end SCTransport
end CritFPTAS
