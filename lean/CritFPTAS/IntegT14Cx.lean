import CritFPTAS.InterpLog
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# (I14) proof DAG: complex evaluation of real operator polynomials, in real-pair form

Helper for node N-TUBE (`tube_bound`, `IntegT14Nodes.lean`), `proof/integration.md` lines 56–58:
"At distance at most `r` from that segment each factor has norm at most
`1+C_a r e^{a m_i}1_{\{tuple touches P\}}` for fixed small `r>0`, by bounding `2(1+m_i)(1+r)^{m_i}`."

The complexified vector `x + i y` of a real inner product space `E` is the pair `(x, y) : E × E`
with the `L²` norm `pn (x, y) = √(‖x‖² + ‖y‖²)`; a complex scalar acts by `cmul`, a real operator
diagonally by `dg`.  An operator polynomial `A` (coefficients `A k : E →L[ℝ] E`) evaluated at
`z ∈ ℂ` acts by `cxEval A N z = ∑_{k ≤ N} z^k • dg (A k)`.

* `cmul_mul`, `dg_cmul` — the action is multiplicative and commutes with real operators;
* `pn_cmul`, `pn_dg_le`, `pn_add_le` — `‖z • y‖ = |z|‖y‖`, `‖dg A y‖ ≤ ‖A‖‖y‖`, triangle inequality;
* `cxEval_mul` — evaluation is multiplicative above the degrees (Cauchy product);
* `norm_pow_sub_ofReal_pow_le` — `|z^e − x^e| ≤ e r (1+r)^{e−1}` for `x ∈ [0,1]`, `|z − x| ≤ r`;
* `factor_pn_le` (**N-FACTOR**) — on the tube of radius `r`, `A + z^e (B − A)` with contractions
  `A, B` has norm `≤ 1 + 2 e r (1+r)^{e−1}`;
* `shape_pn_le` — the draw average `∑_T w_T (A_T + z^{e_T}(B_T − A_T))` of such factors has norm
  `≤ ∑_T w_T (1 + 1{A_T ≠ B_T} 2 e_T r (1+r)^{e_T−1})`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset

/-- An operator polynomial (coefficient sequence) has degree at most `a`. -/
def PolyDegLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → (E →L[ℝ] E)) (a : ℕ) : Prop := ∀ k, a < k → A k = 0

theorem PolyDegLE.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℕ → (E →L[ℝ] E)} {a b : ℕ} (h : PolyDegLE A a) (hab : a ≤ b) :
    PolyDegLE A b := fun k hk => h k (lt_of_le_of_lt hab hk)

theorem sum_range_of_degLE {X : Type*} [AddCommMonoid X] {A : ℕ → X} {a : ℕ}
    (h : ∀ k, a < k → A k = 0) {N : ℕ} (hN : a ≤ N) :
    ∑ k ∈ range (N + 1), A k = ∑ k ∈ range (a + 1), A k := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
  simp only [Finset.mem_range] at hk hk'
  exact h k (by omega)

namespace Cx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex scalar multiplication on real pairs: `(a + ib)(x + iy) = (ax − by) + i(bx + ay)`. -/
def cmul (z : ℂ) (y : E × E) : E × E := (z.re • y.1 - z.im • y.2, z.im • y.1 + z.re • y.2)

/-- `cmul z` as a real-linear map. -/
def cmulL (z : ℂ) : (E × E) →ₗ[ℝ] (E × E) where
  toFun := cmul z
  map_add' x y := by
    simp only [cmul, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
    ext <;> simp only <;> abel
  map_smul' c x := by
    simp only [cmul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_sub,
      smul_add]
    ext <;> simp only [smul_comm c]

theorem cmul_add (z : ℂ) (x y : E × E) : cmul z (x + y) = cmul z x + cmul z y :=
  (cmulL z).map_add x y

theorem cmul_zero (z : ℂ) : cmul z (0 : E × E) = 0 := (cmulL z).map_zero

theorem cmul_sum {ι : Type*} (s : Finset ι) (z : ℂ) (f : ι → E × E) :
    cmul z (∑ i ∈ s, f i) = ∑ i ∈ s, cmul z (f i) := map_sum (cmulL z) f s

theorem cmul_smul (z : ℂ) (c : ℝ) (x : E × E) : cmul z (c • x) = c • cmul z x :=
  (cmulL z).map_smul c x

theorem cmul_mul (z w : ℂ) (y : E × E) : cmul (z * w) y = cmul z (cmul w y) := by
  simp only [cmul, Complex.mul_re, Complex.mul_im, Prod.mk.injEq]
  constructor
  · simp only [smul_sub, smul_add, sub_smul, add_smul, smul_smul]
    module
  · simp only [smul_sub, smul_add, sub_smul, add_smul, smul_smul]
    module

theorem cmul_one (y : E × E) : cmul 1 y = y := by
  simp [cmul]

theorem cmul_add_left (z w : ℂ) (y : E × E) : cmul (z + w) y = cmul z y + cmul w y := by
  simp only [cmul, Complex.add_re, Complex.add_im, add_smul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> abel

theorem cmul_ofReal (x : ℝ) (y : E × E) : cmul (x : ℂ) y = x • y := by
  simp [cmul]
  rfl

/-- A real operator acting diagonally on pairs. -/
def dg (A : E →L[ℝ] E) (y : E × E) : E × E := (A y.1, A y.2)

theorem dg_cmul (A : E →L[ℝ] E) (z : ℂ) (y : E × E) : dg A (cmul z y) = cmul z (dg A y) := by
  simp [dg, cmul, map_sub, map_add, map_smul]

theorem dg_comp (A B : E →L[ℝ] E) (y : E × E) : dg (A ∘L B) y = dg A (dg B y) := rfl

theorem dg_add (A B : E →L[ℝ] E) (y : E × E) : dg (A + B) y = dg A y + dg B y := rfl

theorem dg_sub (A B : E →L[ℝ] E) (y : E × E) : dg (A - B) y = dg A y - dg B y := rfl

theorem dg_zero (y : E × E) : dg (0 : E →L[ℝ] E) y = 0 := rfl

theorem dg_smul (c : ℝ) (A : E →L[ℝ] E) (y : E × E) : dg (c • A) y = c • dg A y := rfl

theorem dg_id (y : E × E) : dg (ContinuousLinearMap.id ℝ E) y = y := rfl

theorem dg_sum {ι : Type*} (s : Finset ι) (A : ι → E →L[ℝ] E) (y : E × E) :
    dg (∑ i ∈ s, A i) y = ∑ i ∈ s, dg (A i) y := by
  simp only [dg, _root_.sum_apply]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem dg_map_zero (A : E →L[ℝ] E) : dg A (0 : E × E) = 0 := by
  simp [dg]

theorem dg_map_add (A : E →L[ℝ] E) (x y : E × E) : dg A (x + y) = dg A x + dg A y := by
  simp [dg]

theorem dg_map_sum {ι : Type*} (s : Finset ι) (A : E →L[ℝ] E) (f : ι → E × E) :
    dg A (∑ i ∈ s, f i) = ∑ i ∈ s, dg A (f i) := by
  simp only [dg]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, map_sum]

theorem dg_map_smul (A : E →L[ℝ] E) (c : ℝ) (x : E × E) : dg A (c • x) = c • dg A x := by
  simp [dg]

/-- The `L²` norm of a pair: the norm of the complexified vector. -/
noncomputable def pn (y : E × E) : ℝ := ‖(WithLp.toLp 2 y : WithLp 2 (E × E))‖

theorem pn_sq (y : E × E) : pn y ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by
  unfold pn
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem pn_nonneg (y : E × E) : 0 ≤ pn y := norm_nonneg _

theorem pn_eq_sqrt (y : E × E) : pn y = Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) := by
  rw [← pn_sq, Real.sqrt_sq (pn_nonneg y)]

theorem pn_mk (x y : E) : pn ((x, y) : E × E) = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  pn_eq_sqrt _

theorem pn_add_le (x y : E × E) : pn (x + y) ≤ pn x + pn y := by
  unfold pn
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem pn_zero : pn (0 : E × E) = 0 := by
  unfold pn
  rw [WithLp.toLp_zero, norm_zero]

theorem pn_smul (c : ℝ) (y : E × E) : pn (c • y) = |c| * pn y := by
  unfold pn
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem pn_sum_le {ι : Type*} (s : Finset ι) (f : ι → E × E) :
    pn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pn_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pn_add_le _ _).trans (add_le_add le_rfl ih)

theorem pn_fst_le (y : E × E) : ‖y.1‖ ≤ pn y := by
  rw [pn_eq_sqrt]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y.2‖])

theorem pn_mk_zero (v : E) : pn ((v, 0) : E × E) = ‖v‖ := by
  rw [pn_eq_sqrt]
  simp [Real.sqrt_sq (norm_nonneg v)]

theorem pn_cmul (z : ℂ) (y : E × E) : pn (cmul z y) = ‖z‖ * pn y := by
  have h : pn (cmul z y) ^ 2 = (‖z‖ * pn y) ^ 2 := by
    rw [pn_sq, mul_pow, pn_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [cmul]
    rw [@norm_sub_sq_real, @norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have h2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith [h1, h2]
  exact (pow_left_inj₀ (pn_nonneg _) (mul_nonneg (norm_nonneg _) (pn_nonneg _)) two_ne_zero).1 h

theorem pn_dg_le (A : E →L[ℝ] E) (y : E × E) : pn (dg A y) ≤ ‖A‖ * pn y := by
  have h : pn (dg A y) ^ 2 ≤ (‖A‖ * pn y) ^ 2 := by
    rw [pn_sq, mul_pow, pn_sq]
    simp only [dg]
    have h1 : ‖A y.1‖ ^ 2 ≤ (‖A‖ * ‖y.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
    have h2 : ‖A y.2‖ ^ 2 ≤ (‖A‖ * ‖y.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
    nlinarith [h1, h2]
  exact (pow_le_pow_iff_left₀ (pn_nonneg _) (mul_nonneg (norm_nonneg _) (pn_nonneg _))
    two_ne_zero).1 h

/-! ### Complex evaluation of operator polynomials -/

/-- The value at `z` of the operator polynomial `A` (truncated at degree `N`), acting on pairs. -/
noncomputable def cxEval (A : ℕ → (E →L[ℝ] E)) (N : ℕ) (z : ℂ) (y : E × E) : E × E :=
  ∑ k ∈ range (N + 1), cmul (z ^ k) (dg (A k) y)

theorem cxEval_of_degLE {A : ℕ → (E →L[ℝ] E)} {a : ℕ} (h : PolyDegLE A a) {N : ℕ} (hN : a ≤ N)
    (z : ℂ) (y : E × E) : cxEval A N z y = cxEval A a z y := by
  unfold cxEval
  refine sum_range_of_degLE (A := fun k => cmul (z ^ k) (dg (A k) y)) (fun k hk => ?_) hN
  simp only [h k hk, dg_zero, cmul_zero]

theorem cxEval_map_add (A : ℕ → (E →L[ℝ] E)) (N : ℕ) (z : ℂ) (x y : E × E) :
    cxEval A N z (x + y) = cxEval A N z x + cxEval A N z y := by
  unfold cxEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dg_map_add, cmul_add]

theorem cxEval_map_sum {ι : Type*} (s : Finset ι) (A : ℕ → (E →L[ℝ] E)) (N : ℕ) (z : ℂ)
    (f : ι → E × E) : cxEval A N z (∑ i ∈ s, f i) = ∑ i ∈ s, cxEval A N z (f i) := by
  unfold cxEval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dg_map_sum, cmul_sum]

/-- **Multiplicativity of the evaluation** (Cauchy product): above the degrees, the value of the
product polynomial `k ↦ ∑_{x ≤ k} A x ∘ B (k − x)` is the composition of the values. -/
theorem cxEval_mul {A B : ℕ → (E →L[ℝ] E)} {a b : ℕ} (hA : PolyDegLE A a) (hB : PolyDegLE B b)
    {N : ℕ} (hN : a + b ≤ N) (z : ℂ) (y : E × E) :
    cxEval (fun k => ∑ x ∈ range (k + 1), A x ∘L B (k - x)) N z y =
      cxEval A a z (cxEval B b z y) := by
  unfold cxEval
  have hL : ∑ k ∈ range (N + 1), cmul (z ^ k) (dg (∑ x ∈ range (k + 1), A x ∘L B (k - x)) y) =
      ∑ k ∈ range (N + 1), ∑ x ∈ range (k + 1), cmul (z ^ x) (dg (A x)
        (cmul (z ^ (k - x)) (dg (B (k - x)) y))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dg_sum, cmul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_range] at hx
    rw [dg_comp, dg_cmul, ← cmul_mul, ← pow_add, show x + (k - x) = k by omega]
  rw [hL, Finset.sum_range_diag_flip (N + 1)
    (fun x w => cmul (z ^ x) (dg (A x) (cmul (z ^ w) (dg (B w) y))))]
  have h1 : ∀ x ∈ range (N + 1), ∑ w ∈ range (N + 1 - x),
      cmul (z ^ x) (dg (A x) (cmul (z ^ w) (dg (B w) y))) =
      cmul (z ^ x) (dg (A x) (∑ w ∈ range (b + 1), cmul (z ^ w) (dg (B w) y))) := by
    intro x hx
    simp only [Finset.mem_range] at hx
    rw [dg_map_sum, cmul_sum]
    by_cases hxa : a < x
    · simp only [hA x hxa, dg_zero, cmul_zero, Finset.sum_const_zero]
    · have : N + 1 - x = (N - x) + 1 := by omega
      rw [this]
      exact sum_range_of_degLE (A := fun w => cmul (z ^ x) (dg (A x) (cmul (z ^ w) (dg (B w) y))))
        (fun w hw => by simp only [hB w hw, dg_zero, cmul_zero, dg_map_zero]) (by omega)
  rw [Finset.sum_congr rfl h1]
  exact sum_range_of_degLE (A := fun x => cmul (z ^ x) (dg (A x)
    (∑ w ∈ range (b + 1), cmul (z ^ w) (dg (B w) y))))
    (fun x hx => by simp only [hA x hx, dg_zero, cmul_zero]) (by omega)

/-- The value on `(v, 0)`: real and imaginary parts. -/
theorem cxEval_mk_zero (A : ℕ → (E →L[ℝ] E)) (N : ℕ) (z : ℂ) (v : E) :
    cxEval A N z (v, 0) = (∑ k ∈ range (N + 1), (z ^ k).re • A k v,
      ∑ k ∈ range (N + 1), (z ^ k).im • A k v) := by
  unfold cxEval
  ext <;> simp [cmul, dg, Prod.fst_sum, Prod.snd_sum]

/-! ### The interpolated factor on the tube (N-FACTOR) -/

theorem norm_pow_sub_ofReal_pow_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hz : ‖z - (x : ℂ)‖ ≤ r) (e : ℕ) :
    ‖z ^ e - (x : ℂ) ^ e‖ ≤ e * r * (1 + r) ^ (e - 1) := by
  have hxn : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hzn : ‖z‖ ≤ 1 + r := by
    calc ‖z‖ = ‖(z - x) + x‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ ≤ r + 1 := add_le_add hz hxn
      _ = 1 + r := add_comm _ _
  rw [← geom_sum₂_mul, norm_mul]
  have hs : ‖∑ i ∈ range e, z ^ i * (x : ℂ) ^ (e - 1 - i)‖ ≤ e * (1 + r) ^ (e - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range e, ‖z ^ i * (x : ℂ) ^ (e - 1 - i)‖
        ≤ ∑ _i ∈ range e, (1 + r) ^ (e - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_range] at hi
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖z‖ ^ i * ‖(x : ℂ)‖ ^ (e - 1 - i) ≤ (1 + r) ^ i * 1 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn i)
                  (pow_le_one₀ (norm_nonneg _) hxn) (by positivity) (by positivity)
            _ ≤ (1 + r) ^ (e - 1) := by
                rw [mul_one]; exact pow_le_pow_right₀ (by linarith) (by omega)
      _ = e * (1 + r) ^ (e - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖∑ i ∈ range e, z ^ i * (x : ℂ) ^ (e - 1 - i)‖ * ‖z - x‖
      ≤ (e * (1 + r) ^ (e - 1)) * r := mul_le_mul hs hz (norm_nonneg _) (by positivity)
    _ = e * r * (1 + r) ^ (e - 1) := by ring

/-- **N-FACTOR** (integration.md lines 56–57: "At distance at most `r` from that segment each factor
has norm at most … by bounding `2(1+m_i)(1+r)^{m_i}`"): on the tube of radius `r`, the interpolated
factor `A + z^e (B − A)` of two contractions has norm `≤ 1 + 2 e r (1+r)^{e−1}` (complexified, in
real-pair form). -/
theorem factor_pn_le (A B : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (e : ℕ) {r : ℝ}
    (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ InterpLog.tube r) (y : E × E) :
    pn (dg A y + cmul (z ^ e) (dg (B - A) y)) ≤ (1 + 2 * e * r * (1 + r) ^ (e - 1)) * pn y := by
  obtain ⟨x, hx0, hx1, hzx⟩ := hz
  set w : ℂ := z ^ e - (x : ℂ) ^ e with hw
  have hwn := norm_pow_sub_ofReal_pow_le hr hx0 hx1 hzx e
  have hsplit : dg A y + cmul (z ^ e) (dg (B - A) y) =
      dg ((1 - x ^ e) • A + x ^ e • B) y + cmul w (dg (B - A) y) := by
    have hze : z ^ e = ((x ^ e : ℝ) : ℂ) + w := by rw [hw]; push_cast; ring
    rw [hze, cmul_add_left, cmul_ofReal, ← add_assoc]
    congr 1
    simp only [dg]
    ext <;> simp <;> module
  rw [hsplit]
  have hxe0 : 0 ≤ x ^ e := pow_nonneg hx0 e
  have hxe1 : x ^ e ≤ 1 := pow_le_one₀ hx0 hx1
  have hC : ‖(1 - x ^ e) • A + x ^ e • B‖ ≤ 1 := by
    calc ‖(1 - x ^ e) • A + x ^ e • B‖ ≤ ‖(1 - x ^ e) • A‖ + ‖x ^ e • B‖ := norm_add_le _ _
      _ = (1 - x ^ e) * ‖A‖ + x ^ e * ‖B‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hxe0]
      _ ≤ (1 - x ^ e) * 1 + x ^ e * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by linarith))
            (mul_le_mul_of_nonneg_left hB hxe0)
      _ = 1 := by ring
  have hBA : ‖B - A‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  calc pn (dg ((1 - x ^ e) • A + x ^ e • B) y + cmul w (dg (B - A) y))
      ≤ pn (dg ((1 - x ^ e) • A + x ^ e • B) y) + pn (cmul w (dg (B - A) y)) := pn_add_le _ _
    _ ≤ 1 * pn y + ‖w‖ * (2 * pn y) := by
        refine add_le_add ((pn_dg_le _ _).trans
          (mul_le_mul_of_nonneg_right hC (pn_nonneg _))) ?_
        rw [pn_cmul]
        exact mul_le_mul_of_nonneg_left ((pn_dg_le _ _).trans
          (mul_le_mul_of_nonneg_right hBA (pn_nonneg _))) (norm_nonneg _)
    _ ≤ 1 * pn y + (e * r * (1 + r) ^ (e - 1)) * (2 * pn y) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hwn (by have := pn_nonneg y; positivity))
    _ = (1 + 2 * e * r * (1 + r) ^ (e - 1)) * pn y := by ring

/-- **Draw average of interpolated factors.**  For the operator polynomial
`k ↦ ∑_T w_T • (1{k=0} A_T + 1{k=e_T} (B_T − A_T))` (nonnegative weights, contractions, exponents
`e_T ≤ N`), the value on the tube has norm
`≤ ∑_T w_T (1 + 1{A_T ≠ B_T} · 2 e_T r (1+r)^{e_T−1})`. -/
theorem shape_pn_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ T, 0 ≤ w T)
    (A B : ι → E →L[ℝ] E) (hA : ∀ T, ‖A T‖ ≤ 1) (hB : ∀ T, ‖B T‖ ≤ 1) (e : ι → ℕ) {N : ℕ} (hN : ∀ T ∈ s, e T ≤ N) {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : z ∈ InterpLog.tube r) (y : E × E) [DecidableEq (E →L[ℝ] E)] :
    pn (cxEval (fun k => ∑ T ∈ s, w T • ((if k = 0 then A T else 0) +
        (if k = e T then B T - A T else 0))) N z y) ≤
      (∑ T ∈ s, w T * (1 + if A T = B T then 0 else 2 * e T * r * (1 + r) ^ (e T - 1))) *
        pn y := by
  have hval : cxEval (fun k => ∑ T ∈ s, w T • ((if k = 0 then A T else 0) +
      (if k = e T then B T - A T else 0))) N z y =
      ∑ T ∈ s, w T • (dg (A T) y + cmul (z ^ e T) (dg (B T - A T) y)) := by
    unfold cxEval
    simp only [dg_sum, cmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    simp only [dg_smul, cmul_smul, dg_add, cmul_add, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    have h0 : ∑ k ∈ range (N + 1), cmul (z ^ k) (dg (if k = 0 then A T else 0) y) =
        dg (A T) y := by
      rw [Finset.sum_eq_single 0]
      · simp [cmul_one]
      · intro k _ hk; simp [hk, dg_zero, cmul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h
    have h1 : ∑ k ∈ range (N + 1), cmul (z ^ k) (dg (if k = e T then B T - A T else 0) y) =
        cmul (z ^ e T) (dg (B T - A T) y) := by
      rw [Finset.sum_eq_single (e T)]
      · simp
      · intro k _ hk; simp [hk, dg_zero, cmul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hN T hT))) h
    rw [h0, h1]
  rw [hval, Finset.sum_mul]
  refine (pn_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [pn_smul, abs_of_nonneg (hw T), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw T)
  by_cases hAB : A T = B T
  · rw [if_pos hAB, hAB, sub_self, add_zero, one_mul]
    simp only [dg_zero, cmul_zero, add_zero]
    exact (pn_dg_le _ _).trans (mul_le_mul_of_nonneg_right (hB T) (pn_nonneg _)) |>.trans
      (by rw [one_mul])
  · rw [if_neg hAB]
    exact factor_pn_le (A T) (B T) (hA T) (hB T) (e T) hr hz y

end Cx

end I14
end CritFPTAS
