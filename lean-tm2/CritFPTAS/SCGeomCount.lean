import CritFPTAS.SCGeomEngine
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Probe 3, track GEOM (Lean leg), part 5: the §5 count

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMCount.lean` (sha256 `ed787b7864bd3226d58a17dca6797e502abfe15693c2489964955050038fb4c7`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.

`geometry.md:118–124`: "fix the total number `k` of vertices … any fixed polynomial in `1+m` and
a sufficiently small loss `e^{εm}` are allowed in estimates with exponential gain in `m` …
Plane tree contours and the two distinguished lengths give at most `C^k` shapes.  For a parent
with trajectory length `m` and a paid span of length `h` the prefix positions and shift choices
for its children cost at most `[C(1+m+h)]^q/q! ≤ (C/ε)^q e^{ε(1+m+h)}` … Thus summing over all
lengths and choices with a sufficiently small positive exponential tilt costs at most `C^k`".

* `children_positions_le` — the product over parents of `[C x_v]^{q_v}/q_v!` is at most
  `(C/ε)^{Σq} e^{ε Σ x}` (the root `adl_count` at each parent): the per-shape position count is
  of the form `N^k e^{ε(M+H)}`.
* `count_graded` — **the §5 sum**: if the shapes with `k` vertices and total length `M` number at
  most `N^k e^{εM}` (`hcard`, the named counting input `geometry.md:120`), and each shape's bound
  is `≤ q^k e^{−κM} Z₀` (the geometric bound with the per-row activity and `C_*` per name folded
  into `q`), then the total is `≤ (Nq/(1−Nq))·(1−e^{−(κ−ε)})⁻¹·Z₀`, **provided `ε < κ` and
  `Nq < 1`**.  The first proviso is the order constraint of derivations A (R-G3) and B (P2):
  every per-length loss must be below the smallest geometric rate (`κ = γc₁/(6S)` for H101); the
  second is "small activity".
* `count_total_small` — with `Nq ≤ 1/2` the total is `≤ 2Nq·(1−e^{−(κ−ε)})⁻¹·Z₀`, which is
  `O(q)`: arbitrarily small with the activity (`ties.md:56` "the resulting `a` can be made
  arbitrarily small").
* `count_needs_gap` — negative control: with no gap (`ε = κ`) the length sum is unbounded.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen

/-- **Children positions** (`geometry.md:120–122`, the root `adl_count` at each parent). -/
theorem children_positions_le {V : Type*} (s : Finset V) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (x : V → ℝ) (hx : ∀ v ∈ s, 0 ≤ x v) (q : V → ℕ) :
    ∏ v ∈ s, (C * x v) ^ q v / ((q v).factorial : ℝ) ≤
      (C / ε) ^ (∑ v ∈ s, q v) * Real.exp (ε * ∑ v ∈ s, x v) := by
  calc ∏ v ∈ s, (C * x v) ^ q v / ((q v).factorial : ℝ)
      ≤ ∏ v ∈ s, (C / ε) ^ q v * Real.exp (ε * x v) :=
        prod_le_prod₀ (fun v hv => div_nonneg (pow_nonneg (mul_nonneg hC.le (hx v hv)) _)
          (Nat.cast_nonneg _)) fun v hv => adl_count hC hε (hx v hv) (q v)
    _ = (C / ε) ^ (∑ v ∈ s, q v) * Real.exp (ε * ∑ v ∈ s, x v) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_sum, Real.exp_sum]

/-- **The §5 sum over shapes** (`geometry.md:118–124`).  See the module docstring. -/
theorem count_graded {Shp : Type*} [Fintype Shp] (k M : Shp → ℕ) (hk : ∀ σ, 1 ≤ k σ)
    {N q ε κ Z₀ : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q) (hNq : N * q < 1) (hε : 0 ≤ ε) (hεκ : ε < κ)
    (hZ₀ : 0 ≤ Z₀)
    (hcard : ∀ a b : ℕ,
      ((univ.filter (fun σ => k σ = a ∧ M σ = b)).card : ℝ) ≤ N ^ a * Real.exp (ε * b))
    (β : Shp → ℝ) (hβ : ∀ σ, β σ ≤ q ^ (k σ) * Real.exp (-(κ * M σ)) * Z₀) :
    ∑ σ, β σ ≤ (N * q / (1 - N * q)) * (1 - Real.exp (-(κ - ε)))⁻¹ * Z₀ := by
  classical
  set g : ℕ × ℕ → ℝ := fun ab => q ^ ab.1 * Real.exp (-(κ * ab.2)) * Z₀ with hg
  have hg0 : ∀ ab, 0 ≤ g ab := fun ab => by positivity
  set A := univ.sup k + 1 with hA
  set B := univ.sup M + 1 with hB
  set x := Real.exp (-(κ - ε)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by rw [hx]; exact Real.exp_lt_one_iff.2 (by linarith)
  have step1 : ∑ σ, β σ ≤ ∑ σ, g (k σ, M σ) := sum_le_sum fun σ _ => hβ σ
  have step2 : ∑ σ, g (k σ, M σ) = ∑ ab ∈ univ.image (fun σ => (k σ, M σ)),
      ((univ.filter (fun σ => (k σ, M σ) = ab)).card : ℝ) * g ab := by
    rw [sum_comp g (fun σ => (k σ, M σ))]
    simp [nsmul_eq_mul]
  have step3 : ∑ ab ∈ univ.image (fun σ => (k σ, M σ)),
      ((univ.filter (fun σ => (k σ, M σ) = ab)).card : ℝ) * g ab ≤
      ∑ ab ∈ (Ico 1 A) ×ˢ (range B), N ^ ab.1 * Real.exp (ε * ab.2) * g ab := by
    calc _ ≤ ∑ ab ∈ univ.image (fun σ => (k σ, M σ)), N ^ ab.1 * Real.exp (ε * ab.2) * g ab := by
          refine sum_le_sum fun ab _ => mul_le_mul_of_nonneg_right ?_ (hg0 ab)
          have e : univ.filter (fun σ => (k σ, M σ) = ab) =
              univ.filter (fun σ => k σ = ab.1 ∧ M σ = ab.2) := by
            ext σ; simp [Prod.ext_iff]
          rw [e]; exact hcard ab.1 ab.2
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun ab _ _ => by positivity
          intro ab hab
          obtain ⟨σ, -, rfl⟩ := mem_image.1 hab
          simp only [mem_product, mem_Ico, mem_range]
          refine ⟨⟨hk σ, ?_⟩, ?_⟩
          · have := le_sup (f := k) (mem_univ σ); omega
          · have := le_sup (f := M) (mem_univ σ); omega
  have step4 : ∑ ab ∈ (Ico 1 A) ×ˢ (range B), N ^ ab.1 * Real.exp (ε * ab.2) * g ab =
      (∑ a ∈ Ico 1 A, (N * q) ^ a) * (∑ b ∈ range B, x ^ b) * Z₀ := by
    rw [sum_product, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    have e : Real.exp (ε * b) * Real.exp (-(κ * b)) = x ^ b := by
      rw [hx, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    simp only [hg]
    rw [mul_pow]
    calc N ^ a * Real.exp (ε * ↑b) * (q ^ a * Real.exp (-(κ * ↑b)) * Z₀)
        = N ^ a * q ^ a * (Real.exp (ε * ↑b) * Real.exp (-(κ * ↑b))) * Z₀ := by ring
      _ = _ := by rw [e]
  have hgA : ∑ a ∈ Ico 1 A, (N * q) ^ a ≤ (N * q) ^ 1 / (1 - N * q) :=
    geom_sum_Ico_le_of_lt_one (mul_nonneg hN hq) hNq
  have hgB : ∑ b ∈ range B, x ^ b ≤ (1 - x)⁻¹ := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := B) hx0 hx1
    rw [range_eq_Ico]
    simpa using this
  have hA0 : 0 ≤ ∑ a ∈ Ico 1 A, (N * q) ^ a := sum_nonneg fun a _ => by positivity
  have hB0 : 0 ≤ ∑ b ∈ range B, x ^ b := sum_nonneg fun b _ => pow_nonneg hx0 _
  calc ∑ σ, β σ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = _ := step4
    _ ≤ (N * q / (1 - N * q)) * (1 - x)⁻¹ * Z₀ := by
        apply mul_le_mul_of_nonneg_right _ hZ₀
        rw [pow_one] at hgA
        exact mul_le_mul hgA hgB hB0 (div_nonneg (mul_nonneg hN hq) (by linarith))

/-- With `Nq ≤ 1/2` the §5 total is `O(q)`: arbitrarily small with the activity. -/
theorem count_total_small {Shp : Type*} [Fintype Shp] (k M : Shp → ℕ) (hk : ∀ σ, 1 ≤ k σ)
    {N q ε κ Z₀ : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q) (hNq : N * q ≤ 1 / 2) (hε : 0 ≤ ε)
    (hεκ : ε < κ) (hZ₀ : 0 ≤ Z₀)
    (hcard : ∀ a b : ℕ,
      ((univ.filter (fun σ => k σ = a ∧ M σ = b)).card : ℝ) ≤ N ^ a * Real.exp (ε * b))
    (β : Shp → ℝ) (hβ : ∀ σ, β σ ≤ q ^ (k σ) * Real.exp (-(κ * M σ)) * Z₀) :
    ∑ σ, β σ ≤ 2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹ * Z₀ := by
  have h := count_graded k M hk hN hq (by linarith) hε hεκ hZ₀ hcard β hβ
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) hZ₀)
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hN hq]
  · have : Real.exp (-(κ - ε)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact inv_nonneg.2 (by linarith)

/-- **Negative control** (the order constraint of R-G3/P2): with no gap between the per-length
loss and the rate (`ε = κ`), the length sum `Σ_{b<B} e^{εb} e^{−κb} = B` is unbounded. -/
theorem count_needs_gap (κ C : ℝ) :
    ∃ B : ℕ, C < ∑ b ∈ range B, Real.exp (κ * b) * Real.exp (-(κ * b)) := by
  refine ⟨⌈C⌉₊ + 1, ?_⟩
  have e : ∀ b : ℕ, Real.exp (κ * b) * Real.exp (-(κ * b)) = 1 := fun b => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [e, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  have := Nat.le_ceil C
  linarith

end CritFPTAS.SCGeom
