import CritFPTAS.SCForestDefsNodes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SC-FOREST node [CORE-ALT] `alt_mart` (obligation `scforest`, leaf)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:155` (v2),
`theorem alt_mart {d : ℕ} (hd : 2 ≤ d) : AltMartStmt d`, with the proposition `AltMartStmt` in the
sorry-free `SCForestDefsNodes.lean:323` (v2, sha256 `25dc9a09…`). Proved here as
`CritFPTAS.SCForest.N.alt_mart` (node-file convention, report §11.2; `may_assume` is empty) and as
`CritFPTAS.SCForest.alt_mart_proof` (same type, alias).

Source (forest.md §4, (F13) and the next two paragraphs): "`|H_j+𝔼_jH_{j+1}| ≤ Ce_j` … The sum of
the `e_j` is charged by the bounded nonnegative increment estimate `𝔼_j e^{−E_j} ≤ e^{−ce_j}`. For
either `Y=H_{j+1}` or `Y=H_{j+1}²`, the conditional log moment of `±θ(Y−𝔼_jY)` is bounded by
`Cθ²Var_jH_{j+1}` … Take `θ` sufficiently small. Sum the second inequality of (F13), telescope and
absorb this latter term. The sum of variances is therefore charged. The first inequality now gives a
charged bound for `|Σ_{j=1}^t H_j|`, since consecutive terms enter with the same sign."

## Proof

Write `x_j = X_j`, `m_j = 𝔼_j X_{j+1}`, `q_j = 𝔼_j X_{j+1}²`, `v_j = q_j − m_j²` (`alt_mart_var`),
`ē_j = 𝔼_j E_{j+1}`, `e_j = E_{j+1}` (read on the prefix of length `j+1`). Replace `C₀` by
`C = C₀ + 1 ≥ 1`.

1. **All rows** (`alt_mart_hyp_all`): off `live`, `x_j = 0` and `m_j = 0` (prefix-closedness), so
   `|x_j + m_j| ≤ C ē_j` holds at every row.
2. **Variance** (`alt_mart_var_row`): `v_j ≤ q_j − x_j² + 2Cē_j` (`x² − m² = (x−m)(x+m)`,
   `|x − m| ≤ 2`).
3. **Row moment bounds.** Bernstein on one letter (`alt_mart_bern`: `e^y ≤ 1 + y + y²` for
   `|y| ≤ 1`, Mathlib `Real.abs_exp_sub_one_sub_id_le`): `𝔼_j e^{aX_{j+1}} ≤ e^{a m_j + a² v_j}` for
   `|a| ≤ 1/2` (`alt_mart_rowX`), and `𝔼_j e^{−θX_{j+1}²} ≤ e^{−θ q_j + 4θ² v_j}` for `0 ≤ θ ≤ 1`
   (`alt_mart_rowX2`; `Var(f²) ≤ 𝔼(f² − m²)² ≤ 4 Var f` on `[-1,1]`).
4. **Four supermartingales** (exponential moment `≤ 1` at every horizon `T`):
   `alt_mart_L1` from `SCGreen.residue_class_lower` (range 1, `M = C`, `c = 1/2`: the `e_j` estimate
   `exp(Σ(ē_j/2 − e_j)/(2C))`); `alt_mart_L2 (±1/8)` and `alt_mart_L4 (1/8)` from
   `SCGreen.residue_comp_ineq` (range 1) with the row bounds of step 3.
5. **One charge** (`alt_mart_charge`): `Z = 1 + log(1 + Σ_{T ≤ min(N,n)} Σ_k e^{L_k(w|_T)})`; then
   `E e^Z ≤ e(1 + 4(min(N,n)+1)) ≤ (2n+2)^4` (`SCGreen.sum_mass_wpre`), and `L_k(w|_T) ≤ Z − 1`.
6. **Deterministic absorption** (`alt_mart_det`): with `θ = 1/8`, telescoping
   `Σ(q_j − x_j²) = Σ(q_j − x_{j+1}²) + x_t² − x_0²` and absorbing `Σv/2` gives
   `Σv ≤ 32Z + 2 + 4CΣē`; then `|Σ(x_{j+1} − m_j)| ≤ 20Z + 1/4 + CΣē/2`,
   `2Σ_{j≤t}x_j = Σ_{j<t}(x_j+m_j) + Σ_{j<t}(x_{j+1}−m_j) + x_0 + x_t`, and `Σē ≤ 4CZ + 2Σe`.
7. **Dead rows** (main theorem): `x_j = 0` for `j ≥ n`, so the sum up to `t` equals the sum up to
   `min(t, n)`, and `Σ_{j<min(t,n)} e_j ≤ Σ_{j<t} e_j`.

Constants (chosen from `C₀` only): `c = 1`, `C₁ = 4`, `C₂ = 3C² + 2C + 12` with `C = C₀ + 1`.

## Reused (exact names)

`CritFPTAS.SCGreen.residue_comp_ineq`, `CritFPTAS.SCGreen.residue_class_lower`,
`CritFPTAS.SCGreen.sum_mass_wpre` (sngreenFinal), `CritFPTAS.SCGreen.class_supermart_preVal_wpre`
(sngreenN_class_supermart), `CritFPTAS.SCGreen.compSum`, `preVal`, `wpre` (SCGreenDefs),
`CritFPTAS.condE`, `CritFPTAS.nomE` (ScaleDefs), `CritFPTAS.DeletionTree.avgL`, `am_avgL_add`,
`am_avgL_sub`, `am_avgL_smul`, `am_avgL_const`, `am_avgL_mono`, `am_avgL_nonneg`, `am_var_eq`,
`am_var_le` (AngularMax); Mathlib `Real.abs_exp_sub_one_sub_id_le`, `Real.add_one_le_exp`,
`Real.exp_one_lt_three`, `Real.le_log_iff_exp_le`, `Real.exp_log`, `Real.log_nonneg`,
`Finset.sum_range_sub`, `Finset.sum_range_succ`, `Finset.sum_range_succ'`, `Finset.sum_subset`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.abs_sum_le_sum_abs`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen DeletionTree

section altmart

variable {d : ℕ}

/-! ### The functionals -/

/-- The conditional variance `v_j = 𝔼_j X_{j+1}² − (𝔼_j X_{j+1})²`. -/
noncomputable def alt_mart_var (X : Fn d) : Fn d := fun t w =>
  condE (fun m w' => X m w' ^ 2) 1 t w - condE X 1 t w ^ 2

/-- The exponent of the `e_j`-supermartingale (`residue_class_lower`, range 1, `M = C`, `c = 1/2`). -/
noncomputable def alt_mart_L1 (C : ℝ) (E : Fn d) : Fn d := fun t u =>
  compSum 1 (fun m w' => -E m w') (fun s w' => -(1 / 2 * condE E 1 s w')) t u /
    ((((1 : ℕ) : ℝ) + 1) * C)

/-- The exponent of the supermartingale for `a(X_{j+1} − 𝔼_j X_{j+1})` with variance proxy
`a² v_j` (`residue_comp_ineq`, range 1). -/
noncomputable def alt_mart_L2 (a : ℝ) (X : Fn d) : Fn d := fun t u =>
  compSum 1 (fun m w' => a * X m w')
    (fun s w' => a * condE X 1 s w' + a ^ 2 * alt_mart_var X s w') t u / (((1 : ℕ) : ℝ) + 1)

/-- The exponent of the supermartingale for `θ(𝔼_j X_{j+1}² − X_{j+1}²)` with variance proxy
`4θ² v_j` (`residue_comp_ineq`, range 1). -/
noncomputable def alt_mart_L4 (θ : ℝ) (X : Fn d) : Fn d := fun t u =>
  compSum 1 (fun m w' => -θ * X m w' ^ 2)
    (fun s w' => -θ * condE (fun m w' => X m w' ^ 2) 1 s w' + 4 * θ ^ 2 * alt_mart_var X s w')
    t u / (((1 : ℕ) : ℝ) + 1)

/-! ### Letter averages -/

lemma alt_mart_condE_one (F : Fn d) (t : ℕ) (w : Word d t) :
    condE F 1 t w = avgL (fun ℓ => F (t + 1) (ext w ℓ)) := rfl

lemma alt_mart_avgL_abs_le (hd : 2 ≤ d) {f : Letter d → ℝ} {B : ℝ} (hf : ∀ ℓ, |f ℓ| ≤ B) :
    |avgL f| ≤ B := by
  rw [abs_le]
  constructor
  · have h := am_avgL_mono (f := fun _ => -B) (g := f) (fun ℓ => (abs_le.1 (hf ℓ)).1)
    rwa [am_avgL_const hd] at h
  · have h := am_avgL_mono (f := f) (g := fun _ => B) (fun ℓ => (abs_le.1 (hf ℓ)).2)
    rwa [am_avgL_const hd] at h

lemma alt_mart_avgL_lin (hd : 2 ≤ d) (α β γ : ℝ) (f g : Letter d → ℝ) :
    avgL (fun ℓ => α + β * f ℓ + γ * g ℓ) = α + β * avgL f + γ * avgL g := by
  rw [am_avgL_add (fun ℓ => α + β * f ℓ) (fun ℓ => γ * g ℓ),
    am_avgL_add (fun _ => α) (fun ℓ => β * f ℓ), am_avgL_const hd, am_avgL_smul, am_avgL_smul]

/-- **Bernstein on one letter**: if `|a (g − 𝔼g)| ≤ 1` then `𝔼 e^{ag} ≤ e^{a𝔼g + a² 𝔼(g − 𝔼g)²}`. -/
lemma alt_mart_bern (hd : 2 ≤ d) (g : Letter d → ℝ) (a : ℝ)
    (hg : ∀ ℓ, |a * (g ℓ - avgL g)| ≤ 1) :
    avgL (fun ℓ => Real.exp (a * g ℓ)) ≤
      Real.exp (a * avgL g + a ^ 2 * avgL (fun ℓ => (g ℓ - avgL g) ^ 2)) := by
  have key : ∀ ℓ, Real.exp (a * g ℓ) ≤
      Real.exp (a * avgL g) + (Real.exp (a * avgL g) * a) * (g ℓ - avgL g) +
        (Real.exp (a * avgL g) * a ^ 2) * (g ℓ - avgL g) ^ 2 := by
    intro ℓ
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hg ℓ))).2
    have e : Real.exp (a * g ℓ) = Real.exp (a * avgL g) * Real.exp (a * (g ℓ - avgL g)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have hp := Real.exp_pos (a * avgL g)
    have h2 : Real.exp (a * (g ℓ - avgL g)) ≤
        1 + a * (g ℓ - avgL g) + a ^ 2 * (g ℓ - avgL g) ^ 2 := by
      have : (a * (g ℓ - avgL g)) ^ 2 = a ^ 2 * (g ℓ - avgL g) ^ 2 := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hp.le
    linarith
  have hsub : avgL (fun ℓ => g ℓ - avgL g) = 0 := by
    rw [am_avgL_sub g (fun _ => avgL g), am_avgL_const hd, sub_self]
  calc avgL (fun ℓ => Real.exp (a * g ℓ))
      ≤ avgL (fun ℓ => Real.exp (a * avgL g) + (Real.exp (a * avgL g) * a) * (g ℓ - avgL g) +
          (Real.exp (a * avgL g) * a ^ 2) * (g ℓ - avgL g) ^ 2) := am_avgL_mono key
    _ = Real.exp (a * avgL g) * (1 + a ^ 2 * avgL (fun ℓ => (g ℓ - avgL g) ^ 2)) := by
        rw [alt_mart_avgL_lin hd _ _ _ (fun ℓ => g ℓ - avgL g) (fun ℓ => (g ℓ - avgL g) ^ 2),
          hsub]
        ring
    _ ≤ Real.exp (a * avgL g) * Real.exp (a ^ 2 * avgL (fun ℓ => (g ℓ - avgL g) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (a ^ 2 * avgL (fun ℓ => (g ℓ - avgL g) ^ 2))]
    _ = _ := (Real.exp_add _ _).symm

/-! ### Row bounds -/

/-- Row bound for `a X_{j+1}` (`|a| ≤ 1/2`, `|X| ≤ 1`). -/
lemma alt_mart_rowX (hd : 2 ≤ d) (X : Fn d) (hX : ∀ t (w : Word d t), |X t w| ≤ 1) {a : ℝ}
    (ha : |a| ≤ 1 / 2) (s : ℕ) (w : Word d s) :
    condE (fun m w' => Real.exp (a * X m w')) 1 s w ≤
      Real.exp (a * condE X 1 s w + a ^ 2 * alt_mart_var X s w) := by
  have hf : ∀ ℓ, |X (s + 1) (ext w ℓ)| ≤ 1 := fun ℓ => hX _ _
  have hμ := alt_mart_avgL_abs_le hd hf
  have hb := alt_mart_bern hd (fun ℓ => X (s + 1) (ext w ℓ)) a (fun ℓ => by
    have h1 : |X (s + 1) (ext w ℓ) - avgL (fun ℓ => X (s + 1) (ext w ℓ))| ≤ 2 := by
      rw [abs_le]
      have := abs_le.1 (hf ℓ)
      have := abs_le.1 hμ
      constructor <;> linarith
    rw [abs_mul]
    calc |a| * |X (s + 1) (ext w ℓ) - avgL (fun ℓ => X (s + 1) (ext w ℓ))| ≤ 1 / 2 * 2 :=
          mul_le_mul ha h1 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num)
  rw [am_var_eq hd] at hb
  exact hb

/-- Row bound for `−θ X_{j+1}²` (`0 ≤ θ ≤ 1`, `|X| ≤ 1`). -/
lemma alt_mart_rowX2 (hd : 2 ≤ d) (X : Fn d) (hX : ∀ t (w : Word d t), |X t w| ≤ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (s : ℕ) (w : Word d s) :
    condE (fun m w' => Real.exp (-θ * X m w' ^ 2)) 1 s w ≤
      Real.exp (-θ * condE (fun m w' => X m w' ^ 2) 1 s w + 4 * θ ^ 2 * alt_mart_var X s w) := by
  have hf : ∀ ℓ, |X (s + 1) (ext w ℓ)| ≤ 1 := fun ℓ => hX _ _
  have hμ := alt_mart_avgL_abs_le hd hf
  have hf2 : ∀ ℓ, |X (s + 1) (ext w ℓ) ^ 2| ≤ 1 := fun ℓ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf ℓ)
  have hμ2 := alt_mart_avgL_abs_le hd hf2
  have hμ20 : 0 ≤ avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hb := alt_mart_bern hd (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) (-θ) (fun ℓ => by
    have h1 : |X (s + 1) (ext w ℓ) ^ 2 - avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2)| ≤ 1 := by
      rw [abs_le]
      have := abs_le.1 (hf2 ℓ)
      have := abs_le.1 hμ2
      have := sq_nonneg (X (s + 1) (ext w ℓ))
      constructor <;> linarith
    rw [abs_mul, abs_neg, abs_of_nonneg hθ0]
    calc θ * |X (s + 1) (ext w ℓ) ^ 2 - avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2)| ≤ 1 * 1 :=
          mul_le_mul hθ h1 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num)
  refine hb.trans (Real.exp_le_exp.2 ?_)
  -- `Var(f²) ≤ 𝔼(f² − μ²)² ≤ 4 𝔼(f − μ)² = 4 v`
  set μ := avgL (fun ℓ => X (s + 1) (ext w ℓ)) with hμdef
  have h1 : avgL (fun ℓ => (X (s + 1) (ext w ℓ) ^ 2 - avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2)) ^ 2)
      ≤ avgL (fun ℓ => (X (s + 1) (ext w ℓ) ^ 2 - μ ^ 2) ^ 2) := by
    rw [am_var_eq hd (fun ℓ => X (s + 1) (ext w ℓ) ^ 2)]
    exact am_var_le hd _ _
  have h2 : avgL (fun ℓ => (X (s + 1) (ext w ℓ) ^ 2 - μ ^ 2) ^ 2) ≤
      avgL (fun ℓ => 4 * (X (s + 1) (ext w ℓ) - μ) ^ 2) := by
    refine am_avgL_mono fun ℓ => ?_
    have hx := abs_le.1 (hf ℓ)
    have hm := abs_le.1 hμ
    have h4 : (X (s + 1) (ext w ℓ) + μ) ^ 2 ≤ 4 := by nlinarith
    calc (X (s + 1) (ext w ℓ) ^ 2 - μ ^ 2) ^ 2
        = (X (s + 1) (ext w ℓ) - μ) ^ 2 * (X (s + 1) (ext w ℓ) + μ) ^ 2 := by ring
      _ ≤ (X (s + 1) (ext w ℓ) - μ) ^ 2 * 4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = 4 * (X (s + 1) (ext w ℓ) - μ) ^ 2 := by ring
  rw [am_avgL_smul, hμdef, am_var_eq hd] at h2
  have hv : alt_mart_var X s w = avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) - μ ^ 2 := rfl
  rw [hv, hμdef]
  have h3 := h1.trans h2
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h5 := mul_le_mul_of_nonneg_left h3 hθ2
  have e1 : (-θ) ^ 2 = θ ^ 2 := by ring
  rw [e1]
  show -θ * avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) + θ ^ 2 * avgL (fun ℓ =>
      (X (s + 1) (ext w ℓ) ^ 2 - avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2)) ^ 2) ≤
    -θ * avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) + 4 * θ ^ 2 *
      (avgL (fun ℓ => X (s + 1) (ext w ℓ) ^ 2) - avgL (fun ℓ => X (s + 1) (ext w ℓ)) ^ 2)
  rw [← hμdef] at h5 ⊢
  linarith

/-- **All rows**: off `live` both `X_j` and `𝔼_j X_{j+1}` vanish (prefix-closedness), so the first
inequality of (F13) holds at every row (with `C ≥ C₀`, `C ≥ 0`). -/
lemma alt_mart_hyp_all (hd : 2 ≤ d) (live : LiveP d)
    (hpc : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    (X E : Fn d) (hX0 : ∀ t (w : Word d t), ¬ live t w → X t w = 0)
    (hE0 : ∀ t (w : Word d t), 0 ≤ E t w) {C₀ C : ℝ} (hC : C₀ ≤ C) (hC0 : 0 ≤ C)
    (hXE : ∀ t (w : Word d t), live t w → |X t w + condE X 1 t w| ≤ C₀ * condE E 1 t w)
    (t : ℕ) (w : Word d t) :
    |X t w + condE X 1 t w| ≤ C * condE E 1 t w := by
  have heb : 0 ≤ condE E 1 t w := am_avgL_nonneg (fun ℓ => hE0 _ _)
  by_cases hl : live t w
  · exact (hXE t w hl).trans (mul_le_mul_of_nonneg_right hC heb)
  · have h1 : X t w = 0 := hX0 t w hl
    have h2 : condE X 1 t w = 0 := by
      rw [alt_mart_condE_one]
      have : (fun ℓ => X (t + 1) (ext w ℓ)) = fun _ => (0 : ℝ) :=
        funext fun ℓ => hX0 _ _ (fun h => hl (hpc t w ℓ h))
      rw [this, am_avgL_const hd]
    rw [h1, h2, add_zero, abs_zero]
    exact mul_nonneg hC0 heb

/-- **Variance** (the source's second inequality of (F13)):
`v_j ≤ 𝔼_j X_{j+1}² − X_j² + 2C ē_j`. -/
lemma alt_mart_var_row (hd : 2 ≤ d) (X E : Fn d) (hX : ∀ t (w : Word d t), |X t w| ≤ 1) {C : ℝ}
    (hall : ∀ t (w : Word d t), |X t w + condE X 1 t w| ≤ C * condE E 1 t w)
    (s : ℕ) (w : Word d s) :
    alt_mart_var X s w ≤ condE (fun m w' => X m w' ^ 2) 1 s w - X s w ^ 2 + 2 * C * condE E 1 s w := by
  have hμ : |condE X 1 s w| ≤ 1 := alt_mart_avgL_abs_le hd (fun ℓ => hX _ _)
  have hx := abs_le.1 (hX s w)
  have hm := abs_le.1 hμ
  have h1 := hall s w
  have h2 : |X s w - condE X 1 s w| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h3 : (X s w - condE X 1 s w) * (X s w + condE X 1 s w) ≤
      |X s w - condE X 1 s w| * |X s w + condE X 1 s w| := by
    rw [← abs_mul]; exact le_abs_self _
  have h4 : |X s w - condE X 1 s w| * |X s w + condE X 1 s w| ≤ 2 * (C * condE E 1 s w) :=
    mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  have e : X s w ^ 2 - condE X 1 s w ^ 2 =
      (X s w - condE X 1 s w) * (X s w + condE X 1 s w) := by ring
  unfold alt_mart_var
  nlinarith

/-! ### Prefix sums -/

/-- The compensated sum at horizon `t` of the prefix `w|_t`, written on `w`. -/
lemma alt_mart_compSum_wpre (Xf A : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) :
    compSum 1 Xf A t (wpre w t ht) = ∑ s ∈ range t, (preVal Xf w (s + 1) - preVal A w s) := by
  unfold compSum
  rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s + 1 ≤ t := by simp only [Finset.mem_range] at hs; omega
  rw [if_pos hs', class_supermart_preVal_wpre Xf w ht hs',
    class_supermart_preVal_wpre A w ht (by omega)]

lemma alt_mart_preVal_L1 (C : ℝ) (E : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) :
    preVal (alt_mart_L1 C E) w t = (∑ s ∈ range t, (-preVal E w (s + 1) -
      -(1 / 2 * preVal (condE E 1) w s))) / (2 * C) := by
  rw [show preVal (alt_mart_L1 C E) w t = alt_mart_L1 C E t (wpre w t ht) from dif_pos ht]
  unfold alt_mart_L1
  rw [alt_mart_compSum_wpre _ _ w ht, show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold preVal
  split_ifs <;> simp

lemma alt_mart_preVal_L2 (a : ℝ) (X : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) :
    preVal (alt_mart_L2 a X) w t = (a * ∑ s ∈ range t, (preVal X w (s + 1) - preVal (condE X 1) w s) -
      a ^ 2 * ∑ s ∈ range t, preVal (alt_mart_var X) w s) / 2 := by
  rw [show preVal (alt_mart_L2 a X) w t = alt_mart_L2 a X t (wpre w t ht) from dif_pos ht]
  unfold alt_mart_L2
  rw [alt_mart_compSum_wpre _ _ w ht, show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold preVal
  split_ifs <;> ring

lemma alt_mart_preVal_L4 (θ : ℝ) (X : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) :
    preVal (alt_mart_L4 θ X) w t =
      (θ * ∑ s ∈ range t, (preVal (condE (fun m w' => X m w' ^ 2) 1) w s - preVal X w (s + 1) ^ 2) -
        4 * θ ^ 2 * ∑ s ∈ range t, preVal (alt_mart_var X) w s) / 2 := by
  rw [show preVal (alt_mart_L4 θ X) w t = alt_mart_L4 θ X t (wpre w t ht) from dif_pos ht]
  unfold alt_mart_L4
  rw [alt_mart_compSum_wpre _ _ w ht, show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold preVal
  split_ifs <;> ring

/-! ### The charge -/

/-- The sum of the four exponentials over the prefixes of length `T ≤ K`. -/
noncomputable def alt_mart_S (L₁ L₂ L₃ L₄ : Fn d) (K : ℕ) {N : ℕ} (w : Word d N) : ℝ :=
  ∑ T ∈ range (K + 1), (Real.exp (preVal L₁ w T) + Real.exp (preVal L₂ w T) +
    Real.exp (preVal L₃ w T) + Real.exp (preVal L₄ w T))

lemma alt_mart_S_nonneg (L₁ L₂ L₃ L₄ : Fn d) (K : ℕ) {N : ℕ} (w : Word d N) :
    0 ≤ alt_mart_S L₁ L₂ L₃ L₄ K w :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Each exponent on a prefix of length `T ≤ K` is at most `log(1 + S)`. -/
lemma alt_mart_le_log (L₁ L₂ L₃ L₄ : Fn d) (K : ℕ) {N : ℕ} (w : Word d N) {T : ℕ} (hT : T ≤ K) :
    preVal L₁ w T ≤ Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w) ∧
    preVal L₂ w T ≤ Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w) ∧
    preVal L₃ w T ≤ Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w) ∧
    preVal L₄ w T ≤ Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w) := by
  have hpos : 0 < 1 + alt_mart_S L₁ L₂ L₃ L₄ K w := by
    have := alt_mart_S_nonneg L₁ L₂ L₃ L₄ K w; linarith
  have hmem : T ∈ range (K + 1) := Finset.mem_range.2 (by omega)
  have hterm : Real.exp (preVal L₁ w T) + Real.exp (preVal L₂ w T) + Real.exp (preVal L₃ w T) +
      Real.exp (preVal L₄ w T) ≤ alt_mart_S L₁ L₂ L₃ L₄ K w :=
    Finset.single_le_sum (f := fun T => Real.exp (preVal L₁ w T) + Real.exp (preVal L₂ w T) +
      Real.exp (preVal L₃ w T) + Real.exp (preVal L₄ w T)) (fun _ _ => by positivity) hmem
  have e1 := Real.exp_pos (preVal L₁ w T)
  have e2 := Real.exp_pos (preVal L₂ w T)
  have e3 := Real.exp_pos (preVal L₃ w T)
  have e4 := Real.exp_pos (preVal L₄ w T)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Real.le_log_iff_exp_le hpos] <;> linarith

/-- **One charge for four supermartingales** (forest.md line 3: "We may maximize over polynomially
many such charges by summing their exponential moments"). -/
lemma alt_mart_charge (hd : 2 ≤ d) (L₁ L₂ L₃ L₄ : Fn d)
    (h₁ : ∀ T, nomE (fun t u => Real.exp (L₁ t u)) T ≤ 1)
    (h₂ : ∀ T, nomE (fun t u => Real.exp (L₂ t u)) T ≤ 1)
    (h₃ : ∀ T, nomE (fun t u => Real.exp (L₃ t u)) T ≤ 1)
    (h₄ : ∀ T, nomE (fun t u => Real.exp (L₄ t u)) T ≤ 1)
    (N n K : ℕ) (hKN : K ≤ N) (hKn : K ≤ n) :
    IsCharge d N n 1 4 (fun w => 1 + Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w)) := by
  have hS0 := fun w : Word d N => alt_mart_S_nonneg L₁ L₂ L₃ L₄ K w
  refine ⟨fun w => ?_, ?_⟩
  · have := Real.log_nonneg (by linarith [hS0 w] : (1 : ℝ) ≤ 1 + alt_mart_S L₁ L₂ L₃ L₄ K w)
    linarith
  have hexp : ∀ w : Word d N, mass d N * Real.exp (1 * (1 + Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w))) =
      Real.exp 1 * (mass d N + mass d N * alt_mart_S L₁ L₂ L₃ L₄ K w) := by
    intro w
    rw [one_mul, Real.exp_add, Real.exp_log (by linarith [hS0 w])]
    ring
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hmarg : ∀ L : Fn d, (∀ T, nomE (fun t u => Real.exp (L t u)) T ≤ 1) → ∀ T ∈ range (K + 1),
      ∑ w : Word d N, mass d N * Real.exp (preVal L w T) ≤ 1 := by
    intro L hL T hT
    have hTN : T ≤ N := by simp only [Finset.mem_range] at hT; omega
    have e : ∀ w : Word d N, preVal L w T = L T (wpre w T hTN) := fun w => dif_pos hTN
    simp_rw [e]
    rw [sum_mass_wpre hd hTN (fun u => Real.exp (L T u))]
    exact hL T
  have hmass : ∑ w : Word d N, mass d N = 1 := by
    have := sum_mass_wpre hd (Nat.zero_le N) (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this]
    simp [mass]
  have hsum : ∑ w : Word d N, mass d N * alt_mart_S L₁ L₂ L₃ L₄ K w ≤ 4 * ((K : ℝ) + 1) := by
    unfold alt_mart_S
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ T ∈ range (K + 1), ∑ w : Word d N, mass d N * (Real.exp (preVal L₁ w T) +
          Real.exp (preVal L₂ w T) + Real.exp (preVal L₃ w T) + Real.exp (preVal L₄ w T))
        = ∑ T ∈ range (K + 1), ((∑ w : Word d N, mass d N * Real.exp (preVal L₁ w T)) +
            (∑ w : Word d N, mass d N * Real.exp (preVal L₂ w T)) +
            (∑ w : Word d N, mass d N * Real.exp (preVal L₃ w T)) +
            (∑ w : Word d N, mass d N * Real.exp (preVal L₄ w T))) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ ∑ _T ∈ range (K + 1), (4 : ℝ) := Finset.sum_le_sum fun T hT => by
          linarith [hmarg L₁ h₁ T hT, hmarg L₂ h₂ T hT, hmarg L₃ h₃ T hT, hmarg L₄ h₄ T hT]
      _ = 4 * ((K : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hmass]
  have hK : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he3 := Real.exp_one_lt_three
  have he0 := Real.exp_pos 1
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h16 : (2 * (n : ℝ) + 2) ^ 4 = 16 * ((n : ℝ) + 1) ^ 4 := by ring
  have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hA : 0 ≤ 1 + ∑ w : Word d N, mass d N * alt_mart_S L₁ L₂ L₃ L₄ K w := by
    have : 0 ≤ ∑ w : Word d N, mass d N * alt_mart_S L₁ L₂ L₃ L₄ K w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (by unfold mass; positivity) (hS0 w)
    linarith
  calc Real.exp 1 * (1 + ∑ w : Word d N, mass d N * alt_mart_S L₁ L₂ L₃ L₄ K w)
      ≤ 3 * (1 + 4 * ((K : ℝ) + 1)) := by
        refine mul_le_mul he3.le (by linarith) hA (by norm_num)
    _ ≤ (2 * (n : ℝ) + 2) ^ 4 := by rw [h16]; nlinarith

/-! ### Deterministic absorption -/

/-- **Telescope and absorb** (forest.md §4: "Take `θ` sufficiently small. Sum the second inequality
of (F13), telescope and absorb this latter term"), on real sequences, with `θ = 1/8`. -/
lemma alt_mart_det {C Z : ℝ} (hC : 1 ≤ C) (hZ : 0 ≤ Z) (t : ℕ) (x m q v eb e : ℕ → ℝ)
    (hx : ∀ j, |x j| ≤ 1) (he : ∀ j, 0 ≤ e j)
    (hv : ∀ j, v j ≤ q j - x j ^ 2 + 2 * C * eb j)
    (hh : ∀ j, |x j + m j| ≤ C * eb j)
    (h1 : (∑ s ∈ range t, (-e s - -(1 / 2 * eb s))) / (2 * C) ≤ Z)
    (h2 : ((1 / 8) * ∑ s ∈ range t, (x (s + 1) - m s) - (1 / 8) ^ 2 * ∑ s ∈ range t, v s) / 2 ≤ Z)
    (h3 : (-(1 / 8) * ∑ s ∈ range t, (x (s + 1) - m s) - (-(1 / 8)) ^ 2 * ∑ s ∈ range t, v s) / 2
      ≤ Z)
    (h4 : ((1 / 8) * ∑ s ∈ range t, (q s - x (s + 1) ^ 2) - 4 * (1 / 8) ^ 2 * ∑ s ∈ range t, v s)
      / 2 ≤ Z) :
    |∑ j ∈ range (t + 1), x j| ≤ (3 * C ^ 2 + 2 * C + 12) * (1 + Z + ∑ s ∈ range t, e s) := by
  have hSe : 0 ≤ ∑ s ∈ range t, e s := Finset.sum_nonneg fun j _ => he j
  have hC0 : (0 : ℝ) < C := by linarith
  -- (1) the `e_j` estimate
  have e1 : ∑ s ∈ range t, (-e s - -(1 / 2 * eb s)) =
      (∑ s ∈ range t, eb s) / 2 - ∑ s ∈ range t, e s := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hSeb : ∑ s ∈ range t, eb s ≤ 4 * C * Z + 2 * ∑ s ∈ range t, e s := by
    rw [e1, div_le_iff₀ (by positivity)] at h1
    linarith
  -- (2) telescope the variance bound
  have tel : ∑ s ∈ range t, (q s - x s ^ 2) =
      ∑ s ∈ range t, (q s - x (s + 1) ^ 2) + (x t ^ 2 - x 0 ^ 2) := by
    rw [← Finset.sum_range_sub (fun j => x j ^ 2) t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hvsum : ∑ s ∈ range t, v s ≤ ∑ s ∈ range t, (q s - x s ^ 2) + 2 * C * ∑ s ∈ range t, eb s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hv s
  have hxt2 : x t ^ 2 ≤ 1 := by
    have := hx t
    rw [← sq_abs]; nlinarith [abs_nonneg (x t)]
  have hx02 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have hSv : ∑ s ∈ range t, v s ≤ 32 * Z + 2 + 4 * C * ∑ s ∈ range t, eb s := by
    nlinarith
  -- (3) the martingale part
  have hD1 : ∑ s ∈ range t, (x (s + 1) - m s) ≤ 16 * Z + (∑ s ∈ range t, v s) / 8 := by
    nlinarith
  have hD2 : -∑ s ∈ range t, (x (s + 1) - m s) ≤ 16 * Z + (∑ s ∈ range t, v s) / 8 := by
    nlinarith
  -- (4) pairs of consecutive terms
  have pair : 2 * ∑ j ∈ range (t + 1), x j =
      ∑ s ∈ range t, (x s + m s) + ∑ s ∈ range t, (x (s + 1) - m s) + x 0 + x t := by
    have a1 := Finset.sum_range_succ x t
    have a2 := Finset.sum_range_succ' x t
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hpair : |∑ s ∈ range t, (x s + m s)| ≤ C * ∑ s ∈ range t, eb s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hh s
  have hx0 := abs_le.1 (hx 0)
  have hxt := abs_le.1 (hx t)
  have hp := abs_le.1 hpair
  have hCeb := mul_le_mul_of_nonneg_left hSeb (by linarith : (0 : ℝ) ≤ C)
  have hCZ : 0 ≤ C * Z := mul_nonneg hC0.le hZ
  have hC2Z : 0 ≤ C ^ 2 * Z := mul_nonneg (sq_nonneg C) hZ
  have hCSe : 0 ≤ C * ∑ s ∈ range t, e s := mul_nonneg hC0.le hSe
  have hC2Se : 0 ≤ C ^ 2 * ∑ s ∈ range t, e s := mul_nonneg (sq_nonneg C) hSe
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The node -/

/-- **[CORE-ALT] The alternating martingale lemma** (forest.md §4, (F13): "`|H_j+𝔼_jH_{j+1}| ≤ Ce_j`
… The sum of the `e_j` is charged by the bounded nonnegative increment estimate … The sum of variances
is therefore charged. The first inequality now gives a charged bound for `|Σ_{j=1}^t H_j|`, since
consecutive terms enter with the same sign."). Node-file form (report §11.2): frozen binders and
conclusion of `SCForestNodes.lean:155` verbatim; no `may_assume`. -/
theorem alt_mart {d : ℕ} (hd : 2 ≤ d) : AltMartStmt d := by
  intro C₀ hC₀
  refine ⟨1, 4, 3 * (C₀ + 1) ^ 2 + 2 * (C₀ + 1) + 12, one_pos, by positivity, ?_⟩
  intro live hpc n hn X E hX hX0 hE hXE N
  have hC1 : (1 : ℝ) ≤ C₀ + 1 := by linarith
  have hall := alt_mart_hyp_all hd live hpc X E hX0 (fun t w => (hE t w).1)
    (by linarith : C₀ ≤ C₀ + 1) (by linarith) hXE
  -- the four supermartingales
  have hc : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    have h := Real.add_one_le_exp 1
    have e : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hpos := Real.exp_pos 1
    rw [e]
    have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; norm_num; linarith
    linarith
  have h₁ : ∀ T, nomE (fun t u => Real.exp (alt_mart_L1 (C₀ + 1) E t u)) T ≤ 1 := fun T =>
    residue_class_lower hd 1 (by linarith : (0 : ℝ) < C₀ + 1) E (condE E 1)
      (fun m w => (hE m w).1) (fun m w => (hE m w).2.trans (by linarith))
      (fun s w => am_avgL_nonneg fun ℓ => (hE _ _).1) (fun s w => le_rfl) hc T
  have h₂ : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ T, nomE (fun t u => Real.exp (alt_mart_L2 a X t u)) T ≤ 1 :=
    fun a ha T => residue_comp_ineq hd 1 (fun m w' => a * X m w')
      (fun s w' => a * condE X 1 s w' + a ^ 2 * alt_mart_var X s w')
      (fun s w => alt_mart_rowX hd X hX ha s w) T
  have h₄ : ∀ T, nomE (fun t u => Real.exp (alt_mart_L4 (1 / 8) X t u)) T ≤ 1 := fun T =>
    residue_comp_ineq hd 1 (fun m w' => -(1 / 8) * X m w' ^ 2)
      (fun s w' => -(1 / 8) * condE (fun m w' => X m w' ^ 2) 1 s w' +
        4 * (1 / 8) ^ 2 * alt_mart_var X s w')
      (fun s w => alt_mart_rowX2 hd X hX (by norm_num) (by norm_num) s w) T
  have hθp : |(1 / 8 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hθm : |(-(1 / 8) : ℝ)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  set L₁ := alt_mart_L1 (C₀ + 1) E
  set L₂ := alt_mart_L2 (1 / 8) X
  set L₃ := alt_mart_L2 (-(1 / 8)) X
  set L₄ := alt_mart_L4 (1 / 8) X
  set K := min N n with hKdef
  refine ⟨_, alt_mart_charge hd L₁ L₂ L₃ L₄ h₁ (h₂ _ hθp) (h₂ _ hθm) h₄ N n K
    (min_le_left _ _) (min_le_right _ _), ?_⟩
  intro w t ht
  -- dead rows: reduce to `t' = min t n`
  set t' := min t n with ht'def
  have ht'N : t' ≤ N := (min_le_left t n).trans ht
  have ht'K : t' ≤ K := le_min ht'N (min_le_right t n)
  have hxdead : ∀ j, n ≤ j → preVal X w j = 0 := by
    intro j hj
    unfold preVal
    split_ifs with h
    · exact hX0 j _ (fun hl => by have := hn j _ hl; omega)
    · rfl
  have hred : ∑ j ∈ range (t + 1), preVal X w j = ∑ j ∈ range (t' + 1), preVal X w j := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => ?_
    simp only [Finset.mem_range] at hj hj'
    exact hxdead j (by omega)
  have hEred : ∑ j ∈ range t', preVal E w (j + 1) ≤ ∑ j ∈ range t, preVal E w (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (min_le_left t n))
      fun j _ _ => by unfold preVal; split_ifs <;> simp [(hE _ _).1]
  -- the four exponents on the prefix of length `t'`
  obtain ⟨b₁, b₂, b₃, b₄⟩ := alt_mart_le_log L₁ L₂ L₃ L₄ K w ht'K
  rw [alt_mart_preVal_L1 _ _ w ht'N] at b₁
  rw [alt_mart_preVal_L2 _ _ w ht'N] at b₂ b₃
  rw [alt_mart_preVal_L4 _ _ w ht'N] at b₄
  have hZ0 : 0 ≤ Real.log (1 + alt_mart_S L₁ L₂ L₃ L₄ K w) :=
    Real.log_nonneg (by linarith [alt_mart_S_nonneg L₁ L₂ L₃ L₄ K w])
  -- row facts on the sequences
  have rx : ∀ j, |preVal X w j| ≤ 1 := fun j => by
    unfold preVal; split_ifs
    · exact hX _ _
    · simp
  have re : ∀ j, 0 ≤ preVal E w (j + 1) := fun j => by
    unfold preVal; split_ifs
    · exact (hE _ _).1
    · exact le_rfl
  have rv : ∀ j, preVal (alt_mart_var X) w j ≤ preVal (condE (fun m w' => X m w' ^ 2) 1) w j -
      preVal X w j ^ 2 + 2 * (C₀ + 1) * preVal (condE E 1) w j := fun j => by
    unfold preVal; split_ifs
    · exact alt_mart_var_row hd X E hX hall _ _
    · simp
  have rh : ∀ j, |preVal X w j + preVal (condE X 1) w j| ≤ (C₀ + 1) * preVal (condE E 1) w j :=
    fun j => by
      unfold preVal; split_ifs
      · exact hall _ _
      · simp
  have key := alt_mart_det hC1 hZ0 t' (fun j => preVal X w j) (fun j => preVal (condE X 1) w j)
    (fun j => preVal (condE (fun m w' => X m w' ^ 2) 1) w j) (fun j => preVal (alt_mart_var X) w j)
    (fun j => preVal (condE E 1) w j) (fun j => preVal E w (j + 1)) rx re rv rh
    b₁ b₂ b₃ b₄
  rw [hred]
  have hC2 : (0 : ℝ) ≤ 3 * (C₀ + 1) ^ 2 + 2 * (C₀ + 1) + 12 := by positivity
  refine key.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC2
  linarith

end altmart

end N

/-- **[CORE-ALT]** under the name requested by the round-1 task (same type as the frozen
`SCForestNodes.alt_mart`). -/
theorem alt_mart_proof {d : ℕ} (hd : 2 ≤ d) : AltMartStmt d := N.alt_mart hd

end SCForest
end CritFPTAS
