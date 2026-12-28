import CritFPTAS.LearnerAlg
import CriticalCounting.Ising.Cost.TimeM
import Mathlib.NumberTheory.Real.Irrational

/-!
# Milestone A, layer 1: finite rational representations at a fixed view radius

Design: `formalization/reports/ALG-DESIGN.md` §1; audit `GAPS.md` P16 (rule 3: approximants come
from a restricted class with explicit size).  Revised after the non-vacuity review of 2026-12-22.

## Why everything here carries a fixed view radius `ρ`

`IsContactReading` (IntegDefs) quantifies the view radius **existentially** (`∃ r`), so the gauge
ball `InGauge P N` contains readings of *every* radius.  A procedure, on the other hand, manipulates
data indexed by one finite view type `BallView d ρ`.  The review proved (now
`CritFPTAS.AlgVac.not_linOracleSpecAll`, ported from its scratch `VacLinR`) that a linear-oracle spec
whose optimum ranges over the all-radius ball cannot be met by radius-`ρ` outputs, for any `ρ`: on a
path problem whose two first moves have equal radius-`ρ` views, a radius-`(ρ+1)` reading beats every
radius-`ρ` reading by a constant (`AlgVac.optAt_lt_optAll`).  The source (algorithm.md §2) has **one fixed radius** for the public tables.  So the
procedure layer, its specifications and the learner it feeds all live on the radius-`ρ` ball:

* `IsContactReadingAt P ρ g` — a contact reading **of radius exactly `ρ`** (any finite enlarged
  alphabet, any real inner-product space, real data), `InGaugeAt P ρ N f` its absolute-weight
  mixtures, `feasKAt P ρ R` the product of two such balls.  `InGaugeAt.inGauge`: it is a subset of
  the all-radius ball, so everything proved for `InGaugeAt` is about honest gauge functions.

## Representations (data)

* `CPRep d ρ k` — a **rational contact product**: width `r`, one rational `r × r` matrix and one
  rational law weight per (radius-`ρ` view, raw letter, outcome `a : Fin (k+1)`), rational
  endpoints.  The outcome alphabet `Fin (k+1)` is **nonempty**: with an empty alphabet every live
  step is the zero map and every representation is a rational multiple of `δ_∅`, a degenerate class
  in which compression is trivial (review finding on `k = 0`).  `CPRep.eval_oneRep`: the class
  contains the constant function `1`, which is not a multiple of `δ_∅`.
* `CPRep.Admissible` — Euclidean operator norms `≤ 1` (`IsContrQ`), endpoint norms `≤ 1`, the law a
  sub-probability law (Props over `ℝ`).
* `CPRep.eval P c : Fn d` — `⟨v, localAgg P ρ u M law t w⟩` in `EuclideanSpace ℝ (Fin r)`.
* `MixRep d ρ k` — finitely many (rational coefficient, `CPRep`); `gauge = Σ |coef|`,
  `eval = Σ coef · eval`, `rootVal` (the rational root value, `eval_root`), `scale`, `append`.
* `CPRep.size`, `MixRep.size` — widths, number of terms and the bit lengths (`sizeQ`) of every
  stored rational.  A size bound bounds widths, term counts and bit lengths (`width_le_size`,
  `len_le_size`, `sizeQ_coef_le_size`); `size_append`, `size_scale_le` control the algebra.

## Results

* (a) `MixRep.inGaugeAt_eval`: an admissible representation of gauge `≤ N` evaluates into
  `InGaugeAt P ρ N` (hence into `InGauge P N`).
* (b) The exact converse is **false**: `inGaugeAt_not_represented` — `(√2/2)·δ_∅` lies in
  `InGaugeAt P ρ 1` for every `ρ`, but no representation of any width, radius or alphabet evaluates
  to it (`MixRep.eval_root_rat`: root values of rational representations are rational).  Only (a)
  is used downstream; the procedures' *comparison class* stays the real radius-`ρ` ball, and their
  outputs are pushed into it by (a).
* Gauge scaling: `inGaugeAt_iff_inv_smul`, `mem_feasKAt_iff_inv_smul`, `smul_mem_feasKAt`;
  convexity `feasKAt_mix`; `zero_mem_feasKAt`.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

/-! ## Contact readings and gauge balls of a fixed radius -/

section RadiusBall

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- `g` is a **contact reading of radius `ρ`**: the reading of one radius-`ρ` local contraction
product (finite enlarged alphabet, any real inner-product space, endpoints of norm `≤ 1`, contraction
read matrices, sub-probability law), exactly as in `IsContactReading` but with the radius fixed. -/
def IsContactReadingAt (P : DirectedProblem V d) (ρ : ℕ) (g : Fn d) : Prop :=
  ∃ (α E : Type) (_ : Fintype α) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (u v : E) (M : BallView d ρ → Letter d → α → E →L[ℝ] E) (law : BallView d ρ → Letter d → α → ℝ),
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ view ℓ a, ‖M view ℓ a‖ ≤ 1) ∧
    (∀ view ℓ, (∀ a, 0 ≤ law view ℓ a) ∧ ∑ a, law view ℓ a ≤ 1) ∧
    ∀ t (w : Word d t), g t w = ⟪v, localAgg P ρ u M law t w⟫

/-- `f` has **gauge at most `N` at radius `ρ`**: an absolute-weight mixture of radius-`ρ` contact
readings. -/
def InGaugeAt (P : DirectedProblem V d) (ρ : ℕ) (N : ℝ) (f : Fn d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → Fn d),
    (∑ i, |c i| ≤ N) ∧ (∀ i, IsContactReadingAt P ρ (g i)) ∧
      ∀ t (w : Word d t), f t w = ∑ i, c i * g i t w

/-- **The radius-`ρ` feasible set**: both components in the radius-`ρ` gauge ball of radius `R`. -/
def feasKAt (P : DirectedProblem V d) (ρ : ℕ) (R : ℝ) : Set (LState d) :=
  {x | InGaugeAt P ρ R x.1 ∧ InGaugeAt P ρ R x.2}

theorem IsContactReadingAt.isContactReading {P : DirectedProblem V d} {ρ : ℕ} {g : Fn d}
    (h : IsContactReadingAt P ρ g) : IsContactReading P g := by
  obtain ⟨α, E, hα, hE, hI, u, v, M, law, hu, hv, hM, hlaw, hg⟩ := h
  exact ⟨ρ, α, E, hα, hE, hI, u, v, M, law, hu, hv, hM, hlaw, hg⟩

/-- The radius-`ρ` ball lies in the all-radius ball. -/
theorem InGaugeAt.inGauge {P : DirectedProblem V d} {ρ : ℕ} {N : ℝ} {f : Fn d}
    (h : InGaugeAt P ρ N f) : InGauge P N f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc, fun i => (hg i).isContactReading, hf⟩

theorem feasKAt_subset (P : DirectedProblem V d) (ρ : ℕ) (R : ℝ) :
    feasKAt P ρ R ⊆ feasK P R := fun _ hx => ⟨hx.1.inGauge, hx.2.inGauge⟩

theorem IsContactReadingAt.inGaugeAt_one {P : DirectedProblem V d} {ρ : ℕ} {g : Fn d}
    (h : IsContactReadingAt P ρ g) : InGaugeAt P ρ 1 g := by
  refine ⟨PUnit, inferInstance, fun _ => 1, fun _ => g, ?_, fun _ => h, ?_⟩
  · simp
  · intro t w; simp

theorem inGaugeAt_zero (P : DirectedProblem V d) (ρ : ℕ) : InGaugeAt P ρ 0 (fun _ _ => 0) := by
  refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, ?_, ?_, ?_⟩
  · simp
  · exact fun i => i.elim
  · intro t w; simp

theorem InGaugeAt.mono {P : DirectedProblem V d} {ρ : ℕ} {N N' : ℝ} {f : Fn d}
    (h : InGaugeAt P ρ N f) (hNN : N ≤ N') : InGaugeAt P ρ N' f := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  exact ⟨ι, hι, c, g, hc.trans hNN, hg, hf⟩

theorem InGaugeAt.lin_comb {P : DirectedProblem V d} {ρ : ℕ} {R R' : ℝ} {f g : Fn d}
    (hf : InGaugeAt P ρ R f) (hg : InGaugeAt P ρ R' g) (α β : ℝ) :
    InGaugeAt P ρ (|α| * R + |β| * R') (α • f + β • g) := by
  obtain ⟨ι, hι, c, gf, hc, hgf, hfe⟩ := hf
  obtain ⟨ι', hι', c', gg, hc', hgg, hge⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim (fun i => α * c i) (fun j => β * c' j),
    Sum.elim gf gg, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, abs_mul, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg α))
      (mul_le_mul_of_nonneg_left hc' (abs_nonneg β))
  · rintro (i | j)
    · exact hgf i
    · exact hgg j
  · intro t w
    rw [Fintype.sum_sum_type]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfe, hge, Sum.elim_inl, Sum.elim_inr,
      Finset.mul_sum, mul_assoc]

theorem InGaugeAt.convex_comb {P : DirectedProblem V d} {ρ : ℕ} {R : ℝ} {f g : Fn d}
    (hf : InGaugeAt P ρ R f) (hg : InGaugeAt P ρ R g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    InGaugeAt P ρ R ((1 - θ) • f + θ • g) := by
  have h := hf.lin_comb hg (1 - θ) θ
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ), abs_of_nonneg h0,
    show (1 - θ) * R + θ * R = R by ring] at h

theorem InGaugeAt.smul {P : DirectedProblem V d} {ρ : ℕ} {N : ℝ} {f : Fn d}
    (h : InGaugeAt P ρ N f) (a : ℝ) : InGaugeAt P ρ (|a| * N) (a • f) := by
  obtain ⟨ι, hι, c, g, hc, hg, hf⟩ := h
  refine ⟨ι, hι, fun i => a * c i, g, ?_, hg, ?_⟩
  · simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg a)
  · intro t w
    simp only [Pi.smul_apply, smul_eq_mul, hf, Finset.mul_sum, mul_assoc]

/-- **Gauge scaling** at radius `ρ`: for `R > 0`, `f` has gauge `≤ R` iff `R⁻¹ f` has gauge
`≤ 1`. -/
theorem inGaugeAt_iff_inv_smul {P : DirectedProblem V d} {ρ : ℕ} {R : ℝ} (hR : 0 < R) {f : Fn d} :
    InGaugeAt P ρ R f ↔ InGaugeAt P ρ 1 (R⁻¹ • f) := by
  constructor
  · intro h
    have := h.smul R⁻¹
    rwa [abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne'] at this
  · intro h
    have := h.smul R
    rwa [abs_of_pos hR, mul_one, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at this

theorem mem_feasKAt_iff_inv_smul {P : DirectedProblem V d} {ρ : ℕ} {R : ℝ} (hR : 0 < R)
    {x : LState d} : x ∈ feasKAt P ρ R ↔ R⁻¹ • x ∈ feasKAt P ρ 1 := by
  simp only [feasKAt, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, inGaugeAt_iff_inv_smul hR]

theorem smul_mem_feasKAt {P : DirectedProblem V d} {ρ : ℕ} {R : ℝ} (hR : 0 < R) {y : LState d}
    (hy : y ∈ feasKAt P ρ 1) : R • y ∈ feasKAt P ρ R := by
  rw [mem_feasKAt_iff_inv_smul hR, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  exact hy

theorem zero_mem_feasKAt (P : DirectedProblem V d) (ρ : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (0 : LState d) ∈ feasKAt P ρ R :=
  ⟨(inGaugeAt_zero P ρ).mono hR, (inGaugeAt_zero P ρ).mono hR⟩

theorem feasKAt_mix {P : DirectedProblem V d} {ρ : ℕ} {R : ℝ} {x y : LState d}
    (hx : x ∈ feasKAt P ρ R) (hy : y ∈ feasKAt P ρ R) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • x + θ • y ∈ feasKAt P ρ R := by
  obtain ⟨hxa, hxv⟩ := hx
  obtain ⟨hya, hyv⟩ := hy
  refine ⟨?_, ?_⟩
  · simpa only [Prod.fst_add, Prod.smul_fst] using hxa.convex_comb hya h0 h1
  · simpa only [Prod.snd_add, Prod.smul_snd] using hxv.convex_comb hyv h0 h1

end RadiusBall

/-! ## Rational vectors and matrices as Euclidean objects -/

section Euclid

variable {r : ℕ}

/-- A rational vector, as a vector of `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def ratVec (x : Fin r → ℚ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

/-- A rational matrix, as a continuous linear operator on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def ratOp (A : Matrix (Fin r) (Fin r) ℚ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (fun q : ℚ => (q : ℝ))))

/-- A rational matrix is a **contraction** of `EuclideanSpace ℝ (Fin r)` (operator norm `≤ 1`,
stated pointwise). -/
def IsContrQ (A : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin r), ‖ratOp A x‖ ≤ ‖x‖

theorem IsContrQ.norm_le {A : Matrix (Fin r) (Fin r) ℚ} (h : IsContrQ A) : ‖ratOp A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using h x

theorem ratOp_zero : ratOp (0 : Matrix (Fin r) (Fin r) ℚ) = 0 := by
  ext x : 1
  simp [ratOp]

theorem isContrQ_zero : IsContrQ (0 : Matrix (Fin r) (Fin r) ℚ) := fun x => by
  simp [ratOp_zero]

theorem ratOp_one : ratOp (1 : Matrix (Fin r) (Fin r) ℚ) = ContinuousLinearMap.id ℝ _ := by
  ext x : 1
  simp [ratOp]

theorem isContrQ_one : IsContrQ (1 : Matrix (Fin r) (Fin r) ℚ) := fun x => by
  simp [ratOp_one]

/-- The Euclidean inner product of two rational vectors is the cast of their rational dot
product. -/
theorem inner_ratVec (x y : Fin r → ℚ) :
    ⟪ratVec x, ratVec y⟫ = ((∑ i, x i * y i : ℚ) : ℝ) := by
  rw [ratVec, ratVec, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Euclid

/-! ## Rational contact products -/

/-- **A rational contact product** of width `r`, view radius `ρ`, enlarged (outcome) alphabet
`Fin (k+1)` (nonempty): one rational matrix and one rational law weight per (radius-`ρ` view, raw
letter, outcome), and rational endpoints. -/
structure CPRep (d ρ k : ℕ) where
  /-- the width -/
  r : ℕ
  /-- the read matrices, indexed by (view, raw letter, outcome) -/
  M : BallView d ρ → Letter d → Fin (k + 1) → Matrix (Fin r) (Fin r) ℚ
  /-- the draw law, indexed by (view, raw letter, outcome) -/
  law : BallView d ρ → Letter d → Fin (k + 1) → ℚ
  /-- the start vector -/
  u : Fin r → ℚ
  /-- the readout vector -/
  v : Fin r → ℚ

namespace CPRep

variable {d ρ k : ℕ}

/-- **Admissibility** (the conditions of `IsContactReadingAt`, over `ℝ`): endpoint Euclidean norms
`≤ 1`, every read matrix a Euclidean contraction, the law a sub-probability law. -/
def Admissible (c : CPRep d ρ k) : Prop :=
  ‖ratVec c.u‖ ≤ 1 ∧ ‖ratVec c.v‖ ≤ 1 ∧ (∀ view ℓ a, IsContrQ (c.M view ℓ a)) ∧
    ∀ view ℓ, (∀ a, 0 ≤ c.law view ℓ a) ∧ ∑ a, c.law view ℓ a ≤ 1

/-- The read operators of `c` on `EuclideanSpace ℝ (Fin c.r)`. -/
noncomputable def ops (c : CPRep d ρ k) :
    BallView d ρ → Letter d → Fin (k + 1) →
      EuclideanSpace ℝ (Fin c.r) →L[ℝ] EuclideanSpace ℝ (Fin c.r) :=
  fun view ℓ a => ratOp (c.M view ℓ a)

/-- The draw law of `c`, cast to `ℝ`. -/
noncomputable def lawR (c : CPRep d ρ k) : BallView d ρ → Letter d → Fin (k + 1) → ℝ :=
  fun view ℓ a => (c.law view ℓ a : ℝ)

/-- **The function on histories represented by `c`** on the directed problem `P`:
`⟨v, localAgg P ρ u M law t w⟩` with `E = EuclideanSpace ℝ (Fin r)`. -/
noncomputable def eval {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (c : CPRep d ρ k) :
    Fn d :=
  fun t w => ⟪ratVec c.v, localAgg P ρ (ratVec c.u) c.ops c.lawR t w⟫

/-- **(a), one product.**  An admissible rational contact product evaluates to a radius-`ρ`
contact reading. -/
theorem isContactReadingAt_eval {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    (c : CPRep d ρ k) (hc : c.Admissible) : IsContactReadingAt P ρ (c.eval P) := by
  obtain ⟨hu, hv, hM, hlaw⟩ := hc
  refine ⟨Fin (k + 1), EuclideanSpace ℝ (Fin c.r), inferInstance, inferInstance, inferInstance,
    ratVec c.u, ratVec c.v, c.ops, c.lawR, hu, hv, fun view ℓ a => (hM view ℓ a).norm_le,
    fun view ℓ => ⟨fun a => ?_, ?_⟩, fun t w => rfl⟩
  · simp only [lawR]
    exact_mod_cast (hlaw view ℓ).1 a
  · simp only [lawR]
    exact_mod_cast (hlaw view ℓ).2

/-- The root value of a rational contact product is the rational number `v · u`. -/
theorem eval_root {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (c : CPRep d ρ k) :
    c.eval P 0 (hroot d) = ((∑ i, c.v i * c.u i : ℚ) : ℝ) := by
  show ⟪ratVec c.v, ratVec c.u⟫ = _
  exact inner_ratVec _ _

/-- **Size**: the width plus the bit lengths of every stored rational (all matrix entries and law
weights over all views, letters and outcomes, and both endpoints). -/
def size (c : CPRep d ρ k) : ℕ :=
  c.r + ∑ view, ∑ ℓ, ∑ a, (sizeQ (c.law view ℓ a) + ∑ i, ∑ j, sizeQ (c.M view ℓ a i j)) +
    ∑ i, (sizeQ (c.u i) + sizeQ (c.v i))

theorem r_le_size (c : CPRep d ρ k) : c.r ≤ c.size := by
  unfold size; omega

/-- The trivial product of width `0` (it evaluates to `0`). -/
def triv : CPRep d ρ k := ⟨0, fun _ _ _ => 0, fun _ _ _ => 0, Fin.elim0, Fin.elim0⟩

theorem triv_admissible : (triv : CPRep d ρ k).Admissible := by
  refine ⟨?_, ?_, fun _ _ _ => isContrQ_zero, fun _ _ => ⟨fun _ => le_rfl, by simp [triv]⟩⟩
  · show ‖ratVec (r := 0) Fin.elim0‖ ≤ 1
    rw [Subsingleton.elim (ratVec (r := 0) Fin.elim0) 0, norm_zero]; exact zero_le_one
  · show ‖ratVec (r := 0) Fin.elim0‖ ≤ 1
    rw [Subsingleton.elim (ratVec (r := 0) Fin.elim0) 0, norm_zero]; exact zero_le_one

theorem norm_ratVec_one : ‖ratVec (fun _ : Fin 1 => (1 : ℚ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [ratVec]

/-- The root product of width `1`: `u = v = 1`, zero matrices and zero law; it evaluates to the
root indicator `δ_∅` (`eval_rootRep`). -/
def rootRep : CPRep d ρ k := ⟨1, fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 1, fun _ => 1⟩

theorem rootRep_admissible : (rootRep : CPRep d ρ k).Admissible := by
  refine ⟨norm_ratVec_one.le, norm_ratVec_one.le, fun _ _ _ => isContrQ_zero,
    fun _ _ => ⟨fun _ => le_rfl, by simp [rootRep]⟩⟩

/-- The constant product of width `1`: `u = v = 1`, identity matrices, the law `δ_0` (a probability
law on the nonempty alphabet); it evaluates to the constant function `1` (`eval_oneRep`). -/
def oneRep : CPRep d ρ k :=
  ⟨1, fun _ _ _ => 1, fun _ _ a => if a = 0 then 1 else 0, fun _ => 1, fun _ => 1⟩

theorem oneRep_admissible : (oneRep : CPRep d ρ k).Admissible := by
  refine ⟨norm_ratVec_one.le, norm_ratVec_one.le, fun _ _ _ => isContrQ_one,
    fun _ _ => ⟨fun a => ?_, ?_⟩⟩
  · simp only [oneRep]; split_ifs <;> norm_num
  · simp [oneRep]

/-- A local step with the zero law vanishes at a live history. -/
theorem localStep_eq_zero_of_law {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (r : ℕ)
    {α E : Type} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : BallView d r → Letter d → α → E →L[ℝ] E) {law : BallView d r → Letter d → α → ℝ}
    (hlaw : ∀ view ℓ a, law view ℓ a = 0) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (hw : (P.run w).isSome) : localStep P r M law w ℓ = 0 := by
  unfold localStep
  split
  · simp [hlaw]
  · rename_i h; rw [h] at hw; simp at hw

theorem eval_rootRep {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    (rootRep : CPRep d ρ k).eval P = rootInd d := by
  have hlaw : ∀ view ℓ a, (rootRep : CPRep d ρ k).lawR view ℓ a = 0 := fun _ _ _ => by
    simp [lawR, rootRep]
  have key : ∀ (t : ℕ) (w : Word d (t + 1)),
      localAgg P ρ (ratVec (rootRep : CPRep d ρ k).u) (rootRep : CPRep d ρ k).ops
        (rootRep : CPRep d ρ k).lawR (t + 1) w = 0 := by
    intro t
    induction t with
    | zero =>
      intro w
      rw [localAgg, localStep_eq_zero_of_law P ρ _ hlaw]
      · rfl
      · rw [word_zero_eq (Fin.tail w), DirectedProblem.run_root]; rfl
    | succ t ih =>
      intro w
      rw [localAgg, ih]
      simp
  funext t w
  cases t with
  | zero =>
    rw [word_zero_eq w, eval_root]
    show ((∑ _i : Fin 1, (1 : ℚ) * 1 : ℚ) : ℝ) = rootInd d 0 (hroot d)
    simp [rootInd]
  | succ t =>
    show ⟪_, _⟫ = _
    rw [key]
    simp [rootInd]

/-- Every local step of `oneRep` is the identity. -/
theorem localStep_oneRep {V : Type*} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (ℓ : Letter d) :
    localStep P ρ (oneRep : CPRep d ρ k).ops (oneRep : CPRep d ρ k).lawR w ℓ =
      ContinuousLinearMap.id ℝ _ := by
  unfold localStep
  split
  · rename_i st _
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have h1 : (oneRep : CPRep d ρ k).lawR (P.ballView ρ st) ℓ 0 = 1 := by simp [lawR, oneRep]
      have h2 : (oneRep : CPRep d ρ k).ops (P.ballView ρ st) ℓ 0 = ContinuousLinearMap.id ℝ _ :=
        ratOp_one (r := (oneRep : CPRep d ρ k).r)
      rw [h1, h2, one_smul]
    · intro b _ hb
      have h1 : (oneRep : CPRep d ρ k).lawR (P.ballView ρ st) ℓ b = 0 := by
        simp [lawR, oneRep, hb]
      rw [h1, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rfl

/-- **Non-degeneracy of the class**: `oneRep` evaluates to the constant function `1` (not a
multiple of `δ_∅`). -/
theorem eval_oneRep {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    (oneRep : CPRep d ρ k).eval P = fun _ _ => 1 := by
  have key : ∀ (t : ℕ) (w : Word d t),
      localAgg P ρ (ratVec (oneRep : CPRep d ρ k).u) (oneRep : CPRep d ρ k).ops
        (oneRep : CPRep d ρ k).lawR t w = ratVec (oneRep : CPRep d ρ k).u := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih =>
      intro w
      rw [localAgg, ih, localStep_oneRep]
      rfl
  funext t w
  show ⟪_, _⟫ = _
  rw [key, inner_ratVec]
  show ((∑ _i : Fin 1, (1 : ℚ) * 1 : ℚ) : ℝ) = 1
  simp

end CPRep

/-! ## Mixtures (gauge representations) -/

/-- **A gauge representation**: a finite family of rational coefficients and rational contact
products (the "list of (coefficient, CPRep)" of ALG-DESIGN §1, indexed by `Fin len`). -/
structure MixRep (d ρ k : ℕ) where
  /-- number of terms -/
  len : ℕ
  /-- the coefficients -/
  coef : Fin len → ℚ
  /-- the products -/
  comp : Fin len → CPRep d ρ k

namespace MixRep

variable {d ρ k : ℕ}

/-- Every product of the mixture is admissible. -/
def Admissible (m : MixRep d ρ k) : Prop := ∀ i, (m.comp i).Admissible

/-- The gauge of the representation: `Σ |coef|`. -/
def gauge (m : MixRep d ρ k) : ℚ := ∑ i, |m.coef i|

/-- The represented function: `Σ coef · eval`. -/
noncomputable def eval {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k) :
    Fn d :=
  fun t w => ∑ i, (m.coef i : ℝ) * (m.comp i).eval P t w

/-- The rational root value of the representation (computable from the data). -/
def rootVal (m : MixRep d ρ k) : ℚ := ∑ i, m.coef i * ∑ j, (m.comp i).v j * (m.comp i).u j

/-- **Size**: number of terms plus, per term, the bit length of the coefficient and the size of the
product. -/
def size (m : MixRep d ρ k) : ℕ := m.len + ∑ i, (sizeQ (m.coef i) + (m.comp i).size)

/-- The empty mixture (evaluates to `0`). -/
def zero : MixRep d ρ k := ⟨0, Fin.elim0, Fin.elim0⟩

/-- A single term. -/
def single (q : ℚ) (c : CPRep d ρ k) : MixRep d ρ k := ⟨1, fun _ => q, fun _ => c⟩

/-- Rational multiple of a representation. -/
def scale (q : ℚ) (m : MixRep d ρ k) : MixRep d ρ k := ⟨m.len, fun i => q * m.coef i, m.comp⟩

/-- Sum of two representations (concatenation of the families). -/
def append (m m' : MixRep d ρ k) : MixRep d ρ k :=
  ⟨m.len + m'.len, Fin.append m.coef m'.coef, Fin.append m.comp m'.comp⟩

theorem zero_admissible : (zero : MixRep d ρ k).Admissible := fun i => i.elim0

@[simp] theorem gauge_zero : (zero : MixRep d ρ k).gauge = 0 := Fin.sum_univ_zero _

@[simp] theorem size_zero : (zero : MixRep d ρ k).size = 0 := by
  simp [size, zero]

@[simp] theorem eval_zero {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    (zero : MixRep d ρ k).eval P = 0 := by
  funext t w; exact Fin.sum_univ_zero _

theorem gauge_single (q : ℚ) (c : CPRep d ρ k) : (single q c).gauge = |q| := by
  show ∑ _i : Fin 1, |q| = |q|
  simp

theorem eval_single {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (q : ℚ)
    (c : CPRep d ρ k) : (single q c).eval P = (q : ℝ) • c.eval P := by
  funext t w
  show ∑ _i : Fin 1, ((q : ℚ) : ℝ) * c.eval P t w = _
  simp

theorem single_admissible (q : ℚ) {c : CPRep d ρ k} (hc : c.Admissible) :
    (single q c).Admissible := fun _ => hc

theorem len_le_size (m : MixRep d ρ k) : m.len ≤ m.size := Nat.le_add_right _ _

theorem term_le_size (m : MixRep d ρ k) (i : Fin m.len) :
    sizeQ (m.coef i) + (m.comp i).size ≤ m.size :=
  (Finset.single_le_sum (f := fun i => sizeQ (m.coef i) + (m.comp i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

/-- A size bound bounds every width. -/
theorem width_le_size (m : MixRep d ρ k) (i : Fin m.len) : (m.comp i).r ≤ m.size :=
  ((m.comp i).r_le_size.trans (Nat.le_add_left _ _)).trans (m.term_le_size i)

/-- A size bound bounds the bit length of every coefficient. -/
theorem sizeQ_coef_le_size (m : MixRep d ρ k) (i : Fin m.len) : sizeQ (m.coef i) ≤ m.size :=
  (Nat.le_add_right _ _).trans (m.term_le_size i)

/-- **(a)**  The evaluation of an admissible representation of gauge `≤ N` lies in the radius-`ρ`
gauge ball of radius `N`. -/
theorem inGaugeAt_eval {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k)
    (hm : m.Admissible) {N : ℝ} (hN : (m.gauge : ℝ) ≤ N) : InGaugeAt P ρ N (m.eval P) := by
  refine ⟨Fin m.len, inferInstance, fun i => (m.coef i : ℝ), fun i => (m.comp i).eval P, ?_,
    fun i => (m.comp i).isContactReadingAt_eval P (hm i), fun t w => rfl⟩
  simpa [gauge] using hN

/-- **(a)**, all-radius form. -/
theorem inGauge_eval {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k)
    (hm : m.Admissible) {N : ℝ} (hN : (m.gauge : ℝ) ≤ N) : InGauge P N (m.eval P) :=
  (m.inGaugeAt_eval P hm hN).inGauge

/-- The root value of a representation is its rational `rootVal`. -/
theorem eval_root {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k) :
    m.eval P 0 (hroot d) = (m.rootVal : ℝ) := by
  simp only [eval, CPRep.eval_root, rootVal]
  push_cast
  rfl

/-- The root value of any rational representation is rational. -/
theorem eval_root_rat {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k) :
    ∃ q : ℚ, m.eval P 0 (hroot d) = q :=
  ⟨m.rootVal, m.eval_root P⟩

variable {V : Type*} [DecidableEq V]

theorem eval_scale (P : DirectedProblem V d) (q : ℚ) (m : MixRep d ρ k) :
    (scale q m).eval P = (q : ℝ) • m.eval P := by
  funext t w
  simp only [eval, scale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Rat.cast_mul, mul_assoc]
  rfl

theorem gauge_scale (q : ℚ) (m : MixRep d ρ k) : (scale q m).gauge = |q| * m.gauge := by
  simp only [gauge, scale, abs_mul, Finset.mul_sum]
  rfl

theorem admissible_scale (q : ℚ) {m : MixRep d ρ k} (hm : m.Admissible) :
    (scale q m).Admissible := hm

theorem rootVal_scale (q : ℚ) (m : MixRep d ρ k) : (scale q m).rootVal = q * m.rootVal := by
  simp only [rootVal, scale, Finset.mul_sum, mul_assoc]
  rfl

theorem eval_append (P : DirectedProblem V d) (m m' : MixRep d ρ k) :
    (append m m').eval P = m.eval P + m'.eval P := by
  funext t w
  show ∑ i : Fin (m.len + m'.len), ((Fin.append m.coef m'.coef i : ℚ) : ℝ) *
    (Fin.append m.comp m'.comp i).eval P t w = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
  rfl

theorem gauge_append (m m' : MixRep d ρ k) : (append m m').gauge = m.gauge + m'.gauge := by
  show ∑ i : Fin (m.len + m'.len), |Fin.append m.coef m'.coef i| = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem admissible_append {m m' : MixRep d ρ k} (hm : m.Admissible) (hm' : m'.Admissible) :
    (append m m').Admissible := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [append, Fin.append_left]; exact hm i
  · simp only [append, Fin.append_right]; exact hm' j

theorem size_append (m m' : MixRep d ρ k) : (append m m').size = m.size + m'.size := by
  show m.len + m'.len + ∑ i : Fin (m.len + m'.len),
    (sizeQ (Fin.append m.coef m'.coef i) + (Fin.append m.comp m'.comp i).size) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, size]
  ring

theorem size_scale_le (q : ℚ) (m : MixRep d ρ k) :
    (scale q m).size ≤ m.size + m.len * sizeQ q := by
  show m.len + ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size) ≤ _
  have h : ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size) ≤
      ∑ i, (sizeQ (m.coef i) + (m.comp i).size) + m.len * sizeQ q := by
    calc ∑ i, (sizeQ (q * m.coef i) + (m.comp i).size)
        ≤ ∑ i, (sizeQ q + (sizeQ (m.coef i) + (m.comp i).size)) :=
          Finset.sum_le_sum fun i _ => by have := sizeQ_mul_le q (m.coef i); omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [add_comm]
  unfold size; omega

end MixRep

/-! ## Pairs of representations (learner states) -/

/-- A pair of representations (a learner state). -/
abbrev RepPair (d ρ k : ℕ) := MixRep d ρ k × MixRep d ρ k

/-- The learner state represented by a pair. -/
noncomputable def evalPair {V : Type*} [DecidableEq V] {d ρ k : ℕ} (P : DirectedProblem V d)
    (p : RepPair d ρ k) : LState d :=
  (p.1.eval P, p.2.eval P)

section Pairs

variable {d ρ k : ℕ}

/-- A good pair: both components admissible of gauge `≤ 1`. -/
def GoodPair (p : RepPair d ρ k) : Prop :=
  p.1.Admissible ∧ p.2.Admissible ∧ p.1.gauge ≤ 1 ∧ p.2.gauge ≤ 1

/-- Rational multiple of a pair. -/
def scalePair (q : ℚ) (p : RepPair d ρ k) : RepPair d ρ k :=
  (MixRep.scale q p.1, MixRep.scale q p.2)

/-- The convex mixture `(1-γ) p + γ y` of two pairs, as a pair of representations. -/
def mixPair (γ : ℚ) (p y : RepPair d ρ k) : RepPair d ρ k :=
  (MixRep.append (MixRep.scale (1 - γ) p.1) (MixRep.scale γ y.1),
    MixRep.append (MixRep.scale (1 - γ) p.2) (MixRep.scale γ y.2))

theorem goodPair_zero : GoodPair ((MixRep.zero, MixRep.zero) : RepPair d ρ k) :=
  ⟨MixRep.zero_admissible, MixRep.zero_admissible, by simp, by simp⟩

theorem goodPair_mix {γ : ℚ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {p y : RepPair d ρ k} (hp : GoodPair p)
    (hy : GoodPair y) : GoodPair (mixPair γ p y) := by
  obtain ⟨hp1, hp2, hpg1, hpg2⟩ := hp
  obtain ⟨hy1, hy2, hyg1, hyg2⟩ := hy
  have hg : ∀ a b : ℚ, a ≤ 1 → b ≤ 1 → |1 - γ| * a + |γ| * b ≤ 1 := by
    intro a b ha hb
    rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - γ), abs_of_nonneg h0]
    nlinarith
  refine ⟨MixRep.admissible_append (MixRep.admissible_scale _ hp1) (MixRep.admissible_scale _ hy1),
    MixRep.admissible_append (MixRep.admissible_scale _ hp2) (MixRep.admissible_scale _ hy2), ?_, ?_⟩
  · simp only [mixPair, MixRep.gauge_append, MixRep.gauge_scale]; exact hg _ _ hpg1 hyg1
  · simp only [mixPair, MixRep.gauge_append, MixRep.gauge_scale]; exact hg _ _ hpg2 hyg2

variable {V : Type*} [DecidableEq V]

theorem evalPair_mix (P : DirectedProblem V d) (γ : ℚ) (p y : RepPair d ρ k) :
    evalPair P (mixPair γ p y) = ((1 - γ : ℚ) : ℝ) • evalPair P p + (γ : ℝ) • evalPair P y := by
  simp only [evalPair, mixPair, MixRep.eval_append, MixRep.eval_scale, Prod.smul_mk, Prod.mk_add_mk]

theorem evalPair_scale (P : DirectedProblem V d) (q : ℚ) (p : RepPair d ρ k) :
    evalPair P (scalePair q p) = (q : ℝ) • evalPair P p := by
  simp only [evalPair, scalePair, MixRep.eval_scale, Prod.smul_mk]

/-- A good pair evaluates into the unit radius-`ρ` feasible set. -/
theorem GoodPair.mem_feasKAt (P : DirectedProblem V d) {p : RepPair d ρ k} (hp : GoodPair p) :
    evalPair P p ∈ feasKAt P ρ 1 :=
  ⟨p.1.inGaugeAt_eval P hp.1 (by exact_mod_cast hp.2.2.1),
    p.2.inGaugeAt_eval P hp.2.1 (by exact_mod_cast hp.2.2.2)⟩

end Pairs

/-! ## (b): the exact converse fails for the real gauge ball -/

section Converse

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- `δ_∅` is a radius-`ρ` contact reading for every `ρ` (via `CPRep.rootRep`). -/
theorem isContactReadingAt_rootInd (P : DirectedProblem V d) (ρ : ℕ) :
    IsContactReadingAt P ρ (rootInd d) := by
  have h := (CPRep.rootRep : CPRep d ρ 0).isContactReadingAt_eval P CPRep.rootRep_admissible
  rwa [CPRep.eval_rootRep] at h

/-- **The exact converse of (a) is false.**  `(√2/2)·δ_∅` has radius-`ρ` gauge `≤ 1`, but no rational
representation — admissible or not, of any width, radius or alphabet — evaluates to it, because
every representation has a rational root value (`MixRep.eval_root_rat`). -/
theorem inGaugeAt_not_represented (P : DirectedProblem V d) (ρ : ℕ) :
    InGaugeAt P ρ 1 ((Real.sqrt 2 / 2) • rootInd d) ∧
      ∀ (ρ' k : ℕ) (m : MixRep d ρ' k), m.eval P ≠ (Real.sqrt 2 / 2) • rootInd d := by
  have hs : Real.sqrt 2 / 2 ≤ 1 := by
    rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, fun ρ' k m hm => ?_⟩
  · have h := ((isContactReadingAt_rootInd P ρ).inGaugeAt_one).smul (Real.sqrt 2 / 2)
    rw [abs_of_nonneg (by positivity), mul_one] at h
    exact h.mono hs
  · obtain ⟨q, hq⟩ := m.eval_root_rat P
    have h0 := congrFun (congrFun hm 0) (hroot d)
    rw [hq] at h0
    simp only [Pi.smul_apply, rootInd, smul_eq_mul, ↓reduceIte, mul_one] at h0
    have hirr : Irrational (Real.sqrt 2 / 2) := by
      have := irrational_sqrt_two.div_natCast (m := 2) two_ne_zero
      simpa using this
    exact hirr.ne_rat q h0.symm

end Converse

end CritFPTAS
