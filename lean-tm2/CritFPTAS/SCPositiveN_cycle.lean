import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCPositiveN_ext_sup
import CritFPTAS.SCPositiveN_f5
import CritFPTAS.WalksCycleA

/-!
# SC-POSITIVE node `[CYCLE]` from [UNROLL], (F2), (F1) and its diagonal form (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table, prover hints) and §16
(round-1 prover result). Proves

`cycle_proof : PosUnrollStmt d → PosG2Stmt d → PosUStmt d → PosUDiagStmt d → PosCycleStmt d`

(the four hypotheses are the frozen Prop forms of `SCPositiveSplit.lean` / `SCPositiveStmts.lean`,
taken verbatim as the `may_assume` edges of the plan). Source (positive.md §2): "To pay the cycle
term in (F1), use the simple-extension trees before forgetting exclusions. … Iterate and use
Cauchy–Schwarz to get `u_a² ≤ C E(Σ_{j live} B(X_j)e^{−Σ_{l=0}^jτ_{X_l}})² ≤ C[G^τ(B G^τB)](v)`.
In the last estimate order the two visits, count the two simple portions separately and drop one
copy of the common prefix discount except at the join. Sum against `e'`, using `Ge' ≤ C1`, (F2)
and `‖√τU^τ√τ‖ ≤ C`. Thus `Σe'f² ≤ C(‖b‖²+B^⊤G^τB) ≤ C(b^⊤U^τb+‖τ‖_2√M)`."

## Proof

1. `f = b + max_a u_a`, so `f(x)² ≤ 2b(x)² + 2 max² ≤ 2b(x)² + 2Σ_{w∼x} u_{w→x}²`
   (`cycle_inMax_sq_le`, attainment of the finite `sup`).
2. [UNROLL] per dart: `u_{w→x}² ≤ C_u unrollSum(B)(w→x)`, `B = b + τf`; drop the avoidance of `w`
   (`cycle_unrollSum_le`): `≤ C_u P(x)` with `P(x) = Σ_y Σ_{π : x → y} w(π) B(y) Σ_{z∈π} B(z)`
   (`cycP`, `w(π) = d^{−|π|}e^{−Σ_{z∈π}τ_z}` = `cycWt`). At most `d+1` darts end at `x`.
3. **Split at the visit** (`cycWt_split`, `cycle_split_sum_le`): a simple path `π : x → y` through
   `z` is `π₁.append π₂` with `π₁ = takeUntil z`, `π₂ = dropUntil z` (both simple), the map
   `π ↦ (π₁, π₂)` is injective (`Walk.take_spec`), and `w(π) ≤ e·w(π₁)w(π₂)` (the join's discount
   counted twice, `τ_z ≤ 1`). Hence `P(x) ≤ e Σ_{y,z} G^τ(x,z)G^τ(z,y)B(y)B(z)` (`cycle_cycP_le`).
4. Sum against `e'` (`cycle_weighted_le`): `Σ_x e'(x)G^τ(x,z) ≤ Σ_x G(z,x)e'(x) ≤ C₀`
   (`G^τ ≤ G` for `τ ≥ 0`, `greenFn_symm`, POS-0 `Ge' ≤ C`), so
   `Σ_x e'(x)P(x) ≤ eC₀ B^⊤G^τB ≤ eC₀C_G B^⊤U^τB` ((F2) = `h_G2`, `B ≥ 0`).
5. `U^τ` is positive semidefinite (`U^τ = U^τM^τU^τ`, `M^τ`-form `≥ posQ/C ≥ 0` from (F1) = `h_U`),
   so `B^⊤U^τB ≤ 2b^⊤U^τb + 2(τf)^⊤U^τ(τf)` (`cycle_quad_add_le`); `(τf)^⊤U^τ(τf) ≤ C_DΣτf²`
   (`h_UD` at `h = τf`); `Στf² ≤ ‖τ‖₂(Σf⁴)^{1/2} ≤ ‖τ‖₂√(C₅M)` (Cauchy–Schwarz, [F5]).
6. `Σe'b² ≤ C₀Σb² ≤ C₀ b^⊤U^τb` (`e' ≤ Ge' ≤ C₀` since `G(x,x) ≥ 1`; `U^τ ≥ 0`, `U^τ(x,x) ≥ 1`).

Constants: `C = 2C₀ + 2K + 2K C_D √C₅`, `K = 2(d+1)C_u · e C₀ C_G`, chosen after `q, c, C₄` and
before the graph (P16).

## Reused (exact names)

`SCPositive.f5_proof`, `SCPositive.ext_sup_proof` ([F5], [EXT-SUP]; proved node files),
`SCPos0.pos0_bundle` (POS-0: `e' ≥ 0`, `Ge' ≤ C`), `Walks.sum_le_of_inj` (WalksCycleA: comparison of
sums along an injection), `Walks.greenFn_symm`, `Walks.one_le_greenFn_self`,
`Walks.greenFn`; `SCPositiveBasic`: `extDart_nonneg`, `b_le_fPos`, `posU_nonneg`,
`one_le_posU_diag`, `posQ_nonneg`, `energyP0_nonneg`, `degDefect_nonneg`; `SCGen.inMax`;
Mathlib `SimpleGraph.Walk.takeUntil`, `dropUntil`, `take_spec`, `length_append`, `support_append`,
`cons_tail_support`, `SimpleGraph.Walk.IsPath.takeUntil`, `IsPath.dropUntil`,
`IsPath.support_nodup`, `List.sum_toFinset`, `Finset.sum_attach`,
`Finset.exists_mem_eq_sup`, `Fintype.sum_prod_type`, `Finset.sum_mul_sum`,
`Real.sum_mul_le_sqrt_mul_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Matrix.mulVec_mulVec`.
All helper names carry the prefix `cycle_`/`cyc` (no clash with the other node files).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix

section cycpaths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The weight `d^{-l} e^{-Σ_{x∈π} τ_x}` of a walk (the summand of `greenTau`). -/
def cycWt (τ : V → ℝ) {a b : V} (p : G.Walk a b) : ℝ :=
  ((d : ℝ)⁻¹) ^ p.length * Real.exp (-(p.support.map τ).sum)

lemma cycWt_nonneg (τ : V → ℝ) {a b : V} (p : G.Walk a b) : 0 ≤ cycWt G d τ p :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Real.exp_pos _).le

lemma cycle_greenTau_eq (τ : V → ℝ) (x y : V) :
    greenTau G d τ x y = ∑ p : G.Path x y, cycWt G d τ p.1 := rfl

lemma cycle_greenTau_nonneg (τ : V → ℝ) (x y : V) : 0 ≤ greenTau G d τ x y :=
  Finset.sum_nonneg fun p _ => cycWt_nonneg G d τ p.1

lemma cycle_list_sum_nonneg {B : V → ℝ} (hB : ∀ z, 0 ≤ B z) (l : List V) :
    0 ≤ (l.map B).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
    exact hB z

/-- `G^τ ≤ G` for `τ ≥ 0`. -/
lemma cycle_greenTau_le {τ : V → ℝ} (hτ0 : ∀ x, 0 ≤ τ x) (x y : V) :
    greenTau G d τ x y ≤ greenFn G d x y := by
  rw [cycle_greenTau_eq]
  unfold greenFn
  refine Finset.sum_le_sum fun p _ => ?_
  unfold cycWt
  have h1 : Real.exp (-(p.1.support.map τ).sum) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact cycle_list_sum_nonneg hτ0 _
  calc ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum)
      ≤ ((d : ℝ)⁻¹) ^ p.1.length * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    _ = ((d : ℝ)⁻¹) ^ p.1.length := mul_one _

/-- **Splitting a walk at a visit `z`** (positive.md §2: "count the two simple portions separately
and drop one copy of the common prefix discount except at the join"): the join's discount `e^{-τ_z}`
is counted twice, costing at most `e^{τ_z} ≤ e`. -/
lemma cycWt_split {τ : V → ℝ} (hτ1 : ∀ x, τ x ≤ 1) {v y z : V} (p : G.Walk v y)
    (h : z ∈ p.support) :
    cycWt G d τ p ≤
      Real.exp 1 * (cycWt G d τ (p.takeUntil z h) * cycWt G d τ (p.dropUntil z h)) := by
  have hl : (p.takeUntil z h).length + (p.dropUntil z h).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
  have hs : (p.takeUntil z h).support ++ (p.dropUntil z h).support.tail = p.support := by
    rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec]
  have hs2 : ((p.dropUntil z h).support.map τ).sum =
      τ z + ((p.dropUntil z h).support.tail.map τ).sum := by
    conv_lhs => rw [← SimpleGraph.Walk.cons_tail_support (p.dropUntil z h)]
    rw [List.map_cons, List.sum_cons]
  have hsum : (p.support.map τ).sum =
      ((p.takeUntil z h).support.map τ).sum + ((p.dropUntil z h).support.map τ).sum - τ z := by
    rw [← hs, List.map_append, List.sum_append, hs2]; ring
  have he : ∀ a b c : ℝ, Real.exp (-(a + b - c)) = Real.exp (-a) * Real.exp (-b) * Real.exp c := by
    intro a b c
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  unfold cycWt
  rw [← hl, hsum, pow_add, he]
  have hz : Real.exp (τ z) ≤ Real.exp 1 := Real.exp_le_exp.2 (hτ1 z)
  have h0 : 0 ≤ ((d : ℝ)⁻¹) ^ (p.takeUntil z h).length * ((d : ℝ)⁻¹) ^ (p.dropUntil z h).length *
      Real.exp (-((p.takeUntil z h).support.map τ).sum) *
      Real.exp (-((p.dropUntil z h).support.map τ).sum) := by positivity
  calc ((d : ℝ)⁻¹) ^ (p.takeUntil z h).length * ((d : ℝ)⁻¹) ^ (p.dropUntil z h).length *
        (Real.exp (-((p.takeUntil z h).support.map τ).sum) *
          Real.exp (-((p.dropUntil z h).support.map τ).sum) * Real.exp (τ z))
      = (((d : ℝ)⁻¹) ^ (p.takeUntil z h).length * ((d : ℝ)⁻¹) ^ (p.dropUntil z h).length *
          Real.exp (-((p.takeUntil z h).support.map τ).sum) *
          Real.exp (-((p.dropUntil z h).support.map τ).sum)) * Real.exp (τ z) := by ring
    _ ≤ (((d : ℝ)⁻¹) ^ (p.takeUntil z h).length * ((d : ℝ)⁻¹) ^ (p.dropUntil z h).length *
          Real.exp (-((p.takeUntil z h).support.map τ).sum) *
          Real.exp (-((p.dropUntil z h).support.map τ).sum)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hz h0
    _ = Real.exp 1 * (((d : ℝ)⁻¹) ^ (p.takeUntil z h).length *
          Real.exp (-((p.takeUntil z h).support.map τ).sum) *
          (((d : ℝ)⁻¹) ^ (p.dropUntil z h).length *
            Real.exp (-((p.dropUntil z h).support.map τ).sum))) := by ring

/-- The split of a simple path at a visit `z`: prefix `v → z` and suffix `z → y`, both simple. -/
def cycSplit (z : V) {v y : V} (p : G.Path v y) (h : z ∈ p.1.support) :
    G.Path v z × G.Path z y :=
  (⟨p.1.takeUntil z h, p.2.takeUntil h⟩, ⟨p.1.dropUntil z h, p.2.dropUntil h⟩)

/-- **The two simple portions** (positive.md §2): the simple paths `v → y` through `z`, weighted by
`w`, are at most `e G^τ(v,z) G^τ(z,y)` (injective split, `cycWt_split`). -/
lemma cycle_split_sum_le {τ : V → ℝ} (hτ1 : ∀ x, τ x ≤ 1) (v y z : V) :
    ∑ p : G.Path v y, (if z ∈ p.1.support then cycWt G d τ p.1 else 0) ≤
      Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) := by
  classical
  set s := (univ : Finset (G.Path v y)).filter (fun p => z ∈ p.1.support) with hs
  let φ : {p // p ∈ s} → G.Path v z × G.Path z y := fun a =>
    cycSplit G z a.1 (Finset.mem_filter.1 a.2).2
  have hinj : ∀ a ∈ s.attach, ∀ a' ∈ s.attach, φ a = φ a' → a = a' := by
    intro a _ a' _ he
    have h1 : (φ a).1 = (φ a').1 := congrArg Prod.fst he
    have h2 : (φ a).2 = (φ a').2 := congrArg Prod.snd he
    have ha : a.1.1 = (φ a).1.1.append (φ a).2.1 := (SimpleGraph.Walk.take_spec _ _).symm
    have ha' : a'.1.1 = (φ a').1.1.append (φ a').2.1 := (SimpleGraph.Walk.take_spec _ _).symm
    apply Subtype.ext; apply Subtype.ext
    rw [ha, ha', h1, h2]
  have step1 : ∑ p : G.Path v y, (if z ∈ p.1.support then cycWt G d τ p.1 else 0) =
      ∑ p ∈ s, cycWt G d τ p.1 := (Finset.sum_filter _ _).symm
  have step2 : ∑ p ∈ s, cycWt G d τ p.1 = ∑ a ∈ s.attach, cycWt G d τ a.1.1 :=
    (Finset.sum_attach s (fun p => cycWt G d τ p.1)).symm
  -- the injective split (`Walks.sum_le_of_inj`, WalksCycleA)
  have step3 : ∑ a ∈ s.attach, cycWt G d τ a.1.1 ≤
      ∑ q ∈ (univ : Finset (G.Path v z × G.Path z y)),
        Real.exp 1 * (cycWt G d τ q.1.1 * cycWt G d τ q.2.1) :=
    Walks.sum_le_of_inj (S := s.attach) (T := univ) φ (f := fun a => cycWt G d τ a.1.1)
      (g := fun q => Real.exp 1 * (cycWt G d τ q.1.1 * cycWt G d τ q.2.1))
      (fun q _ => mul_nonneg (Real.exp_pos 1).le
        (mul_nonneg (cycWt_nonneg G d τ _) (cycWt_nonneg G d τ _)))
      (fun a _ => Finset.mem_univ _) hinj
      (fun a _ => cycWt_split G d hτ1 a.1.1 (Finset.mem_filter.1 a.2).2)
  have step4 : ∑ q ∈ (univ : Finset (G.Path v z × G.Path z y)), Real.exp 1 *
      (cycWt G d τ q.1.1 * cycWt G d τ q.2.1) =
      Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type, cycle_greenTau_eq, cycle_greenTau_eq,
      Finset.sum_mul_sum]
  rw [step1, step2]
  linarith

/-- The list sum over the support of a simple path as a sum over vertices. -/
lemma cycle_support_sum (B : V → ℝ) {v y : V} (p : G.Path v y) :
    (p.1.support.map B).sum = ∑ z, if z ∈ p.1.support then B z else 0 := by
  rw [← List.sum_toFinset B p.2.support_nodup, ← Finset.sum_filter]
  congr 1
  ext z
  simp

/-- The path sum without the avoidance of the tail of the dart:
`P(v) = Σ_y Σ_{π : v → y simple} d^{-|π|} e^{-Σ_{z∈π}τ_z} B(y) Σ_{z∈π} B(z)`. -/
def cycP (τ B : V → ℝ) (v : V) : ℝ :=
  ∑ y, ∑ p : G.Path v y, cycWt G d τ p.1 * B y * (p.1.support.map B).sum

lemma cycP_nonneg (τ : V → ℝ) {B : V → ℝ} (hB : ∀ z, 0 ≤ B z) (v : V) : 0 ≤ cycP G d τ B v :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (cycWt_nonneg G d τ p.1) (hB y)) (cycle_list_sum_nonneg hB _)

/-- Dropping the avoidance (positive.md §2 hint "drop the avoidance"). -/
lemma cycle_unrollSum_le (τ : V → ℝ) {B : V → ℝ} (hB : ∀ z, 0 ≤ B z) (x v : V) :
    unrollSum G d τ B x v ≤ cycP G d τ B v := by
  unfold unrollSum cycP
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ cycWt G d τ p.1 * B y * (p.1.support.map B).sum :=
    mul_nonneg (mul_nonneg (cycWt_nonneg G d τ p.1) (hB y)) (cycle_list_sum_nonneg hB _)
  split_ifs
  · exact h0
  · exact le_rfl

/-- `P(v) ≤ e Σ_{y,z} G^τ(v,z) G^τ(z,y) B(y) B(z)` ("order the two visits"). -/
lemma cycle_cycP_le {τ B : V → ℝ} (hτ1 : ∀ x, τ x ≤ 1) (hB : ∀ z, 0 ≤ B z) (v : V) :
    cycP G d τ B v ≤
      ∑ y, ∑ z, Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z) := by
  unfold cycP
  refine Finset.sum_le_sum fun y _ => ?_
  calc ∑ p : G.Path v y, cycWt G d τ p.1 * B y * (p.1.support.map B).sum
      = ∑ p : G.Path v y, ∑ z, (if z ∈ p.1.support then cycWt G d τ p.1 else 0) * (B y * B z) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [cycle_support_sum G B p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
    _ = ∑ z, (∑ p : G.Path v y, (if z ∈ p.1.support then cycWt G d τ p.1 else 0)) *
          (B y * B z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z, Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (cycle_split_sum_le G d hτ1 v y z) (mul_nonneg (hB y) (hB z))

/-- **Sum against a weight `w` with `Σ_x w(x)G^τ(x,z) ≤ C₀`** (positive.md §2: "Sum against `e'`,
using `Ge' ≤ C1`"): `Σ_v w(v)P(v) ≤ e C₀ B^⊤G^τB`. -/
lemma cycle_weighted_le {τ B w : V → ℝ} (hτ1 : ∀ x, τ x ≤ 1) (hB : ∀ z, 0 ≤ B z)
    (hw : ∀ x, 0 ≤ w x) {C₀ : ℝ} (hC₀ : ∀ z, ∑ x, w x * greenTau G d τ x z ≤ C₀) :
    ∑ v, w v * cycP G d τ B v ≤
      Real.exp 1 * C₀ * ∑ z, ∑ y, B z * greenTau G d τ z y * B y := by
  have h1 : ∑ v, w v * cycP G d τ B v ≤ ∑ v, w v * ∑ y, ∑ z,
      Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (cycle_cycP_le G d hτ1 hB v) (hw v)
  have h2 : ∑ v, w v * ∑ y, ∑ z,
      Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z) =
      ∑ z, Real.exp 1 * B z * ((∑ v, w v * greenTau G d τ v z) *
        (∑ y, greenTau G d τ z y * B y)) := by
    calc ∑ v, w v * ∑ y, ∑ z,
          Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z)
        = ∑ v, ∑ z, ∑ y, w v *
            (Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ z, ∑ v, ∑ y, w v *
            (Real.exp 1 * (greenTau G d τ v z * greenTau G d τ z y) * (B y * B z)) :=
          Finset.sum_comm
      _ = ∑ z, Real.exp 1 * B z * ((∑ v, w v * greenTau G d τ v z) *
            (∑ y, greenTau G d τ z y * B y)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
  have h3 : ∑ z, Real.exp 1 * B z * ((∑ v, w v * greenTau G d τ v z) *
      (∑ y, greenTau G d τ z y * B y)) ≤
      ∑ z, Real.exp 1 * B z * (C₀ * (∑ y, greenTau G d τ z y * B y)) := by
    refine Finset.sum_le_sum fun z _ => ?_
    have hG0 : 0 ≤ ∑ y, greenTau G d τ z y * B y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (cycle_greenTau_nonneg G d τ z y) (hB y)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC₀ z) hG0)
      (mul_nonneg (Real.exp_pos 1).le (hB z))
  have h4 : ∑ z, Real.exp 1 * B z * (C₀ * (∑ y, greenTau G d τ z y * B y)) =
      Real.exp 1 * C₀ * ∑ z, ∑ y, B z * greenTau G d τ z y * B y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h2] at h1
  linarith

end cycpaths

section cycforms

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The quadratic form of a matrix as a double sum (local copy). -/
lemma cycle_dot_mulVec_eq (A : Matrix V V ℝ) (f g : V → ℝ) :
    dotProduct f (A *ᵥ g) = ∑ x, ∑ y, f x * A x y * g y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- `(a+c)^⊤U(a+c) ≤ 2a^⊤Ua + 2c^⊤Uc` for a positive semidefinite form. -/
lemma cycle_quad_add_le (U : Matrix V V ℝ) (hpsd : ∀ g : V → ℝ, 0 ≤ ∑ x, ∑ y, g x * U x y * g y)
    (a c g : V → ℝ) (hg : ∀ x, g x = a x + c x) :
    ∑ x, ∑ y, g x * U x y * g y ≤
      2 * ∑ x, ∑ y, a x * U x y * a y + 2 * ∑ x, ∑ y, c x * U x y * c y := by
  have h := hpsd (fun x => a x - c x)
  have e : ∑ x, ∑ y, g x * U x y * g y + ∑ x, ∑ y, (a x - c x) * U x y * (a y - c y) =
      2 * ∑ x, ∑ y, a x * U x y * a y + 2 * ∑ x, ∑ y, c x * U x y * c y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hg x, hg y]; ring
  have h' : 0 ≤ ∑ x, ∑ y, (a x - c x) * U x y * (a y - c y) := h
  linarith

/-- `‖b‖² ≤ b^⊤Ub` for `U ≥ 0` entrywise with unit lower bound on the diagonal and `b ≥ 0`. -/
lemma cycle_sq_le_quad (U : Matrix V V ℝ) (hU0 : ∀ x y, 0 ≤ U x y) (hdiag : ∀ x, 1 ≤ U x x)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) :
    ∑ x, b x ^ 2 ≤ ∑ x, ∑ y, b x * U x y * b y := by
  refine Finset.sum_le_sum fun x _ => ?_
  have hx : b x * U x x * b x ≤ ∑ y, b x * U x y * b y :=
    Finset.single_le_sum (f := fun y => b x * U x y * b y)
      (fun y _ => mul_nonneg (mul_nonneg (hb x) (hU0 x y)) (hb y)) (Finset.mem_univ x)
  have h2 : b x ^ 2 ≤ b x * U x x * b x := by
    have : 0 ≤ (U x x - 1) * b x ^ 2 := mul_nonneg (by linarith [hdiag x]) (sq_nonneg _)
    nlinarith
  linarith

end cycforms

section cycmax

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `(max_{a : head(a) = v} u_a)² ≤ Σ_{w∼v} u_{w→v}²` (the maximum is attained or zero). -/
lemma cycle_inMax_sq_le (u : V → V → ℝ) (hu : ∀ x y, 0 ≤ u x y) (v : V) :
    SCGen.inMax G u v ^ 2 ≤ ∑ w ∈ G.neighborFinset v, u w v ^ 2 := by
  rcases (G.neighborFinset v).eq_empty_or_nonempty with he | hne
  · have h0 : SCGen.inMax G u v = 0 := by unfold SCGen.inMax; rw [he]; simp
    rw [h0, he]; simp
  · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun x => (u x v).toNNReal)
    have h1 : SCGen.inMax G u v = u p v := by
      unfold SCGen.inMax; rw [hpe, Real.coe_toNNReal _ (hu p v)]
    rw [h1]
    exact Finset.single_le_sum (f := fun w => u w v ^ 2) (fun _ _ => sq_nonneg _) hp

end cycmax

/-- **[CYCLE]** (positive.md §2, the cycle estimate; quoted at `PosCycleStmt`), from [UNROLL]
(`PosUnrollStmt`, `SCPositiveSplit.lean`), (F2) (`PosG2Stmt`), (F1) (`PosUStmt`) and its diagonal
form (`PosUDiagStmt`), all frozen Prop forms taken verbatim as hypotheses; [F5] is the proved
`f5_proof hd (ext_sup_proof hd)` and POS-0 is `SCPos0.pos0_bundle`. -/
theorem cycle_proof {d : ℕ} (hd : 2 ≤ d) (h_unroll : PosUnrollStmt d) (h_G2 : PosG2Stmt d)
    (h_U : PosUStmt d) (h_UD : PosUDiagStmt d) : PosCycleStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  obtain ⟨Cu, hCu, Hu⟩ := h_unroll q c C₄ hq1 hq2 hc hC₄
  obtain ⟨CG, hCG, HG⟩ := h_G2
  obtain ⟨CU, hCU, HU⟩ := h_U
  obtain ⟨CD, hCD, HD⟩ := h_UD
  obtain ⟨C5, hC5, H5⟩ := f5_proof hd (ext_sup_proof hd) q c C₄ hq1 hq2 hc hC₄
  obtain ⟨C0, hC0, H0⟩ := SCPos0.pos0_bundle hd
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (((d : ℝ) + 1) * Cu) * (Real.exp 1 * C0 * CG) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨2 * C0 + 2 * K + 2 * K * CD * Real.sqrt C5, by positivity, ?_⟩
  intro V _ _ G _ hdeg τ hτ b hb
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hτ1 : ∀ x, τ x ≤ 1 := fun x => (hτ x).2
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hf0 : ∀ x, 0 ≤ fPos G d q c C₄ b x := fun x =>
    (hb0 x).trans (b_le_fPos G d q c C₄ b x)
  obtain ⟨B, hB⟩ : ∃ B : V → ℝ, B = fun z => b z + τ z * fPos G d q c C₄ b z := ⟨_, rfl⟩
  have hBz : ∀ z, B z = b z + τ z * fPos G d q c C₄ b z := fun z => by simp only [hB]
  have hB0 : ∀ z, 0 ≤ B z := fun z => by
    rw [hBz z]; exact add_nonneg (hb0 z) (mul_nonneg (hτ0 z) (hf0 z))
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, g = fun z => τ z * fPos G d q c C₄ b z := ⟨_, rfl⟩
  have hgz : ∀ z, g z = τ z * fPos G d q c C₄ b z := fun z => by simp only [hg]
  obtain ⟨hs, hUb, -, hsym, hMU, hUM, hform⟩ := HU V G hdeg τ hτ
  obtain ⟨-, -, -, he'0, hGe'⟩ := H0 V G hdeg
  -- POS-0: `e' ≤ C₀` and `Σ_x e'(x) G^τ(x,z) ≤ C₀`
  have he'le : ∀ x, SCPos0.posE' G d x ≤ C0 := by
    intro x
    have h1 : SCPos0.posE' G d x ≤ greenFn G d x x * SCPos0.posE' G d x := by
      have := one_le_greenFn_self G d x
      nlinarith [he'0 x]
    have h2 : greenFn G d x x * SCPos0.posE' G d x ≤ ∑ y, greenFn G d x y * SCPos0.posE' G d y :=
      Finset.single_le_sum (f := fun y => greenFn G d x y * SCPos0.posE' G d y)
        (fun y _ => mul_nonneg (greenFn_nonneg G d x y) (he'0 y)) (Finset.mem_univ x)
    linarith [hGe' x]
  have hGtau : ∀ z, ∑ x, SCPos0.posE' G d x * greenTau G d τ x z ≤ C0 := by
    intro z
    calc ∑ x, SCPos0.posE' G d x * greenTau G d τ x z
        ≤ ∑ x, greenFn G d z x * SCPos0.posE' G d x :=
          Finset.sum_le_sum fun x _ => by
            rw [greenFn_symm G d z x, mul_comm]
            exact mul_le_mul_of_nonneg_right (cycle_greenTau_le G d hτ0 x z) (he'0 x)
      _ ≤ C0 := hGe' z
  -- (F1): `U^τ` is positive semidefinite
  have hpsd : ∀ h : V → ℝ, 0 ≤ ∑ x, ∑ y, h x * posU G d τ x y * h y := by
    intro h
    have hMφ : posM G d τ *ᵥ (posU G d τ *ᵥ h) = h := by
      rw [Matrix.mulVec_mulVec, hMU, Matrix.one_mulVec]
    have hQ : ∑ x, ∑ y, h x * posU G d τ x y * h y =
        dotProduct (posU G d τ *ᵥ h) (posM G d τ *ᵥ (posU G d τ *ᵥ h)) := by
      rw [hMφ, dotProduct_comm, cycle_dot_mulVec_eq]
    rw [hQ]
    have h1 := (hform (posU G d τ *ᵥ h)).1
    have h2 := posQ_nonneg G d hdeg hτ0 (posU G d τ *ᵥ h)
    rcases le_or_gt 0 (dotProduct (posU G d τ *ᵥ h) (posM G d τ *ᵥ (posU G d τ *ᵥ h))) with
      hp | hn
    · exact hp
    · exfalso
      have : CU * dotProduct (posU G d τ *ᵥ h) (posM G d τ *ᵥ (posU G d τ *ᵥ h)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hn
      linarith
  -- step 1: `f² ≤ 2b² + 2 max²`, weighted by `e'`
  have hstep1 : ∑ x, SCPos0.posE' G d x * fPos G d q c C₄ b x ^ 2 ≤
      2 * ∑ x, SCPos0.posE' G d x * b x ^ 2 +
        2 * ∑ x, SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hfx : fPos G d q c C₄ b x = b x + SCGen.inMax G (extDart G d q c C₄ b) x := rfl
    rw [hfx]
    nlinarith [mul_nonneg (he'0 x) (sq_nonneg (b x - SCGen.inMax G (extDart G d q c C₄ b) x))]
  -- step 2: [UNROLL] per dart, drop the avoidance, at most `d+1` darts
  have Hu' : ∀ w x, G.Adj w x →
      extDart G d q c C₄ b w x ^ 2 ≤ Cu * unrollSum G d τ B w x := by
    intro w x hwx
    rw [hB]
    exact Hu V G hdeg τ hτ b hb w x hwx
  have hstep2 : ∀ x, SCGen.inMax G (extDart G d q c C₄ b) x ^ 2 ≤
      ((d : ℝ) + 1) * Cu * cycP G d τ B x := by
    intro x
    have hP0 := cycP_nonneg G d τ hB0 x
    calc SCGen.inMax G (extDart G d q c C₄ b) x ^ 2
        ≤ ∑ w ∈ G.neighborFinset x, extDart G d q c C₄ b w x ^ 2 :=
          cycle_inMax_sq_le G _ (fun x y => extDart_nonneg G d q c C₄ b x y) x
      _ ≤ ∑ w ∈ G.neighborFinset x, Cu * cycP G d τ B x :=
          Finset.sum_le_sum fun w hw =>
            (Hu' w x ((G.mem_neighborFinset x w).1 hw).symm).trans
              (mul_le_mul_of_nonneg_left (cycle_unrollSum_le G d τ hB0 w x) hCu)
      _ = (G.degree x : ℝ) * (Cu * cycP G d τ B x) := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (Cu * cycP G d τ B x) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg x) (mul_nonneg hCu hP0)
      _ = ((d : ℝ) + 1) * Cu * cycP G d τ B x := by ring
  have hstep3 : ∑ x, SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2 ≤
      ((d : ℝ) + 1) * Cu * ∑ x, SCPos0.posE' G d x * cycP G d τ B x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2
        ≤ SCPos0.posE' G d x * (((d : ℝ) + 1) * Cu * cycP G d τ B x) :=
          mul_le_mul_of_nonneg_left (hstep2 x) (he'0 x)
      _ = ((d : ℝ) + 1) * Cu * (SCPos0.posE' G d x * cycP G d τ B x) := by ring
  -- steps 3–4: split at the visit, sum against `e'`, (F2)
  have hstep4 : ∑ x, SCPos0.posE' G d x * cycP G d τ B x ≤
      Real.exp 1 * C0 * ∑ z, ∑ y, B z * greenTau G d τ z y * B y :=
    cycle_weighted_le G d hτ1 hB0 he'0 hGtau
  have hstep5 : ∑ z, ∑ y, B z * greenTau G d τ z y * B y ≤
      CG * ∑ x, ∑ y, B x * posU G d τ x y * B y := HG V G hdeg τ hτ B hB0
  -- step 5: `B^⊤UB ≤ 2b^⊤Ub + 2(τf)^⊤U(τf)`, diagonal form, Cauchy–Schwarz, [F5]
  have hstep6 : ∑ x, ∑ y, B x * posU G d τ x y * B y ≤
      2 * ∑ x, ∑ y, b x * posU G d τ x y * b y + 2 * ∑ x, ∑ y, g x * posU G d τ x y * g y :=
    cycle_quad_add_le (posU G d τ) hpsd b g B fun x => by rw [hBz x, hgz x]
  have hstep7 : ∑ x, ∑ y, g x * posU G d τ x y * g y ≤
      CD * ∑ x, τ x * fPos G d q c C₄ b x ^ 2 := by
    have h1 := HD V G hdeg τ hτ g (fun x hx => by rw [hgz x, hx, zero_mul])
    have h2 : ∑ x, (if τ x = 0 then 0 else g x ^ 2 / τ x) =
        ∑ x, τ x * fPos G d q c C₄ b x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : τ x = 0
      · rw [if_pos hx, hx, zero_mul]
      · rw [if_neg hx, hgz x]
        field_simp
    rw [h2] at h1
    exact h1
  have hF5 : ∑ x, fPos G d q c C₄ b x ^ 4 ≤ C5 * mPos G d q c C₄ b := by
    have h1 := H5 V G hdeg b hb
    have h2 := energyP0_nonneg G d (fPos G d q c C₄ b)
    have h3 : 0 ≤ ∑ v, SCGen.degDefect G d v * fPos G d q c C₄ b v ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (degDefect_nonneg G d hdeg v) (sq_nonneg _)
    linarith
  have hM0 : 0 ≤ mPos G d q c C₄ b :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hb0 v) (hf0 v)
  have hstep8 : ∑ x, τ x * fPos G d q c C₄ b x ^ 2 ≤
      Real.sqrt C5 * (Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (mPos G d q c C₄ b)) := by
    have hcs : ∑ x, τ x * fPos G d q c C₄ b x ^ 2 ≤
        Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (∑ x, (fPos G d q c C₄ b x ^ 2) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h4 : ∑ x, (fPos G d q c C₄ b x ^ 2) ^ 2 = ∑ x, fPos G d q c C₄ b x ^ 4 :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h4] at hcs
    have hs4 : Real.sqrt (∑ x, fPos G d q c C₄ b x ^ 4) ≤
        Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ b) := by
      rw [← Real.sqrt_mul hC5]
      exact Real.sqrt_le_sqrt hF5
    calc ∑ x, τ x * fPos G d q c C₄ b x ^ 2
        ≤ Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (∑ x, fPos G d q c C₄ b x ^ 4) := hcs
      _ ≤ Real.sqrt (∑ x, τ x ^ 2) * (Real.sqrt C5 * Real.sqrt (mPos G d q c C₄ b)) :=
          mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg _)
      _ = Real.sqrt C5 * (Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (mPos G d q c C₄ b)) := by ring
  -- step 6: `Σe'b² ≤ C₀Σb² ≤ C₀ b^⊤Ub`
  have hdiag : ∀ x, 1 ≤ posU G d τ x x := fun x => one_le_posU_diag G d τ (hs x x)
  have hbb : ∑ x, b x ^ 2 ≤ ∑ x, ∑ y, b x * posU G d τ x y * b y :=
    cycle_sq_le_quad (posU G d τ) (fun x y => posU_nonneg G d τ x y) hdiag b hb0
  have hstep9 : ∑ x, SCPos0.posE' G d x * b x ^ 2 ≤
      C0 * ∑ x, ∑ y, b x * posU G d τ x y * b y := by
    have h1 : ∑ x, SCPos0.posE' G d x * b x ^ 2 ≤ C0 * ∑ x, b x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (he'le x) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left hbb hC0)
  -- assembly
  set Qb := ∑ x, ∑ y, b x * posU G d τ x y * b y with hQb
  set S := Real.sqrt (∑ x, τ x ^ 2) * Real.sqrt (mPos G d q c C₄ b) with hS
  have hQb0 : 0 ≤ Qb := hpsd b
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA : ∑ x, SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2 ≤
      ((d : ℝ) + 1) * Cu * (Real.exp 1 * C0 * (CG * ∑ x, ∑ y, B x * posU G d τ x y * B y)) := by
    have hdc : 0 ≤ ((d : ℝ) + 1) * Cu := by positivity
    have hec : 0 ≤ Real.exp 1 * C0 := by positivity
    calc ∑ x, SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2
        ≤ ((d : ℝ) + 1) * Cu * ∑ x, SCPos0.posE' G d x * cycP G d τ B x := hstep3
      _ ≤ ((d : ℝ) + 1) * Cu * (Real.exp 1 * C0 * ∑ z, ∑ y, B z * greenTau G d τ z y * B y) :=
          mul_le_mul_of_nonneg_left hstep4 hdc
      _ ≤ ((d : ℝ) + 1) * Cu * (Real.exp 1 * C0 *
            (CG * ∑ x, ∑ y, B x * posU G d τ x y * B y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep5 hec) hdc
  have hA' : 2 * ∑ x, SCPos0.posE' G d x * SCGen.inMax G (extDart G d q c C₄ b) x ^ 2 ≤
      K * ∑ x, ∑ y, B x * posU G d τ x y * B y := by
    have e : 2 * (((d : ℝ) + 1) * Cu * (Real.exp 1 * C0 *
        (CG * ∑ x, ∑ y, B x * posU G d τ x y * B y))) =
        K * ∑ x, ∑ y, B x * posU G d τ x y * B y := by rw [hK]; ring
    linarith
  have hBB : K * ∑ x, ∑ y, B x * posU G d τ x y * B y ≤
      K * (2 * Qb + 2 * (CD * (Real.sqrt C5 * S))) := by
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h7 : ∑ x, ∑ y, g x * posU G d τ x y * g y ≤ CD * (Real.sqrt C5 * S) :=
      hstep7.trans (mul_le_mul_of_nonneg_left hstep8 hCD)
    linarith
  have hfin : ∑ x, SCPos0.posE' G d x * fPos G d q c C₄ b x ^ 2 ≤
      2 * (C0 * Qb) + K * (2 * Qb + 2 * (CD * (Real.sqrt C5 * S))) := by
    linarith
  have hx1 : 0 ≤ 2 * K * CD * Real.sqrt C5 * Qb := by positivity
  have hx2 : 0 ≤ (2 * C0 + 2 * K) * S := by positivity
  nlinarith

end CritFPTAS.SCPositive
