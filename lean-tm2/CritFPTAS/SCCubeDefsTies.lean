import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# SNCUBE definitions and proved infrastructure, part T: (M4) and the (M2) tie data

Workstream `sncube`; design log `reports/SCCUBE-design.md` (§10, round-1 plan).  **Sorry-free.**
This module was split out of the frozen `SCCubeTies.lean` in round 1 (2026-12-23) so that provers
can import every definition and every proved lemma without importing an open `sorry`.  Every
declaration below is a verbatim copy of its round-0 frozen text (same names, same namespace, same
statement, same definition body); only the module boundary moved.  The open (M2) nodes and the
assembled target `TieData.m2` stay in the frozen skeleton `SCCubeTies.lean`.

Sources (verbatim excerpts; `proof/ties.md`):

* §1: "A permutation `J` is an involution without fixed points on names … Each name occurs at most
  once before we relax the placement constraints. An admissible selection must be closed under `J`.
  Suppose a nonnegative list of components has these bounds, with budget `ℰ ≥ 1` and `a > 0`
  sufficiently small. 1. Components with an absolute bound have total at most `aℰ`, even after a
  factor `C_*` per name, `C_*` a sufficiently large absolute constant. 2. Components carrying one
  name have total vector `g` on names of norm at most `a√ℰ`. 3. Components carrying two names have
  total matrix `K`, summing both orientations, with `K_{i,Ji} = 0, ‖K‖_{2→2} ≤ a,
  ‖K‖_HS ≤ a√ℰ`. (M1) … Unordered collections of the components with no repeated occurrence and the
  stated ties have total at most `exp(C a ℰ)`. (M2) If `h` names are already fixed and distinct,
  allow another `C_*^h` on the right for completing their ties."
  Explicit constants (W-D §3.6, `checks/WD/m2_ties.py`): `C_* = e^{5/2}`, `C = 4`, `a ≤ 1/2`.
* §3: "Write the expression at fixed exterior data as `Σ_L c_L χ_L`, where `χ_L` is the product of
  the normalized centered functions of the priority at each marked time, of modulus at most one.
  The coefficient `c_L` includes the entire remaining placement sum, independent of these draws.
  For unequal sets of times the products are orthogonal by integrating a draw in the symmetric
  difference. … Taking `w_L = D_ε^k e^{2εl}` with `D_ε` large gives
  `sup_T Σ_{L:T(L)=T} w_L^{-1} ≤ 2`, including the empty list. Therefore
  `E_priority |Σ_L c_L χ_L|² ≤ 2 Σ_L w_L |c_L|²`. (M4)"
  The last paragraph of `words.md` §5 is the same argument (merged, R-18).

## Generic form (judgment calls, design log §3)

* (M2): a selection is a `Finset` of components ("no repeated occurrence"), with pairwise disjoint
  name sets ("each name occurs at most once"), disjoint from the fixed names `F`, and with
  `F ∪ names` closed under `J` (the W-D formal restatement).  `‖K‖_{2→2} ≤ a` is the bilinear
  bound `xᵀKy ≤ a‖x‖‖y‖` for all real `x, y` (equivalent).  Norm bounds are stated squared.
* (M4): priorities are independent draws from finite laws `μ_t` (the source's laws are finite:
  quadrature nodes, `pivots.md` §4); the centered factor may depend on the list `L` as well as on
  the time (more general than the source); the constant `2` is a parameter `B` (the source is
  `m4_two`, `B = 2`).  **Consumer obligation M4-COUNT** (design log §3.5): the class-sum
  hypothesis `hB` (`sup_T Σ_{L : T(L)=T} w_L^{-1} ≤ 2`) is derived by the consumer from the
  `2^{|T|}` consecutive-block count and (W3) (ties §3; words §5, last paragraph).

## Contents (all PROVED, standard axioms)

Targets: (M4) `m4`, `m4_two`.  Definitions: `prodAvg`, `prodAvgR`, `chi`, `TieClass`, `TieData`,
`tieCstar`, `TieData.Admissible`, `TieData.total`, `TieData.total23`, `TieData.gVec`,
`TieData.Kmat`, `TieData.class1Mass`, `TieData.M1Hyp`.  Proved nodes: `prodAvg_prod`,
`prodAvg_orth`, `norm_prodAvg_le`, `TieData.m2_split`, `TieData.m2_class1`.
-/

namespace CritFPTAS.SCCube

open Finset

/-! ## (M4): the priority square -/

section M4

variable {Tm : Type*} [Fintype Tm] [DecidableEq Tm] {Ω : Tm → Type*} [∀ t, Fintype (Ω t)]

/-- Expectation under the product of the finite laws `μ_t` (independent priorities). -/
noncomputable def prodAvg (μ : ∀ t, Ω t → ℝ) (F : (∀ t, Ω t) → ℂ) : ℂ :=
  ∑ ω : (∀ t, Ω t), (∏ t, (μ t (ω t) : ℂ)) * F ω

/-- Real expectation under the product law. -/
noncomputable def prodAvgR (μ : ∀ t, Ω t → ℝ) (F : (∀ t, Ω t) → ℝ) : ℝ :=
  ∑ ω : (∀ t, Ω t), (∏ t, μ t (ω t)) * F ω

/-- The product of the centered factors over the marked times `T`. -/
def chi (T : Finset Tm) (f : ∀ t, Ω t → ℂ) (ω : ∀ t, Ω t) : ℂ := ∏ t ∈ T, f t (ω t)

/-- Independence: the expectation of a product of one-coordinate functions factorizes. -/
theorem prodAvg_prod (μ : ∀ t, Ω t → ℝ) (g : ∀ t, Ω t → ℂ) :
    prodAvg μ (fun ω => ∏ t, g t (ω t)) = ∏ t, ∑ x, (μ t x : ℂ) * g t x := by
  unfold prodAvg
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- **Orthogonality** (`ties.md` §3: "For unequal sets of times the products are orthogonal by
integrating a draw in the symmetric difference"). -/
theorem prodAvg_orth (μ : ∀ t, Ω t → ℝ) (T T' : Finset Tm) (hT : T ≠ T') (f f' : ∀ t, Ω t → ℂ)
    (hf : ∀ t ∈ T, ∑ x, (μ t x : ℂ) * f t x = 0) (hf' : ∀ t ∈ T', ∑ x, (μ t x : ℂ) * f' t x = 0) :
    prodAvg μ (fun ω => chi T f ω * (starRingEnd ℂ) (chi T' f' ω)) = 0 := by
  set g : ∀ t, Ω t → ℂ := fun t x =>
    (if t ∈ T then f t x else 1) * (starRingEnd ℂ) (if t ∈ T' then f' t x else 1) with hg
  have e : ∀ ω : (∀ t, Ω t), chi T f ω * (starRingEnd ℂ) (chi T' f' ω) = ∏ t, g t (ω t) := by
    intro ω
    simp only [hg, chi, Finset.prod_mul_distrib, ← map_prod]
    rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]
  simp_rw [e]
  rw [prodAvg_prod]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, ¬ (t₀ ∈ T ↔ t₀ ∈ T') := by
    by_contra h
    push Not at h
    exact hT (Finset.ext h)
  refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
  by_cases h1 : t₀ ∈ T
  · have h2 : t₀ ∉ T' := fun h2 => ht₀ ⟨fun _ => h2, fun _ => h1⟩
    simp only [hg, if_pos h1, if_neg h2, map_one, mul_one]
    exact hf t₀ h1
  · have h2 : t₀ ∈ T' := by tauto
    simp only [hg, if_neg h1, if_pos h2, one_mul]
    have : ∑ x, (μ t₀ x : ℂ) * (starRingEnd ℂ) (f' t₀ x) =
        (starRingEnd ℂ) (∑ x, (μ t₀ x : ℂ) * f' t₀ x) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, Complex.conj_ofReal]
    rw [this, hf' t₀ h2, map_zero]

/-- Under a probability law, the expectation of a function of modulus `≤ 1` has modulus `≤ 1`. -/
theorem norm_prodAvg_le (μ : ∀ t, Ω t → ℝ) (hμ0 : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
    (F : (∀ t, Ω t) → ℂ) (hF : ∀ ω, ‖F ω‖ ≤ 1) : ‖prodAvg μ F‖ ≤ 1 := by
  unfold prodAvg
  have hsum : ∑ ω : (∀ t, Ω t), ∏ t, μ t (ω t) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun t _ => hμ1 t
  calc ‖∑ ω : (∀ t, Ω t), (∏ t, (μ t (ω t) : ℂ)) * F ω‖
      ≤ ∑ ω : (∀ t, Ω t), ‖(∏ t, (μ t (ω t) : ℂ)) * F ω‖ := norm_sum_le _ _
    _ ≤ ∑ ω : (∀ t, Ω t), ∏ t, μ t (ω t) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun t _ => hμ0 t (ω t))]
        calc (∏ t, μ t (ω t)) * ‖F ω‖ ≤ (∏ t, μ t (ω t)) * 1 :=
              mul_le_mul_of_nonneg_left (hF ω) (Finset.prod_nonneg fun t _ => hμ0 t (ω t))
          _ = ∏ t, μ t (ω t) := mul_one _
    _ = 1 := hsum

/-- **(M4)** (`proof/ties.md` §3, verbatim in the module docstring), with a general constant `B`:
if `χ_L` is the product over the marked times `T(L)` of centered factors of modulus `≤ 1`, the
coefficients `c_L` are constants and `Σ_{L : T(L) = T₀} w_L^{-1} ≤ B` for every `T₀`, then
`E |Σ_L c_L χ_L|² ≤ B Σ_L w_L |c_L|²`. -/
theorem m4 {Lst : Type*} [Fintype Lst] (μ : ∀ t, Ω t → ℝ) (hμ0 : ∀ t x, 0 ≤ μ t x)
    (hμ1 : ∀ t, ∑ x, μ t x = 1) (T : Lst → Finset Tm) (f : Lst → ∀ t, Ω t → ℂ)
    (hcent : ∀ L, ∀ t ∈ T L, ∑ x, (μ t x : ℂ) * f L t x = 0) (hbd : ∀ L t x, ‖f L t x‖ ≤ 1)
    (c : Lst → ℂ) (w : Lst → ℝ) (hw : ∀ L, 0 < w L) (B : ℝ)
    (hB : ∀ T₀ : Finset Tm, ∑ L ∈ Finset.univ.filter (fun L => T L = T₀), (w L)⁻¹ ≤ B) :
    prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2) ≤ B * ∑ L, w L * ‖c L‖ ^ 2 := by
  classical
  -- `|χ| ≤ 1`
  have hchi : ∀ L ω, ‖chi (T L) (f L) ω‖ ≤ 1 := by
    intro L ω
    simp only [chi]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun t _ => norm_nonneg _) fun t _ => hbd L t (ω t)
  -- expand the square
  have hexp : (prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2) : ℂ) =
      ∑ L, ∑ L', c L * (starRingEnd ℂ) (c L') *
        prodAvg μ (fun ω => chi (T L) (f L) ω * (starRingEnd ℂ) (chi (T L') (f L') ω)) := by
    have : ∀ ω : (∀ t, Ω t), ((‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ L, ∑ L', c L * (starRingEnd ℂ) (c L') *
          (chi (T L) (f L) ω * (starRingEnd ℂ) (chi (T L') (f L') ω)) := by
      intro ω
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L' _ => ?_
      rw [map_mul]
      ring
    unfold prodAvgR prodAvg
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_prod, this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L' _ => ?_
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  set E : Lst → Lst → ℂ := fun L L' =>
    prodAvg μ (fun ω => chi (T L) (f L) ω * (starRingEnd ℂ) (chi (T L') (f L') ω)) with hE
  -- each mixed expectation: zero off the diagonal classes, modulus `≤ 1` on them
  have hE0 : ∀ L L', T L ≠ T L' → E L L' = 0 := fun L L' h =>
    prodAvg_orth μ (T L) (T L') h (f L) (f L') (hcent L) (hcent L')
  have hE1 : ∀ L L', ‖E L L'‖ ≤ 1 := by
    intro L L'
    refine norm_prodAvg_le μ hμ0 hμ1 _ fun ω => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hchi L ω) (norm_nonneg _) (hchi L' ω)
  set a : Lst → ℝ := fun L => ‖c L‖ with ha
  have hreal : prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2) ≤
      ∑ L, ∑ L', (if T L' = T L then a L * a L' else 0) := by
    have h1 : prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2) =
        (∑ L, ∑ L', c L * (starRingEnd ℂ) (c L') * E L L').re := by
      rw [← hexp, Complex.ofReal_re]
    rw [h1]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun L _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun L' _ => ?_)))
    split_ifs with h
    · rw [norm_mul, norm_mul, Complex.norm_conj]
      calc ‖c L‖ * ‖c L'‖ * ‖E L L'‖ ≤ ‖c L‖ * ‖c L'‖ * 1 :=
            mul_le_mul_of_nonneg_left (hE1 L L') (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = a L * a L' := by rw [mul_one]
    · rw [hE0 L L' (Ne.symm h), mul_zero, norm_zero]
  -- AM-GM inside each class
  have hamgm : ∀ L L', a L * a L' ≤
      (w L * a L ^ 2 * (w L')⁻¹ + w L' * a L' ^ 2 * (w L)⁻¹) / 2 := by
    intro L L'
    have hw1 := hw L
    have hw2 := hw L'
    have key : 0 ≤ (w L * a L - w L' * a L') ^ 2 / (w L * w L') :=
      div_nonneg (sq_nonneg _) (mul_pos hw1 hw2).le
    have e1 : (w L * a L ^ 2 * (w L')⁻¹ + w L' * a L' ^ 2 * (w L)⁻¹) / 2 - a L * a L' =
        (w L * a L - w L' * a L') ^ 2 / (w L * w L') / 2 := by
      field_simp
      ring
    linarith
  have hhalf : ∀ L, ∑ L', (if T L' = T L then w L * a L ^ 2 * (w L')⁻¹ else 0) ≤
      B * (w L * a L ^ 2) := by
    intro L
    rw [← Finset.sum_filter]
    simp_rw [mul_comm (w L * a L ^ 2)]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hB (T L)) (mul_nonneg (hw L).le (sq_nonneg _))
  calc prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2)
      ≤ ∑ L, ∑ L', (if T L' = T L then a L * a L' else 0) := hreal
    _ ≤ ∑ L, ∑ L', (if T L' = T L then
          (w L * a L ^ 2 * (w L')⁻¹ + w L' * a L' ^ 2 * (w L)⁻¹) / 2 else 0) :=
        Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun L' _ => by
          split_ifs
          · exact hamgm L L'
          · exact le_rfl
    _ = (∑ L, ∑ L', (if T L' = T L then w L * a L ^ 2 * (w L')⁻¹ else 0)) / 2 +
        (∑ L, ∑ L', (if T L' = T L then w L' * a L' ^ 2 * (w L)⁻¹ else 0)) / 2 := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L' _ => ?_
        split_ifs <;> ring
    _ = (∑ L, ∑ L', (if T L' = T L then w L * a L ^ 2 * (w L')⁻¹ else 0)) := by
        have hsym : ∑ L, ∑ L', (if T L' = T L then w L' * a L' ^ 2 * (w L)⁻¹ else 0) =
            ∑ L, ∑ L', (if T L' = T L then w L * a L ^ 2 * (w L')⁻¹ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun L' _ => ?_
          by_cases h : T L = T L'
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [hsym]
        ring
    _ ≤ ∑ L, B * (w L * a L ^ 2) := Finset.sum_le_sum fun L _ => hhalf L
    _ = B * ∑ L, w L * ‖c L‖ ^ 2 := by rw [Finset.mul_sum]

/-- **(M4)** at the source's constant `2`: `E |Σ_L c_L χ_L|² ≤ 2 Σ_L w_L |c_L|²` when
`sup_T Σ_{L:T(L)=T} w_L^{-1} ≤ 2`. -/
theorem m4_two {Lst : Type*} [Fintype Lst] (μ : ∀ t, Ω t → ℝ) (hμ0 : ∀ t x, 0 ≤ μ t x)
    (hμ1 : ∀ t, ∑ x, μ t x = 1) (T : Lst → Finset Tm) (f : Lst → ∀ t, Ω t → ℂ)
    (hcent : ∀ L, ∀ t ∈ T L, ∑ x, (μ t x : ℂ) * f L t x = 0) (hbd : ∀ L t x, ‖f L t x‖ ≤ 1)
    (c : Lst → ℂ) (w : Lst → ℝ) (hw : ∀ L, 0 < w L)
    (hB : ∀ T₀ : Finset Tm, ∑ L ∈ Finset.univ.filter (fun L => T L = T₀), (w L)⁻¹ ≤ 2) :
    prodAvgR μ (fun ω => ‖∑ L, c L * chi (T L) (f L) ω‖ ^ 2) ≤ 2 * ∑ L, w L * ‖c L‖ ^ 2 :=
  m4 μ hμ0 hμ1 T f hcent hbd c w hw 2 hB

end M4

/-! ## (M2): the tie bound -/

/-- The three classes of `ties.md` §1: absolute bound, one name, two names. -/
inductive TieClass
  | abs
  | one
  | two
  deriving DecidableEq

/-- Tie data (`ties.md` §1): a fixed-point-free involution `J` on names, and components with a
class, a name set and a nonnegative weight. -/
structure TieData (Name Comp : Type*) where
  J : Name → Name
  J_invol : ∀ i, J (J i) = i
  J_ne : ∀ i, J i ≠ i
  cls : Comp → TieClass
  names : Comp → Finset Name
  w : Comp → ℝ
  w_nonneg : ∀ c, 0 ≤ w c
  one_card : ∀ c, cls c = .one → (names c).card = 1
  two_card : ∀ c, cls c = .two → (names c).card = 2

/-- The absolute constant `C_* = e^{5/2}` (W-D §3.6). -/
noncomputable def tieCstar : ℝ := Real.exp (5 / 2)

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

/-- An admissible selection with fixed names `F`: pairwise disjoint name sets ("each name occurs at
most once"), disjoint from `F`, and `F ∪ names` closed under `J`. -/
def Admissible (F : Finset Name) (Sel : Finset Comp) : Prop :=
  (∀ c ∈ Sel, ∀ c' ∈ Sel, c ≠ c' → Disjoint (D.names c) (D.names c')) ∧
  (∀ c ∈ Sel, Disjoint (D.names c) F) ∧
  (∀ i ∈ F ∪ Sel.biUnion D.names, D.J i ∈ F ∪ Sel.biUnion D.names)

open Classical in
/-- The total of (M2): `Σ` over admissible selections of the product of the weights. -/
noncomputable def total (F : Finset Name) : ℝ :=
  ∑ Sel ∈ (Finset.univ : Finset Comp).powerset.filter (D.Admissible F), ∏ c ∈ Sel, D.w c

open Classical in
/-- The total over admissible selections made of class-2 and class-3 components only (the part
left after fixing the class-1 components, with their names added to the fixed set). -/
noncomputable def total23 (S : Finset Name) : ℝ :=
  ∑ Sel ∈ ((Finset.univ : Finset Comp).filter (fun c => D.cls c ≠ .abs)).powerset.filter
    (D.Admissible S), ∏ c ∈ Sel, D.w c

open Classical in
/-- The class-2 vector `g_i = Σ_{c one-name at i} w_c`. -/
noncomputable def gVec (i : Name) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => D.cls c = .one ∧ i ∈ D.names c), D.w c

open Classical in
/-- The class-3 matrix, summing both orientations: `K_{ij} = Σ_{c two-name ∋ i,j, i ≠ j} w_c`. -/
noncomputable def Kmat (i j : Name) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => D.cls c = .two ∧ i ∈ D.names c ∧ j ∈ D.names c ∧ i ≠ j),
    D.w c

open Classical in
/-- The class-1 mass with the factor `C_*` per name. -/
noncomputable def class1Mass : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => D.cls c = .abs), D.w c * tieCstar ^ (D.names c).card

/-- The hypotheses (M1) with budget `ℰ` and parameter `a`. -/
structure M1Hyp (a E : ℝ) : Prop where
  ha0 : 0 < a
  ha : a ≤ 1 / 2
  hE : 1 ≤ E
  class1 : D.class1Mass ≤ a * E
  class2 : ∑ i, D.gVec i ^ 2 ≤ a ^ 2 * E
  opnorm : ∀ x y : Name → ℝ, ∑ i, ∑ j, x i * D.Kmat i j * y j ≤
    a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)
  hs : ∑ i, ∑ j, D.Kmat i j ^ 2 ≤ a ^ 2 * E
  KJ : ∀ i, D.Kmat i (D.J i) = 0

omit [Fintype Name] in
/-- **Node M2-SPLIT** (`ties.md` §1: "Fix the class 1 components and let `S` be the set of their
names and the extra prescribed names"): splitting a selection into its class-1 part `A` and the
rest. -/
theorem m2_split (F : Finset Name) :
    D.total F ≤ ∑ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
      (∏ c ∈ A, D.w c) * D.total23 (F ∪ A.biUnion D.names) := by
  classical
  unfold total total23
  set Ab := Finset.univ.filter (fun c => D.cls c = .abs) with hAb
  set NA := Finset.univ.filter (fun c => D.cls c ≠ .abs) with hNA
  -- each admissible selection is the disjoint union of its class-1 part and the rest
  have key : ∀ Sel ∈ (Finset.univ : Finset Comp).powerset.filter (D.Admissible F),
      Sel.filter (fun c => D.cls c = .abs) ∈ Ab.powerset ∧
      Sel.filter (fun c => D.cls c ≠ .abs) ∈ NA.powerset.filter
        (D.Admissible (F ∪ (Sel.filter (fun c => D.cls c = .abs)).biUnion D.names)) := by
    intro Sel hSel
    obtain ⟨hdisj, hF, hJ⟩ := (Finset.mem_filter.1 hSel).2
    refine ⟨Finset.mem_powerset.2 fun c hc => ?_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      fun c hc => ?_, ?_, ?_, ?_⟩⟩
    · simp only [hAb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 hc).2
    · simp only [hNA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 hc).2
    · intro c hc c' hc' hne
      exact hdisj c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 hne
    · intro c hc
      rw [Finset.disjoint_union_right]
      refine ⟨hF c (Finset.mem_filter.1 hc).1, ?_⟩
      rw [Finset.disjoint_biUnion_right]
      intro c' hc'
      refine hdisj c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 ?_
      rintro rfl
      exact (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2
    · have hU : F ∪ (Sel.filter (fun c => D.cls c = .abs)).biUnion D.names ∪
          (Sel.filter (fun c => D.cls c ≠ .abs)).biUnion D.names = F ∪ Sel.biUnion D.names := by
        ext i
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ((h | ⟨c, ⟨hc, _⟩, hi⟩) | ⟨c, ⟨hc, _⟩, hi⟩)
          · exact Or.inl h
          · exact Or.inr ⟨c, hc, hi⟩
          · exact Or.inr ⟨c, hc, hi⟩
        · rintro (h | ⟨c, hc, hi⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hcl : D.cls c = .abs
            · exact Or.inl (Or.inr ⟨c, ⟨hc, hcl⟩, hi⟩)
            · exact Or.inr ⟨c, ⟨hc, hcl⟩, hi⟩
      rw [hU]
      exact hJ
  have hsplit : ∀ Sel : Finset Comp, ∏ c ∈ Sel, D.w c =
      (∏ c ∈ Sel.filter (fun c => D.cls c = .abs), D.w c) *
        ∏ c ∈ Sel.filter (fun c => D.cls c ≠ .abs), D.w c := fun Sel =>
    (Finset.prod_filter_mul_prod_filter_not Sel _ _).symm
  -- the injective map `Sel ↦ (A, rest)` into the sigma set
  set S0 := (Finset.univ : Finset Comp).powerset.filter (D.Admissible F) with hS0
  let e : Finset Comp → (Σ _ : Finset Comp, Finset Comp) := fun Sel =>
    ⟨Sel.filter (fun c => D.cls c = .abs), Sel.filter (fun c => D.cls c ≠ .abs)⟩
  let g : (Σ _ : Finset Comp, Finset Comp) → ℝ := fun x => (∏ c ∈ x.1, D.w c) * ∏ c ∈ x.2, D.w c
  have hinj : Set.InjOn e (S0 : Set (Finset Comp)) := by
    intro Sel₁ _ Sel₂ _ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    rw [← Finset.filter_union_filter_not_eq (fun c => D.cls c = .abs) Sel₁,
      ← Finset.filter_union_filter_not_eq (fun c => D.cls c = .abs) Sel₂, h.1, h.2]
  calc ∑ Sel ∈ S0, ∏ c ∈ Sel, D.w c = ∑ Sel ∈ S0, g (e Sel) :=
        Finset.sum_congr rfl fun Sel _ => hsplit Sel
    _ = ∑ x ∈ S0.image e, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Ab.powerset.sigma (fun A => NA.powerset.filter
          (D.Admissible (F ∪ A.biUnion D.names))), g x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          mul_nonneg (Finset.prod_nonneg fun c _ => D.w_nonneg c)
            (Finset.prod_nonneg fun c _ => D.w_nonneg c)
        intro x hx
        obtain ⟨Sel, hSel, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_sigma.2 (key Sel hSel)
    _ = ∑ A ∈ Ab.powerset, (∏ c ∈ A, D.w c) * ∑ Sel ∈ NA.powerset.filter
          (D.Admissible (F ∪ A.biUnion D.names)), ∏ c ∈ Sel, D.w c := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]

omit [Fintype Name] [DecidableEq Name] [DecidableEq Comp] in
/-- **Node M2-CLASS1** (`ties.md` §1, class 1: "total at most `aℰ`, even after a factor `C_*` per
name"): the unordered collections of class-1 components cost at most `e^{aℰ}`. -/
theorem m2_class1 (a E : ℝ) (h1 : D.class1Mass ≤ a * E) :
    ∑ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
      ∏ c ∈ A, D.w c * tieCstar ^ (D.names c).card ≤ Real.exp (a * E) := by
  classical
  have hnn : ∀ c, 0 ≤ D.w c * tieCstar ^ (D.names c).card := fun c =>
    mul_nonneg (D.w_nonneg c) (pow_nonneg (Real.exp_pos _).le _)
  rw [← Finset.prod_one_add]
  calc ∏ c ∈ Finset.univ.filter (fun c => D.cls c = .abs), (1 + D.w c * tieCstar ^ (D.names c).card)
      ≤ Real.exp (∑ c ∈ Finset.univ.filter (fun c => D.cls c = .abs),
          D.w c * tieCstar ^ (D.names c).card) := Real.prod_one_add_le_exp_sum _ hnn
    _ ≤ Real.exp (a * E) := Real.exp_le_exp.2 h1

end TieData

end CritFPTAS.SCCube
