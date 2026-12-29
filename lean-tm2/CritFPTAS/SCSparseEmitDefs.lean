import CritFPTAS.SCInterpBasic
import CritFPTAS.SCProbDefs
import CritFPTAS.SCProbMart
import CritFPTAS.SCProbDV
import CritFPTAS.SCForestCharge

/-!
# SPARSE-EMIT (obligation `sparseemit`): definitions, statements and shared helpers (sorry-free)

Design report: `formalization/reports/SPARSEEMIT-design.md`. Source: `proof/sparse.md` §7
(labels (S15)–(S17)), `proof/chain.md` §2 (`(R3)` coupling) and `:167` (`(S15)` discharge),
`proof/pivots.md` §2.2 (`(S17)` for `(V6)`). DAG row: `CORRECTED-DAG.md` §2.4 `SPARSE-EMIT`;
simplification `SPINCORE-SIMPLIFIED.md` R-13 (two-state chain × i.i.d. window queue).

This module is sorry-free and imports only sorry-free upstream definition/basic modules
(`SCInterpBasic` → `SCInterpDefs`, `SCSparseDefs`) and root modules (`SCProbMart`, `SCProbDV`,
`SCForestCharge`, `AHPivotIds`). Every object is a fixed Lean definition (P16 rule 2).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit

open Finset AH SCProb SCSparse SCInterp SCArms SCForest SCGreen SCClock

/-! ## §1. Basic distance and mixing-rate helpers -/

/-- Symmetric distance `|a − b|` on `ℕ` (matches `SCSparse.lagD`). -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natDist_self (a : ℕ) : natDist a a = 0 := by simp [natDist]

theorem natDist_symm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

theorem natDist_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist; omega

/-- Uniform mixing rate `qMix R = 1 − 1/(2(R+1))` dominating both `1/d` (`d ≥ 2`) and the
`R`-window indicator (`1 ≤ 2 · (qMix R)^k` for `k < R`; `sparse.md:257`, `pivots.md:88`). -/
def qMix (R : ℕ) : ℝ := 1 - 1 / (2 * ((R : ℝ) + 1))

theorem qMix_nonneg (R : ℕ) : 0 ≤ qMix R := by
  unfold qMix
  have h1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h2 : 1 / (2 * ((R : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

theorem qMix_lt_one (R : ℕ) : qMix R < 1 := by
  unfold qMix
  have hpos : (0 : ℝ) < 1 / (2 * ((R : ℝ) + 1)) := by positivity
  linarith

theorem one_sub_qMix (R : ℕ) : 1 - qMix R = 1 / (2 * ((R : ℝ) + 1)) := by
  unfold qMix; ring

theorem one_div_one_sub_qMix (R : ℕ) : 1 / (1 - qMix R) = 2 * ((R : ℝ) + 1) := by
  rw [one_sub_qMix, one_div_one_div]

theorem pd_le_qMix {d : ℕ} (hd : 2 ≤ d) (R : ℕ) : pd d ≤ qMix R := by
  unfold pd qMix
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpd : 1 / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hR : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h2 : 1 / (2 * ((R : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Bernoulli lower bound on `qMix R`: for `k ≤ R`, `1 ≤ 2 · (qMix R)^k`. -/
theorem one_le_two_mul_qMix_pow {R k : ℕ} (hk : k ≤ R) : 1 ≤ 2 * (qMix R) ^ k := by
  set x : ℝ := 1 / (2 * ((R : ℝ) + 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1x : 0 ≤ 1 - x := by linarith
      calc 1 - ((m : ℝ) + 1) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
            have : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
            nlinarith
        _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
  have hkx : (k : ℝ) * x ≤ 1 / 2 := by
    rw [hx]
    have hkR : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < 2 * ((R : ℝ) + 1) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hq : 1 / 2 ≤ (qMix R) ^ k := by
    calc (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * x := by linarith
      _ ≤ (1 - x) ^ k := hbern k
      _ = (qMix R) ^ k := rfl
  linarith

/-! ## §2. Stationary two-state chain and product-chain model (R-13) -/

/-- Expectation under the stationary two-state chain `AH.statLaw d t` (`chain.md:48`). -/
def statChainExp (d t : ℕ) (f : (Fin t → Bool) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, AH.statLaw d t I * f I

/-- List-history transition kernel for the stationary two-state chain (`sparse.md:258`). -/
def statKer (d : ℕ) (v : List Bool) (a : Bool) : ℝ :=
  match v.getLast? with
  | none => AH.chainInit d a
  | some x => AH.chainTrans d x a

/-- Independent product probability weights on `Fin n → β`. -/
def indepLaw {n : ℕ} {β : Type*} (ν : Fin n → β → ℝ) (ξ : Fin n → β) : ℝ :=
  ∏ q : Fin n, ν q (ξ q)

/-- A family of finite probability distributions indexed by `Fin n`. -/
def IsProbFamily {n : ℕ} {β : Type*} [Fintype β] (ν : Fin n → β → ℝ) : Prop :=
  (∀ q x, 0 ≤ ν q x) ∧ (∀ q, ∑ x, ν q x = 1)

/-- Expectation under the product of the stationary chain `I` and independent variables `ξ`
(`pivots.md:85`, `SPINCORE-SIMPLIFIED` R-13). -/
def prodChainExp (d t R : ℕ) {β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ)
    (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, AH.statLaw d t I *
    ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * f (I, ξ)

/-- The `R`-window `(ξ_l, …, ξ_{l+R-1})` attached to departure `l : Fin t` (`pivots.md:85`). -/
def winSlice {t R : ℕ} {β : Type*} (ξ : Fin (t + R) → β) (l : Fin t) : Fin R → β :=
  fun r => ξ ⟨l.1 + r.1, by omega⟩

/-- Block bounded-difference property for a function of `(I, ξ)`: changing spin `I_l` costs at
most `C l`, and changing `ξ_q` costs at most `Σ_{l ≤ q < l + R} C l` (`sparse.md:258`). -/
def BlockLipschitz {t R : ℕ} {β : Type*} (C : Fin t → ℝ)
    (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) : Prop :=
  (∀ I ξ l b, |f (Function.update I l b, ξ) - f (I, ξ)| ≤ C l) ∧
  (∀ I ξ q x, |f (I, Function.update ξ q x) - f (I, ξ)| ≤
    ∑ l ∈ Finset.univ.filter (fun l : Fin t => l.1 ≤ q.1 ∧ q.1 < l.1 + R), C l)

theorem indepLaw_nonneg {n : ℕ} {β : Type*} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) (ξ : Fin n → β) : 0 ≤ indepLaw ν ξ :=
  Finset.prod_nonneg fun q _ => hν.1 q (ξ q)

theorem sum_indepLaw {n : ℕ} {β : Type*} [Fintype β] {ν : Fin n → β → ℝ}
    (hν : IsProbFamily ν) : ∑ ξ : Fin n → β, indepLaw ν ξ = 1 := by
  unfold indepLaw
  rw [← Fintype.prod_sum ν]
  exact Finset.prod_eq_one fun q _ => hν.2 q

theorem statChainExp_const {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (c : ℝ) :
    statChainExp d t (fun _ => c) = c := by
  unfold statChainExp
  rw [← Finset.sum_mul, AH.statLaw_sum hd t, one_mul]

theorem statChainExp_nonneg {d : ℕ} (hd : 2 ≤ d) (t : ℕ) {f : (Fin t → Bool) → ℝ}
    (hf : ∀ I, 0 ≤ f I) : 0 ≤ statChainExp d t f :=
  Finset.sum_nonneg fun I _ => mul_nonneg (AH.statLaw_nonneg hd t I) (hf I)

theorem statChainExp_mono {d : ℕ} (hd : 2 ≤ d) (t : ℕ) {f g : (Fin t → Bool) → ℝ}
    (h : ∀ I, f I ≤ g I) : statChainExp d t f ≤ statChainExp d t g :=
  Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h I) (AH.statLaw_nonneg hd t I)

theorem statChainExp_mul_const (d t : ℕ) (c : ℝ) (f : (Fin t → Bool) → ℝ) :
    statChainExp d t (fun I => c * f I) = c * statChainExp d t f := by
  unfold statChainExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem prodChainExp_const {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν) (c : ℝ) :
    prodChainExp d t R ν (fun _ => c) = c := by
  unfold prodChainExp
  simp_rw [← Finset.sum_mul, sum_indepLaw hν, one_mul]
  rw [AH.statLaw_sum hd t, one_mul]

theorem prodChainExp_nonneg {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    {f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ prodChainExp d t R ν f :=
  Finset.sum_nonneg fun I _ => mul_nonneg (AH.statLaw_nonneg hd t I)
    (Finset.sum_nonneg fun ξ _ => mul_nonneg (indepLaw_nonneg hν ξ) (hf (I, ξ)))

theorem prodChainExp_mono {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    {f g : (Fin t → Bool) × (Fin (t + R) → β) → ℝ} (h : ∀ p, f p ≤ g p) :
    prodChainExp d t R ν f ≤ prodChainExp d t R ν g :=
  Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h (I, ξ)) (indepLaw_nonneg hν ξ))
    (AH.statLaw_nonneg hd t I)

theorem prodChainExp_add (d t R : ℕ) {β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ)
    (f g : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) :
    prodChainExp d t R ν (fun p => f p + g p) =
      prodChainExp d t R ν f + prodChainExp d t R ν g := by
  unfold prodChainExp
  simp only [mul_add, Finset.sum_add_distrib]

theorem prodChainExp_mul_const (d t R : ℕ) {β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ)
    (c : ℝ) (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) :
    prodChainExp d t R ν (fun p => c * f p) = c * prodChainExp d t R ν f := by
  unfold prodChainExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← mul_assoc, mul_comm c (AH.statLaw d t I), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => by ring

/-- Product-chain expectation as a single sum over the product finite type. -/
def prodWeight (d t R : ℕ) {β : Type*} (ν : Fin (t + R) → β → ℝ)
    (p : (Fin t → Bool) × (Fin (t + R) → β)) : ℝ :=
  AH.statLaw d t p.1 * indepLaw ν p.2

theorem prodWeight_nonneg {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν)
    (p : (Fin t → Bool) × (Fin (t + R) → β)) : 0 ≤ prodWeight d t R ν p :=
  mul_nonneg (AH.statLaw_nonneg hd t p.1) (indepLaw_nonneg hν p.2)

theorem sum_prodWeight {d : ℕ} (hd : 2 ≤ d) (t R : ℕ) {β : Type*} [Fintype β]
    {ν : Fin (t + R) → β → ℝ} (hν : IsProbFamily ν) :
    ∑ p : (Fin t → Bool) × (Fin (t + R) → β), prodWeight d t R ν p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prodWeight, ← Finset.mul_sum, sum_indepLaw hν, mul_one]
  exact AH.statLaw_sum hd t

theorem prodChainExp_eq_sum_prodWeight (d t R : ℕ) {β : Type*} [Fintype β]
    (ν : Fin (t + R) → β → ℝ) (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) :
    prodChainExp d t R ν f =
      ∑ p : (Fin t → Bool) × (Fin (t + R) → β), prodWeight d t R ν p * f p := by
  rw [Fintype.sum_prod_type]
  unfold prodChainExp prodWeight
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => by ring

/-! ## §3. Emissions, perturbations, (S15) and (S16)–(S17) shapes -/

/-- Evaluate an emission `e` at root `i` with departure owner `own i < t` (`0` outside `[0, t)`). -/
def evalEmit {V : Type*} {t R : ℕ} {β : Type*} (own : V → ℕ)
    (e : V → Bool → (Fin R → β) → ℝ)
    (p : (Fin t → Bool) × (Fin (t + R) → β)) (i : V) : ℝ :=
  if h : own i < t then
    e i (p.1 ⟨own i, h⟩) (winSlice p.2 ⟨own i, h⟩)
  else 0

/-- Expectation `E_*[e_i]` of an emission at root `i` (`sparse.md:235`). -/
def emitMean (d t R : ℕ) {V β : Type*} [Fintype β] (ν : Fin (t + R) → β → ℝ) (own : V → ℕ)
    (e : V → Bool → (Fin R → β) → ℝ) (i : V) : ℝ :=
  prodChainExp d t R ν (fun p => evalEmit own e p i)

/-- Perturbed complex label vector `Y(v) = Y^0 + Σ_a v_a R^a` (`sparse.md:243`). -/
def evalPert {V : Type*} {t R b : ℕ} {β : Type*} (own : V → ℕ)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (v : Fin b → ℂ) (p : (Fin t → Bool) × (Fin (t + R) → β)) (i : V) : ℂ :=
  (evalEmit own Y0 p i : ℂ) + ∑ a : Fin b, v a * (evalEmit own (Rvec a) p i : ℂ)

/-- Unified emission difference `D^0 = Y^0 − u`, `D^{a+1} = R^a` (`sparse.md:253`). -/
def emitDiff {V : Type*} {t R b : ℕ} {β : Type*} (own : V → ℕ) (u : V → ℝ)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (α : Option (Fin b)) (p : (Fin t → Bool) × (Fin (t + R) → β)) (i : V) : ℝ :=
  match α with
  | none => evalEmit own Y0 p i - u i
  | some a => evalEmit own (Rvec a) p i

/-- **(S15)** at one observation (`sparse.md:237–238`): linear and quadratic bounds on the mean
directions `r^a`. -/
def S15At {V : Type*} {b : ℕ} (Y' : Finset V) (μ : V → ℂ) (N : V → V → ℝ)
    (rMean : Fin b → V → ℝ) (C15 Aω : ℝ) : Prop :=
  (∀ a : Fin b, ‖∑ i ∈ Y', μ i * (rMean a i : ℂ)‖ ≤ C15 * Aω) ∧
  (∀ a b' : Fin b, |∑ i ∈ Y', ∑ j ∈ Y', rMean a i * N i j * rMean b' j| ≤ C15 * Aω)

/-- `F` is real and strictly positive on the real cube `[0,1]^{Y'}` (`sparse.md:17,266`). -/
def RealPosOn {V : Type*} (Y' : Finset V) (F : (V → ℂ) → ℂ) : Prop :=
  ∀ x : V → ℝ, (∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) →
    (F (SCSparse.cl x)).im = 0 ∧ 0 < (F (SCSparse.cl x)).re

/-- **(S16) + (S17)** conclusion at one observation (`sparse.md:243–268`). -/
def S16S17Concl {V : Type*} [DecidableEq V] (d t R b : ℕ) {β : Type*} [Fintype β]
    (ν : Fin (t + R) → β → ℝ) (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ)
    (Y0 : V → Bool → (Fin R → β) → ℝ) (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ)
    (Aω c_v : ℝ) (C_T C_f C_tilt : ℝ → ℝ) (C_17 : ℝ) : Prop :=
  (∃ Tstar : (Fin t → Bool) × (Fin (t + R) → β) → ℝ,
    (∀ p, 0 ≤ Tstar p) ∧
    (∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → η ≤ c_v → (∀ a, ‖v a‖ ≤ η) → ∀ p,
      ‖SCSparse.logSeg F Y' (SCSparse.cl u) (evalPert own Y0 Rvec v p) -
        SCSparse.logSeg F Y' (SCSparse.cl u) (SCSparse.cl (evalEmit own Y0 p))‖ ≤ η * Tstar p) ∧
    (∀ h : ℝ, 0 ≤ h →
      Real.log (prodChainExp d t R ν (fun p => Real.exp (h * Tstar p))) ≤ C_T h * Aω) ∧
    (∀ h : ℝ,
      Real.log (prodChainExp d t R ν (fun p =>
        Real.exp (h * (SCSparse.logSeg F Y' (SCSparse.cl u)
          (SCSparse.cl (evalEmit own Y0 p))).re))) ≤ C_f h * Aω) ∧
    (∀ h : ℝ, 0 ≤ h →
      Real.log (prodChainExp d t R ν (fun p =>
          (F (SCSparse.cl (evalEmit own Y0 p))).re * Real.exp (h * Tstar p)) /
        prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re)) ≤
        C_tilt h * Aω)) ∧
  (∀ (η : ℝ) (v : Fin b → ℂ), 0 ≤ η → η ≤ c_v → (∀ a, ‖v a‖ ≤ η) →
    prodChainExp d t R ν (fun p => ‖F (evalPert own Y0 Rvec v p)‖) ≤
      Real.exp (C_17 * η * Aω) *
        prodChainExp d t R ν (fun p => (F (SCSparse.cl (evalEmit own Y0 p))).re))

/-- Explicit sub-Gaussian variance constant for linear emissions (`sparse.md:258`). -/
def emitK1Lin (d R m_cap : ℕ) (M : ℝ) : ℝ :=
  2 * (((R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2) * ((max 1 M) ^ 2 * (m_cap : ℝ)))

/-- Explicit mean constant for quadratic emissions (`sparse.md:257`). -/
def emitK0Quad (R : ℕ) (M C6 C15 : ℝ) : ℝ :=
  C15 + 16 * ((R : ℝ) + 1) * (max 1 M) ^ 2 * C6

/-- Explicit sub-Gaussian variance constant for quadratic emissions (`sparse.md:258`). -/
def emitK1Quad (d R m_cap : ℕ) (M C6 : ℝ) : ℝ :=
  8 * (((R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2) * ((max 1 M) ^ 4 * (m_cap : ℝ) * C6))

/-! ## §4. Graph-level owner and probe definitions -/

open Classical in
/-- Chronological departure owner `k < t` of an ordinary root `i ∈ ordRoots P w` (`0` otherwise;
`interpolation.md:13`, `sparse.md:231`). -/
def ordOwnerNat {V : Type*} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (i : V) : ℕ :=
  if h : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 then h.choose.1 else 0

/-- The four real probe log-ratios of (I9) at arbitrary admissible `u` (`sparse.md:240`,
`chain.md:167`, `interpolation.md:163`). -/
def probeSum {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (par : V → Option V) (L : ℕ) (u : V → ℝ) (Y' ω : Finset V) (aT : ℝ) : ℝ :=
  ∑ k : Fin 4, max 0 (Real.log ‖SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
    (SCForest.exX P (SCGreen.barePath P w)) d u Y'
    (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) par L) ω
    (fun i => (u i : ℂ) + ((SCInterp.testPt aT k).1 : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
      ((SCInterp.testPt aT k).2 : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ))‖)

theorem probeSum_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (par : V → Option V) (L : ℕ) (u : V → ℝ) (Y' ω : Finset V) (aT : ℝ) :
    0 ≤ probeSum P Qd w ρ par L u Y' ω aT :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-! ## §5. Shared algebraic and charge helpers (proved, sorry-free) -/

theorem pZero_eq_p0 (d : ℕ) : SCArms.pZero d = AH.p0 d := rfl

theorem p0_le_half {d : ℕ} (hd : 2 ≤ d) : AH.p0 d ≤ 1 / 2 := by
  unfold AH.p0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem inDom_of_real_perturb {V : Type*} {τ : ℝ} (Y' : Finset V) (x : V → ℝ)
    (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) (δv : V → ℂ) (hδv : ∀ i ∈ Y', ‖δv i‖ ≤ τ) :
    SCSparse.InDom τ Y' (fun i => SCSparse.cl x i + δv i) := by
  intro i hi
  exact ⟨x i, (hx i hi).1, (hx i hi).2, by simpa [SCSparse.cl] using hδv i hi⟩

theorem s5Shape_mono {V : Type*} [DecidableEq V] {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℂ}
    {N : V → V → ℝ} {τ C A₁ A₂ : ℝ} (hC : 0 ≤ C) (hA : A₁ ≤ A₂)
    (h : SCSparse.S5Shape Y' F u N τ C A₁) : SCSparse.S5Shape Y' F u N τ C A₂ := by
  intro y hy
  obtain ⟨hexp, hrem⟩ := h y hy
  refine ⟨hexp, fun ρ hρ0 hρ => ?_⟩
  obtain ⟨h1, h2⟩ := hrem ρ hρ0 hρ
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) (sq_nonneg ρ)),
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) hρ0)⟩

theorem KMat_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) : 0 ≤ SCSparse.KMat H X d par m i j := by
  unfold SCSparse.KMat
  split_ifs
  · exact le_rfl
  · refine mul_nonneg ?_ (sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
    · positivity
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem abs_NMat_le_KMat {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (d : ℕ) (par : V → Option V) (i j : V) :
    |SCForest.NMat H X d par i j| ≤ SCSparse.KMat H X d par 0 i j := by
  classical
  unfold SCForest.NMat SCSparse.KMat
  split_ifs with hij
  · simp
  · have hc : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
      refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
      · positivity
      · rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine sum_congr ?_ fun xy _ => ?_
    · ext xy
      simp only [mem_filter, mem_univ, true_and, Nat.zero_le, and_true]
    · rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

theorem NMat_symm {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (d : ℕ) (par : V → Option V) (i j : V) :
    SCForest.NMat H X d par i j = SCForest.NMat H X d par j i := by
  classical
  unfold SCForest.NMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hij, if_neg hji]
    congr 1
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      exact ⟨by simpa [Sym2.eq_swap] using hxy.1, hxy.2.2, hxy.2.1⟩
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · intro xy hxy
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hxy
      refine ⟨xy.swap, ?_, Prod.swap_swap xy⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      exact ⟨by simpa [Sym2.eq_swap] using hxy.1, hxy.2.2, hxy.2.1⟩
    · intro xy _
      simp only [Prod.fst_swap, Prod.snd_swap, Nat.add_comm]

theorem hcE_mul_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (K : ℝ) (f : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => K * f J) = K * SCClock.hcE G b T f := by
  unfold SCClock.hcE
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

/-- Lifting a bare-law charge `SCForest.IsCharge` to an augmented charge `SCInterp.AugCharge`. -/
theorem augCharge_of_isCharge {d m t n : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {c C : ℝ} {Z : Word d t → ℝ} (hZ : SCForest.IsCharge d t n c C Z) :
    SCInterp.AugCharge Qd t n c C (fun w _ => Z w) := by
  refine ⟨fun w _ => hZ.1 w, ?_⟩
  have h1 : ∀ w : Word d t, ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * Real.exp (c * Z w) =
      Real.exp (c * Z w) := fun w => by
    rw [← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
  simp_rw [h1]
  exact hZ.2

/-- Sum of two augmented charges (`SCForest.isCharge_add` pattern). -/
theorem augCharge_add {d m t n : ℕ} {Qd : AH.Quadrature d m} {c₁ c₂ C₁ C₂ : ℝ}
    {Z₁ Z₂ : Word d t → (Fin t → Fin m) → ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h₁ : SCInterp.AugCharge Qd t n c₁ C₁ Z₁) (h₂ : SCInterp.AugCharge Qd t n c₂ C₂ Z₂) :
    SCInterp.AugCharge Qd t n (min c₁ c₂ / 2) (max C₁ C₂) (fun w ρ => Z₁ w ρ + Z₂ w ρ) := by
  refine ⟨fun w ρ => by linarith [h₁.1 w ρ, h₂.1 w ρ], ?_⟩
  set c := min c₁ c₂
  have hn : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : ∀ w : Word d t, 0 ≤ mass d t := fun _ => by unfold mass; positivity
  have hp : ∀ (w : Word d t) (ρ : Fin t → Fin m), 0 ≤ AH.postW Qd w ρ := fun w ρ => by
    unfold AH.postW
    exact Finset.prod_nonneg fun j _ => Qd.post_nonneg _ _
  have key : ∀ w ρ, Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) ≤
      (Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2 := by
    intro w ρ
    have e : Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) =
        Real.exp (c / 2 * Z₁ w ρ) * Real.exp (c / 2 * Z₂ w ρ) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : Real.exp (c / 2 * Z₁ w ρ) ^ 2 ≤ Real.exp (c₁ * Z₁ w ρ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₁ := min_le_left _ _
      have := h₁.1 w ρ; push_cast; nlinarith
    have a2 : Real.exp (c / 2 * Z₂ w ρ) ^ 2 ≤ Real.exp (c₂ * Z₂ w ρ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₂ := min_le_right _ _
      have := h₂.1 w ρ; push_cast; nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.exp (c / 2 * Z₁ w ρ) - Real.exp (c / 2 * Z₂ w ρ))]
  calc ∑ w : Word d t, mass d t * ∑ ρ, AH.postW Qd w ρ * Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ, AH.postW Qd w ρ *
          ((Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (key w ρ) (hp w ρ)) (hm w)
    _ = ((∑ w : Word d t, mass d t * ∑ ρ, AH.postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ)) +
          (∑ w : Word d t, mass d t * ∑ ρ, AH.postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ ((2 * (n : ℝ) + 2) ^ C₁ + (2 * (n : ℝ) + 2) ^ C₂) / 2 := by linarith [h₁.2, h₂.2]
    _ ≤ ((2 * (n : ℝ) + 2) ^ max C₁ C₂ + (2 * (n : ℝ) + 2) ^ max C₁ C₂) / 2 := by
        have h1' := Real.rpow_le_rpow_of_exponent_le hn (le_max_left C₁ C₂)
        have h2' := Real.rpow_le_rpow_of_exponent_le hn (le_max_right C₁ C₂)
        linarith
    _ = (2 * (n : ℝ) + 2) ^ max C₁ C₂ := by ring

/-- `pinGlue Y' (rootLabR P Qd w ρ 0 0) U` is `LabelsAdm (1/2) X Y' Y'` for `d ≥ 2`. -/
theorem labelsAdm_pinGlue_p0 {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (X Y' U : Finset V) :
    SCArms.LabelsAdm (1 / 2) X Y' Y' (SCInterp.pinGlue Y' (SCInterp.rootLabR P Qd w ρ 0 0) U) := by
  have hp0 : 0 ≤ AH.p0 d := (AH.p0_pos d).le
  have hp1 : AH.p0 d ≤ 1 / 2 := p0_le_half hd
  refine ⟨fun i hi => ?_, fun i hi => absurd (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, fun i hi => ?_⟩
  · simp only [SCInterp.pinGlue, SCInterp.rootLabR, hi, if_true, zero_mul, add_zero]
    exact ⟨hp0, by linarith⟩
  · have hni : i ∉ Y' := (mem_sdiff.1 hi).2
    simp only [SCInterp.pinGlue, hni, if_false]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl ⟨le_rfl, by norm_num⟩

/-! ## §6. Node and target statement propositions -/

section stmts

variable (d : ℕ)

/-- **[STAT-KER-BRIDGE]** (`sparse.md:258`): `statKer d` is a probability kernel and `ex` on
`List Bool` reproduces `statChainExp d t`. -/
def StatKerBridgeStmt : Prop :=
  CriticalCounting.HardCore.Walk.Entropy.IsKernel (statKer d) ∧
    ∀ (t : ℕ) (h : (Fin t → Bool) → ℝ),
      CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) t []
          (fun l => h (SCProb.seqOfList false l)) =
        statChainExp d t h

/-- **[STAT-COV-EXACT]** (`chain.md:50`, `sparse.md:257`): exact mean `p₀` and exact covariance
`p₀(1−p₀)(−p)^{|l−l'|}` of the stationary two-state chain `AH.statLaw d t`. -/
def StatCovExactStmt : Prop :=
  ∀ (t : ℕ) (l l' : Fin t),
    statChainExp d t (fun I => AH.b2r (I l)) = AH.p0 d ∧
    statChainExp d t (fun I => (AH.b2r (I l) - AH.p0 d) * (AH.b2r (I l') - AH.p0 d)) =
      AH.p0 d * (1 - AH.p0 d) * (-(AH.pd d)) ^ natDist l.1 l'.1

/-- **[STAT-COUPLING-DOOB]** (`sparse.md:258–259`): Doob martingale increment bound for a
bounded-difference functional of the stationary two-state chain. -/
def StatCouplingDoobStmt : Prop :=
  ∀ (t : ℕ) (h : (Fin t → Bool) → ℝ) (C : ℕ → ℝ),
    (∀ k, 0 ≤ C k) →
    (∀ (I : Fin t → Bool) (l : Fin t) (b : Bool), |h (Function.update I l b) - h I| ≤ C l.1) →
    ∀ (v : List Bool), v.length < t → ∀ a : Bool,
      |CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) (t - (v.length + 1)) (v ++ [a])
          (fun l => h (SCProb.seqOfList false l)) -
        CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) (t - v.length) v
          (fun l => h (SCProb.seqOfList false l))| ≤
        ∑ k ∈ range (t - v.length), (AH.pd d) ^ k * C (v.length + k)

/-- **[YOUNG-GEOM-SQ]** (`sparse.md:259`): `Σ_{l<t} (Σ_{k<t-l} p^k C_{l+k})² ≤ (1−p)⁻² Σ_{l<t} C_l²`. -/
def YoungGeomSqStmt : Prop :=
  ∀ (t : ℕ) (p : ℝ) (C : ℕ → ℝ), 0 ≤ p → p < 1 → (∀ k, 0 ≤ C k) →
    ∑ l ∈ range t, (∑ k ∈ range (t - l), p ^ k * C (l + k)) ^ 2 ≤
      (1 - p)⁻¹ ^ 2 * ∑ l ∈ range t, C l ^ 2

/-- **[FW-REAL-POS]** (`sparse.md:17–23`): `SCSparse.Fw` is multiaffine on `Y'`, real and strictly
positive on `[0,1]^{Y'}`, and has real reference gradient `μ_i = gradLog Fw i (cl u)`. -/
def FwRealPosStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (u : V → ℝ) (Y' D ω : Finset V),
    (∀ v, 0 ≤ SCArms.extAct d X u v) → (∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) →
    SCSparse.IsMultiAffine Y' (SCSparse.Fw H X d u Y' D ω) ∧
    RealPosOn Y' (SCSparse.Fw H X d u Y' D ω) ∧
    ∀ i ∈ Y', (SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)).im = 0

/-- **[LOGSEG-REM-DIFF]** (`sparse.md:60–66,262`): FTC difference bound for `remQ` along a segment
from a real point `x ∈ [0,1]^{Y'}` to a complex point `y` within `δ ≤ τ`. -/
def LogSegRemDiffStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (N : V → V → ℝ)
    (τ C A : ℝ), 0 < τ → 0 ≤ C → 0 ≤ A →
    SCSparse.IsMultiAffine Y' F → (∀ i j, N i j = N j i) →
    (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
    (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) →
    SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C A →
    ∀ (x : V → ℝ), (∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) →
    ∀ (y : V → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ τ → (∀ i ∈ Y', ‖y i - SCSparse.cl x i‖ ≤ δ) →
      ‖SCSparse.remQ F Y' (SCSparse.cl u) N y -
        SCSparse.remQ F Y' (SCSparse.cl u) N (SCSparse.cl x)‖ ≤ C * A * (1 + τ) * δ

/-- **[ABS-SUM-EXP-MOM]** (`sparse.md:260–268`): finite-space sub-Gaussian `|X|` moment (`A ≥ 1`),
finite-sum exponential moment, tilt Cauchy–Schwarz bound, and small-power inequality. -/
def AbsSumExpMomStmt : Prop :=
  (∀ (Ω : Type) [Fintype Ω] (μ X : Ω → ℝ) (A K₀ K₁ h : ℝ),
    (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → 1 ≤ A → 0 ≤ K₀ → 0 ≤ K₁ → 0 ≤ h →
    |∑ ω, μ ω * X ω| ≤ K₀ * A →
    (∀ s : ℝ, ∑ ω, μ ω * Real.exp (s * (X ω - ∑ ω', μ ω' * X ω')) ≤ Real.exp (s ^ 2 * K₁ * A)) →
    ∑ ω, μ ω * Real.exp (h * |X ω|) ≤ Real.exp ((Real.log 2 + h * K₀ + h ^ 2 * K₁) * A)) ∧
  (∀ (Ω : Type) [Fintype Ω] (K : ℕ), 1 ≤ K → ∀ (μ : Ω → ℝ) (X : Fin K → Ω → ℝ) (A : ℝ)
    (C : ℝ → ℝ) (h : ℝ),
    (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → 0 ≤ h →
    (∀ j : Fin K, ∀ r : ℝ, 0 ≤ r → ∑ ω, μ ω * Real.exp (r * X j ω) ≤ Real.exp (C r * A)) →
    ∑ ω, μ ω * Real.exp (h * ∑ j : Fin K, X j ω) ≤ Real.exp (C ((K : ℝ) * h) * A)) ∧
  (∀ (Ω : Type) [Fintype Ω] (μ f T : Ω → ℝ) (A C₀ C₂ CT h : ℝ),
    (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → 0 ≤ A → 0 ≤ C₀ → 0 ≤ C₂ → 0 ≤ CT → 0 ≤ h →
    (∀ ω, 0 ≤ T ω) → -C₀ * A ≤ ∑ ω, μ ω * f ω →
    ∑ ω, μ ω * Real.exp (2 * f ω) ≤ Real.exp (C₂ * A) →
    ∑ ω, μ ω * Real.exp (2 * h * T ω) ≤ Real.exp (CT * A) →
    0 < ∑ ω, μ ω * Real.exp (f ω) ∧
      (∑ ω, μ ω * (Real.exp (f ω) * Real.exp (h * T ω))) / (∑ ω, μ ω * Real.exp (f ω)) ≤
        Real.exp (((C₂ + 2 * C₀ + CT) / 2) * A)) ∧
  (∀ (Ω : Type) [Fintype Ω] (w T : Ω → ℝ) (η M : ℝ),
    (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ T ω) → 0 ≤ η → η ≤ 1 → 0 ≤ M →
    ∑ ω, w ω * Real.exp (T ω) ≤ Real.exp M →
    ∑ ω, w ω * Real.exp (η * T ω) ≤ Real.exp (η * M))

/-- **[ORD-OWNER-ASG]** (`sparse.md:231,257–258`, `interpolation.md:13`): on a bare-live word,
`ordOwnerNat` lies in `< t`, has fiber size `≤ d`, extends to an `IsAssignment` with
`lagD = natDist (ordOwnerNat)`, and gives `|dirD|, |dirE| ≤ 1` on `ordRoots`. -/
def OrdOwnerAsgStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    P.bareLiveP t w →
    (∀ i ∈ SCInterp.ordRoots P w, ordOwnerNat P w i < t) ∧
    (∀ l : Fin t, ((SCInterp.ordRoots P w).filter (fun i => ordOwnerNat P w i = l.1)).card ≤ d) ∧
    (∃ asg : V → V,
      SCForest.IsAssignment P.GS (SCGreen.barePath P w).toFinset
        (SCForest.exX P (SCGreen.barePath P w)) asg ∧
      ∀ i ∈ SCInterp.ordRoots P w, ∀ j ∈ SCInterp.ordRoots P w,
        SCSparse.lagD (SCGreen.barePath P w) asg i j =
          natDist (ordOwnerNat P w i) (ordOwnerNat P w j)) ∧
    (∀ {m : ℕ} (Qd : AH.Quadrature d m) (ρ : Fin t → Fin m) (i : V),
      i ∈ SCInterp.ordRoots P w →
        |SCInterp.dirD P Qd w ρ i| ≤ 1 ∧ |SCInterp.dirE P Qd w ρ i| ≤ 1)

/-- **[STAT-AZUMA]** (`sparse.md:259–260`, `chain.md:66` `(R3)`): sub-Gaussian concentration for
bounded-difference functionals of the stationary two-state chain `AH.statLaw d t`. -/
def StatAzumaStmt : Prop :=
  ∀ (t : ℕ) (h : (Fin t → Bool) → ℝ) (C : Fin t → ℝ),
    (∀ l, 0 ≤ C l) →
    (∀ (I : Fin t → Bool) (l : Fin t) (b : Bool), |h (Function.update I l b) - h I| ≤ C l) →
    ∀ s : ℝ,
      statChainExp d t (fun I => Real.exp (s * (h I - statChainExp d t h))) ≤
        Real.exp (s ^ 2 * ((qd d)⁻¹ ^ 2 * ∑ l : Fin t, C l ^ 2) / 2)

/-- **[PROD-AZUMA]** (`sparse.md:259–260`, `pivots.md:85–88`): sub-Gaussian concentration for
block-Lipschitz functionals of the product chain `(I, ξ)`. -/
def ProdAzumaStmt : Prop :=
  ∀ (t R : ℕ) (β : Type) [Fintype β] (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
    ∀ (f : (Fin t → Bool) × (Fin (t + R) → β) → ℝ) (C : Fin t → ℝ),
    (∀ l, 0 ≤ C l) → BlockLipschitz C f →
    ∀ s : ℝ,
      prodChainExp d t R ν (fun p => Real.exp (s * (f p - prodChainExp d t R ν f))) ≤
        Real.exp (s ^ 2 * (((R : ℝ) ^ 2 + (qd d)⁻¹ ^ 2) * ∑ l : Fin t, C l ^ 2) / 2)

/-- **[PROD-COV-BOUND]** (`sparse.md:257`, `pivots.md:85–88`): geometric covariance decay for
window emissions of `(I, ξ)` at rate `qMix R`. -/
def ProdCovBoundStmt : Prop :=
  ∀ (t R : ℕ) (β : Type) [Fintype β] (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
    ∀ (l₁ l₂ : Fin t) (g₁ g₂ : Bool → (Fin R → β) → ℝ) (M₁ M₂ : ℝ),
    0 ≤ M₁ → 0 ≤ M₂ → (∀ b w, |g₁ b w| ≤ M₁) → (∀ b w, |g₂ b w| ≤ M₂) →
    let X₁ : (Fin t → Bool) × (Fin (t + R) → β) → ℝ := fun p => g₁ (p.1 l₁) (winSlice p.2 l₁)
    let X₂ : (Fin t → Bool) × (Fin (t + R) → β) → ℝ := fun p => g₂ (p.1 l₂) (winSlice p.2 l₂)
    |prodChainExp d t R ν (fun p => X₁ p * X₂ p) -
      prodChainExp d t R ν X₁ * prodChainExp d t R ν X₂| ≤
      8 * M₁ * M₂ * (qMix R) ^ natDist l₁.1 l₂.1

/-- **[S15-PROBE-LOCAL]** (`sparse.md:235–240`, `chain.md:167`): bounding `‖⟨μ, r⟩‖` for a real
direction `|r| ≤ 1` from `S5Shape` and two real probes `u ± aT·r`. -/
def S15ProbeLocalStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (N : V → V → ℝ)
    (τ C5 A0 aT : ℝ), 0 < τ → 0 ≤ C5 → 0 ≤ A0 → 0 < aT → aT ≤ τ →
    (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
    (∀ i ∈ Y', (SCSparse.gradLog F i (SCSparse.cl u)).im = 0) →
    SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C5 A0 →
    ∀ r : V → ℝ, (∀ i ∈ Y', |r i| ≤ 1) →
      ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (r i : ℂ)‖ ≤
        (1 / aT) * (max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) * (r i : ℂ))‖) +
          max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (r i : ℂ))‖)) +
        (aT / 2) * |∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j| + C5 * aT * A0

/-- **[EMIT-LIN-QUAD-MOM]** (`sparse.md:253–260`): mean and sub-Gaussian moment bounds for all
linear forms `⟨μ, D^α⟩` and quadratic forms `(D^α)ᵀ N D^{β'}` of the emission family. -/
def EmitLinQuadMomStmt : Prop :=
  ∀ (t R b m_cap : ℕ) (M C6 C15 Aω : ℝ), 0 ≤ M → 0 ≤ C6 → 0 ≤ C15 → 1 ≤ Aω →
    ∀ (V β : Type) [Fintype V] [DecidableEq V] [Fintype β] (ν : Fin (t + R) → β → ℝ),
    IsProbFamily ν →
    ∀ (Y' : Finset V) (own : V → ℕ),
    (∀ i ∈ Y', own i < t) →
    (∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ m_cap) →
    ∀ (μ : V → ℂ) (N K : V → V → ℝ) (kS : V → ℝ),
    (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i j, 0 ≤ K i j) →
    (∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) →
    ∑ i ∈ Y', ‖μ i‖ ^ 2 ≤ Aω →
    ∑ i ∈ Y', kS i ^ 2 ≤ C6 * Aω →
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (own i) (own j) * K i j ≤ C6 / (1 - q) * Aω) →
    ∀ (u : V → ℝ), (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
    ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
    (∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1) →
    (∀ i ∈ Y', emitMean d t R ν own Y0 i = u i) →
    ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
    (∀ a, ∀ i ∈ Y', ∀ x w, |Rvec a i x w| ≤ M) →
    S15At Y' μ N (fun a i => emitMean d t R ν own (Rvec a) i) C15 Aω →
    ∀ α β' : Option (Fin b),
      let Lre : (Fin t → Bool) × (Fin (t + R) → β) → ℝ :=
        fun p => ∑ i ∈ Y', (μ i).re * emitDiff own u Y0 Rvec α p i
      let Lim : (Fin t → Bool) × (Fin (t + R) → β) → ℝ :=
        fun p => ∑ i ∈ Y', (μ i).im * emitDiff own u Y0 Rvec α p i
      let Q : (Fin t → Bool) × (Fin (t + R) → β) → ℝ :=
        fun p => ∑ i ∈ Y', ∑ j ∈ Y',
          emitDiff own u Y0 Rvec α p i * N i j * emitDiff own u Y0 Rvec β' p j
      (|prodChainExp d t R ν Lre| ≤ C15 * Aω ∧
        ∀ s : ℝ, prodChainExp d t R ν (fun p => Real.exp (s * (Lre p - prodChainExp d t R ν Lre))) ≤
          Real.exp (s ^ 2 * emitK1Lin d R m_cap M * Aω)) ∧
      (|prodChainExp d t R ν Lim| ≤ C15 * Aω ∧
        ∀ s : ℝ, prodChainExp d t R ν (fun p => Real.exp (s * (Lim p - prodChainExp d t R ν Lim))) ≤
          Real.exp (s ^ 2 * emitK1Lin d R m_cap M * Aω)) ∧
      (|prodChainExp d t R ν Q| ≤ emitK0Quad R M C6 C15 * Aω ∧
        ∀ s : ℝ, prodChainExp d t R ν (fun p => Real.exp (s * (Q p - prodChainExp d t R ν Q))) ≤
          Real.exp (s ^ 2 * emitK1Quad d R m_cap M C6 * Aω))

/-- **[S16-S17-LOCAL]** (`sparse.md:243–268`): local `(S16)` and `(S17)` at one observation, with
all constants quantified before every graph, observation and chain-law input (P16). -/
def S16S17LocalStmt : Prop :=
  ∀ (b R m_cap : ℕ) (τ C5 C6 C15 M : ℝ),
    0 < τ → 0 ≤ C5 → 0 ≤ C6 → 0 ≤ C15 → 0 ≤ M →
    ∃ (c_v : ℝ) (C_T C_f C_tilt : ℝ → ℝ) (C_17 : ℝ), 0 < c_v ∧ 0 ≤ C_17 ∧
      ∀ (t : ℕ) (V β : Type) [Fintype V] [DecidableEq V] [Fintype β]
        (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
        ∀ (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ)
          (N K : V → V → ℝ) (kS : V → ℝ) (Aω : ℝ),
        1 ≤ Aω →
        SCSparse.IsMultiAffine Y' F → RealPosOn Y' F →
        (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) →
        SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C5 Aω →
        (∀ i ∈ Y', own i < t) →
        (∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ m_cap) →
        (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i j, 0 ≤ K i j) →
        (∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) →
        ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω →
        ∑ i ∈ Y', kS i ^ 2 ≤ C6 * Aω →
        (∀ q : ℝ, 0 ≤ q → q < 1 →
          ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (own i) (own j) * K i j ≤ C6 / (1 - q) * Aω) →
        (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
        ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
        (∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1) →
        (∀ i ∈ Y', emitMean d t R ν own Y0 i = u i) →
        ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
        (∀ a, ∀ i ∈ Y', ∀ x w, |Rvec a i x w| ≤ M) →
        S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) N
          (fun a i => emitMean d t R ν own (Rvec a) i) C15 Aω →
        S16S17Concl d t R b ν Y' F u own Y0 Rvec Aω c_v C_T C_f C_tilt C_17

/-! ### Top-level targets of SPARSE-EMIT -/

/-- **SPARSE-EMIT primary target** (`sparse.md` §7, (S15)–(S17); `chain.md:167`; `pivots.md:81–91`):
holds for **every** admissible reference `u` with `u_i = p₀` on `Y'` and arbitrary omitted-root
labels `u_i ∈ [0, 1−a] ∪ {1}` on `X ∖ Y'` (covering both `{0, ε₀}` of `chain.md:83` / `pivots.md:75`
and hard pins `{0, 1}`), with `A_ω = B_ω + Σ|μ_i|² + probeSum` satisfying `(S15)` and `(S16)`–`(S17)`
for all emission families whose perturbation means lie in `span{D, E}` (`|α|, |β| ≤ 1`, including
`D, E, 0`). All constants are quantified before graph, path, observation and chain inputs (P16),
and `L₀, a₀, cZ, C₁, c', C₃, C_15, Z, B, A_ω` are independent of `(b, R, M_R)` (`chain.md:93,167`,
`pivots.md:88`). -/
def SparseEmitStmt {m : ℕ} (Qd : AH.Quadrature d m) : Prop :=
  ∀ (a : ℝ), 0 < a →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aT : ℝ, 0 < aT → aT ≤ a₀ →
        ∃ (cZ C₁ c' C₃ C_15 : ℝ)
          (c_v C_17 : ℕ → ℕ → ℝ → ℝ)
          (C_T C_f C_tilt : ℕ → ℕ → ℝ → ℝ → ℝ),
          0 < cZ ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ C_15 ∧
          (∀ b R M_R, 0 ≤ M_R → 0 < c_v b R M_R ∧ 0 ≤ C_17 b R M_R) ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
            P.S.card ≤ n → ∀ t : ℕ,
              ∃ Z : Word d t → (Fin t → Fin m) → ℝ, SCInterp.AugCharge Qd t n cZ C₁ Z ∧
                ∀ (w : Word d t), P.bareLiveP t w → ∀ (ρ : Fin t → Fin m),
                  let l := SCGreen.barePath P w
                  let H := SCForest.exH P l
                  let X := SCForest.exX P l
                  ∀ par : V → Option V, SCForest.IsBFSForest H X par →
                  ∀ Y' : Finset V, Y' ⊆ SCInterp.ordRoots P w →
                  SCSparse.FarFromD H (SCArms.crowdSet H X par L) Y' →
                  ∀ u : V → ℝ, (∀ i ∈ Y', u i = SCArms.pZero d) →
                  SCArms.LabelsAdm a X Y' Y' u →
                    ∃ B : Finset V → ℝ,
                      (∀ ω, Z w ρ + ((X \ Y').card : ℝ) ≤ B ω) ∧
                      SCClock.hcE H (SCArms.extAct d X u) univ
                          (fun I => Real.exp (c' * B (I ∩ SCArms.crowdSet H X par L))) ≤
                        Real.exp (C₃ * (Z w ρ + ((X \ Y').card : ℝ))) ∧
                      ∀ ω : Finset V,
                        let F := SCSparse.Fw H X d u Y' (SCArms.crowdSet H X par L) ω
                        let Aω := B ω + ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 +
                          probeSum P Qd w ρ par L u Y' ω aT
                        ∀ (b R : ℕ) (M_R : ℝ), 0 ≤ M_R →
                        ∀ (β : Type) [Fintype β] (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
                        ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
                        (∀ i ∈ Y', ∀ x ws, 0 ≤ Y0 i x ws ∧ Y0 i x ws ≤ 1) →
                        (∀ i ∈ Y', emitMean d t R ν (ordOwnerNat P w) Y0 i = SCArms.pZero d) →
                        ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
                        (∀ r, ∀ i ∈ Y', ∀ x ws, |Rvec r i x ws| ≤ M_R) →
                        (∀ r : Fin b, ∃ α_r β_r : ℝ, |α_r| ≤ 1 ∧ |β_r| ≤ 1 ∧
                          ∀ i ∈ Y', emitMean d t R ν (ordOwnerNat P w) (Rvec r) i =
                            α_r * SCInterp.dirD P Qd w ρ i + β_r * SCInterp.dirE P Qd w ρ i) →
                        S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u))
                          (SCForest.NMat H X d par)
                          (fun r i => emitMean d t R ν (ordOwnerNat P w) (Rvec r) i) C_15 Aω ∧
                        S16S17Concl d t R b ν Y' F u (ordOwnerNat P w) Y0 Rvec
                          Aω (c_v b R M_R) (C_T b R M_R) (C_f b R M_R) (C_tilt b R M_R)
                          (C_17 b R M_R)

/-- **SPARSE-EMIT `(I9)`-pin target** (`sparse.md` §7 with `SCInterp.I9Stmt` + `SCInterp.I8CStmt`):
same conclusion specialized to hard pins `u = pinGlue Y' (rootLabR 0 0) U` (`U ⊆ X ∖ Y'`),
discharging `(S15)` directly through `SCInterp.I9Stmt` and `SCInterp.I8CStmt` (matching
`SCInterp/ConsumerCheck.scratch.lean` `Check.sparseEmit_S15`), including the `(S3)` Gibbs moment
for `B`, with `L₀, a₀, cZ, C₁, c', C₃, C_15, Z, B, A_ω` independent of `(b, R, M_R)`. -/
def SparseEmitI9Stmt {m : ℕ} (Qd : AH.Quadrature d m) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aT : ℝ, 0 < aT → aT ≤ a₀ →
      ∃ (cZ C₁ c' C₃ C_15 : ℝ)
        (c_v C_17 : ℕ → ℕ → ℝ → ℝ)
        (C_T C_f C_tilt : ℕ → ℕ → ℝ → ℝ → ℝ),
        0 < cZ ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ C_15 ∧
        (∀ b R M_R, 0 ≤ M_R → 0 < c_v b R M_R ∧ 0 ≤ C_17 b R M_R) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
          P.S.card ≤ n → ∀ t : ℕ,
            ∃ Z : Word d t → (Fin t → Fin m) → ℝ, SCInterp.AugCharge Qd t n cZ C₁ Z ∧
              ∀ (w : Word d t), P.bareLiveP t w → ∀ (ρ : Fin t → Fin m),
                let l := SCGreen.barePath P w
                let H := SCForest.exH P l
                let X := SCForest.exX P l
                ∀ par : V → Option V, SCForest.IsBFSForest H X par →
                ∀ Y' : Finset V, Y' ⊆ SCInterp.ordRoots P w →
                SCSparse.FarFromD H (SCArms.crowdSet H X par L) Y' →
                ∀ U : Finset V, U ⊆ X \ Y' →
                  let u := SCInterp.pinGlue Y' (SCInterp.rootLabR P Qd w ρ 0 0) U
                  ∃ B : Finset V → ℝ,
                    (∀ ω, Z w ρ + ((X \ Y').card : ℝ) ≤ B ω) ∧
                    SCClock.hcE H (SCArms.extAct d X u) univ
                        (fun I => Real.exp (c' * B (I ∩ SCArms.crowdSet H X par L))) ≤
                      Real.exp (C₃ * (Z w ρ + ((X \ Y').card : ℝ) +
                        ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i
                          (SCSparse.cl u)‖ ^ 2)) ∧
                    ∀ ω : Finset V,
                      let F := SCSparse.Fw H X d u Y' (SCArms.crowdSet H X par L) ω
                      let Aω := B ω + ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 +
                        probeSum P Qd w ρ par L u Y' ω aT
                      ∀ (b R : ℕ) (M_R : ℝ), 0 ≤ M_R →
                      ∀ (β : Type) [Fintype β] (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
                      ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
                      (∀ i ∈ Y', ∀ x ws, 0 ≤ Y0 i x ws ∧ Y0 i x ws ≤ 1) →
                      (∀ i ∈ Y', emitMean d t R ν (ordOwnerNat P w) Y0 i = SCArms.pZero d) →
                      ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
                      (∀ r, ∀ i ∈ Y', ∀ x ws, |Rvec r i x ws| ≤ M_R) →
                      (∀ r : Fin b, ∃ α_r β_r : ℝ, |α_r| ≤ 1 ∧ |β_r| ≤ 1 ∧
                        ∀ i ∈ Y', emitMean d t R ν (ordOwnerNat P w) (Rvec r) i =
                          α_r * SCInterp.dirD P Qd w ρ i + β_r * SCInterp.dirE P Qd w ρ i) →
                      S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u))
                        (SCForest.NMat H X d par)
                        (fun r i => emitMean d t R ν (ordOwnerNat P w) (Rvec r) i) C_15 Aω ∧
                      S16S17Concl d t R b ν Y' F u (ordOwnerNat P w) Y0 Rvec
                        Aω (c_v b R M_R) (C_T b R M_R) (C_f b R M_R) (C_tilt b R M_R)
                        (C_17 b R M_R)

end stmts

end SCSparseEmit
end CritFPTAS
