import CriticalCounting.Ising.WalkNorm.Loss
import CriticalCounting.Ising.TapeBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Ising §1.4: finite-height mass, tilted overflow and one aggregate error budget

This file is independent of the numerical realization of the positive tapes.
The pointwise overflow premise is the tail of one finite batch sweep. A missing
orientation can be set to zero: **we sum over all rooted oriented words**,
paying a factor of two once in the discount, not assuming reversal invariance.

To avoid per-link loss bookkeeping, add the unrestricted and retained
nonnegative masses of all shapes of orders ≤ k *before* propagating errors.
The analytic estimate needs just one domination by the difference of two
discounted unrestricted maps. This domination, the positive tape
representation and the shape counts are separate combinatorial hypotheses.
No infinite fixed point, lower bound on a nonzero atom, or moment of the
length is assumed. The cap parameter is explicit.

Integration notes (review). `target_bias` is a correct conditional statement delivering the
`η/2` premise of `TapeBridge.portExpansion_algorithm_eps_of_tapes`, but its open premises are
more than "placement and graph emission": (a) `hexact`, the identity `[z^k] B_U(x) = ξ^{−k} Σ
factor · full` over a positive outcome space with `Σ full = T x` (tree expansion, orientation
convention — masses at `stepMass (2ξ)` count both orientations, so `factor` must vanish on one
— ancestor masks, per-edge factors `t/w`); (b) `hkeep`, per-outcome domination of retained by
unrestricted masses; (c) per-shape downward device error `≤ 2^{−L}`; (d) the per-shape
overflow premise `Tilted`; (e) the aggregate ball bound `M(T) ≤ 1/8`; (f) the placement
domination `hdom`, stated in the difference form `T − S ≤ Φ_{2ξ}(T) − Φ_{2ξ}(S) + …`, which is
stronger than the proof needs: the repository's loss lemmas give the marked-child form
`4ξ · marked T (T − S)`, from which the same contraction follows via `loss_propagation`.
`finite_mass_ball` assumes the step bound `T_{j+1} ≤ Φ(T_j)` unconditionally; for the true
aggregate masses that bound holds only on the ball, so it cannot be applied to them without
redoing its induction (the stability limit and tree-mass bounds of `Ising/Stability/` are the
intended route).

Contributed through the Dot helper handoff budget-and-cost-20261213; rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Chain
variable {D W : Type*} [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W]
  (K : Chain D W)

/-- A fresh epoch visits at most the number of not-yet-visited sites, counting
its start. This works with arbitrary fuel and a substochastic transition law. -/
lemma val_le_fresh_budget {a : W → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ v, a v ≤ δ)
    (n : ℕ) (A : Finset W) (p : W ⊕ D) (hp : K.vert p ∉ A) :
    K.val a n A p ≤ ((Fintype.card W : ℝ) - A.card) * δ := by
  induction n generalizing A p with
  | zero =>
    have hcard : (A.card : ℝ) + 1 ≤ Fintype.card W := by
      have h := card_le_univ (insert (K.vert p) A)
      rw [card_insert_of_notMem hp] at h
      exact_mod_cast h
    rw [val_zero]
    exact (ha _).trans (le_mul_of_one_le_left hδ (by linarith))
  | succ n ih =>
    let B := insert (K.vert p) A
    let m := ((Fintype.card W : ℝ) - B.card) * δ
    have hb : (B.card : ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ B
    have hm : 0 ≤ m := mul_nonneg (sub_nonneg.mpr hb) hδ
    rw [val_succ]
    calc
      _ ≤ δ + ∑ f, K.law p f * m := by
        refine add_le_add (ha _) (sum_le_sum fun f _ => ?_)
        split_ifs with hf
        · exact mul_nonneg (K.law_nonneg _ _) hm
        · exact mul_le_mul_of_nonneg_left (ih B (Sum.inr f) hf) (K.law_nonneg _ _)
      _ ≤ δ + m := by
        rw [← sum_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_left hm (K.sum_law_le p))
      _ = _ := by
        unfold m B
        rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
        ring

/-- A uniform per-site rounding deficit costs only `|W| δ` when injected into M. -/
theorem M_le_site_budget {a : W → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ v, a v ≤ δ) :
    K.M a ≤ Fintype.card W * δ := by
  apply K.M_le (by positivity)
  intro p _
  simpa using K.val_le_fresh_budget hδ ha (Fintype.card W) ∅ p (by simp)
end Chain

namespace RetainedBudget
open Loss

/-- At most `4^(k+1)` locally rounded components, counting **all** orders ≤ k. -/
theorem shapes_le {α : Type*} [DecidableEq α] (shapes : ℕ → Finset α) (k : ℕ)
    (hc : ∀ j ≤ k, (shapes j).card ≤ 4 ^ j) :
    ((range (k+1)).biUnion shapes).card ≤ 4 ^ (k+1) := by
  have hgeom : ∀ n : ℕ, (∑ j ∈ range n, (4 : ℕ)^j) ≤ 4^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  refine card_biUnion_le.trans ((sum_le_sum ?_).trans (hgeom (k+1)))
  intro j hj
  exact hc j (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Signed recovery, including arbitrary binary masks, compared on the common
positive outcome space. Give all outcomes of order ≠ k factor zero. -/
lemma signed_deficit {α : Type*} (Ω : Finset α) (full kept factor : α → ℝ)
    (hkept : ∀ a ∈ Ω, kept a ≤ full a) (hfactor : ∀ a ∈ Ω, |factor a| ≤ 1) :
    |(∑ a ∈ Ω, factor a * kept a) - ∑ a ∈ Ω, factor a * full a| ≤
      (∑ a ∈ Ω, full a) - ∑ a ∈ Ω, kept a := by
  rw [abs_sub_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  have h := sub_nonneg.mpr (hkept a ha)
  rw [← mul_sub, abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_left h (hfactor a ha)

/-- Shared number of fractional bits and overflow-cap parameter. `N` counts
expanded sites. The original integer counter cap is `N * bits`;
the Bernoulli variant uses just `bits`. -/
def bits (k N : ℕ) (ξ η : ℝ) : ℕ :=
  Nat.clog 2 ⌈4 * (4 : ℝ)^(k+1) * ((N : ℝ)+1) * (ξ⁻¹)^k / η⌉₊

lemma bits_suffice (k N : ℕ) {ξ η : ℝ} (hη : 0 < η) {L : ℕ}
    (hL : bits k N ξ η ≤ L) :
    (ξ⁻¹)^k * (2 * (4:ℝ)^(k+1) * ((N : ℝ) + 1) * (1 / (2 : ℝ)^L)) ≤ η / 2 := by
  let A := 4 * (4 : ℝ)^(k+1) * ((N : ℝ)+1) * (ξ⁻¹)^k
  have hn : ⌈A / η⌉₊ ≤ (2 : ℕ)^L := (Nat.clog_le_iff_le_pow one_lt_two).mp hL
  have hreal : A / η ≤ (2 : ℝ)^L := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hA := (div_le_iff₀ hη).mp hreal
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0:ℝ)<2^L)]
  unfold A at hA
  linarith only [hA]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))
local notation "K" => propChain H pf ps hΔ hinj U
local notation "N" => Fintype.card (V × Fin Δ)

/-- The finite truncations stay small without taking a limit. We allow the full
oriented sum, i.e. `stepMass` with argument `2*ξ`. -/
theorem finite_mass_ball (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (T : ℕ → V × Fin Δ → ℝ) (hT : ∀ j v, 0 ≤ T j v) (h0 : ∀ v, T 0 v = 0)
    (hstep : ∀ j x, T (j+1) x ≤ stepMass H pf ps U (2*ξ) (T j) x) (k : ℕ) :
    (K).M (T k) ≤ 1/8 := by
  induction k with
  | zero =>
    exact ((K).M_le_site_budget (le_refl (0 : ℝ)) (fun v => (h0 v).le)).trans (by simp)
  | succ k ih =>
    have hb := stepMass_ball H pf ps hΔ hinj U hΔ3
      (by positivity : (0 : ℝ) ≤ 2*ξ) (by linarith) (T k) (hT k) ih
    exact ((K).M_le_mul hb.1 (by norm_num : (0 : ℝ) ≤ 1)
      (fun x => (hstep k x).trans_eq (one_mul _).symm)).trans (by simpa using hb.2)

/-- The square of the inverse-factor envelope is absorbed by the tilt `4T`. -/
theorem square_le_exp (T : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v)
    (hMT : (K).M T ≤ 1 / 8) {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : c ∈ OCyc H pf ps U x) :
    (massProduct H pf ps T c)^2 ≤ Real.exp (load H pf ps (fun v => 4 * T v) c) := by
  obtain ⟨hp, _, hu, _⟩ := product_pair H pf ps hΔ hinj U T T hT (fun _ => le_rfl) hMT
    c ((mem_OCyc H pf ps).mp hc).present
  have he := load_add_mul H pf ps 1 (fun v => 2 * T v) (fun v => 2 * T v) c
  rw [show (fun v => 2 * T v + 1 * (2 * T v)) = (fun v => 4 * T v) by funext v; ring,
    one_mul] at he
  rw [he, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ hp hu 2

/-- Coefficient multiplying the tilted cycle function after discarding any
overflowing orientation. -/
def scale (ξ : ℝ) (L : ℕ) : ℝ := 2 * ξ * (Real.exp 1 / 2^L)

def overflow (ξ : ℝ) (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ) (x : V × Fin Δ) : ℝ :=
  ξ * ∑ c ∈ OCyc H pf ps U x, wordWeight c * omitted x c

/-- Common interface of the two per-cycle counter bounds. -/
def Tilted (T : V × Fin Δ → ℝ) (L : ℕ)
    (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ) : Prop :=
  ∀ x, ∀ c ∈ OCyc H pf ps U x, omitted x c ≤
    Real.exp 1 / 2^L * Real.exp (load H pf ps (fun v => 4 * T v) c)

theorem tilted_of_square (L : ℕ) (T : V × Fin Δ → ℝ)
    (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ)
    (ho : ∀ x, ∀ c ∈ OCyc H pf ps U x,
      omitted x c ≤ Real.exp 1 / 2^L * (massProduct H pf ps T c)^2) :
    Tilted H pf ps U T L omitted := by
  intro x c hc
  exact (ho x c hc).trans (mul_le_mul_of_nonneg_left
    (square_le_exp H pf ps hΔ hinj U T hT hMT hc) (by positivity))

theorem tilted_of_bernoulli (L : ℕ) (T : V × Fin Δ → ℝ)
    (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ)
    (ho : ∀ x, ∀ c ∈ OCyc H pf ps U x,
      omitted x c ≤ 1 / 2^L * Real.exp (load H pf ps (fun v => 4 * T v) c)) :
    Tilted H pf ps U T L omitted := by
  intro x c hc
  exact (ho x c hc).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith [Real.add_one_le_exp 1] : 1 ≤ Real.exp 1) (by positivity)) (Real.exp_pos _).le)

include hΔ in
theorem overflow_le_tilt {ξ : ℝ} (hξ : 0 ≤ ξ) (L : ℕ)
    (T : V × Fin Δ → ℝ) (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ)
    (ho : Tilted H pf ps U T L omitted) (x : V × Fin Δ) :
    overflow H pf ps U ξ omitted x ≤ scale ξ L * rR H pf ps U (fun v => 4 * T v) x := by
  unfold overflow
  calc
    _ ≤ ξ * ∑ c ∈ OCyc H pf ps U x,
          (Real.exp 1 / 2^L) * wexp H pf ps (fun v => 4 * T v) c := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => ?_) hξ
      exact (mul_le_mul_of_nonneg_left (ho x c hc) (wordWeight_nonneg hΔ c)).trans_eq
        (by unfold wexp load; ring)
    _ = _ := by rw [← mul_sum, rR, scale]; ring

/-- Exponentially small discarded mass in the walk norm, independent of N. -/
theorem tilt_budget (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64) (L : ℕ)
    (T : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8) :
    scale ξ L * (K).M (rR H pf ps U (fun v => 4 * T v)) ≤ 1 / 2^L := by
  have h4 := (K).M_le_mul (R := fun v => 4 * T v) hT
    (by norm_num : (0 : ℝ) ≤ 4) (fun _ => le_rfl)
  have ht := bounded_tilt H pf ps hΔ hinj U hΔ3 (fun v => 4 * T v)
    (fun v => mul_nonneg (by norm_num) (hT v)) (by linarith)
  have hc : 0 ≤ 2 * ξ * constWalk Δ := mul_nonneg (by positivity) (constWalk_nonneg hΔ3)
  have hb := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hc
  refine (mul_le_mul_of_nonneg_left ht (by unfold scale; positivity : 0 ≤ scale ξ L)).trans ?_
  unfold scale
  calc
    _ = (4 * ((2 * ξ * constWalk Δ) * Real.exp 1)) / 2^L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem overflow_budget (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64) (L : ℕ)
    (T : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8)
    (omitted : V × Fin Δ → List (XDart V E Δ) → ℝ)
    (ho : Tilted H pf ps U T L omitted) :
    (K).M (overflow H pf ps U ξ omitted) ≤ 1 / 2^L :=
  ((K).M_le_mul (rR_nonneg H pf ps hΔ U _) (by unfold scale; positivity : 0 ≤ scale ξ L)
    (overflow_le_tilt H pf ps hΔ U hξ L T omitted ho)).trans
      (tilt_budget H pf ps hΔ hinj U hΔ3 hξ hsmall L T hT hMT)

/-- Nonnegative dominating local deficit per shape, allowing one additional
uniform downward error of at most `2^(-L)` at every site. -/
def charge (ξ : ℝ) (L : ℕ) (T : V × Fin Δ → ℝ) (x : V × Fin Δ) : ℝ :=
  1 / 2^L + scale ξ L * rR H pf ps U (fun v => 4 * T v) x

include hΔ in
lemma charge_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (L : ℕ) (T : V × Fin Δ → ℝ) (x : V × Fin Δ) :
    0 ≤ charge H pf ps U ξ L T x :=
  add_nonneg (by positivity) (mul_nonneg (by unfold scale; positivity) (rR_nonneg H pf ps hΔ U _ _))

theorem charge_budget (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64) (L : ℕ)
    (T : V × Fin Δ → ℝ) (hT : ∀ v, 0 ≤ T v) (hMT : (K).M T ≤ 1 / 8) :
    (K).M (charge H pf ps U ξ L T) ≤ ((N : ℝ)+1) * (1 / 2^L) := by
  have hδ : (0 : ℝ) ≤ 1 / 2^L := by positivity
  have hu := (K).M_le_site_budget (a := fun _ => 1 / 2^L) hδ (fun _ => le_rfl)
  have ht := tilt_budget H pf ps hΔ hinj U hΔ3 hξ hsmall L T hT hMT
  have hr := (K).M_le_lin (R := charge H pf ps U ξ L T) (f := fun _ => 1 / 2^L)
    (fun _ => hδ) (rR_nonneg H pf ps hΔ U (fun v => 4 * T v)) zero_le_one
    (by unfold scale; positivity : 0 ≤ scale ξ L) (fun x => by rw [one_mul]; exact le_rfl)
  rw [one_mul] at hr
  rw [add_mul, one_mul]
  exact hr.trans (add_le_add hu ht)

/-- One contraction absorbs **all** positive propagation errors, instead of
assigning precision separately to each edge in each shape. -/
theorem absorbed (hΔ3 : 3 ≤ Δ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64) (L k : ℕ)
    (T S : V × Fin Δ → ℝ) (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v)
    (hMT : (K).M T ≤ 1 / 8)
    (hdom : ∀ x, T x - S x ≤
      (stepMass H pf ps U (2*ξ) T x - stepMass H pf ps U (2*ξ) S x) +
      4^(k+1) * charge H pf ps U ξ L T x) :
    (K).M (fun x => T x - S x) ≤ 2 * 4^(k+1) * ((N : ℝ)+1) * (1 / 2^L) := by
  have hT : ∀ v, 0 ≤ T v := fun v => (hS v).trans (hST v)
  have h2 : 0 ≤ 2 * ξ := by positivity
  have hnonneg := (K).M_nonneg (R := fun x => T x - S x) (fun x => sub_nonneg.mpr (hST x))
  have hp := stepMass_pair H pf ps hΔ hinj U h2 S T hS hST hMT
  have hb := (K).M_le_lin (R := fun x => T x - S x)
    (f := fun x => stepMass H pf ps U (2*ξ) T x - stepMass H pf ps U (2*ξ) S x)
    (fun x => sub_nonneg.mpr (hp x).2.1) (charge_nonneg H pf ps hΔ U hξ L T)
    zero_le_one (by positivity : (0 : ℝ) ≤ 4^(k+1)) (fun x => by rw [one_mul]; exact hdom x)
  rw [one_mul] at hb
  have hl := (stepMass_lipschitz H pf ps hΔ hinj U hΔ3 h2 S T hS hST hMT).trans
    (mul_le_mul_of_nonneg_right (show 32 * (2 * ξ) * constWalk Δ ≤ 1 / 2 by
      linarith only [hsmall]) hnonneg)
  have hd := mul_le_mul_of_nonneg_left
    (charge_budget H pf ps hΔ hinj U hΔ3 hξ hsmall L T hT hMT) (by positivity : (0:ℝ) ≤ 4^(k+1))
  have he := hb.trans (add_le_add hl hd)
  linarith only [he]

include hΔ in
/-- Pay each root shape one overflow and one local rounding charge. The
placement inequality is the only point of this lemma requiring tree structure. -/
theorem shape_deficit {α : Type*} (shapes : Finset α) (k L : ℕ)
    (hc : shapes.card ≤ 4^(k+1)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T S : V × Fin Δ → ℝ)
    (omitted : α → V × Fin Δ → List (XDart V E Δ) → ℝ)
    (ho : ∀ a ∈ shapes, Tilted H pf ps U T L (omitted a))
    (hplace : ∀ x, T x - S x ≤
      (stepMass H pf ps U (2*ξ) T x - stepMass H pf ps U (2*ξ) S x) +
        ∑ a ∈ shapes, (1 / 2^L + overflow H pf ps U ξ (omitted a) x))
    (x : V × Fin Δ) :
    T x - S x ≤ (stepMass H pf ps U (2*ξ) T x - stepMass H pf ps U (2*ξ) S x) +
      4^(k+1) * charge H pf ps U ξ L T x := by
  refine (hplace x).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _a ∈ shapes, charge H pf ps U ξ L T x := by
      refine sum_le_sum fun a ha => add_le_add le_rfl ?_
      exact overflow_le_tilt H pf ps hΔ U hξ L T _ (ho a ha) x
    _ = (shapes.card : ℝ) * charge H pf ps U ξ L T x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (charge_nonneg H pf ps hΔ U hξ L T x)

/-- Total retained mass is pointwise dominated, even before applying masks. -/
theorem totals_comparable {β : Type*} (Ω : Finset β) (full kept : β → ℝ)
    (hpos : ∀ b ∈ Ω, 0 ≤ kept b) (hkeep : ∀ b ∈ Ω, kept b ≤ full b) :
    0 ≤ ∑ b ∈ Ω, kept b ∧ (∑ b ∈ Ω, kept b) ≤ ∑ b ∈ Ω, full b :=
  ⟨sum_nonneg hpos, sum_le_sum hkeep⟩

/-- Recover the exact half-tolerance premise of `TapeBridge.approx_error`.
The two expansion identities and the placement bound are explicit, not
consequences of the analytic estimates alone. -/
theorem target_bias (hΔ3 : 3 ≤ Δ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64) (k L : ℕ) (hL : bits k N ξ η ≤ L)
    (T S : V × Fin Δ → ℝ) (hS : ∀ v, 0 ≤ S v) (hST : ∀ v, S v ≤ T v)
    (hMT : (K).M T ≤ 1 / 8)
    (hdom : ∀ x, T x - S x ≤
      (stepMass H pf ps U (2*ξ) T x - stepMass H pf ps U (2*ξ) S x) +
      4^(k+1) * charge H pf ps U ξ L T x)
    {x : V × Fin Δ} (hx : x ∈ U)
    {β : Type*} (Ω : Finset β) (full kept factor : β → ℝ)
    (hkeep : ∀ b ∈ Ω, kept b ≤ full b) (hfactor : ∀ b ∈ Ω, |factor b| ≤ 1)
    (hfull : ∑ b ∈ Ω, full b = T x) (hkept : ∑ b ∈ Ω, kept b = S x)
    (plan : List TapeBridge.Atom) (y : ℝ)
    (hexact : y = (ξ⁻¹)^k * ∑ b ∈ Ω, factor b * full b)
    (hplan : TapeBridge.target plan = (ξ⁻¹)^k * ∑ b ∈ Ω, factor b * kept b) :
    |TapeBridge.target plan - y| ≤ η / 2 := by
  have hs := signed_deficit Ω full kept factor hkeep hfactor
  rw [hfull, hkept] at hs
  have hm := le_M_of_mem H pf ps hΔ hinj U (R := fun v => T v - S v)
    (fun v => sub_nonneg.mpr (hST v)) hx
  have hu := absorbed H pf ps hΔ hinj U hΔ3 hξ.le hsmall L k T S hS hST hMT hdom
  rw [hplan, hexact, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ξ⁻¹)^k)]
  exact (mul_le_mul_of_nonneg_left (hs.trans (hm.trans hu)) (by positivity)).trans
    (bits_suffice k N hη hL)

end RetainedBudget
end CriticalCounting.Ising.WalkNorm
end
