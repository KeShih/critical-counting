import CriticalCounting.Ising.SpineScales

/-!
# Physical row output on a mixed path

Compute the nonnegative denominator query Q_n using actual rational
child weights. This includes the batch and counter choices, including
overflow, stop and return states, but not a signed multi-component
readout. No table of Gram values is an input.

Integration notes (review). Scope (review 2026-12-13). This module was installed from the Dot packet file SpineRowsExact.lean, not the failed SpineRowOracle.lean draft. rowOutput, rows, directRows and sampled are compiled ℚ-valued definitions. The integer kernel and pair tables (mixInput) are built inside from the rational child weights at the scales startScale s b (childDen b s) and factorDen Δ (2^B). Neither a Gram table nor an integer array is an input. sampled_supported bounds this concrete output, with no existential: for i : Fin nP and ξ ≤ 1, |sampled i − rowIntegral … z i| ≤ 2^{-B-1}/(2·nP·max(1,3·dR Δ·ξ·2^B)) against every real z that agrees with the child data on Device.tops s. Batch.Valid is derived from 0 ≤ w ≤ 1/8 (look_valid, S = 1/8). This is exactly the accuracy premise ha of Retain.canonical_kept with δ = 2^{-B-1}, so it discharges SpinePhysical (b)'s open item 'atom_err is not composed with canonical_kept to discharge ha', with a computed rather than noncomputable estimator. It also removes IntegerTape's caveat that nothing is executed on an actual graph, for the unsigned row Q_n only. Remaining items. (i) The write z s p = keep(δ, 3dξ2^B Σ sampled), the bottom-up table, Down and the shape-indexed rounding premise pre − z ≤ 2^{-B} of canonical_propagated/canonical_query are not composed here (see SpineStored/SpineCertified). (ii) The floor γ given by canonical_kept is not linked to the γ of Pool.Hybrid or graph_swap, and no Pool.Hybrid witness is built. (iii) hw (stored child values in [0,1/8]) is assumed, and the coding e is an input. (iv) Only the unsigned Q_n is covered: no J_n, signed atom or ratio, and the FiniteTape tape and Bernoulli-counter deviations carry over. (v) The scale is the product-of-denominators childDen, not a grid lcm. capIndex_eq/capIndex_range/cap_budget compute the cap index B = bits (k+1) N (1/X) (1/H) in integers and bound rowBudget at that B polynomially in T = capTarget, which grows like (4X)^k. 'Polynomial' is a magnitude statement; no work, bit or time bound is proved, and the project has no cost model. The section header reference to 'SpineRows' means the earlier part of this file.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-row-oracle, file SpineRowsExact.lean (sha256 2f6fb8c9...), installed as SpineRowOracle.lean; rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open Proposal Batch Retain Moves PathMarks PortEvents Denominators TapeBridge

/-- Terminal counter, endpoint factor, then all ordered positions. -/
def gateSites (n : ℕ) : Fin ((n+1)*(n+1)+1+1) → Fin (n+1) × Fin (n+1) :=
  Fin.cons (Fin.last n, Fin.last n)
    (Fin.cons (Fin.last n, Fin.last n)
      (fun k => (finProdFinEquiv.symm k : Fin (n+1) × Fin (n+1))))

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → (V × Fin Δ) → ℚ) (c : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = c a v)
  (S : V × Fin Δ → ℝ) (hv : ∀ v, Batch.Valid (Retain.table c s v) (S v))
  (hc : ∀ a ∈ Device.tops s, ∀ v, Clears D (c a v))
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))

local notation "Letters" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "K₀" => startScale s b D
local notation "F₀" => factorDen Δ (2^B)

def mixTree (n : ℕ) : MarkovForest (n+1) Letters where
  par := Raw.linePar
  par_lt := Raw.linePar_lt
  κ i y a := (chainQ G pf ps U p s B b n i y a : ℝ)
  κ_nonneg i y a := by
    rw [chainQ_cast G pf ps U p hΔ hinj s B b c hb S hv]
    exact (Physical.chain G pf ps U p hΔ hinj s B c S hv n).κ_nonneg _ _ _
  κ_sum i y := by
    simp only [chainQ_cast G pf ps U p hΔ hinj s B b c hb S hv]
    exact (Physical.chain G pf ps U p hΔ hinj s B c S hv n).κ_sum _ _

theorem mixTree_eq (n : ℕ) :
    mixTree G pf ps U p hΔ hinj s B b c hb S hv n =
      Physical.chain G pf ps U p hΔ hinj s B c S hv n :=
  RationalPort.forest_eq _ _ rfl (funext fun i => funext fun y => funext fun a =>
    chainQ_cast G pf ps U p hΔ hinj s B b c hb S hv n i y a)

theorem gateSites_eq (n : ℕ) (k : Fin ((n+1)*(n+1)+1+1)) :
    let f := Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B k
    gateSites n k = (f.a,f.b) := by
  dsimp only
  unfold Lift.gates gateSites
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Fin.cons_zero, Fin.cons_zero]
    rfl
  · rw [Fin.cons_succ, Fin.cons_succ]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Raw.checks, Fin.cons_zero, Fin.cons_zero]
      rfl
    · rw [Raw.checks, Fin.cons_succ, Fin.cons_succ]
      rfl

def mixGate (n : ℕ) (k : Fin ((n+1)*(n+1)+1+1)) : PairFactor (n+1) Letters where
  a := (gateSites n k).1
  b := (gateSites n k).2
  φ a d := (gatesQ G pf ps U p rank s B n k a d : ℝ)
  abs_le a d := by
    rw [gatesQ_cast G pf ps U p rank hΔ]
    exact (Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B k).abs_le _ _

theorem mixGate_eq (n : ℕ) (k : Fin ((n+1)*(n+1)+1+1)) :
    mixGate G pf ps U p rank hΔ s B n k =
      Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B k := by
  have h := gateSites_eq G pf ps U p rank hΔ s B n k
  exact RationalPort.query_eq _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)
    (funext fun a => funext fun d => gatesQ_cast G pf ps U p rank hΔ s B n k a d)

def mixAtom (n : ℕ) : Atom :=
  TapeBridge.Atom.mk (n+1) (Physical.size V E Δ (arity s) B - 1)
    ((n+1)*(n+1)+1+1) 1
    (FiniteTape.transport (labelled e (arity s) B)
      (mixTree G pf ps U p hΔ hinj s B b c hb S hv n))
    (fun k => FiniteTape.transportPair (labelled e (arity s) B)
      (mixGate G pf ps U p rank hΔ s B n k))

local notation "mix₀" => mixAtom G pf ps U p rank hΔ hinj s B b c hb S hv e
local notation "ξ₀" => labelled e (arity s) B

def mixInput (n : ℕ) : IntegerTape.Local (mix₀ n) K₀ F₀ where
  kern i y a := RationalPort.scaled K₀
    (chainQ G pf ps U p s B b n i (y.map (ξ₀).symm) ((ξ₀).symm a))
  pair k a d := RationalPort.scaled F₀
    (gatesQ G pf ps U p rank s B n k ((ξ₀).symm a) ((ξ₀).symm d))
  hk i y a := RationalPort.scaled_cast
    (chainQ_clear G pf ps U p hΔ hinj s B b c hb S hv hc n i (y.map (ξ₀).symm) ((ξ₀).symm a))
  hp k a d := RationalPort.scaled_cast
    (gatesQ_clear G pf ps U p rank hΔ s B n k ((ξ₀).symm a) ((ξ₀).symm d))

theorem mixAtom_val (n : ℕ) :
    (mix₀ n).val = rowIntegral G pf ps U p rank hΔ hinj s B c n := by
  unfold Atom.val mixAtom
  rw [one_mul, FiniteTape.transport_integral, mixTree_eq]
  simp only [mixGate_eq]
  exact Physical.denominator G pf ps U p rank hΔ hinj s B c S hv n

theorem mixAtom_load (n : ℕ) : (mix₀ n).load = ((n+1 : ℕ) : ℝ) := by
  change |(1 : ℝ)| * ((n+1 : ℕ) : ℝ) = _
  rw [abs_one, one_mul]

theorem mixAtom_children (n : ℕ) (i : Fin (n+1)) :
    ((mix₀ n).tree.children i).card ≤ 1 := FiniteTape.line_children _ rfl i

theorem mixAtom_front (n k : ℕ) :
    ((mix₀ n).tree.front k).card ≤ 1 := FiniteTape.line_front _ rfl k


local notation "in₀" => mixInput G pf ps U p rank hΔ hinj s B b c hb S hv hc e
local notation "nP" => Fintype.card (V × Fin Δ)

/-- Integer kernel, pair table, compact Gram selection and exact rational
readout, given a single scale common to all direct child occurrences. -/
def rowOutput (n M : ℕ) [NeZero M] : ℚ := IntegerTape.value (mix₀ n) (in₀ n) M

theorem rowOutput_error (hD : 0 < D) (n M : ℕ) [NeZero M] :
    |(rowOutput G pf ps U p rank hΔ hinj s B b c hb S hv hc e n M : ℝ)
       - rowIntegral G pf ps U p rank hΔ hinj s B c n| ≤ ((n+1 : ℕ) : ℝ) / Real.sqrt (M : ℝ) := by
  have h := IntegerTape.weighted_error (mix₀ n) (in₀ n)
    (startScale_pos s b c hb S hv hc hD) (factorDen_pos Δ (by positivity : 0 < (2:ℕ)^B)) M
  rw [mixAtom_val, mixAtom_load] at h
  change |(1:ℝ) * (IntegerTape.value (mix₀ n) (in₀ n) M : ℝ) - _| ≤ _ at h
  rw [one_mul] at h
  exact h

/-- The only local data needed are the rational child weights: the shared
integer scale can be constructed, rather than supplied by a separate oracle. -/
def rows (M : ℕ) [NeZero M] (i : Fin nP) : ℚ :=
  rowOutput G pf ps U p rank hΔ hinj s B b c hb S hv (child_clears b c hb s) e i.val M

/-- This is the accuracy hypothesis of Retain.canonical_kept. -/
theorem rows_supported (M : ℕ) [NeZero M] {δ ξ : ℝ}
    (hprec : (nP : ℝ) / Real.sqrt (M : ℝ) ≤
      δ / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B))) (i : Fin nP) :
    |(rows G pf ps U p rank hΔ hinj s B b c hb S hv e M i : ℝ) -
      rowIntegral G pf ps U p rank hΔ hinj s B c i.val| ≤
      δ / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B)) := by
  refine (rowOutput_error G pf ps U p rank hΔ hinj s B b c hb S hv
    (child_clears b c hb s) e (childDen_pos b s) i.val M).trans ?_
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (show i.val + 1 ≤ nP from i.isLt)) (Real.sqrt_nonneg _)).trans hprec

end CriticalCounting.Ising.Spine.Physical.Rational

/-!
# Denominator queries need only finitely many retained child weights

This is the same Qₙ evaluator as in SpineRows, with the inputs restricted
to the direct children of s. Repeated child occurrences share one value.
No current-row answer, real upper bound function, integer array, or Gram
oracle is an argument to this evaluator.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open Proposal Batch Retain PortEvents

section Domain

variable {W : Type*}

/-- The input has one value per *distinct* direct child and vertex. -/
abbrev ChildData (W : Type*) (s : PlaneShape) :=
  {a : PlaneShape // a ∈ Device.tops s} → W → ℚ

def look (s : PlaneShape) (w : ChildData W s) (a : PlaneShape) (v : W) : ℚ :=
  if h : a ∈ Device.tops s then w ⟨a,h⟩ v else 0

theorem look_get (s : PlaneShape) (w : ChildData W s) (a : PlaneShape)
    (ha : a ∈ Device.tops s) (v : W) : look s w a v = w ⟨a,ha⟩ v := by
  simp only [look, dif_pos ha]

def liftLook (s : PlaneShape) (w : ChildData W s) (a : PlaneShape) (v : W) : ℝ :=
  (look s w a v : ℝ)

theorem table_agree {b c : PlaneShape → W → ℝ} {s : PlaneShape}
    (h : ∀ a ∈ Device.tops s, ∀ v, b a v = c a v) :
    Retain.table b s = Retain.table c s := by
  induction s with
  | nil => rfl
  | branch a t _ ih =>
    have ht := ih (fun y hy v => h y (by rw [Device.tops]; exact List.mem_cons_of_mem _ hy) v)
    funext v i
    cases i with
    | zero => exact h a (by simp [Device.tops]) v
    | succ j => exact congrFun (congrFun ht v) j

theorem look_valid [Fintype W] [DecidableEq W] (s : PlaneShape) (w : ChildData W s)
    (hw : ∀ a v, 0 ≤ w a v ∧ w a v ≤ 1/8) (v : W) :
    Batch.Valid (Retain.table (liftLook s w) s v) ((1/8 : ℚ) : ℝ) := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  refine ⟨le_rfl, fun j => ?_⟩
  rcases Retain.table_source (liftLook s w) s v j with h | ⟨a,ha,h⟩
  · rw [h]; exact ⟨le_rfl, by norm_num⟩
  · rw [h, liftLook, look_get s w a ha]
    have hx : 0 ≤ (w ⟨a,ha⟩ v : ℝ) := by exact_mod_cast (hw ⟨a,ha⟩ v).1
    have hy : (w ⟨a,ha⟩ v : ℝ) ≤ ((1/8 : ℚ):ℝ) := by exact_mod_cast (hw ⟨a,ha⟩ v).2
    exact ⟨hx, by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hy⟩

end Domain

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (w : ChildData (V × Fin Δ) s) (hw : ∀ a v, 0 ≤ w a v ∧ w a v ≤ 1/8)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))

local notation "nP" => Fintype.card (V × Fin Δ)

def directRows (M : ℕ) [NeZero M] (i : Fin nP) : ℚ :=
  rows G pf ps U p rank hΔ hinj s B (look s w) (liftLook s w) (fun _ _ => rfl)
    (fun _ => ((1/8 : ℚ):ℝ)) (look_valid s w hw) e M i

/-- The output is equally valid against any real global table extending
the finite child inputs. Its current-row entries need not yet exist. -/
theorem directRows_supported (M : ℕ) [NeZero M] {δ ξ : ℝ}
    {z : PlaneShape → (V × Fin Δ) → ℝ}
    (hmatch : ∀ a v, (w a v : ℝ) = z a.val v)
    (hprec : (nP : ℝ) / Real.sqrt (M : ℝ) ≤
      δ / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B))) (i : Fin nP) :
    |(directRows G pf ps U p rank hΔ hinj s B w hw e M i : ℝ) -
      rowIntegral G pf ps U p rank hΔ hinj s B z i.val| ≤
      δ / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B)) := by
  have ht : Retain.table (liftLook s w) s = Retain.table z s := by
    apply table_agree
    intro a ha v
    rw [liftLook, look_get s w a ha]
    exact hmatch ⟨a,ha⟩ v
  have hr : rowIntegral G pf ps U p rank hΔ hinj s B (liftLook s w) i.val =
      rowIntegral G pf ps U p rank hΔ hinj s B z i.val := by
    unfold rowIntegral
    rw [ht]
  rw [← hr]
  exact rows_supported G pf ps U p rank hΔ hinj s B (look s w) (liftLook s w)
    (fun _ _ => rfl) (fun _ => ((1/8 : ℚ):ℝ)) (look_valid s w hw) e M hprec i

end CriticalCounting.Ising.Spine.Physical.Rational

/-!
# Explicit accuracy budget for retained rows
For δ = 2^(-B-1) and ξ ≤ 1, all length queries of a retained row can
use the same positive square M. It is polynomial in N, Δ and 2^B.
-/
set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open Proposal Batch Retain PortEvents

def rowRoot (Δ B N : ℕ) : ℕ :=
  1 + 2 * N^2 * (1 + 3*(Δ-1)*2^B) * 2^(B+1)

def rowBudget (Δ B N : ℕ) : ℕ := rowRoot Δ B N ^ 2

theorem root_pos (Δ B N : ℕ) : 0 < rowRoot Δ B N := by
  unfold rowRoot
  positivity

theorem budget_ne (Δ B N : ℕ) : NeZero (rowBudget Δ B N) :=
  ⟨(pow_pos (root_pos Δ B N) 2).ne'⟩

theorem row_precision (Δ B N : ℕ) (hN : 0 < N) {ξ : ℝ} (hξ : ξ ≤ 1) :
    (N : ℝ) / Real.sqrt (rowBudget Δ B N : ℝ) ≤
      (1 / 2^(B+1)) / ((2:ℝ) * N * max 1 (3 * dR Δ * ξ * 2^B)) := by
  have hA : 0 < max 1 (3 * dR Δ * ξ * 2^B) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : max 1 (3 * dR Δ * ξ * 2^B) ≤ 1 + 3 * dR Δ * 2^B := by
    refine max_le (le_add_of_nonneg_right ?_) (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    · unfold dR
      positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by unfold dR; positivity) hξ) (by positivity)
  have hR : 0 < (rowRoot Δ B N : ℝ) := by exact_mod_cast root_pos Δ B N
  rw [rowBudget, Nat.cast_pow, Real.sqrt_sq hR.le, div_le_div_iff₀ hR (by positivity),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (N:ℝ)^2 * max 1 (3 * dR Δ * ξ * 2^B) * 2^(B+1) := by ring
    _ ≤ 2 * (N:ℝ)^2 * (1 + 3 * dR Δ * 2^B) * 2^(B+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ ≤ (rowRoot Δ B N : ℝ) := by
      unfold rowRoot dR
      push_cast
      exact le_add_of_nonneg_left zero_le_one

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (w : ChildData (V × Fin Δ) s) (hw : ∀ a v, 0 ≤ w a v ∧ w a v ≤ 1/8)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))

local notation "nP" => Fintype.card (V × Fin Δ)

def sampled (i : Fin nP) : ℚ :=
  letI := budget_ne Δ B nP
  directRows G pf ps U p rank hΔ hinj s B w hw e (rowBudget Δ B nP) i

theorem sampled_supported {z : PlaneShape → (V × Fin Δ) → ℝ}
    (hmatch : ∀ a v, (w a v : ℝ) = z a.val v) {ξ : ℝ} (hξ : ξ ≤ 1) (i : Fin nP) :
    |(sampled G pf ps U p rank hΔ hinj s B w hw e i : ℝ) -
      rowIntegral G pf ps U p rank hΔ hinj s B z i.val| ≤
      (1 / 2^(B+1)) / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B)) := by
  let _ := budget_ne Δ B nP
  have hN : 0 < nP := Fintype.card_pos_iff.mpr ⟨p⟩
  exact directRows_supported G pf ps U p rank hΔ hinj s B w hw e
    (rowBudget Δ B nP) hmatch (row_precision Δ B nP hN hξ) i

end CriticalCounting.Ising.Spine.Physical.Rational

/-!
# Integer evaluation of the canonical cap index

The order behind a shape with k child edges is k+1. Taking reciprocal
integer inputs for ξ and η avoids any numerical evaluation of logarithms.
A larger externally supplied cap need not satisfy this size bound.
-/

namespace CriticalCounting.Ising.Spine.Physical.Rational
open WalkNorm

def capTarget (k N X H : ℕ) : ℕ :=
  4 * 4^(k+2) * (N+1) * X^(k+1) * H

def capIndex (k N X H : ℕ) : ℕ := Nat.clog 2 (capTarget k N X H)

theorem capIndex_eq (k N X H : ℕ) :
    RetainedBudget.bits (k+1) N (1 / (X:ℝ)) (1 / (H:ℝ)) = capIndex k N X H := by
  have ht : 4 * (4:ℝ)^(k+1+1) * ((N:ℝ)+1) * ((1/(X:ℝ))⁻¹)^(k+1) / (1/(H:ℝ)) =
      (capTarget k N X H : ℝ) := by
    simp only [capTarget, one_div, inv_inv, div_inv_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  unfold RetainedBudget.bits capIndex
  rw [ht, Nat.ceil_natCast]

theorem capIndex_range (k N X H : ℕ) (hX : 0 < X) (hH : 0 < H) :
    capTarget k N X H ≤ 2 ^ capIndex k N X H ∧
    2 ^ capIndex k N X H < 2 * capTarget k N X H := by
  set T := capTarget k N X H
  have ht : 0 < T := by change 0 < capTarget k N X H; unfold capTarget; positivity
  change T ≤ 2 ^ Nat.clog 2 T ∧ 2 ^ Nat.clog 2 T < 2 * T
  refine ⟨Nat.le_pow_clog one_lt_two T, ?_⟩
  by_cases h : 1 < T
  · have hh := Nat.pow_pred_clog_lt_self one_lt_two h
    have hp : 1 ≤ Nat.clog 2 T := Nat.clog_pos one_lt_two h
    calc
      2 ^ Nat.clog 2 T = 2 ^ (Nat.clog 2 T - 1 + 1) := by rw [Nat.sub_add_cancel hp]
      _ = 2 ^ (Nat.clog 2 T - 1) * 2 := pow_succ _ _
      _ < T * 2 := Nat.mul_lt_mul_of_pos_right hh (by decide)
      _ = 2 * T := Nat.mul_comm _ _
  · have h1 : T = 1 := by omega
    rw [h1, Nat.clog_one_right]
    decide

theorem cap_budget (Δ k N X H : ℕ) (hX : 0 < X) (hH : 0 < H) :
    let T := capTarget k N X H
    rowBudget Δ (capIndex k N X H) N ≤ (1 + 8*N^2*(1 + 6*(Δ-1)*T)*T)^2 := by
  dsimp only
  have hc := (capIndex_range k N X H hX hH).2.le
  unfold rowBudget rowRoot
  rw [pow_succ 2 (capIndex k N X H)]
  calc
    _ ≤ (1 + 2*N^2*(1+3*(Δ-1)*(2*capTarget k N X H))*((2*capTarget k N X H)*2))^2 := by
      gcongr
    _ = _ := by ring

end CriticalCounting.Ising.Spine.Physical.Rational
