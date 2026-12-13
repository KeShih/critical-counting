import CriticalCounting.Ising.PortEvents.IntegerTape
import CriticalCounting.Ising.PortEvents.RationalPort
import CriticalCounting.Ising.PortEvents.PolymerSums
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Building local arrays from rational edges

An explicit coding is supplied for the graph's killed-dart alphabet.
No real-to-integer oracle: each integer entry is computed
from a displayed rational with a proved clearing denominator.

Integration notes (review). Main result: `FiniteGraph.solve_error`. For endpoints l, r : Fin b → Fin v, rational weights q, ports pf/ps with injective endPort, 2 ≤ Δ, |q_e| ≤ 1/(Δ−1), any residual U, any launch x and m > 0, the rational `FiniteGraph.solve` is within 3(Δ−1)(vΔ)²/√m of PowerSeries.coeff 1 (((graph l r q).expand Δ pf ps).Bser U x), the exact first coefficient with zero bias (via `PolymerSums.plan_first`). The definition path (`layout`, `order`, `treeQ`, `pairQ`, `packedAtom`, `arrays`, `firstValue`, `solve`) is compiled Lean code. It contains no noncomputable declaration and no Gram, real or labelling oracle, and the caller supplies no table, rank or letter code. `FiniteTape.code` appears only in `pack_ref`, which `solve_error` does not use. 'Algorithm' and 'executable' mean only this. The Atoms passed to `IntegerTape.pooled` still carry ℝ-valued kernels and weights, which are computable but never read by `Input.evaluate`. `arrays` are functions recomputed at each lookup, not stored tables. No #eval, operation count, memory, intermediate-bit or running-time bound is proved, and the project has no cost model. This closes IntegerFirst's open items (1) and (2), and the rank part of (3), for rational inputs, and RationalPort's 'not transported / not packed' item. It subsumes `IntegerTape.first_error` and the Classical `IntegerTape.arrays` for rational q; `firstValue_error` re-derives that bound for the `layout`-coded atoms. What remains: ports pf/ps, U and x are inputs, and no port assignment with an hinj proof is built from a simple graph G. Only k = 1 is covered. Coefficients 2 ≤ k ≤ K (child batches, rounded masses, counters, masks, ξ restoration, Tape 2, the stopped spine) and the assembly into the partition-function algorithm and FPTAS are not formalised, so the bias hypothesis of `portExpansion_algorithm_eps_of_tapes` is discharged only for k = 1. The plan keeps FiniteTape's deviations from §1.4: fixed lengths 1..|Ṽ|, decoding of all positions, and the rank-based Forward test.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-graph-first/GraphChecked.lean (sha256 89295a8c...), installed as Ising/PortEvents/GraphFirst.lean; rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.PortEvents.RationalPort
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Ising.Proposal
open CriticalCounting.Ising.PortEvents.Raw
open CriticalCounting.Ising.PortEvents.FiniteTape
open CriticalCounting.Ising.PortEvents.Denominators
open CriticalCounting.Ising.TapeBridge

section Ext

variable {N : ℕ} {σ : Type*}

lemma forest_eq [Fintype σ] (T U : MarkovForest N σ)
    (hp : T.par = U.par) (hk : T.κ = U.κ) : T = U := by
  cases T with
  | mk p _ k _ _ =>
    cases U with
    | mk p' _ k' _ _ =>
      change p = p' at hp
      change k = k' at hk
      subst p'
      subst k'
      rfl

lemma query_eq (f g : PairFactor N σ) (ha : f.a = g.a) (hb : f.b = g.b)
    (hx : f.φ = g.φ) : f = g := by
  cases f with
  | mk a b q _ =>
    cases g with
    | mk a' b' q' _ =>
      change a = a' at ha
      change b = b' at hb
      change q = q' at hx
      subst a'
      subst b'
      subst q'
      rfl

end Ext

section Build

def positions (n : ℕ) : Fin ((n+1)*(n+1)+1+(n+1)) → Fin (n+1) × Fin (n+1) :=
  Fin.append
    (Fin.cons (Fin.last n, Fin.last n)
      (fun j => (finProdFinEquiv.symm j : Fin (n+1) × Fin (n+1))))
    (fun i => (i,i))

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
   {Δ : ℕ} (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
   (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
   (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = H.t e)
   (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
   (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

local notation "Sym" => Option (XDart V E Δ)
local notation "Len" => Fintype.card (V × Fin Δ)
abbrev countQ (n : ℕ) := (n+1)*(n+1)+1+(n+1)

def treeQ (n : ℕ) : MarkovForest (n+1) Sym where
  par := linePar
  par_lt := linePar_lt
  κ _ p a := (rowQ H pf ps U x p a : ℝ)
  κ_nonneg _ p a := by
    rw [rowQ_cast H pf ps U x hΔ]
    exact row_nonneg H pf ps U x hΔ hinj p a
  κ_sum _ p := by
    simp only [rowQ_cast H pf ps U x hΔ]
    exact row_sum H pf ps U x p

theorem treeQ_eq (n : ℕ) :
    treeQ H pf ps U x hΔ hinj n = tape H pf ps U x hΔ hinj n :=
  forest_eq _ _ rfl (funext fun _ => funext fun p => funext fun a =>
    rowQ_cast H pf ps U x hΔ p a)

def pairQ (n : ℕ) (k : Fin (countQ n)) : PairFactor (n+1) Sym where
  a := (positions n k).1
  b := (positions n k).2
  φ s t := (factorQ H pf ps U x rank q n k s t : ℝ)
  abs_le s t := by
    rw [factorQ_cast H pf ps U x rank hΔ ht q hq]
    exact (signedChecks H pf ps U x rank ∅ ∅ hΔ ht n k).abs_le _ _

theorem positions_eq (n : ℕ) (k : Fin (countQ n)) :
    let a := signedChecks H pf ps U x rank ∅ ∅ hΔ ht n k
    positions n k = (a.a,a.b) := by
  dsimp only
  unfold signedChecks positions
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Fin.append_left]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [checks, Fin.cons_zero, Fin.cons_zero]
      rfl
    · rw [checks, Fin.cons_succ, Fin.cons_succ]
      rfl
  · rw [Fin.append_right, Fin.append_right]
    rfl

theorem pairQ_eq (n : ℕ) (k : Fin (countQ n)) :
    pairQ H pf ps U x rank q hq hΔ ht n k =
      signedChecks H pf ps U x rank ∅ ∅ hΔ ht n k := by
  have h := positions_eq H pf ps U x rank hΔ ht n k
  exact query_eq _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)
    (funext fun a => funext fun b => factorQ_cast H pf ps U x rank hΔ ht q hq n k a b)

variable (e : Option (XDart V E Δ) ≃ Fin (width V E Δ + 1))

def packedAtom (n : ℕ) : TapeBridge.Atom :=
  TapeBridge.Atom.mk (n+1) (width V E Δ) (countQ n) ((3*(Δ-1) : ℕ) : ℝ)
    (FiniteTape.transport e (treeQ H pf ps U x hΔ hinj n))
    (fun k => FiniteTape.transportPair e (pairQ H pf ps U x rank q hq hΔ ht n k))

local notation "pack₀" => packedAtom H pf ps U x rank q hq hΔ hinj ht e
local notation "A₀" => kernelDen Δ
local notation "B₀" => factorDen Δ (TapeInt.den q)

/-- Each entry is the numerator of a specified scaled rational. -/
def arrays (n : ℕ) : IntegerTape.Local (pack₀ n) A₀ B₀ where
  kern _ p a := scaled A₀ (rowQ H pf ps U x (p.map e.symm) (e.symm a))
  pair k a b := scaled B₀ (factorQ H pf ps U x rank q n k (e.symm a) (e.symm b))
  hk _ p a := by
    refine scaled_cast (x := rowQ H pf ps U x (p.map e.symm) (e.symm a)) ?_
    rw [rowQ_cast H pf ps U x hΔ]
    exact row_clears H pf ps U x hΔ _ _
  hp k a b := by
    refine scaled_cast (x := factorQ H pf ps U x rank q n k (e.symm a) (e.symm b)) ?_
    exact (congrArg (Denominators.Clears B₀)
      (factorQ_cast H pf ps U x rank hΔ ht q hq n k (e.symm a) (e.symm b))).mpr
      (signedChecks_clears H pf ps U x hΔ ht rank ∅ ∅ (edge_scale H q hq)
        n k (e.symm a) (e.symm b))

lemma pack_value (n : ℕ) :
    (pack₀ n).val = (atom H pf ps U x rank ∅ ∅ hΔ hinj ht n).val := by
  unfold Atom.val packedAtom atom
  rw [transport_integral, transport_integral, treeQ_eq]
  simp only [pairQ_eq, Nat.cast_mul, Nat.cast_ofNat, dR]

lemma pack_load (n : ℕ) :
    (pack₀ n).load = (atom H pf ps U x rank ∅ ∅ hΔ hinj ht n).load := by
  simp only [Atom.load, packedAtom, atom, Nat.cast_mul, Nat.cast_ofNat, dR]

/-- With the semantic code from FiniteTape the packed atom itself
agrees. A different enumeration preserves val and load, not necessarily
the chosen optimizer in a tie. -/
theorem pack_ref (n : ℕ) :
    packedAtom H pf ps U x rank q hq hΔ hinj ht (code V E Δ) n =
      atom H pf ps U x rank ∅ ∅ hΔ hinj ht n := by
  simp only [packedAtom, atom, treeQ_eq, pairQ_eq, Nat.cast_mul, Nat.cast_ofNat, dR]

/-- Full arithmetic from rational edge weights, given a letter layout. -/
def firstValue (m : ℕ) [NeZero m] : ℚ :=
  IntegerTape.pooled (fun i : Fin Len => pack₀ i.val)
    (fun i => arrays H pf ps U x rank q hq hΔ hinj ht e i.val)
    (3*(Δ-1)) m

theorem firstValue_error (hr : Function.Injective rank) (m : ℕ) [NeZero m] :
    |(firstValue H pf ps U x rank q hq hΔ hinj ht e m : ℝ) -
      PowerSeries.coeff 1 ((H.expand Δ pf ps).Bser U x)| ≤
        3 * dR Δ * (Len : ℝ)^2 / Real.sqrt (m : ℝ) := by
  let a := fun i : Fin Len => pack₀ i.val
  have h := IntegerTape.pooled_error a
    (fun i => arrays H pf ps U x rank q hq hΔ hinj ht e i.val)
    (kernelDen_pos Δ) (factorDen_pos Δ (TapeInt.den_pos q)) (3*(Δ-1))
    (fun _ => rfl) m
  have hv : target (List.ofFn a) = target (plan H pf ps U x rank ∅ ∅ hΔ hinj ht) := by
    simp only [target, a, plan, List.map_ofFn, Function.comp_def, pack_value]
  have hl : load (List.ofFn a) = load (plan H pf ps U x rank ∅ ∅ hΔ hinj ht) := by
    simp only [load, a, plan, List.map_ofFn, Function.comp_def, pack_load]
  rw [hv, hl, Polymer.plan_first H pf ps U x rank hΔ hinj ht hr] at h
  exact h.trans (div_le_div_of_nonneg_right
    (plan_load H pf ps U x hΔ hinj ht rank ∅ ∅) (Real.sqrt_nonneg _))

end Build

namespace FiniteGraph

/-- Explicit finite arithmetic coding of the killed dart alphabet. -/
def layout (v b Δ : ℕ) :
    Option (XDart (Fin v) (Fin b) Δ) ≃ Fin (width (Fin v) (Fin b) Δ + 1) :=
  let p : ((Fin v × Fin (Δ-1)) ⊕ Fin b) ≃ Fin (v*(Δ-1)+b) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let d := (Equiv.prodCongr p finTwoEquiv.symm).trans finProdFinEquiv
  ((Equiv.optionCongr d).trans (finSuccEquiv _).symm).trans
    (finCongr (by simp [width]))

def order (v b Δ : ℕ) (f : XDart (Fin v) (Fin b) Δ) : ℕ :=
  (layout v b Δ (some f)).val

theorem order_injective (v b Δ : ℕ) : Function.Injective (order v b Δ) := by
  intro f g h
  exact Option.some.inj ((layout v b Δ).injective (Fin.ext h))

variable {v b Δ : ℕ} (l r : Fin b → Fin v) (q : Fin b → ℚ)

def graph : WeightedMultigraph (Fin v) (Fin b) := ⟨l,r,fun i => (q i : ℝ)⟩

variable (pf ps : Fin b → Fin Δ) (U : Finset (Fin v × Fin Δ)) (x : Fin v × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective ((graph l r q).endPort pf ps))
  (ht : ∀ j, |(q j : ℝ)| ≤ 1 / dR Δ)

/-- Rational algorithm for coefficient one. No scaled array, ordering
or letter-equivalence oracle is supplied by the caller. -/
def solve (m : ℕ) [NeZero m] : ℚ :=
  firstValue (graph l r q) pf ps U x (order v b Δ) q (fun _ => rfl)
    hΔ hinj ht (layout v b Δ) m

theorem solve_error (m : ℕ) [NeZero m] :
    |(solve l r q pf ps U x hΔ hinj ht m : ℝ) -
      PowerSeries.coeff 1 (((graph l r q).expand Δ pf ps).Bser U x)| ≤
        3 * dR Δ * ((v * Δ : ℕ) : ℝ)^2 / Real.sqrt (m : ℝ) := by
  simpa only [solve, Fintype.card_prod, Fintype.card_fin] using
    firstValue_error (graph l r q) pf ps U x (order v b Δ) q (fun _ => rfl)
      hΔ hinj ht (layout v b Δ) (order_injective v b Δ) m

end FiniteGraph
end CriticalCounting.Ising.PortEvents.RationalPort
