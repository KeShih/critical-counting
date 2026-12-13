import CriticalCounting.Ising.SpineMicro
import CriticalCounting.Ising.SpineRational

/-!
# Exact rational and scaled integer entries for graph micro slots

The base transition is used only for the first position of each block, and
for the unreachable `none` parent at later positions. The remaining rows
copy the main symbol and draw one child index or the missing-mass atom.
All input tables and comparison data are finite; no whole-path evaluation
or real equality test appears in the evaluator.

Integration notes (review). Scope (review 2026-12-13). This module gives exact rational and scaled-integer entries for the SpineMicro micro-slot kernel. conditionalQ/mainQ/transQ cast exactly to SpineMicro.conditional/mainRow/trans. The graph instance chainQ, with base Physical.Rational.chainQ and windows from Emit.readSite, casts exactly to the κ of SpineMicro.physical (chainQ_cast, given hb and hf). Clearing results: transQ_clear/chainQ_clear clear every entry at A·D when the base entries are cleared by A and the pool entries by D. poolDen (the product of the denominators of all pool entries) is positive, clears every entry, and is at most 2^(Σ size den). kern = scaled (A·D) ∘ chainQ satisfies (kern : ℝ) = κ·(A·D) (graph_scaled_cast, graph_pool_cast). The weight-bearing hypotheses are ha, hf and hb. ha says the base rational chain is cleared by A; it is assumed per n here, and its n-uniform discharge (A = startScale) is SpineScales.chainQ_clear, not yet installed. hf: the rational pool casts to the Pool C, which is free, not tied to child lists or retained child laws, with card ι unconstrained. hb: the rational child masses, as in SpineRational. The identities are informative only for A > 0 (D = poolDen is positive; A is not constrained); for A = 0 they read 0 = 0. Not proved: an Input/ScaledInput term; integer pair tables for the micro chain (Bundle.factors over the slot reader, i.e. PacketQ.factorQ instantiated, and the main gates lifted via Bundle.liftMain); a bound |kern| ≤ A·D; transport to a Fin-coded alphabet. cellCode is an unused equivalence, and its 'polynomial size' is a cardinality identity only. poolDen_cap is a magnitude bound, not a bit or time bound. SpineMicro's open items (i)–(v) all remain. The docstring of kern ('Input.kern can be realized with the same base scale at every path length') describes intended use: it needs SpineScales for ha and positive A, and no Input is built. Nothing here is a cost statement; the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-micro-q (sha256 579ba7a7...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset

namespace CriticalCounting.Ising.Spine.Micro.Rational

open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open Proposal Retain Station PortEvents Denominators

variable {σ ι V : Type*} {n m : ℕ}

/-- Works with any supplied finite bijections, including the empty ID
alphabet. The polynomial size is the base width times the ID width plus
the one missing-mass symbol per base letter. -/
def cellCode {s h : ℕ} (e : σ ≃ Fin (s+1)) (r : ι ≃ Fin h) :
    Cell σ ι ≃ Fin ((s+1)*h+s+1) :=
  (Equiv.prodCongr e ((Equiv.optionCongr r).trans (finSuccEquiv h).symm)).trans
    (finProdFinEquiv : Fin (s+1) × Fin (h+1) ≃ Fin ((s+1)*(h+1)))

variable [Fintype ι] [DecidableEq ι]
  (d : Fin m → V → ι → ℚ)

def conditionalQ (i : Fin (n+1)) (j : Fin m) (a : Site V) : Option ι → ℚ
  | none => if active i j a then 1 - ∑ x, d j a.label x else 1
  | some x => if active i j a then d j a.label x else 0

theorem conditionalQ_cast (P : Pool m V ι) (hd : ∀ j v k, (d j v k : ℝ) = P.prob j v k)
    (i : Fin (n+1)) (j : Fin m) (a : Site V) (x : Option ι) :
    (conditionalQ d i j a x : ℝ) = conditional P i j a x := by
  cases x <;> rw [conditionalQ, conditional] <;> split_ifs <;>
    simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_zero, Rat.cast_sum, hd]

theorem conditionalQ_clear {D : ℕ} (hd : ∀ j v k, Clears D (d j v k : ℝ))
    (i : Fin (n+1)) (j : Fin m) (a : Site V) (x : Option ι) :
    Clears D (conditionalQ d i j a x : ℝ) := by
  cases x with
  | none =>
    rw [conditionalQ]
    split_ifs
    · rw [Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
      exact clears_sub (clears_one _) (clears_sum _ (hd _ _))
    · rw [Rat.cast_one]
      exact clears_one _
  | some k =>
    rw [conditionalQ]
    split_ifs
    · exact hd _ _ _
    · rw [Rat.cast_zero]
      exact clears_zero _

section Kernel
variable [DecidableEq σ] (κ : Fin (n+1) → Option σ → σ → ℚ)
  (site : σ → Site V)

def mainQ (i : Fin (n+1)) (p : Option (Cell σ ι)) (u : Cell σ ι) : ℚ :=
  if u.2 = none then κ i (p.map Prod.fst) u.1 else 0

def microQ (i : Fin (n+1)) (j : Fin m) : Option (Cell σ ι) → Cell σ ι → ℚ
  | none, u => mainQ κ i none u
  | some p, u => if u.1 = p.1 then conditionalQ d i j (site p.1) u.2 else 0

def transQ (k : Pos n m) (p : Option (Cell σ ι)) (u : Cell σ ι) : ℚ :=
  Fin.cases (motive := fun _ => ℚ) (mainQ κ (pair k).1 p u)
    (fun j => microQ d κ site (pair k).1 j p u) (pair k).2

variable [Fintype σ] (T : MarkovForest (n+1) σ)
  (hκ : ∀ i y a, (κ i y a : ℝ) = T.κ i y a)

include hκ in
theorem mainQ_cast (i : Fin (n+1)) (y : Option (Cell σ ι)) (a : Cell σ ι) :
    (mainQ κ i y a : ℝ) = mainRow T i y a := by
  rw [mainQ, mainRow]
  split_ifs
  · exact hκ _ _ _
  · exact Rat.cast_zero

include hκ in
theorem transQ_cast (K : Draws n m σ ι)
    (hK : ∀ i j a x, (conditionalQ d i j (site a) x : ℝ) = K.prob i j a x)
    (k : Pos n m) (y : Option (Cell σ ι)) (a : Cell σ ι) :
    (transQ d κ site k y a : ℝ) = trans T K k y a := by
  obtain ⟨i,j,rfl⟩ := cover k
  refine Fin.cases ?_ (fun r => ?_) j
  · simp only [transQ, trans, pair_at, Fin.cases_zero]
    exact mainQ_cast κ T hκ _ _ _
  · simp only [transQ, trans, pair_at, Fin.cases_succ]
    cases y with
    | none => exact mainQ_cast κ T hκ _ _ _
    | some y =>
      rw [microQ, microRow]
      split_ifs
      · exact hK _ _ _ _
      · exact Rat.cast_zero

theorem transQ_clear {A D : ℕ} (ha : ∀ i y x, Clears A (κ i y x : ℝ))
    (hd : ∀ j v k, Clears D (d j v k : ℝ))
    (k : Pos n m) (y : Option (Cell σ ι)) (a : Cell σ ι) :
    Clears (A*D) (transQ d κ site k y a : ℝ) := by
  have hmain : ∀ i y, Clears (A*D) (mainQ κ i y a : ℝ) := by
    intro i p
    rw [mainQ]
    split_ifs
    · exact clears_dvd (ha _ _ _) (dvd_mul_right A D)
    · rw [Rat.cast_zero]
      exact clears_zero _
  obtain ⟨i,j,rfl⟩ := cover k
  refine Fin.cases ?_ (fun r => ?_) j
  · simp only [transQ, pair_at, Fin.cases_zero]
    exact hmain _ _
  · simp only [transQ, pair_at, Fin.cases_succ]
    cases y with
    | none => exact hmain _ _
    | some y =>
      rw [microQ]
      split_ifs
      · exact clears_dvd (conditionalQ_clear d hd _ _ _ _) (dvd_mul_left D A)
      · rw [Rat.cast_zero]
        exact clears_zero _

end Kernel

section Scale
variable [Fintype V]

def poolVector (p : Fin m × V × ι) := d p.1 p.2.1 p.2.2

/-- A concrete fallback denominator over single child-table entries, never
over tuples of siblings or over complete paths. -/
def poolDen : ℕ := TapeInt.den (poolVector d)

theorem poolDen_pos : 0 < poolDen d := TapeInt.den_pos _

theorem poolDen_cap : poolDen d ≤ 2 ^ (∑ p, (poolVector d p).den.size) :=
  TapeInt.den_le _

theorem poolDen_clear (j : Fin m) (v : V) (k : ι) : Clears (poolDen d) (d j v k : ℝ) := by
  refine ⟨TapeInt.numer (poolDen d) (d j v k), ?_⟩
  have h := congrArg (fun r : ℚ => (r : ℝ)) (TapeInt.cast_numer (poolVector d) (j,v,k))
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
  exact h.symm

end Scale

section Graph

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℚ)
  (c : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = c a v)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table c s v) (S v))
  (owner n : ℕ) (f : Fin (arity s) → (V × Fin Δ) → ι → ℚ)
  (C : Pool (arity s) (V × Fin Δ) ι)
  (hf : ∀ j v k, (f j v k : ℝ) = C.prob j v k)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "BaseQ" => Physical.Rational.chainQ G pf ps U x s B b n
local notation "Aug" => physical G pf ps U x hΔ hinj s B c S hv owner n C
local notation "SiteFn" => Emit.readSite G pf ps x owner (owner+1) s

def chainQ : Pos n (arity s) → Option (Cell Letter ι) → Cell Letter ι → ℚ :=
  letI : DecidableEq Letter := symbolEq V E Δ (arity s) B
  transQ f BaseQ SiteFn

include hb hf in
theorem chainQ_cast (k : Pos n (arity s)) (y : Option (Cell Letter ι)) (a : Cell Letter ι) :
    (chainQ G pf ps U x s B b owner n f k y a : ℝ) = (Aug).κ k y a := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  exact transQ_cast f BaseQ SiteFn (Physical.chain G pf ps U x hΔ hinj s B c S hv n)
    (Physical.Rational.chainQ_cast G pf ps U x hΔ hinj s B b c hb S hv n)
    (actual G pf ps x s B owner n C) (fun i j a z => conditionalQ_cast f C hf i j _ z) k y a

variable {A : ℕ}
  (ha : ∀ (i : Fin (n+1)) (y : Option (Lift.Symbol (Option (XDart V E Δ)) (arity s) B))
    (a : Lift.Symbol (Option (XDart V E Δ)) (arity s) B),
    Clears A ((Physical.Rational.chainQ G pf ps U x s B b n i y a : ℚ) : ℝ))

include ha in
theorem chainQ_clear {D : ℕ} (hd : ∀ j v u, Clears D (f j v u : ℝ))
    (k : Pos n (arity s)) (y : Option (Cell Letter ι)) (a : Cell Letter ι) :
    Clears (A*D) (chainQ G pf ps U x s B b owner n f k y a : ℝ) := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  exact transQ_clear f BaseQ SiteFn ha hd k y a

/-- Input.kern can be realized with the same base scale at every path
length and one common denominator over the compressed child entries. -/
def kern (A D : ℕ) (k : Pos n (arity s)) (y : Option (Cell Letter ι)) (a : Cell Letter ι) :
    ℤ := RationalPort.scaled (A*D) (chainQ G pf ps U x s B b owner n f k y a)

include hb hf ha in
theorem graph_scaled_cast {D : ℕ} (hd : ∀ j v u, Clears D (f j v u : ℝ))
    (k : Pos n (arity s)) (y : Option (Cell Letter ι)) (a : Cell Letter ι) :
    (kern G pf ps U x s B b owner n f A D k y a : ℝ) =
      (Aug).κ k y a * ((A*D : ℕ) : ℝ) := by
  rw [kern, RationalPort.scaled_cast (chainQ_clear G pf ps U x s B b owner n f ha hd k y a),
    chainQ_cast G pf ps U x hΔ hinj s B b c hb S hv owner n f C hf]

include hb hf ha in
theorem graph_pool_cast
    (k : Pos n (arity s)) (y : Option (Cell Letter ι)) (a : Cell Letter ι) :
    (kern G pf ps U x s B b owner n f A (poolDen f) k y a : ℝ) =
      (Aug).κ k y a * ((A*poolDen f : ℕ) : ℝ) :=
  graph_scaled_cast G pf ps U x hΔ hinj s B b c hb S hv owner n f C hf ha
    (poolDen_clear f) k y a

end Graph
end CriticalCounting.Ising.Spine.Micro.Rational
