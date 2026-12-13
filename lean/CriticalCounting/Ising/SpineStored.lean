import CriticalCounting.Ising.SpineRowOracle
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Basic

/-!
# A materialized recursion for the retained denominator table

Tables use the supplied order of expanded vertices. Each occurrence
collects the lists of its direct children before filling its own list.
Calling a kernel entry only looks up a child value in those lists.
The clamp belongs on child reads, never on the value being written.
This makes the algorithm total without a real super-solution input.

Integration notes (review). This module constructs the denominator table, not its accuracy. `bottom` is a compiled, total recursion on PlaneShape (well-founded on nodes) that returns one ℚ-list per shape occurrence, indexed by a caller-supplied vertex list `dom`. Each entry is keepQ(2^-(B+1), 3(Δ−1)ξ2^B·Σ_i sampled_i), where `sampled` is SpineRowOracle's directRows at budget rowBudget Δ B nP, evaluated on the clamped child reads safe(w) ∈ [0,1/8]. The written value is never clamped. Under `cover : ∀ x, x ∈ dom`, `stored_eq` is the logical recurrence, `masses_clear` gives the common denominator 2^(B+1), and `masses_write` is literally the `hb` premise of Retain.canonical_kept with δ = 2^-(B+1). No Tstar, supersolution or real table is an input. The proof that the clamp is inactive, Down and the rounding bound are in SpineCertified. 'Materialized' and 'bottom-up' describe the shape of the definitions only. The recursion recomputes per occurrence, with no sharing across equal shapes, across sites p (`stored s p` re-evaluates `bottom s` semantically) or across the shapes of a layer. Lookups use idxOf, and `readout` is a semantic restatement. The inputs `dom` (a computable covering list; Finset.univ.toList is noncomputable), `e`, `rank` and rational ξ must be supplied. Generic names (`grid`, `safe`, `bottom`, `stored`, `masses`, `readout`) live in Ising.Spine.Physical.Rational and may clash under `open` with, e.g., Positive.BinaryGram.grid. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-stored, file StoredExact.lean (sha256 624e2959...), installed as SpineStored.lean; rechecked here.
-/
set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.Spine.Physical.Rational
open Proposal Retain PortEvents Denominators

section Grid

def grid (B : ℕ) : ℚ := 1 / 2^(B+1)

def keepQ (δ a : ℚ) : ℚ := δ * (⌊(a-δ/2)/δ⌋₊ : ℚ)

theorem grid_cast (B : ℕ) : (grid B : ℝ) = 1 / 2^(B+1) := by
  rw [grid, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]

theorem floor_coe (x : ℚ) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem keepQ_cast (δ a : ℚ) :
    (keepQ δ a : ℝ) = Pool.keep (δ:ℝ) (a:ℝ) := by
  rw [keepQ, Rat.cast_mul, Rat.cast_natCast, ← floor_coe, Rat.cast_div, Rat.cast_sub,
    Rat.cast_div, Rat.cast_ofNat]
  rfl

theorem keepQ_nonneg (B : ℕ) (a : ℚ) : 0 ≤ keepQ (grid B) a := by
  unfold keepQ grid
  positivity

theorem keepQ_clears (B : ℕ) (a : ℚ) :
    Clears (2^(B+1)) (keepQ (grid B) a : ℝ) := by
  let j : ℕ := ⌊(a-grid B/2)/grid B⌋₊
  refine ⟨(j:ℤ), ?_⟩
  change ((grid B * (j:ℚ) : ℚ):ℝ) * ((2^(B+1) : ℕ):ℝ) = ((j:ℤ):ℝ)
  rw [Rat.cast_mul, grid_cast, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]
  field_simp

end Grid

section Lookup

variable {W A : Type*} [DecidableEq W]

def getKey (dom : List W) (data : List A) (x : W) (fallback : A) : A :=
  (data[dom.idxOf x]?).getD fallback

theorem getKey_map {dom : List W} {x : W} (h : x ∈ dom) (f : W → A) (d : A) :
    getKey dom (dom.map f) x d = f x := by
  rw [getKey, List.getElem?_map, List.getElem?_idxOf h]
  rfl

def readChildren (dom : List W) (s : PlaneShape) (history : List (List ℚ)) :
    ChildData W s :=
  fun a v => getKey dom (getKey (Device.tops s) history a.val []) v 0

theorem readChildren_eq (dom : List W) (s : PlaneShape) (F : PlaneShape → List ℚ) :
    readChildren dom s ((Device.tops s).attach.map fun a => F a.val) =
      fun a v => getKey dom (F a.val) v 0 := by
  rw [List.attach_map_val]
  funext a v
  rw [readChildren, getKey_map a.property]

def safe {s : PlaneShape} (w : ChildData W s) : ChildData W s :=
  fun a v => max 0 (min (w a v) (1/8))

theorem safe_bounded {s : PlaneShape} (w : ChildData W s) :
    ∀ a v, 0 ≤ safe w a v ∧ safe w a v ≤ 1/8 :=
  fun _ _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem safe_same {s : PlaneShape} (w : ChildData W s)
    (h : ∀ a v, 0 ≤ w a v ∧ w a v ≤ 1/8) : safe w = w := by
  funext a v
  rw [safe, min_eq_left (h a v).2, max_eq_right (h a v).1]

end Lookup

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (B : ℕ) (ξ : ℚ)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (cover : ∀ x, x ∈ dom)

local notation "nP" => Fintype.card (V × Fin Δ)

def nodeRead (s : PlaneShape) (w : ChildData (V × Fin Δ) s)
    (p : V × Fin Δ) (i : Fin nP) : ℚ :=
  sampled G pf ps U p rank hΔ hinj s B (safe w) (safe_bounded w) e i

def nodeWrite (s : PlaneShape) (w : ChildData (V × Fin Δ) s)
    (p : V × Fin Δ) : ℚ :=
  keepQ (grid B) (3 * ((Δ-1 : ℕ):ℚ) * ξ * 2^B *
    ∑ i : Fin nP, nodeRead G pf ps U rank hΔ hinj B e s w p i)

def bottom (s : PlaneShape) : List ℚ :=
  let history := (Device.tops s).attach.map fun a =>
    bottom a.val
  let entries := readChildren dom s history
  dom.map (nodeWrite G pf ps U rank hΔ hinj B ξ e s entries)
termination_by s.nodes
decreasing_by exact Device.nodes_lt_of_mem_tops a.property

local notation "F₀" => bottom G pf ps U rank hΔ hinj B ξ e dom

def stored (s : PlaneShape) (p : V × Fin Δ) : ℚ :=
  getKey dom (F₀ s) p 0

local notation "z₀" => stored G pf ps U rank hΔ hinj B ξ e dom

def storedKids (s : PlaneShape) : ChildData (V × Fin Δ) s :=
  fun a v => z₀ a.val v

local notation "W₀" => storedKids G pf ps U rank hΔ hinj B ξ e dom

def readout (s : PlaneShape) (p : V × Fin Δ) (i : Fin nP) : ℚ :=
  nodeRead G pf ps U rank hΔ hinj B e s (W₀ s) p i

def masses (s : PlaneShape) (p : V × Fin Δ) : ℝ := (z₀ s p : ℝ)

local notation "Z₀" => masses G pf ps U rank hΔ hinj B ξ e dom
local notation "Q₀" => readout G pf ps U rank hΔ hinj B ξ e dom

theorem bottom_length (s : PlaneShape) : (F₀ s).length = dom.length := by
  rw [bottom, List.length_map]

include cover in
theorem stored_eq (s : PlaneShape) (p : V × Fin Δ) :
    z₀ s p = nodeWrite G pf ps U rank hΔ hinj B ξ e s (W₀ s) p := by
  rw [stored, bottom, getKey_map (cover p)]
  exact congrArg (fun w => nodeWrite G pf ps U rank hΔ hinj B ξ e s w p)
    (readChildren_eq dom s F₀)

include cover in
theorem masses_nonneg (s : PlaneShape) (p : V × Fin Δ) : 0 ≤ Z₀ s p := by
  rw [masses, stored_eq G pf ps U rank hΔ hinj B ξ e dom cover, nodeWrite]
  exact Rat.cast_nonneg.mpr (keepQ_nonneg B _)

include cover in
theorem masses_clear (s : PlaneShape) (p : V × Fin Δ) :
    Clears (2^(B+1)) (Z₀ s p) := by
  rw [masses, stored_eq G pf ps U rank hΔ hinj B ξ e dom cover, nodeWrite]
  exact keepQ_clears _ _

include cover in
theorem masses_write (s : PlaneShape) (p : V × Fin Δ) :
    Z₀ s p = Pool.keep (1 / 2^(B+1))
      (3 * dR Δ * (ξ:ℝ) * 2^B * ∑ i : Fin nP, (Q₀ s p i : ℝ)) := by
  rw [masses, stored_eq G pf ps U rank hΔ hinj B ξ e dom cover, nodeWrite, keepQ_cast, grid_cast]
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_sum, dR, readout]

end CriticalCounting.Ising.Spine.Physical.Rational
