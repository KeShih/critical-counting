import CriticalCounting.Ising.PortEvents.Denominators
import CriticalCounting.Integration.GreedyInt

/-!
# Rational local port tables

The kill symbol and the no-parent symbol have distinct types.
Weights use hNum only. All tests are local predicates on finite
objects; no real equality or ordering is needed to execute them.

Integration notes (review). Scope. liveQ, rowQ, lastQ, signQ, gateQ, checkQ and factorQ are computable ℚ-valued tables on the original alphabet Option (XDart V E Δ). The kill symbol (some none) is separate from the no-parent symbol (none). Gate tests are decided by the local Decidable instances for Present, Link, Step, CyclePair and Test with empty blocks. The *_cast lemmas state exact equality with the real objects: Raw.live/row (the kernel of FiniteTape.tape), lastWeight, signed, checks and signedChecks with blockV = blockE = ∅, the case used by PolymerSums.plan_first. signQ needs an exact rational edge vector q with (q e : ℝ) = H.t e, so it applies to rational inputs, as in Theorem 1. scaled D x = (x·D).num is correct only under Clears D x (scaled_cast). It parallels TapeInt.numer. Row clearing at kernelDen Δ follows from Denominators.row_clears via rowQ_cast. edge_scale gives Clears (TapeInt.den q) (t_e), and with TapeInt.den_pos this makes factorDen Δ (den q) a valid positive B for IntegerFirst.arrays. What remains. The tables are not transported to the Fin-coded alphabet of FiniteTape.atom, whose code is noncomputable. No theorem packs them into an Input/Local for the length atoms, so IntegerFirst.first_error is not yet instantiated with these tables. No bit or time bound is proved here: TapeInt.den_le bounds only the magnitude of den q. Nothing is said about k ≥ 2, child batches, counters or retained masses.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-integer-first (RationalClean.lean, sha256 95e2f07d..., installed as RationalPort); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Ising.PortEvents.RationalPort
open CriticalCounting.Ising.Proposal
open CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.PortEvents.Raw
open CriticalCounting.Ising.PortEvents.Denominators
open CriticalCounting.Ising.PortEvents.FiniteTape
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration

/-- Numerator after clearing at an a priori scale. -/
def scaled (D : ℕ) (x : ℚ) : ℤ := (x * D).num

theorem scaled_cast {D : ℕ} {x : ℚ} (h : Denominators.Clears D (x : ℝ)) :
    (scaled D x : ℝ) = (x : ℝ) * D := by
  obtain ⟨a,ha⟩ := h
  have he : x * D = (a : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, ha]
  rw [scaled, he, Rat.num_intCast, ha]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
   {Δ n : ℕ} (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
   (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
   (hΔ : 2 ≤ Δ)

local notation "Dart" => XDart V E Δ
local notation "Sym" => Option (XDart V E Δ)
local notation "X" => H.expand Δ pf ps

local instance presentDec (f : Dart) : Decidable (Present H pf ps U f) := by
  unfold Present
  infer_instance

local instance linkDec (f g : Dart) : Decidable (Link H pf ps f g) := by
  unfold Link
  infer_instance

local instance stepDec (f g : Dart) : Decidable (Step H pf ps U f g) := by
  unfold Step
  infer_instance

/-- Killed letter or previous live dart at a nonroot, none at a root. -/
def liveQ : Option Sym → Dart → ℚ
  | none, f =>
      if dartTail X f = x ∧ Present H pf ps U f then
        (num f : ℚ) / (Δ-1 : ℕ) / 3
      else 0
  | some none, _ => 0
  | some (some e), f =>
      if Step H pf ps U e f then (num f : ℚ) / hNum e else 0

include hΔ in
theorem liveQ_cast (p : Option Sym) (f : Dart) :
    (liveQ H pf ps U x p f : ℝ) = live H pf ps U x p f := by
  rcases p with _ | (_ | e)
  · rw [liveQ, live, rootLaw]
    split_ifs
    · rw [wh_eq_frac hΔ]
      simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, dR]
    · simp
  · simp [liveQ, live]
  · rw [liveQ, live, proposal]
    split_ifs
    · rw [wh_eq_frac hΔ, h_eq hΔ, div_div_div_cancel_right₀ (dR_pos hΔ).ne']
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    · simp

def rowQ (p : Option Sym) : Sym → ℚ
  | some f => liveQ H pf ps U x p f
  | none => 1 - ∑ f, liveQ H pf ps U x p f

include hΔ in
theorem rowQ_cast (p : Option Sym) (a : Sym) :
    (rowQ H pf ps U x p a : ℝ) = row H pf ps U x p a := by
  cases a with
  | some f => exact liveQ_cast H pf ps U x hΔ p f
  | none =>
    rw [rowQ, row, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    exact congrArg (fun z : ℝ => 1-z)
      (sum_congr rfl (fun f _ => liveQ_cast H pf ps U x hΔ p f))

def lastQ : Sym → ℚ
  | some f => 1 / (hNum f : ℚ)
  | none => 0

include hΔ in
theorem lastQ_cast (a : Sym) : (lastQ a : ℝ) = lastWeight a := by
  cases a with
  | none => simp [lastQ, lastWeight]
  | some f =>
    rw [lastQ, lastWeight, endpoint, h_eq hΔ]
    have h := (dR_pos hΔ).ne'
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have he : dR Δ * ((hNum f : ℝ) / dR Δ) = hNum f := by field_simp
    rw [he]

def signQ (q : E → ℚ) : Sym → ℚ
  | none => 0
  | some (.inl _, _) => 1
  | some (.inr e, _) => ((Δ-1 : ℕ) : ℚ) * q e

theorem signQ_cast (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = H.t e) (a : Sym) :
    (signQ q a : ℝ) = signed H pf ps a := by
  rcases a with _ | ⟨p | e,b⟩
  · simp [signQ, signed]
  · change ((1 : ℚ) : ℝ) = (1 : ℝ) / 1
    simp
  · change (((((Δ-1 : ℕ) : ℚ) * q e) : ℚ) : ℝ) = H.t e / (1 / dR Δ)
    rw [Rat.cast_mul, Rat.cast_natCast, hq, one_div, div_inv_eq_mul, mul_comm]

local instance pairDec (i j : Fin (n+1)) (f g : Dart) :
    Decidable (CyclePair H pf ps U x rank i j f g) :=
  decidable_of_iff
    (Present H pf ps U f ∧
      (i = Fin.last n → dartHead X f = x) ∧
      (i.val + 1 = j.val → Link H pf ps f g) ∧
      (dartHead X f = dartHead X g → i = j) ∧
      (i = 0 → j = Fin.last n → Link H pf ps g f) ∧
      (i = 0 → j = Fin.last n → rank f < rank (rev g)))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      fun h => ⟨h.present,h.returns,h.next,h.simple,h.closes,h.forward⟩⟩

local instance testDec (i j : Fin (n+1)) (f g : Dart) :
    Decidable (Test H pf ps U x rank ∅ ∅ i j f g) := by
  unfold Test Clear
  infer_instance

def gateQ (i j : Fin (n+1)) : Sym → Sym → ℚ
  | some f, some g => if Test H pf ps U x rank ∅ ∅ i j f g then 1 else 0
  | _, _ => 0

theorem gateQ_cast (i j : Fin (n+1)) (a b : Sym) :
    (gateQ H pf ps U x rank i j a b : ℝ) =
      (pairAt (fun _ (z : Sym) => z) (Test H pf ps U x rank ∅ ∅) i j).φ a b := by
  cases a <;> cases b <;> simp [gateQ, pairAt, Seen]
  split_ifs <;> simp

def checkQ (n : ℕ) : Fin ((n+1)*(n+1)+1) → Sym → Sym → ℚ :=
  Fin.cons (fun a _ => lastQ a) fun k =>
    let p : Fin (n+1) × Fin (n+1) := finProdFinEquiv.symm k
    gateQ H pf ps U x rank p.1 p.2

theorem checkQ_cast (n : ℕ) (k : Fin ((n+1)*(n+1)+1)) (a b : Sym) :
    (checkQ H pf ps U x rank n k a b : ℝ) =
      (checks H pf ps U x rank ∅ ∅ hΔ n k).φ a b := by
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [checkQ, checks, Fin.cons_zero, Fin.cons_zero]
    exact lastQ_cast hΔ a
  · rw [checkQ, checks, Fin.cons_succ, Fin.cons_succ]
    exact gateQ_cast H pf ps U x rank _ _ a b

def factorQ (q : E → ℚ) (n : ℕ) :
    Fin ((n+1)*(n+1)+1+(n+1)) → Sym → Sym → ℚ :=
  Fin.append (checkQ H pf ps U x rank n) (fun _ a _ => signQ q a)

variable (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

theorem factorQ_cast (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = H.t e)
    (n : ℕ) (k : Fin ((n+1)*(n+1)+1+(n+1))) (a b : Sym) :
    (factorQ H pf ps U x rank q n k a b : ℝ) =
      (signedChecks H pf ps U x rank ∅ ∅ hΔ ht n k).φ a b := by
  unfold signedChecks factorQ
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Fin.append_left]
    exact checkQ_cast H pf ps U x rank hΔ n j a b
  · rw [Fin.append_right, Fin.append_right]
    exact signQ_cast H pf ps q hq a

/-- The external denominator is a product, never an enumeration over
assignments. Its magnitude bits are controlled by TapeInt.den_le. -/
theorem edge_scale (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = H.t e) (e : E) :
    Denominators.Clears (CriticalCounting.Integration.TapeInt.den q) (H.t e) := by
  exact ⟨TapeInt.numer (TapeInt.den q) (q e), by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (TapeInt.cast_numer q e)
    simpa only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_mul, hq] using h.symm⟩

end CriticalCounting.Ising.PortEvents.RationalPort
