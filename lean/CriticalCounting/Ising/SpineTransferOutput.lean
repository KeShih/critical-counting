import CriticalCounting.Ising.SpineRowOracle
import CriticalCounting.Ising.SpineTransferIntegral
import CriticalCounting.Ising.SpineBinaryGram

/-!
# Integer binary atoms for strict-parent scalar transfer

The numerator is evaluated on the same physical row as the denominator.
It appends one unary test per location; the entry avoidance multiplies
the output. Every estimate is a time-ordered finite sum of rational
readouts from the existing integer tape procedure. No previous answer
or Gram matrix is an input.

Integration notes (review). Scope (review 2026-12-13). For the graph parent stage `Stack.parent` at shape s, entry x, child ordinal j, obstacle D and rational f with values in [0,1]: `atom n` packages numerator_n of SpineTransferIntegral as a weight-1 TapeBridge.Atom on the same transported line tree as `mixAtom n`, with gate factors followed by the n+1 unary testQ factors. `input n` is a concrete integer Input at scales startScale s b (childDen b s) and factorDen Δ (2^B)·TapeInt.den f. It shares mixInput's kernel and clears the test column by den f > 0. `atom_value` gives avoid({x},D)·val = numerator_n. `estimateAt` and `pair` are ℚ-valued definitions, not existentials. `pair_error` bounds each pooled component separately: |pair.1 − Σ_{n<NP} numerator_n| ≤ NP²/√m and |pair.2 − Σ_{n<NP} rowIntegral_n| ≤ NP²/√m. These are exactly the numerator and denominator of `ratio`, which applies when z s x ≠ 0. Closed: SpineTransferIntegral open item (b)'s 'no Atom packaging of numerator_n, no atom_err analogue'; the Clears composition of testQ_clear at a positive scale; and an unsigned numerator atom (SpineRowOracle item (iv) remains for J_n, signed atoms and the ratio). Not closed. (a) No ratio-error lemma (|N/Q − N′/Q′| ≤ 2δ/Q needs |N| ≤ Q, unstated here), no positive floor on Σ rowIntegral or on pair.2, and no handling of small or zero denominators. (b) No explicit budget m (no analogue of rowBudget/row_precision), and no identification of pair.2 with Σ sampled. (c) Stated for a global real table z (hb at every shape, hv assumed), not for ChildData. There is no table-agreement lemma for numerator_n. Under z = liftLook s w, z s x = 0, so `ratio` gives way to `dropped`. Composing with directRows/sampled_supported needs a z that agrees on tops and has a nonzero current-row entry at (s,x). (d) Rounding of T_D f for iteration, composition with push_avoid/exactAvoid, the link to SpineBuilder.Oracle/ψ, the signed channel, Pool.Hybrid, postorder and shape recursion all remain open. The scale den f is a product, not an lcm. 'Compiled', 'strict' and generated-C remarks describe the shape of the definitions only; the project has no cost model, and the helper's C/#eval receipts are not part of the release. 'Time-ordered' in the header has no formal content. The continuation f and the stored lookups b (including b s x through hb, which ratio needs nonzero) are inputs. Review findings (major, scope): (1) the two pooled components are approximated separately; there is no ratio statement, no floor on Σ rowIntegral, no budget m and no lemma 0 ≤ ΣNum ≤ ΣQ, so no computed approximation of Post.transfer follows yet. (2) `pair` is stated at the global-table `rows` level; with z = liftLook s w one has z s x = 0, so `ratio` does not apply (the true transfer is 0 by `dropped`) while `pair` is nonzero; a table-agreement lemma for numerator_n with a nonzero current-row entry is needed to compose with `sampled_supported`.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-transfer-output (sha256 6147bd81...); rechecked here.
-/

open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Transfer
open AncestorMask WeightedMultigraph Retain Station Siblings Stack
open Post Proposal PortEvents PathMarks Physical.Rational TapeBridge

theorem append_transport {σ τ : Type} {N K L : ℕ} (e : σ ≃ τ)
    (f : Fin K → PairFactor N σ) (g : Fin L → PairFactor N σ) :
    Fin.append (fun k => FiniteTape.transportPair e (f k))
      (fun k => FiniteTape.transportPair e (g k)) =
    (fun k => FiniteTape.transportPair e (Fin.append f g k)) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro k <;> simp

theorem scaled_column {X : Type} [Fintype X] (f : X → ℚ) (v : X) :
    Clears (TapeInt.den f) (f v : ℝ) := by
  refine ⟨TapeInt.numer (TapeInt.den f) (f v), ?_⟩
  have h := congrArg (fun y : ℚ => (y : ℝ)) (TapeInt.cast_numer f v)
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
  exact h.symm

theorem pool_error {N M : ℕ} (w : Fin N → ℚ) (z : Fin N → ℝ)
    (hw : ∀ i, |(w i : ℝ) - z i| ≤ ((i.val+1 : ℕ) : ℝ) / Real.sqrt (M:ℝ)) :
    |((∑ i, w i : ℚ) : ℝ) - ∑ i, z i| ≤ (N:ℝ)^2 / Real.sqrt (M:ℝ) := by
  rw [Rat.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, (N:ℝ) / Real.sqrt (M:ℝ) := by
      refine sum_le_sum fun i _ => (hw i).trans ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (show i.val+1 ≤ N from i.isLt))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      pow_two]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ)
  (b : PlaneShape → (V × Fin Δ) → ℚ) (z : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = z a v)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (j : Fin (arity s)) (D : Finset (V × Fin Δ)) (f : V × Fin Δ → ℚ)
  (hf : ∀ v, (f v : ℝ) ∈ Set.Icc (0:ℝ) 1)

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "χ" => labelled e (arity s) B
local notation "base" => mixAtom G pf ps U x rank hΔ hinj s B b z hb S hv e
local notation "tail" => unary G pf ps x s B
local notation "A₀" => startScale s b (childDen b s)
local notation "F₀" => Denominators.factorDen Δ (2^B)
local notation "data₀" => mixInput G pf ps U x rank hΔ hinj s B b z hb S hv (child_clears b z hb s) e

def atom (n : ℕ) : Atom :=
  TapeBridge.Atom.mk (n+1) (Physical.size V E Δ (arity s) B - 1)
    (((n+1)*(n+1)+1+1)+(n+1)) 1 (base n).tree
    (Fin.append (base n).fs (fun i => FiniteTape.transportPair χ (tail n j D f hf i)))

local notation "obj" => atom G pf ps U x rank hΔ hinj s B b z hb S hv e j D f hf

def separate (n : ℕ) :
    DP.Input (base n).tree (fun i => FiniteTape.transportPair χ (tail n j D f hf i))
      A₀ (TapeInt.den f) where
  kern := (data₀ n).kern
  pair i v _ := RationalPort.scaled (TapeInt.den f)
    (testQ G pf ps x s B n j D f i ((χ).symm v))
  hk := (data₀ n).hk
  hp i v _ := RationalPort.scaled_cast
    (testQ_clear G pf ps x s B n j D f (scaled_column f) i ((χ).symm v))

def input (n : ℕ) : IntegerTape.Local (obj n) A₀ (F₀ * TapeInt.den f) :=
  Positive.BinaryGram.merged (base n).tree (data₀ n)
    (separate G pf ps U x rank hΔ hinj s B b z hb S hv e j D f hf n)

local notation "Num" => numerator G pf ps U x rank hΔ hinj s B z S hv
local notation "dat" => input G pf ps U x rank hΔ hinj s B b z hb S hv e j D f hf

theorem atom_value (n : ℕ) :
    avoid {x} D * (obj n).val = Num n j D f hf := by
  unfold Atom.val atom mixAtom
  simp only [one_mul, append_transport, FiniteTape.transport_integral, mixTree_eq,
    mixGate_eq, numerator]

theorem atom_children (n : ℕ) (i : Fin (n+1)) :
    ((obj n).tree.children i).card ≤ 1 := mixAtom_children G pf ps U x rank hΔ hinj s B b z hb S hv e n i

theorem atom_front (n k : ℕ) :
    ((obj n).tree.front k).card ≤ 1 := mixAtom_front G pf ps U x rank hΔ hinj s B b z hb S hv e n k

def estimateAt (n m : ℕ) [NeZero m] : ℚ :=
  avoidQ {x} D * IntegerTape.value (obj n) (dat n) m

local notation "est" => estimateAt G pf ps U x rank hΔ hinj s B b z hb S hv e j D f hf

theorem estimateAt_error (n m : ℕ) [NeZero m] :
    |(est n m : ℝ) - Num n j D f hf| ≤ ((n+1:ℕ) : ℝ) / Real.sqrt (m:ℝ) := by
  have h := IntegerTape.weighted_error (obj n) (dat n)
    (startScale_pos s b z hb S hv (child_clears b z hb s) (childDen_pos b s))
    (Nat.mul_pos (Denominators.factorDen_pos Δ (by positivity : 0 < (2:ℕ)^B))
      (TapeInt.den_pos f)) m
  change |(1:ℝ) * (IntegerTape.value (obj n) (dat n) m : ℝ) - (obj n).val| ≤
    |(1:ℝ)| * ((n+1:ℕ) : ℝ) / Real.sqrt (m:ℝ) at h
  rw [one_mul, abs_one, one_mul] at h
  rw [estimateAt, Rat.cast_mul, avoidQ_cast, ← atom_value G pf ps U x rank hΔ hinj s B b z hb S hv e,
    ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_avoid_le _ _)).trans h

local notation "row" => Physical.Rational.rows G pf ps U x rank hΔ hinj s B b z hb S hv e
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z

/-- Two pooled sums, no real division or division by an individual length. -/
def pair (m : ℕ) [NeZero m] : ℚ × ℚ :=
  (∑ i : Fin NP, est i.val m, ∑ i : Fin NP, row m i)

local notation "out" => pair G pf ps U x rank hΔ hinj s B b z hb S hv e j D f hf

theorem pair_error (m : ℕ) [NeZero m] :
    |((out m).1 : ℝ) - ∑ i : Fin NP, Num i.val j D f hf| ≤
      (NP:ℝ)^2 / Real.sqrt (m:ℝ) ∧
    |((out m).2 : ℝ) - ∑ i : Fin NP, Q i.val| ≤
      (NP:ℝ)^2 / Real.sqrt (m:ℝ) := by
  exact ⟨pool_error _ _ (fun i => estimateAt_error G pf ps U x rank hΔ hinj s B b z hb S hv
      e j D f hf i.val m),
    pool_error _ _ (fun i => rowOutput_error G pf ps U x rank hΔ hinj s B b z hb S hv
      (child_clears b z hb s) e (childDen_pos b s) i.val m)⟩

end CriticalCounting.Ising.Spine.Transfer
