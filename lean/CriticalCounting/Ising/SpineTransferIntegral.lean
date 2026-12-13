import CriticalCounting.Ising.SpineTransfer
import CriticalCounting.Integration.Tapes.GramBounds

/-!
# Scalar transfer as a binary integral on the actual physical chain

Append one unary rational table per site to the ordinary acceptance
factors. The terminal site is inert. The entry avoidance is outside
the product. The true transfer of a continuation is the ratio of
two pooled integrals, not a sum of separately normalized lengths.

Integration notes (review). Scope (review 2026-12-13). For the graph parent stage Y = Stack.parent at shape s, entry x with z s x ≠ 0, child ordinal j, obstacle D, and any f : Port → ℚ with values in [0,1], `ratio` proves Σ_v Post.transfer Y j D x v·f v = (Σ_{n<NP} numerator_n)/(Σ_{n<NP} rowIntegral_n). Here numerator_n = avoid({x},D)·E_{Physical.chain n}[∏ Raw.checks gates · ∏_{i≤n} unary_i], the unary_i are diagonal PairFactors carrying the rational tests testQ, and the last test is identically 1 (`numerator_eq`, `appended`). The denominator is pooled once over lengths; individual lengths are not normalised. Indicator f gives every entry T_D(x,y), so this identifies the unsigned strict-prefix transfer of SpinePostorder exactly. `dropped` is the trivial z s x = 0 row. `transfer_apply` holds for an arbitrary Stage. Neither Post.transfer nor Stack.parent's prob/launch/prior depends on child profiles, so the identity holds whatever the profiles are (exact or pool-induced). It does require the exact parent kernel: the true Physical.chain law divided by the exact Σ rowIntegral. A compressed or representative parent kernel would need its own Stage. Closed: the integrand and integral form of Post.transfer for the graph stage (the 'unary launch tests' of the paper's exterior oracle, positive part only). Not closed: (a) composition with Post.push_avoid, i.e. exactAvoid of a pushed frame expressed through these integrals, and any link to SpineBuilder.Oracle/ψ. Oracle-error propagation, recorded as missing in SpinePostorder, remains open. (b) Iteration: ratio needs rational f, but T_D f is real, so a backward sweep needs rounding whose error is not bounded here. No Tape 3 ratio-error lemma, no Atom packaging of numerator_n, no atom_err analogue and no positive lower bound on Σ rowIntegral are given. The denominator is a binary integral only through Physical.denominator. (c) The signed channel: Raw.signed and obstacle-dependent child profiles (the paper's unary product of signed child conditional expectations) are absent. (d) The Pool.Hybrid premise of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic, Post.postorder instances, shape recursion and padding are all untouched. (e) The SpinePhysical deviations carry over: a fixed-length FiniteTape per n, a Bernoulli counter, and hv assumed. testQ_clear is vacuous for d = 0 and is not composed into a Clears bound for numerator_n. hf is needed only for PairFactor.abs_le; the real identity (Transfer.product) holds for every real f. 'Compiled' or 'executable' refers only to testQ being a computable ℚ-valued definition; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-transfer-integral (sha256 c7d06439...); rechecked here.
-/

open Finset
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Transfer
open AncestorMask WeightedMultigraph Retain Station Siblings Stack
open Post Proposal PortEvents PathMarks

variable {V E : Type} [DecidableEq V]

def avoidQ (D S : Finset V) : ℚ := if Disjoint D S then 1 else 0

theorem avoidQ_cast (D S : Finset V) : (avoidQ D S : ℝ) = avoid D S := by
  unfold avoidQ avoid
  split <;> simp

def tollQ (j : ℕ) (D : Finset V) (f : V → ℚ) (a : Site V) : ℚ :=
  if a.first + a.count ≤ j then avoidQ {a.label} D
  else if a.first ≤ j then f a.label else 1

theorem tollQ_cast (j : ℕ) (D : Finset V) (f : V → ℚ) (a : Site V) :
    (tollQ j D f a : ℝ) = toll j D (fun v => (f v : ℝ)) a := by
  unfold tollQ toll
  split_ifs <;> simp [avoidQ_cast]

theorem transfer_apply [Fintype V] {J K : Type} [Fintype K]
    (Y : Stage V J K) (j : J) (D : Finset V) (x : V) (f : V → ℝ) :
    (∑ v, Post.transfer Y j D x v * f v) =
      ∑ w, Y.prob x w * (avoid (Y.prior x w j) D * f (Y.launch x w j)) := by
  simp only [Post.transfer, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp [ite_mul, mul_assoc]

variable [Fintype V] [Fintype E] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ) (s : PlaneShape) (B : ℕ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Den" => density G pf ps U x rank hΔ hinj s B z S hv
local notation "whereAt" => locations G pf ps x s B
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z
local notation "Y" => Stack.parent G pf ps U rank hΔ hinj ht s B z S hv

variable (n : ℕ) (j : Fin (arity s)) (D : Finset (V × Fin Δ)) (f : (V × Fin Δ) → ℚ)
  (hf : ∀ v, (f v : ℝ) ∈ Set.Icc (0:ℝ) 1)

def testQ (i : Fin (n+1)) (a : Sym) : ℚ :=
  if i.val < n then tollQ j.val D f (Emit.readSite G pf ps x 0 1 s a) else 1

theorem testQ_cast (i : Fin (n+1)) (a : Sym) :
    (testQ G pf ps x s B n j D f i a : ℝ) =
      test G pf ps x s B n j D (fun v => (f v : ℝ)) i a := by
  unfold testQ test
  split <;> simp [tollQ_cast]

theorem testQ_clear {d : ℕ} (hc : ∀ v, Clears d (f v : ℝ))
    (i : Fin (n+1)) (a : Sym) :
    Clears d (testQ G pf ps x s B n j D f i a : ℝ) := by
  rw [testQ_cast]
  unfold test toll avoid
  split_ifs <;> first | exact Clears.one _ | exact Clears.zero _ | exact hc _

/-- The real value is only for the factor certificate; evaluation uses testQ. -/
def unary (i : Fin (n+1)) : PairFactor (n+1) Sym where
  a := i
  b := i
  φ v _ := (testQ G pf ps x s B n j D f i v : ℝ)
  abs_le v _ := by
    have h := test_unit G pf ps x s B n j D _ hf i v
    rw [testQ_cast, abs_of_nonneg h.1]
    exact h.2

local notation "Main" => Physical.chain G pf ps U x hΔ hinj s B z S hv n
local notation "Base" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B
local notation "Next" => unary G pf ps x s B n j D f hf

theorem appended (q : Fin (n+1) → Sym) :
    prodFactors (fun i => (Fin.append Base Next i).toFactor) q =
      prodFactors (fun i => (Base i).toFactor) q *
        ∏ i, test G pf ps x s B n j D (fun v => (f v : ℝ)) i (q i) := by
  unfold prodFactors
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, PairFactor.toFactor, unary, testQ_cast]

noncomputable def numerator : ℝ :=
  avoid {x} D * (Main).integralFactors (fun i => (Fin.append Base Next i).toFactor)

local notation "Num" => numerator G pf ps U x rank hΔ hinj s B z S hv

theorem numerator_eq :
    Num n j D f hf =
      ∑ q : Fin (n+1) → Sym, Den q *
        (avoid (whereAt q j).2 D * (f (whereAt q j).1 : ℝ)) := by
  rw [numerator, MarkovForest.integralFactors, MarkovForest.integral, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [appended]
  have he : avoid {x} D * ((Main).law q * (prodFactors (fun i => (Base i).toFactor) q *
      (∏ i, test G pf ps x s B n j D (fun v => (f v : ℝ)) i (q i)))) =
    Den q * (avoid {x} D *
      ∏ i, test G pf ps x s B n j D (fun v => (f v : ℝ)) i (q i)) := by
      unfold density
      ring
  rw [he]
  by_cases hq : Den q = 0
  · simp [hq]
  rw [product G pf ps U x rank hΔ hinj s B z S hv q hq]

/-- Pool first; no lower bound is needed for any individual length. -/
theorem ratio (hx : z s x ≠ 0) :
    (∑ v, Post.transfer Y j D x v * (f v : ℝ)) =
      (∑ i : Fin NP, Num i.val j D f hf) / (∑ i : Fin NP, Q i.val) := by
  rw [transfer_apply, Fintype.sum_sigma, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [numerator_eq, sum_div]
  refine sum_congr rfl fun q _ => ?_
  simp only [Stack.parent, if_neg hx]
  rw [div_mul_eq_mul_div]

theorem dropped (hx : z s x = 0) :
    (∑ v, Post.transfer Y j D x v * (f v : ℝ)) = 0 := by
  rw [transfer_apply]
  simp [Stack.parent, hx]

end CriticalCounting.Ising.Spine.Transfer
