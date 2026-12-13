import CriticalCounting.Ising.SpineRational
import CriticalCounting.Ising.SpinePhysicalDen
import CriticalCounting.Ising.SpinePool
import CriticalCounting.Ising.SpinePhysicalSigned
import CriticalCounting.Ising.SpineBundle

/-!
# Rational acceptance and one empirical denominator across all lengths

The endpoint and terminal are the only two non-Boolean acceptance factors.
Every path, of any length, has empirical weight with denominator dividing
(Delta-1)! times 2^B. No child probability appears in this denominator.

Integration notes (review). Scope (review 2026-12-13). This module is integer bookkeeping for the self-normalized weights of one pooled row. `amount` is the ℚ product of the (n+1)²+2 unsigned lifted gates `Lift.gates (Raw.checks … ∅ ∅ hΔ n)`: terminal, endpoint, then the N² ordered pair tests. `positions_eq` matches its slot positions to those gates, and `amount_cast` gives its exact real cast, the unsigned acceptance. Since the pair tests multiply to an indicator (`Raw.checks_exact`), the whole product is cleared by one scale F = `scale Δ B` = 2^B·(Δ−1)!, the same number as `factorDen Δ (2^B)` of `PhysicalDen.gate_clear`, uniformly in n. Per-gate clearing would give F^((n+1)²+2). `paidNat u` ∈ [0,F] is the scaled acceptance of the main slots of a word u (`paidNat_cast`, `paidNat_bound`); micro/child entries are ignored. `prob w` = w/total in ℚ, with x/0 = 0, so a zero total gives the zero vector, as for `Pool.prob`. `payDen` = max 1 total clears every entry (`prob_clear`) and is ≤ max 1 (N·M·F) for `weights` (`weights_bound`), with no lower bound on any length and no child-pool denominator. `normalized` says prob(weights u) = Pool.prob(hist u). It is a cast identity, not Σ = 1; positivity of the total is not proved here. Supplied, not constructed: the words u are arbitrary. They are not tied to `PacketQ.sampleAt`, to a `Positive.Minimizes` picker, to `Micro.physical` support or to an `Archive`. The bridge `PacketQ.probabilities p = prob (weights (Path p))` is expected to be definitional via `total_accept` but is not stated. `hist` duplicates the inline H of `PacketQ.graph_swap`, and `total`/`prob` are ℕ/ℚ copies of `Pool.mass`/`Pool.prob`. What it serves: the rational next-level pool. That is, a denominator bound for the pool entries that `SpineMicroQ` takes as hypotheses (hf, pool denominator D/poolDen), and the acceptance-weight part of the n-uniform clearing item of the rational-forms row ("needs SpineScales"). Neither is wired: no `Micro.Pool` instance, and no common denominator across the separate (j,v) pools. It does not address Packaged buffers, the rounding table (Down / pre − z ≤ 2^{-B}), or the `Pool.Hybrid` witnesses of `canonical_query`/`canonical_analytic`. Signed gates, chain kernels and readout denominators are outside its scope. 'Executable' and 'integer' are semantic: the defs are computable, but there is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-path-pay (sha256 05399713...; 14 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PathPay

open Proposal Retain Moves PortEvents Denominators WalkNorm
variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ B m n N M : ℕ}

def scale (Δ B : ℕ) : ℕ := 2^B * Nat.factorial (Δ-1)

theorem scale_pos (Δ B : ℕ) : 0 < scale Δ B :=
  Nat.mul_pos (by positivity) (Nat.factorial_pos _)

/-- The terminal and root endpoint both read the last symbol. The
remaining entries are the ordered pairs, including diagonal tests. -/
def positions (n : ℕ) : Fin ((n+1)*(n+1)+1+1) → Fin (n+1) × Fin (n+1) :=
  Fin.cons (Fin.last n, Fin.last n)
    (Fin.cons (Fin.last n, Fin.last n) finProdFinEquiv.symm)

section Graph
variable (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (s : PlaneShape)

local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Tests" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B
local notation "Word" => Fin ((n+1)*(arity s+1)) → Sym × Option ι

def amount (y : Fin (n+1) → Sym) : ℚ :=
  ∏ j, Physical.Rational.gatesQ G pf ps U x rank s B n j
    (y (positions n j).1) (y (positions n j).2)

theorem positions_eq (j : Fin ((n+1)*(n+1)+1+1)) :
    positions n j = ((Tests j).a, (Tests j).b) := by
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [positions, Lift.gates, Fin.cons_zero, Fin.cons_zero]
    rfl
  · rw [positions, Lift.gates, Fin.cons_succ, Fin.cons_succ]
    refine Fin.cases ?_ (fun e => ?_) t
    · rw [Raw.checks, Fin.cons_zero, Fin.cons_zero]
      rfl
    · rw [Raw.checks, Fin.cons_succ, Fin.cons_succ]
      rfl

theorem amount_cast (y : Fin (n+1) → Sym) :
    (amount G pf ps U x rank s y : ℝ) = prodFactors (fun j => (Tests j).toFactor) y := by
  rw [amount, Rat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Physical.Rational.gatesQ_cast G pf ps U x rank hΔ s B n,
    positions_eq (B := B) G pf ps U x rank hΔ s]
  rfl


include hΔ in
theorem amount_clear (y : Fin (n+1) → Sym) :
    Clears (scale Δ B) (amount G pf ps U x rank s y : ℝ) := by
  have hl (d : Option (XDart V E Δ)) :
      Clears (Nat.factorial (Δ-1)) (Raw.lastWeight d) := by
    cases d with
    | none => exact clears_zero _
    | some f =>
      simpa only [Raw.lastWeight, factorDen, mul_one] using (endpoint_clears (D := 1) hΔ f)
  have hy : y = Lift.zip (Lift.letters y) (Lift.marks y) := rfl
  rw [amount_cast G pf ps U x rank hΔ s, hy, Lift.gates_zip, Raw.checks_exact]
  split_ifs
  · exact PhysicalDen.mul_clear (PhysicalDen.terminal_clear _) (hl _)
  · rw [mul_zero]
    exact clears_zero _

include hΔ in
theorem amount_range (y : Fin (n+1) → Sym) :
    0 ≤ (amount G pf ps U x rank s y : ℝ) ∧ (amount G pf ps U x rank s y : ℝ) ≤ 1 := by
  rw [amount_cast G pf ps U x rank hΔ s]
  refine ⟨?_,(le_abs_self _).trans (abs_prodFactors_le _ _)⟩
  exact prod_nonneg fun j _ => Physical.gates_nonneg G pf ps U x rank hΔ s B n j y

/-- The first symbol of each main-plus-micro block. -/
def project (u : Word) : Fin (n+1) → Sym :=
  fun i => (u (finProdFinEquiv (i,0))).1

/-- One integer, without any inverse probability factors from the children. -/
def paidNat (u : Word) : ℕ :=
  (RationalPort.scaled (scale Δ B) (amount G pf ps U x rank s (project s u))).toNat

include hΔ in
theorem paidNat_cast (u : Word) :
    (paidNat G pf ps U x rank s u : ℝ) =
      prodFactors (fun j => (Tests j).toFactor) (Bundle.mains (arity s) u) * scale Δ B := by
  have hc := amount_clear G pf ps U x rank hΔ s (project s u)
  have he := RationalPort.scaled_cast hc
  have hx : (0 : ℝ) ≤ (RationalPort.scaled (scale Δ B)
      (amount G pf ps U x rank s (project s u)) : ℝ) := by
    rw [he]
    exact mul_nonneg (amount_range G pf ps U x rank hΔ s _).1 (Nat.cast_nonneg _)
  have ha : (0 : ℤ) ≤ RationalPort.scaled (scale Δ B)
      (amount G pf ps U x rank s (project s u)) := by exact_mod_cast hx
  rw [paidNat, ← Int.cast_natCast, Int.toNat_of_nonneg ha, he,
    amount_cast G pf ps U x rank hΔ s]
  rfl

include hΔ in
theorem paidNat_bound (u : Word) :
    paidNat G pf ps U x rank s u ≤ scale Δ B := by
  have ha : (paidNat G pf ps U x rank s u : ℝ) ≤ (scale Δ B : ℝ) := by
    rw [paidNat_cast G pf ps U x rank hΔ s]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((le_abs_self _).trans (abs_prodFactors_le _ _))
  exact_mod_cast ha

end Graph

section Empirical

variable (w : Fin N → Fin M → ℕ)

def total : ℕ := ∑ l, ∑ i, w l i

/-- A zero row is the zero subprobability vector; there is no
choice of a fictitious positive ID in that case. -/
def prob (a : Fin N × Fin M) : ℚ := (w a.1 a.2 : ℚ) / (total w : ℚ)

def payDen := max 1 (total w)

theorem total_cast {D : ℕ} {H : Pool.Lists N M}
    (hw : ∀ l i, (w l i : ℝ) = H l i * D) :
    (total w : ℝ) = Pool.mass H * D := by
  simp only [total, Nat.cast_sum, hw, Pool.mass, sum_mul]

theorem prob_cast {D : ℕ} {H : Pool.Lists N M} (hd : 0 < D)
    (hw : ∀ l i, (w l i : ℝ) = H l i * D) (a : Fin N × Fin M) :
    (prob w a : ℝ) = Pool.prob H a.1 a.2 := by
  rw [prob, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hw, total_cast w hw,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne'), Pool.prob]

theorem payDen_pos : 0 < payDen w :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem payDen_bound {D : ℕ} (hw : ∀ l i, w l i ≤ D) :
    payDen w ≤ max 1 (N*M*D) := by
  apply max_le_max le_rfl
  calc
    total w ≤ ∑ _ : Fin N, ∑ _ : Fin M, D :=
      sum_le_sum fun l _ => sum_le_sum fun i _ => hw l i
    _ = N*M*D := by simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem prob_clear (a : Fin N × Fin M) : Clears (payDen w) (prob w a : ℝ) := by
  rw [prob, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  by_cases hz : total w = 0
  · rw [hz, Nat.cast_zero, div_zero]
    exact clears_zero _
  · have hp : 0 < total w := Nat.pos_of_ne_zero hz
    rw [payDen, max_eq_right hp]
    exact clears_frac _ hp (dvd_refl _)

end Empirical

section Rows

variable (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (s : PlaneShape)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
def weights (u : (l : Fin N) → Fin M →
    Fin ((l.val+1)*(arity s+1)) → Letter × Option ι) (l : Fin N) (i : Fin M) : ℕ :=
  paidNat G pf ps U x rank s (u l i)

noncomputable def hist (u : (l : Fin N) → Fin M →
    Fin ((l.val+1)*(arity s+1)) → Letter × Option ι) : Pool.Lists N M :=
  fun l i => prodFactors (fun j => (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ l.val)
    (arity s) B j).toFactor) (Bundle.mains (arity s) (u l i))

theorem normalized (u : (l : Fin N) → Fin M →
    Fin ((l.val+1)*(arity s+1)) → Letter × Option ι) (a : Fin N × Fin M) :
    (prob (weights G pf ps U x rank s u) a : ℝ) =
      Pool.prob (hist G pf ps U x rank hΔ s u) a.1 a.2 := by
  exact prob_cast _ (scale_pos Δ B)
    (fun l i => paidNat_cast G pf ps U x rank hΔ s (u l i)) a

include hΔ in
theorem weights_bound (u : (l : Fin N) → Fin M →
    Fin ((l.val+1)*(arity s+1)) → Letter × Option ι) :
    payDen (weights G pf ps U x rank s u) ≤ max 1 (N*M*scale Δ B) :=
  payDen_bound _ fun l i => paidNat_bound G pf ps U x rank hΔ s (u l i)

end Rows
end CriticalCounting.Ising.Spine.PathPay
