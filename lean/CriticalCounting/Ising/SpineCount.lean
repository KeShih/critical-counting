import CriticalCounting.Ising.SpineEndpoint
import CriticalCounting.Ising.SpineOuter
import CriticalCounting.Ising.SpinePresentation
import CriticalCounting.Ising.PortEvents.GraphFirst
import Mathlib.Data.List.FinRange

/-!
# Finite array algorithm for critical Ising counting

The input consists of finite endpoint, port and rational weight tables.
The algorithm never receives a SimpleGraph, an orientation from Quot.out,
a bound on any sampled quantity, or a sequence of coefficient values.
The unordered-edge presentation is used only in the correctness theorem.

Integration notes (review 2026-12-13, adversarial referee: accept with caveats). `count_correct` is the end-to-end accuracy theorem of this formalized variant of the §1 algorithm: `component_bound` gives OracleAccurate for every queried (U, x) and j ≥ 1, the outer theorem `algorithm_error_le_eps` is applied at the computable depth (not truncOrder) on H.expand, with coeffTail_expand, Presents.ratio/value/bound. This closes items (i)–(iii) of SpineEvaluation's notes. The coefficient routine is the Ising spine route (simplified Bernoulli batch counter), not the paper's Tape 2 verbatim. The computed code never sums over V → Bool, even subgraphs or all walks; it is polynomial for fixed Δ only by informal inspection, with astronomical constants (Δ = 3: ρ ≈ 3·10⁻¹⁰, depth ≥ 80 even for v = 2). No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-count (sha256 d45133a6...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open WeightedMultigraph Proposal PortEvents.RationalPort.FiniteGraph

def enumeration (v Δ : ℕ) : List (Fin v × Fin Δ) :=
  List.ofFn (finProdFinEquiv : Fin v × Fin Δ ≃ Fin (v*Δ)).symm

theorem enumeration_nd (v Δ : ℕ) : (enumeration v Δ).Nodup :=
  List.nodup_ofFn.mpr (Equiv.injective _)

theorem enumeration_full (v Δ : ℕ) (p : Fin v × Fin Δ) : p ∈ enumeration v Δ :=
  List.mem_ofFn.mpr ⟨finProdFinEquiv p,Equiv.symm_apply_apply _ _⟩

variable {v b Δ : ℕ}
  (l r : Fin b → Fin v) (q : Fin b → ℚ) (pf ps : Fin b → Fin Δ)
  (hinj : Function.Injective ((graph l r q).endPort pf ps))
  (h3 : 3 ≤ Δ) (ε : ℚ) (hε : 0 < ε)

local notation "Port" => Fin v × Fin Δ
local notation "N" => Fintype.card (Fin v × Fin Δ)
local notation "Root" => graph l r q
local notation "T" => WeightedMultigraph.expand Root Δ pf ps
local notation "ρ" => ratioQ Δ
local notation "steps₀" => depth (Δ-1) N ε ρ
local notation "η₀" => localError steps₀ N ε ρ
local notation "dom" => enumeration v Δ

def component (η : ℚ) (he : 0 < η) (U : Finset Port) (p : Port) (j : ℕ) : ℚ :=
  oracle Root pf ps U p (order v b Δ) (by omega) hinj q (layout v b Δ) dom
    (enumeration_full v Δ) (order_injective v b Δ) h3 (j-1) η he

/-- Run the product of the local values in port order. If no ports
exist, no call at zero precision is made. -/
def count : ℚ :=
  if hn : 0 < N then
    runQ (component l r q pf ps hinj h3 η₀
      (localError_pos steps₀ hn hε (ratioQ_pos h3))) steps₀ univ dom
  else 1

variable {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
  {t : Sym2 (Fin v) → ℝ} {P : PortAssignment G Δ}
  (rep : Presents (graph l r q) pf ps t P)
  (ht : ∀ f ∈ G.edgeSet, |t f| ≤ 1 / ((Δ:ℝ)-1))

include rep ht in
theorem component_bound (α : ℚ) (ha : 0 < α) (U : Finset Port) (p : Port) (hp : p ∈ U)
    (j : ℕ) (hj : 1 ≤ j) :
    |(component l r q pf ps hinj h3 α ha U p j : ℝ) -
      PowerSeries.coeff j ((T).Bser U p)| ≤ (α:ℝ) := by
  have h := oracle_bound Root pf ps U p (order v b Δ) (by omega) hinj
    (rep.bound ht (by omega)) q (fun _ => rfl) (layout v b Δ) dom
    (enumeration_full v Δ) (order_injective v b Δ) h3 (j-1) α ha hp
  rw [Nat.sub_add_cancel hj] at h
  exact h

include rep ht in
theorem count_correct (hε1 : ε ≤ 1) :
    0 < count l r q pf ps hinj h3 ε hε ∧
    |Real.log (count l r q pf ps hinj h3 ε hε : ℝ) - Real.log (ZSimple G t)| ≤ (ε:ℝ) := by
  have hεR : (0:ℝ) < ε := Rat.cast_pos.mpr hε
  rw [← rep.value]
  unfold count
  split
  next hn =>
    have hD : 0 < Δ - 1 := by omega
    have hd : 1 ≤ dR Δ := by unfold dR; exact_mod_cast (show 1 ≤ Δ-1 by omega)
    have hd0 : 0 < dR Δ := zero_lt_one.trans_le hd
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    have hr : 0 < (ρ:ℝ) := Rat.cast_pos.mpr (ratioQ_pos h3)
    have hx : (ε:ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hε1
    have ht0 := rep.bound ht (by omega)
    have hT := coeffTail_expand Root pf ps (by omega) hinj ht0
    have hr0 : 0 ≤ 1 - 1 / dR Δ := sub_nonneg.mpr ((div_le_one hd0).mpr hd)
    have hr1 : 1 - 1 / dR Δ < 1 := sub_lt_self _ (by positivity)
    have htail := tail_le_of_le_K hd hN hεR hr (depth_ok hD hn hε (ratioQ_pos h3))
    have hη : steps₀ * (η₀:ℝ) ≤ (ε:ℝ) * (ρ:ℝ) / (4 * N) := by
      rw [localError_cast]
      exact natCast_mul_oracleTol_le steps₀ hN hεR hr
    let f := component l r q pf ps hinj h3 η₀ (localError_pos steps₀ hn hε (ratioQ_pos h3))
    have hq (a : Finset Port × Port) (ha : a ∈ queries univ dom) :
        OracleAccurate T (fun U x j => (f U x j : ℝ)) steps₀ (η₀:ℝ) a.1 a.2 ∧
        RatioLB T (ρ:ℝ) a.1 a.2 := by
      have hmem := query_live univ dom (enumeration_nd v Δ) (fun x _ => mem_univ x) a ha
      refine ⟨fun j hj _ => component_bound l r q pf ps hinj h3 rep ht η₀ _ a.1 a.2 hmem j hj, ?_⟩
      rw [ratioQ_cast]
      exact rep.ratio h3 ht a.1 a.2
    have out := algorithm_error_le_eps hT hr0 hr1 (fun U x j => (f U x j : ℝ)) steps₀
      hr hx hn htail hη dom (enumeration_nd v Δ) (enumeration_full v Δ) hq
    change 0 < runQ f steps₀ univ dom ∧
      |Real.log (runQ f steps₀ univ dom : ℝ) - Real.log (T).Z| ≤ (ε:ℝ)
    rw [← Rat.cast_pos (K := ℝ), runQ_cast]
    exact out
  next hn =>
    have ht0 : N = 0 := Nat.eq_zero_of_not_pos hn
    haveI : IsEmpty (Fin v × Fin Δ) := Fintype.card_eq_zero_iff.mp ht0
    have hz : (T).Z = 1 := by
      rw [Z_eq_ZEven_univ, ← ZPoly_one, univ_eq_empty, ZPoly_empty]
    simpa only [hz,Rat.cast_one,Real.log_one,sub_self,abs_zero,zero_lt_one,true_and]
      using hεR.le

end CriticalCounting.Ising.Spine.Plan
