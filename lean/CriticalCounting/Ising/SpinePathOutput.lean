import CriticalCounting.Ising.SpineProgram

/-!
# Bit-level certificates for every visited empirical catalogue

The path supplier is arbitrary. Integer prices have a fixed ceiling
and every returned packet has a common sign denominator, even when
the probability of that ID is zero. A single normalization therefore
suffices for the signed root estimate; no cancellation hypothesis,
active parent or lower bound on its mass is needed here.

Integration notes (review). Scope (review 2026-12-13). This module gives representation-size bounds for SpineProgram's program, for every path supplier draw. At every Visit-reachable row and port: empirical weights are ≤ PathPay.scale Δ B = 2^B(Δ−1)! (program_weights_cap); every stored packet, blank and rejected rows included, satisfies Fits (signScale q (s.nodes+1)) (s.nodes+1) at the visited shape's own size (program_packet_fits; the root-size lattice follows by divisibility via visit_depth but is not stated); the children's shared pool denominator PathPay.shared (weights (kids r τ s)) is ≤ max(1,NP·M·scale)^(arity s·NP) (children_scale_cap), which bounds the pool factor of SpinePoolMachine's Common (not composed). visited_price and solve_price give an explicit, unreduced representation solve dom r p = num/den with 0 < den ≤ max(1,NP·M·2^B(Δ−1)!)·(∏_e den(q e))^(r.nodes+1) and |num| ≤ den, valid for zero-mass rows, with q free (hq is not needed). |solve| ≤ 1 and |num| ≤ den are immediate from the subprobability readout and |sign| ≤ 1; the informative part is the denominator bound. Not consumed anywhere: stored_query, canonical_query, Plan.root and SpineSchedule (charges, scalar_budget) take real est or pure parameter arithmetic and have no representation premise. SpineSolver.coefficient, the only consumer of solve, is not given a denominator bound, which would also need the denominators of c and w. Not proved: any bound on evaluating draw, on raw (untidied) packets or the gate products inside paidNat, or on the recursion; any accuracy of solve (see SpineInstalled/SpineSolver, conditional on Chosen and hψ). The header's 'bit-level certificates' and the packet README's 'actual representation' mean magnitude bounds on an unreduced fraction. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-path-output (sha256 182f5dcf...; 13 #print lines removed); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Plan

open Retain Bundle Route Device AncestorMask Siblings Proposal PortEvents
open WeightedMultigraph Denominators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {N M D k : ℕ}

theorem contribution_clear {p : PacketQ.Data V} (hp : PacketQ.Fits D k p) :
    Clears D (contribution p : ℝ) := by
  unfold contribution PacketQ.bitQ
  split_ifs
  · rw [one_mul]
    exact PacketQ.fits_clear hp
  · rw [zero_mul,Rat.cast_zero]
    exact clears_zero _

theorem contribution_bound {p : PacketQ.Data V} (hp : PacketQ.Fits D k p) :
    |(contribution p : ℝ)| ≤ 1 := by
  unfold contribution PacketQ.bitQ
  split_ifs
  · rw [one_mul]
    exact_mod_cast hp.2.2.1
  · rw [zero_mul,Rat.cast_zero,abs_zero]
    exact zero_le_one

variable (R : Buffer V N M) (x : V)
  (hfit : ∀ i, PacketQ.Fits D k (packetAt R x i))

include hfit in
theorem read_clear : Clears (PathPay.payDen (weight R x)*D) (read R x : ℝ) := by
  unfold read
  rw [Rat.cast_sum]
  refine clears_sum _ fun i => ?_
  rw [Rat.cast_mul]
  exact PacketQ.clear_mul (PathPay.prob_clear (weight R x) i) (contribution_clear (hfit i))

include hfit in
theorem read_bound : |(read R x : ℝ)| ≤ 1 := by
  unfold read
  rw [Rat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun i _ => ?_).trans (PathPay.prob_sum_le (weight R x))
  rw [Rat.cast_mul, abs_mul, abs_of_nonneg (PathPay.prob_nn (weight R x) i)]
  exact mul_le_of_le_one_right (PathPay.prob_nn _ _) (contribution_bound (hfit i))

def priceDen (D : ℕ) := PathPay.payDen (weight R x)*D

def priceNum (D : ℕ) := RationalPort.scaled (priceDen R x D) (read R x)

include hfit in
theorem price_eq :
    read R x * (priceDen R x D : ℚ) = (priceNum R x D : ℚ) :=
  PacketQ.scaled_eq (read_clear R x hfit)

include hfit in
theorem price_bound : |priceNum R x D| ≤ (priceDen R x D : ℤ) := by
  have hx : |(priceNum R x D : ℝ)| ≤ (priceDen R x D : ℝ) := by
    have he : (priceNum R x D : ℝ) = (read R x : ℝ) * (priceDen R x D : ℝ) :=
      RationalPort.scaled_cast (read_clear R x hfit)
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (read_bound R x hfit)
  exact_mod_cast hx

section Graph

variable {Δ B : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (q : E → ℚ) (b : PlaneShape → (V × Fin Δ) → ℚ)
  (draw : Draw V E Δ B M)
  {r s : PlaneShape} {τ : Address}

local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Here" => sheet G pf ps U rank q b draw
local notation "Kids" => kids G pf ps U rank q b draw
local notation "Scale" => PathPay.scale Δ B
local notation "Magnitude" => max 1 (NP*M*Scale)

theorem program_weights_cap (hΔ : 2 ≤ Δ) (h : Visit r τ s) (v : Port) (l : Fin NP) (i : Fin M) :
    weight (Here r τ) v l i ≤ Scale := by
  rw [step G pf ps U rank q b draw h]
  by_cases hv : b s v = 0
  · simp only [weight, program, if_pos hv, blank]
    exact Nat.zero_le _
  · simp only [weight, program, if_neg hv]
    exact PathPay.paidNat_bound G pf ps U v rank hΔ s _

theorem program_packet_fits (h : Visit r τ s) (v : Port) (i : Fin NP × Fin M) :
    PacketQ.Fits (PacketQ.signScale q (s.nodes+1)) (s.nodes+1) (packetAt (Here r τ) v i) := by
  rw [step G pf ps U rank q b draw h]
  by_cases hv : b s v = 0
  · simp only [packetAt,program,if_pos hv,blank]
    exact PacketQ.fits_zero _ _
  · simp only [packetAt,program,if_neg hv,PacketQ.readPackets]
    exact PacketQ.fits_tidy _ _ _

theorem children_scale_cap (hΔ : 2 ≤ Δ) (h : Visit r τ s) :
    PathPay.shared (weights (Kids r τ s)) ≤ Magnitude^(arity s*NP) := by
  refine PathPay.shared_bound _ fun j v l i => ?_
  exact program_weights_cap G pf ps U rank q b draw hΔ (h.child j) v l i

theorem visited_price (hΔ : 2 ≤ Δ) (h : Visit r τ s) (v : Port) :
    let d := PacketQ.signScale q (s.nodes+1)
    let den := priceDen (Here r τ) v d
    let num := priceNum (Here r τ) v d
    0 < den ∧ den ≤ Magnitude*d ∧ |num| ≤ (den : ℤ) ∧
    read (Here r τ) v * (den : ℚ) = (num : ℚ) := by
  have hx := program_packet_fits G pf ps U rank q b draw h v
  refine ⟨Nat.mul_pos (PathPay.payDen_pos _) (PacketQ.scale_pos _ _),
    Nat.mul_le_mul_right _ (PathPay.payDen_bound _ ?_), price_bound _ _ hx, price_eq _ _ hx⟩
  exact program_weights_cap G pf ps U rank q b draw hΔ h v

theorem solve_price (hΔ : 2 ≤ Δ) (dom : List Port) (cover : ∀ v, v ∈ dom)
    (r : PlaneShape) (p : Port) :
    let d := PacketQ.signScale q (r.nodes+1)
    let den := priceDen (Here r []) p d
    let num := priceNum (Here r []) p d
    0 < den ∧ den ≤ Magnitude*d ∧ |num| ≤ (den : ℤ) ∧
    solve G pf ps U rank q b draw dom r p = (num : ℚ) / den := by
  obtain ⟨hpos,hcap,hn,he⟩ :=
    visited_price G pf ps U rank q b draw hΔ (Visit.start (r := r)) p
  refine ⟨hpos,hcap,hn,?_⟩
  rw [solve_eq G pf ps U rank q b draw dom cover]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne')).mpr he

end Graph
end CriticalCounting.Ising.Spine.Plan
