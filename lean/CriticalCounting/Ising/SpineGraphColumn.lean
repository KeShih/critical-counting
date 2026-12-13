import CriticalCounting.Ising.SpineTransferOutput
import CriticalCounting.Ising.SpineStrictColumn
import Mathlib.Data.Rat.Lemmas

/-!
# Integer exterior mask on graph parent routes

The dropped decision reads the stored rational entry. On a live parent,
pool all lengths before normalizing the rational binary-atom outputs.
The reference real Stage and its Frame never need to be enumerated.

Integration notes (review). Scope (review 2026-12-13). For the graph parent stages Y s = Stack.parent … s B z S (hv s) (definitionally SpinePlan.stages, the Y of SpineInstalled), `evaluator` is a ℚ-valued StrictColumn.Row. It returns none when the stored rational b s x = 0; otherwise it returns Transfer.pair at shape s, child j, obstacle D, continuation f and sample size m. `correct` proves Good Y evaluator τ δ γ with δ = NP²/√m for every τ and m, given 0 < γ and Floor γ τ: for every step ⟨s,j⟩ ∈ τ and every port x with z s x ≠ 0, γ ≤ Σ_{n<NP} rowIntegral. The witness Q is the exact pooled Σ rowIntegral (Transfer.ratio); dead rows use Transfer.dropped. Table agreement is global: hb (b = z at every shape) and hv, as in SpineInstalled. No liftLook table occurs. `numeric … p dom τ x y` is StrictColumn.solve (x the route root, y the target; Installed's Φ τ x corresponds to numeric … τ p x). `mask` is its integer numerator: numeric·2^p = mask (mask_eq) and 0 ≤ mask ≤ 2^p (mask_size). `pointwise`: if dom ⊇ V, Floor holds, 2δ ≤ γ, 2^-p ≤ δ/γ and 3|τ|δ ≤ ζγ, then |numeric D − Route.phi Y x τ y D| ≤ ζ for every D. `oracle` adds Positive.Oracle given exactAvoid X = Route.phi Y x τ y. dyadic_den/continued_scale bound den(read p r) by 2^{p·|T|}; this bounds a number, not a cost. Closed: StrictColumn open items (a) (Good for Stack.parent) and (b) (the Oracle corollary). Also closed in substance: SpineInstalled open item (2), with ψ τ x := numeric … p dom τ p x. Still open: (1) the hψ corollary is not stated. It needs Floor from Installed's hQ (z ≠ 0 here vs 0 < z there; Down gives 0 ≤ z), a uniform ζ via visit_depth (|τ| ≤ r.nodes), and the same ζ in Installed's hs (Pool.cost L M ζ). (2) The link psi := mask with scale 2^p for SpinePacketPaths (whose hψ is exactly mask_eq) is not stated. (3) m and p are not linked to SpineSchedule or to γ = stored_floor's bound. (4) The signed channel and the congruence lemma are untouched. TransferOutput finding (2) (liftLook) is not needed on this global-z route and remains open for the sampled_supported route. 'Integer exterior mask', 'never enumerated' and 'costs at most p bits' describe definitions only. Each mask value reruns a full sweep for its D. This project has no cost model. Review finding (major): Installed's hψ for ψ τ x := numeric … p dom τ p x is not stated. Three steps are missing. (i) Floor γ τ (∀ steps in τ, z ≠ 0 → floor) must be derived from Installed's hQ (0 < z → floor); this needs 0 ≤ z, which Down supplies. (ii) hζ must hold uniformly over visited τ; this follows from visit_depth (|τ| ≤ r.nodes). (iii) The same ζ must be used in Installed's hs through Pool.cost L M ζ. The root/target convention is also reversed in notation: Installed's Φ τ x = Route.phi Y p τ x corresponds to numeric … τ p x. Installed open item (2) is closed in substance but not in Lean.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-graph-column (sha256 5a6604c6...); rechecked here.
-/

open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.Compact
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.GraphColumn
open AncestorMask WeightedMultigraph Retain Station Siblings Stack
open Post Proposal PortEvents PathMarks Physical.Rational TapeBridge
open StrictColumn

theorem dyadic_den (p m : ℕ) : (StrictColumn.decode p m).den ∣ (2^p : ℕ) := by
  have h := Int.natCast_dvd_natCast.mp
    (Rat.den_dvd ((min (2^p) m : ℕ):ℤ) (((2^p):ℕ):ℤ))
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Even using a product of all continuation denominators costs at most
p bits per key in the exponent, independently of the route depth. -/
theorem continued_scale {T : Type} [DecidableEq T] [Fintype T] (p : ℕ)
    (r : StrictColumn.Buffer T) :
    TapeInt.den (StrictColumn.read p r) ≤ (2:ℕ)^(p * Fintype.card T) := by
  rw [TapeInt.den, pow_mul]
  refine le_trans
    (b := ∏ _x : T, (2:ℕ)^p)
    (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun x _ => Nat.le_of_dvd (by positivity) (dyadic_den p (DP.findKey 0 x r)))) ?_
  exact le_of_eq (by rw [prod_const,card_univ])

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ) (B : ℕ)
  (b : PlaneShape → (V × Fin Δ) → ℚ) (z : PlaneShape → (V × Fin Δ) → ℝ)
  (hb : ∀ a v, (b a v : ℝ) = z a v)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ s v, Batch.Valid (table z s v) (S v))
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (m : ℕ) [NeZero m]

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "stage" => fun s => Stack.parent G pf ps U rank hΔ hinj ht s B z S (hv s)

def evaluator : StrictColumn.Row (V × Fin Δ) := fun i D f hf x =>
  if b i.1 x = 0 then none
  else some (Transfer.pair G pf ps U x rank hΔ hinj i.1 B b z hb S (hv i.1) e i.2 D f hf m)

local notation "O" => evaluator G pf ps U rank hΔ hinj B b z hb S hv e m

def Floor (γ : ℝ) (τ : Route.Address) : Prop :=
  ∀ i ∈ τ, ∀ x, z i.1 x ≠ 0 →
    γ ≤ ∑ n : Fin NP, rowIntegral G pf ps U x rank hΔ hinj i.1 B z n.val

theorem correct (τ : Route.Address) {γ : ℝ} (hγ : 0 < γ)
    (hflo : Floor G pf ps U rank hΔ hinj B z γ τ) :
    Good (W := fun s => World V E Δ s B) (stage) O τ ((NP:ℝ)^2 / Real.sqrt (m:ℝ)) γ := by
  intro s j hi D f hf x
  by_cases hz : b s x = 0
  · simp only [evaluator, if_pos hz]
    have hz' : z s x = 0 := by rw [← hb s x, hz, Rat.cast_zero]
    exact Transfer.dropped G pf ps U x rank hΔ hinj ht s B z S (hv s) j D f hz'
  · simp only [evaluator, if_neg hz]
    have hz' : z s x ≠ 0 := by rw [← hb s x]; exact Rat.cast_ne_zero.mpr hz
    have hQ : γ ≤ ∑ n : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z n.val :=
      hflo ⟨s,j⟩ hi x hz'
    have h0 := hγ.trans_le hQ
    have hp := Transfer.pair_error G pf ps U x rank hΔ hinj s B b z hb S (hv s) e j D f hf m
    refine ⟨_, hQ, ?_, hp.2⟩
    rw [Transfer.ratio G pf ps U x rank hΔ hinj ht s B z S (hv s) j D f hf hz',
      mul_div_cancel₀ _ h0.ne']
    exact hp.1

variable (p : ℕ) (dom : List (V × Fin Δ)) (τ : Route.Address) (x y : V × Fin Δ)

def mask (D : Finset (V × Fin Δ)) : ℤ :=
  let r := StrictColumn.run p dom O D τ (StrictColumn.seed p dom y)
  (min (2^p) (DP.findKey 0 x r) : ℕ)

def numeric (D : Finset (V × Fin Δ)) : ℚ :=
  StrictColumn.solve p dom O D τ x y

local notation "actualMask" => mask G pf ps U rank hΔ hinj B b z hb S hv e m p dom τ x y
local notation "valQ" => numeric G pf ps U rank hΔ hinj B b z hb S hv e m p dom τ x y

theorem mask_eq (D : Finset (V × Fin Δ)) :
    (valQ D : ℝ) * (((2:ℕ)^p):ℝ) = (actualMask D : ℝ) := by
  simp only [numeric, StrictColumn.solve, StrictColumn.read, StrictColumn.decode, mask,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat, Int.cast_natCast]
  exact div_mul_cancel₀ _ (by positivity : (2:ℝ)^p ≠ 0)

theorem mask_size (D : Finset (V × Fin Δ)) :
    0 ≤ actualMask D ∧ actualMask D ≤ (((2:ℕ)^p):ℤ) := by
  unfold mask
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (min_le_left _ _)⟩

variable {γ ζ : ℝ}

local notation "err" => (NP:ℝ)^2 / Real.sqrt (m:ℝ)

/-- Only live entries on this address require a lower bound, and it
is on the pooled normalizer. -/
theorem pointwise (hall : ∀ v, v ∈ dom)
    (hγ : 0 < γ) (hflo : Floor G pf ps U rank hΔ hinj B z γ τ)
    (hs : 2*err ≤ γ) (hp : 1/(2:ℝ)^p ≤ err/γ)
    (hζ : 3 * (τ.length:ℝ) * err ≤ ζ*γ) (D : Finset (V × Fin Δ)) :
    |(valQ D : ℝ) - Route.phi (W := fun s => World V E Δ s B) (stage) x τ y D| ≤ ζ :=
  solve_bound (W := fun s => World V E Δ s B) (stage) p dom hall O D x y τ (by positivity) hγ hs
    (correct G pf ps U rank hΔ hinj ht B b z hb S hv e m τ hγ hflo) hp hζ

theorem unit (D : Finset (V × Fin Δ)) :
    (valQ D : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  unit_read p (StrictColumn.run p dom O D τ (seed p dom y)) x

theorem oracle {Z : Type} [Fintype Z] (X : Positive.Exterior Z (V × Fin Δ))
    (hF : Positive.exactAvoid X =
      Route.phi (W := fun s => World V E Δ s B) (stage) x τ y) (hall : ∀ v, v ∈ dom)
    (hγ : 0 < γ) (hflo : Floor G pf ps U rank hΔ hinj B z γ τ)
    (hs : 2*err ≤ γ) (hp : 1/(2:ℝ)^p ≤ err/γ)
    (hζ : 3 * (τ.length:ℝ) * err ≤ ζ*γ) :
    Positive.Oracle X (fun D => (valQ D : ℝ)) ζ := by
  intro D
  rw [hF]
  exact pointwise G pf ps U rank hΔ hinj ht B b z hb S hv e m p dom τ x y hall hγ
    hflo hs hp hζ D

end CriticalCounting.Ising.Spine.GraphColumn
