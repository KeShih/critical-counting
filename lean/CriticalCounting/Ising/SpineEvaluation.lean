import CriticalCounting.Ising.SpineEmitter
import CriticalCounting.Ising.SpineMassCache
import CriticalCounting.Ising.SpineBudget
import CriticalCounting.Ising.SpineCertified

/-!
# One coefficient layer using cached positive tables

The order is k+1. Each actual shape builds its positive table once and
passes it as a first-order argument to the signed evaluator. The bound here exposes the numerical
inequalities. SpineEndpoint supplies their values.
This file does not assert a machine-time bound.

Integration notes (review). Scope (review 2026-12-13). `layerEval` is a computable ℚ layer sum. For each top shape r ∈ layer k it builds the SpineStored archive once (MassCache.build r) and evaluates (c⁻¹)^(k+1)·b r p·((-1)^k·solve … emitter … r p), where b = MassCache.total dom (build r) stored. `layerEval_cast` identifies it with Plan.coefficient and with Retain.query Z₀ c At p k (est := the emitted solve). `layerEval_bound` proves |layerEval − [z^{k+1}](G.expand Δ pf ps).Bser U p| ≤ η. Down (stored_down), Capped (capped_of_down), the row floor (stored_floor ∘ floor_le ∘ scale_le_one) and the per-row Pool.Hybrid for the actual solve (signed_hybrid, L = R = (k+1)·nP, r.nodes = k) are all discharged. Unlike stored_query alone, est is the program's own output, not a free function. `primal_valid` proves `valid` for Z₀ but remains a call-site argument of layerEval/layerEval_bound. `cache_cast` is total_eq pointwise. `row_hits` gives cache hits for the root row and its children (ancestors: MassCache.route_hits). Neither is used for cost. Remaining hypotheses: graph data (G, pf, ps, injective endPort, |t| ≤ 1/(Δ−1), rational q = t, injective rank, e, covering dom, p ∈ U, Δ ≥ 3); 0 < c ∈ ℚ with 2c·C_Δ ≤ 1/64; and the numerical inequalities hB, hD, hcost, hsteps, hprec. SpineBudget.settings at N = nP, X = tiltDen Δ, H = requested ε, with γ = 1/baseDen and ζ = 1/(6M), supplies all of them (SpineSettings.tiltDen_small, requested_le, capIndex_eq). That composition (SpineEndpoint.tuned_bound/oracle_bound, Dot handoff) is not in the repository; the reference to SpineEndpoint above points outside it. Closed: the SpineEmitter/SpineCertified/SpineBudget/SpineSettings item 'stored_query composition at Z₀ (Capped/valid for Z₀, floor link, layer-k instantiation, est := solve … emitter)'. The README row for SpineSolver/SpineBudget ('no coefficient error bound is stated') is stale. Still open toward the Ising theorem: (i) orc U x k := oracle at layer k−1 for every residual U and k ≥ 1, with ε := localError and the d := Δ−1, N := card V·Δ casts; (ii) a generic-K outer theorem, since the computable SpineOuter.depth is not truncOrder and portExpansion_algorithm_eps_of_oracle is stated only at K = truncOrder; (iii) the Bser bridge: this bound concerns (G.expand).Bser, while the outer theorem concerns (portExpansion t P).Bser. SpinePresentation transports only ZPoly 1, so the outer theorem must be restated on H.expand (Proposal.coeffTail_expand, Presents.ratio/value/bound), and injectivity of endPort must be derived from Presents. Also open: constructing q, rank, e, dom and a Presents witness from input arrays. 'Built once per top shape' and 'strict argument' are evaluation-order observations, not theorems: archives are not shared across top shapes, k or U, and misses fall back to the recursive `stored`. hΔ is redundant given h3. In this file `X` denotes G.expand, whereas in SpineBudget X is the tilt denominator. This project has no cost model. Review finding (major, scope): Scope. The bound is for one (U, p, k) on the indexed expanded graph, |layerEval − [z^{k+1}](G.expand Δ pf ps).Bser U p| ≤ η, with the numerical inequalities hB/hD/hcost/hsteps/hprec and the tilt conditions still hypotheses in the repository. The composition that discharges them (SpineEndpoint.tuned_bound/oracle_bound) exists only as a Dot handoff. Nothing defines orc or connects this bound to OracleAccurate, truncOrder, or portExpansion t P. So the Ising algorithm theorem is still not instantiated: K = truncOrder (a real ceiling) is not the computable depth, Presents transports only ZPoly 1 and not Bser, and injectivity of endPort is not derived from Presents.


Update (integration 2026-12-13): the open items above are now closed in the repository. SpineEndpoint (`tuned_bound`, `oracle_bound`) supplies the numerical inequalities, SpineCount (`component_bound`, `count_correct`) defines the oracle per residual and order, applies the generic-K outer theorem at the computable depth on H.expand and derives endPort injectivity, and SpineArrays/SpineFinite build q, rank, e, dom and the Presents witness from input arrays. The statements above that call these steps open or 'not in the repository' are superseded.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-evaluation (sha256 cb6c2713...); rechecked here.
-/

open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Device Proposal PortEvents WalkNorm WeightedMultigraph Physical.Rational

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ f, |G.t f| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ f, (q f : ℝ) = G.t f)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (cover : ∀ v, v ∈ dom)
  (hr : Function.Injective rank) (h3 : 3 ≤ Δ)
  (B : ℕ) (c : ℚ) (hc : 0 < (c:ℝ)) (hs : 2 * (c:ℝ) * constWalk Δ ≤ 1/64)

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Z" => masses G pf ps U rank hΔ hinj B c e dom
local notation "slow" => stored G pf ps U rank hΔ hinj B c e dom
local notation "make" => MassCache.build G pf ps U rank hΔ hinj B c e dom
local notation "lookup" => fun r => MassCache.total dom (make r) slow
local notation "S" => fun _ : V × Fin Δ => ((1/8:ℚ):ℝ)

include cover hr h3 hc hs in
theorem primal_valid (s : PlaneShape) (v : V × Fin Δ) :
    Batch.Valid (table Z s v) ((1/8:ℚ):ℝ) := by
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  have hS := (canonical_stability G pf ps U rank hΔ hinj hr h3 hc.le
    (by linarith only [hs])).1
  have htab := certified G pf ps U rank hΔ hinj B c e dom cover hr h3 hc hs
  refine table_valid (T := fun _ => (1:ℝ) / 8) (fun _ => ⟨by norm_num, le_rfl⟩) ?_ s v
  intro a x
  exact ⟨((htab a).2 x).1.1, ((htab a).2 x).1.2.trans (hS.1 x).2⟩

theorem cache_cast (r : PlaneShape) (s : PlaneShape) (v : V × Fin Δ) :
    ((lookup) r s v : ℝ) = Z s v := by
  dsimp only
  rw [MassCache.total_eq]
  rfl

/-- At the signed row and at its entire ordered child vector the branch
of MassCache.total used is the hit branch. Ancestors have the analogous
guarantee by MassCache.route_hits. This is about actual keys, not merely
agreement of the total functions after an arbitrary fallback. -/
theorem row_hits {r s : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ s) :
    let load := bottom G pf ps U rank hΔ hinj B c e dom
    let T := make r
    List.lookup s T = some (load s) ∧
      ∀ a ∈ Device.tops s, List.lookup a T = some (load a) := by
  refine ⟨MassCache.hit G pf ps U rank hΔ hinj B c e dom h, ?_⟩
  intro a ha
  obtain ⟨_,hx⟩ := MassCache.child h a ha
  exact MassCache.hit G pf ps U rank hΔ hinj B c e dom hx

variable (valid : ∀ s v, Batch.Valid
    (table (masses G pf ps U rank hΔ hinj B c e dom) s v) ((1/8:ℚ):ℝ))
  (k M m a : ℕ) [NeZero M] [NeZero m]

/-- Do not move the cache build into a closure which accepts a query. -/
@[noinline] def cached (r : PlaneShape) (C : MassCache.Archive) (hC : C = make r) : ℚ :=
  let b := MassCache.total dom C slow
  have hb : ∀ s v, (b s v : ℝ) = Z s v := by
    intro s v
    unfold b
    rw [hC]
    exact cache_cast G pf ps U rank hΔ hinj e dom B c r s v
  let u := emitter (B := B) (M := M) G pf ps U p rank hΔ hinj q b Z hb S valid e dom m a
  (c⁻¹)^(k+1) * b r p * ((-1)^k * solve G pf ps U rank q b u dom r p)

def layerEval : ℚ :=
  ∑ r ∈ PlaneShape.layer k,
    cached G pf ps U p rank hΔ hinj q e dom B c valid k M m a r (make r) rfl

local notation "DrawAt" => fun r => emitter (B := B) (M := M) G pf ps U p rank hΔ hinj q
  ((lookup) r) Z (cache_cast G pf ps U rank hΔ hinj e dom B c r) S valid e dom m a
local notation "At" => fun r => (solve G pf ps U rank q ((lookup) r) ((DrawAt) r) dom r p : ℝ)

theorem layerEval_cast :
    (layerEval G pf ps U p rank hΔ hinj q e dom B c valid k M m a : ℝ) =
    query Z (c:ℝ) At p k := by
  exact coefficient_cast (B := B) (M := M) G pf ps U p rank q Z dom k c lookup DrawAt
    (cache_cast G pf ps U rank hΔ hinj e dom B c)

include cover hr h3 ht hq hc hs in
theorem layerEval_bound (hp : p ∈ U) {η ζ γ : ℝ}
    (hη : 0 < η) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hB : RetainedBudget.bits (k+1) NP (c:ℝ) η ≤ B)
    (hD : γ ≤ 1 / (floorDen Δ B : ℝ))
    (hcost : 2 * (NP * Pool.cost (sizeLimit k NP) M ζ) ≤ γ)
    (hsteps : sizeLimit k NP * Pool.rowCost NP M (sizeLimit k NP) ζ γ ≤ devTape (k+1) (c:ℝ) η)
    (hprec : let δ := (NP:ℝ)^2 / Real.sqrt (m:ℝ)
             2*δ ≤ γ ∧ 1 / (2:ℝ)^a ≤ δ / γ ∧ 3*(k:ℝ)*δ ≤ ζ*γ) :
    |(layerEval G pf ps U p rank hΔ hinj q e dom B c valid k M m a : ℝ) -
      coeff (k+1) ((X).Bser U p)| ≤ η := by
  rw [layerEval_cast]
  have hS := (canonical_stability G pf ps U rank hΔ hinj hr h3 hc.le
    (by linarith only [hs])).1
  have hd := stored_down G pf ps U rank hΔ hinj B c e dom cover hr h3 hc hs
  have hw : ∀ f : XEdge V E Δ, 0 ≤ wEnv f :=
    fun f => (abs_nonneg _).trans (Bundle.weight_cap G pf ps ht f)
  have hL := capped_of_down hw hc.le hS hd
  have hQ (r : PlaneShape) (x : V × Fin Δ) (hx : 0 < Z r x) :
      γ ≤ ∑ n : Fin NP, rowIntegral G pf ps U x rank hΔ hinj r B Z n.val :=
    (hD.trans (floor_le Δ B (scale_le_one h3 hc hs))).trans
      (stored_floor G pf ps U rank hΔ hinj B c e dom cover hr h3 hc hs r x hx)
  refine stored_query G pf ps U rank hΔ hinj B c e dom cover hr h3 hc hs p (k := k) (M := M)
    (L := sizeLimit k NP) (R := sizeLimit k NP) hη ht hp hB At
    (NeZero.pos M) hζ hγ hcost hsteps ?_
  intro r hrk hx
  have hnodes := PlaneShape.mem_layer.mp hrk
  have htol : 3*(r.nodes:ℝ)*((NP:ℝ)^2 / Real.sqrt (m:ℝ)) ≤ ζ*γ := by
    rw [hnodes]; exact hprec.2.2
  have hy := signed_hybrid (B := B) (M := M) G pf ps U p rank hΔ hinj ht q hq
    ((lookup) r) Z (cache_cast G pf ps U rank hΔ hinj e dom B c r) S valid e dom m a r
    cover hr hc hd hL hx (L := sizeLimit k NP) (by rw [hnodes]; exact le_rfl)
    hζ hγ hQ hcost hprec.1 hprec.2.1 htol
  rw [hnodes] at hy
  exact hy

end CriticalCounting.Ising.Spine.Plan
