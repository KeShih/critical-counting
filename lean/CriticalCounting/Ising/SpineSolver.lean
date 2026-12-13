import CriticalCounting.Ising.SpineInstalled
import CriticalCounting.Ising.SpineCascade

/-!
# A signed coefficient from strict finite row tapes

This target has no conditional independence or hybrid witness as an
input. It requires the path supplier to agree with the designated root
tables under the prescribed oracle, a property of individual row words.
The order sign is restored exactly once, at the outermost sum.

Integration notes (review). Scope (review 2026-12-13). `solver` = Plan.certify ∘ Plan.root on the program's own table catalogue r. It gives Pool.Hybrid NP M L ((r.nodes+1)·NP) ζ γ (Retain.mean … r p) (solve dom r p) at a live root (0 < z r p). Hypotheses: hΔ, hinj, ht, hq, valid (Batch.Valid with cap S), injective rank, 0 < ξ, Down, Capped, hb : b = z, hψ (supplied real column ψ within ζ of Φ on visited live rows, all D), Chosen (draw tables equal a ψ-minimizing picker's at the dummy exterior), (r.nodes+1)·NP ≤ L, 0 ≤ ζ, 0 < γ, the floor hQ at every shape, and 2·NP·cost L M ζ ≤ γ. Because the endpoint is the fixed program output, R = 0 with est = mean no longer satisfies it. `coefficient` is the computable ℚ layer sum. `coefficient_cast` is only the cast identity to Retain.query z c (solve ·) p k, under the assumption that every per-top cache casts to z. Closed: SpineInstalled item (3) (apply Plan.root). NOT proved: any bound |coefficient − coeff (k+1) Bser| ≤ η. The stored_query corollary (SpineInstalled item (4)) is not stated. It needs: z := Z₀ and b := w t := z₀, ξ ∈ ℚ, c = ξ; Down = stored_down; Capped (capLaw_capped) and valid (table_valid_strict, S matching the program) for Z₀ (both unstated); hQ = floor_le ∘ stored_floor with γ = 1/floorDen Δ B; hlen and R = (k+1)·NP via mem_layer; M, ζ, γ, L from Plan.settings; a choice of X with 2(1/X)C_Δ ≤ 1/64 and of H with 1/H ≤ the outer tolerance. Open: Chosen (only the noncomputable realPick witness is known; SpinePacketPaths not composed) and hψ (no computed column linked; solve does not read ψ). The per-top cache freedom is computational only: hw forces equal values. No cost model. Review finding (major): Neither declaration states the error bound |coefficient − [z^{k+1}]B| ≤ η. solver yields Pool.Hybrid for ONE root shape against Retain.mean at a generic table z. coefficient_cast is only a ℚ→ℝ cast to Retain.query. Neither is composed with SpineCertified.stored_query or canonical_analytic. The packet phrase 'computes full coefficient under actual Chosen/accuracy' therefore overstates what is proved. What is proved is the Hybrid for the program's own output plus a cast identity. Review finding (major): Both remain open, as recorded. Chosen is known to be satisfiable only by the noncomputable realPick journal, with ψ := Φ the exact real column. solve does not take ψ, so a computed column enters only through how draw was produced. No theorem ties SpinePacketPaths' directStore/storedPaths_correct (integer ψ, supplied lower caches) to Chosen's form. Chosen's form is Minimizes over PathPay.pool(weights C) and cleanBuf packets at the dummy exterior, with decoded draw = Positive.tables. Also, no computed ψ has been proved within ζ = 1/(6M) of Φ: StrictColumn.solve_bound is conditional on Good, which is not derived for Stack.parent. These must hold for every query (U, x), every k ≤ K−1 and every shape of layer k.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-solver (sha256 dbb60e5d...); rechecked here.
-/

open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open Retain Bundle Route Device AncestorMask Siblings Proposal PortEvents
open WeightedMultigraph Stack Post WalkNorm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ B M L : ℕ} [NeZero M] {ξ ζ γ : ℝ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)
  (b : PlaneShape → (V × Fin Δ) → ℚ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ)
  (valid : ∀ s v, Batch.Valid (table z s v) (S v))
  (r : PlaneShape) (draw : Draw V E Δ B M)
  (ψ : Address → (V × Fin Δ) → Finset (V × Fin Δ) → ℝ)

local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "Y" => stages G pf ps U rank hΔ hinj ht B z S valid
local notation "Φ" => Route.phi (W := fun t => World V E Δ t B) Y p
local notation "T" => catalogue G pf ps U rank q b draw r
local notation "ChosenRows" => Chosen G pf ps U rank hΔ hinj q b z S valid r draw ψ

include hq in
theorem solver (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv)
    (hb : ∀ a y, (b a y : ℝ) = z a y)
    (hψ : ∀ {τ s}, Visit r τ s → ∀ x, 0 < z s x → ∀ D, |ψ τ x D - Φ τ x D| ≤ ζ)
    (choice : ChosenRows)
    (hlen : (r.nodes+1) * NP ≤ L)
    (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hQ : ∀ s x, 0 < z s x → γ ≤ ∑ k : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z k.val)
    (hs : 2 * (NP * Pool.cost L M ζ) ≤ γ)
    (dom : List Port) (cover : ∀ x, x ∈ dom) (hp : 0 < z r p) :
    Pool.Hybrid NP M L ((r.nodes+1)*NP) ζ γ (mean X A U Law z wEnv r p)
      (solve G pf ps U rank q b draw dom r p : ℝ) := by
  have hsize {τ s} (h : Visit r τ s) : NP * (arity s+1) ≤ L := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ
      ((Route.arity_le s).trans ((Nat.le_add_left _ _).trans (visit_depth h))))).trans hlen
  have cert := certify G pf ps U p rank hΔ hinj ht q hq b z S valid r draw ψ
    hr hξ hd hL hb hψ choice hsize hζ hγ hQ hs dom cover
  rw [cert.2.2 hp]
  exact root G pf ps U p rank hΔ hinj ht B z S valid r T hr hξ hd hL cert.1 cert.2.1

/-- A computable sum over the actual list of shapes. The mass provider
is indexed by the top shape so that one shared cache can cover a job. -/
def coefficient (dom : List Port) (k : ℕ) (c : ℚ)
    (w : PlaneShape → PlaneShape → Port → ℚ) (emit : PlaneShape → Draw V E Δ B M) : ℚ :=
  ∑ t ∈ PlaneShape.layer k,
    (c⁻¹)^(k+1) * w t t p * ((-1)^k * solve G pf ps U rank q (w t) (emit t) dom t p)

theorem coefficient_cast (dom : List Port) (k : ℕ) (c : ℚ)
    (w : PlaneShape → PlaneShape → Port → ℚ) (emit : PlaneShape → Draw V E Δ B M)
    (hw : ∀ t s x, (w t s x : ℝ) = z s x) :
    (coefficient G pf ps U p rank q dom k c w emit : ℝ) =
      query z (c:ℝ) (fun s => (solve G pf ps U rank q (w s) (emit s) dom s p : ℝ)) p k := by
  simp only [coefficient,query,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,
    Rat.cast_neg,Rat.cast_one,hw]

end CriticalCounting.Ising.Spine.Plan
