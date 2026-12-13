import CriticalCounting.Ising.SpineLayer
import CriticalCounting.Ising.Stability.Trees

/-!
# Canonical polymer stability via the complete oriented walk estimate

One selected, ordered word per polymer is enough for the comparison.
Nonnegative sums can be enlarged to all oriented words. The half in
`stepMass` and `marked` is then exactly paid for by evaluating the
oriented comparison at 2ξ. No second representative or symmetry of
the ordered observables is required.

Integration notes (review). Review note (2026-12-13). canonical_stability supplies the three analytic premises of SpineLayer.canonical_query on the canonical port model (X = G.expand Δ pf ps, orientation Polymer.ordered rank, weights wEnv): PolymerSupersolution, M S ≤ 1/8 and PolymerLossProp in contraction-factor-1 form. The witness is S = Stability.Tstar at the doubled discount 2ξ, under 2ξ·constWalk Δ ≤ 1/32. Each polymer's single accepted word is compared with the full sum over oriented words (canonical_subset, Polymer.sum_envelope), and the 1/2 in stepMass and marked is paid for by the doubled discount. This is the second option named at the end of IsingSpine.txt. The 2-to-1 polymer↔cycle correspondence of Device/Propagation.lean is bypassed, not proved, so T₀ is generally larger than the paper's T*(ξ); only constants are affected. canonical_analytic is canonical_query with hS, hM, hL and the implicit S discharged. It adds no hypothesis, because canonical_query's 1/64 smallness implies the 1/32 condition. This closes SpineLayer open item (i), the analytic stability inputs, and SpineCap's 'PolymerSupersolution / PolymerLossProp for the port walk norm' items, on the canonical model only. Still premises: the graph, order and parameter conditions (injective rank, Δ ≥ 3, 0 < ξ, 2ξ·C_Δ ≤ 1/64, |t| ≤ 1/dR, p ∈ U, the bits condition hB, and the Pool parameter inequalities); item (ii), a table z with Down and pre − z ≤ 2^-B at every shape with ≤ k nodes, which is not constructed; and item (iii), Pool.Hybrid for every positive row of layer k. Item (iii) is still satisfied by R = 0 and est = mean, so this theorem by itself is an exact-mean statement with a rounded table. The exported loss bound has contraction factor 1 only; the factor 1/2 under the 1/64 cap is not stated as a theorem. The Device route theorem portExpansion_algorithm_eps_of_device_polymer (arbitrary ord, envPort) is not instantiated here. A corollary with ord := Polymer.ordered rank looks direct (portExpansion = (ofSimpleGraph G t).expand, envPort = wEnv since dR Δ = ((Δ−1 : ℕ) : ℝ), Polymer.admissible), but it is not proved. This module is not imported by CriticalCounting.lean (split build). The result relies on the canonical order: lists with the same toFinset do not inherit it. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-analytic (sha256 91f54be4...); rechecked here.

Update (integration, 2026-12-13): the rounding-table premises `hd` (Down) and `hr` (pre − z ≤ 2^-B) of `canonical_analytic` are discharged for a compiled rational table built bottom-up over shapes (`SpineCertified.stored_down`, `stored_error`; `stored_query` is `canonical_analytic` without them). The `Pool.Hybrid` premise remains, and it is still satisfiable by R = 0 with est = mean, so `stored_query` certifies the exact signed mean with a computed denominator table, not a sampled estimate. CriticalCounting.lean imports this module.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Retain
open WeightedMultigraph AncestorMask PlaneShape Device Proposal WalkNorm
open WalkNorm.Loss PortEvents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  {ξ η : ℝ} {B k : ℕ} {z : PlaneShape → (V × Fin Δ) → ℝ} {S : (V × Fin Δ) → ℝ}

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "K" => propChain G pf ps hΔ hinj U
local notation "nP" => Fintype.card (V × Fin Δ)

theorem canonical_subset :
    FiniteTape.allWords G pf ps U p rank ∅ ∅ ⊆ OCyc G pf ps U p := by
  intro c hc
  exact (mem_OCyc G pf ps).mpr ((FiniteTape.mem_allWords G pf ps U p rank ∅ ∅).mp hc).1

include hΔ hinj in
/-- The site list is kept in the exact order of the accepted word.
Only unselected nonnegative summands are added. -/
theorem canonical_sum_le (hr : Function.Injective rank)
    (g : List (V × Fin Δ) → ℝ) (hg : ∀ vs, 0 ≤ g vs) :
    (∑ C ∈ (X).polymersThrough p U, (∏ e ∈ C, wEnv e) * g (A p C)) ≤
      ∑ c ∈ OCyc G pf ps U p, wordWeight c * g (Stability.sites G pf ps c) := by
  refine le_trans (Polymer.sum_envelope G pf ps U p rank hinj hr (fun _ vs => g vs)).ge ?_
  exact sum_le_sum_of_subset_of_nonneg (canonical_subset G pf ps U p rank)
    (fun c _ _ => mul_nonneg (wordWeight_nonneg hΔ c) (hg _))

/-- The extra return-head factor is at least one. -/
theorem canonical_inv_le (hS : ∀ v, 0 ≤ S v ∧ S v < 1)
    {c : List (XDart V E Δ)} (hc : c ∈ OCyc G pf ps U p) :
    invProd S (Stability.sites G pf ps c) ≤ massProduct G pf ps S c := by
  rw [Stability.massProduct_eq_sites G pf ps U hc]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_invProd hS (Stability.sites G pf ps c))) (one_le_inv_sub hS p)

include hΔ hinj in
theorem canonical_majorant (hr : Function.Injective rank) (hξ : 0 ≤ ξ)
    (hS : ∀ v, 0 ≤ S v ∧ S v ≤ 1 / 8)
    (hf : stepMass G pf ps U (2 * ξ) S = S) :
    PolymerSupersolution X A U wEnv ξ S := by
  have hs : ∀ v, 0 ≤ S v ∧ S v < 1 := fun v => ⟨(hS v).1, by linarith [(hS v).2]⟩
  refine ⟨hS, fun x => ?_⟩
  calc
    _ ≤ ξ * ∑ c ∈ OCyc G pf ps U x, wordWeight c * invProd S (Stability.sites G pf ps c) :=
      mul_le_mul_of_nonneg_left (canonical_sum_le G pf ps U x rank hΔ hinj hr
        (invProd S) (fun l => zero_le_one.trans (one_le_invProd hs l))) hξ
    _ ≤ ξ * ∑ c ∈ OCyc G pf ps U x, wordWeight c * massProduct G pf ps S c :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (canonical_inv_le G pf ps U x hs hc) (wordWeight_nonneg hΔ c)) hξ
    _ = stepMass G pf ps U (2 * ξ) S x := by unfold stepMass; ring
    _ = S x := congrFun hf x

/-- The marked contribution of the ordered nonreturn heads is bounded
by the full exponential tilt times twice the nonnegative head load. -/
theorem canonical_word_mark (hS : ∀ v, 0 ≤ S v ∧ S v ≤ 1 / 8)
    (hM : (K).M S ≤ 1 / 8) (b : V × Fin Δ → ℝ) (hb : ∀ v, 0 ≤ b v)
    {c : List (XDart V E Δ)} (hc : c ∈ OCyc G pf ps U p) :
    wordWeight c * (invProd S (Stability.sites G pf ps c) *
      lsum S b (Stability.sites G pf ps c)) ≤
      2 * (wexp G pf ps (fun v => 2 * S v) c * load G pf ps b c) := by
  have hs : ∀ v, 0 ≤ S v ∧ S v < 1 := fun v => ⟨(hS v).1, by linarith [(hS v).2]⟩
  have hprod := (canonical_inv_le G pf ps U p hs hc).trans
    (product_pair G pf ps hΔ hinj U S S (fun v => (hS v).1) (fun _ => le_rfl) hM c
      ((mem_OCyc G pf ps).mp hc).present).2.2.1
  have hl : lsum S b (Stability.sites G pf ps c) ≤ 2 * load G pf ps b c := by
    have he : (fun v => (1 - S v)⁻¹ * b v) = (fun v => b v * (1 - S v)⁻¹) :=
      funext fun _ => mul_comm _ _
    rw [lsum, he, Stability.load_eq_sites G pf ps U hc]
    refine (Stability.sum_inv_le_two S b _ (fun v _ =>
      ⟨hb v, (hS v).1, by linarith [(hS v).2]⟩)).trans ?_
    linarith [hb p]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hprod hl (lsum_nonneg hs hb _)
    (Real.exp_pos _).le) (wordWeight_nonneg hΔ c)).trans_eq ?_
  unfold wexp load
  ring

theorem canonical_marked_le (hr : Function.Injective rank) (hξ : 0 ≤ ξ)
    (hS : ∀ v, 0 ≤ S v ∧ S v ≤ 1 / 8)
    (hM : (K).M S ≤ 1 / 8) (b : V × Fin Δ → ℝ) (hb : ∀ v, 0 ≤ b v) :
    markedP X A U wEnv ξ S b p ≤ 2 * (2 * ξ) * marked G pf ps U S b p := by
  have hs : ∀ v, 0 ≤ S v ∧ S v < 1 := fun v => ⟨(hS v).1, by linarith [(hS v).2]⟩
  calc
    _ = ξ * ∑ C ∈ (X).polymersThrough p U, (∏ e ∈ C, wEnv e) *
        (invProd S (A p C) * lsum S b (A p C)) := by simp only [markedP, mul_assoc]
    _ ≤ ξ * ∑ c ∈ OCyc G pf ps U p,
        wordWeight c * (invProd S (Stability.sites G pf ps c) *
          lsum S b (Stability.sites G pf ps c)) :=
      mul_le_mul_of_nonneg_left (canonical_sum_le G pf ps U p rank hΔ hinj hr
        (fun l => invProd S l * lsum S b l)
        (fun l => mul_nonneg (zero_le_one.trans (one_le_invProd hs l)) (lsum_nonneg hs hb l))) hξ
    _ ≤ ξ * ∑ c ∈ OCyc G pf ps U p,
        2 * (wexp G pf ps (fun v => 2 * S v) c * load G pf ps b c) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hc =>
        canonical_word_mark G pf ps U p hΔ hinj hS hM b hb hc) hξ
    _ = _ := by rw [← mul_sum, marked]; ring

theorem canonical_loss (hr : Function.Injective rank) (hΔ3 : 3 ≤ Δ) (hξ : 0 ≤ ξ)
    (hS : ∀ v, 0 ≤ S v ∧ S v ≤ 1 / 8)
    (hM : (K).M S ≤ 1 / 8) (b : V × Fin Δ → ℝ) (hb : ∀ v, 0 ≤ b v) :
    (K).M (markedP X A U wEnv ξ S b) ≤ 32 * (2 * ξ) * constWalk Δ * (K).M b :=
  Stability.loss_link G pf ps hΔ hinj U hΔ3 (show 0 ≤ 2 * ξ by positivity)
    S b _ (fun v => (hS v).1) hb hM
    (fun x => canonical_marked_le G pf ps U x rank hΔ hinj hr hξ hS hM b hb)

local notation "T₀" => Stability.Tstar G pf ps U (2 * ξ)

/-- No polymer-form analytic hypothesis is needed for the selected order.
The stability comparison alone uses 2ξ C ≤ 1/32; the full cap argument
uses the stronger 1/64 bound. -/
theorem canonical_stability (hr : Function.Injective rank) (hΔ3 : 3 ≤ Δ) (hξ : 0 ≤ ξ)
    (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 32) :
    PolymerSupersolution X A U wEnv ξ T₀ ∧
    (K).M T₀ ≤ 1 / 8 ∧ PolymerLossProp X A U wEnv ξ T₀ (K).M := by
  have h2 : 0 ≤ 2 * ξ := mul_nonneg (by norm_num) hξ
  have hT : ∀ v, 0 ≤ T₀ v ∧ T₀ v ≤ 1 / 8 := fun v =>
    ⟨Stability.Tstar_nonneg G pf ps hΔ hinj U hΔ3 h2 hsmall v,
      Stability.Tstar_le G pf ps hΔ hinj U hΔ3 h2 hsmall v⟩
  have hM := Stability.M_Tstar_le G pf ps hΔ hinj U hΔ3 h2 hsmall
  refine ⟨canonical_majorant G pf ps U rank hΔ hinj hr hξ hT
    (Stability.Tstar_fixed G pf ps hΔ hinj U hΔ3 h2 hsmall), hM, fun b hb => ?_⟩
  exact (canonical_loss G pf ps U rank hΔ hinj hr hΔ3 hξ hT hM b hb).trans
    (mul_le_of_le_one_left ((K).M_nonneg hb) (by linarith only [hsmall]))

include hΔ hinj in
/-- Capped coefficient accuracy with a concrete analytic witness. Rounding
and the postorder hybrid realization are separate algorithmic premises. -/
theorem canonical_analytic {M L R : ℕ} {ζ γ : ℝ} (hinjRank : Function.Injective rank)
    (hΔ3 : 3 ≤ Δ) (hξ : 0 < ξ) (hη : 0 < η) (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (ht : ∀ f, |G.t f| ≤ 1 / dR Δ)
    (hd : Down X A U (capLaw A z wEnv ξ B) z)
    (hr : ∀ a : PlaneShape, a.nodes ≤ k → ∀ x,
      pre X A U (capLaw A z wEnv ξ B) z a x - z a x ≤ 1 / 2^B)
    (hp : p ∈ U) (hB : RetainedBudget.bits (k+1) nP ξ η ≤ B)
    (est : PlaneShape → ℝ) (hm : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (nP * Pool.cost L M ζ) ≤ γ)
    (hR : R * Pool.rowCost nP M L ζ γ ≤ devTape (k+1) ξ η)
    (hy : ∀ s ∈ layer k, 0 < z s p →
      Pool.Hybrid nP M L R ζ γ (mean X A U (capLaw A z wEnv ξ B) z wEnv s p) (est s)) :
    |query z ξ est p k - coeff (k+1) ((X).Bser U p)| ≤ η := by
  obtain ⟨hS, hM, hL⟩ := canonical_stability G pf ps U rank hΔ hinj hinjRank hΔ3 hξ.le
    (by linarith only [hsmall])
  exact canonical_query G pf ps U p rank hΔ hinj hinjRank hΔ3 hξ hη hsmall ht
    hS hM hL hd hr hp hB est hm hζ hγ hs hR hy

end CriticalCounting.Ising.Spine.Retain
