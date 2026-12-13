import CriticalCounting.Ising.SpineCap
import CriticalCounting.Ising.SpinePool
import CriticalCounting.Ising.PortEvents.PolymerSums
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Weighted plane-shape layers, canonical rows and the capped coefficient

The factor j incurred by a per-shape propagation argument at order j is
absorbed by the exact number of shapes; no extra precision bits are needed.
This is separate from the collective absorption argument of RetainedBudget.

The actual raw tape is used for the row integrals, with the Batch.proposal
readout. This does NOT say how to evaluate that readout in polynomial time.
The explicit polymer supersolution, loss contraction and signed hybrid
remain premises; the propagation over descendants is proved in this file.

Integration notes (review). Review note (2026-12-13). canonical_query is the coefficient-error bound for the canonical port model: X = G.expand Δ pf ps, orientation Polymer.ordered rank, envelope weights wEnv. On this model the polymer↔word identity hpush of cap_local_norm is discharged (canonical_local, via FiniteTape.allWords and Polymer.sum_envelope). canonical_propagated propagates the discounted local loss (nP+1)·2^-B through the shape tree, charging once per node. cap_layer_bias then uses (k+1)·|layer k| = centralBinom k ≤ 4^k to bound the whole bias term Σ_s(exactMass − ξ^-(k+1) z) ≤ η/2 under the unchanged condition B ≥ RetainedBudget.bits (k+1) nP ξ η. This closes, conditionally, the 'bias term not bounded' major carried by SpineBatch, SpinePool and SpineCap. The remaining premises are explicit. (i) The analytic stability inputs: PolymerSupersolution on the port expansion, M S ≤ 1/8, and PolymerLossProp in its contraction-factor-1 form, which is the ξ-absorbed version of paper (4). (ii) A table z satisfying Down at every shape and the absolute rounding pre − z ≤ 2^-B at every shape with at most k nodes and every site. rowIntegral, canonical_raw and canonical_kept prove the single-row raw-tape identity and downward-rounding facts, but they are NOT composed into canonical_query. No lemma yet builds the table bottom-up, zero-extends it above height k, or derives hd ∧ hr. (iii) Pool.Hybrid witnesses, which remain numerical existentials. Only their starting point, the exact capped mean, is tied to the graph. Their Q, J, H, F are not linked to rowIntegral, and canonical_kept's floor δ/max(1,3dξ2^B) is not identified with γ. Taking R = 0 and est = mean satisfies the premise. 'No extra bits' refers only to the parameter condition hB, where B is both the Bernoulli cap and the rounding precision. Nothing here is a sampler, a locality statement for the batch readout, an integer-root or runtime bound, or the Hybrid construction; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-layer (sha256 89146064...); rechecked here.

Update (integration, 2026-12-13): the rounding-table premises `hd` (Down) and `hr` (pre − z ≤ 2^-B) of `canonical_analytic` are discharged for a compiled rational table built bottom-up over shapes (`SpineCertified.stored_down`, `stored_error`; `stored_query` is `canonical_analytic` without them). The `Pool.Hybrid` premise remains, and it is still satisfiable by R = 0 with est = mean, so `stored_query` certifies the exact signed mean with a computed denominator table, not a sampled estimate. CriticalCounting.lean imports this module.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising

namespace PlaneShape

def asBinary : PlaneShape → BinaryTree Unit
  | .nil => .nil
  | .branch a b => .node () (asBinary a) (asBinary b)

def ofBinary : BinaryTree Unit → PlaneShape
  | .nil => .nil
  | .node _ a b => .branch (ofBinary a) (ofBinary b)

lemma asBinary_nodes (s : PlaneShape) : s.asBinary.numNodes = s.nodes := by
  induction s <;> simp_all [asBinary, nodes]

lemma ofBinary_asBinary (s : PlaneShape) : ofBinary (asBinary s) = s := by
  induction s <;> simp_all [asBinary, ofBinary]

lemma asBinary_ofBinary (u : BinaryTree Unit) : asBinary (ofBinary u) = u := by
  induction u using BinaryTree.unitRecOn <;> simp_all [asBinary, ofBinary]

theorem card_layer_catalan (k : ℕ) : (layer k).card = catalan k := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  refine card_nbij' asBinary ofBinary ?_ ?_
    (fun s _ => ofBinary_asBinary s) (fun u _ => asBinary_ofBinary u)
  · intro s hs
    exact BinaryTree.mem_treesOfNumNodesEq.mpr ((asBinary_nodes s).trans (mem_layer.mp hs))
  · intro u hu
    apply mem_layer.mpr
    rw [← asBinary_nodes, asBinary_ofBinary]
    exact BinaryTree.mem_treesOfNumNodesEq.mp hu

theorem marked_layer (k : ℕ) :
    (k+1) * (layer k).card = k.centralBinom ∧ (k+1) * (layer k).card ≤ 4^k := by
  rw [card_layer_catalan, succ_mul_catalan_eq_centralBinom]
  exact ⟨rfl, Nat.centralBinom_le_four_pow k⟩

end PlaneShape

namespace Spine.Retain
open WeightedMultigraph AncestorMask PlaneShape Device Proposal WalkNorm
open CriticalCounting.Integration.Tapes

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {w : E → ℝ} {T : V → ℝ} {b : PlaneShape → V → ℝ}
  {ξ η : ℝ} {B N k : ℕ} {x : V}

/-- Per-shape propagation charges one local budget per node. The layer
sum pays 4^k, not (k+1)·4^k. Here B is the same Bernoulli cap as in
RetainedBudget.bits at order k+1. -/
theorem cap_layer_bias (hξ : 0 < ξ) (hη : 0 < η)
    (hB : RetainedBudget.bits (k+1) N ξ η ≤ B)
    (hp : ∀ s ∈ layer k, exactMass H ord W w s x - restoreMass ξ b s x ≤
      (ξ⁻¹) ^ (s.nodes + 1) * (((s.nodes : ℝ)+1) * (((N:ℝ)+1) * (1 / 2^B)))) :
    ∑ s ∈ layer k, (exactMass H ord W w s x - (ξ⁻¹) ^ (k+1) * b s x) ≤ η / 2 := by
  have hc : ((k:ℝ)+1) * (layer k).card ≤ (4:ℝ)^k := by exact_mod_cast (marked_layer k).2
  have hh : ((k:ℝ)+1) * (layer k).card ≤ 2 * (4:ℝ)^(k+1+1) := by
    rw [pow_succ, pow_succ]
    linarith [show (0:ℝ) ≤ 4^k by positivity]
  calc _ ≤ ∑ _s ∈ layer k, (ξ⁻¹) ^ (k+1) * (((k:ℝ)+1) * (((N:ℝ)+1) * (1 / 2^B))) := by
          refine sum_le_sum fun s hs => ?_
          simpa only [restoreMass, mem_layer.mp hs] using hp s hs
    _ = (ξ⁻¹) ^ (k+1) * ((((k:ℝ)+1) * (layer k).card) * ((N:ℝ)+1) * (1 / 2^B)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
    _ ≤ (ξ⁻¹) ^ (k+1) * (2 * (4:ℝ)^(k+1+1) * ((N:ℝ)+1) * (1 / 2^B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)) (by positivity)
    _ ≤ η / 2 := RetainedBudget.bits_suffice (k+1) N hη hB

/-- The same numerical devTape target suffices. The estimated law is the
capped allocation-sensitive one, not the uniformly rescaled retφ. -/
theorem cap_query_accurate {M L R : ℕ} {ζ γ : ℝ} (hord : H.IsOrientation ord)
    (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e) (hξ : 0 < ξ) (hη : 0 < η)
    (hS : PolymerSupersolution H ord W w ξ T)
    (hd : Down H ord W (capLaw ord b w ξ B) b) (hB : RetainedBudget.bits (k+1) N ξ η ≤ B)
    (hp : ∀ s ∈ layer k, exactMass H ord W w s x - restoreMass ξ b s x ≤
      (ξ⁻¹) ^ (s.nodes + 1) * (((s.nodes : ℝ)+1) * (((N:ℝ)+1) * (1 / 2^B))))
    (est : PlaneShape → ℝ) (hM : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (N * Pool.cost L M ζ) ≤ γ)
    (hr : R * Pool.rowCost N M L ζ γ ≤ devTape (k+1) ξ η)
    (hy : ∀ s ∈ layer k, 0 < b s x →
      Pool.Hybrid N M L R ζ γ (mean H ord W (capLaw ord b w ξ B) b w s x) (est s)) :
    |query b ξ est x k - coeff (k+1) (H.Bser W x)| ≤ η := by
  have hb := cap_valid (fun e => (hw0 e).le) hξ.le hS hd
  have hd' := cap_layer_bias hξ hη hB hp
  have ho := Pool.observable_budget (b := b) (x := x) k hξ
    (fun s => (hb s x).2.trans (hS.1 x).2)
    (show 0 ≤ devTape (k+1) ξ η by unfold devTape; positivity)
  have he : (4:ℝ)^k * ((ξ⁻¹)^(k+1) * (1/8) * devTape (k+1) ξ η) = η / 32 := by
    unfold devTape
    rw [inv_pow, pow_succ (4:ℝ)]
    field_simp
    ring
  refine (Pool.hybrid_query hord hd hS.1 hb hw hw0 hξ x k est hM hζ hγ hs hr hy).trans ?_
  linarith only [hd', ho, he, hη]

section Port
open PortEvents

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  {z : PlaneShape → (V × Fin Δ) → ℝ} {S : (V × Fin Δ) → ℝ}

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "nP" => Fintype.card (V × Fin Δ)

/-- The raw denominator uses no signed test and no ancestor blocker.
n indexes paths of length n+1. No 3d, ξ or 2^B factor is included here. -/
def rowIntegral (s : PlaneShape) (B : ℕ) (z : PlaneShape → (V × Fin Δ) → ℝ) (n : ℕ) : ℝ :=
  (Raw.tape G pf ps U p hΔ hinj n).integral (fun q =>
    prodFactors (fun i : Fin ((n+1)*(n+1)+1) =>
      (Raw.checks G pf ps U p rank ∅ ∅ hΔ n i).toFactor) q *
    Batch.proposal (arity s) B (table z s) (doneCount (arity s))
      (Polymer.slots G pf ps (Polymer.decoded q)))

theorem rowIntegral_nonneg (s : PlaneShape) (B n : ℕ)
    (hv : ∀ v, Batch.Valid (table z s v) (S v)) :
    0 ≤ rowIntegral G pf ps U p rank hΔ hinj s B z n := by
  rw [← mul_nonneg_iff_of_pos_left (show 0 < 3 * dR Δ by exact mul_pos (by norm_num) (dR_pos hΔ))]
  let g := fun c => Batch.proposal (arity s) B (table z s) (doneCount (arity s))
    (Polymer.slots G pf ps c)
  have he := Raw.integrate G pf ps U p hΔ hinj rank ∅ ∅ n
    (fun q => g (Polymer.decoded q)) g (fun y => by rw [Polymer.decoded_encode])
  refine le_trans ?_ he.ge
  refine sum_nonneg fun c _ => mul_nonneg (wordWeight_nonneg hΔ c) ?_
  exact (Batch.proposal_bounds (xs := Polymer.slots G pf ps c) (fun v _ => hv v)
    (arity s) B (doneCount_unit (arity s))).1

theorem canonical_raw (hinjRank : Function.Injective rank)
    (s : PlaneShape) (B : ℕ) (z : PlaneShape → (V × Fin Δ) → ℝ) :
    3 * dR Δ * (∑ n : Fin nP, rowIntegral G pf ps U p rank hΔ hinj s B z n.val) =
      ∑ C ∈ (X).polymersThrough p U, (∏ e ∈ C, wEnv e) *
        Batch.proposal (arity s) B (table z s) (doneCount (arity s)) (A p C) := by
  refine Eq.trans ?_ (Polymer.rawSum_unblocked G pf ps U p rank hΔ hinj hinjRank
    (fun _ vs => Batch.proposal (arity s) B (table z s) (doneCount (arity s)) vs))
  rw [mul_sum]
  exact Fin.sum_univ_eq_sum_range
    (fun n => 3 * dR Δ * rowIntegral G pf ps U p rank hΔ hinj s B z n) _

/-- Downward rounding of this particular positive component integral.
Validity of the current row only needs strict-child hypotheses. -/
theorem canonical_kept (hinjRank : Function.Injective rank) (hN : 0 < nP)
    {s : PlaneShape} {δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hv : ∀ v, Batch.Valid (table z s v) (S v))
    (a : Fin nP → ℝ)
    (ha : ∀ n, |a n - rowIntegral G pf ps U p rank hΔ hinj s B z n.val| ≤
      δ / ((2:ℝ) * nP * max 1 (3 * dR Δ * ξ * 2^B)))
    (hb : z s p = Pool.keep δ (3 * dR Δ * ξ * 2^B * (∑ n, a n))) :
    0 ≤ z s p ∧ z s p ≤ pre X A U (capLaw A z wEnv ξ B) z s p ∧
    pre X A U (capLaw A z wEnv ξ B) z s p - z s p ≤ 2*δ ∧
    (0 < z s p → δ / max 1 (3 * dR Δ * ξ * 2^B) ≤
      ∑ n : Fin nP, rowIntegral G pf ps U p rank hΔ hinj s B z n.val) :=
  Pool.kept_cap (Q := fun n : Fin nP => rowIntegral G pf ps U p rank hΔ hinj s B z n.val)
    hN (dR_pos hΔ) hξ hδ (sum_nonneg fun n _ =>
      rowIntegral_nonneg G pf ps U p rank hΔ hinj s B n.val hv)
    (canonical_raw G pf ps U p rank hΔ hinj hinjRank s B z) ha hb

/-- The full canonical subset and equality in cap_local_norm now come
from the accepted-word bijection, including the order of the sites. -/
theorem canonical_local (hinjRank : Function.Injective rank)
    (hΔ3 : 3 ≤ Δ) (hξ : 0 < ξ) (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (hS : PolymerSupersolution X A U wEnv ξ S)
    (hM : (propChain G pf ps hΔ hinj U).M S ≤ 1 / 8)
    (hd : Down X A U (capLaw A z wEnv ξ B) z) (s : PlaneShape)
    (hr : ∀ x, pre X A U (capLaw A z wEnv ξ B) z s x - z s x ≤ 1 / 2^B) :
    (propChain G pf ps hΔ hinj U).M (fun x =>
      ξ ^ (s.nodes + 1) * (compHat X A U wEnv (restoreMass ξ z) s x - restoreMass ξ z s x)) ≤
        ((nP : ℝ)+1) * (1 / 2^B) := by
  refine cap_local_norm G pf ps U hΔ hinj hΔ3 hξ hsmall ?_ hS hM hd s hr
    (fun x => FiniteTape.allWords G pf ps U x rank ∅ ∅) ?_ ?_
  · rintro (q | e)
    · exact zero_le_one
    · exact div_nonneg zero_le_one (dR_pos hΔ).le
  · intro x c hc
    exact (mem_OCyc G pf ps).mpr ((FiniteTape.mem_allWords G pf ps U x rank ∅ ∅).mp hc).1
  · intro x
    exact (Polymer.sum_envelope G pf ps U x rank hinj hinjRank
      (fun _ vs => Batch.omitted (arity s) B (table z s) (doneCount (arity s)) vs)).symm

local notation "K" => propChain G pf ps hΔ hinj U

/-- Aof is the sum over the *children*, with no root charge.
The spine's actual bounded cap loss enters once at each component. -/
theorem canonical_propagated (hinjRank : Function.Injective rank)
    (hΔ3 : 3 ≤ Δ) (hξ : 0 < ξ) (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (hS : PolymerSupersolution X A U wEnv ξ S)
    (hM : (K).M S ≤ 1 / 8) (hL : PolymerLossProp X A U wEnv ξ S (K).M)
    (hd : Down X A U (capLaw A z wEnv ξ B) z)
    (hr : ∀ a : PlaneShape, a.nodes ≤ k → ∀ x,
      pre X A U (capLaw A z wEnv ξ B) z a x - z a x ≤ 1 / 2^B)
    (hp : p ∈ U) (s : PlaneShape) (hs : s ∈ layer k) :
    exactMass X A U wEnv s p - restoreMass ξ z s p ≤
      (ξ⁻¹) ^ (s.nodes + 1) * (((s.nodes:ℝ)+1) * (((nP:ℝ)+1) * (1 / 2^B))) := by
  let Λ := ((nP:ℝ)+1) * (1 / 2^B)
  let e := exactMass X A U wEnv
  let m := restoreMass ξ z
  let D (a : PlaneShape) (v : V × Fin Δ) := ξ ^ (a.nodes + 1) * (e a v - m a v)
  let kids := Aof e m ξ
  have hw : ∀ f : (V × Fin (Δ-1)) ⊕ E, 0 ≤ wEnv f := by
    rintro (q | f)
    · exact zero_le_one
    · exact div_nonneg zero_le_one (dR_pos hΔ).le
  have hm := cap_dominated hw hξ hS hd
  have hme : ∀ a v, m a v ≤ e a v := mass_le_exact hw hm
  have hd0 : ∀ a v, 0 ≤ D a v := fun a v =>
    mul_nonneg (pow_nonneg hξ.le _) (sub_nonneg.mpr (hme a v))
  have hk0 : ∀ a v, 0 ≤ kids a v := Aof_nonneg hme hξ.le
  have ht : ∀ v, 0 ≤ S v ∧ S v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  have step (a : PlaneShape) (ha : a.nodes ≤ k) :
      (K).M (D a) ≤ Λ + (K).M (kids a) := by
    let loc (v : V × Fin Δ) := ξ ^ (a.nodes + 1) * (compHat X A U wEnv m a v - m a v)
    have h0 : ∀ v, 0 ≤ loc v := fun v =>
      mul_nonneg (pow_nonneg hξ.le _) (sub_nonneg.mpr (hm a v).2)
    have h1 : ∀ v, 0 ≤ markedP X A U wEnv ξ S (kids a) v := fun v =>
      mul_nonneg hξ.le (sum_nonneg fun C _ => mul_nonneg (mul_nonneg
        (prod_nonneg fun f _ => hw f) (zero_le_one.trans (one_le_invProd ht _)))
        (lsum_nonneg ht (hk0 a) _))
    have hu := (K).M_le_lin (R := D a) h0 h1 zero_le_one zero_le_one
      (fun v => by rw [one_mul, one_mul]; exact comp_deficit hw hξ.le hS hm a v)
    rw [one_mul, one_mul] at hu
    exact hu.trans (add_le_add
      (canonical_local G pf ps U rank hΔ hinj hinjRank hΔ3 hξ hsmall hS hM hd a (hr a ha))
      (hL (kids a) (hk0 a)))
  have branchCost : ∀ a : PlaneShape, a.nodes ≤ k → (K).M (kids a) ≤ (a.nodes:ℝ) * Λ := by
    intro a
    induction a with
    | nil =>
      intro _
      have hz : ∀ v, kids .nil v ≤ 0 := by intro v; simp [kids, Aof, tops]
      simpa only [PlaneShape.nodes, Nat.cast_zero, zero_mul, mul_zero] using
        (K).M_le_site_budget (le_refl (0:ℝ)) hz
    | branch a t ia it =>
      intro h
      rw [PlaneShape.nodes] at h
      have ha : a.nodes ≤ k := by omega
      have ht' : t.nodes ≤ k := by omega
      have hu := (K).M_le_lin (R := kids (.branch a t)) (hd0 a) (hk0 t)
        zero_le_one zero_le_one (fun v => by rw [one_mul, one_mul]; exact (Aof_branch e m ξ a t v).le)
      rw [one_mul, one_mul] at hu
      refine hu.trans ((add_le_add ((step a ha).trans (add_le_add le_rfl (ia ha)))
        (it ht')).trans_eq ?_)
      simp only [PlaneShape.nodes, Nat.cast_add, Nat.cast_one]
      ring
  have hsk := (mem_layer.mp hs).le
  have hsite := le_M_of_mem G pf ps hΔ hinj U (hd0 s) hp
  have hd' : D s p ≤ ((s.nodes:ℝ)+1) * Λ := by
    refine hsite.trans (((step s hsk).trans (add_le_add le_rfl (branchCost s hsk))).trans_eq ?_)
    ring
  have hu := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (ξ⁻¹)^(s.nodes+1) by positivity)
  unfold D at hu
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ.ne', one_pow, one_mul] at hu
  exact hu

/-- Accuracy of the allocation-sensitive coefficient on the canonical
port model; the analytic supersolution and marked-loss assumptions, row
rounding and actual Hybrid witnesses remain compulsory. -/
theorem canonical_query {M L R : ℕ} {ζ γ : ℝ} (hinjRank : Function.Injective rank)
    (hΔ3 : 3 ≤ Δ) (hξ : 0 < ξ) (hη : 0 < η) (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (ht : ∀ f, |G.t f| ≤ 1 / dR Δ)
    (hS : PolymerSupersolution X A U wEnv ξ S)
    (hM : (K).M S ≤ 1 / 8) (hL : PolymerLossProp X A U wEnv ξ S (K).M)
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
  have ho := Polymer.admissible G pf ps rank (G.degree_expand_le pf ps hinj)
    (expand_isLoopless_of_inj G pf ps hinj) hinjRank
  have hw : ∀ f, |(X).t f| ≤ wEnv f := by
    rintro (q | f)
    · simp [WeightedMultigraph.expand, wEnv]
    · exact ht f
  have hw0 : ∀ f : (V × Fin (Δ-1)) ⊕ E, 0 < wEnv f := by
    rintro (q | f)
    · exact zero_lt_one
    · exact div_pos zero_lt_one (dR_pos hΔ)
  exact cap_query_accurate ho hw hw0 hξ hη hS hd hB
    (canonical_propagated G pf ps U p rank hΔ hinj hinjRank hΔ3 hξ hsmall hS hM hL hd hr hp)
    est hm hζ hγ hs hR hy

end Port
end Spine.Retain
end CriticalCounting.Ising
