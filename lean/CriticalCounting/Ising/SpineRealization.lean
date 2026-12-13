import CriticalCounting.Ising.SpineWitness
import CriticalCounting.Ising.SpineMicroGates
import CriticalCounting.Ising.SpineBuilder

/-!
# Joint signed replacement on the concrete retained graph row

The local component uses a real positive-supported sweep. It returns
normalized IDs for the next graph row and one Swap for the signed test.
Only scalar witnesses are claimed here, not an efficient implementation
of real minimization, nor a global recursive telescope.

Integration notes (review): the review found the stated theorems weaker than their description (two major findings), recorded here. Scope (review 2026-12-13). This module handles one positive retained row (s, x) of the canonical port model, with root micro chain Micro.physical … 0 n P, site Emit.readSite G pf ps x 0 1 s and tests graphTests. treeValue t = Device.obs X A wEnv x 0 t · Σ_z π_z·outside_z·avoid(blocked_z, labels t). This is obs at k = 0 (the sign (−1)^{nodes s} is not included), mixed over an arbitrary bounded Positive.Exterior O. O is not the route's frozen exterior π_x, and ψ is any ζ-accurate avoidance oracle. momentAt n is the exact signed numerator of the hybrid law: exact retained root law, children from the pool P. moment_expansion regroups it over main words with one child-ID vector per word (Micro.physical_accepted; only the hm part of Catalogue is used). It is not identified with Retain.mean, SignedRow.suffix/J_n, Inner.target or Post.full. That law-side identity is still open, and 'old signed full sum' means this hybrid moment. component and graph_swap take injective rank, 0 < ξ, Down, Capped, 0 < z s x, Catalogue, Positive.Oracle O ψ ζ and length bounds; graph_swap also takes the pooled floor γ ≤ Σ_{n<NP} rowIntegral n and 2·NP·cost(l,M,ζ) ≤ γ. The proofs run the real greedy picker (Positive.realPick) and decode the samples via SpineWitness.realized. The statements, however, quantify the output existentially (∃ H F d, ∃ p d), and Pool.Swap contains the disjunct b = a. The conclusion of graph_swap therefore follows without the sweep, the Oracle or hs. On the support, a = ΣMoment/ΣQ is a nonnegatively weighted average of treeValue over positive-law candidates (realized), so a two-atom exact convex combination exists, and NP ≥ Δ ≥ 2. The same holds for component when M ≥ 2. As stated, the theorems certify the support property and |b − a| ≤ rowCost only in this weak sense. They do not certify that the greedy outputs achieve it. Restate them with the explicit witnesses p = Pool.prob H and d = unpackTree ∘ sample (tables realPick), keeping the words, before they are used as algorithm statements. What graph_swap does supply is the single-row step of the Catalogue/hm induction: an output row with Σp = 1 whose positive IDs are positive-law candidates. Still open: (i) assembling such rows over all (j, v) and shapes into the next-level Pool/pick and proving Catalogue by induction, together with Packaged buffers (packet u of the sampled words; see SpinePacketWitness.stored_unpack); (ii) composing hQ with canonical_kept (γ = δ/max(1,3·dR·ξ·2^B)); (iii) the law-side identity and an instance of Post.postorder giving the Pool.Hybrid premise of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic. That premise is still trivially satisfiable by R = 0 and est = mean; (iv) the rounding table. The compress docstring ('not evaluated on exponentially many words') and 'compress one actual graph row' are not cost statements; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-realization (sha256 ad7b12fc...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Bundle
open AncestorMask WeightedMultigraph Retain Station Device Proposal PortEvents WalkNorm
open Moves PathMarks

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {L : Local V E} {b : PlaneShape → V → ℝ} {w : E → ℝ}
  {m n : ℕ} {ξ : ℝ}


/-- The supported sweeps can be read through any certified decoder.
The decoder only witnesses the output; it is not a factor of the greedy
comparison and is not evaluated on exponentially many words. -/
private theorem compress {σ Z A T : Type} [Fintype σ] [Nonempty σ]
    [Fintype Z] [DecidableEq A] {N K L l : ℕ} {ζ : ℝ}
    (Y : MarkovForest N σ) (D : Positive.Tests N K L σ A)
    (O : Positive.Exterior Z A) (ψ : Finset A → ℝ)
    (rep : (Fin N → σ) → T) (good : T → Prop) (read : T → ℝ)
    (hread : ∀ u, Y.law u ≠ 0 → prodFactors D.accept u ≠ 0 →
      good (rep u) ∧ Positive.factor D O u = read (rep u))
    (hn : N ≤ l) (hf : (Y.front 0).card = 1)
    (ho : Positive.Oracle O ψ ζ) (M : ℕ) [NeZero M] :
    ∃ (H F : Fin M → ℝ) (d : Fin M → T),
      Positive.Component M l ζ (Y.integral (prodFactors D.accept))
        (Y.integral (fun u => prodFactors D.accept u * read (rep u))) H F ∧
      ∀ i, H i ≠ 0 → good (d i) ∧ F i = read (d i) := by
  classical
  let p := Positive.realPick Y D O ψ M
  let path := Positive.sample Y (Positive.tables Y p) hf
  have hj : Y.integral (Positive.observable D O) =
      Y.integral (fun u => prodFactors D.accept u * read (rep u)) := by
    unfold MarkovForest.integral
    refine sum_congr rfl fun u _ => ?_
    unfold Positive.observable
    by_cases h : Y.law u = 0
    · simp [h]
    by_cases ha : prodFactors D.accept u = 0
    · simp [ha]
    rw [(hread u h ha).2]
  have h := Positive.component Y D O ψ hn hf ho p
    (Positive.real_minimizes Y D O ψ M)
  rw [hj] at h
  exact ⟨_, _, fun i => rep (path i), h,
    fun i hi => hread (path i) (Positive.sample_supported Y hf p i).ne' hi⟩
section Graph
variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ) (s : PlaneShape)
variable (B : ℕ)
variable (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Main" => Physical.chain G pf ps U x hΔ hinj s B z S hv n
local notation "Accept" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B

variable [Fintype ι] [DecidableEq ι] (P : Micro.Pool (arity s) (V × Fin Δ) ι)
  (pick : Fin (arity s) → (V × Fin Δ) → ι → (Retain.Tree (XEdge V E Δ)))

local notation "Gate" => Emit.readSite G pf ps x 0 1 s
local notation "Tape" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0 n P
local notation "Tests" => graphTests (B := B) G pf ps U x rank hΔ ht s n Gate pick
local notation "Word" => Fin ((n+1)*(arity s+1)) → Sym × Option ι

local notation "Cat" => Catalogue (ξ := ξ) G pf ps U rank s B z P pick

local notation "Rep" => unpackTree (B := B) G pf ps x s pick

variable {Z : Type} [Fintype Z] (O : Positive.Exterior Z (V × Fin Δ)) (ψ : Finset (V × Fin Δ) → ℝ)
  {ζ γ : ℝ}

/-- Exterior obstacles are intersected with the real set of labels, not
with a list of child types or a postselected set of signed nonzeros. -/
def treeValue (t : (Retain.Tree (XEdge V E Δ))) : ℝ :=
  Device.obs X A wEnv x 0 t *
    ∑ e, O.π e * O.outside e * avoid (O.blocked e) ((treeRows A x t).image Row.label)

local notation "Read" => treeValue G pf ps x rank O

/-- Exact uncompressed signed numerator with the prescribed child lists.
This integral is the *specification*, not an extra query needed by the sweep. -/
def momentAt (n : ℕ) : ℝ :=
  (Micro.physical G pf ps U x hΔ hinj s B z S hv 0 n P).integral (fun u =>
    prodFactors (graphTests (B := B) G pf ps U x rank hΔ ht s n Gate pick).accept u *
      Read (Rep u))

local notation "Moment" => momentAt G pf ps U x rank hΔ hinj ht s B z S hv P pick O


/-- Equivalently: first choose an accepted parent word, then draw exactly
one child from each actual launching site. This is a specification identity,
not an algorithm that enumerates the vector of children. -/
theorem moment_expansion (hc : Cat) :
    Moment n =
      ∑ q, (Main).law q * (prodFactors (fun i => (Accept i).toFactor) q *
        ∑ k, Micro.childMass P (Micro.rowSites G pf ps x s B 0 n q) k *
          Read (Rep (Micro.pack q (Micro.install
            (Micro.select (Micro.rowSites G pf ps x s B 0 n q)) k)))) :=
  Micro.physical_accepted G pf ps U x rank hΔ hinj s B z S hv 0 n P
    (catalogue_total G pf ps U rank s B z P pick hc) (fun u => Read (Rep u))

/-- The actual augmented line instantiates both channels simultaneously,
with one set of M representatives. -/
theorem component {l : ℕ} (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (ho : Positive.Oracle O ψ ζ) (M : ℕ) [NeZero M] (n : ℕ)
    (hn : (n+1)*(arity s+1) ≤ l) :
    ∃ (H F : Fin M → ℝ) (d : Fin M → (Retain.Tree (XEdge V E Δ))),
      Positive.Component M l ζ (rowIntegral G pf ps U x rank hΔ hinj s B z n) (Moment n) H F ∧
      ∀ i, H i ≠ 0 → (d i ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (d i)) ∧
        F i = Read (d i) := by
  let Y := Micro.physical G pf ps U x hΔ hinj s B z S hv 0 n P
  let D := graphTests (B := B) G pf ps U x rank hΔ ht s n Gate pick
  have hq : Y.integral (prodFactors D.accept) = rowIntegral G pf ps U x rank hΔ hinj s B z n :=
    Micro.physical_denominator G pf ps U x rank hΔ hinj s B z S hv 0 n P
  have hf : (Y.front 0).card = 1 := by
    have hpos : 0 < (n+1)*(arity s+1) := by positivity
    exact le_antisymm (Micro.physical_front G pf ps U x hΔ hinj s B z S hv 0 n 0 P)
      (card_pos.mpr ⟨⟨0,hpos⟩,Y.mem_front_self ⟨0,hpos⟩⟩)
  let ok := fun t : (Retain.Tree (XEdge V E Δ)) => t ∈ candidates X A U x s ∧ 0 < law X A U Law z s x t
  rw [← hq]
  refine compress Y D O ψ Rep ok Read ?_ hn hf ho M
  intro u hu ha
  obtain ⟨hT,hp,he,hs⟩ :=
    realized G pf ps U x rank hΔ hinj ht s B z S hv P pick hr hξ hd hL hb hc u hu ha
  refine ⟨⟨hT,hp⟩,?_⟩
  unfold Positive.factor Positive.outsideValue D treeValue
  rw [hs,he]

local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z

/-- Compress one actual graph row. The output can be installed as an
occurrence at the next level: positive probabilities sum to one and only
reference positive retained candidates. The step starts at the joint
expectation for these specified child lists, not yet at the global mean. -/
theorem graph_swap {l : ℕ} (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (ho : Positive.Oracle O ψ ζ) (M : ℕ) [NeZero M]
    (hn : NP * (arity s+1) ≤ l)
    (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hQ : γ ≤ ∑ n : Fin NP, Q n.val)
    (hs : 2 * (NP * Pool.cost l M ζ) ≤ γ) :
    ∃ (p : Fin NP × Fin M → ℝ) (d : Fin NP × Fin M → (Retain.Tree (XEdge V E Δ))),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, p i ≠ 0 → d i ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (d i)) ∧
      Pool.Swap NP M l ζ γ
        ((∑ n : Fin NP, Moment n.val) / ∑ n : Fin NP, Q n.val)
        (∑ i, p i * Read (d i)) := by
  have hn' (i : Fin NP) : (i.val+1)*(arity s+1) ≤ l :=
    (Nat.mul_le_mul_right _ i.isLt).trans hn
  choose H F d hd' using fun i : Fin NP =>
    component G pf ps U x rank hΔ hinj ht s B z S hv P pick O ψ
      hr hξ hd hL hb hc ho M i.val (hn' i)
  have hC := fun i => (hd' i).1
  obtain ⟨_,_,h0,h1,_⟩ := Pool.pool (NeZero.pos M) hγ hQ
    (fun i => (hC i).1) (fun i => (hC i).2.1)
    (fun i => (Pool.bucket_bound (NeZero.pos M) hζ (hC i).2.2).1)
    (fun i => (Pool.bucket_bound (NeZero.pos M) hζ (hC i).2.2).2) hs
  refine ⟨fun i => Pool.prob H i.1 i.2, fun i => d i.1 i.2,
    fun i => h0 i.1 i.2, ?_, ?_, Positive.pool_change hQ hC ?_⟩
  · rw [Fintype.sum_prod_type]
    exact h1
  · rintro ⟨k,i⟩ hi
    exact ((hd' k).2 i (fun hz => hi (by simp [Pool.prob,hz]))).1
  · rw [Fintype.sum_prod_type]
    apply congrArg (fun a => a - (∑ n : Fin NP, Moment n.val) / ∑ n : Fin NP, Q n.val)
    unfold Pool.value
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    by_cases h : H k i = 0
    · simp [Pool.prob,h]
    · rw [((hd' k).2 i h).2]

end Graph
end CriticalCounting.Ising.Spine.Bundle
