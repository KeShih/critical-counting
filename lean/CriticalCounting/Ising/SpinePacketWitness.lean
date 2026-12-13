import CriticalCounting.Ising.SpinePacketAccepted
import CriticalCounting.Ising.SpineWitness

/-!
# Total bounded packet tests with correctness on physical support

An unused table entry can contain a garbage packet, not the expansion of
any retained tree. The executable guard substitutes idle data for a sign
outside [-1,1]. This bounds every pair test, including those touched only
by a hypothetical comparison in the compressor. No agreement is needed
off the physical support. For a supported accepted word the guard changes
nothing; the packet for the next level is stored before screening.

Integration notes (review). Scope (review 2026-12-13). This module supplies a rational table-driven variant of graphTests that is total and bounded on every symbol, and proves it correct on the physical support. protect/view replace any rational packet with |sign| > 1 by the idle packet zeroSlot. Every compiled pair and unary test is therefore a bounded Bundle.Packet test, including unused or garbage child rows. view_eq shows that the guard changes nothing on realized packets. guards_cast and guards_clear transfer the table to rational arithmetic. guards_clear assumes every raw sign, garbage included, is cleared by D; it is not discharged for ratioW or main signs and is vacuous for D = 0. Packaged requires Stored buffers only at positive child atoms. good_of_catalogue proves Catalogue ∧ Packaged → GoodPool, which unifies the pool premises of SpineWitness (ρ = Live) and SpinePacketAccepted (ρ = True). total_on_support (rational q with q = t and GoodPool) shows that on every nonzero-law word totalTests and graphTests have the same labels and signed product; acceptance is not needed. stored_unpack shows that on supported accepted words the collected parent packet is Stored for unpackTree u: the parent step of a Packaged induction. totalRealized packages this with SpineWitness.realized (obs at k = 0; nonzero signed value not assumed). Recorded items: Supported/hcopy were already closed by SpineWitness.realized, and here they are re-derived through selected under GoodPool. hm and the pool-support premise remain hypotheses inside Catalogue, now together with Packaged. Not stated: the moment, component or graph_swap with totalTests in place of graphTests (equal on support, but no lemma); construction of the next-level buffers from the compressor's sampled words (SpineRealization.graph_swap discards them); the law-side identity; the Pool.Hybrid witnesses of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic; the rounding table; any bit bound. 'Executable guard' and 'no implicit reconstruction or search' describe computable definitions, not costs; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-witness (sha256 0a58cd6e...); rechecked here.
-/
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PacketQ
open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal Device WalkNorm

variable {V E σ ι : Type} [DecidableEq V] {N n K : ℕ}

def protect (p : Data V) : Data V :=
  if |p.sign| ≤ 1 then p else zeroSlot V

theorem protect_bound (p : Data V) : |((protect p).sign : ℝ)| ≤ 1 := by
  unfold protect
  split_ifs with h
  · exact_mod_cast h
  · simp [zeroSlot]

noncomputable def view (p : Data V) : Bundle.Packet V :=
  ⟨(protect p).rows, ((protect p).sign : ℝ), protect_bound p⟩

theorem view_eq {p : Data V} {a : Bundle.Packet V} (h : Realizes p a) : view p = a := by
  have hr : |(p.sign : ℝ)| ≤ 1 := by rw [h.2]; exact a.bound
  have hq : |p.sign| ≤ 1 := by exact_mod_cast hr
  cases a with
  | mk R t ht =>
    obtain ⟨hR,ht'⟩ := h
    simp only [view, protect, if_pos hq, Bundle.Packet.mk.injEq]
    exact ⟨hR,ht'⟩

def guards (r : Fin N → σ → Data V) (i : Fin N) (a : σ) : Data V := protect (r i a)
noncomputable def readBound (r : Fin N → σ → Data V) (i : Fin N) (a : σ) :
    Bundle.Packet V := view (r i a)

theorem guards_cast (r : Fin N → σ → Data V) (j : Fin (N*N+N)) (a b : σ) :
    (factorQ (guards r) j a b : ℝ) = (Bundle.factors (readBound r) j).φ a b :=
  factorQ_cast (guards r) (readBound r) (fun _ _ => ⟨rfl,rfl⟩) j a b

theorem guards_clear (r : Fin N → σ → Data V) {D : ℕ}
    (hd : ∀ i a, Denominators.Clears D ((r i a).sign : ℝ))
    (j : Fin (N*N+N)) (a b : σ) :
    Denominators.Clears D (factorQ (guards r) j a b : ℝ) := by
  refine factorQ_clear (guards r) ?_ j a b
  intro i x
  unfold guards protect
  split_ifs
  · exact hd i x
  · simpa only [zeroSlot, Rat.cast_one] using Denominators.clears_one D

theorem point_tests (read : Fin N → σ → Data V) (ref : Fin N → σ → Bundle.Packet V)
    (accept : Fin K → PairFactor N σ) (ha : ∀ i x, 0 ≤ (accept i).toFactor.φ x)
    (u : Fin N → σ) (h : ∀ i, Realizes (read i (u i)) (ref i (u i))) :
    Positive.labels (Bundle.compile (readBound read) accept ha) u =
      Positive.labels (Bundle.compile ref accept ha) u ∧
    prodFactors (Bundle.compile (readBound read) accept ha).signed u =
      prodFactors (Bundle.compile ref accept ha).signed u := by
  have hh : ∀ i, readBound read i (u i) = ref i (u i) := fun i => view_eq (h i)
  constructor
  · simp only [Positive.labels, Bundle.compile, hh]
  · refine prod_congr rfl (fun k _ => ?_)
    change (Bundle.factors (readBound read) k).toFactor.φ u =
      (Bundle.factors ref k).toFactor.φ u
    unfold Bundle.factors
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Bundle.test, PairFactor.toFactor, hh]
    · simp only [Fin.append_right, Bundle.unary, PairFactor.toFactor, hh]

section Graph

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
  {Δ B : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)
  (s : PlaneShape) (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  (P : Micro.Pool (arity s) (V × Fin Δ) ι)
  (pick : Fin (arity s) → V × Fin Δ → ι → Retain.Tree (XEdge V E Δ))
  (buf : Fin (arity s) → V × Fin Δ → ι → Data (V × Fin Δ))

local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Gate" => Emit.readSite G pf ps x 0 1 s
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Tape" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0 n P
local notation "Tests" => Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B
local notation "Word" => Fin ((n+1)*(arity s+1)) → Sym × Option ι

variable {ξ : ℝ}
local notation "Law" => capLaw A z wEnv ξ B
local notation "Cat" => Bundle.Catalogue (ξ := ξ) G pf ps U rank s B z P pick
local notation "Good" => GoodPool G pf ps U rank s z P pick buf
local notation "Rep" => Bundle.unpackTree (B := B) G pf ps x s pick
local notation "Ref" => Bundle.graphTests (B := B) G pf ps U x rank hΔ ht s n Gate pick

/-- Positive child rows only. Zero-mass atoms are not required to carry
a suppressed placeholder proof of membership. -/
def Packaged : Prop :=
  ∀ (j : Fin (arity s)) v, 0 < z (Bundle.topAt s j.val) v →
    ∀ k, P.prob j v k ≠ 0 → Stored X A wEnv v (pick j v k) (buf j v k)

theorem good_of_catalogue (hc : Cat)
    (hp : Packaged G pf ps rank s z P pick buf) : Good := by
  intro j v h
  rw [Bundle.table_top z s v _ j.isLt] at h
  exact ⟨(hc j v h).1, fun k hk => ⟨((hc j v h).2 k hk).1, hp j v h k hk⟩⟩

noncomputable def totalTests (n : ℕ) :
    Positive.Tests ((n+1)*(arity s+1)) ((n+1)*(n+1)+1+1)
      (((n+1)*(arity s+1))*((n+1)*(arity s+1)) + ((n+1)*(arity s+1)))
      (Sym × Option ι) (V × Fin Δ) :=
  Bundle.compile (readBound (graphReader G pf ps x q s buf n))
    (fun i => Bundle.liftMain (arity s) ι
      (Lift.gates (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i))
    (Bundle.lift_nonneg (arity s) ι _ (Physical.gates_nonneg G pf ps U x rank hΔ s B n))

local notation "Run" => totalTests (B := B) G pf ps U x rank hΔ q s buf n

theorem total_accept (u : Word) :
    prodFactors (Run).accept u =
      prodFactors (fun i => (Tests i).toFactor) (Bundle.mains (arity s) u) := rfl

include hq in
theorem total_on_support (hg : Good) (u : Word) (hu : (Tape).law u ≠ 0) :
    Positive.labels Run u = Positive.labels Ref u ∧
    prodFactors (Run).signed u = prodFactors (Ref).signed u := by
  obtain ⟨_,he⟩ := selected G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf hg u hu
  exact point_tests _ _ _ _ u he

include hq ht in
theorem stored_unpack (hr : Function.Injective rank) (hg : Good) (u : Word)
    (hu : (Tape).law u ≠ 0) (ha : prodFactors (Run).accept u ≠ 0) :
    Stored X A wEnv x (Rep u) (packet G pf ps x q s buf u) := by
  obtain ⟨T,_,hD,hparse,hst⟩ :=
    accepted G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf hr hg u hu ha
  have e : Rep u = T := by
    unfold Bundle.unpackTree
    rw [← hD,hparse]
    rfl
  rw [e]
  exact hst

include hq ht in
/-- The same physical word supplies a positive candidate, a reusable
unscreened packet and the bounded, screened readout for this node. -/
theorem totalRealized (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (hp : Packaged G pf ps rank s z P pick buf)
    (u : Word) (hu : (Tape).law u ≠ 0) (ha : prodFactors (Run).accept u ≠ 0) :
    Rep u ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (Rep u) ∧
    Stored X A wEnv x (Rep u) (packet G pf ps x q s buf u) ∧
    Positive.labels Run u = (treeRows A x (Rep u)).image Row.label ∧
    prodFactors (Run).signed u = Device.obs X A wEnv x 0 (Rep u) := by
  have hg := good_of_catalogue G pf ps U rank s z P pick buf hc hp
  obtain ⟨hcand,hlive,htags,hobs⟩ :=
    Bundle.realized G pf ps U x rank hΔ hinj ht s B z S hv P pick hr hξ hd hL hb hc u hu ha
  obtain ⟨h1,h2⟩ :=
    total_on_support G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf hg u hu
  exact ⟨hcand,hlive,
    stored_unpack G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf hr hg u hu ha,
    h1.trans htags,h2.trans hobs⟩

end Graph
end CriticalCounting.Ising.Spine.PacketQ
