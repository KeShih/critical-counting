import CriticalCounting.Ising.SpinePacketWitness
import CriticalCounting.Ising.SpineRealization

/-!
# Packet-preserving deterministic selection at one graph row

The sample path is the one produced by the specified minimizing picker.
There is no post-hoc choice of a representative, a packet or its mass.
The common front ordering is that of Positive.sample. The tests are
total bounded views of the supplied child data, not tree oracles.

Integration notes (review). Scope (review 2026-12-13). This module restates the one-row compression of SpineRealization with explicit greedy witnesses. graph_swap is universally quantified over pickers p k satisfying Positive.Minimizes for the guarded totalTests at each length, for example Positive.realPick, or Positive.integerPick given a caller-supplied Archive for this kernel. It concludes about the specific output: Weights p = Pool.prob of the accepted masses at sampleAt p, d = unpackTree ∘ sampleAt p and a = packet ∘ sampleAt p. Positive weight implies candidate, positive retained law and Stored(d, a). Pool.Swap(ΣMoment/ΣQ, Σ Weights·treeValue d) holds. Since b is a fixed function of the sweep, the b = a disjunct of Pool.Swap no longer makes the statement sweep-free. With Pool.swap_bound it certifies |b − a| ≤ rowCost for the greedy output; that corollary is not stated. This closes the recorded major of SpineRealization (existential conclusions satisfiable without the sweep) for the guarded test family, and it keeps the next-level packets that Bundle.graph_swap discarded. That is the single-row step of the Catalogue ∧ Packaged induction: hm-style support plus Stored buffers at positive weight. Bundle.graph_swap/component themselves are unchanged and still existential. They are not corollaries of this module, which additionally assumes rational edge weights q = t, buffers buf with Packaged, and Minimizes for totalTests rather than graphTests. Unchanged scope: a is the hybrid moment ΣBundle.momentAt/ΣQ (pool P/pick, arbitrary bounded exterior O, order 0 without (−1)^{nodes s}). It is not identified with Stack.atEntry/Post.full for pool-induced profiles, Retain.mean or J_n. hQ and hs are hypotheses, and γ is not linked to canonical_kept. Output indices use the classical Positive.numbering; only the multiset of outputs is choice-free. Picker types depend on the local DecidableEq instance Micro.symbolEq. pool_same and sample_component duplicate the body of Bundle.graph_swap and the private Bundle.compress. Still open: assembly over (j, v) and shapes into the next-level Pool/pick/buf, and the Catalogue/Packaged induction; the law-side bridge to Post.full; the Pool.Hybrid witnesses of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic; any Archive construction; the rounding table. No cost model exists in this project.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-swap (sha256 19a6699d...; #print lines removed; section option warn.classDefReducibility false added before the local instance attribute); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal Device WalkNorm

variable {M l N : ℕ} [NeZero M] {ζ γ : ℝ}

/-- Pool weights and decoders remain attached to the original pair
(length, sample index); no choice is made at zero mass. -/
theorem pool_same {T : Type} {Q J : Fin N → ℝ} {H F : Pool.Lists N M}
    (decode : Fin N × Fin M → T) (good : T → Prop) (read : T → ℝ)
    (hC : ∀ k, Positive.Component M l ζ (Q k) (J k) (H k) (F k))
    (hG : ∀ k i, H k i ≠ 0 → good (decode (k,i)) ∧ F k i = read (decode (k,i)))
    (hζ : 0 ≤ ζ) (hγ : 0 < γ) (hQ : γ ≤ ∑ k, Q k)
    (hs : 2 * (N * Pool.cost l M ζ) ≤ γ) :
    let p := fun i : Fin N × Fin M => Pool.prob H i.1 i.2
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, p i ≠ 0 → good (decode i)) ∧
    Pool.Swap N M l ζ γ ((∑ k, J k) / ∑ k, Q k) (∑ i, p i * read (decode i)) := by
  obtain ⟨_,_,h0,h1,_⟩ := Pool.pool (NeZero.pos M) hγ hQ
    (fun i => (hC i).1) (fun i => (hC i).2.1)
    (fun i => (Pool.bucket_bound (NeZero.pos M) hζ (hC i).2.2).1)
    (fun i => (Pool.bucket_bound (NeZero.pos M) hζ (hC i).2.2).2) hs
  refine ⟨fun i => h0 i.1 i.2, ?_, ?_, Positive.pool_change hQ hC ?_⟩
  · rw [Fintype.sum_prod_type]
    exact h1
  · rintro ⟨k,i⟩ hi
    exact (hG k i (fun hz => hi (by simp [Pool.prob,hz]))).1
  · rw [Fintype.sum_prod_type]
    apply congrArg (fun a => a - (∑ k, J k) / ∑ k, Q k)
    unfold Pool.value
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    by_cases h : H k i = 0
    · simp [Pool.prob,h]
    · rw [(hG k i h).2]

/-- Any certified minimizing selector, not just a classical real argmin.
The output labels and signed readout use the very same sample path. -/
theorem sample_component {σ Z A T : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype Z] [DecidableEq A] {K L : ℕ}
    (Y : MarkovForest N σ) (D : Positive.Tests N K L σ A)
    (O : Positive.Exterior Z A) (ψ : Finset A → ℝ)
    (rep : (Fin N → σ) → T) (good : T → Prop) (read : T → ℝ)
    (hread : ∀ u, Y.law u ≠ 0 → prodFactors D.accept u ≠ 0 →
      good (rep u) ∧ Positive.factor D O u = read (rep u))
    (hn : N ≤ l) (hf : (Y.front 0).card = 1)
    (ho : Positive.Oracle O ψ ζ) (p : Positive.Picker Y M)
    (hp : Positive.Minimizes Y D O ψ p) :
    let path := Positive.sample Y (Positive.tables Y p) hf
    let H := fun i => prodFactors D.accept (path i)
    let F := fun i => Positive.factor D O (path i)
    Positive.Component M l ζ (Y.integral (prodFactors D.accept))
      (Y.integral (fun u => prodFactors D.accept u * read (rep u))) H F ∧
    ∀ i, H i ≠ 0 → good (rep (path i)) ∧ F i = read (rep (path i)) := by
  classical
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
  have h := Positive.component Y D O ψ hn hf ho p hp
  rw [hj] at h
  exact ⟨h, fun i hi => hread _ (Positive.sample_supported Y hf p i).ne' hi⟩

variable {V E ι : Type} [DecidableEq V] {n : ℕ}
section Graph

set_option warn.classDefReducibility false
attribute [local instance] Micro.symbolEq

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


variable {ξ : ℝ} {Z : Type} [Fintype Z] (O : Positive.Exterior Z (V × Fin Δ))
  (ψ : Finset (V × Fin Δ) → ℝ)

local notation "Law" => capLaw A z wEnv ξ B
local notation "Cat" => Bundle.Catalogue (ξ := ξ) G pf ps U rank s B z P pick
local notation "DataOK" => Packaged G pf ps rank s z P pick buf
local notation "Rep" => Bundle.unpackTree (B := B) G pf ps x s pick
local notation "Out" => packet (B := B) G pf ps x q s buf
local notation "Read" => Bundle.treeValue G pf ps x rank O
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z
local notation "Moment" => Bundle.momentAt G pf ps U x rank hΔ hinj ht s B z S hv P pick O
local notation "Run" => totalTests (B := B) G pf ps U x rank hΔ q s buf n
local notation "Trace" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0

theorem front_one (n : ℕ) :
    ((Trace n P).front 0).card = 1 := by
  have hpos : 0 < (n+1)*(arity s+1) := by positivity
  exact le_antisymm (Micro.physical_front G pf ps U x hΔ hinj s B z S hv 0 n 0 P)
    (card_pos.mpr ⟨⟨0,hpos⟩,(Trace n P).mem_front_self ⟨0,hpos⟩⟩)

local notation "Front" => front_one (B := B) G pf ps U x hΔ hinj s z S hv P

include hq in
/-- One fixed length; both candidate and rational packet are read from
the prescribed minimizing selector and the same sampled ID. -/
theorem component (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (hdp : DataOK) (ho : Positive.Oracle O ψ ζ)
    (hn : (n+1)*(arity s+1) ≤ l)
    (p : Positive.Picker Tape M) (hp : Positive.Minimizes Tape Run O ψ p) :
    let path := Positive.sample Tape (Positive.tables Tape p) (Front n)
    let H := fun i => prodFactors (Run).accept (path i)
    let F := fun i => Positive.factor Run O (path i)
    Positive.Component M l ζ (Q n) (Moment n) H F ∧
    ∀ i, H i ≠ 0 →
      (Rep (path i) ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (Rep (path i)) ∧
        Stored X A wEnv x (Rep (path i)) (Out (path i))) ∧ F i = Read (Rep (path i)) := by
  let w := fun u : Word => (Rep u, Out u)
  let ok := fun d : Retain.Tree (XEdge V E Δ) × Data (V × Fin Δ) =>
    d.1 ∈ candidates X A U x s ∧ 0 < law X A U Law z s x d.1 ∧ Stored X A wEnv x d.1 d.2
  have hvw : ∀ u : Word, (Tape).law u ≠ 0 → prodFactors (Run).accept u ≠ 0 →
      ok (w u) ∧ Positive.factor Run O u = Read (w u).1 := by
    intro u hu ha
    obtain ⟨hT,hp',hs,he,hv'⟩ :=
      totalRealized G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf
        hr hξ hd hL hb hc hdp u hu ha
    refine ⟨⟨hT,hp',hs⟩,?_⟩
    unfold Positive.factor Positive.outsideValue Bundle.treeValue
    rw [hv',he]
  have hden : (Tape).integral (prodFactors (Run).accept) = Q n :=
    Micro.physical_denominator G pf ps U x rank hΔ hinj s B z S hv 0 n P
  have h := sample_component Tape Run O ψ w ok (fun d => Read d.1) hvw hn (Front n) ho p hp
  rw [hden] at h
  exact h

local notation "Ds" => totalTests (B := B) G pf ps U x rank hΔ q s buf
local notation "Index" => Fin NP × Fin M

/-- The actual sample schedule, with one shape-indexed path per length.
Only the proof-side numeral ordering comes from Positive.numbering. -/
def sampleAt (p : (k : Fin NP) → Positive.Picker (Trace k.val P) M)
    (k : Fin NP) :=
  Positive.sample (Trace k.val P) (Positive.tables (Trace k.val P) (p k)) (Front k.val)

local notation "Path" => sampleAt (B := B) G pf ps U x hΔ hinj s z S hv P

def probabilities (p : (k : Fin NP) → Positive.Picker (Trace k.val P) M) (i : Index) : ℝ :=
  Pool.prob (fun k j => prodFactors (Ds k.val).accept (Path p k j)) i.1 i.2

local notation "Weights" => probabilities (B := B) G pf ps U x rank hΔ hinj q s z S hv P buf

include hq in
/-- No division per length. For each nonzero output ID the positive
candidate and packet are for that same sampled word. This stronger
interface is valid also for Positive.integerPick with a valid Archive. -/
theorem graph_swap (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (hdp : DataOK) (ho : Positive.Oracle O ψ ζ)
    (p : (k : Fin NP) → Positive.Picker (Trace k.val P) M)
    (hp : ∀ k, Positive.Minimizes (Trace k.val P) (Ds k.val) O ψ (p k))
    (hn : NP * (arity s+1) ≤ l)
    (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hQ : γ ≤ ∑ k : Fin NP, Q k.val)
    (hs : 2 * (NP * Pool.cost l M ζ) ≤ γ) :
    let d := fun i : Index => Rep (Path p i.1 i.2)
    let a := fun i : Index => Out (Path p i.1 i.2)
    (∀ i, 0 ≤ Weights p i) ∧ (∑ i, Weights p i) = 1 ∧
    (∀ i, Weights p i ≠ 0 → d i ∈ candidates X A U x s ∧
      0 < law X A U Law z s x (d i) ∧ Stored X A wEnv x (d i) (a i)) ∧
    Pool.Swap NP M l ζ γ
      ((∑ k : Fin NP, Moment k.val) / ∑ k : Fin NP, Q k.val)
      (∑ i, Weights p i * Read (d i)) := by
  let H : Pool.Lists NP M := fun k i => prodFactors (Ds k.val).accept (Path p k i)
  let F : Pool.Lists NP M := fun k i => Positive.factor (Ds k.val) O (Path p k i)
  let w := fun i : Index => (Rep (Path p i.1 i.2), Out (Path p i.1 i.2))
  let ok := fun d : Retain.Tree (XEdge V E Δ) × Data (V × Fin Δ) =>
    d.1 ∈ candidates X A U x s ∧ 0 < law X A U Law z s x d.1 ∧ Stored X A wEnv x d.1 d.2
  have hn' (k : Fin NP) : (k.val+1)*(arity s+1) ≤ l :=
    (Nat.mul_le_mul_right _ k.isLt).trans hn
  have h := fun k : Fin NP =>
    component G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf O ψ
      hr hξ hd hL hb hc hdp ho (hn' k) (p k) (hp k)
  exact pool_same («Q» := fun k : Fin NP => Q k.val) (J := fun k => Moment k.val)
    (H := H) (F := F) w ok (fun d => Read d.1)
    (fun k => (h k).1) (fun k => (h k).2) hζ hγ hQ hs

end Graph
end CriticalCounting.Ising.Spine.PacketQ
