import CriticalCounting.Ising.SpinePacketQ
import CriticalCounting.Ising.SpineAssemble
import CriticalCounting.Ising.SpineMicroActive

/-!
# Compute a packet for a supported accepted compressed word

The executable reader uses a graph word and a table of local packets. It
does not enumerate candidates or call Polymer.ordered. All equalities with
the orientation chosen for the specification occur in proofs. No promise
is made on a rejected word; unused child-table rows are unconstrained.

Integration notes (review). Scope (review 2026-12-13). graphReader and packet are compiled definitions (no #eval). They read a word from its main symbols, rational root signs RationalPort.signQ q (q supplied with hq) and a caller-supplied rational child buffer buf, shifted by 1 + offset s j. They do not enumerate candidates or call Polymer.ordered. collect_point and reader_point restrict collect_cast and reader_ok to the symbols that actually occur. GoodPool is a hypothesis. At every positive table entry it asks for (a) pool normalisation, which is the hm premise of SpineMicroActive.physical_child_live; (b) pool support, i.e. P.prob ≠ 0 → pick ∈ candidates (topAt s j); and (c) Stored buf, i.e. rows = treeRows and sign = ratioW of the picked tree. selected derives SpineAssemble's Bundle.Supported (with ρ = True) and slot-wise Realizes against Bundle.slotReader / readChild pick for every word of nonzero Micro.physical law (owner 0). accepted further assumes the unsigned Lift.gates product is nonzero and rank is injective, and composes Micro.physical_support, Emit.supported, recover, SignedRow.packet_eq and Station.read_program. It concludes that the computed rational packet is Stored for one candidate T ∈ candidates X A U x s, with root edges the decoded edge set and parse(counts, selected IDs) = T.2. Zero signed values are allowed. This states, conditionally on GoodPool, the Emit/Micro/recover composition that SpineAssemble listed as not stated. It does NOT derive hm or the pool-support premise: both, together with Stored, are bundled into GoodPool. SpineMicroGates' open item 'deriving hm and the pool-support premise' therefore remains open, now in the form 'construct P, pick, buf satisfying GoodPool from the retained child laws'. GoodPool's non-vacuity is not shown: it needs a candidate at every positive table entry. Results are pointwise on support. There is no integral identity with SignedRow.suffix / J_n / Q_n and no per-child product step. Off-support words and zero-probability IDs are unconstrained. The link from ratioW to Device.obs and the screen is via graph_candidate, not restated here. Pool.Hybrid for canonical_query / canonical_analytic is not touched. The separately staged SpineWitness.realized derives Supported by the same route from Catalogue (pool normalisation + support + positive retained law, in place of Stored). The two pool hypotheses overlap and should be reconciled by the owner. 'Rational' refers to the data type (ℚ signs, Finset rows); 'executable' is not a runtime claim. This project has no cost model. Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-accepted (checked there as one concatenated unit with SpinePacketQ; split build to be confirmed here); rechecked here.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-accepted (sha256 f90bfd84...); rechecked here.
-/
set_option linter.unusedSectionVars false
open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal Device WalkNorm
variable {V E σ ι : Type} [DecidableEq V] {N n m : ℕ}

/-- Agreement is needed only at symbols that actually occur in this word. -/
theorem collect_point (read : Fin N → σ → Data V) (ref : Fin N → σ → Bundle.Packet V)
    (u : Fin N → σ) (he : ∀ i, Realizes (read i (u i)) (ref i (u i))) :
    (collect read u).rows = Bundle.collected ref u ∧
    ((collect read u).sign : ℝ) = ∏ i, (ref i (u i)).sign := by
  constructor
  · have hh : ∀ i, (read i (u i)).rows = (ref i (u i)).rows := fun i => (he i).1
    simp only [collect, Bundle.collected, hh]
  · simp only [collect, Rat.cast_prod]
    exact prod_congr rfl (fun i _ => (he i).2)

theorem reader_point (entry : Row V) (site : σ → Site V) (sg : σ → ℚ)
    (sign : σ → ℝ) (hs : ∀ a, |sign a| ≤ 1) (hsg : ∀ a, (sg a : ℝ) = sign a)
    (lookup : Fin m → V → ι → Data V) (ref : Fin m → V → ι → Bundle.Packet V)
    (u : Fin ((n+1)*(m+1)) → σ × Option ι)
    (hc : ∀ i : Fin (n+1), ∀ j : Fin m,
      (u (finProdFinEquiv (i,j.succ))).1 = Bundle.mains m u i)
    (h : ∀ i j k, Bundle.active site (Bundle.mains m u) j i →
      (u (finProdFinEquiv (i,j.succ))).2 = some k →
      Realizes (lookup j (site (Bundle.mains m u i)).label k)
        (ref j (site (Bundle.mains m u i)).label k)) (k : Fin ((n+1)*(m+1))) :
    Realizes (reader entry site sg lookup k (u k))
      (Bundle.slotReader entry site sign hs ref k (u k)) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ _).surjective k
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [reader, Bundle.slotReader, Equiv.symm_apply_apply, Fin.cases_zero]
    exact ⟨rfl,hsg _⟩
  · simp only [reader, Bundle.slotReader, Equiv.symm_apply_apply, Fin.cases_succ,
      Bundle.micro, hc i l]
    split_ifs with ha
    · cases hk : (u (finProdFinEquiv (i,l.succ))).2 with
      | none => exact zeroSlot_ok
      | some r => exact h i l r ha hk
    · exact zeroSlot_ok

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

/-- The direct child is shifted once at insertion. Equal IDs at two
distinct sites remain two separate occurrences. -/
def graphReader (n : ℕ) :
    Fin ((n+1)*(arity s+1)) → Sym × Option ι → Data (V × Fin Δ) :=
  reader (stamp (entry x 0 s)) Gate (fun a => RationalPort.signQ q a.1)
    (fun j v k => shift (1 + offset s j.val) (buf j v k))

def packet (u : Word) : Data (V × Fin Δ) :=
  collect (graphReader G pf ps x q s buf n) u

def GoodPool : Prop :=
  ∀ (j : Fin (arity s)) v, 0 < table z s v j.val →
    (∑ k, P.prob j v k) = 1 ∧
    ∀ k, P.prob j v k ≠ 0 →
      pick j v k ∈ candidates X A U v (Bundle.topAt s j.val) ∧
      Stored X A wEnv v (pick j v k) (buf j v k)

local notation "Good" => GoodPool G pf ps U rank s z P pick buf

include hq in
theorem selected (hg : Good) (u : Word) (hu : (Tape).law u ≠ 0) :
    Bundle.Supported (fun _ _ => True) X A U s Gate pick u ∧
    ∀ k, Realizes (graphReader G pf ps x q s buf n k (u k))
      (Bundle.slotReader (stamp (entry x 0 s)) Gate (fun a : Sym => Raw.signed G pf ps a.1)
        (fun a => Raw.signed_bound G pf ps hΔ ht a.1)
        (Bundle.readChild A (Bundle.weight_cap G pf ps ht) s pick) k (u k)) := by
  obtain ⟨hb,hc,_⟩ := Micro.physical_support G pf ps U x hΔ hinj s B z S hv 0 n P u hu
  have hsel : ∀ i j, Bundle.active Gate (Bundle.mains (arity s) u) j i →
      ∃ k, (u (finProdFinEquiv (i,j.succ))).2 = some k ∧
        let v := (Gate (Bundle.mains (arity s) u i)).label
        pick j v k ∈ candidates X A U v (Bundle.topAt s j.val) ∧
        Stored X A wEnv v (pick j v k) (buf j v k) := by
    intro i j h
    let v := (Gate (Bundle.mains (arity s) u i)).label
    have hp : 0 < table z s v j.val :=
      Micro.physical_active_table G pf ps U x hΔ hinj s B z S hv 0 n _ hb i j h
    obtain ⟨k,hk,hm⟩ := Micro.physical_child_live G pf ps U x hΔ hinj s B z S hv 0 n P
      (fun l w hw => (hg l w hw).1) u hu i j h
    exact ⟨k,hk,(hg j v hp).2 k hm⟩
  constructor
  · intro i j h
    obtain ⟨k,hk,hmem,_⟩ := hsel i j h
    exact ⟨k,hk,hmem,trivial⟩
  · refine reader_point _ _ _ _ _ (fun a : Sym => RationalPort.signQ_cast G pf ps q hq a.1)
      _ _ u (fun i j => hc i j.succ) ?_
    intro i j k ha hk
    obtain ⟨l,hl,hm,hs⟩ := hsel i j ha
    have he : l = k := Option.some.inj (hl.symm.trans hk)
    subst l
    exact shift_child (Bundle.weight_cap G pf ps ht)
      ((mem_candidates X A).mp hm).1.2.1 hs (1 + offset s j.val)

include hq ht in
/-- On actual support the stored packet realizes the very candidate parsed
from those IDs. The activation premise uses the unsigned gate, not the
possibly zero signed value. No restriction is imposed on off-support IDs. -/
theorem accepted (hr : Function.Injective rank) (hg : Good) (u : Word)
    (hu : (Tape).law u ≠ 0)
    (ha : prodFactors (fun i => (Tests i).toFactor) (Bundle.mains (arity s) u) ≠ 0) :
    ∃ T ∈ candidates X A U x s,
      T.1 = Polymer.edges (Polymer.decoded (Lift.letters (Bundle.mains (arity s) u))) ∧
      Bundle.parse (PathMarks.counts (Lift.marks (Bundle.mains (arity s) u)))
        (List.ofFn (Bundle.select s Gate pick u)) = some T.2 ∧
      Stored X A wEnv x T (packet G pf ps x q s buf u) := by
  let y := Bundle.mains (arity s) u
  let d := Lift.letters y
  let D := Polymer.edges (Polymer.decoded d)
  let vs := Physical.ports G pf ps d
  let rs := PathMarks.counts (Lift.marks y)
  let hw := Bundle.weight_cap G pf ps ht
  obtain ⟨hb,hcopy,_⟩ := Micro.physical_support G pf ps U x hΔ hinj s B z S hv 0 n P u hu
  obtain ⟨hsum,hx⟩ := Emit.supported G pf ps U x rank hΔ hinj s z S hv y hb ha 0 1
  obtain ⟨hp,he⟩ := selected G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf hg u hu
  have hc := collect_point _ _ u he
  change prodFactors (fun i => (Tests i).toFactor) (Lift.zip d (Lift.marks y)) ≠ 0 at ha
  rw [Lift.gates_zip] at ha
  obtain ⟨hpoly,hord,hlen,hratio⟩ :=
    Bundle.root_word G pf ps U x rank hΔ hinj hr d (right_ne_zero_of_mul ha)
  have heq : vs.length = rs.length := by
    unfold vs rs
    rw [hlen, PathMarks.counts, List.length_ofFn]
  obtain ⟨F,hF,hbatch,_,hparse,C,hd,hchildren⟩ :=
    Bundle.recover hw s vs rs Gate pick u heq hsum hx (fun i j => hcopy i j.succ) hp
  have hT : (⟨D,F⟩ : Retain.Tree (XEdge V E Δ)) ∈ candidates X A U x s := by
    rw [candidates, mem_sigma]
    exact ⟨hpoly, by rw [hord]; exact hF⟩
  have hvalid := ((mem_unmaskedSet X A U s vs F).mp hF).1
  have hroot : Unmasked A X U (A x D) F := by rw [hord]; exact hvalid
  have hprog : SignedRow.packet A s x vs F = program A x ⟨D,F⟩ := by
    rw [show vs = A x D from hord.symm]
    exact SignedRow.packet_eq hT
  have hsites : sites 0 1 s 0 vs (batches F) =
      List.ofFn fun i : Fin n => Gate (Bundle.mains (arity s) u i.castSucc) := by
    rw [hbatch]
    exact hx
  obtain ⟨hwgt,hrows⟩ := Bundle.children_eq hw hvalid 1 C hchildren
  refine ⟨⟨D,F⟩, hT, rfl, hparse, ?_, ?_⟩
  · have hread : emitted Station.reader (program A x ⟨D,F⟩).get = treeRows A x ⟨D,F⟩ :=
      Station.read_program (T := ⟨D,F⟩) hroot
    rw [packet, hc.1, Bundle.packets hd, hrows, ← hsites, ← hread, ← hprog,
      read_tags, SignedRow.packet, tags_cons, tags_append, Finset.insert_union]
  · rw [packet, hc.2, Bundle.signs hd, hwgt]
    exact congrArg (fun y : ℝ => y * F.weight (fun e => (X).t e / wEnv e)) hratio

end Graph
end CriticalCounting.Ising.Spine.PacketQ
