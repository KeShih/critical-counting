import CriticalCounting.Ising.SpineAssemble
import CriticalCounting.Ising.SpineMicroActive

/-!
# Positive retained representatives from actual physical micro-slots

On every nonzero-support accepted micro path, selecting by occurrence and
parsing the actual count vector gives the unique ordered child forest. All
positive child probabilities remain inside the support of the original child
law; this property is preserved at the parent, including a signed or masked
zero observable. There is no rejection by the signed tests.

Integration notes (review). Scope (review 2026-12-13). `realized` concerns one word u of the root micro chain Micro.physical … 0 n P, with site Emit.readSite G pf ps x 0 1 s. Its hypotheses are: injective rank, 0 < ξ, Down X A U (capLaw A z wEnv ξ B) z, Capped (capLaw …) ξ wEnv, 0 < z s x, and `Catalogue`. If u has nonzero law and the lifted unsigned acceptance product (raw checks and terminal factor) is nonzero, then unpackTree u lies in candidates X A U x s. It also has strictly positive retained law Retain.law X A U (capLaw …) z s x, its tree-row labels equal Positive.labels, and the signed product equals Device.obs X A wEnv x 0 (unpackTree u). This is obs at k = 0, so (−1)^{nodes s} must be reattached. Zero signed values are kept, and the signed factors are not used to reach the other conclusions. Inside the proof, SpineAssemble's `Supported` premise is derived with ρ = Live (positive retained child law). The derivation composes Micro.physical_support, Micro.physical_active_table, Micro.physical_child_live and Emit.supported with graph_candidate, and it uses the Micro/Bundle `mains`/`active` identification definitionally. This closes SpineAssemble's open item 'composition with the Emit/Micro support lemmas' and the MicroActive bridge item. It also adds the parent-positivity step (`parent_pos`, `paid_path`; the latter uses the terminal factor). The weight-bearing hypothesis is `Catalogue`, which has two parts. First, wherever z (topAt s j) v > 0 the pool row sums to 1; this is MicroActive's hm, via `catalogue_total`/`table_top`. Second, every ID of nonzero probability picks a candidate of shape topAt s j at v with strictly positive retained law. This is the pool-support premise recorded open in SpineMicroLaw/SpineMicroActive/SpineMicroFibre, with ρ = positive law, and here it is assumed, not derived. The sentence 'All positive child probabilities remain inside the support of the original child law' in the header describes this hypothesis, not a result. Catalogue is satisfiable, for example by enumerating the finite candidate set with prob = the exact retained child law, which sums to 1 under Down and Capped when z > 0. No Lean witness is given, and nothing ties P and pick to the paper's generated positive child lists. The theorem is a support statement for one word. It says nothing about the frequency of unpackTree u under the chain, states no integral, and does not touch Pool.Hybrid. Still open: (i) constructing ι, P and pick from the previous level's lists and proving Catalogue for them; `realized` is the parent step of that induction, but the list-construction support lemma is missing. (ii) The law-side identity: integrating graphTests against Micro.physical with Catalogue pools gives a hybrid of the pool laws, not Retain.mean, unless P is the exact child law. (iii) The Pool.Hybrid witnesses of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic: the Swap chain, the identification of Q and J with Q_{a,x} and N_x, and the floor γ against kept_cap. (iv) The rounding table (Down, pre − z ≤ 2^-B). Overlap: SpinePacketAccepted.selected/accepted prove the same support composition under the parallel premise GoodPool (hm, candidate inclusion and Stored buffers, ρ = True). The two pool premises should be unified, for example as Catalogue ∧ Stored. 'No unbounded search' and the fallback remark in `unpackTree` are not cost statements. That fallback is reached only off the accepted support, and 'zero mass in the output' is not proved here. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-witness (sha256 fcacf9b2...); rechecked here.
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

def Live (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (L : Local V E) (b : PlaneShape → V → ℝ) (v : V) (T : Retain.Tree E) : Prop :=
  0 < Retain.law H ord W L b (PlaneShape.erase T.2) v T

theorem table_top (b : PlaneShape → V → ℝ) (s : PlaneShape) (v : V)
    (j : ℕ) (hj : j < arity s) :
    table b s v j = b (topAt s j) v := by
  induction s generalizing j with
  | nil => simp [arity] at hj
  | branch a t _ ih =>
    cases j with
    | zero => simp [topAt, table, tops]
    | succ j =>
      simpa only [topAt, table, tops, List.getElem?_cons_succ] using
        ih j (by simpa [arity] using hj)

theorem direct_pos {vs : List V} {F : CycleForest E} (hu : Unmasked ord H W vs F)
    (hp : ValidParts (Live H ord W L b) vs F) :
    0 < SignedRow.childLaw H ord W L b vs F := by
  induction F generalizing vs with
  | nil => cases vs <;> simp [SignedRow.childLaw]
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [SignedRow.childLaw]
      apply ih hu
      intro j t w ht hw
      exact hp j t w (by rw [parts]; exact ht) (by rw [starts]; exact hw)
  | cons D K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [SignedRow.childLaw]
      refine mul_pos (hp 0 ⟨D,K⟩ v rfl rfl) (ih hu.2.2 ?_)
      intro j t w ht hw
      exact hp (j+1) t w (by simpa [parts] using ht) (by simpa [starts] using hw)

theorem parent_pos {B : ℕ} {s : PlaneShape} {v : V} {T : Retain.Tree E}
    (hw : ∀ f, 0 < w f) (hξ : 0 < ξ)
    (hd : Down H ord W (capLaw ord b w ξ B) b)
    (hL : Capped (capLaw ord b w ξ B) ξ w) (hb : 0 < b s v)
    (hT : T ∈ candidates H ord W v s)
    (hp : ValidParts (Live H ord W (capLaw ord b w ξ B) b) (ord v T.1) T.2)
    (hpaid : 0 < paid (arity s) B (table b s) (ord v T.1) (batches T.2) 0 0) :
    0 < Retain.law H ord W (capLaw ord b w ξ B) b s v T := by
  have hl := direct_pos ((mem_candidates H ord).mp hT).1.2.1 hp
  have hpre := hb.trans_le (hd s v).2
  apply pos_of_mul_pos_right _ hpre.le
  rw [SignedRow.paid_mass hd hL hb hT]
  exact mul_pos (mul_pos (mul_pos hξ (prod_pos fun e _ => hw e))
    (mul_pos (by positivity) hpaid)) hl

theorem paid_positive {B : ℕ} (z : V → ℕ → ℝ) (S : V → ℝ) (hv : ∀ v, Batch.Valid (z v) (S v))
    (y : Fin (n+1) → V) (a : Fin (n+1) → Mark m B)
    (hw : PathMarks.weight z y (Batch.encode m B 0 0) a ≠ 0)
    (he : terminal (a (Fin.last n)).1 ≠ 0) :
    0 < paid m B z (PathMarks.labels y) (counts a) 0 0 := by
  have h0 (r : Fin (n+1) → Mark m B) :
      0 ≤ PathMarks.weight z y (Batch.encode m B 0 0) r :=
    prod_nonneg fun _ _ => tick_nonneg z S hv _ _ _
  rw [← sum_paid m B z y (counts a) (by simp [counts, PathMarks.labels])]
  refine sum_pos' (fun r _ => mul_nonneg (h0 r) ?_) ?_
  · rw [PathMarks.payoff]
    exact mul_nonneg (terminal_bound _).1 (by split <;> norm_num)
  refine ⟨a,mem_univ _,mul_pos (lt_of_le_of_ne (h0 a) (Ne.symm hw)) ?_⟩
  rw [PathMarks.payoff, if_pos rfl, mul_one]
  exact lt_of_le_of_ne (terminal_bound _).1 (Ne.symm he)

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

/-- The very allocation carried by an accepted and supported main word
has strictly positive paid weight. This excludes dead rows without looking
at any signed factor, even when the signed contribution is zero. -/
theorem paid_path (u : Fin (n+1) → Sym)
    (hw : (Main).law u ≠ 0)
    (ha : prodFactors (fun i => (Accept i).toFactor) u ≠ 0) :
    0 < paid (arity s) B (table z s) (Physical.ports G pf ps (Lift.letters u))
      (counts (Lift.marks u)) 0 0 := by
  let q := Lift.letters u
  let a := Lift.marks u
  change prodFactors (fun i => (Accept i).toFactor) (Lift.zip q a) ≠ 0 at ha
  rw [Lift.gates_zip] at ha
  obtain ⟨y,hy,he⟩ := Physical.clean G pf ps U x rank hΔ n q (right_ne_zero_of_mul ha)
  change (Lift.chain (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps)
    (table z s) S hv (arity s) B).law (Lift.zip q a) ≠ 0 at hw
  rw [Lift.law_zip (Raw.tape G pf ps U x hΔ hinj n) (Physical.tag G pf ps)
    (table z s) S hv rfl q a y hy] at hw
  have hp := paid_positive (table z s) S hv y a
    (right_ne_zero_of_mul hw) (left_ne_zero_of_mul ha)
  rw [he] at hp
  exact hp

variable [Fintype ι] [DecidableEq ι] (P : Micro.Pool (arity s) (V × Fin Δ) ι)
  (pick : Fin (arity s) → (V × Fin Δ) → ι → (Retain.Tree (XEdge V E Δ)))

local notation "Gate" => Emit.readSite G pf ps x 0 1 s
local notation "Tape" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0 n P
local notation "Tests" => graphTests (B := B) G pf ps U x rank hΔ ht s n Gate pick
local notation "Word" => Fin ((n+1)*(arity s+1)) → Sym × Option ι

/-- A finite child catalogue. No conditions are imposed at an unused,
zero-mass row. Duplicate decoded candidates may have distinct IDs. -/
def Catalogue : Prop :=
  ∀ (j : Fin (arity s)) (v : V × Fin Δ), 0 < z (topAt s j.val) v →
    (∑ k, P.prob j v k) = 1 ∧
    ∀ k, P.prob j v k ≠ 0 →
      pick j v k ∈ candidates X A U v (topAt s j.val) ∧
      0 < law X A U Law z (topAt s j.val) v (pick j v k)

local notation "Cat" => Catalogue (ξ := ξ) G pf ps U rank s B z P pick

/-- The actual position-wise table consumed by the transition kernel has
mass one exactly where required by a positive launch. -/
theorem catalogue_total (hc : Cat) (j : Fin (arity s)) (v : V × Fin Δ)
    (h : 0 < table z s v j.val) : ∑ k, P.prob j v k = 1 := by
  rw [table_top z s v _ j.isLt] at h
  exact (hc j v h).1

/-- No unbounded search is used to recover a representative. The fallback
only affects dead/rejected words, which have zero mass in the output. -/
def unpackTree (u : Word) : (Retain.Tree (XEdge V E Δ)) :=
  ⟨Polymer.edges (Polymer.decoded (Lift.letters (mains (arity s) u))),
    (parse (counts (Lift.marks (mains (arity s) u)))
      (List.ofFn (select s Gate pick u))).getD .nil⟩

local notation "Rep" => unpackTree (B := B) G pf ps x s pick

/-- Full local graph interpretation on the support of the actual micro
chain. The same retained tree witnesses the candidate, positive normalized
mass, exterior labels, and the signed observation. -/
theorem realized (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (u : Word) (hu : (Tape).law u ≠ 0)
    (ha : prodFactors (Tests).accept u ≠ 0) :
    Rep u ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (Rep u) ∧
    Positive.labels Tests u = (treeRows A x (Rep u)).image Row.label ∧
    prodFactors (Tests).signed u = Device.obs X A wEnv x 0 (Rep u) := by
  obtain ⟨hmain,hcopy,_⟩ := Micro.physical_support G pf ps U x hΔ hinj s B z S hv 0 n P u hu
  have hacc := ha
  rw [graph_accept] at hacc
  obtain ⟨hsum,hx⟩ := Emit.supported G pf ps U x rank hΔ hinj s z S hv
    (mains (arity s) u) hmain hacc 0 1
  have hp : Supported (Live X A U Law z) X A U s Gate pick u := by
    intro i j hi
    let v := (Gate (mains (arity s) u i)).label
    have hpos : 0 < table z s v j.val :=
      Micro.physical_active_table G pf ps U x hΔ hinj s B z S hv 0 n _ hmain i j hi
    rw [table_top z s v _ j.isLt] at hpos
    obtain ⟨k,hk,hk'⟩ := Micro.physical_child_live G pf ps U x hΔ hinj s B z S hv 0 n P
      (catalogue_total G pf ps U rank s B z P pick hc) u hu i j hi
    obtain ⟨hmem,hmass⟩ := (hc j v hpos).2 k hk'
    refine ⟨k,hk,hmem,?_⟩
    change Live X A U Law z v (pick j v k)
    rw [Live, ((mem_candidates X A).mp hmem).2]
    exact hmass
  obtain ⟨T,hT,hD,hbatches,hgood,hparse,htags,hobs⟩ :=
    graph_candidate G pf ps U x rank hΔ hinj ht s hr Gate pick u ha hsum hx
      (fun i j => hcopy i j.succ) hp
  have hrep : Rep u = T := by
    unfold unpackTree
    rw [← hD,hparse]
    rfl
  rw [hrep]
  refine ⟨hT,?_,htags,hobs⟩
  have hw : ∀ f : XEdge V E Δ, 0 < wEnv f := by
    rintro (q | f)
    · exact zero_lt_one
    · exact div_pos zero_lt_one (dR_pos hΔ)
  apply parent_pos hw hξ hd hL hb hT hgood
  let q := Lift.letters (mains (arity s) u)
  let a := Lift.marks (mains (arity s) u)
  have hpaid := paid_path G pf ps U x rank hΔ hinj s B z S hv
    (mains (arity s) u) hmain hacc
  change prodFactors (fun i => (Accept i).toFactor) (Lift.zip q a) ≠ 0 at hacc
  rw [Lift.gates_zip] at hacc
  have hord := (root_word G pf ps U x rank hΔ hinj hr q (right_ne_zero_of_mul hacc)).2.1
  rw [hD,hord,hbatches]
  exact hpaid

end Graph
end CriticalCounting.Ising.Spine.Bundle

