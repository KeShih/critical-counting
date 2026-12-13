import CriticalCounting.Ising.SpinePacketSwap
import CriticalCounting.Ising.SpineRootID
import CriticalCounting.Ising.SpinePathPay
import CriticalCounting.Ising.SpinePacketBounds
import CriticalCounting.Ising.SpinePacketWitness

/-!
# Total signed pair entries and bounded stored data

A deterministic size/scale check on the finite record itself handles
untrusted dummy cells. It uses neither masses nor a tree decoder, and
it retains all valid records. This is separate from the graph's own
acceptance tests. There is no signed postselection.

Integration notes (review). Scope (review 2026-12-13). Part 1. Fits D k d checks four things: row count ≤ k·|V×Fin Δ|; Bounds 0 1 k on the stamped rows; |sign| ≤ 1; and an integral sign·D (via RationalPort.scaled). tidy replaces any non-fitting record by zeroSlot. stored_fits shows that a record Stored for a candidate of shape s fits at signScale q k = (TapeInt.den q)^k for every k ≥ s.nodes+1. It combines stored_card, stored_clear, rows_bounds and abs_ratioW_le, so the sign magnitude, the stamp bounds and the one-D-for-all-slots items left open in SpinePacketBounds are closed. clean_valid shows that cleaning child buffers at the parent budget s.nodes+1 preserves Packaged ('retains all valid records' means records Stored for a candidate at positive child atoms). all_signs and graph_signedInt show that every sign the cleaned graphReader can emit is cleared by D = signScale q (s.nodes+1) > 0, on every symbol, including root dart signs, garbage and zero-mass cells. Every compiled pair or unary entry of totalTests over the cleaned buffers is therefore an integer of absolute value ≤ D after scaling by D. This discharges SpinePacketWitness.guards_clear's D hypothesis for the cleaned reader. Clearing is per entry (a product of factors needs D^#factors), and graph_signedInt is not wired into any Archive or BinaryGram cell. Part 2. raw_component is PacketQ.component over the cleaned buffers, transported by RootID.transport to the literal root row u = Positive.tables Tape p (rootAt n (arity s)) none. direct_graph pools all lengths k < |V×Fin Δ| for any picker family p with Minimizes for totalTests over cleanBuf (not over buf, so it is neither a corollary of nor a premise for PacketQ.graph_swap). Its weights are r = PathPay.prob(PathPay.weights u), with denominator payDen ≤ max 1 (NP·M·2^B(Δ−1)!). It proves: Σ r = 1; every output readPackets = tidy ∘ packet Fits; at r i ≠ 0 the decoded tree d i = unpackTree(u i) is a candidate with positive capped law and Stored(d i, a i); and Pool.Swap(ΣmomentAt/ΣrowIntegral, Σ r i·treeValue(d i)). It thereby states, for root rows of a minimizing picker, the PathPay ↔ Pool.prob bridge that SpinePathPay recorded as missing. The readout b uses proof-only decoded trees and a real exterior O. The computed-factor form (F = Read(d), proved in raw_component) is not exported, and a i.sign is not linked to Device.obs. Boundary: hu ties u to the noncomputable reference tables, not to the compiled archive. The end-to-end corollary for view d (Packed.stored …) r none is a short composition (p k := Packed.padded … with padded_minimizes, Packed.root with RootID.ancestor and front_one, then direct_graph). With it, 'padded rows = integerPick rows' (SpineRootID) becomes unnecessary, but the composition is not stated. Still open: a Positive.Archive for this kernel (pair-factor premises of BinaryGram.rows, dom), Oracle O ψ ζ, hQ/hs and the γ link, dead rows, the dependence of outputs on O/ψ, assembly over (j, v) into the next level's Pool/pick/buf (the conclusion has the shape of one Catalogue ∧ Packaged row with ι := Fin NP × Fin M), the shape induction, and Pool.Hybrid for canonical_query. top_nodes duplicates Route.top_lt. raw_component and direct_graph repeat the bodies of component and graph_swap. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-table (sha256 0de02512...; 16 #print lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Retain PortEvents Proposal Station Device WalkNorm
open Denominators
variable {V E σ ι : Type} [DecidableEq V] {N m n : ℕ}

/-- Total budget for one stored entry. The width bound is on stamped rows,
not strings. Bounds stores a local half-open preorder interval. -/
def Fits [Fintype V] (D k : ℕ) (d : Data V) : Prop :=
  d.rows.card ≤ k * Fintype.card V ∧ Bounds 0 1 k d.rows ∧ |d.sign| ≤ 1 ∧
    d.sign * D = (RationalPort.scaled D d.sign : ℚ)

instance decideFits [Fintype V] (D k : ℕ) (d : Data V) : Decidable (Fits D k d) := by
  unfold Fits Bounds
  infer_instance

def tidy [Fintype V] (D k : ℕ) (d : Data V) : Data V :=
  if Fits D k d then d else zeroSlot V

theorem scaled_eq {D : ℕ} {x : ℚ} (h : Clears D (x : ℝ)) :
    x * D = (RationalPort.scaled D x : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, RationalPort.scaled_cast h]

theorem fits_zero [Fintype V] (D k : ℕ) : Fits D k (zeroSlot V) := by
  refine ⟨by simp [zeroSlot], by simp [Bounds,zeroSlot], by simp [zeroSlot], scaled_eq ?_⟩
  simpa only [zeroSlot,Rat.cast_one] using clears_one D

theorem fits_tidy [Fintype V] (D k : ℕ) (d : Data V) : Fits D k (tidy D k d) := by
  unfold tidy
  split_ifs with h
  · exact h
  · exact fits_zero D k

theorem fits_clear [Fintype V] {D k : ℕ} {d : Data V} (h : Fits D k d) :
    Clears D (d.sign : ℝ) := by
  refine ⟨RationalPort.scaled D d.sign,?_⟩
  have he := congrArg (fun x : ℚ => (x : ℝ)) h.2.2.2
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using he

theorem reader_scale {D : ℕ} (entry : Row V) (site : σ → Site V) (sg : σ → ℚ)
    (vals : Fin m → V → ι → Data V)
    (hm : ∀ a, Clears D (sg a : ℝ)) (hv : ∀ j v l, Clears D ((vals j v l).sign : ℝ))
    (k : Fin ((n+1)*(m+1))) (u : σ × Option ι) :
    Clears D ((reader entry site sg vals k u).sign : ℝ) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (n+1) × Fin (m+1) ≃ _).surjective k
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [reader, Equiv.symm_apply_apply, Fin.cases_zero]
    exact hm _
  · have he : Clears D ((zeroSlot V).sign : ℝ) := by
      simpa only [zeroSlot, Rat.cast_one] using clears_one D
    simp only [reader, Equiv.symm_apply_apply, Fin.cases_succ]
    split_ifs
    · cases h : u.2 with
      | none => exact he
      | some a => exact hv _ _ _
    · exact he

def signedInt (D : ℕ) (r : Fin N → σ → Data V) (i : Fin (N*N+N)) (a b : σ) : ℤ :=
  RationalPort.scaled D (factorQ (guards r) i a b)

theorem signedInt_exact {D : ℕ} (r : Fin N → σ → Data V)
    (h : ∀ i a, Clears D ((r i a).sign : ℝ)) (i : Fin (N*N+N)) (a b : σ) :
    (signedInt D r i a b : ℝ) = (Bundle.factors (readBound r) i).φ a b * D ∧
    |signedInt D r i a b| ≤ (D : ℤ) := by
  have he : (signedInt D r i a b : ℝ) = (Bundle.factors (readBound r) i).φ a b * D := by
    rw [signedInt, RationalPort.scaled_cast (guards_clear r h i a b), guards_cast]
  refine ⟨he,?_⟩
  have hb : |(signedInt D r i a b : ℝ)| ≤ (D : ℝ) := by
    have hd : |(D : ℝ)| = D := abs_of_nonneg (Nat.cast_nonneg D)
    rw [he, abs_mul, hd]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((Bundle.factors (readBound r) i).abs_le a b)
  exact_mod_cast hb

variable [Fintype V] [Fintype E] [DecidableEq E] {Δ B : ℕ}
  (G : WeightedMultigraph V E) (pf ps : E → Fin Δ) (rank : XDart V E Δ → ℕ)
  (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)

def signScale (k : ℕ) := (TapeInt.den q) ^ k

theorem scale_pos (k : ℕ) : 0 < signScale q k := pow_pos (TapeInt.den_pos q) _

theorem scale_bound (k : ℕ) :
    signScale q k ≤ 2 ^ ((∑ e, (q e).den.size) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (TapeInt.den_le q) k

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Port" => V × Fin Δ

include hinj ht hq in
theorem stored_fits (hr : Function.Injective rank)
    {s : PlaneShape} {v : Port} {U : Finset (Port)}
    {T : Retain.Tree (XEdge V E Δ)} {d : Data (Port)}
    (hc : T ∈ candidates X A U v s) (h : Stored X A wEnv v T d)
    {k : ℕ} (hk : s.nodes+1 ≤ k) : Fits (signScale q k) k d := by
  refine ⟨(stored_card G pf ps rank hinj hr hc h).trans (Nat.mul_le_mul_right _ hk),
    ?_,?_,scaled_eq (clears_dvd (stored_clear G pf ps rank q hq hc h)
      (pow_dvd_pow _ hk))⟩
  · have hs := ((mem_candidates X A).mp hc).1.2.2
    rw [h.1,treeRows]
    intro a ha
    rcases mem_insert.mp ha with he | he
    · subst a
      refine ⟨Or.inl rfl,le_rfl,Nat.le_add_right _ _,?_⟩
      change 1 + T.2.size ≤ k
      omega
    · obtain ⟨ho,hl,hh,he'⟩ := rows_bounds A 0 1 (A v T.1) T.2 a he
      exact ⟨by omega,hl,hh,by omega⟩
  · have he : |(d.sign : ℝ)| ≤ 1 := by
      rw [h.2]
      exact Device.abs_ratioW_le X (Bundle.weight_cap G pf ps ht) T
    exact_mod_cast he

theorem top_nodes (s : PlaneShape) (j : ℕ) (h : j < arity s) :
    (Bundle.topAt s j).nodes + 1 ≤ s.nodes := by
  induction s generalizing j with
  | nil => simp [arity] at h
  | branch a b _ ih =>
    cases j with
    | zero =>
      change a.nodes + 1 ≤ a.nodes + b.nodes + 1
      omega
    | succ j =>
      have he : Bundle.topAt (.branch a b) (j+1) = Bundle.topAt b j := by
        simp only [Bundle.topAt, tops, List.getElem?_cons_succ]
      rw [he,PlaneShape.nodes]
      have := ih j (by simpa [arity] using h)
      omega

variable (s : PlaneShape)
variable (buf : Fin (arity s) → (V × Fin Δ) → ι → Data (V × Fin Δ))

/-- Same bound for all direct children, independent of their order.
No access to a real-valued table or a zero-mass oracle is required. -/
def cleanBuf (qt : E → ℚ) (t : PlaneShape) (c : Fin (arity t) → (Port) → ι → Data (Port))
    (j : Fin (arity t)) (v : Port) (i : ι) : Data (Port) :=
  tidy (V := V × Fin Δ) (signScale qt (t.nodes+1)) (t.nodes+1) (c j v i)

local notation "Clean" => cleanBuf (V := V) (E := E) (Δ := Δ) (ι := ι) q s buf

include hinj ht hq in
theorem clean_valid (hr : Function.Injective rank)
    (U : Finset (Port)) (z : PlaneShape → (Port) → ℝ)
    [Fintype ι] [DecidableEq ι] {ξ : ℝ}
    (P : Micro.Pool (arity s) (Port) ι)
    (pick : Fin (arity s) → (Port) → ι → Retain.Tree (XEdge V E Δ))
    (hc : Bundle.Catalogue (ξ := ξ) G pf ps U rank s B z P pick)
    (hp : Packaged G pf ps rank s z P pick buf) :
    Packaged G pf ps rank s z P pick Clean := by
  intro j v hz i hi
  have hs := hp j v hz i hi
  have hm := ((hc j v hz).2 i hi).1
  have h := stored_fits G pf ps rank hinj ht q hq hr hm hs
    ((top_nodes s _ j.isLt).trans (Nat.le_succ s.nodes))
  rw [cleanBuf, tidy, if_pos h]
  exact hs

local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "NS" => (n+1)*(arity s+1)
local notation "D" => signScale q (s.nodes+1)

theorem raw_sign_scale (a : Option (XDart V E Δ)) :
    Clears D (RationalPort.signQ q a : ℝ) := by
  rcases a with _ | ⟨r | e,b⟩
  · simpa only [RationalPort.signQ,Rat.cast_zero] using clears_zero D
  · simpa only [RationalPort.signQ,Rat.cast_one] using clears_one D
  · rw [RationalPort.signQ, Rat.cast_mul, Rat.cast_natCast]
    apply clears_nat_mul
    have hdiv : (q e).den ∣ TapeInt.den q :=
      Finset.dvd_prod_of_mem _ (mem_univ e)
    exact clears_dvd (single_clear (q e)) (hdiv.trans (by
      unfold signScale
      rw [pow_succ]
      exact dvd_mul_left _ _))

variable (x : V × Fin Δ)
local notation "Reader" => graphReader (B := B) G pf ps x q s Clean n

theorem all_signs (i : Fin (NS)) (a : Sym × Option ι) :
    Clears D ((Reader i a).sign : ℝ) := by
  unfold graphReader
  refine reader_scale _ _ _ _ (fun u : Sym => raw_sign_scale q s u.1) ?_ i a
  intro j v k
  have he := fits_clear (fits_tidy D (s.nodes+1) (buf j v k))
  exact he

/-- All signed pair entries, including the internal-packet diagonal
and the signs inspected at a zero-mass placeholder. -/
theorem graph_signedInt (j : Fin (NS*NS+NS)) (a b : Sym × Option ι) :
    (signedInt D Reader j a b : ℝ) = (Bundle.factors (readBound Reader) j).φ a b * D ∧
    |signedInt D Reader j a b| ≤ (D : ℤ) :=
  signedInt_exact Reader (all_signs G pf ps q s buf x) j a b

end CriticalCounting.Ising.Spine.PacketQ


/-!
# Returned arrays with literal root IDs

The joint greedy theorem applies directly to the returned rows. The
cleaning step on all child cells is part of the input to the oracle.
The signed packet, probability, support witness and moment all use the
same ID; there is no permutation in the computed output.
-/

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal Device WalkNorm
open Denominators

def rootAt (n m : ℕ) : Fin ((n+1)*(m+1)) := ⟨0,by positivity⟩

abbrev Paths (V E ι : Type) (Δ B N M : ℕ) (s : PlaneShape) :=
  (k : Fin N) → Fin M → Fin ((k.val+1)*(arity s+1)) →
    Lift.Symbol (Option (XDart V E Δ)) (arity s) B × Option ι

variable {M l N : ℕ} [NeZero M] {ζ γ : ℝ}
variable {V E ι : Type} [DecidableEq V] {n : ℕ}
section Graph

local instance localSymEq (V E : Type) [DecidableEq V] [DecidableEq E] (a m t : ℕ) :
    DecidableEq (Lift.Symbol (Option (XDart V E a)) m t) := Micro.symbolEq V E a m t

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
local notation "Clean" => cleanBuf q s buf
local notation "Out" => packet (B := B) G pf ps x q s Clean
local notation "Read" => Bundle.treeValue G pf ps x rank O
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z
local notation "Moment" => Bundle.momentAt G pf ps U x rank hΔ hinj ht s B z S hv P pick O
local notation "Ds" => totalTests (B := B) G pf ps U x rank hΔ q s Clean
local notation "Trace" => Micro.physical G pf ps U x hΔ hinj s B z S hv 0


local notation "Front" => front_one (B := B) G pf ps U x hΔ hinj s z S hv P
local notation "Index" => Fin NP × Fin M

/-- A returned packet is sanitized even for a zero empirical weight. -/
def readPackets (u : Paths V E ι Δ B N M s) (i : Fin N × Fin M) : Data (V × Fin Δ) :=
  tidy (signScale q (s.nodes+1)) (s.nodes+1) (Out (u i.1 i.2))

include hq in
/-- The direct IDs, acceptance values and signed readout are simultaneous. -/
theorem raw_component (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (hdp : DataOK) (ho : Positive.Oracle O ψ ζ)
    (hn : (n+1)*(arity s+1) ≤ l)
    (p : Positive.Picker Tape M) (hp : Positive.Minimizes Tape (Ds n) O ψ p)
    (u : Fin M → Word) (hu : u = Positive.tables Tape p (rootAt n (arity s)) none) :
    let H := fun i => prodFactors (Ds n).accept (u i)
    let F := fun i => Positive.factor (Ds n) O (u i)
    Positive.Component M l ζ (Q n) (Moment n) H F ∧
    ∀ i, H i ≠ 0 →
      (Rep (u i) ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (Rep (u i)) ∧
        Stored X A wEnv x (Rep (u i)) (Out (u i))) ∧ F i = Read (Rep (u i)) := by
  have hvd := clean_valid G pf ps rank hinj ht q hq s buf hr U z P pick hc hdp
  have H := component G pf ps U x rank hΔ hinj ht q hq s z S hv P pick Clean O ψ
    hr hξ hd hL hb hc hvd ho hn p hp
  exact RootID.transport Tape (rootAt n (arity s)) rfl (Front n) (Positive.tables Tape p)
    u hu (prodFactors (Ds n).accept) (Positive.factor (Ds n) O)
    (fun a => (Rep a ∈ candidates X A U x s ∧ 0 < law X A U Law z s x (Rep a) ∧
      Stored X A wEnv x (Rep a) (Out a)) ∧ Positive.factor (Ds n) O a = Read (Rep a)) H

include hq in
/-- A literal table of root paths, with all indices unchanged. This
form works for any archive implementation whose root row agrees with
the tables of its certified minimizing picker. -/
theorem direct_graph (hr : Function.Injective rank) (hξ : 0 < ξ)
    (hd : Down X A U Law z) (hL : Capped Law ξ wEnv) (hb : 0 < z s x)
    (hc : Cat) (hdp : DataOK) (ho : Positive.Oracle O ψ ζ)
    (p : (k : Fin NP) → Positive.Picker (Trace k.val P) M)
    (hp : ∀ k, Positive.Minimizes (Trace k.val P) (Ds k.val) O ψ (p k))
    (u : Paths V E ι Δ B NP M s)
    (hu : ∀ k, u k = Positive.tables (Trace k.val P) (p k) (rootAt k.val (arity s)) none)
    (hn : NP * (arity s+1) ≤ l)
    (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hQ : γ ≤ ∑ k : Fin NP, Q k.val)
    (hs : 2 * (NP * Pool.cost l M ζ) ≤ γ) :
    let w := PathPay.weights G pf ps U x rank s u
    let r := fun i : Index => (PathPay.prob w i : ℝ)
    let d := fun i : Index => Rep (u i.1 i.2)
    let a := readPackets G pf ps x q s buf u
    (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1 ∧
    (∀ i, Fits (signScale q (s.nodes+1)) (s.nodes+1) (a i)) ∧
    (∀ i, r i ≠ 0 → d i ∈ candidates X A U x s ∧
      0 < law X A U Law z s x (d i) ∧ Stored X A wEnv x (d i) (a i)) ∧
    (0 < PathPay.payDen w ∧
      PathPay.payDen w ≤ max 1 (NP*M*PathPay.scale Δ B) ∧
      ∀ i, Clears (PathPay.payDen w) (r i)) ∧
    Pool.Swap NP M l ζ γ
      ((∑ k : Fin NP, Moment k.val) / ∑ k : Fin NP, Q k.val)
      (∑ i, r i * Read (d i)) := by
  let w := PathPay.weights G pf ps U x rank s u
  let r := fun i : Index => (PathPay.prob w i : ℝ)
  let d := fun i : Index => Rep (u i.1 i.2)
  let a := fun i : Index => Out (u i.1 i.2)
  let H : Pool.Lists NP M := fun k i => prodFactors (Ds k.val).accept (u k i)
  let F : Pool.Lists NP M := fun k i => Positive.factor (Ds k.val) O (u k i)
  have hn' (k : Fin NP) : (k.val+1)*(arity s+1) ≤ l :=
    (Nat.mul_le_mul_right _ k.isLt).trans hn
  have step := fun k : Fin NP =>
    raw_component G pf ps U x rank hΔ hinj ht q hq s z S hv P pick buf O ψ
      hr hξ hd hL hb hc hdp ho (hn' k) (p k) (hp k) (u k) (hu k)
  let pair := fun i : Index => (d i,a i)
  let ok := fun e : Retain.Tree (XEdge V E Δ) × Data (V × Fin Δ) =>
    e.1 ∈ candidates X A U x s ∧ 0 < law X A U Law z s x e.1 ∧ Stored X A wEnv x e.1 e.2
  have eq : r = fun i : Index => Pool.prob H i.1 i.2 :=
    funext (PathPay.normalized G pf ps U x rank hΔ s u)
  have cert : (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1 ∧
      (∀ i, r i ≠ 0 → ok (pair i)) ∧
      Pool.Swap NP M l ζ γ ((∑ k : Fin NP, Moment k.val) / ∑ k : Fin NP, Q k.val)
        (∑ i, r i * Read (d i)) := by
    rw [eq]
    exact pool_same («Q» := fun k : Fin NP => Q k.val) (J := fun k => Moment k.val)
      (H := H) (F := F) pair ok (fun e => Read e.1)
      (fun k => (step k).1) (fun k => (step k).2) hζ hγ hQ hs
  refine ⟨cert.1,cert.2.1,fun i => fits_tidy _ _ (a i),?_,
    ⟨PathPay.payDen_pos w,PathPay.weights_bound G pf ps U x rank hΔ s u,
      PathPay.prob_clear w⟩,cert.2.2.2⟩
  intro i hi
  obtain ⟨hm,hl,ha⟩ := cert.2.2.1 i hi
  refine ⟨hm,hl,?_⟩
  have hf : Fits (signScale q (s.nodes+1)) (s.nodes+1) (a i) :=
    stored_fits G pf ps rank hinj ht q hq hr hm ha le_rfl
  change Stored X A wEnv x (d i)
    (tidy (signScale q (s.nodes+1)) (s.nodes+1) (a i))
  rw [tidy,if_pos hf]
  exact ha

end Graph
end CriticalCounting.Ising.Spine.PacketQ
