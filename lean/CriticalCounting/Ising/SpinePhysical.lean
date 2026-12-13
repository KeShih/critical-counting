import CriticalCounting.Ising.SpineLayer
import CriticalCounting.Ising.SpinePathMarks

/-!
# One chain carries both the raw word and its batch choices

The parent of a node remains its predecessor. The transition samples the raw
letter, then a local batch mark conditioned on that letter and the preceding
mark. The return and killed letters sample no additional bit. The original
pair tests are pulled back to this alphabet; one unary terminal factor suffices
for the entire additional acceptance test.

Integration notes (review). Scope (review 2026-12-13). `Lift.chain T tag z t hv m B` is a genuine Appendix A `MarkovForest` on the product alphabet σ × Mark with T's parent array. Its row is T.κ times `tick`. The root state is `encode 0 0`. The return position and killed letters get copy-only marks, and stochasticity needs `Batch.Valid` at every site (`hv`). Under T.par = linePar, `law_zip` factorizes the law on every all-live raw word (not only on accepted ones) as T.law q · PathMarks.weight. `joint_eq` turns an arbitrary signed observable g(word, counts) into T.integral(∏ fs · walk(slots q)(encode 0 0)(g q)), provided every word that passes the raw factors is clean with labels = slots (`hslots`). `proposal_eq` is the case g ≡ 1. In `Physical`, `clean` discharges `hslots` for `Raw.checks` with empty blocks, using Raw.accepts_iff and FromWord.slots = dropLast∘map dartHead. `denominator` then proves that, for each fixed length n, the lifted chain with the N²+1 raw checks plus the single unary factor `terminal` (which carries 2^(h−B)·1[i=m], cap overflow being killed through `advance`) integrates exactly to `Retain.rowIntegral … s B b n`. `atom`/`atom_val` relabel this to a `TapeBridge.Atom` with weight 1, N = n+1 line sites, N²+2 factors and alphabet size (width+1)·((m+1)(B+1)+1)·2(m+1). `atom_err` is Atom.err: |out M − rowIntegral n| ≤ (n+1)/√M in exact reals, for the noncomputable binaryOutput with an exact Gram oracle. Together these close the SpineMoves items 'realize walk as a MarkovForest with root encode 0 0, terminal as a unary factor, and an integral equality' and 'augment the state with the raw walk' for the fixed-length unblocked denominator Q_n. They give a genuine Markov-forest (Atom) realization of each per-length row denominator. Deviations and remaining items follow. (a) The tape is FiniteTape's fixed-length, all-positions-decoded, rank-Forward tape: one atom per length, not the spine route's stopped first-return path with Start/Reject/Live/Close/Pad records and a uniform length. The counter is the Bernoulli bit, not the §1.4 rounded logarithm. (b) The atom weight is 1. Neither 3d nor C0 = 3dξ2^B is included, and no list of atoms for Σ_n Q_n (`canonical_raw`) is assembled. `atom_err` is not composed with `canonical_kept` to discharge its `ha` premise, and the Atom's Q is not linked to the Q of `Pool.Hybrid`. (c) `hv` (Valid for the current shape's child tables) is still assumed, not derived. (d) `clean_signed` is only the clean-fiber coverage lemma for `FiniteTape.signedChecks`. No signed numerator theorem is stated: there is no Lift instance of `signedIntegral`/`suffix`, no signed atom, and no J. A `joint_eq` instance with a non-factorized readout g would not be an Atom in any case. The sentence in the second section header about the signed numerator describes intended use, not a proved result. (e) Not addressed: child micro-slots, ancestor masks, the summed identity Σ_rs paid = proposal, `Batch.omitted`, the identity (1) composite, and bit or rational bounds. 'Polynomial alphabet size' is a cardinality identity only. The project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-physical (sha256 dbec03fb...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Lift

open Proposal Batch Retain Moves PathMarks PortEvents

variable {σ V : Type*} [Fintype σ] {n m B : ℕ}

abbrev Symbol (σ : Type*) (m B : ℕ) := σ × Mark m B

def letters (u : Fin (n+1) → Symbol σ m B) : Fin (n+1) → σ := fun i => (u i).1
def marks (u : Fin (n+1) → Symbol σ m B) : Fin (n+1) → Mark m B := fun i => (u i).2

def zip (q : Fin (n+1) → σ) (a : Fin (n+1) → Mark m B) :
    Fin (n+1) → Symbol σ m B := fun i => (q i, a i)

theorem sum_zip (f : (Fin (n+1) → Symbol σ m B) → ℝ) :
    ∑ u, f u = ∑ q : Fin (n+1) → σ, ∑ a : Fin (n+1) → Mark m B, f (zip q a) := by
  let e : ((Fin (n+1) → σ) × (Fin (n+1) → Mark m B)) ≃
      (Fin (n+1) → Symbol σ m B) :=
    { toFun := fun p => zip p.1 p.2
      invFun := fun u => (letters u, marks u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

variable (T : MarkovForest (n+1) σ) (tag : σ → Option V)
  (z : V → ℕ → ℝ) (t : V → ℝ) (hv : ∀ v, Valid (z v) (t v))

def incoming : Option (Symbol σ m B) → State m B
  | none => encode m B 0 0
  | some p => advance p.2

def trans (i : Fin (n+1)) (p : Option (Symbol σ m B)) (x : Symbol σ m B) : ℝ :=
  T.κ i (p.map Prod.fst) x.1 *
    tick z (if i.val = n then none else tag x.1) (incoming p) x.2

/-- The lift uses the same parent array, including a genuine killed column. -/
def chain (t : V → ℝ) (hv : ∀ v, Valid (z v) (t v)) (m B : ℕ) :
    MarkovForest (n+1) (Symbol σ m B) where
  par := T.par
  par_lt := T.par_lt
  κ := trans T tag z
  κ_nonneg i p x := mul_nonneg (T.κ_nonneg _ _ _) (tick_nonneg z t hv _ _ _)
  κ_sum i p := by
    rw [Fintype.sum_prod_type]
    simp only [trans, ← mul_sum, tick_sum z t hv, mul_one, T.κ_sum]

/-- Clean-word disintegration of the lifted Markov law. Before acceptance, no
probability is divided by an allocation- or word-dependent denominator. -/
theorem law_zip (hp : T.par = Raw.linePar) (q : Fin (n+1) → σ)
    (a : Fin (n+1) → Mark m B) (y : Fin (n+1) → V) (hy : ∀ i, tag (q i) = some (y i)) :
    (chain T tag z t hv m B).law (zip q a) =
      T.law q * weight z y (encode m B 0 0) a := by
  unfold MarkovForest.law PathMarks.weight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [chain, trans, MarkovForest.pst, hp, Raw.linePar, Fin.cases_zero, zip,
      Option.map_none, incoming, hy, before]
  · simp only [chain, trans, MarkovForest.pst, hp, Raw.linePar, Fin.cases_succ, zip,
      Option.map_some, incoming, hy, before]

def project (m B : ℕ) (f : PairFactor (n+1) σ) :
    PairFactor (n+1) (Symbol σ m B) where
  a := f.a
  b := f.b
  φ a b := f.φ a.1 b.1
  abs_le _ _ := f.abs_le _ _

def finish (σ : Type*) (n m B : ℕ) : PairFactor (n+1) (Symbol σ m B) where
  a := Fin.last n
  b := Fin.last n
  φ u _ := terminal u.2.1
  abs_le u _ := (abs_of_nonneg (terminal_bound u.2.1).1).trans_le (terminal_bound u.2.1).2

variable {K : ℕ} (fs : Fin K → PairFactor (n+1) σ)

def gates (m B : ℕ) : Fin (K+1) → PairFactor (n+1) (Symbol σ m B) :=
  Fin.cons (finish σ n m B) (fun j => project m B (fs j))

theorem gates_zip (q : Fin (n+1) → σ) (a : Fin (n+1) → Mark m B) :
    prodFactors (fun i => (gates fs m B i).toFactor) (zip q a) =
    terminal (a (Fin.last n)).1 * prodFactors (fun i => (fs i).toFactor) q := by
  rw [prodFactors, Fin.prod_univ_succ]
  simp only [gates, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Any downstream signed observable on the decoded word and its complete vector
of batch counts. This is not yet a bound on its arity or evaluation cost. -/
def joint (m B : ℕ) (g : (Fin (n+1) → σ) → List ℕ → ℝ) : ℝ :=
  (chain T tag z t hv m B).integral fun u =>
    prodFactors (fun i => (gates fs m B i).toFactor) u * g (letters u) (counts (marks u))

theorem joint_eq (hp : T.par = Raw.linePar)
    (slots : (Fin (n+1) → σ) → List V)
    (hslots : ∀ q, prodFactors (fun i => (fs i).toFactor) q ≠ 0 →
      ∃ y : Fin (n+1) → V, (∀ i, tag (q i) = some (y i)) ∧ labels y = slots q)
    (m B : ℕ) (g : (Fin (n+1) → σ) → List ℕ → ℝ) :
    joint T tag z t hv fs m B g =
      T.integral (fun q => prodFactors (fun i => (fs i).toFactor) q *
        walk m B z (slots q) (encode m B 0 0) (g q)) := by
  rw [joint, MarkovForest.integral, sum_zip, MarkovForest.integral]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : prodFactors (fun i => (fs i).toFactor) q = 0
  · simp only [gates_zip, hq, mul_zero, zero_mul, sum_const_zero]
  · obtain ⟨y, hy, he⟩ := hslots q hq
    rw [← he, ← sum_marks, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [law_zip T tag z t hv hp q a y hy, gates_zip]
    change (T.law q * weight z y (encode m B 0 0) a) *
        (terminal (a (Fin.last n)).1 * prodFactors (fun i => (fs i).toFactor) q *
          g q (counts a)) = _
    rw [payoff]
    ring

/-- No vector observable is needed in the denominator. All of its acceptance
tests are pair factors on the genuine lifted chain. -/
theorem proposal_eq (hp : T.par = Raw.linePar)
    (slots : (Fin (n+1) → σ) → List V)
    (hslots : ∀ q, prodFactors (fun i => (fs i).toFactor) q ≠ 0 →
      ∃ y : Fin (n+1) → V, (∀ i, tag (q i) = some (y i)) ∧ labels y = slots q)
    (m B : ℕ) :
    (chain T tag z t hv m B).integralFactors (fun i => (gates fs m B i).toFactor) =
      T.integral (fun q => prodFactors (fun i => (fs i).toFactor) q *
        Batch.proposal m B z (doneCount m) (slots q)) := by
  simpa only [joint, MarkovForest.integralFactors, mul_one, walk_proposal] using
    joint_eq T tag z t hv fs hp slots hslots m B (fun _ _ => 1)

end CriticalCounting.Ising.Spine.Lift

/-!
# Physical joint tape for the retained graph rows

For each fixed positive length, the unblocked denominator is a binary atom on
a line. The signed numerator uses the same chain, the raw unary sign factors,
and a remaining child/geometry readout. The latter readout is an exact
specification, not an enumeration or an arity claim.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Physical

open AncestorMask WeightedMultigraph Proposal WalkNorm Retain Moves PathMarks
open PortEvents TapeBridge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Letter" => Option (XDart V E Δ)

def tag (q : Letter) : Option (V × Fin Δ) := q.map (dartHead X)

def ports {N : ℕ} (q : Fin N → Letter) : List (V × Fin Δ) :=
  Polymer.slots G pf ps (Polymer.decoded q)

theorem clean (n : ℕ) (q : Fin (n+1) → Letter)
    (hq : prodFactors (fun i => (Raw.checks G pf ps U p rank ∅ ∅ hΔ n i).toFactor) q ≠ 0) :
    ∃ y : Fin (n+1) → V × Fin Δ,
      (∀ i, tag G pf ps (q i) = some (y i)) ∧ labels y = ports G pf ps q := by
  classical
  rw [Raw.checks_exact] at hq
  split_ifs at hq with ha
  · obtain ⟨d, rfl, _⟩ := (Raw.accepts_iff G pf ps U p rank ∅ ∅ q).mp ha
    refine ⟨fun i => dartHead X (d i), fun _ => rfl, ?_⟩
    rw [ports, Polymer.decoded_encode, Polymer.slots, List.ofFn_succ',
      List.concat_eq_append, List.dropLast_concat, List.map_ofFn]
    rfl
  · exact (hq rfl).elim

theorem clean_signed (n : ℕ) (q : Fin (n+1) → Letter)
    (hq : prodFactors (fun i =>
      (FiniteTape.signedChecks G pf ps U p rank ∅ ∅ hΔ ht n i).toFactor) q ≠ 0) :
    ∃ y : Fin (n+1) → V × Fin Δ,
      (∀ i, tag G pf ps (q i) = some (y i)) ∧ labels y = ports G pf ps q := by
  rw [FiniteTape.signedChecks_eq] at hq
  apply clean G pf ps U p rank hΔ n q
  intro h
  exact hq (by rw [h, zero_mul])

variable (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))

def chain (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
    (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
    (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v)) (n : ℕ) :=
  Lift.chain (Raw.tape G pf ps U p hΔ hinj n) (tag G pf ps) (table b s) S hv (arity s) B

theorem denominator (n : ℕ) :
    (chain G pf ps U p hΔ hinj s B b S hv n).integralFactors (fun i =>
      (Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B i).toFactor) =
    rowIntegral G pf ps U p rank hΔ hinj s B b n :=
  Lift.proposal_eq (Raw.tape G pf ps U p hΔ hinj n) (tag G pf ps) (table b s) S hv
    (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) rfl (ports G pf ps)
    (clean G pf ps U p rank hΔ n) (arity s) B

/-- The exact polynomial alphabet size. Includes killed darts and dead marks. -/
def size (V E : Type*) [Fintype V] [Fintype E] (Δ m B : ℕ) : ℕ :=
  (FiniteTape.width V E Δ + 1) * (((m+1)*(B+1)+1) * ((m+1)*2))

theorem letter_card (m B : ℕ) :
    Fintype.card (Lift.Symbol Letter m B) = size V E Δ m B := by
  rw [Fintype.card_prod, mark_card, alphabet_size]
  rfl

theorem size_pos (V E : Type*) [Fintype V] [Fintype E] (Δ m B : ℕ) :
    0 < size V E Δ m B := by
  unfold size
  positivity

def code (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (Δ m B : ℕ) : Lift.Symbol (Option (XDart V E Δ)) m B ≃ Fin (size V E Δ m B - 1 + 1) :=
  Fintype.equivFinOfCardEq (by
    rw [Nat.sub_add_cancel (size_pos V E Δ m B)]
    exact letter_card m B)

def atom (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
    (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
    (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v)) (n : ℕ) : Atom where
  n := n+1
  s := size V E Δ (arity s) B - 1
  r := (n+1)*(n+1)+1+1
  wt := 1
  tree := FiniteTape.transport (code V E Δ (arity s) B)
    (chain G pf ps U p hΔ hinj s B b S hv n)
  fs i := FiniteTape.transportPair (code V E Δ (arity s) B)
    (Lift.gates (Raw.checks G pf ps U p rank ∅ ∅ hΔ n) (arity s) B i)

theorem atom_val (n : ℕ) :
    (atom G pf ps U p rank hΔ hinj s B b S hv n).val =
      rowIntegral G pf ps U p rank hΔ hinj s B b n := by
  unfold Atom.val atom
  rw [one_mul, FiniteTape.transport_integral]
  exact denominator G pf ps U p rank hΔ hinj s B b S hv n

theorem atom_load (n : ℕ) :
    (atom G pf ps U p rank hΔ hinj s B b S hv n).load = ((n+1 : ℕ) : ℝ) := by
  change |(1:ℝ)| * ((n+1 : ℕ) : ℝ) = _
  rw [abs_one, one_mul]

theorem atom_children (n : ℕ) (i : Fin (n+1)) :
    ((atom G pf ps U p rank hΔ hinj s B b S hv n).tree.children i).card ≤ 1 :=
  FiniteTape.line_children _ rfl i

theorem atom_front (n k : ℕ) :
    ((atom G pf ps U p rank hΔ hinj s B b S hv n).tree.front k).card ≤ 1 :=
  FiniteTape.line_front _ rfl k

theorem atom_err (n M : ℕ) [NeZero M] :
    |(atom G pf ps U p rank hΔ hinj s B b S hv n).out M -
      rowIntegral G pf ps U p rank hΔ hinj s B b n| ≤ ((n+1 : ℕ) : ℝ) / √(M : ℝ) := by
  have h := (atom G pf ps U p rank hΔ hinj s B b S hv n).err M
  rwa [atom_val, atom_load] at h

end CriticalCounting.Ising.Spine.Physical

