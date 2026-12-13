import CriticalCounting.Integration.Tapes.IntegerGreedy
import CriticalCounting.Integration.Tapes.ScaledInput
import Mathlib.Data.List.Nodup

/-!
# A compressed integer Gram provider

The finite schedule ranges over ordered pairs, including both (i,j)
and (j,i), each exactly once. It uses the current representative array
for the queried node; it never ranges over possible arrays. The work
count below is a count of table constructor entries in one sweep, not
a claim about code generation, shares, or complete running time.

Integration notes (review). Integration notes (review). Input.picker is executable integer code: it is not marked noncomputable and contains no Classical choice of tables or minimisers. Its rows are built from the local integer input (ScaledInput.Input.entry). Input.picker_valid and Input.picker_error hold for every Labelling and every covering dom, so ties and enumeration order no longer matter. This removes, at the level of the selection rule, IntegerGreedy's review major that integer_error was pinned to the Classical labelling `labels`; integer_error is subsumed. The error bound still concerns the real expression rootAvg T (mkReps T (I.picker ..)). mkReps is the proof-level recursion: it uses the noncomputable x0 and is not memoized, so a literal evaluation is exponential. rootAvg is real-valued. No integer or rational readout of the final estimate is defined or proved equal to it, and no computable lab or dom is supplied for a general σ. So no integer program end to end is proved to output an N/√M-accurate value. pair_length, nodeKeys_eq, nodeKeys_le and sweepKeys_le are arithmetic identities and bounds on the number of distinct ordered Gram keys (y, i, j): one row per parent state y ∈ Option σ (an upper bound at non-root nodes), with representatives fixed, and C_t² = (S·M^{c_t})² keys per row, matching the cache key list of Input.row. They are not proved to count the Input.entry calls made by evaluating mkReps∘picker. A literal evaluation rebuilds a row for each index in Fin M and reruns the greedy prefix for each j. They also omit the cost of each entry: the DP over nodes 0..t and leafZ boundary sums recomputed at each lookup. message_bits bounds only stored row and boundary values, not partial sums or products, the root product, the greedy scores (see Table.picked_bits), or the size of R. The branching bound b and the number of roots are caller-supplied; copy-splitting to branching ≤ 2 is not formalised. Only binary pair factors are covered. There is no cost model; the receipt's per-entry operation counts are informal.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-pair-provider (Provider.lean, sha256 cee6610e...; the passing combined check contains exactly this source); rechecked here.

Integration notes (review). First-order journal patch (resumed-forecast-20261213/ising-first-order-journal). Input.row now stores its Gram row as an explicit key-value list, packed (pairKeys (n+1)) gramAt, and G reads it with fetch. This is definitionally the same lookup as the former cache over the same key list. hg is re-proved from entry_cast and FirstOrder.fetch_packed_mem. No theorem statement in this module changed, so Materialized and IntegerRoot are unaffected in statement. The words 'packed' and 'eager' describe the shape of the definition; they are not a cost claim. In particular, the 'cache key list' mentioned above is now the packed key list. Each entry still reruns the journal DP over nodes 0..t, with leafZ re-evaluated at boundary reads. picker is not proved to share one row across the representatives j. The author's inspection of the generated C reports one Input.row call per j, to be addressed by a separate Materialized batching change that is not integrated. nodeKeys and sweepKeys still count distinct keys, not calls. The helper's call-count regressions (16 vs 4 Gram callbacks on a four-key toy) are informal and not a cost model.

First-order patch from the Dot helper handoff resumed-forecast-20261213/ising-first-order-journal (patch Journal.diff; sha256 d4f482c5...); rechecked here.

Update (integration, 2026-12-13): the materialized batching change has since been integrated in `Materialized.lean` (`Input.buildBatch`, `buildBatch_eq`); `Provider.picker` remains the reference choice and is proved equal to the batched prefix choice (`prefix_picks`).
-/

set_option linter.unusedSectionVars false
open Finset
namespace CriticalCounting.Integration.Tapes.Compact.DP

def pairKeys (n : ℕ) : List (Fin n × Fin n) := List.finRange n ×ˢ List.finRange n

theorem pair_mem {n : ℕ} (i j : Fin n) : (i,j) ∈ pairKeys n :=
  List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩

theorem pair_nodup (n : ℕ) : (pairKeys n).Nodup :=
  (List.nodup_finRange n).product (List.nodup_finRange n)

theorem pair_length (n : ℕ) : (pairKeys n).length = n^2 := by
  rw [pairKeys, List.length_product, List.length_finRange, pow_two]

variable {N M K A B : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ)

/-- Deterministic extension by zero of an index assignment on the children. -/
def inflate (t : Fin N) (z : Block T t M) : Blk N σ M :=
  (z.1, fun u => if h : u ∈ T.children t then z.2 ⟨u,h⟩ else 0)

lemma inflate_eq (t : Fin N) (z : Block T t M) :
    inflate T t z = expand T t z := rfl

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} (I : Input T fs A B)

/-- A row contains just the current-node kernel and the cached ordered
pair computations. The enumeration can be chosen by the caller. -/
def row (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) {n : ℕ} (e : Fin (n+1) ≃ Block T t M) :
    Table T fs A B t R y e :=
  let gramAt := fun p : Fin (n+1) × Fin (n+1) =>
    I.entry dom t R y (inflate T t (e p.1)) (inflate T t (e p.2))
  let cells := packed (pairKeys (n+1)) gramAt
  { w := fun i => I.kern t y (e i).1
    G := fun i j => fetch (i,j) cells
    hw := by
      intro i
      rw [weight, MarkovForest.uw, rowScale, Nat.cast_mul, Nat.cast_pow, I.hk]
      have hn : (M : ℝ) ^ (T.children t).card ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hn, mul_one]
    hg := by
      intro i j
      exact (I.entry_cast dom hall t R y (inflate T t (e i)) (inflate T t (e j))).symm.trans
        (congrArg (fun a : ℤ => (a : ℝ)) (fetch_packed_mem _ gramAt _ (pair_mem i j)).symm) }

/-- All completed messages, including boundary inputs, have at most
gramBits + 1 magnitude bits. -/
theorem message_bits (ha : 0 < A) (hb : 0 < B)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M)
    (k : ℕ) (hk : k ≤ t.val+1) (u : Fin N) (hu : t.val+1-k ≤ u.val) (x : Option σ) :
    let D := I.data t R y z z'
    (rows T.children dom M (t.val+1) D.K D.G D.Z k u x).natAbs.size ≤
      gramBits N M K A B + 1 := by
  have h := I.message_bound ha hb dom hall t R y z z' k hk u hu x
  exact (Nat.size_le_size (h.trans (gram_cap _ _ _ _ _))).trans_eq Nat.size_pow

end Input

abbrev Labelling (m : ℕ) :=
  ∀ t : Fin N, Fin (Fintype.card (Block T t m) - 1 + 1) ≃ Block T t m

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} (I : Input T fs A B)

/-- The actual integer provider as a local picker. It makes no
Classical.choice on equivalences, Gram entries, or minimizers. -/
def picker (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (lab : Labelling T M) : Rule T M :=
  fun t R y =>
    let Q := I.row dom hall t R y (lab t)
    fun j => lab t (intPick (A * M^(T.children t).card) Q.w Q.G j)

theorem picker_valid (ha : 0 < A) (hb : 0 < B) (dom : List (Option σ))
    (hall : ∀ y, y ∈ dom) (lab : Labelling T M) :
    Valid T fs (I.picker dom hall lab) :=
  fun t R y => (I.row dom hall t R y (lab t)).intPick_greedy ha hb

/-- Works for every labelling, including different orders in tied rows. -/
theorem picker_error (ha : 0 < A) (hb : 0 < B) (dom : List (Option σ))
    (hall : ∀ y, y ∈ dom) (lab : Labelling T M) :
    |rootAvg T (mkReps T (I.picker dom hall lab)) (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (M : ℝ) :=
  sweep_error T fs _ (mkReps_sweep T fs _ (I.picker_valid ha hb dom hall lab))

end Input

/-- The exact ordered-pair key count for one node, all parent states,
with the representatives already fixed. -/
def nodeKeys (m : ℕ) (t : Fin N) : ℕ :=
  Fintype.card (Option σ) * (pairKeys (Fintype.card (Block T t m) - 1 + 1)).length

theorem nodeKeys_eq (t : Fin N) :
    nodeKeys T M t =
      (Fintype.card σ + 1) * (Fintype.card σ * M^(T.children t).card)^2 := by
  rw [nodeKeys, pair_length, Nat.sub_add_cancel (Fintype.card_pos (α := Block T t M)),
    block_card, Fintype.card_option]

theorem nodeKeys_le (t : Fin N) {b : ℕ} (hb : (T.children t).card ≤ b) :
    nodeKeys T M t ≤ (Fintype.card σ + 1) * (Fintype.card σ * M^b)^2 := by
  rw [nodeKeys, pair_length, Nat.sub_add_cancel (Fintype.card_pos (α := Block T t M)),
    Fintype.card_option]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (block_card_le T t hb) 2)

/-- Count for a sweep with one fixed representative history per node,
one row per parent state. No sharing between Gram queries is required. -/
theorem sweepKeys_le {b : ℕ} (hb : ∀ t, (T.children t).card ≤ b) :
    (∑ t, nodeKeys T M t) ≤ N * ((Fintype.card σ + 1) * (Fintype.card σ * M^b)^2) := by
  refine (sum_le_sum (s := univ) (fun t _ => nodeKeys_le T (M := M) t (hb t))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end CriticalCounting.Integration.Tapes.Compact.DP
