import CriticalCounting.Ising.Cycles.Trees
import CriticalCounting.Integration.Tapes.Binary
import Mathlib.Data.Finset.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ancestor masks are binary tests on local site records (§1.4)

Number the cycles by preorder, starting at 0. A site emits its vertex label, its
cycle number, and a half-open interval [lo, hi) of cycle numbers. At the root
of a cycle, this is the interval of all its descendants. At another site, it is
the interval of descendants in child batches **strictly after** the current
batch. The lower endpoint is the preorder counter *after* closing this site.
Thus the launch vertex is allowed, as are repeated launches at the same site;
siblings do not exclude one another. The upper endpoint is the end of the
owner's subtree. For a fixed shape these two endpoints are determined by the
owner and the cumulative number of children already emitted. No row of a sibling
subtree masks another sibling subtree; the parent's earlier slot labels are masked
from all later-slot subtrees by the parent's own rows.

The main equivalence `mem_trees_iff` removes every residual erasure from the
recursive predicates of `Cycles.Trees`. Given a tape whose local readings emit
these records, `prod_eq_tree_indicator` reinstates exactly those erasures using
one pair factor per ordered pair of tape positions, including inactive padding.
No hypothesis about a distribution, a sampling kernel or the accuracy of an
oracle is used. Each factor reads at most two tape positions; the diagonal factors
(i, i) read one, and factors may compare two sites of the same tape.

Update: the arithmetic part of local record emission (closed-form stamps reproducing `treeRows`) is in `SpineStation.lean`; the chain-state realization is still open.

Not proved here (remaining obligations for §1.4): constructing the positive unmasked
proposal; that each site can compute its record locally from its state and a fixed
shape prefix table; and a decoder from accepted configurations onto `Candidate` trees
(`prod_eq_tree_indicator` is pointwise, under the caller's hypotheses `hu`, `he`).

Contributed through the Dot helper handoff ising-mask-20261213; rechecked here.
-/

noncomputable section
open Finset
namespace CriticalCounting.Ising.AncestorMask
open WeightedMultigraph CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

variable {V E : Type*} [DecidableEq V]

/-- A cycle site and the half-open interval of cycles from which it is excluded. -/
structure Row (V : Type*) where
  /-- The vertex label of the site. -/
  label : V
  /-- The preorder number of the cycle the site belongs to. -/
  owner : ℕ
  /-- First preorder number of the cycles excluded from this label. -/
  lo : ℕ
  /-- One past the last preorder number of the cycles excluded from this label. -/
  hi : ℕ
  deriving DecidableEq

/-- The only cross-tape rejection is an equal label in the forbidden interval. -/
def Safe (A : Finset (Row V)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a.lo ≤ b.owner → b.owner < a.hi → a.label ≠ b.label

/-- Also impose inherited deletions on new cycles, not the parent's own slots. -/
def Good (D : Finset V) (s : ℕ) (A : Finset (Row V)) : Prop :=
  Safe A ∧ ∀ b ∈ A, s ≤ b.owner → b.label ∉ D

/-- Test the parent's own slots against a set of deleted vertices. -/
def Front (D : Finset V) (p : ℕ) (A : Finset (Row V)) : Prop :=
  ∀ b ∈ A, b.owner = p → b.label ∉ D

/-- A forest on the remaining sites of owner p emits only cycles in [s,t)
besides p, and can only target cycles in [s,t). -/
def Bounds (p s t : ℕ) (A : Finset (Row V)) : Prop :=
  ∀ a ∈ A, (a.owner = p ∨ s ≤ a.owner ∧ a.owner < t) ∧
    s ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ t

variable {p s t u : ℕ} {A B : Finset (Row V)} {D : Finset V} {x : V}

lemma good_split :
    Good D p A ↔ Front D p A ∧ Good D (p + 1) A := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨fun a ha e => h a ha (by omega), hs, fun a ha e => h a ha (by omega)⟩
  · rintro ⟨h₁, hs, h₂⟩
    refine ⟨hs, fun a ha he => ?_⟩
    by_cases e : a.owner = p
    · exact h₁ a ha e
    · exact h₂ a ha (by omega)

/-- Closing one slot removes exactly its label for all later child subtrees. -/
lemma good_close (hp : p < s) (hA : Bounds p s t A) :
    Good D s (insert ⟨x, p, s, t⟩ A) ↔ Good (insert x D) s A := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨fun a ha b hb => hs a (mem_insert_of_mem ha) b (mem_insert_of_mem hb),
      fun b hb hsb => ?_⟩
    obtain ⟨ho, _⟩ := hA b hb
    have hne : x ≠ b.label :=
      hs _ (mem_insert_self ..) b (mem_insert_of_mem hb) hsb (by dsimp; omega)
    exact fun he => (mem_insert.mp he).elim hne.symm (h b (mem_insert_of_mem hb) hsb)
  · rintro ⟨hs, h⟩
    constructor
    · intro a ha b hb hlo hhi
      rcases mem_insert.mp hb with rfl | hb
      · rcases mem_insert.mp ha with rfl | ha
        · exact False.elim ((Nat.not_le.mpr hp) hlo)
        · exact False.elim ((Nat.not_le.mpr hp) ((hA a ha).2.1.trans hlo))
      · rcases mem_insert.mp ha with rfl | ha
        · exact fun he => h b hb hlo (mem_insert.mpr (Or.inl he.symm))
        · exact hs a ha b hb hlo hhi
    · intro b hb hsb
      rcases mem_insert.mp hb with rfl | hb
      · exact False.elim ((Nat.not_le.mpr hp) hsb)
      · exact fun hD => h b hb hsb (mem_insert_of_mem hD)

/-- A new cycle includes its root and its own sites; its children additionally
exclude the root. -/
lemma good_open (hA : Bounds s (s + 1) t A) :
    Good D s (insert ⟨x, s, s + 1, t⟩ A) ↔
      x ∉ D ∧ Front D s A ∧ Good (insert x D) (s + 1) A := by
  rw [good_split, good_close (Nat.lt_succ_self _) hA]
  simp [Front, and_assoc]

/-- The child subtree ending at t and its siblings starting at t never mask
each other. This also covers repeated siblings on the same launch site. -/
lemma good_join (hp : p < s) (hst : s ≤ t)
    (hA : Bounds s (s + 1) t A) (hB : Bounds p t u B) :
    Good D s (A ∪ B) ↔ Good D s A ∧ Good D t B := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨⟨fun a ha b hb => hs a (mem_union_left _ ha) b (mem_union_left _ hb),
      fun a ha => h a (mem_union_left _ ha)⟩,
      ⟨fun a ha b hb => hs a (mem_union_right _ ha) b (mem_union_right _ hb),
       fun a ha hta => h a (mem_union_right _ ha) (hst.trans hta)⟩⟩
  · rintro ⟨⟨hsA, h₁⟩, ⟨hsB, h₂⟩⟩
    constructor
    · intro a ha b hb hlo hhi
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hsA a ha b hb hlo hhi
      · have := hA a ha
        have := hB b hb
        omega
      · have := hB a ha
        have := hA b hb
        omega
      · exact hsB a ha b hb hlo hhi
    · intro b hb hsb
      rcases mem_union.mp hb with hb | hb
      · exact h₁ b hb hsb
      · have := hB b hb
        exact h₂ b hb (by omega)

variable (ord : V → Finset E → List V)

/-- Emit one row per closed site and one at every child root. The preorder
cursor s has already passed all children previously placed at this site. -/
def rows : ℕ → ℕ → List V → CycleForest E → Finset (Row V)
  | _, _, [], _ => ∅
  | _, _, _ :: _, .nil => ∅
  | p, s, c :: cs, .skip F =>
      insert ⟨c, p, s, s + F.size⟩ (rows p s cs F)
  | p, s, c :: cs, .cons C K F =>
      insert ⟨c, s, s + 1, s + 1 + K.size⟩ (rows s (s + 1) (ord c C) K) ∪
        rows p (s + 1 + K.size) (c :: cs) F

lemma bounds_open (hA : Bounds s (s + 1) t A) (h : s + 1 ≤ t) :
    Bounds s (s + 1) t (insert ⟨x, s, s + 1, t⟩ A) := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨Or.inl rfl, le_rfl, h, le_rfl⟩
  · exact hA a ha

lemma rows_bounds (p s : ℕ) (l : List V) (F : CycleForest E) :
    Bounds p s (s + F.size) (rows ord p s l F) := by
  induction F generalizing p s l with
  | nil => cases l <;> simp [rows, Bounds]
  | skip F ih =>
    cases l with
    | nil => simp [rows, Bounds]
    | cons c cs =>
      rw [rows, CycleForest.size]
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨Or.inl rfl, le_rfl, Nat.le_add_right .., le_rfl⟩
      · exact ih p s cs a ha
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [rows, Bounds]
    | cons c cs =>
      rw [rows, CycleForest.size]
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · have := bounds_open (x := c) (ihK s (s+1) (ord c C)) (Nat.le_add_right ..) a ha
        omega
      · have := ihF p (s + 1 + K.size) (c :: cs) a ha
        omega

variable (H : WeightedMultigraph V E) [Fintype V] [Fintype E]

/-- All cycles use the same residual W; no inherited or prefix deletions. -/
def Unmasked (W : Finset V) : List V → CycleForest E → Prop
  | [], F => F = .nil
  | _ :: _, .nil => False
  | _ :: cs, .skip F => Unmasked W cs F
  | c :: cs, .cons C K F =>
      C ∈ H.polymersThrough c W ∧ Unmasked W (ord c C) K ∧ Unmasked W (c :: cs) F

lemma front_iff {W : Finset V} {l : List V} {F : CycleForest E}
    (hp : p < s) (hu : Unmasked ord H W l F) :
    Front D p (rows ord p s l F) ↔ ∀ v ∈ l, v ∉ D := by
  induction F generalizing p s l with
  | nil =>
    cases l <;> simp [Unmasked, rows, Front] at hu ⊢
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons c cs =>
      rw [rows]
      have h := ih hp (l := cs) hu
      simp only [Front, forall_mem_insert, List.forall_mem_cons] at h ⊢
      rw [h]
      simp
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons c cs =>
      rw [Unmasked] at hu
      rw [rows, ← ihF (s := s + 1 + K.size) (p := p) (by omega) hu.2.2]
      constructor
      · exact fun h a ha => h a (mem_union_right _ ha)
      · intro h a ha he
        rcases mem_union.mp ha with ha | ha
        · have := bounds_open (x := c) (rows_bounds ord s (s+1) (ord c C) K)
            (Nat.le_add_right ..) a ha
          omega
        · exact h a ha he

/-- The deleted-set test for a new cycle splits into the root test and a test
on all of its ordered sites, without requiring any injectivity of the order. -/
lemma polymer_sdiff (hord : H.IsOrientation ord) {W : Finset V} {C : Finset E} :
    C ∈ H.polymersThrough x (W \ D) ↔
      C ∈ H.polymersThrough x W ∧ x ∉ D ∧ ∀ v ∈ ord x C, v ∉ D := by
  rw [mem_polymersThrough, mem_polymersThrough, subset_inside_iff, subset_inside_iff]
  constructor
  · rintro ⟨hs, he, hc⟩
    refine ⟨⟨fun v hv => (mem_sdiff.mp (hs hv)).1, he, hc⟩,
      (mem_sdiff.mp (hs hc.1)).2, fun v hv => ?_⟩
    have h : v ∈ (ord x C).toFinset := List.mem_toFinset.mpr hv
    rw [hord x C he hc] at h
    exact (mem_sdiff.mp (hs (mem_erase.mp h).2)).2
  · rintro ⟨⟨hs, he, hc⟩, hx, h⟩
    refine ⟨fun v hv => mem_sdiff.mpr ⟨hs hv, ?_⟩, he, hc⟩
    by_cases e : v = x
    · exact e.symm ▸ hx
    · apply h
      rw [← List.mem_toFinset, hord x C he hc]
      exact mem_erase.mpr ⟨e, hv⟩

lemma erased (W D : Finset V) (x : V) : (W \ D).erase x = W \ insert x D := by
  ext v
  simp only [mem_erase, mem_sdiff, mem_insert, not_or]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

/-- Exact separation of the unmasked recursive object and the binary tests for
a forest with an arbitrary inherited set of deletions. -/
theorem stack_iff (hord : H.IsOrientation ord) (W D : Finset V) (l : List V)
    (F : CycleForest E) (hp : p < s) :
    H.IsStack ord (W \ D) l F ↔
      Unmasked ord H W l F ∧ Good D s (rows ord p s l F) := by
  induction F generalizing p s D l with
  | nil => cases l <;> simp [IsStack, Unmasked, rows, Good, Safe]
  | skip F ih =>
    cases l with
    | nil => simp [IsStack, Unmasked]
    | cons c cs =>
      rw [IsStack, Unmasked, rows, erased, ih (insert c D) cs hp,
        good_close hp (rows_bounds ord p s cs F)]
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [IsStack, Unmasked]
    | cons c cs =>
      rw [IsStack, Unmasked, rows, erased, polymer_sdiff ord H hord,
        ihK (insert c D) (ord c C) (Nat.lt_succ_self s),
        ihF (s := s+1+K.size) (p := p) D (c :: cs) (by omega)]
      have hb := rows_bounds ord s (s+1) (ord c C) K
      rw [good_join hp (by omega : s ≤ s+1+K.size)
          (bounds_open (x := c) hb (Nat.le_add_right ..))
          (rows_bounds ord p (s+1+K.size) (c :: cs) F),
        good_open hb]
      by_cases hu : Unmasked ord H W (ord c C) K
      · rw [front_iff ord H (Nat.lt_succ_self s) hu]
        simp only [and_assoc, and_left_comm, and_comm]
      · simp [hu]

/-- The root always masks every descendant. -/
def treeRows (x : V) (T : (_ : Finset E) × CycleForest E) : Finset (Row V) :=
  insert ⟨x, 0, 1, 1 + T.2.size⟩ (rows ord 0 1 (ord x T.1) T.2)

/-- Local legality, root and order, *without* any ancestor tests. -/
def Candidate (W : Finset V) (x : V) (k : ℕ) (T : (_ : Finset E) × CycleForest E) : Prop :=
  T.1 ∈ H.polymersThrough x W ∧ Unmasked ord H W (ord x T.1) T.2 ∧ T.2.size = k

variable [DecidableEq E]

/-- Correctness of the local mask interpretation for the actual tree set used
in the coefficient expansion. -/
theorem mem_trees_iff (hord : H.IsOrientation ord) (W : Finset V) (x : V) (k : ℕ)
    (T : (_ : Finset E) × CycleForest E) :
    T ∈ H.trees ord W x k ↔ Candidate ord H W x k T ∧ Safe (treeRows ord x T) := by
  have h := stack_iff ord H hord W {x} (ord x T.1) T.2 (Nat.zero_lt_one)
  rw [sdiff_singleton_eq_erase] at h
  have hroot := good_close (D := ∅) (x := x) Nat.zero_lt_one
    (rows_bounds ord 0 1 (ord x T.1) T.2)
  simp [Good] at hroot
  rw [WeightedMultigraph.mem_trees, h, Candidate, treeRows]
  rw [hroot]
  simp only [Good, mem_singleton, and_assoc, and_left_comm, and_comm]

section Factors
variable {N : ℕ} {σ : Type*} (read : Fin N → σ → Option (Row V))

/-- Padding emits no record. -/
def emitted (z : Fin N → σ) : Finset (Row V) :=
  univ.biUnion fun i => (read i (z i)).toFinset

lemma mem_emitted {z : Fin N → σ} {a : Row V} :
    a ∈ emitted read z ↔ ∃ i, read i (z i) = some a := by
  simp only [emitted, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def]

def check : Option (Row V) → Option (Row V) → ℝ
  | some a, some b =>
      if a.lo ≤ b.owner ∧ b.owner < a.hi ∧ a.label = b.label then 0 else 1
  | _, _ => 1

lemma check_bound (a b : Option (Row V)) : |check a b| ≤ 1 := by
  cases a <;> cases b <;> simp [check]
  split_ifs <;> simp

/-- Exactly N² pair factors, even when the number of emitted rows varies. -/
def factors (ij : Fin (N * N)) : PairFactor N σ :=
  let i := (finProdFinEquiv.symm ij : Fin N × Fin N).1
  let j := (finProdFinEquiv.symm ij : Fin N × Fin N).2
  ⟨i, j, fun a b => check (read i a) (read j b), fun _ _ => check_bound _ _⟩

theorem prod_eq_indicator (z : Fin N → σ) [Decidable (Safe (emitted read z))] :
    prodFactors (fun ij => (factors read ij).toFactor) z =
      if Safe (emitted read z) then 1 else 0 := by
  split_ifs with hs
  · refine prod_eq_one fun ij _ => ?_
    let i := (finProdFinEquiv.symm ij : Fin N × Fin N).1
    let j := (finProdFinEquiv.symm ij : Fin N × Fin N).2
    change check (read i (z i)) (read j (z j)) = 1
    cases hi : read i (z i) with
    | none => simp [check]
    | some a =>
      cases hj : read j (z j) with
      | none => simp [check]
      | some b =>
        rw [check]
        exact if_neg fun he => hs a ((mem_emitted read).mpr ⟨i, hi⟩)
          b ((mem_emitted read).mpr ⟨j, hj⟩) he.1 he.2.1 he.2.2
  · unfold Safe at hs
    push Not at hs
    obtain ⟨a, ha, b, hb, hlo, hhi, he⟩ := hs
    obtain ⟨i, hi⟩ := (mem_emitted read).mp ha
    obtain ⟨j, hj⟩ := (mem_emitted read).mp hb
    refine prod_eq_zero (mem_univ (finProdFinEquiv (i, j))) ?_
    simp [factors, PairFactor.toFactor, hi, hj, check, hlo, hhi, he]

/-- For any fixed local reader and candidate configuration, the mask factors
agree pointwise with the original residual-dependent tree indicator. -/
theorem prod_eq_tree_indicator (hord : H.IsOrientation ord) (W : Finset V) (x : V) (k : ℕ)
    (T : (_ : Finset E) × CycleForest E) (z : Fin N → σ)
    (hu : Candidate ord H W x k T) (he : emitted read z = treeRows ord x T) :
    prodFactors (fun ij => (factors read ij).toFactor) z =
      if T ∈ H.trees ord W x k then 1 else 0 := by
  classical
  simp only [prod_eq_indicator, he, mem_trees_iff ord H hord W x k T, hu, true_and]

end Factors
end CriticalCounting.Ising.AncestorMask
