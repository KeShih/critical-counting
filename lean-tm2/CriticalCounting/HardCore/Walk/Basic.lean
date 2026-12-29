import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Simple paths and the simple-path Green kernels `G_j`, `G` (Appendix C, first bound of (G1))

Paper, Appendix C ("Simple-walk geometry"):

> Fix `d = Δ − 1` as above. [...] A directed state chooses among `d` nonreverse slots, with
> missing slots terminating the walk. Let `G_j(x, y)` be the sum of `d^{−j}` over vertex-simple
> paths of length `j`, and let `G = Σ_{j≥0} G_j`, `G_{≤R} = Σ_{j≤R} G_j`.

and, Appendix C.1, the first bound of (G1): `Σ_y G_j(x, y) ≤ C`.

## Definitions

* `step G p`: the one-vertex extensions `w :: p` of a list `p = v :: _` by a neighbour `w` of its
  head `v` that is not yet on `p` (lists are stored *head first*: the head is the current end of
  the path, the last entry is its start);
* `ext G j l₀`: the `j`-fold extensions of `l₀`;
* `spaths G j x = ext G j [x]`: the vertex-simple paths of length `j` starting at `x`
  (characterized in `mem_spaths`: exactly the duplicate-free adjacency chains of length `j + 1`
  ending, in list order, at `x`);
* `greenJ G d j x y = G_j(x, y)`: `d^{−j}` times the number of simple paths of length `j` from
  `x` to `y`; `green G d x y = G(x, y) = Σ_{j < |V|} G_j(x, y)` (no simple path has length
  `≥ |V|`, `greenJ_eq_zero_of_card_le`, so this is the paper's full sum `Σ_{j ≥ 0}`).

## Main results

* `mem_ext`, `mem_spaths`: the characterization of the enumerations.
* `card_spaths_succ_le`: at most `(d + 1) d^j` simple paths of length `j + 1` start at any vertex
  of a graph of maximum degree `≤ d + 1` (each later step avoids the previous vertex).
* `sum_greenJ_le`: **the first bound of (G1)**, `Σ_y G_j(x, y) ≤ (d + 1)/d` for `d ≥ 1`.

## Deviations

* The graph is any finite simple graph of maximum degree `≤ d + 1` (the hard-core
  `PortNumbering` of `HardCore/History.lean` gives this bound: `degree_le_of_portNumbering` in
  `Walk/Bridge.lean`).  "Missing slots terminate" is automatic: a path only
  uses existing edges, and the weight `d^{−j}` does not depend on the degrees.
* The constant is explicit: `C = (d + 1)/d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Enumeration of simple paths -/

/-- The one-vertex extensions of a list `v :: p` (head first) by a neighbour of `v` not on the
list. -/
def step : List V → Finset (List V)
  | [] => ∅
  | v :: p => ((G.neighborFinset v).filter (fun w => w ∉ v :: p)).image (fun w => w :: v :: p)

/-- The `j`-fold extensions of a list. -/
def ext : ℕ → List V → Finset (List V)
  | 0, l => {l}
  | j + 1, l => (ext j l).biUnion (step G)

/-- Vertex-simple paths of length `j` starting at `x`, stored head first (the head is the
current end, the last entry is `x`). -/
def spaths (j : ℕ) (x : V) : Finset (List V) := ext G j [x]

variable {G}

lemma mem_step {p q : List V} :
    q ∈ step G p ↔ ∃ v p' w, p = v :: p' ∧ G.Adj v w ∧ w ∉ p ∧ q = w :: p := by
  cases p with
  | nil => simp [step]
  | cons v p' =>
    simp only [step, mem_image, mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, ⟨hvw, hw⟩, rfl⟩
      exact ⟨v, p', w, rfl, hvw, hw, rfl⟩
    · rintro ⟨v', p'', w, h, hvw, hw, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨w, ⟨hvw, hw⟩, rfl⟩

lemma tail_of_mem_step {p q : List V} (h : q ∈ step G p) : q.tail = p := by
  obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 h
  rfl

lemma ext_zero (l : List V) : ext G 0 l = {l} := rfl

lemma ext_succ (j : ℕ) (l : List V) : ext G (j + 1) l = (ext G j l).biUnion (step G) := rfl

/-- **Characterization of the enumeration.** For a nonempty simple chain `l₀`, the `j`-fold
extensions of `l₀` are exactly the duplicate-free adjacency chains of length `j + |l₀|` having
`l₀` as a suffix. -/
theorem mem_ext {l₀ : List V} (hne : l₀ ≠ []) (hnd : l₀.Nodup) (hc : l₀.IsChain G.Adj)
    {j : ℕ} {l : List V} :
    l ∈ ext G j l₀ ↔ l.length = j + l₀.length ∧ l₀ <:+ l ∧ l.Nodup ∧ l.IsChain G.Adj := by
  induction j generalizing l with
  | zero =>
    simp only [ext_zero, mem_singleton, zero_add]
    constructor
    · rintro rfl
      exact ⟨rfl, List.suffix_refl _, hnd, hc⟩
    · rintro ⟨hl, hs, -, -⟩
      exact (hs.eq_of_length hl.symm).symm
  | succ j ih =>
    simp only [ext_succ, mem_biUnion]
    constructor
    · rintro ⟨p, hp, hq⟩
      obtain ⟨hlen, hsuf, hpnd, hpc⟩ := ih.1 hp
      obtain ⟨v, p', w, rfl, hvw, hw, rfl⟩ := mem_step.1 hq
      refine ⟨by simp [hlen]; omega, hsuf.trans (List.suffix_cons _ _),
        List.nodup_cons.2 ⟨hw, hpnd⟩, ?_⟩
      exact List.isChain_cons_cons.2 ⟨hvw.symm, hpc⟩
    · rintro ⟨hlen, hsuf, hnd', hc'⟩
      cases l with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons w p =>
        have hplen : p.length = j + l₀.length := by simp at hlen; omega
        have hsuf' : l₀ <:+ p := by
          rcases List.suffix_cons_iff.1 hsuf with h | h
          · subst h; simp only [List.length_cons] at hplen; omega
          · exact h
        have hpnd : p.Nodup := (List.nodup_cons.1 hnd').2
        have hpc : p.IsChain G.Adj := hc'.tail
        refine ⟨p, ih.2 ⟨hplen, hsuf', hpnd, hpc⟩, ?_⟩
        cases p with
        | nil => exact absurd (List.eq_nil_of_suffix_nil hsuf') hne
        | cons v p' =>
          exact mem_step.2 ⟨v, p', w, rfl, (List.isChain_cons_cons.1 hc').1.symm,
            (List.nodup_cons.1 hnd').1, rfl⟩

/-- Simple paths of length `j` from `x`: duplicate-free adjacency chains of length `j + 1`
whose last entry is `x` (the list is read from the current end back to `x`). -/
theorem mem_spaths {j : ℕ} {x : V} {l : List V} :
    l ∈ spaths G j x ↔ l.length = j + 1 ∧ [x] <:+ l ∧ l.Nodup ∧ l.IsChain G.Adj :=
  mem_ext (List.cons_ne_nil _ _) (List.nodup_singleton x) (List.isChain_singleton x)

lemma ne_nil_of_mem_ext {l₀ l : List V} (hne : l₀ ≠ []) {j : ℕ} (h : l ∈ ext G j l₀) : l ≠ [] := by
  induction j generalizing l with
  | zero => rw [ext_zero, mem_singleton] at h; exact h ▸ hne
  | succ j _ =>
    rw [ext_succ, mem_biUnion] at h
    obtain ⟨p, -, hq⟩ := h
    obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 hq
    exact List.cons_ne_nil _ _

lemma length_of_mem_ext {l₀ l : List V} {j : ℕ} (h : l ∈ ext G j l₀) :
    l.length = j + l₀.length := by
  induction j generalizing l with
  | zero => rw [ext_zero, mem_singleton] at h; subst h; simp
  | succ j ih =>
    rw [ext_succ, mem_biUnion] at h
    obtain ⟨p, hp, hq⟩ := h
    obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 hq
    have := ih hp
    simp only [List.length_cons] at this ⊢
    omega

/-- `ext` composes: extending `i + j` times is extending `j` times each `i`-fold extension. -/
lemma ext_add (i j : ℕ) (l : List V) : ext G (i + j) l = (ext G i l).biUnion (ext G j) := by
  induction j with
  | zero =>
    show ext G i l = (ext G i l).biUnion (fun l => {l})
    rw [Finset.biUnion_singleton_eq_self]
  | succ j ih =>
    rw [← add_assoc, ext_succ, ih, Finset.biUnion_biUnion]
    rfl

/-- An `j`-fold extension drops back to the original list. -/
lemma drop_of_mem_ext {j : ℕ} {p l : List V} (h : l ∈ ext G j p) : l.drop j = p := by
  induction j generalizing l with
  | zero => rw [ext_zero, mem_singleton] at h; simp [h]
  | succ j ih =>
    rw [ext_succ, mem_biUnion] at h
    obtain ⟨r, hr, hl⟩ := h
    obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 hl
    rw [List.drop_succ_cons]
    exact ih hr

/-- Extensions of distinct lists are disjoint (the suffix is recovered). -/
lemma ext_pairwiseDisjoint (j : ℕ) (s : Finset (List V)) :
    (s : Set (List V)).PairwiseDisjoint (ext G j) := by
  intro p _ q _ hpq
  rw [Function.onFun, Finset.disjoint_left]
  intro l hlp hlq
  exact hpq ((drop_of_mem_ext hlp).symm.trans (drop_of_mem_ext hlq))

lemma step_pairwiseDisjoint (s : Finset (List V)) :
    (s : Set (List V)).PairwiseDisjoint (step G) := by
  intro p _ q _ hpq
  rw [Function.onFun, Finset.disjoint_left]
  intro l hlp hlq
  exact hpq ((tail_of_mem_step hlp).symm.trans (tail_of_mem_step hlq))

/-- No simple path has `|V|` or more steps. -/
lemma spaths_eq_empty_of_card_le {j : ℕ} (hj : Fintype.card V ≤ j) (x : V) :
    spaths G j x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨hlen, -, hnd, -⟩ := mem_spaths.1 hl
  have := hnd.length_le_card
  omega

/-! ### Counting: at most `(d + 1) d^j` paths -/

lemma card_step_le_degree (v : V) (p : List V) :
    (step G (v :: p)).card ≤ G.degree v := by
  rw [step, ← G.card_neighborFinset_eq_degree]
  exact card_image_le.trans (card_filter_le _ _)

/-- After the first step the previous vertex is excluded: at most `deg v − 1` extensions. -/
lemma card_step_le_pred (v u : V) (p : List V) (hvu : G.Adj v u) :
    (step G (v :: u :: p)).card + 1 ≤ G.degree v := by
  rw [step, ← G.card_neighborFinset_eq_degree]
  have hsub : (G.neighborFinset v).filter (fun w => w ∉ v :: u :: p) ⊆
      (G.neighborFinset v).erase u := by
    intro w hw
    simp only [mem_filter, List.mem_cons, not_or] at hw
    exact mem_erase.2 ⟨hw.2.2.1, hw.1⟩
  have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 hvu
  calc (((G.neighborFinset v).filter (fun w => w ∉ v :: u :: p)).image
          (fun w => w :: v :: u :: p)).card + 1
      ≤ ((G.neighborFinset v).erase u).card + 1 :=
        Nat.add_le_add_right (card_image_le.trans (card_le_card hsub)) 1
    _ = (G.neighborFinset v).card := card_erase_add_one hu

variable {d : ℕ}

/-- In a graph of maximum degree `≤ d + 1`, an adjacency chain of length `≥ 2` has at most `d`
one-step extensions. -/
lemma card_step_le_of_two_le (hdeg : ∀ v, G.degree v ≤ d + 1) {p : List V}
    (hp : 2 ≤ p.length) (hc : p.IsChain G.Adj) : (step G p).card ≤ d := by
  match p, hp, hc with
  | v :: u :: p', _, hc =>
    have := card_step_le_pred v u p' (List.isChain_cons_cons.1 hc).1
    have := hdeg v
    omega

/-- Extensions of a simple chain of length `≥ 2`: at most `d^j`. -/
lemma card_ext_le (hdeg : ∀ v, G.degree v ≤ d + 1) {l₀ : List V} (hne : l₀ ≠ [])
    (hnd : l₀.Nodup) (hc : l₀.IsChain G.Adj) (h2 : 2 ≤ l₀.length) (j : ℕ) :
    (ext G j l₀).card ≤ d ^ j := by
  induction j with
  | zero => simp [ext_zero]
  | succ j ih =>
    rw [ext_succ, pow_succ]
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ ext G j l₀, (step G p).card ≤ ∑ _p ∈ ext G j l₀, d := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hlen, -, -, hpc⟩ := (mem_ext hne hnd hc).1 hp
          exact card_step_le_of_two_le hdeg (by omega) hpc
      _ = (ext G j l₀).card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ d ^ j * d := Nat.mul_le_mul_right _ ih

/-- **Path count.** At most `(d + 1) d^j` simple paths of length `j + 1` start at `x`. -/
theorem card_spaths_succ_le (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x : V) :
    (spaths G (j + 1) x).card ≤ (d + 1) * d ^ j := by
  induction j with
  | zero =>
    simp only [spaths, zero_add, ext_succ, ext_zero, singleton_biUnion, pow_zero, mul_one]
    exact (card_step_le_degree x []).trans (hdeg x)
  | succ j ih =>
    rw [spaths, ext_succ, pow_succ, ← mul_assoc]
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ ext G (j + 1) [x], (step G p).card ≤ ∑ _p ∈ ext G (j + 1) [x], d := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hlen, -, -, hpc⟩ := mem_spaths.1 hp
          exact card_step_le_of_two_le hdeg (by omega) hpc
      _ = (spaths G (j + 1) x).card * d := by rw [sum_const, smul_eq_mul]; rfl
      _ ≤ (d + 1) * d ^ j * d := Nat.mul_le_mul_right _ ih

/-! ### The Green kernels -/

variable (G d)

/-- `G_j(x, y)`: the sum of `d^{−j}` over vertex-simple paths of length `j` from `x` to `y`. -/
def greenJ (j : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ spaths G j x, if p.head? = some y then ((d : ℝ) ^ j)⁻¹ else 0

/-- `G(x, y) = Σ_j G_j(x, y)` (terms with `j ≥ |V|` vanish, `greenJ_eq_zero_of_card_le`). -/
def green (x y : V) : ℝ := ∑ j ∈ range (Fintype.card V), greenJ G d j x y

variable {G d}

lemma greenJ_nonneg (j : ℕ) (x y : V) : 0 ≤ greenJ G d j x y :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma green_nonneg (x y : V) : 0 ≤ green G d x y := sum_nonneg fun _ _ => greenJ_nonneg _ _ _

lemma greenJ_eq_zero_of_card_le {j : ℕ} (hj : Fintype.card V ≤ j) (x y : V) :
    greenJ G d j x y = 0 := by
  simp [greenJ, spaths_eq_empty_of_card_le hj]

/-- The row sum of `G_j` is `d^{−j}` times the number of simple paths of length `j`. -/
lemma sum_greenJ (j : ℕ) (x : V) :
    ∑ y, greenJ G d j x y = (spaths G j x).card * ((d : ℝ) ^ j)⁻¹ := by
  unfold greenJ
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨v, p', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_ext (List.cons_ne_nil x []) hp)
  simp only [List.head?_cons, Option.some.injEq]
  rw [Finset.sum_ite_eq]
  simp

/-- **The first bound of (G1):** `Σ_y G_j(x, y) ≤ (d + 1)/d` in a graph of maximum degree
`≤ d + 1`, `d ≥ 1`. -/
theorem sum_greenJ_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x : V) :
    ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_greenJ]
  cases j with
  | zero =>
    simp only [spaths, ext_zero, card_singleton, Nat.cast_one, pow_zero, inv_one, mul_one]
    rw [le_div_iff₀ hd0]; linarith
  | succ j =>
    have hc : ((spaths G (j + 1) x).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j := by
      exact_mod_cast card_spaths_succ_le hdeg j x
    have hpow : (0 : ℝ) < (d : ℝ) ^ (j + 1) := by positivity
    calc ((spaths G (j + 1) x).card : ℝ) * ((d : ℝ) ^ (j + 1))⁻¹
        ≤ ((d : ℝ) + 1) * (d : ℝ) ^ j * ((d : ℝ) ^ (j + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((d : ℝ) + 1) / d := by
          rw [pow_succ]; field_simp

end CriticalCounting.HardCore.Walk
