import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simple paths as one finite set; weights, reversal, splitting (Appendix C.2, preliminaries)

Paper, Appendix C.2 ("Raw scores and chronological windows"):

> Write `G_j(x, z)` for the weight `d^{−j}` sum of simple paths of length `j`, and `G = Σ_j G_j`.

This file collects the path combinatorics used by every estimate of Appendix C.2: the
simple-path kernels `G_j` of `Walk/Basic.lean` written as sums over the finite set `SP G` of all
simple paths, with the weight `wt d l = d^{−(|l| − 1)}`.

## Definitions

* `SP G`: all simple paths of `G` (nonempty, duplicate-free adjacency chains; lists are stored
  *head first* as in `Walk/Basic.lean`: `l.head?` is the current end, `l.getLast?` the start);
  `mem_SP` characterizes it.
* `wt d l = d^{−(|l|−1)}`, the raw weight of a path of length `|l| − 1`.
* `greenS G d S x y = Σ_{j ∈ S} G_j(x, y)` for a finite set of lengths `S`; the paper's
  `G_{≤r} = greenS (range (r+1))`, `G_{[a,b]} = greenS (Icc a b)`, `G_{<r} = greenS (range r)`.
* `greenD G d x D = G(x, D) = Σ_{z ∈ D} G(x, z)`.

## Main results

* `greenJ_eq_sum_SP`, `greenS_eq_sum_SP`, `green_eq_sum_SP`: the kernels as sums over `SP`.
* `greenJ_symm`, `greenS_symm`, `green_symm`: **reversal**, `G_j(x, y) = G_j(y, x)`.
* `sum_le_sum_of_injOn'`: weighted sums along an injection (the counting device of all
  decompositions below).
* `sum_greenS_mul_greenS`: the convolution `Σ_w G_S(x, w) G_T(w, z)` as a sum over pairs of
  paths glued at a common vertex.
* `greenJ_add_le`: **splitting**, `G_{a+b}(x, z) ≤ Σ_w G_a(x, w) G_b(w, z)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

/-! ### Weighted sums along injections -/

/-- Sums along an injection: if `φ` maps `s` injectively into `t`, `f ≤ g ∘ φ` on `s` and
`g ≥ 0` on `t`, then `Σ_s f ≤ Σ_t g`. -/
lemma sum_le_sum_of_injOn' {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {f : ι → ℝ} {g : κ → ℝ} (φ : ι → κ) (hφ : Set.InjOn φ s) (hmap : ∀ a ∈ s, φ a ∈ t)
    (hfg : ∀ a ∈ s, f a ≤ g (φ a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (φ a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image φ, g b := (sum_image hφ).symm
    _ ≤ ∑ b ∈ t, g b := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmap)
        fun b hb _ => hg b hb

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### All simple paths -/

/-- All simple paths of `G` (head first). -/
def SP : Finset (List V) :=
  (range (Fintype.card V)).biUnion fun j => univ.biUnion (spaths G j)

variable {G}

lemma mem_SP {l : List V} : l ∈ SP G ↔ l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj := by
  simp only [SP, mem_biUnion, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨j, -, x, hx⟩
    obtain ⟨hlen, -, hnd, hc⟩ := mem_spaths.1 hx
    exact ⟨fun h => by simp [h] at hlen, hnd, hc⟩
  · rintro ⟨hne, hnd, hc⟩
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
    refine ⟨l.length - 1, ?_, l.getLast hne, mem_spaths.2 ⟨by omega, ?_, hnd, hc⟩⟩
    · have := hnd.length_le_card; omega
    · rw [List.singleton_suffix_iff_getLast?_eq_some, List.getLast?_eq_some_getLast hne]

lemma mem_spaths_iff_SP {j : ℕ} {x : V} {l : List V} :
    l ∈ spaths G j x ↔ l ∈ SP G ∧ l.length = j + 1 ∧ l.getLast? = some x := by
  rw [mem_spaths, mem_SP, List.singleton_suffix_iff_getLast?_eq_some]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun h => by simp [h] at h1, h3, h4⟩, h1, h2⟩
  · rintro ⟨⟨-, h3, h4⟩, h1, h2⟩
    exact ⟨h1, h2, h3, h4⟩

lemma ne_nil_of_mem_SP {l : List V} (h : l ∈ SP G) : l ≠ [] := (mem_SP.1 h).1

lemma length_lt_of_mem_SP {l : List V} (h : l ∈ SP G) : l.length - 1 < Fintype.card V := by
  have := (mem_SP.1 h).2.1.length_le_card
  have := List.length_pos_of_ne_nil (mem_SP.1 h).1
  omega

lemma reverse_mem_SP {l : List V} (h : l ∈ SP G) : l.reverse ∈ SP G := by
  obtain ⟨hne, hnd, hc⟩ := mem_SP.1 h
  refine mem_SP.2 ⟨by simpa using hne, List.nodup_reverse.2 hnd, ?_⟩
  rw [List.isChain_reverse]
  exact hc.imp fun a b h => h.symm

/-! ### Weights and the kernels as sums over `SP` -/

variable (d : ℕ)

/-- The raw weight `d^{−(|l| − 1)}` of a path of length `|l| − 1`. -/
def wt (l : List V) : ℝ := ((d : ℝ) ^ (l.length - 1))⁻¹

lemma wt_nonneg (l : List V) : 0 ≤ wt d l := by unfold wt; positivity

variable (G)

/-- `G_S(x, y) = Σ_{j ∈ S} G_j(x, y)` for a finite set `S` of lengths. -/
def greenS (S : Finset ℕ) (x y : V) : ℝ := ∑ j ∈ S, greenJ G d j x y

/-- `G(x, D) = Σ_{z ∈ D} G(x, z)`. -/
def greenD (x : V) (D : Finset V) : ℝ := ∑ z ∈ D, green G d x z

variable {G d}

lemma greenS_nonneg (S : Finset ℕ) (x y : V) : 0 ≤ greenS G d S x y :=
  sum_nonneg fun _ _ => greenJ_nonneg _ _ _

lemma greenD_nonneg (x : V) (D : Finset V) : 0 ≤ greenD G d x D :=
  sum_nonneg fun _ _ => green_nonneg _ _

lemma green_eq_greenS (x y : V) : green G d x y = greenS G d (range (Fintype.card V)) x y := rfl

theorem greenJ_eq_sum_SP (j : ℕ) (x y : V) :
    greenJ G d j x y = ∑ l ∈ SP G,
      if l.length = j + 1 ∧ l.getLast? = some x ∧ l.head? = some y then wt d l else 0 := by
  rw [greenJ, ← sum_filter, ← sum_filter]
  have hs : spaths G j x = (SP G).filter (fun l => l.length = j + 1 ∧ l.getLast? = some x) := by
    ext l; rw [mem_spaths_iff_SP, mem_filter]
  rw [hs, filter_filter]
  refine sum_congr (by simp only [and_assoc]) fun l hl => ?_
  rw [mem_filter] at hl
  simp [wt, hl.2.1]

theorem greenS_eq_sum_SP (S : Finset ℕ) (x y : V) :
    greenS G d S x y = ∑ l ∈ SP G,
      if l.length - 1 ∈ S ∧ l.getLast? = some x ∧ l.head? = some y then wt d l else 0 := by
  rw [greenS]
  simp_rw [greenJ_eq_sum_SP]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hl)
  by_cases h : l.length - 1 ∈ S ∧ l.getLast? = some x ∧ l.head? = some y
  · rw [if_pos h, sum_eq_single (l.length - 1)]
    · rw [if_pos ⟨by omega, h.2⟩]
    · intro b _ hb
      rw [if_neg]; rintro ⟨h1, -⟩; omega
    · intro hb; exact absurd h.1 hb
  · rw [if_neg h]
    refine sum_eq_zero fun j hj => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by rw [h1]; simpa using hj, h2⟩

theorem green_eq_sum_SP (x y : V) :
    green G d x y = ∑ l ∈ SP G,
      if l.getLast? = some x ∧ l.head? = some y then wt d l else 0 := by
  rw [green_eq_greenS, greenS_eq_sum_SP]
  refine sum_congr rfl fun l hl => ?_
  have := length_lt_of_mem_SP hl
  simp [mem_range, this]

/-! ### Reversal -/

lemma sum_SP_reverse (F : List V → ℝ) : ∑ l ∈ SP G, F l.reverse = ∑ l ∈ SP G, F l := by
  refine sum_nbij' (fun l => l.reverse) (fun l => l.reverse) (fun l hl => reverse_mem_SP hl)
    (fun l hl => reverse_mem_SP hl) (fun l _ => List.reverse_reverse l)
    (fun l _ => List.reverse_reverse l) fun l _ => rfl

/-- **Reversal**: `G_S(x, y) = G_S(y, x)`. -/
theorem greenS_symm (S : Finset ℕ) (x y : V) : greenS G d S x y = greenS G d S y x := by
  rw [greenS_eq_sum_SP, greenS_eq_sum_SP, ← sum_SP_reverse]
  refine sum_congr rfl fun l _ => ?_
  simp only [List.length_reverse, List.getLast?_reverse, List.head?_reverse, wt]
  by_cases h : l.length - 1 ∈ S
  · simp only [h, true_and]
    by_cases h1 : l.head? = some x <;> by_cases h2 : l.getLast? = some y <;> simp [h1, h2]
  · simp [h]

theorem greenJ_symm (j : ℕ) (x y : V) : greenJ G d j x y = greenJ G d j y x := by
  have := greenS_symm (G := G) (d := d) {j} x y
  simpa [greenS] using this

theorem green_symm (x y : V) : green G d x y = green G d y x := greenS_symm _ x y

/-! ### Convolutions as sums over glued pairs -/

/-- The convolution `Σ_w G_S(x, w) G_T(w, z)` is the weighted number of pairs of simple paths,
the first from `x` (length in `S`), the second from its end to `z` (length in `T`). -/
theorem sum_greenS_mul_greenS (S T : Finset ℕ) (x z : V) :
    ∑ w, greenS G d S x w * greenS G d T w z =
      ∑ p ∈ SP G ×ˢ SP G, if p.1.length - 1 ∈ S ∧ p.1.getLast? = some x ∧
        p.2.length - 1 ∈ T ∧ p.2.getLast? = p.1.head? ∧ p.2.head? = some z
        then wt d p.1 * wt d p.2 else 0 := by
  simp_rw [greenS_eq_sum_SP, sum_mul_sum, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hl)
  rw [sum_eq_single v]
  · simp only [List.head?_cons]
    split_ifs <;> simp_all
  · intro w _ hw
    rw [if_neg, zero_mul]
    rintro ⟨-, -, h⟩
    exact hw (Option.some.inj h).symm
  · simp

/-! ### Splitting at a position -/

lemma drop_mem_SP {l : List V} (h : l ∈ SP G) {b : ℕ} (hb : b < l.length) : l.drop b ∈ SP G := by
  obtain ⟨-, hnd, hc⟩ := mem_SP.1 h
  refine mem_SP.2 ⟨?_, hnd.sublist (List.drop_sublist _ _), hc.drop _⟩
  intro h0; have := congrArg List.length h0; simp at this; omega

lemma take_mem_SP {l : List V} (h : l ∈ SP G) {b : ℕ} (hb : 0 < b) : l.take b ∈ SP G := by
  obtain ⟨hne, hnd, hc⟩ := mem_SP.1 h
  refine mem_SP.2 ⟨?_, hnd.sublist (List.take_sublist _ _), hc.take _⟩
  intro h0
  rw [List.take_eq_nil_iff] at h0
  rcases h0 with h0 | h0
  · omega
  · exact hne h0

/-- Cutting a simple path `P` at its vertex `P[m]`: the piece `P.drop m` (from the start to
`P[m]`) and the piece `P.take (m + 1)` (from `P[m]` to the end). -/
lemma split_spec {P : List V} (hP : P ∈ SP G) {m : ℕ} (hm : m < P.length) :
    P.drop m ∈ SP G ∧ P.take (m + 1) ∈ SP G ∧ (P.drop m).getLast? = P.getLast? ∧
      (P.drop m).head? = P[m]? ∧ (P.take (m + 1)).getLast? = P[m]? ∧
      (P.take (m + 1)).head? = P.head? ∧ (P.drop m).length = P.length - m ∧
      (P.take (m + 1)).length = m + 1 ∧ wt d P = wt d (P.drop m) * wt d (P.take (m + 1)) ∧
      (P.take (m + 1)).take m ++ P.drop m = P := by
  refine ⟨drop_mem_SP hP hm, take_mem_SP hP (by omega), ?_, List.head?_drop, ?_, ?_,
    List.length_drop, by simp; omega, ?_, ?_⟩
  · rw [List.getLast?_drop, if_neg (by omega)]
  · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hm]
    rfl
  · rw [List.head?_take, if_neg (by omega)]
  · simp only [wt, List.length_drop, List.length_take]
    rw [← mul_inv, ← pow_add]
    congr 2; omega
  · rw [List.take_take, show min m (m + 1) = m by omega, List.take_append_drop]

/-- **Splitting**: `G_{a+b}(x, z) ≤ Σ_w G_a(x, w) G_b(w, z)` (cut a simple path after `a`
steps). -/
theorem greenJ_add_le (a b : ℕ) (x z : V) :
    greenJ G d (a + b) x z ≤ ∑ w, greenJ G d a x w * greenJ G d b w z := by
  have hconv := sum_greenS_mul_greenS (G := G) (d := d) {a} {b} x z
  simp only [greenS, sum_singleton] at hconv
  rw [hconv, greenJ_eq_sum_SP, ← sum_filter, ← sum_filter]
  refine sum_le_sum_of_injOn' (fun l => (l.drop b, l.take (b + 1))) ?_ ?_ ?_ ?_
  · intro l hl l' hl' heq
    simp only [coe_filter] at hl hl'
    simp only [Prod.mk.injEq] at heq
    rw [← List.take_append_drop b l, ← List.take_append_drop b l', heq.1]
    have h1 : l.take b = (l.take (b + 1)).take b := by rw [List.take_take]; simp
    have h2 : l'.take b = (l'.take (b + 1)).take b := by rw [List.take_take]; simp
    rw [h1, h2, heq.2]
  · intro l hl
    rw [mem_filter] at hl ⊢
    obtain ⟨hSP, hlen, hx, hz⟩ := hl
    refine ⟨mem_product.2 ⟨drop_mem_SP hSP (by omega), take_mem_SP hSP (by omega)⟩, ?_⟩
    simp only [mem_singleton, List.length_drop, List.length_take]
    refine ⟨by omega, ?_, by omega, ?_, ?_⟩
    · rw [List.getLast?_drop, if_neg (by omega), hx]
    · rw [List.getLast?_take, if_neg (by omega), List.head?_drop]
      simp only [Nat.add_sub_cancel]
      have : b < l.length := by omega
      simp [List.getElem?_eq_getElem this]
    · rw [List.head?_take, if_neg (by omega), hz]
  · intro l hl
    rw [mem_filter] at hl
    obtain ⟨-, hlen, -, -⟩ := hl
    simp only [wt, List.length_drop, List.length_take]
    rw [show l.length - b - 1 = a by omega, show min (b + 1) l.length - 1 = b by omega,
      show l.length - 1 = a + b by omega, pow_add, mul_inv]
  · intro p _
    exact mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)

/-! ### The Kraft inequality for prefix-free families of simple paths -/

/-- The next vertex after a proper suffix `q` of a simple chain `l`. -/
lemma exists_next_suffix {q l : List V} (hs : q <:+ l) (hlt : q.length < l.length) :
    ∃ w, (w :: q) <:+ l := by
  obtain ⟨t, rfl⟩ := hs
  have ht : t ≠ [] := by rintro rfl; simp at hlt
  refine ⟨t.getLast ht, t.dropLast, ?_⟩
  have h := List.dropLast_append_getLast ht
  calc t.dropLast ++ t.getLast ht :: q = (t.dropLast ++ [t.getLast ht]) ++ q := by simp
    _ = t ++ q := by rw [h]

variable (G d) in
/-- The slot factor: `(d + 1)/d` from a loose start (a single vertex), `1` from a directed
state. -/
def slotF (q : List V) : ℝ := if q.length ≤ 1 then ((d : ℝ) + 1) / d else 1

/-- **Kraft inequality.** A prefix-free family `F` of simple paths extending a simple chain `q`
(head first: `q` is a suffix) has `Σ_{l ∈ F} d^{−(|l| − |q|)} ≤ slotF q`, i.e. `≤ (d + 1)/d`
from a single vertex and `≤ 1` from a directed state. -/
theorem kraft (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (N : ℕ) :
    ∀ (q : List V) (F : Finset (List V)), q ≠ [] →
      (∀ l ∈ F, q <:+ l ∧ l ∈ SP G ∧ l.length ≤ q.length + N) →
      (∀ l ∈ F, ∀ l' ∈ F, l <:+ l' → l = l') →
      ∑ l ∈ F, ((d : ℝ) ^ (l.length - q.length))⁻¹ ≤ slotF d q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hslot : ∀ q : List V, 1 ≤ slotF d q := fun q => by
    unfold slotF; split_ifs
    · rw [le_div_iff₀ hd0]; linarith
    · rfl
  induction N with
  | zero =>
    intro q F _ hF _
    have hsub : F ⊆ {q} := by
      intro l hl
      obtain ⟨hs, -, hlen⟩ := hF l hl
      rw [mem_singleton]
      exact (hs.eq_of_length (by have := hs.length_le; omega)).symm
    calc ∑ l ∈ F, ((d : ℝ) ^ (l.length - q.length))⁻¹
        ≤ ∑ l ∈ ({q} : Finset (List V)), ((d : ℝ) ^ (l.length - q.length))⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ slotF d q := by simp [hslot q]
  | succ N ih =>
    intro q F hq hF hpf
    rcases F.eq_empty_or_nonempty with hF0 | ⟨l₀, hl₀⟩
    · rw [hF0, sum_empty]; linarith [hslot q]
    have hqc : q.IsChain G.Adj := (mem_SP.1 (hF l₀ hl₀).2.1).2.2.suffix (hF l₀ hl₀).1
    by_cases hqF : q ∈ F
    · have hsub : F ⊆ {q} := fun l hl => by
        rw [mem_singleton]; exact (hpf q hqF l hl (hF l hl).1).symm
      calc ∑ l ∈ F, ((d : ℝ) ^ (l.length - q.length))⁻¹
          ≤ ∑ l ∈ ({q} : Finset (List V)), ((d : ℝ) ^ (l.length - q.length))⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ slotF d q := by simp [hslot q]
    obtain ⟨v, q', rfl⟩ := List.exists_cons_of_ne_nil hq
    -- the possible next vertices
    set W := (G.neighborFinset v).filter (fun w => w ∉ v :: q') with hW
    have hcover : ∀ l ∈ F, ∃ w ∈ W, (w :: v :: q') <:+ l := by
      intro l hl
      obtain ⟨hs, hSP, -⟩ := hF l hl
      have hlt : (v :: q').length < l.length := by
        rcases hs.length_le.lt_or_eq with h | h
        · exact h
        · exact absurd ((hs.eq_of_length h) ▸ hl) hqF
      obtain ⟨w, hw⟩ := exists_next_suffix hs hlt
      obtain ⟨-, hnd, hc⟩ := mem_SP.1 hSP
      refine ⟨w, ?_, hw⟩
      rw [hW, mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨?_, (List.nodup_cons.1 (hnd.sublist hw.sublist)).1⟩
      exact (List.isChain_cons_cons.1 (hc.suffix hw)).1.symm
    have hsplit : ∑ l ∈ F, ((d : ℝ) ^ (l.length - (v :: q').length))⁻¹ =
        ∑ w ∈ W, ∑ l ∈ F.filter (fun l => (w :: v :: q') <:+ l),
          ((d : ℝ) ^ (l.length - (v :: q').length))⁻¹ := by
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_biUnion, mem_filter]
        constructor
        · intro hl
          obtain ⟨w, hw, hs⟩ := hcover l hl
          exact ⟨w, hw, hl, hs⟩
        · rintro ⟨w, -, hl, -⟩; exact hl
      · intro w _ w' _ hww'
        rw [Function.onFun, disjoint_left]
        intro l hl hl'
        rw [mem_filter] at hl hl'
        have h1 := hl.2; have h2 := hl'.2
        have := List.suffix_of_suffix_length_le h1 h2 (by simp)
        exact hww' (List.cons.inj (this.eq_of_length (by simp))).1
    rw [hsplit]
    have hfib : ∀ w ∈ W, ∑ l ∈ F.filter (fun l => (w :: v :: q') <:+ l),
        ((d : ℝ) ^ (l.length - (v :: q').length))⁻¹ ≤ (d : ℝ)⁻¹ := by
      intro w _
      have := ih (w :: v :: q') (F.filter (fun l => (w :: v :: q') <:+ l)) (List.cons_ne_nil _ _)
        (fun l hl => by
          rw [mem_filter] at hl
          obtain ⟨-, hSP, hlen⟩ := hF l hl.1
          exact ⟨hl.2, hSP, by simp at hlen ⊢; omega⟩)
        (fun l hl l' hl' h => hpf l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 h)
      have hs1 : slotF d (w :: v :: q') = 1 := by simp [slotF]
      rw [hs1] at this
      calc ∑ l ∈ F.filter (fun l => (w :: v :: q') <:+ l),
            ((d : ℝ) ^ (l.length - (v :: q').length))⁻¹
          = ∑ l ∈ F.filter (fun l => (w :: v :: q') <:+ l),
            (d : ℝ)⁻¹ * ((d : ℝ) ^ (l.length - (w :: v :: q').length))⁻¹ := by
            refine sum_congr rfl fun l hl => ?_
            rw [mem_filter] at hl
            have := hl.2.length_le
            simp only [List.length_cons] at this ⊢
            rw [← mul_inv, ← pow_succ']
            congr 2; omega
        _ = (d : ℝ)⁻¹ * ∑ l ∈ F.filter (fun l => (w :: v :: q') <:+ l),
            ((d : ℝ) ^ (l.length - (w :: v :: q').length))⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (d : ℝ)⁻¹ := mul_one _
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, nsmul_eq_mul]
    -- count the possible next vertices
    have hcardW : W.card ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact card_filter_le _ _
    cases q' with
    | nil =>
      simp only [slotF, List.length_singleton, le_refl, if_true]
      have : (W.card : ℝ) ≤ d + 1 := by exact_mod_cast hcardW.trans (hdeg v)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    | cons u q'' =>
      simp only [slotF, List.length_cons]
      rw [if_neg (by omega)]
      -- `u` is a neighbour of `v` excluded from `W`
      have hu : u ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v u).2 (List.isChain_cons_cons.1 hqc).1
      have hWsub : W ⊆ (G.neighborFinset v).erase u := by
        intro w hw
        rw [hW, mem_filter] at hw
        refine mem_erase.2 ⟨?_, hw.1⟩
        rintro rfl; exact hw.2 (by simp)
      have hc1 : W.card + 1 ≤ G.degree v := by
        have := card_le_card hWsub
        rw [card_erase_of_mem hu, G.card_neighborFinset_eq_degree] at this
        have : 1 ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨u, hu⟩
        omega
      have : (W.card : ℝ) ≤ d := by
        have := hdeg v; exact_mod_cast (by omega : W.card ≤ d)
      calc (W.card : ℝ) * (d : ℝ)⁻¹ ≤ d * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 := by field_simp

/-- **Kraft from a vertex.** A prefix-free family of simple paths from `x` has total raw weight
at most `(d + 1)/d`. -/
theorem sum_wt_le_of_prefixFree (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (F : Finset (List V)) (hF : ∀ l ∈ F, l ∈ SP G ∧ l.getLast? = some x)
    (hpf : ∀ l ∈ F, ∀ l' ∈ F, l <:+ l' → l = l') :
    ∑ l ∈ F, wt d l ≤ ((d : ℝ) + 1) / d := by
  have := kraft hd hdeg (Fintype.card V) [x] F (List.cons_ne_nil _ _)
    (fun l hl => ⟨List.singleton_suffix_iff_getLast?_eq_some.2 (hF l hl).2, (hF l hl).1, by
      have := length_lt_of_mem_SP (hF l hl).1; simp; omega⟩) hpf
  simpa [slotF, wt] using this

/-- Paths ending at a fixed vertex form a prefix-free family. -/
lemma eq_of_suffix_of_head {l l' : List V} (hnd : l'.Nodup) (hs : l <:+ l') {y : V}
    (hy : l.head? = some y) (hy' : l'.head? = some y) : l = l' := by
  obtain ⟨t, rfl⟩ := hs
  cases t with
  | nil => rfl
  | cons a t =>
    exfalso
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy'
    subst hy'
    have hmem : a ∈ l := by
      cases l with
      | nil => simp at hy
      | cons b l => simp only [List.head?_cons, Option.some.injEq] at hy; simp [hy]
    have := (List.nodup_cons.1 hnd).1
    exact this (List.mem_append_right _ hmem)

/-- **First-visit bound**: `G(x, y) ≤ (d + 1)/d` (the simple paths from `x` to `y` are
prefix-free: `y` appears only at their end). -/
theorem green_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x y : V) :
    green G d x y ≤ ((d : ℝ) + 1) / d := by
  rw [green_eq_sum_SP, ← sum_filter]
  refine sum_wt_le_of_prefixFree hd hdeg x _ (fun l hl => ?_) fun l hl l' hl' hs => ?_
  · rw [mem_filter] at hl; exact ⟨hl.1, hl.2.1⟩
  · rw [mem_filter] at hl hl'
    exact eq_of_suffix_of_head (mem_SP.1 hl'.1).2.1 hs hl.2.2 hl'.2.2

/-- `G_S ≤ G` for lengths `S ⊆ [0, n)`; in general `G_S(x, y) ≤ G(x, y)`. -/
theorem greenS_le_green (S : Finset ℕ) (x y : V) : greenS G d S x y ≤ green G d x y := by
  rw [greenS_eq_sum_SP, green_eq_sum_SP]
  refine sum_le_sum fun l _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | exact wt_nonneg _ _ | tauto

lemma greenS_mono {S T : Finset ℕ} (h : S ⊆ T) (x y : V) : greenS G d S x y ≤ greenS G d T x y :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => greenJ_nonneg _ _ _

end CriticalCounting.HardCore.Geometry
