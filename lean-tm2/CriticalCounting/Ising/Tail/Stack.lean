import CriticalCounting.Ising.Cycles.Trees
import CriticalCounting.Ising.Proposal.Basic

/-!
# Ordered trees of cycles with context-dependent orientations

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states,
after identity (1):

> Expanding the inverses yields ordered trees of cycles. ... A child omits its parent's
> predecessor, so it must use the other two local edges. Orient it to depart first along the
> parent successor, and insert all children before that departure. The orientation choice does not
> change the formal coefficient, by the deletion product.

The tree expansion of `CriticalCounting.Ising.Cycles.Trees` orients every cycle by a fixed rule
`ord y C` depending only on the launch vertex `y` and the cycle `C`.  The orientation demanded
here depends on the parent: a child launched at the slot `c` departs along the parent's successor
edge at `c`.  This file redoes the expansion with orientations given by *departure darts*.

## Darts and slots

Darts are pairs `(e, b) : E × Bool` (`Proposal.dartTail`, `Proposal.dartHead`).  An oriented cycle
is a list of darts `[d₁, …, d_m]`; its slots (the vertices after the launch vertex) are the tails of
`d₂, …, d_m` (`dslots`).  A slot is identified with its *departure dart*: the slot `tail d` of the
parent is left along `d`.

* `orient d C : List (E × Bool)` is an arbitrary rule assigning to a dart `d` and a polymer `C`
  through `tail d` a dart list; `IsDOrient` demands only that the slots of `(orient d C).tail` are
  exactly `V(C) ∖ {tail d}` (for the splice encoding `orient d C` will be the traversal of `C`
  starting with `d`).
* `IsStackD R ds F`: `F` is a valid descendant structure along the departure darts `ds` in the
  residual `R`: at the slot `c = tail d` each child is a polymer `C` through `c` in `R` oriented by
  `orient d C` (so it departs along `d`), whose descendants are valid along `(orient d C).tail` in
  `R − c`.
* `stackSetD R ds n`: the explicit enumeration (`mem_stackSetD`).
* `treesD W x k`: root cycle `C ∋ x` oriented as the dart list `root x C` (admissible:
  `IsRootOrient`), with a valid stack of size `k` along `(root x C).tail`.

## Main results

* `sum_stackSetD`: `[z^n] ∏_j (1 + B_{R_j}(c_j))⁻¹ = ∑_{F ∈ stackSetD R ds n} signedWeight F`, the
  product along the slots `c_j = tail d_j`.
* `coeff_succ_Bser_eq_sum_treesD` (**ordered-tree expansion of (1), context-dependent
  orientations**): `[z^{k+1}] B_W(x) = ∑_{T ∈ treesD W x k} w(root T) · signedWeight(desc. T)`.
* `abs_coeff_succ_Bser_le_treesD` (**envelope, tree by tree**): if `|t_e| ≤ w_e`, then
  `|[z^{k+1}] B_W(x)| ≤ ∑_{T ∈ treesD W x k} ∏_{C ∈ T} w(C)`.

## Deviations from the paper

* The orientation rule is an arbitrary function of the departure dart and the polymer, subject
  only to `IsDOrient`; the rule used for (2) (traversal starting with the parent's departure dart)
  is constructed in `CriticalCounting.Ising.Tail.Orient`.
* As in `Cycles/Trees.lean`, `treesD W x k` has `k + 1` cycles.
-/

noncomputable section

open Finset PowerSeries

namespace CriticalCounting.Ising

namespace WeightedMultigraph

open Proposal (dartTail dartHead)

variable {V E : Type*} (H : WeightedMultigraph V E) [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (orient : E × Bool → Finset E → List (E × Bool))

/-- The slot vertices of a list of departure darts: their tails. -/
def dslots (ds : List (E × Bool)) : List V := ds.map (dartTail H)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp] lemma dslots_cons (d : E × Bool) (ds : List (E × Bool)) :
    H.dslots (d :: ds) = dartTail H d :: H.dslots ds := rfl

/-- `orient` is admissible: for every polymer `C` through the tail of `d`, the slots of
`(orient d C).tail` are exactly `V(C) ∖ {tail d}`. -/
def IsDOrient : Prop :=
  ∀ d C, H.IsEven C → H.IsConnAt C (dartTail H d) →
    (H.dslots (orient d C).tail).toFinset = (H.support C).erase (dartTail H d)

/-- Validity of the descendants `F` along the departure darts `ds` in the residual `R`. -/
def IsStackD : Finset V → List (E × Bool) → CycleForest E → Prop
  | _, [], F => F = .nil
  | _, _ :: _, .nil => False
  | R, d :: ds, .skip F => IsStackD (R.erase (dartTail H d)) ds F
  | R, d :: ds, .cons C K F =>
      C ∈ H.polymersThrough (dartTail H d) R ∧
        IsStackD (R.erase (dartTail H d)) (orient d C).tail K ∧ IsStackD R (d :: ds) F

/-- Explicit finite enumeration of the valid descendant structures with `n` cycles. -/
def stackSetD : Finset V → List (E × Bool) → ℕ → Finset (CycleForest E)
  | _, [], n => if n = 0 then {.nil} else ∅
  | R, d :: ds, 0 => (stackSetD (R.erase (dartTail H d)) ds 0).image .skip
  | R, d :: ds, n + 1 => (stackSetD (R.erase (dartTail H d)) ds (n + 1)).image .skip ∪
      (H.polymersThrough (dartTail H d) R).biUnion fun C =>
        (antidiagonal n).attach.biUnion fun p =>
          (stackSetD (R.erase (dartTail H d)) (orient d C).tail p.1.1 ×ˢ
            stackSetD R (d :: ds) p.1.2).image fun q => .cons C q.1 q.2
termination_by _ l n => (n, l.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (by have := mem_antidiagonal.1 p.2; omega)
  · exact Prod.Lex.left _ _ (by have := mem_antidiagonal.1 p.2; omega)

lemma stackSetD_nil (R : Finset V) (n : ℕ) :
    H.stackSetD orient R [] n = if n = 0 then {.nil} else ∅ := by
  rw [stackSetD]

lemma stackSetD_cons_zero (R : Finset V) (d : E × Bool) (ds : List (E × Bool)) :
    H.stackSetD orient R (d :: ds) 0 =
      (H.stackSetD orient (R.erase (dartTail H d)) ds 0).image .skip := by
  rw [stackSetD]

lemma stackSetD_cons_succ (R : Finset V) (d : E × Bool) (ds : List (E × Bool)) (n : ℕ) :
    H.stackSetD orient R (d :: ds) (n + 1) =
      (H.stackSetD orient (R.erase (dartTail H d)) ds (n + 1)).image .skip ∪
      (H.polymersThrough (dartTail H d) R).biUnion fun C =>
        (antidiagonal n).attach.biUnion fun p =>
          (H.stackSetD orient (R.erase (dartTail H d)) (orient d C).tail p.1.1 ×ˢ
            H.stackSetD orient R (d :: ds) p.1.2).image fun q => .cons C q.1 q.2 := by
  rw [stackSetD]

/-- **The enumeration is exactly the set of valid stacks of size `n`.** -/
theorem mem_stackSetD (n : ℕ) (R : Finset V) (l : List (E × Bool)) (F : CycleForest E) :
    F ∈ H.stackSetD orient R l n ↔ H.IsStackD orient R l F ∧ F.size = n := by
  induction n using Nat.strong_induction_on generalizing R l F with
  | _ n ihn =>
  induction l generalizing R F with
  | nil =>
    rw [stackSetD_nil]
    cases n <;> cases F <;> simp [IsStackD, CycleForest.size]
  | cons d ds ihl =>
    cases n with
    | zero =>
      rw [stackSetD_cons_zero]
      cases F with
      | nil => simp [IsStackD]
      | skip F => simp [IsStackD, CycleForest.size, ihl]
      | cons C K F => simp [IsStackD, CycleForest.size]
    | succ n =>
      rw [stackSetD_cons_succ]
      cases F with
      | nil => simp [IsStackD]
      | skip F => simp [IsStackD, CycleForest.size, ihl]
      | cons C K F =>
        simp only [mem_union, mem_image, mem_biUnion, mem_attach, true_and, mem_product,
          reduceCtorEq, and_false, exists_false, false_or, CycleForest.cons.injEq, IsStackD,
          CycleForest.size, Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨C', hC', ⟨⟨a, b⟩, hab⟩, ⟨K', F'⟩, ⟨hK', hF'⟩, rfl, rfl, rfl⟩
          rw [mem_antidiagonal] at hab
          dsimp only at hK' hF'
          rw [ihn a (by omega)] at hK'
          rw [ihn b (by omega)] at hF'
          exact ⟨⟨hC', hK'.1, hF'.1⟩, by dsimp only; omega⟩
        · rintro ⟨⟨hC, hK, hF⟩, hsize⟩
          refine ⟨C, hC, ⟨⟨K.size, F.size⟩, mem_antidiagonal.2 hsize⟩, ⟨K, F⟩, ⟨?_, ?_⟩,
            rfl, rfl, rfl⟩
          · exact (ihn K.size (by omega) _ _ _).2 ⟨hK, rfl⟩
          · exact (ihn F.size (by omega) _ _ _).2 ⟨hF, rfl⟩

omit [DecidableEq E] in
lemma IsDOrient.toFinset_eq {orient : E × Bool → Finset E → List (E × Bool)}
    (hor : H.IsDOrient orient) {d : E × Bool} {R : Finset V} {C : Finset E}
    (hC : C ∈ H.polymersThrough (dartTail H d) R) :
    (H.dslots (orient d C).tail).toFinset = (H.support C).erase (dartTail H d) :=
  hor d C (mem_polymersThrough.1 hC).2.1 (mem_polymersThrough.1 hC).2.2

/-- **Forest expansion of the stack product, context-dependent orientations.** -/
theorem sum_stackSetD (hor : H.IsDOrient orient) (n : ℕ) (R : Finset V)
    (l : List (E × Bool)) :
    ∑ F ∈ H.stackSetD orient R l n, F.signedWeight H.t = coeff n (H.stackProd R (H.dslots l)) := by
  induction n using Nat.strong_induction_on generalizing R l with
  | _ n ihn =>
  induction l generalizing R with
  | nil =>
    rw [stackSetD_nil, show H.dslots [] = [] from rfl, stackProd_nil, coeff_one]
    split_ifs <;> simp [CycleForest.signedWeight]
  | cons d ds ihl =>
    rw [dslots_cons, H.stackProd_cons_eq_sub, map_sub]
    cases n with
    | zero =>
      rw [stackSetD_cons_zero, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simp only [CycleForest.signedWeight]
      rw [ihl, coeff_zero_eq_constantCoeff_apply (H.Bser R _ * _), map_mul,
        ← coeff_zero_eq_constantCoeff_apply (H.Bser R _), coeff_Bser_zero, zero_mul, sub_zero]
    | succ n =>
      have hB : coeff (n + 1) (H.Bser R (dartTail H d) *
            H.stackProd R (dartTail H d :: H.dslots ds)) =
          ∑ C ∈ H.polymersThrough (dartTail H d) R, (∏ e ∈ C, H.t e) * ∑ p ∈ antidiagonal n,
            coeff p.1 (H.stackProd (R.erase (dartTail H d)) (H.dslots (orient d C).tail)) *
              coeff p.2 (H.stackProd R (dartTail H d :: H.dslots ds)) := by
        rw [H.Bser_eq_sum_stackProd (dartTail H d) R (fun C => H.dslots (orient d C).tail)
          (fun C hC => IsDOrient.toFinset_eq H hor hC), mul_assoc, coeff_succ_X_mul, sum_mul,
          map_sum]
        refine sum_congr rfl fun C _ => ?_
        rw [mul_assoc, coeff_C_mul, coeff_mul]
      have hdisj : Disjoint ((H.stackSetD orient (R.erase (dartTail H d)) ds (n + 1)).image
            CycleForest.skip)
          ((H.polymersThrough (dartTail H d) R).biUnion fun C =>
            (antidiagonal n).attach.biUnion fun p =>
              (H.stackSetD orient (R.erase (dartTail H d)) (orient d C).tail p.1.1 ×ˢ
                H.stackSetD orient R (d :: ds) p.1.2).image
                fun q => CycleForest.cons C q.1 q.2) := by
        refine disjoint_left.2 fun F h1 h2 => ?_
        obtain ⟨F', _, rfl⟩ := mem_image.1 h1
        simp at h2
      rw [stackSetD_cons_succ, sum_union hdisj,
        sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simp only [CycleForest.signedWeight]
      rw [ihl, hB, sub_eq_add_neg]
      congr 1
      rw [sum_biUnion, ← sum_neg_distrib]
      · refine sum_congr rfl fun C _ => ?_
        rw [sum_biUnion, mul_sum, ← sum_neg_distrib,
          ← sum_attach (antidiagonal n) (fun p => -((∏ e ∈ C, H.t e) *
            (coeff p.1 (H.stackProd (R.erase (dartTail H d)) (H.dslots (orient d C).tail)) *
              coeff p.2 (H.stackProd R (dartTail H d :: H.dslots ds)))))]
        · refine sum_congr rfl fun p _ => ?_
          have hp := mem_antidiagonal.1 p.2
          rw [sum_image, sum_product, ← ihn p.1.1 (by omega), ← dslots_cons,
            ← ihn p.1.2 (by omega), sum_mul_sum, mul_sum, ← sum_neg_distrib]
          · refine sum_congr rfl fun K _ => ?_
            rw [mul_sum, ← sum_neg_distrib]
            refine sum_congr rfl fun F _ => ?_
            simp only [CycleForest.signedWeight]
            ring
          · intro q₁ _ q₂ _ h
            obtain ⟨_, h2, h3⟩ := CycleForest.cons.inj h
            exact Prod.ext h2 h3
        · intro p₁ _ p₂ _ hne
          refine disjoint_left.2 fun F h1 h2 => hne ?_
          obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 h1
          obtain ⟨q₂, hq₂, h⟩ := mem_image.1 h2
          obtain ⟨_, h2, h3⟩ := CycleForest.cons.inj h
          rw [mem_product, mem_stackSetD, mem_stackSetD] at hq₁ hq₂
          apply Subtype.ext
          rw [Prod.ext_iff, ← hq₁.1.2, ← hq₁.2.2, ← hq₂.1.2, ← hq₂.2.2, h2, h3]
          exact ⟨rfl, rfl⟩
      · intro C₁ _ C₂ _ hne
        refine disjoint_left.2 fun F h1 h2 => hne ?_
        simp only [mem_biUnion, mem_image] at h1 h2
        obtain ⟨_, _, q₁, _, rfl⟩ := h1
        obtain ⟨_, _, q₂, _, h⟩ := h2
        exact (CycleForest.cons.inj h).1.symm

/-! ### Trees with context-dependent orientations -/

variable (root : V → Finset E → List (E × Bool))

/-- `root` is an admissible orientation of root cycles: for every polymer `C` through `x`, the
slots of `(root x C).tail` are exactly `V(C) ∖ {x}`. -/
def IsRootOrient : Prop :=
  ∀ x C, H.IsEven C → H.IsConnAt C x → (H.dslots (root x C).tail).toFinset = (H.support C).erase x

/-- The ordered trees of cycles rooted at `x` in `W` with `k + 1` cycles: a root polymer
`C ∋ x` oriented as the dart list `root x C` (starting at `x`), with a valid stack of size `k`
along its remaining departure darts in `W − x`. -/
def treesD (W : Finset V) (x : V) (k : ℕ) : Finset ((_ : Finset E) × CycleForest E) :=
  (H.polymersThrough x W).sigma fun C => H.stackSetD orient (W.erase x) (root x C).tail k

theorem mem_treesD {W : Finset V} {x : V} {k : ℕ} {T : (_ : Finset E) × CycleForest E} :
    T ∈ H.treesD orient root W x k ↔ T.1 ∈ H.polymersThrough x W ∧
      H.IsStackD orient (W.erase x) (root x T.1).tail T.2 ∧ T.2.size = k := by
  rw [treesD, mem_sigma, mem_stackSetD]

/-- **Ordered-tree expansion of (1) with context-dependent orientations.**
`[z^{k+1}] B_W(x) = ∑_{T ∈ treesD W x k} w(root cycle) · signedWeight(descendants)`. -/
theorem coeff_succ_Bser_eq_sum_treesD (hor : H.IsDOrient orient) (hroot : H.IsRootOrient root)
    (W : Finset V) (x : V) (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      ∑ T ∈ H.treesD orient root W x k, (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t := by
  have hord : ∀ C ∈ H.polymersThrough x W,
      (H.dslots (root x C).tail).toFinset = (H.support C).erase x := fun C hC =>
    hroot x C (mem_polymersThrough.1 hC).2.1 (mem_polymersThrough.1 hC).2.2
  rw [H.Bser_eq_sum_stackProd x W (fun C => H.dslots (root x C).tail) hord,
    coeff_succ_X_mul, map_sum, treesD, sum_sigma]
  refine sum_congr rfl fun C _ => ?_
  rw [coeff_C_mul, ← H.sum_stackSetD orient hor, mul_sum]

/-- **Signed parameters against the positive envelope, context-dependent trees:** if
`|t_e| ≤ w_e`, then `|[z^{k+1}] B_W(x)| ≤ ∑_{T ∈ treesD W x k} ∏_{C ∈ T} w(C)`. -/
theorem abs_coeff_succ_Bser_le_treesD (hor : H.IsDOrient orient) (hroot : H.IsRootOrient root)
    (w : E → ℝ)
    (hw : ∀ e, |H.t e| ≤ w e) (W : Finset V) (x : V) (k : ℕ) :
    |coeff (k + 1) (H.Bser W x)| ≤
      ∑ T ∈ H.treesD orient root W x k, (∏ e ∈ T.1, w e) * T.2.weight w := by
  rw [H.coeff_succ_Bser_eq_sum_treesD orient root hor hroot]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => H.abs_tree_term_le w hw T)

end WeightedMultigraph

end CriticalCounting.Ising
