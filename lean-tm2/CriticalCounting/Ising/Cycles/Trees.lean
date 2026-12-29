import CriticalCounting.Ising.Cycles.Envelope

/-!
# The ordered-tree expansion of identity (1)

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states,
after identity (1) `B_H(x) = z ∑_{C ∋ x} (∏_{e ∈ C} t_e) ∏_{v ∈ C ∖ {x}} (1 + B_{H_v}(v))^{-1}`:

> Expanding the inverses yields ordered trees of cycles. The positive envelope has edge weights
> `w`, and every tree of size `k` has sign `(−1)^{k−1}` before inserting signed edge factors.

This file makes the trees explicit, enumerates them, and proves the expansion
`[z^{k+1}] B_W(x) = (−1)^k ∑_{T} ∏_{C ∈ T} w(C)` over the ordered trees `T` of `k + 1` cycles
rooted at `x` in the residual `W`, with `w(C) = ∏_{e ∈ C} t_e`.

## Trees

Expanding `(1 + B)⁻¹ = ∑_m (−B)^m` in each factor of (1) and then (1) again in each factor `B`
gives the following objects.  A tree rooted at `x` in `W` is a root cycle
`C ∈ polymersThrough x W` together with, for each slot `j` (the `j`-th vertex `c_j` of the
admissible order `ord x C` of `V(C) ∖ {x}`), an ordered list of child trees rooted at `c_j` in the
residual `W_j = (W − x) ∖ {c₁, …, c_{j−1}}`; recursively, a child with cycle `C'` carries its own
slots `ord c_j C'` in `W_j − c_j`.  The descendants of a root are encoded as a `CycleForest`
(first-child/next-sibling encoding):

* `nil`: all slots are closed;
* `skip F`: close the current slot and continue with `F` at the next slot;
* `cons C K F`: a child tree at the current slot, with cycle `C` and descendants `K`, followed by
  `F` (further children at the same slot, then later slots).

* `IsStack R l F`: `F` is a valid descendant structure along the slot list `l` of the residual `R`
  (structural recursion; this is the definition of the trees).
* `stackSet R l n`: an explicit finite enumeration; `mem_stackSet` proves it is exactly
  `{F | IsStack R l F ∧ size F = n}`, where `size` counts cycles.
* `trees W x k`: the trees rooted at `x` in `W` with `k + 1` cycles (root plus `k` descendants);
  `mem_trees` characterizes them.

## Main results

* `sum_stackSet`: `[z^n] ∏_j (1 + B_{R_j}(c_j))⁻¹ = ∑_{F ∈ stackSet R l n} signedWeight F`, where
  `signedWeight` carries a factor `−w(C)` for every cycle.
* `coeff_succ_Bser_eq_sum_trees` (**ordered-tree expansion of (1)**):
  `[z^{k+1}] B_W(x) = ∑_{T ∈ trees W x k} w(root T) · signedWeight(descendants of T)`.
* `tree_term_eq` (**sign of a tree**): the term of a tree with `k + 1` cycles is
  `(−1)^k ∏_{C ∈ T} w(C)`; `coeff_succ_Bser_eq_neg_one_pow_mul` sums this up.
* `neg_one_pow_mul_tree_term_nonneg` (**the paper's sign claim**): for nonnegative parameters
  (the positive envelope) every tree with `k + 1` cycles contributes a term of sign `(−1)^k`.
* `abs_tree_term_le`, `abs_coeff_succ_Bser_le_trees` (**signed parameters**): if `|t_e| ≤ w_e`, the
  term of every tree for `t` is at most its weight for `w` in absolute value, so
  `|[z^{k+1}] B_W(x; t)| ≤ ∑_T ∏_{C∈T} w(C) = (−1)^k [z^{k+1}] B_W(x; w)`; the trees do not
  depend on the parameters (`trees_withParams`).

## Deviations from the paper's wording

* "Tree of size `k`" (`k` cycles) is indexed as `trees W x (k − 1)`: `trees W x k` has `k + 1`
  cycles, and the sign `(−1)^{k−1}` of the paper becomes `(−1)^k`.
* The orientations of the cycles are an arbitrary admissible choice `ord` (`IsOrientation`: the
  entries of `ord y C` are exactly `V(C) ∖ {y}` for every polymer `C` through `y`); the vertex
  sequence after `y` of either orientation of a cycle is admissible, and `isOrientation_toList`
  shows that admissible choices exist.  The set of trees depends on `ord`, the sums do not.
* The cycles are the polymers of `polymersThrough` (nonempty connected even edge sets), for an
  arbitrary weighted multigraph; in the subcubic case they are cycles (`polymersThrough_degIn`).
* The subsequent text of the paper (children use the two other local edges, the splicing into
  nonbacktracking words, the decoder and the bound (2)) is **not** formalized here.
-/

noncomputable section

open Finset PowerSeries

namespace CriticalCounting.Ising

/-- Ordered stacks of trees of cycles, in a first-child/next-sibling encoding. -/
inductive CycleForest (E : Type*) where
  | nil : CycleForest E
  | skip : CycleForest E → CycleForest E
  | cons : Finset E → CycleForest E → CycleForest E → CycleForest E
  deriving DecidableEq

namespace CycleForest

variable {E : Type*}

/-- The number of cycles. -/
def size : CycleForest E → ℕ
  | nil => 0
  | skip F => size F
  | cons _ K F => size K + size F + 1

/-- The product of the cycle weights. -/
def weight (t : E → ℝ) : CycleForest E → ℝ
  | nil => 1
  | skip F => weight t F
  | cons C K F => (∏ e ∈ C, t e) * weight t K * weight t F

/-- The signed weight: a factor `−1` for every cycle. -/
def signedWeight (t : E → ℝ) : CycleForest E → ℝ
  | nil => 1
  | skip F => signedWeight t F
  | cons C K F => -((∏ e ∈ C, t e) * signedWeight t K * signedWeight t F)

theorem signedWeight_eq (t : E → ℝ) (F : CycleForest E) :
    signedWeight t F = (-1) ^ size F * weight t F := by
  induction F with
  | nil => simp [signedWeight, size, weight]
  | skip F ih => simp [signedWeight, size, weight, ih]
  | cons C K F ihK ihF =>
    simp only [signedWeight, size, weight, ihK, ihF]
    ring

theorem weight_nonneg {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (F : CycleForest E) : 0 ≤ weight t F := by
  induction F with
  | nil => simp [weight]
  | skip F ih => simpa [weight] using ih
  | cons C K F ihK ihF =>
    simp only [weight]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun e _ => ht e) ihK) ihF

theorem abs_weight_le {t w : E → ℝ} (hw : ∀ e, |t e| ≤ w e) (F : CycleForest E) :
    |weight t F| ≤ weight w F := by
  have hw0 : ∀ e, 0 ≤ w e := fun e => (abs_nonneg _).trans (hw e)
  induction F with
  | nil => simp [weight]
  | skip F ih => simpa [weight] using ih
  | cons C K F ihK ihF =>
    simp only [weight, abs_mul, abs_prod]
    refine mul_le_mul (mul_le_mul (prod_le_prod₀ (fun e _ => abs_nonneg _) fun e _ => hw e) ihK
      (abs_nonneg _) (prod_nonneg fun e _ => hw0 e)) ihF (abs_nonneg _)
      (mul_nonneg (prod_nonneg fun e _ => hw0 e) (weight_nonneg hw0 K))

end CycleForest

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E) [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (ord : V → Finset E → List V)

/-- `ord` is an admissible choice of vertex orders: for every polymer `C` through `y` (a cycle
through `y`, in the subcubic case), the entries of `ord y C` are exactly `V(C) ∖ {y}`.  The vertex
sequence after `y` of either orientation of `C` is such an order. -/
def IsOrientation : Prop :=
  ∀ y C, H.IsEven C → H.IsConnAt C y → (ord y C).toFinset = (H.support C).erase y

omit [DecidableEq E] in
lemma IsOrientation.toFinset_eq {ord : V → Finset E → List V} (hord : H.IsOrientation ord)
    {y : V} {R : Finset V} {C : Finset E} (hC : C ∈ H.polymersThrough y R) :
    (ord y C).toFinset = (H.support C).erase y :=
  hord y C (mem_polymersThrough.1 hC).2.1 (mem_polymersThrough.1 hC).2.2

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Admissible orders exist: list `V(C) ∖ {y}` in any way. -/
lemma isOrientation_toList :
    H.IsOrientation fun y C => ((H.support C).erase y).toList :=
  fun _ _ _ _ => toList_toFinset _

/-- Validity of the descendants `F` along the slot list `l = [c₁, …, c_m]` of the residual `R`:
at the current slot `c` (residual `R`), each child is a tree with a cycle
`C ∈ polymersThrough c R` whose own descendants are valid along `ord c C` in `R − c`; `skip`
passes to the next slot (residual `R − c`); `nil` is allowed only when no slot is left. -/
def IsStack : Finset V → List V → CycleForest E → Prop
  | _, [], F => F = .nil
  | _, _ :: _, .nil => False
  | R, c :: cs, .skip F => IsStack (R.erase c) cs F
  | R, c :: cs, .cons C K F =>
      C ∈ H.polymersThrough c R ∧ IsStack (R.erase c) (ord c C) K ∧ IsStack R (c :: cs) F

/-- Explicit finite enumeration of the valid descendant structures with `n` cycles along
`(R, l)` (`mem_stackSet`). -/
def stackSet : Finset V → List V → ℕ → Finset (CycleForest E)
  | _, [], n => if n = 0 then {.nil} else ∅
  | R, c :: cs, 0 => (stackSet (R.erase c) cs 0).image .skip
  | R, c :: cs, n + 1 => (stackSet (R.erase c) cs (n + 1)).image .skip ∪
      (H.polymersThrough c R).biUnion fun C => (antidiagonal n).attach.biUnion fun p =>
        (stackSet (R.erase c) (ord c C) p.1.1 ×ˢ stackSet R (c :: cs) p.1.2).image
          fun q => .cons C q.1 q.2
termination_by _ l n => (n, l.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (by have := mem_antidiagonal.1 p.2; omega)
  · exact Prod.Lex.left _ _ (by have := mem_antidiagonal.1 p.2; omega)

lemma stackSet_nil (R : Finset V) (n : ℕ) :
    H.stackSet ord R [] n = if n = 0 then {.nil} else ∅ := by
  rw [stackSet]

lemma stackSet_cons_zero (R : Finset V) (c : V) (cs : List V) :
    H.stackSet ord R (c :: cs) 0 = (H.stackSet ord (R.erase c) cs 0).image .skip := by
  rw [stackSet]

lemma stackSet_cons_succ (R : Finset V) (c : V) (cs : List V) (n : ℕ) :
    H.stackSet ord R (c :: cs) (n + 1) = (H.stackSet ord (R.erase c) cs (n + 1)).image .skip ∪
      (H.polymersThrough c R).biUnion fun C => (antidiagonal n).attach.biUnion fun p =>
        (H.stackSet ord (R.erase c) (ord c C) p.1.1 ×ˢ H.stackSet ord R (c :: cs) p.1.2).image
          fun q => .cons C q.1 q.2 := by
  rw [stackSet]

/-- **The enumeration is exactly the set of valid stacks of size `n`.** -/
theorem mem_stackSet (n : ℕ) (R : Finset V) (l : List V) (F : CycleForest E) :
    F ∈ H.stackSet ord R l n ↔ H.IsStack ord R l F ∧ F.size = n := by
  induction n using Nat.strong_induction_on generalizing R l F with
  | _ n ihn =>
  induction l generalizing R F with
  | nil =>
    rw [stackSet_nil]
    cases n <;> cases F <;> simp [IsStack, CycleForest.size]
  | cons c cs ihl =>
    cases n with
    | zero =>
      rw [stackSet_cons_zero]
      cases F with
      | nil => simp [IsStack]
      | skip F => simp [IsStack, CycleForest.size, ihl]
      | cons C K F => simp [IsStack, CycleForest.size]
    | succ n =>
      rw [stackSet_cons_succ]
      cases F with
      | nil => simp [IsStack]
      | skip F => simp [IsStack, CycleForest.size, ihl]
      | cons C K F =>
        simp only [mem_union, mem_image, mem_biUnion, mem_attach, true_and, mem_product,
          reduceCtorEq, and_false, exists_false, false_or, CycleForest.cons.injEq, IsStack,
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
/-- The recursion of the stack product behind the forest expansion:
`S = S' − B_R(c) S` for `S = stackProd R (c :: cs)`, `S' = stackProd (R − c) cs`
(i.e. `(1 + B)⁻¹ = 1 − B (1 + B)⁻¹`). -/
lemma stackProd_cons_eq_sub (R : Finset V) (c : V) (cs : List V) :
    H.stackProd R (c :: cs) =
      H.stackProd (R.erase c) cs - H.Bser R c * H.stackProd R (c :: cs) := by
  have hu : (1 + H.Bser R c)⁻¹ * (1 + H.Bser R c) = 1 :=
    PowerSeries.inv_mul_cancel _ (H.constantCoeff_one_add_Bser_ne_zero R c)
  rw [stackProd_cons]
  linear_combination (H.stackProd (R.erase c) cs) * hu

/-- **Forest expansion of the stack product.** If every `ord y C` lists `V(C) ∖ {y}`, then
`[z^n] stackProd R l = ∑_{F valid along (R, l), |F| = n} signedWeight F`. -/
theorem sum_stackSet (hord : H.IsOrientation ord) (n : ℕ)
    (R : Finset V) (l : List V) :
    ∑ F ∈ H.stackSet ord R l n, F.signedWeight H.t = coeff n (H.stackProd R l) := by
  induction n using Nat.strong_induction_on generalizing R l with
  | _ n ihn =>
  induction l generalizing R with
  | nil =>
    rw [stackSet_nil, stackProd_nil, coeff_one]
    split_ifs <;> simp [CycleForest.signedWeight]
  | cons c cs ihl =>
    rw [H.stackProd_cons_eq_sub, map_sub]
    cases n with
    | zero =>
      rw [stackSet_cons_zero, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simp only [CycleForest.signedWeight]
      rw [ihl, coeff_zero_eq_constantCoeff_apply (H.Bser R c * _), map_mul,
        ← coeff_zero_eq_constantCoeff_apply (H.Bser R c), coeff_Bser_zero, zero_mul, sub_zero]
    | succ n =>
      have hB : coeff (n + 1) (H.Bser R c * H.stackProd R (c :: cs)) =
          ∑ C ∈ H.polymersThrough c R, (∏ e ∈ C, H.t e) * ∑ p ∈ antidiagonal n,
            coeff p.1 (H.stackProd (R.erase c) (ord c C)) * coeff p.2 (H.stackProd R (c :: cs)) := by
        rw [H.Bser_eq_sum_stackProd c R (ord c) (fun C hC => IsOrientation.toFinset_eq H hord hC), mul_assoc,
          coeff_succ_X_mul, sum_mul, map_sum]
        refine sum_congr rfl fun C _ => ?_
        rw [mul_assoc, coeff_C_mul, coeff_mul]
      have hdisj : Disjoint ((H.stackSet ord (R.erase c) cs (n + 1)).image CycleForest.skip)
          ((H.polymersThrough c R).biUnion fun C => (antidiagonal n).attach.biUnion fun p =>
            (H.stackSet ord (R.erase c) (ord c C) p.1.1 ×ˢ H.stackSet ord R (c :: cs) p.1.2).image
              fun q => CycleForest.cons C q.1 q.2) := by
        refine disjoint_left.2 fun F h1 h2 => ?_
        obtain ⟨F', _, rfl⟩ := mem_image.1 h1
        simp at h2
      rw [stackSet_cons_succ, sum_union hdisj,
        sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simp only [CycleForest.signedWeight]
      rw [ihl, hB, sub_eq_add_neg]
      congr 1
      rw [sum_biUnion, ← sum_neg_distrib]
      · refine sum_congr rfl fun C _ => ?_
        rw [sum_biUnion, mul_sum, ← sum_neg_distrib,
          ← sum_attach (antidiagonal n) (fun p => -((∏ e ∈ C, H.t e) *
            (coeff p.1 (H.stackProd (R.erase c) (ord c C)) *
              coeff p.2 (H.stackProd R (c :: cs)))))]
        · refine sum_congr rfl fun p _ => ?_
          have hp := mem_antidiagonal.1 p.2
          rw [sum_image, sum_product, ← ihn p.1.1 (by omega), ← ihn p.1.2 (by omega),
            sum_mul_sum, mul_sum, ← sum_neg_distrib]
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
          rw [mem_product, mem_stackSet, mem_stackSet] at hq₁ hq₂
          apply Subtype.ext
          rw [Prod.ext_iff, ← hq₁.1.2, ← hq₁.2.2, ← hq₂.1.2, ← hq₂.2.2, h2, h3]
          exact ⟨rfl, rfl⟩
      · intro C₁ _ C₂ _ hne
        refine disjoint_left.2 fun F h1 h2 => hne ?_
        simp only [mem_biUnion, mem_image] at h1 h2
        obtain ⟨_, _, q₁, _, rfl⟩ := h1
        obtain ⟨_, _, q₂, _, h⟩ := h2
        exact (CycleForest.cons.inj h).1.symm

/-! ### Trees -/

/-- The ordered trees of cycles rooted at `x` in the residual `W` with `k + 1` cycles: a root
cycle `C ∈ polymersThrough x W` together with a valid stack of size `k` (its descendants) along
the slots `ord x C` of the residual `W − x`. -/
def trees (W : Finset V) (x : V) (k : ℕ) : Finset ((_ : Finset E) × CycleForest E) :=
  (H.polymersThrough x W).sigma fun C => H.stackSet ord (W.erase x) (ord x C) k

theorem mem_trees {W : Finset V} {x : V} {k : ℕ} {T : (_ : Finset E) × CycleForest E} :
    T ∈ H.trees ord W x k ↔ T.1 ∈ H.polymersThrough x W ∧
      H.IsStack ord (W.erase x) (ord x T.1) T.2 ∧ T.2.size = k := by
  rw [trees, mem_sigma, mem_stackSet]

/-- **Ordered-tree expansion of (1).** For an admissible choice of orders,
`[z^{k+1}] B_W(x) = ∑_{T} w(root cycle of T) · signedWeight(descendants of T)`, the sum over the
ordered trees of cycles rooted at `x` in `W` with `k + 1` cycles. -/
theorem coeff_succ_Bser_eq_sum_trees (hord : H.IsOrientation ord) (W : Finset V) (x : V)
    (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      ∑ T ∈ H.trees ord W x k, (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t := by
  rw [H.Bser_eq_sum_stackProd x W (ord x) (fun C hC => IsOrientation.toFinset_eq H hord hC),
    coeff_succ_X_mul, map_sum, trees, sum_sigma]
  refine sum_congr rfl fun C _ => ?_
  rw [coeff_C_mul, ← H.sum_stackSet ord hord, mul_sum]

/-- **Sign of a tree.** The term of a tree with `k + 1` cycles is `(−1)^k` times the product of
the weights `w(C) = ∏_{e ∈ C} t_e` of its cycles. -/
theorem tree_term_eq {W : Finset V} {x : V} {k : ℕ} {T : (_ : Finset E) × CycleForest E}
    (hT : T ∈ H.trees ord W x k) :
    (∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t =
      (-1) ^ k * ((∏ e ∈ T.1, H.t e) * T.2.weight H.t) := by
  rw [CycleForest.signedWeight_eq, ((H.mem_trees ord).1 hT).2.2]
  ring

/-- **Ordered-tree expansion with signs:**
`[z^{k+1}] B_W(x) = (−1)^k ∑_{T} ∏_{C ∈ T} w(C)`. -/
theorem coeff_succ_Bser_eq_neg_one_pow_mul (hord : H.IsOrientation ord) (W : Finset V) (x : V)
    (k : ℕ) :
    coeff (k + 1) (H.Bser W x) =
      (-1) ^ k * ∑ T ∈ H.trees ord W x k, (∏ e ∈ T.1, H.t e) * T.2.weight H.t := by
  rw [H.coeff_succ_Bser_eq_sum_trees ord hord, mul_sum]
  exact sum_congr rfl fun T hT => H.tree_term_eq ord hT

/-- **Every tree of size `k + 1` has sign `(−1)^k`** for nonnegative parameters (the positive
envelope): `(−1)^k · (term of T) ≥ 0`. -/
theorem neg_one_pow_mul_tree_term_nonneg (ht : ∀ e, 0 ≤ H.t e) {W : Finset V} {x : V} {k : ℕ}
    {T : (_ : Finset E) × CycleForest E} (hT : T ∈ H.trees ord W x k) :
    0 ≤ (-1) ^ k * ((∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t) := by
  rw [H.tree_term_eq ord hT, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]
  exact mul_nonneg (prod_nonneg fun e _ => ht e) (CycleForest.weight_nonneg ht _)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **Signed parameters against the positive envelope, tree by tree:** if `|t_e| ≤ w_e`, the
term of each tree for `t` is bounded in absolute value by its (unsigned) weight for `w`.  The trees
do not depend on the parameters (`trees_withParams`). -/
theorem abs_tree_term_le (w : E → ℝ) (hw : ∀ e, |H.t e| ≤ w e) (T : (_ : Finset E) × CycleForest E) :
    |(∏ e ∈ T.1, H.t e) * T.2.signedWeight H.t| ≤ (∏ e ∈ T.1, w e) * T.2.weight w := by
  rw [CycleForest.signedWeight_eq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_prod]
  have hw0 : ∀ e, 0 ≤ w e := fun e => (abs_nonneg _).trans (hw e)
  exact mul_le_mul (prod_le_prod₀ (fun e _ => abs_nonneg _) fun e _ => hw e)
    (CycleForest.abs_weight_le hw _) (abs_nonneg _) (prod_nonneg fun e _ => hw0 e)

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma isOrientation_withParams (w : E → ℝ) :
    (H.withParams w).IsOrientation ord ↔ H.IsOrientation ord := Iff.rfl

omit [DecidableEq E] in
lemma isStack_withParams (w : E → ℝ) (R : Finset V) (l : List V) (F : CycleForest E) :
    (H.withParams w).IsStack ord R l F ↔ H.IsStack ord R l F := by
  induction F generalizing R l with
  | nil => cases l <;> simp [IsStack]
  | skip F ih => cases l <;> simp [IsStack, ih]
  | cons C K F ihK ihF => cases l <;> simp [IsStack, ihK, ihF, polymersThrough_withParams]

/-- The trees do not depend on the parameters. -/
lemma trees_withParams (w : E → ℝ) (W : Finset V) (x : V) (k : ℕ) :
    (H.withParams w).trees ord W x k = H.trees ord W x k := by
  ext T
  rw [mem_trees, mem_trees, isStack_withParams, polymersThrough_withParams]

/-- **Signed parameters against the positive envelope** via the trees: if `|t_e| ≤ w_e`, then
`|[z^{k+1}] B_W(x; t)| ≤ ∑_T ∏_{C ∈ T} w(C) = (−1)^k [z^{k+1}] B_W(x; w)`. -/
theorem abs_coeff_succ_Bser_le_trees (hord : H.IsOrientation ord) (w : E → ℝ)
    (hw : ∀ e, |H.t e| ≤ w e) (W : Finset V) (x : V) (k : ℕ) :
    |coeff (k + 1) (H.Bser W x)| ≤
        ∑ T ∈ H.trees ord W x k, (∏ e ∈ T.1, w e) * T.2.weight w ∧
      ∑ T ∈ H.trees ord W x k, (∏ e ∈ T.1, w e) * T.2.weight w =
        (-1) ^ k * coeff (k + 1) ((H.withParams w).Bser W x) := by
  constructor
  · rw [H.coeff_succ_Bser_eq_sum_trees ord hord]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => H.abs_tree_term_le w hw T)
  · rw [(H.withParams w).coeff_succ_Bser_eq_neg_one_pow_mul ord hord W x k, trees_withParams,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rfl

end WeightedMultigraph

end CriticalCounting.Ising
