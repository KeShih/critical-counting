import CriticalCounting.Integration.Tapes.Subtree
import CriticalCounting.Integration.Tapes.Replacement

/-!
# Hybrid laws of the upward sweep

Support for the paragraph "Fixed-arity Markov integral" of Appendix A of *Critical Ising and
Hard-Core Counting: compact self-contained proof*:

> Sweep upward, representing each processed subtree by a leaf with at most `M` complete
> assignments per parent state. A representative decodes original positions by pointers and
> stores its prescribed parent state; decoding does not add a factor argument. At the next block,
> a node and its processed children, fix its outside parent `y` (omit `y` at the root). … Given
> `y`, this block is independent of the remaining variables.

## Definitions

* `Reps N σ M`: representatives. `R u y : Fin M → (Fin N → σ)` is the list of `M` complete
  assignments of the subtree of `u` for the parent state `y` (only the coordinates in the subtree
  of `u` are meaningful).
* `decode t R x ι`: the configuration of the hybrid model at stage `t` (nodes `≥ t` processed):
  unprocessed nodes `w < t` take `x w`; a processed node `w` takes its value from the
  representative number `ι u` of its processed top `u = top t w`, for the parent state of `u`.
* `hyb t R F = E_{x ∼ law} E_{ι ∼ unif} F (decode t R x ι)`: the integral against the hybrid law
  at stage `t`. The index vector `ι : Fin N → Fin M` is uniform; only its entries at the tops are
  used.
* `blockAsg t R a b`: the configuration obtained from `a` by inserting the block assignment
  `b = (s, ι)` of node `t` (state `s` at `t`, representative `ι u` for each child `u` of `t`).

## Main identities

* `decode_succ_eq_blockAsg` (H1): at stage `t + 1`, the subtree of `t` is the block with
  assignment `(x t, ι)`.
* `decode_eq_blockAsg` (H2): at stage `t`, the subtree of `t` is the representative `ι t` of `t`.
* `blockAsg_congr_*`, `decode_congr_*`, `decode_succ_off_*`: what each object reads (used for
  conditioning and for the independence of the block from the rest given `y`).
* `sum_sum_mix`: independent copies of the index vector inside and outside a subtree.

## Deviations from the paper

The index vector `ι` has an entry for every node (only the entries at processed tops are read);
this replaces the paper's leaves "with at most `M` complete assignments" by a uniform index on
all nodes, which has the same law on the entries that are read.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

/-- Representatives: for each node `u` and parent state `y`, a list of `M` complete
assignments of the subtree of `u`. -/
abbrev Reps (N : ℕ) (σ : Type*) (M : ℕ) := Fin N → Option σ → Fin M → (Fin N → σ)

/-- A block assignment: a state of the node and a representative index for each child. -/
abbrev Blk (N : ℕ) (σ : Type*) (M : ℕ) := σ × (Fin N → Fin M)

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] (T : MarkovForest N σ) {M : ℕ}

/-- The hybrid configuration at stage `t`. -/
def decode (t : ℕ) (R : Reps N σ M) (x : Fin N → σ) (ι : Fin N → Fin M) : Fin N → σ :=
  fun w => if w.val < t then x w else
    R (T.top t w) (T.pst (T.top t w) x) (ι (T.top t w)) w

/-- Insert the block assignment `b` of node `t` into `a`. -/
def blockAsg (t : Fin N) (R : Reps N σ M) (a : Fin N → σ) (b : Blk N σ M) : Fin N → σ :=
  fun w => if T.anc t w = true then
    (if w = t then b.1 else R (T.top (t.val + 1) w) (some b.1) (b.2 (T.top (t.val + 1) w)) w)
    else a w

/-- The uniform weight of an index vector. -/
noncomputable def uw (N M : ℕ) : ℝ := ((M : ℝ) ^ N)⁻¹

/-- The integral against the hybrid law at stage `t`. -/
noncomputable def hyb (t : ℕ) (R : Reps N σ M) (F : (Fin N → σ) → ℝ) : ℝ :=
  ∑ x, T.law x * ∑ ι : Fin N → Fin M, uw N M * F (T.decode t R x ι)

/-! ### What the hybrid objects read -/

theorem blockAsg_of_anc {t w : Fin N} (R : Reps N σ M) (a : Fin N → σ) (b : Blk N σ M)
    (h : T.anc t w = true) :
    T.blockAsg t R a b w =
      (if w = t then b.1 else R (T.top (t.val + 1) w) (some b.1) (b.2 (T.top (t.val + 1) w)) w) := by
  simp [blockAsg, h]

theorem blockAsg_of_not_anc {t w : Fin N} (R : Reps N σ M) (a : Fin N → σ) (b : Blk N σ M)
    (h : T.anc t w = false) : T.blockAsg t R a b w = a w := by
  simp [blockAsg, h]

/-- `blockAsg` reads `a` only outside the subtree of `t`. -/
theorem blockAsg_congr_left {t : Fin N} (R : Reps N σ M) {a a' : Fin N → σ} (b : Blk N σ M)
    (h : ∀ w, T.anc t w = false → a w = a' w) : T.blockAsg t R a b = T.blockAsg t R a' b := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc R a b hw, T.blockAsg_of_not_anc R a' b hw, h w hw]
  · rw [T.blockAsg_of_anc R a b hw, T.blockAsg_of_anc R a' b hw]

/-- `blockAsg` reads the index vector of `b` only inside the subtree of `t`. -/
theorem blockAsg_congr_idx {t : Fin N} (R : Reps N σ M) (a : Fin N → σ) (s : σ)
    {ι ι' : Fin N → Fin M} (h : ∀ u, T.anc t u = true → ι u = ι' u) :
    T.blockAsg t R a (s, ι) = T.blockAsg t R a (s, ι') := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc R a _ hw, T.blockAsg_of_not_anc R a _ hw]
  · rw [T.blockAsg_of_anc R a _ hw, T.blockAsg_of_anc R a _ hw]
    by_cases hwt : w = t
    · simp [hwt]
    · simp only [hwt, if_false]
      rw [h _ (T.anc_top_succ_of_anc hw hwt)]

/-- `blockAsg t` reads the representatives only at nodes `> t`. -/
theorem blockAsg_congr_reps {t : Fin N} {R R' : Reps N σ M} (hR : ∀ u : Fin N, t < u → R u = R' u)
    (a : Fin N → σ) (b : Blk N σ M) : T.blockAsg t R a b = T.blockAsg t R' a b := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc R a b hw, T.blockAsg_of_not_anc R' a b hw]
  · rw [T.blockAsg_of_anc R a b hw, T.blockAsg_of_anc R' a b hw]
    by_cases hwt : w = t
    · simp [hwt]
    · simp only [hwt, if_false]
      rw [hR _ (T.par_lt _ _ (T.par_top_succ_of_anc hw hwt))]

/-- Gluing: keeping the subtree of `t` from a configuration with an inserted block and the
rest from `a` gives the block inserted into `a`. -/
theorem merge_blockAsg {t : Fin N} (R : Reps N σ M) (a a' : Fin N → σ) (b : Blk N σ M) :
    (fun w => if T.anc t w = true then T.blockAsg t R a' b w else a w) = T.blockAsg t R a b := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc R a b hw]; simp
  · rw [T.blockAsg_of_anc R a b hw, T.blockAsg_of_anc R a' b hw]; simp

/-- `decode t` reads `x` only at nodes `< t`. -/
theorem decode_congr_x {t : ℕ} (R : Reps N σ M) {x x' : Fin N → σ} (ι : Fin N → Fin M)
    (h : ∀ i : Fin N, i.val < t → x i = x' i) : T.decode t R x ι = T.decode t R x' ι := by
  funext w
  unfold decode
  split_ifs with hw
  · exact h w hw
  · rw [T.pst_congr (x := x) (x' := x') fun p hp => h p (T.par_top_lt (not_lt.1 hw) hp)]

/-- `decode t` reads the representatives only at nodes `≥ t`. -/
theorem decode_congr_reps {t : ℕ} {R R' : Reps N σ M} (hR : ∀ u : Fin N, t ≤ u.val → R u = R' u)
    (x : Fin N → σ) (ι : Fin N → Fin M) : T.decode t R x ι = T.decode t R' x ι := by
  funext w
  unfold decode
  split_ifs with hw
  · rfl
  · rw [hR _ (T.le_top (not_lt.1 hw))]

theorem decode_N (R : Reps N σ M) (x : Fin N → σ) (ι : Fin N → Fin M) :
    T.decode N R x ι = x := by
  funext w; simp [decode, w.isLt]

theorem decode_zero (R : Reps N σ M) (x x' : Fin N → σ) (ι : Fin N → Fin M) :
    T.decode 0 R x ι = T.decode 0 R x' ι :=
  T.decode_congr_x R ι fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Outside the subtree of `t`, `decode (t+1)` reads `x` only at nodes `< t`. -/
theorem decode_succ_off_x {t : Fin N} (R : Reps N σ M) (x : Fin N → σ) (s : σ)
    (ι : Fin N → Fin M) (w : Fin N) (hw : T.anc t w = false) :
    T.decode (t.val + 1) R (update x t s) ι w = T.decode (t.val + 1) R x ι w := by
  unfold decode
  have hwt : w ≠ t := fun e => by rw [e, T.anc_self] at hw; cases hw
  split_ifs with h1
  · simp [hwt]
  · have hw1 : t.val + 1 ≤ w.val := not_lt.1 h1
    rw [T.pst_update_of_ne]
    intro hp
    have := T.anc_of_par hp
    rw [T.not_anc_top_succ hw1 hw] at this
    cases this

/-- Outside the subtree of `t`, `decode (t+1)` reads the index vector only outside the subtree
of `t`. -/
theorem decode_succ_off_idx {t : Fin N} (R : Reps N σ M) (x : Fin N → σ)
    {ι ι' : Fin N → Fin M} (h : ∀ u, T.anc t u = false → ι u = ι' u) (w : Fin N)
    (hw : T.anc t w = false) :
    T.decode (t.val + 1) R x ι w = T.decode (t.val + 1) R x ι' w := by
  unfold decode
  split_ifs with h1
  · rfl
  · rw [h _ (T.not_anc_top_succ (not_lt.1 h1) hw)]

/-- **(H1)** At stage `t + 1`, the subtree of `t` carries the block assignment `(x t, ι)`. -/
theorem decode_succ_eq_blockAsg (t : Fin N) (R : Reps N σ M) (x : Fin N → σ)
    (ι : Fin N → Fin M) :
    T.decode (t.val + 1) R x ι = T.blockAsg t R (T.decode (t.val + 1) R x ι) (x t, ι) := by
  funext w
  cases hw : T.anc t w
  · rw [T.blockAsg_of_not_anc R _ _ hw]
  · rw [T.blockAsg_of_anc R _ _ hw]
    by_cases hwt : w = t
    · subst hwt; simp [decode]
    · have hw1 := T.succ_le_of_anc_ne hw hwt
      simp only [hwt, if_false, decode, show ¬ w.val < t.val + 1 by omega]
      rw [pst, T.par_top_succ_of_anc hw hwt]
      rfl

/-- **(H2)** At stage `t`, the subtree of `t` carries the representative `ι t` of `t` for the
parent state of `t`; outside the subtree, stages `t` and `t + 1` agree. -/
theorem decode_eq_merge (t : Fin N) (R : Reps N σ M) (x : Fin N → σ) (ι : Fin N → Fin M) :
    T.decode t.val R x ι = fun w => if T.anc t w = true then R t (T.pst t x) (ι t) w
      else T.decode (t.val + 1) R x ι w := by
  funext w
  cases hw : T.anc t w
  · simp only [Bool.false_eq_true, if_false]
    have hwt : w ≠ t := fun e => by rw [e, T.anc_self] at hw; cases hw
    unfold decode
    by_cases h1 : w.val < t.val
    · simp [h1, Nat.lt_succ_of_lt h1]
    · have h2 : ¬ w.val < t.val + 1 := by
        have : w.val ≠ t.val := fun e => hwt (Fin.ext e)
        omega
      simp only [h1, h2, if_false]
      rw [T.top_succ_of_not_anc (by omega) hw]
  · simp only [if_true]
    unfold decode
    have h1 : ¬ w.val < t.val := not_lt.2 (T.anc_le w hw)
    simp only [h1, if_false, T.top_of_anc hw]

/-! ### Sums over index vectors -/

theorem sum_uw [NeZero M] : ∑ _ι : Fin N → Fin M, uw N M = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, uw]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M)))

theorem uw_eq_inv_card : uw N M = ((Fintype.card (Fin N → Fin M) : ℕ) : ℝ)⁻¹ := by
  rw [uw, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast; rfl

theorem uw_nonneg : 0 ≤ uw N M := by
  unfold uw; positivity

end MarkovForest

/-- **Independent copies.** Mixing two configurations along a fixed set of coordinates: the map
`(x, x') ↦ (mix x x', mix x' x)` is an involution, so every configuration is hit `|β^ι|` times. -/
theorem sum_sum_mix {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (A : ι → Bool)
    (Φ : (ι → β) → ℝ) :
    ∑ x : ι → β, ∑ x' : ι → β, Φ (fun u => if A u = true then x' u else x u) =
      (Fintype.card (ι → β) : ℝ) * ∑ x, Φ x := by
  let mix : (ι → β) → (ι → β) → (ι → β) := fun x x' u => if A u = true then x' u else x u
  let e : (ι → β) × (ι → β) ≃ (ι → β) × (ι → β) :=
    { toFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      invFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      left_inv := fun p => by
        ext u <;> simp only [mix] <;> split_ifs <;> rfl
      right_inv := fun p => by
        ext u <;> simp only [mix] <;> split_ifs <;> rfl }
  calc ∑ x : ι → β, ∑ x' : ι → β, Φ (fun u => if A u = true then x' u else x u)
      = ∑ p : (ι → β) × (ι → β), Φ (e p).1 := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : (ι → β) × (ι → β), Φ p.1 := Equiv.sum_comp e (fun p => Φ p.1)
    _ = ∑ x, ∑ _x' : ι → β, Φ x := Fintype.sum_prod_type _
    _ = (Fintype.card (ι → β) : ℝ) * ∑ x, Φ x := by
        simp [Finset.sum_const, Finset.mul_sum, nsmul_eq_mul]


end CriticalCounting.Integration.Tapes
