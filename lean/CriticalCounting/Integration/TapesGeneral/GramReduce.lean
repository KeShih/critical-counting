import CriticalCounting.Integration.TapesGeneral.HybridForest

/-!
# The Gram entry is a Markov integral of lower arity

Formalizes the arity-reduction step of the paragraph "Fixed-arity Markov integral" of Appendix A
of *Critical Ising and Hard-Core Counting: compact self-contained proof*:

> At the next block, a node and its processed children, fix its outside parent `y` … In their
> conditional `L²` space let `g_c` be the product of factors touching the block with `c`
> inserted. … The Gram entry `E[g_c g_c' | y]` is a Markov integral of arity at most `r − 1`:
> each touched factor loses at least one position, and already processed siblings retain their
> current transition laws. Conditioning on `y` gives a Markov forest, by re-rooting at that
> state if necessary.

## Content

For a node `t`, representatives `R` of the processed nodes, a parent state `y` and two block
assignments `b, b'`, the (unnormalized) Gram entry `gramTrue t R (touchedProd fs t) y b b'` of
`Tapes/Procedure.lean` is written as an integral against the hybrid forest `hybF T M (t + 1)` of
`HybridForest.lean` of the explicit list of factors `gramFs T fs t R y b b'`:

* `indFactor`: the indicator `1[parent state of t = y]`, a factor of arity `≤ 1`
  (it reads the parent of `t`, an unprocessed node);
* `gramFactor … b f`: a factor `f` touching the block of `t`, with the block assignment `b`
  inserted and the rest decoded through the representatives (`blockFactor`); untouched factors
  are replaced by the constant `1`.

Main results:

* `gramTrue_eq_integralFactors`: `gramTrue … = (hybF T M (t+1)).integralFactors (gramFs …)`.
* `blockFactor_arity_lt`: **each touched factor loses at least one position**:
  `(blockFactor … f).arity < f.arity`; decoding does not add arguments, since every decoded
  position reads a single hybrid node (`dec_congr`).
* `gramFs_arity_le`: if every factor has arity `≤ r + 1` (`r ≥ 1`), every Gram factor has arity
  `≤ r`.

## Deviations from the paper

* No conditioning on `y` (no re-rooting): the Gram entry is the unnormalized one, jointly with
  the event `parent state = y`, which is a unary indicator factor (arity `1`). Hence the
  reduction is from arity `r + 1` to `max r 1`, and the recursion bottoms out at arity `1`
  (unary messages) rather than `0`. The accuracy needed from the inner oracle is then absolute
  (see `Induction.lean`).
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

/-- The constant factor `1` (arity `0`). -/
def oneFactor (N : ℕ) (α : Type*) : Factor N α where
  supp := ∅
  φ := fun _ => 1
  dependsOn := fun _ _ _ => rfl
  abs_le := fun _ => by simp

theorem oneFactor_arity (N : ℕ) (α : Type*) : (oneFactor N α).arity = 0 := rfl

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] {M : ℕ}

/-- A factor touching the block of `t`, with the block assignment `b` inserted, as a factor of
the hybrid forest at stage `t + 1`: it reads the hybrid nodes `prox` of its positions outside the
subtree of `t`. -/
noncomputable def blockFactor (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (b : Blk N σ M) (f : Factor N σ) : Factor N (Hyb σ M) where
  supp := (f.supp.filter (fun i => T.anc t i = false)).image (prox T (t.val + 1))
  φ z := f.φ (T.blockAsg t R (dec T (t.val + 1) R z) b)
  dependsOn := by
    intro z z' h
    apply f.dependsOn
    intro i hi
    cases hi' : T.anc t i
    · rw [T.blockAsg_of_not_anc R _ b hi', T.blockAsg_of_not_anc R _ b hi']
      apply dec_congr
      apply h
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hi, hi'⟩))
    · rw [T.blockAsg_of_anc R _ b hi', T.blockAsg_of_anc R _ b hi']
  abs_le z := f.abs_le _

/-- **Each touched factor loses at least one position.** -/
theorem blockFactor_arity_lt (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (b : Blk N σ M) (f : Factor N σ) (hf : T.touched t f) :
    (blockFactor T t R b f).arity < f.arity := by
  obtain ⟨i, hi, hit⟩ := hf
  unfold Factor.arity blockFactor
  refine lt_of_le_of_lt Finset.card_image_le (Finset.card_lt_card ?_)
  exact Finset.filter_ssubset.2 ⟨i, hi, by simp [hit]⟩

/-- The Gram factor of `f`: `blockFactor` if `f` touches the block of `t`, else `1`. -/
noncomputable def gramFactor (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (b : Blk N σ M) (f : Factor N σ) : Factor N (Hyb σ M) :=
  if T.touched t f then blockFactor T t R b f else oneFactor N (Hyb σ M)

theorem gramFactor_φ (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M) (b : Blk N σ M)
    (f : Factor N σ) (z : Fin N → Hyb σ M) :
    (gramFactor T t R b f).φ z =
      if T.touched t f then f.φ (T.blockAsg t R (dec T (t.val + 1) R z) b) else 1 := by
  unfold gramFactor
  split_ifs <;> rfl

theorem gramFactor_arity_le (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (b : Blk N σ M) (f : Factor N σ) {r : ℕ} (hf : f.arity ≤ r + 1) :
    (gramFactor T t R b f).arity ≤ r := by
  unfold gramFactor
  split_ifs with h
  · have := blockFactor_arity_lt T t R b f h
    omega
  · rw [oneFactor_arity]; exact Nat.zero_le _

/-- The indicator that the parent state of `t` is `y`, as a factor of the hybrid forest at
stage `t + 1` (it reads the parent of `t`). -/
noncomputable def indFactor (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) : Factor N (Hyb σ M) where
  supp := (T.par t).toFinset
  φ z := if T.pst t (dec T (t.val + 1) R z) = y then 1 else 0
  dependsOn := by
    intro z z' h
    have e : T.pst t (dec T (t.val + 1) R z) = T.pst t (dec T (t.val + 1) R z') := by
      apply T.pst_congr
      intro p hp
      apply dec_congr
      have hpt : p.val < t.val + 1 := Nat.lt_succ_of_lt (T.par_val_lt hp)
      have hprox : prox T (t.val + 1) p = p := by unfold prox; exact if_pos hpt
      rw [hprox]
      exact h p (by simp [hp])
    simp only [e]
  abs_le z := by split_ifs <;> simp

theorem indFactor_arity_le (T : MarkovForest N σ) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) : (indFactor T t R y).arity ≤ 1 := by
  show (T.par t).toFinset.card ≤ 1
  cases T.par t <;> simp

/-- **The factor list of the Gram entry** `(b, b')` at node `t` for the parent state `y`:
the indicator of `y`, then the Gram factors for `b`, then those for `b'`. -/
noncomputable def gramFs {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) (t : Fin N)
    (R : Reps N σ M) (y : Option σ) (b b' : Blk N σ M) : Fin (K + K + 1) → Factor N (Hyb σ M) :=
  Fin.cons (indFactor T t R y)
    (Fin.append (fun k => gramFactor T t R b (fs k)) (fun k => gramFactor T t R b' (fs k)))

theorem touchedProd_eq_prod_ite {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ)
    (t : Fin N) (x : Fin N → σ) :
    T.touchedProd fs t x = ∏ k, if T.touched t (fs k) then (fs k).φ x else 1 := by
  unfold MarkovForest.touchedProd
  rw [Finset.prod_filter]

theorem prodFactors_gramFs {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) (b b' : Blk N σ M) (z : Fin N → Hyb σ M) :
    prodFactors (gramFs T fs t R y b b') z =
      (if T.pst t (dec T (t.val + 1) R z) = y then 1 else 0) *
        T.touchedProd fs t (T.blockAsg t R (dec T (t.val + 1) R z) b) *
        T.touchedProd fs t (T.blockAsg t R (dec T (t.val + 1) R z) b') := by
  unfold prodFactors gramFs
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, gramFactor_φ, touchedProd_eq_prod_ite]
  rw [mul_assoc]
  rfl

/-- **The Gram entry is a Markov integral of the Gram factors on the hybrid forest.** -/
theorem gramTrue_eq_integralFactors [NeZero M] {K : ℕ} (T : MarkovForest N σ)
    (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M) (y : Option σ) (b b' : Blk N σ M) :
    T.gramTrue t R (T.touchedProd fs t) y b b' =
      (hybF T M (t.val + 1)).integralFactors (gramFs T fs t R y b b') := by
  set Fexp : (Fin N → σ) → ℝ := fun a => (if T.pst t a = y then 1 else 0) *
    T.touchedProd fs t (T.blockAsg t R a b) * T.touchedProd fs t (T.blockAsg t R a b')
    with hFexp
  have h1 : (hybF T M (t.val + 1)).integralFactors (gramFs T fs t R y b b') =
      (hybF T M (t.val + 1)).integral (fun z => Fexp (dec T (t.val + 1) R z)) := by
    unfold MarkovForest.integralFactors
    congr 1
    funext z
    rw [prodFactors_gramFs]
  rw [h1, hybF_integral_dec T (t.val + 1) t.isLt R Fexp]
  unfold MarkovForest.hyb MarkovForest.gramTrue MarkovForest.qW
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have hp : T.pst t (T.decode (t.val + 1) R x ι) = T.pst t x := by
    apply T.pst_congr
    intro p hp
    have hpt : p.val < t.val + 1 := Nat.lt_succ_of_lt (T.par_val_lt hp)
    simp [MarkovForest.decode, hpt]
  simp only [hFexp, hp]
  split_ifs <;> ring

/-- **Arity of the Gram factors.** If every factor has arity `≤ r + 1` with `r ≥ 1`, every
factor of the Gram list has arity `≤ r`. -/
theorem gramFs_arity_le {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) (t : Fin N)
    (R : Reps N σ M) (y : Option σ) (b b' : Blk N σ M) {r : ℕ} (hr : 1 ≤ r)
    (hfs : ∀ k, (fs k).arity ≤ r + 1) (i : Fin (K + K + 1)) :
    (gramFs T fs t R y b b' i).arity ≤ r := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [gramFs, Fin.cons_zero]
    exact (indFactor_arity_le T t R y).trans hr
  · simp only [gramFs, Fin.cons_succ]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; exact gramFactor_arity_le T t R b (fs k) (hfs k)
    · rw [Fin.append_right]; exact gramFactor_arity_le T t R b' (fs k) (hfs k)

end CriticalCounting.Integration.TapesGeneral
