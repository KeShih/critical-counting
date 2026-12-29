import CriticalCounting.Integration.Tapes.Hybrid

/-!
# The upward sweep with a Gram oracle, and its error bound

Formalizes the inductive step of the paragraph "Fixed-arity Markov integral" of Appendix A of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Sweep upward, representing each processed subtree by a leaf with at most `M` complete
> assignments per parent state. … At the next block, a node and its processed children, fix its
> outside parent `y` (omit `y` at the root). Its assignment `c` has an explicit law … Given `y`,
> this block is independent of the remaining variables. In their conditional `L²` space let `g_c`
> be the product of factors touching the block with `c` inserted. All other factors are a common
> test of norm at most one. The Gram entry `E[g_c g_c' | y]` is a Markov integral of arity at
> most `r − 1` … Apply (Tape 1), replacing this conditional law by its uniform representative
> list. The error for the full conditional integral is `O(M^{−1/2} + √ζ)` by Cauchy–Schwarz;
> integrate over `y`. Each subsequent replacement concerns the current positive law, so the
> errors add over original nodes.

## The procedure (`reps`, `output`)

Nodes are processed in the order `N − 1, …, 0` (children before parents). At node `t` with
parent state `y`, the block assignments are `b = (s, ι) ∈ σ × (Fin N → Fin M)` (state of `t`,
representative index of each child; entries of `ι` at non-children are dummies), with law
`blkLaw t y (s, ι) = κ t y s · M^{−N}`. The representatives of `t` for `y` are the first `M`
choices of the approximate-Gram greedy of (Tape 1) (`greedySeq` of `Greedy.lean`) for the Gram
matrix supplied by an oracle `O t R y` that sees the representatives `R` of the processed nodes
`> t`. The `output` is the average of the integrand over the representatives at the roots.

## Main results

* `hyb_N`, `hyb_zero`: the hybrid integral at stage `N` is the exact integral; at stage `0` it is
  the `output`.
* `hyb_succ_eq_block`, `hyb_eq_reps`: the hybrid integrals before and after processing `t`,
  written with the block law (conditioning on the parent state, independence of the block given
  it) and with the representative list.
* `hyb_sub_eq`: the change is `∑_y ∫ q_y (mean over representatives − block-law mean of g) · h`,
  with `g` the touched factors (`blockG`) and `h` the untouched ones (`blockH`).
* `hyb_step`: **one replacement** changes the integral of a product of factors by at most
  `1/√M + √(6ζ)` if the oracle is `ζ`-accurate relative to `P(parent state = y)`
  (`OracleAccurate`) for the Gram matrix `gramTrue` of the touched factors.
* `output_error`: **the errors add over the nodes**:
  `|output − E[∏ factors]| ≤ N (1/√M + √(6ζ))`.
* `hyb_step_abs`, `output_error_abs`: the same with absolute Gram accuracy `ζ`
  (`OracleAccurateAbs`, no conditioning on `y`): `N (1/√M + √(6ζ) √(|σ| + 1))`.

## Deviations from the paper

* Explicit constants `N (1/√M + √(6ζ))` instead of `O(M^{−1/2} + √ζ)` per node.
* No splitting into binary branching: a block contains the node and all of its children; the
  block alphabet is `σ × (Fin N → Fin M)` (dummies at non-children) instead of `σ × M^{≤2}`.
  This changes only the size of the explicit law, which is irrelevant without a cost model.
* The oracle is a parameter. Its accuracy (`OracleAccurate`) is required for every state of the
  representatives; in the paper the oracle is the inductive procedure of lower arity. The binary
  case, where the oracle is exact unary message passing, is in `Binary.lean`; the arity
  induction itself is not formalized (see `Arity.lean`, which also notes that without a cost
  model the exact finite-sum Gram oracle already gives `N/√M` for every arity).
* The Gram matrix is unnormalized (joint with the event `parent state = y`, `gramTrue`), up to a
  free scale `l ≥ 0` in the accuracy condition. This replaces the paper's conditional Gram
  `E[g_c g_c' | y]` and its "rational conditioning" / "dummy laws" for zero-probability rows.
* Arbitrary real arithmetic; the greedy minimizer is chosen by `Classical.choose`
  (`greedySeq`); no cost model.
-/

open Finset Function
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

/-- A fixed (garbage) configuration, used for coordinates that are never read. -/
noncomputable def x0 {N : ℕ} {σ : Type*} [Nonempty σ] : Fin N → σ :=
  fun _ => Classical.arbitrary σ

/-- A Gram oracle: for node `t`, current representatives `R`, parent state `y` and two block
assignments, an approximation of the (conditional) Gram entry. -/
abbrev GramOracle (N : ℕ) (σ : Type*) (M : ℕ) :=
  Fin N → Reps N σ M → Option σ → Blk N σ M → Blk N σ M → ℝ

/-- The representatives of the nodes `> t`, with dummies elsewhere. -/
noncomputable def restrictAbove {N : ℕ} {σ : Type*} [Nonempty σ] {M : ℕ} (t : Fin N)
    (R : Reps N σ M) : Reps N σ M :=
  fun u => if t < u then R u else fun _ _ => x0

theorem restrictAbove_of_lt {N : ℕ} {σ : Type*} [Nonempty σ] {M : ℕ} {t u : Fin N}
    (R : Reps N σ M) (h : t < u) : restrictAbove t R u = R u := by
  simp [restrictAbove, h]

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] (T : MarkovForest N σ)
  {M : ℕ} [NeZero M]

/-- The explicit law of the block assignment of node `t` given the parent state `y`. -/
noncomputable def blkLaw (t : Fin N) (y : Option σ) (b : Blk N σ M) : ℝ := T.κ t y b.1 * uw N M

/-- **The procedure.** Representatives of node `t`: the first `M` approximate-Gram greedy
choices for the block law of `t`, decoded into complete assignments of the subtree of `t`.
Defined by recursion from the leaves up (`t` uses the representatives of the nodes `> t`). -/
noncomputable def reps (O : GramOracle N σ M) (t : Fin N) : Option σ → Fin M → (Fin N → σ) :=
  fun y i => T.blockAsg t (fun u => if _h : t < u then reps O u else fun _ _ => x0) x0
    (greedySeq (O t (fun u => if _h : t < u then reps O u else fun _ _ => x0) y)
      (T.blkLaw t y) i.val)
termination_by N - t.val
decreasing_by all_goals (have := u.isLt; have : t.val < u.val := _h; omega)

/-- The greedy choices made at node `t` for the parent state `y`. -/
noncomputable def repsGreedy (O : GramOracle N σ M) (t : Fin N) (y : Option σ) : ℕ → Blk N σ M :=
  greedySeq (O t (restrictAbove t (T.reps O)) y) (T.blkLaw t y)

theorem reps_eq (O : GramOracle N σ M) (t : Fin N) (y : Option σ) (i : Fin M) :
    T.reps O t y i =
      T.blockAsg t (restrictAbove t (T.reps O)) x0 (T.repsGreedy O t y i.val) := by
  rw [reps]
  simp only [dite_eq_ite]
  rfl

/-- **The output** of the procedure: the average of `F` over the representatives at the roots
(all nodes processed). -/
noncomputable def output (O : GramOracle N σ M) (F : (Fin N → σ) → ℝ) : ℝ :=
  ∑ ι : Fin N → Fin M, uw N M * F (T.decode 0 (T.reps O) x0 ι)

/-- The weight of `(x, ι)` jointly with the parent state of `t` being `y`. -/
noncomputable def qW (t : Fin N) (y : Option σ) (z : (Fin N → σ) × (Fin N → Fin M)) : ℝ :=
  (if T.pst t z.1 = y then T.law z.1 else 0) * uw N M

/-- The probability that the parent state of `t` is `y`. -/
noncomputable def condMass (t : Fin N) (y : Option σ) : ℝ :=
  ∑ x, if T.pst t x = y then T.law x else 0

/-- The exact (unnormalized) Gram entry of the block factors `G` at node `t` for the parent
state `y`, against the hybrid law in which the nodes `> t` are processed. -/
noncomputable def gramTrue (t : Fin N) (R : Reps N σ M) (G : (Fin N → σ) → ℝ) (y : Option σ)
    (b b' : Blk N σ M) : ℝ :=
  ∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z *
    G (T.blockAsg t R (T.decode (t.val + 1) R z.1 z.2) b) *
    G (T.blockAsg t R (T.decode (t.val + 1) R z.1 z.2) b')

/-- A factor touches the block of `t` if it reads a node of the subtree of `t`. -/
def touched (t : Fin N) (f : Factor N σ) : Prop := ∃ i ∈ f.supp, T.anc t i = true

instance (t : Fin N) (f : Factor N σ) : Decidable (T.touched t f) := by
  unfold touched; infer_instance

/-- The product of the factors touching the block of `t` (the block factor `g_c`). -/
def touchedProd {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (x : Fin N → σ) : ℝ :=
  ∏ k ∈ univ.filter (fun k => T.touched t (fs k)), (fs k).φ x

/-- The product of the other factors (the common test). -/
def restProd {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (x : Fin N → σ) : ℝ :=
  ∏ k ∈ univ.filter (fun k => ¬ T.touched t (fs k)), (fs k).φ x

/-- The oracle is `ζ`-accurate: for every node, every state of the representatives and every
parent state `y`, some nonnegative multiple of its answer is within `ζ · P(parent state = y)` of
the exact Gram matrix of the touched factors (e.g. the conditional Gram within `ζ`). -/
def OracleAccurate {K : ℕ} (fs : Fin K → Factor N σ) (O : GramOracle N σ M) (ζ : ℝ) : Prop :=
  ∀ t R y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
    |l * O t R y b b' - T.gramTrue t R (T.touchedProd fs t) y b b'| ≤ ζ * T.condMass t y

/-! ### Elementary facts -/

theorem blkLaw_nonneg (t : Fin N) (y : Option σ) (b : Blk N σ M) : 0 ≤ T.blkLaw t y b :=
  mul_nonneg (T.κ_nonneg _ _ _) uw_nonneg

theorem sum_blkLaw (t : Fin N) (y : Option σ) : ∑ b : Blk N σ M, T.blkLaw t y b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [blkLaw, ← Finset.mul_sum, sum_uw, mul_one, T.κ_sum]

theorem qW_nonneg (t : Fin N) (y : Option σ) (z : (Fin N → σ) × (Fin N → Fin M)) :
    0 ≤ T.qW t y z := by
  unfold qW
  split_ifs
  · exact mul_nonneg (T.law_nonneg _) uw_nonneg
  · simp

theorem sum_qW (t : Fin N) (y : Option σ) :
    ∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z = T.condMass t y := by
  rw [Fintype.sum_prod_type]
  simp only [qW, ← Finset.mul_sum, sum_uw, mul_one, condMass]

theorem sum_condMass (t : Fin N) : ∑ y, T.condMass t y = 1 := by
  unfold condMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact T.sum_law

/-- Regrouping a hybrid integral by the parent state of `t`. -/
theorem regroup (t : Fin N) (Ψ : (Fin N → σ) → Option σ → (Fin N → Fin M) → ℝ) :
    ∑ x, T.law x * ∑ ι, uw N M * Ψ x (T.pst t x) ι =
      ∑ y, ∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z * Ψ z.1 y z.2 := by
  simp only [Fintype.sum_prod_type, qW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ y, ∑ ι, (if T.pst t x = y then T.law x else 0) * uw N M * Ψ x y ι =
      if T.pst t x = y then ∑ ι, T.law x * uw N M * Ψ x y ι else 0 := by
    intro y; split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ι _ => by ring

theorem prodFactors_split {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (x : Fin N → σ) :
    prodFactors fs x = T.touchedProd fs t x * T.restProd fs t x :=
  (Finset.prod_filter_mul_prod_filter_not univ _ _).symm

theorem restProd_blockAsg {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M)
    (a : Fin N → σ) (b : Blk N σ M) :
    T.restProd fs t (T.blockAsg t R a b) = T.restProd fs t a := by
  unfold restProd
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' : ¬ T.touched t (fs k) := (Finset.mem_filter.1 hk).2
  apply (fs k).dependsOn
  intro i hi
  have : T.anc t i = false := by
    by_contra h
    exact hk' ⟨i, hi, by simpa using h⟩
  exact T.blockAsg_of_not_anc R a b this

theorem abs_touchedProd_le {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (x : Fin N → σ) :
    |T.touchedProd fs t x| ≤ 1 := by
  rw [touchedProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun k _ => abs_nonneg _) (fun k _ => (fs k).abs_le x)

theorem abs_restProd_le {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (x : Fin N → σ) :
    |T.restProd fs t x| ≤ 1 := by
  rw [restProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun k _ => abs_nonneg _) (fun k _ => (fs k).abs_le x)

theorem card_idx_ne_zero : (Fintype.card (Fin N → Fin M) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem uw_mul_card : uw N M * (Fintype.card (Fin N → Fin M) : ℝ) = 1 := by
  rw [uw_eq_inv_card]; exact inv_mul_cancel₀ card_idx_ne_zero

/-! ### The hybrid integrals before and after processing node `t` -/

/-- **Before processing `t`.** Conditioning on the parent state of `t`, the block of `t` (the
state of `t` and the representatives of its children) has the explicit law `blkLaw` and is
independent of the rest. -/
theorem hyb_succ_eq_block (t : Fin N) (R : Reps N σ M) (F : (Fin N → σ) → ℝ) :
    T.hyb (t.val + 1) R F = ∑ x, T.law x * ∑ ι, uw N M *
      ∑ b, T.blkLaw t (T.pst t x) b * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) b) := by
  have hA : T.hyb (t.val + 1) R F = T.integral (fun x => ∑ ι, uw N M *
      F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (x t, ι))) := by
    unfold hyb integral
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← T.decode_succ_eq_blockAsg]
  have hdep : DependsOn (fun x => ∑ ι, uw N M *
      F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (x t, ι))) {i : Fin N | i.val ≤ t.val} := by
    intro x x' hxx
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [T.decode_congr_x R ι (x' := x') fun i hi => hxx i (Nat.lt_succ_iff.1 hi),
      hxx t (show t.val ≤ t.val from le_refl _)]
  rw [hA, T.integral_cond t _ hdep]
  unfold integral
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hD : ∀ s ι, T.blockAsg t R (T.decode (t.val + 1) R (update x t s) ι)
      ((update x t s) t, ι) = T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι) := by
    intro s ι
    rw [update_self]
    exact T.blockAsg_congr_left R _ fun w hw => T.decode_succ_off_x R x s ι w hw
  simp only [hD]
  have hmix : ∀ s, ∑ ι, uw N M * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι)) =
      ∑ ι, uw N M * ∑ ι', uw N M * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι')) := by
    intro s
    have h := sum_sum_mix (T.anc t)
      (fun κ => F (T.blockAsg t R (T.decode (t.val + 1) R x κ) (s, κ)))
    have hm : ∀ ι ι' : Fin N → Fin M,
        T.blockAsg t R (T.decode (t.val + 1) R x (fun u => if T.anc t u = true then ι' u else ι u))
          (s, fun u => if T.anc t u = true then ι' u else ι u) =
        T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι') := by
      intro ι ι'
      rw [T.blockAsg_congr_left R _ (fun w hw => T.decode_succ_off_idx R x
        (ι := fun u => if T.anc t u = true then ι' u else ι u) (ι' := ι)
        (fun u hu => by simp [hu]) w hw)]
      exact T.blockAsg_congr_idx R _ s (fun u hu => by simp [hu])
    simp only [hm] at h
    calc ∑ ι, uw N M * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι))
        = uw N M * (uw N M * (Fintype.card (Fin N → Fin M) : ℝ) *
            ∑ ι, F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι))) := by
          rw [uw_mul_card, one_mul, Finset.mul_sum]
      _ = uw N M * (uw N M * ∑ ι, ∑ ι',
            F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι'))) := by
          rw [h, mul_assoc]
      _ = ∑ ι, uw N M * ∑ ι', uw N M *
            F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (s, ι')) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ι _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  simp only [hmix, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ι' _ => ?_
  simp only [blkLaw]
  ring

/-- **After processing `t`.** If the representatives of `t` are the decoded choices `c y i`,
the block of `t` is replaced by the uniform law on its `M` representatives. -/
theorem hyb_eq_reps (t : Fin N) (R : Reps N σ M) (c : Option σ → ℕ → Blk N σ M)
    (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val)) (F : (Fin N → σ) → ℝ) :
    T.hyb t.val R F = ∑ x, T.law x * ∑ ι, uw N M * ((M : ℝ)⁻¹ *
      ∑ i ∈ range M, F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i))) := by
  unfold hyb
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have h1 : ∀ ι, T.decode t.val R x ι =
      T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) (ι t).val) := by
    intro ι
    rw [T.decode_eq_merge, ← T.merge_blockAsg R _ x0]
    funext w
    split_ifs
    · rw [hR]
    · rfl
  simp only [h1]
  have h2 := sum_sum_update
    (fun ι => F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) (ι t).val))) t
  have h3 : ∀ (ι : Fin N → Fin M) (i : Fin M),
      T.blockAsg t R (T.decode (t.val + 1) R x (update ι t i)) (c (T.pst t x) ((update ι t i) t).val)
        = T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i.val) := by
    intro ι i
    rw [update_self]
    refine T.blockAsg_congr_left R _ fun w hw => T.decode_succ_off_idx R x ?_ w hw
    intro u hu
    have : u ≠ t := fun e => by rw [e, T.anc_self] at hu; cases hu
    simp [this]
  simp only [h3, Fintype.card_fin] at h2
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have h4 : ∀ ι, ∑ i ∈ range M, F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i))
      = ∑ i : Fin M, F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i.val)) :=
    fun ι => (Fin.sum_univ_eq_sum_range
      (fun i => F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i))) M).symm
  simp only [h4]
  calc ∑ ι, uw N M * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) (ι t).val))
      = uw N M * (M : ℝ)⁻¹ * ((M : ℝ) * ∑ ι,
          F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) (ι t).val))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι _ => ?_
        field_simp
    _ = ∑ ι, uw N M * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c (T.pst t x) i.val))) := by
        rw [← h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι _ => ?_
        ring

/-- The block factor `g_b` at node `t`: the touched factors with the block assignment `b`
inserted, as a function of `(x, ι)`. -/
def blockG {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M) (b : Blk N σ M)
    (z : (Fin N → σ) × (Fin N → Fin M)) : ℝ :=
  T.touchedProd fs t (T.blockAsg t R (T.decode (t.val + 1) R z.1 z.2) b)

/-- The common test at node `t`: the untouched factors. -/
def blockH {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M)
    (z : (Fin N → σ) × (Fin N → Fin M)) : ℝ :=
  T.restProd fs t (T.decode (t.val + 1) R z.1 z.2)

/-- **The replacement at node `t`, exactly.** The change of the hybrid integral is the sum over
parent states `y` of the integral against `q_y` of (representative mean − block-law mean of the
block factor) × (common test). -/
theorem hyb_sub_eq {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M)
    (c : Option σ → ℕ → Blk N σ M) (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val)) :
    T.hyb t.val R (prodFactors fs) - T.hyb (t.val + 1) R (prodFactors fs) =
      ∑ y, ∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs t R (c y i) z) -
        ∑ b, T.blkLaw t y b * T.blockG fs t R b z) * T.blockH fs t R z := by
  have hF : ∀ (z : (Fin N → σ) × (Fin N → Fin M)) b,
      prodFactors fs (T.blockAsg t R (T.decode (t.val + 1) R z.1 z.2) b) =
        T.blockG fs t R b z * T.blockH fs t R z := by
    intro z b
    rw [T.prodFactors_split fs t, T.restProd_blockAsg]
    rfl
  have e1 := T.regroup t (fun x y ι => (M : ℝ)⁻¹ *
      ∑ i ∈ range M, prodFactors fs (T.blockAsg t R (T.decode (t.val + 1) R x ι) (c y i)))
  have e2 := T.regroup t (fun x y ι =>
      ∑ b, T.blkLaw t y b * prodFactors fs (T.blockAsg t R (T.decode (t.val + 1) R x ι) b))
  beta_reduce at e1 e2
  rw [T.hyb_eq_reps t R c hR, T.hyb_succ_eq_block t R, e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [hF, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_; ring
  · refine Finset.sum_congr rfl fun b _ => ?_; ring

/-- **One replacement.** If the representatives of `t` are the approximate-Gram greedy choices
for an oracle that is `ζ`-accurate relative to `P(parent state = y)`, replacing the block law
of `t` by its representative list changes the integral of a product of factors by at most
`1/√M + √(6ζ)`. -/
theorem hyb_step {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M)
    (c : Option σ → ℕ → Blk N σ M) (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val))
    (Kg : Option σ → Blk N σ M → Blk N σ M → ℝ) (hc : ∀ y, IsGreedy (Kg y) (T.blkLaw t y) (c y))
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hK : ∀ y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
      |l * Kg y b b' - T.gramTrue t R (T.touchedProd fs t) y b b'| ≤ ζ * T.condMass t y) :
    |T.hyb t.val R (prodFactors fs) - T.hyb (t.val + 1) R (prodFactors fs)| ≤
      1 / √(M : ℝ) + √(6 * ζ) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  rw [T.hyb_sub_eq fs t R c hR]
  have hbound : ∀ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs t R (c y i) z) -
        ∑ b, T.blkLaw t y b * T.blockG fs t R b z) * T.blockH fs t R z| ≤
      (∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z) * (1 / √(M : ℝ) + √(6 * ζ)) := by
    intro y
    obtain ⟨l, hl, hKl⟩ := hK y
    refine replacement_error_unit (T.qW t y) (T.qW_nonneg t y) (T.blkLaw t y)
      (T.blkLaw_nonneg t y) (T.sum_blkLaw t y) (T.blockG fs t R)
      (fun b z => T.abs_touchedProd_le fs t _) (Kg y) hl hζ ?_ (c y) (hc y) hM
      (T.blockH fs t R) (fun z => T.abs_restProd_le fs t _)
    intro a b
    rw [T.sum_qW]
    exact hKl a b
  calc _ ≤ ∑ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs t R (c y i) z) -
          ∑ b, T.blkLaw t y b * T.blockG fs t R b z) * T.blockH fs t R z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z) *
          (1 / √(M : ℝ) + √(6 * ζ)) := Finset.sum_le_sum fun y _ => hbound y
    _ = 1 / √(M : ℝ) + √(6 * ζ) := by
        simp only [T.sum_qW, ← Finset.sum_mul, T.sum_condMass, one_mul]

/-- **One replacement, absolute Gram accuracy.** If the oracle is only `ζ`-accurate in absolute
terms for the unnormalized Gram matrix (no conditioning on `y`), the replacement error is at
most `1/√M + √(6ζ) · √(|σ| + 1)` (Cauchy–Schwarz over the `|σ| + 1` parent states). -/
theorem hyb_step_abs {K : ℕ} (fs : Fin K → Factor N σ) (t : Fin N) (R : Reps N σ M)
    (c : Option σ → ℕ → Blk N σ M) (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val))
    (Kg : Option σ → Blk N σ M → Blk N σ M → ℝ) (hc : ∀ y, IsGreedy (Kg y) (T.blkLaw t y) (c y))
    {ζ : ℝ}
    (hK : ∀ y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
      |l * Kg y b b' - T.gramTrue t R (T.touchedProd fs t) y b b'| ≤ ζ) :
    |T.hyb t.val R (prodFactors fs) - T.hyb (t.val + 1) R (prodFactors fs)| ≤
      1 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  rw [T.hyb_sub_eq fs t R c hR]
  have hM0 : 0 < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  have hsq : ∀ (y : Option σ) (f : (Fin N → σ) × (Fin N → Fin M) → ℝ), (∀ z, |f z| ≤ 1) →
      ∑ z, T.qW t y z * f z ^ 2 ≤ T.condMass t y := by
    intro y f hf
    rw [← T.sum_qW (M := M)]
    refine Finset.sum_le_sum fun z _ => ?_
    have : f z ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf z)
    calc T.qW t y z * f z ^ 2 ≤ T.qW t y z * 1 := mul_le_mul_of_nonneg_left this (T.qW_nonneg t y z)
      _ = T.qW t y z := mul_one _
  have hcm : ∀ y, 0 ≤ T.condMass t y := fun y => by
    rw [← T.sum_qW (M := M)]; exact Finset.sum_nonneg fun z _ => T.qW_nonneg t y z
  have hbound : ∀ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs t R (c y i) z) -
        ∑ b, T.blkLaw t y b * T.blockG fs t R b z) * T.blockH fs t R z| ≤
      T.condMass t y / √(M : ℝ) + √(6 * ζ) * √(T.condMass t y) := by
    intro y
    obtain ⟨l, hl, hKl⟩ := hK y
    have h1 := replacement_error (T.qW t y) (T.qW_nonneg t y) (T.blkLaw t y)
      (T.blkLaw_nonneg t y) (T.sum_blkLaw t y) (T.blockG fs t R) (C := √(T.condMass t y))
      (Real.sqrt_nonneg _)
      (fun b => by rw [Real.sq_sqrt (hcm y)]; exact hsq y _ fun z => T.abs_touchedProd_le fs t _)
      (Kg y) hl (fun a b => hKl a b) (c y) (hc y) hM (T.blockH fs t R)
    refine h1.trans ?_
    have hh : √(∑ z, T.qW t y z * T.blockH fs t R z ^ 2) ≤ √(T.condMass t y) :=
      Real.sqrt_le_sqrt (hsq y _ fun z => T.abs_restProd_le fs t _)
    have hpos : 0 ≤ √(T.condMass t y) / √(M : ℝ) + √(6 * ζ) := by positivity
    calc (√(T.condMass t y) / √(M : ℝ) + √(6 * ζ)) * √(∑ z, T.qW t y z * T.blockH fs t R z ^ 2)
        ≤ (√(T.condMass t y) / √(M : ℝ) + √(6 * ζ)) * √(T.condMass t y) :=
          mul_le_mul_of_nonneg_left hh hpos
      _ = T.condMass t y / √(M : ℝ) + √(6 * ζ) * √(T.condMass t y) := by
          have := Real.mul_self_sqrt (hcm y)
          rw [add_mul, div_mul_eq_mul_div, this]
  have hcs : ∑ y, √(T.condMass t y) ≤ √((Fintype.card σ : ℝ) + 1) := by
    have := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Option σ)) (f := fun _ => (1 : ℝ))
      (g := fun y => T.condMass t y) (fun _ => zero_le_one) hcm
    simp only [Real.sqrt_one, one_mul, T.sum_condMass, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    exact this
  calc _ ≤ ∑ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs t R (c y i) z) -
          ∑ b, T.blkLaw t y b * T.blockG fs t R b z) * T.blockH fs t R z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (T.condMass t y / √(M : ℝ) + √(6 * ζ) * √(T.condMass t y)) :=
        Finset.sum_le_sum fun y _ => hbound y
    _ = 1 / √(M : ℝ) + √(6 * ζ) * ∑ y, √(T.condMass t y) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, T.sum_condMass, ← Finset.mul_sum]
    _ ≤ 1 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1) := by
        gcongr

/-! ### Telescoping over the nodes -/

theorem hyb_N (R : Reps N σ M) (F : (Fin N → σ) → ℝ) : T.hyb N R F = T.integral F := by
  unfold hyb integral
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [T.decode_N, ← Finset.sum_mul, sum_uw, one_mul]

theorem hyb_zero (O : GramOracle N σ M) (F : (Fin N → σ) → ℝ) :
    T.hyb 0 (T.reps O) F = T.output O F := by
  unfold hyb output
  simp only [T.decode_zero (T.reps O) _ x0]
  rw [← Finset.sum_mul, T.sum_law, one_mul]

theorem gramTrue_congr {t : Fin N} {R R' : Reps N σ M} (hR : ∀ u : Fin N, t < u → R u = R' u)
    (G : (Fin N → σ) → ℝ) (y : Option σ) (b b' : Blk N σ M) :
    T.gramTrue t R G y b b' = T.gramTrue t R' G y b b' := by
  unfold gramTrue
  have hD : ∀ x ι, T.decode (t.val + 1) R x ι = T.decode (t.val + 1) R' x ι :=
    fun x ι => T.decode_congr_reps (fun u hu => hR u (by
      show t.val < u.val; omega)) x ι
  simp only [hD, T.blockAsg_congr_reps hR]

/-- One step of the procedure: processing node `t`. -/
theorem reps_step {K : ℕ} (fs : Fin K → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hO : T.OracleAccurate fs O ζ) (t : Fin N) :
    |T.hyb t.val (T.reps O) (prodFactors fs) - T.hyb (t.val + 1) (T.reps O) (prodFactors fs)| ≤
      1 / √(M : ℝ) + √(6 * ζ) := by
  have hRR : ∀ u : Fin N, t < u → restrictAbove t (T.reps O) u = T.reps O u :=
    fun u hu => restrictAbove_of_lt _ hu
  refine T.hyb_step fs t (T.reps O) (T.repsGreedy O t) ?_ (fun y => O t (restrictAbove t (T.reps O)) y)
    (fun y => greedySeq_isGreedy _ _) hζ ?_
  · intro y i
    rw [T.reps_eq, T.blockAsg_congr_reps hRR]
  · intro y
    obtain ⟨l, hl, hKl⟩ := hO t (restrictAbove t (T.reps O)) y
    refine ⟨l, hl, fun b b' => ?_⟩
    rw [← T.gramTrue_congr hRR]
    exact hKl b b'

/-- **The errors add over the original nodes.** If the Gram oracle is `ζ`-accurate, the output
of the upward sweep with `M` representatives per parent state satisfies
`|output − E[∏_k φ_k]| ≤ N (1/√M + √(6ζ))`. -/
theorem output_error {K : ℕ} (fs : Fin K → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hO : T.OracleAccurate fs O ζ) :
    |T.output O (prodFactors fs) - T.integralFactors fs| ≤
      N * (1 / √(M : ℝ) + √(6 * ζ)) := by
  set E := 1 / √(M : ℝ) + √(6 * ζ)
  have htel : ∀ k, k ≤ N →
      |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb k (T.reps O) (prodFactors fs)| ≤ k * E := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := T.reps_step fs O hζ hO ⟨k, by omega⟩
      simp only at h2
      calc |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb (k + 1) (T.reps O) (prodFactors fs)|
          ≤ |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb k (T.reps O) (prodFactors fs)| +
            |T.hyb k (T.reps O) (prodFactors fs) - T.hyb (k + 1) (T.reps O) (prodFactors fs)| :=
            abs_sub_le _ _ _
        _ ≤ k * E + E := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * E := by push_cast; ring
  have := htel N le_rfl
  rwa [T.hyb_zero, T.hyb_N] at this

/-- Absolute accuracy of a Gram oracle for the unnormalized Gram matrix (no conditioning on
the parent state): what an additive-error integration procedure applied to the Gram integrals
provides. -/
def OracleAccurateAbs {K : ℕ} (fs : Fin K → Factor N σ) (O : GramOracle N σ M) (ζ : ℝ) : Prop :=
  ∀ t R y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
    |l * O t R y b b' - T.gramTrue t R (T.touchedProd fs t) y b b'| ≤ ζ

/-- **The errors add over the nodes, absolute Gram accuracy.**
`|output − E[∏_k φ_k]| ≤ N (1/√M + √(6ζ) √(|σ| + 1))`. -/
theorem output_error_abs {K : ℕ} (fs : Fin K → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ}
    (hO : T.OracleAccurateAbs fs O ζ) :
    |T.output O (prodFactors fs) - T.integralFactors fs| ≤
      N * (1 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1)) := by
  set E := 1 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1)
  have hstep : ∀ t : Fin N, |T.hyb t.val (T.reps O) (prodFactors fs) -
      T.hyb (t.val + 1) (T.reps O) (prodFactors fs)| ≤ E := by
    intro t
    have hRR : ∀ u : Fin N, t < u → restrictAbove t (T.reps O) u = T.reps O u :=
      fun u hu => restrictAbove_of_lt _ hu
    refine T.hyb_step_abs fs t (T.reps O) (T.repsGreedy O t) ?_
      (fun y => O t (restrictAbove t (T.reps O)) y) (fun y => greedySeq_isGreedy _ _) ?_
    · intro y i
      rw [T.reps_eq, T.blockAsg_congr_reps hRR]
    · intro y
      obtain ⟨l, hl, hKl⟩ := hO t (restrictAbove t (T.reps O)) y
      refine ⟨l, hl, fun b b' => ?_⟩
      rw [← T.gramTrue_congr hRR]
      exact hKl b b'
  have htel : ∀ k, k ≤ N →
      |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb k (T.reps O) (prodFactors fs)| ≤ k * E := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep ⟨k, by omega⟩
      simp only at h2
      calc |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb (k + 1) (T.reps O) (prodFactors fs)|
          ≤ |T.hyb 0 (T.reps O) (prodFactors fs) - T.hyb k (T.reps O) (prodFactors fs)| +
            |T.hyb k (T.reps O) (prodFactors fs) - T.hyb (k + 1) (T.reps O) (prodFactors fs)| :=
            abs_sub_le _ _ _
        _ ≤ k * E + E := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * E := by push_cast; ring
  have := htel N le_rfl
  rwa [T.hyb_zero, T.hyb_N] at this

end MarkovForest

end CriticalCounting.Integration.Tapes
