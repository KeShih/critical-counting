import CriticalCounting.Integration.Tapes.Binary

/-!
# Child-index support for the binary integral

The proof-only law in Procedure uses one index for each node. This file
restricts each comparison and the final output to exactly the coordinates
they read. The weak greedy rule, not a particular choice among ties, is the
invariant. All pair factors may be distinct.

The table-size bounds below count candidate indices, not machine steps.
The number of children and roots must really be bounded: pair arity alone
does not impose either bound.

Integration notes (review). Scope and relation to Binary.lean. The recursion mkReps with greedyRule is a separate instance of the Appendix A upward sweep for pair-factor (arity ≤ 2) integrals. It uses the same real Gram matrix (binOracle, equal to gramTrue) and the same block law, restricted to the candidates (node state, one representative index per child), with weight κ_t(y,s)·M^{-#children}. Its error bound N/√M (compact_error) is proved directly via hyb_step. It is not shown to equal MarkovForest.binaryOutput. The two procedures may break greedy ties differently, and lift_greedy only shows that the compact choices form some admissible greedy sequence for the original block law. Block sizes are |σ|·M^{#children} (block_card) and the output averages over M^{#roots} (slots_card). The paper's |σ|M² needs the deterministic copy-splitting to branching ≤ 2 and a single root, which is not formalized here: block_card_le gives |σ|M^k only under a caller-supplied bound (children t).card ≤ k. Nothing here touches the arity induction (TapesGeneral/Induction), the two-objective/normalized tapes (Tape 2/3), or the Ising spine route's path sweep, which also needs an exterior subprobability, masks, and positive-support candidates. No rational or integer arithmetic, bit-cost, or runtime statement is made. Rational or integer minimizers satisfy Valid only once a separate score bridge to these real scores is supplied.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-compact-support (sha256 dfa6afb7...); rechecked here.
-/

set_option linter.unusedSectionVars false
noncomputable section
open Finset

namespace CriticalCounting.Integration.Tapes.Compact

open MarkovForest

variable {N M : ℕ} [NeZero M]

abbrev Slots (S : Finset (Fin N)) (m : ℕ) := ↥S → Fin m

def keep (S : Finset (Fin N)) (i : Fin N → Fin M) : Slots S M := fun u => i u.val

def fill (S : Finset (Fin N)) (z : Slots S M) (u : Fin N) : Fin M :=
  if h : u ∈ S then z ⟨u,h⟩ else 0

lemma keep_fill (S : Finset (Fin N)) (z : Slots S M) : keep S (fill S z) = z := by
  funext u
  simp [keep, fill, u.property]

lemma slots_card (S : Finset (Fin N)) (m : ℕ) :
    Fintype.card (Slots S m) = m ^ S.card := by
  change Fintype.card (↥S → Fin m) = _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- The pushforward of the full uniform index vector is uniform on a subset,
including an empty subset. The proof sums products of indicators. -/
theorem restrict_mass (S : Finset (Fin N)) (z : Slots S M) :
    (∑ i : Fin N → Fin M, uw N M * (if keep S i = z then (1 : ℝ) else 0)) =
      uw S.card M := by
  let L : Fin N → Fin M → ℝ := fun u j => if j = fill S z u then 1 else 0
  have hprod (i : Fin N → Fin M) :
      (if keep S i = z then (1 : ℝ) else 0) = ∏ u ∈ S, L u (i u) := by
    split_ifs with hi
    · symm
      refine Finset.prod_eq_one fun u hu => ?_
      have hu' : i u = z ⟨u,hu⟩ := congrFun hi ⟨u,hu⟩
      simp [L, fill, hu, hu']
    · obtain ⟨u, hu⟩ := Function.ne_iff.mp hi
      have hu' : i u.val ≠ z u := hu
      symm
      exact Finset.prod_eq_zero u.property (by simp [L, fill, u.property, hu'])
  calc
    _ = ∑ i : Fin N → Fin M, uw N M * ∏ u ∈ S, L u (i u) :=
          sum_congr rfl fun i _ => congrArg (fun z' : ℝ => uw N M * z') (hprod i)
    _ = ∏ u ∈ S, ((M : ℝ)⁻¹ * ∑ j, L u j) := sum_uw_prod S L
    _ = uw S.card M := by simp [L, uw]

/-- No sum over non-read labels in the resulting expression. -/
theorem restrict_avg (S : Finset (Fin N)) (F : Slots S M → ℝ) :
    (∑ i : Fin N → Fin M, uw N M * F (keep S i)) =
      ∑ z : Slots S M, uw S.card M * F z := by
  calc
    _ = ∑ i : Fin N → Fin M, ∑ z : Slots S M,
        uw N M * (if keep S i = z then (1 : ℝ) else 0) * F z := by
          refine sum_congr rfl fun i _ => ?_
          simp [ite_mul, mul_ite]
    _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← sum_mul, restrict_mass]

variable {σ : Type*} [Fintype σ] (T : MarkovForest N σ)

abbrev Block (t : Fin N) (m : ℕ) := σ × Slots (T.children t) m

def project (t : Fin N) (b : Blk N σ M) : Block T t M :=
  (b.1, keep (T.children t) b.2)

def expand (t : Fin N) (z : Block T t M) : Blk N σ M :=
  (z.1, fill (T.children t) z.2)

lemma project_expand (t : Fin N) (z : Block T t M) :
    project T t (expand T t z) = z := by simp [project, expand, keep_fill]

lemma block_card (t : Fin N) (m : ℕ) :
    Fintype.card (Block T t m) = Fintype.card σ * m ^ (T.children t).card := by
  change Fintype.card (σ × Slots (T.children t) m) = _
  rw [Fintype.card_prod, slots_card]

theorem block_card_le (t : Fin N) {k : ℕ} (h : (T.children t).card ≤ k) :
    Fintype.card (Block T t M) ≤ Fintype.card σ * M ^ k := by
  rw [block_card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos M) h)

def weight (t : Fin N) (y : Option σ) (z : Block T t M) : ℝ :=
  T.κ t y z.1 * uw (T.children t).card M

/-- Child selection, not arbitrary selection within the subtree, suffices. -/
lemma block_fill (t : Fin N) (R : Reps N σ M) (x : Fin N → σ) (b : Blk N σ M) :
    T.blockAsg t R x (expand T t (project T t b)) = T.blockAsg t R x b := by
  funext w
  cases hw : T.anc t w
  · simp [blockAsg, hw]
  · by_cases h : w = t
    · subst w; simp [blockAsg, project, expand, T.anc_self]
    · have hm : T.top (t.val + 1) w ∈ T.children t :=
        T.mem_children.mpr (T.par_top_succ_of_anc hw h)
      simp [blockAsg, hw, h, project, expand, fill, hm, keep]

/-- Exact block-law pushforward, independent of the integrand. -/
lemma sum_block (t : Fin N) (y : Option σ) (F : Block T t M → ℝ) :
    (∑ b : Blk N σ M, T.blkLaw t y b * F (project T t b)) =
      ∑ z : Block T t M, weight T t y z * F z := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simpa only [blkLaw, weight, project, mul_assoc, Finset.mul_sum] using
    congrArg (fun a : ℝ => T.κ t y s * a) (restrict_avg (T.children t) (fun z => F (s,z)))

variable [DecidableEq σ] [Nonempty σ] {K : ℕ}

def gramTable (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M) (y : Option σ)
    (z z' : Block T t M) : ℝ := T.binOracle fs t R y (expand T t z) (expand T t z')

lemma gram_project (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M) (y : Option σ)
    (b b' : Blk N σ M) :
    gramTable T fs t R y (project T t b) (project T t b') = T.binOracle fs t R y b b' := by
  rw [gramTable, T.binOracle_eq_gramTrue, T.binOracle_eq_gramTrue]
  simp only [gramTrue, block_fill]

/-- Exact preservation of each candidate's real comparison score. -/
theorem score_project (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) (c : ℕ → Blk N σ M) (j : ℕ) (b : Blk N σ M) :
    approxPhi (T.binOracle fs t R y) (T.blkLaw t y) c j b =
      approxPhi (gramTable T fs t R y) (weight T t y)
        (fun i => project T t (c i)) j (project T t b) := by
  have hw := sum_block T t y (fun z => gramTable T fs t R y z (project T t b))
  simp only [gram_project] at hw
  simp only [approxPhi, gram_project, hw]

/-- A minimizer on the compressed law lifts to a valid original minimizer,
regardless of how ties are broken. -/
theorem lift_greedy (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M)
    (y : Option σ) (c : ℕ → Block T t M)
    (hc : IsGreedy (gramTable T fs t R y) (weight T t y) c) :
    IsGreedy (T.binOracle fs t R y) (T.blkLaw t y) (fun i => expand T t (c i)) := by
  intro j b
  rw [score_project, score_project]
  simp only [project_expand]
  exact hc j (project T t b)

/-- The final joint sum needs one representative index per root, not per node. -/
def rootAvg (R : Reps N σ M) (F : (Fin N → σ) → ℝ) : ℝ :=
  ∑ z : Slots (T.front 0) M, uw (T.front 0).card M *
    F (T.decode 0 R x0 (fill (T.front 0) z))

lemma decode_fill (R : Reps N σ M) (x : Fin N → σ) (i : Fin N → Fin M) :
    T.decode 0 R x (fill (T.front 0) (keep (T.front 0) i)) = T.decode 0 R x i := by
  funext w
  have hw : T.top 0 w ∈ T.front 0 := T.top_mem_front (Nat.zero_le w.val)
  simp [decode, fill, keep, hw]

theorem rootAvg_eq (R : Reps N σ M) (F : (Fin N → σ) → ℝ) :
    rootAvg T R F = T.hyb 0 R F := by
  have h := restrict_avg (T.front 0) (M := M)
    (fun z => F (T.decode 0 R x0 (fill (T.front 0) z)))
  simp only [decode_fill] at h
  unfold rootAvg hyb
  simp only [T.decode_zero R _ x0]
  rw [← Finset.sum_mul, T.sum_law, one_mul]
  exact h.symm

/-- Applies even to the precise tie-breaking used in the owner's original sweep. -/
theorem rootAvg_reps (O : GramOracle N σ M) (F : (Fin N → σ) → ℝ) :
    rootAvg T (T.reps O) F = T.output O F := by
  rw [rootAvg_eq, T.hyb_zero]

theorem root_card_le {k : ℕ} (h : (T.front 0).card ≤ k) :
    Fintype.card (Slots (T.front 0) M) ≤ M ^ k := by
  rw [slots_card]
  exact Nat.pow_le_pow_right (NeZero.pos M) h

/-- The compressed sweep invariant. Each row can use an arbitrary exact
minimizer, in particular a rational first-minimizer after relabeling. -/
def Sweep (fs : Fin K → PairFactor N σ) (R : Reps N σ M) : Prop :=
  ∀ t, ∃ c : Option σ → ℕ → Block T t M,
      (∀ y, IsGreedy (gramTable T fs t R y) (weight T t y) (c y)) ∧
      ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (expand T t (c y i.val))

lemma sweep_step (fs : Fin K → PairFactor N σ) (R : Reps N σ M)
    (hc : Sweep T fs R) (t : Fin N) :
    |T.hyb t.val R (prodFactors (fun k => (fs k).toFactor)) -
      T.hyb (t.val + 1) R (prodFactors (fun k => (fs k).toFactor))| ≤
        1 / Real.sqrt (M : ℝ) := by
  obtain ⟨c,hg,hr⟩ := hc t
  have h := T.hyb_step (fun k => (fs k).toFactor) t R
    (fun y j => expand T t (c y j)) hr (T.binOracle fs t R)
    (fun y => lift_greedy T fs t R y (c y) (hg y))
    (le_refl (0 : ℝ)) (T.binOracle_accurate fs t R)
  simpa only [mul_zero, Real.sqrt_zero, add_zero] using h

/-- No equality of independently chosen greedy sequences is assumed.
The compressed sweep on the child and root alphabets has the same error bound. -/
theorem sweep_error (fs : Fin K → PairFactor N σ) (R : Reps N σ M)
    (hc : Sweep T fs R) :
    |rootAvg T R (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (M : ℝ) := by
  let F := prodFactors (fun k => (fs k).toFactor)
  have ht (k : ℕ) (hk : k ≤ N) :
      |T.hyb 0 R F - T.hyb k R F| ≤ (k : ℝ) / Real.sqrt (M : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : |T.hyb k R F - T.hyb (k + 1) R F| ≤ 1 / Real.sqrt (M : ℝ) :=
        sweep_step T fs R hc ⟨k,hk⟩
      refine (abs_sub_le _ (T.hyb k R F) _).trans ((add_le_add (ih (by omega)) hs).trans_eq ?_)
      rw [Nat.cast_succ, add_div]
  rw [rootAvg_eq]
  have h := ht N le_rfl
  rw [T.hyb_N] at h
  exact h

/-- Each rule is called with the table of already processed nodes. -/
abbrev Rule (m : ℕ) := ∀ t : Fin N, Reps N σ m → Option σ → ℕ → Block T t m

def Valid (fs : Fin K → PairFactor N σ) (pick : Rule T M) : Prop :=
  ∀ t R y, IsGreedy (gramTable T fs t R y) (weight T t y) (pick t R y)

/-- Bottom-up recursion with only child indices as candidate labels. -/
def mkReps (pick : Rule T M) (t : Fin N) : Option σ → Fin M → (Fin N → σ) :=
  fun y i => T.blockAsg t (fun u => if _h : t < u then mkReps pick u else fun _ _ => x0) x0
    (expand T t (pick t (fun u => if _h : t < u then mkReps pick u else fun _ _ => x0) y i.val))
termination_by N - t.val
decreasing_by all_goals (have := u.isLt; have : t.val < u.val := _h; omega)

lemma mkReps_eq (pick : Rule T M) (t : Fin N) (y : Option σ) (i : Fin M) :
    mkReps T pick t y i = T.blockAsg t (restrictAbove t (mkReps T pick)) x0
      (expand T t (pick t (restrictAbove t (mkReps T pick)) y i.val)) := by
  rw [mkReps]
  simp only [dite_eq_ite]
  rfl

theorem mkReps_sweep (fs : Fin K → PairFactor N σ) (pick : Rule T M)
    (hp : Valid T fs pick) : Sweep T fs (mkReps T pick) := by
  intro t
  let R := mkReps T pick
  have ha : ∀ u : Fin N, t < u → restrictAbove t R u = R u :=
    fun u hu => restrictAbove_of_lt _ hu
  refine ⟨pick t (restrictAbove t R), ?_, ?_⟩
  · intro y
    have he : gramTable T fs t (restrictAbove t R) y = gramTable T fs t R y := by
      funext b b'
      simp only [gramTable, T.binOracle_eq_gramTrue, T.gramTrue_congr ha]
    have h := hp t (restrictAbove t R) y
    rw [he] at h
    exact h
  · intro y i
    rw [mkReps_eq, T.blockAsg_congr_reps ha]

/-- An explicit non-vacuity witness. A different tie-breaking rule is
equally admissible under the local Valid condition. -/
def greedyRule (fs : Fin K → PairFactor N σ) (m : ℕ) [NeZero m] : Rule T m :=
  fun t R y => greedySeq (gramTable T fs t R y) (weight T t y)

theorem compact_error (fs : Fin K → PairFactor N σ) (m : ℕ) [NeZero m] :
    |rootAvg T (mkReps T (greedyRule T fs m)) (prodFactors (fun k => (fs k).toFactor)) -
      T.integralFactors (fun k => (fs k).toFactor)| ≤ (N : ℝ) / Real.sqrt (m : ℝ) :=
  sweep_error T fs _ (mkReps_sweep T fs _ (fun _ _ _ => greedySeq_isGreedy _ _))


end CriticalCounting.Integration.Tapes.Compact
end
