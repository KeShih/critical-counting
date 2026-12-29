import CriticalCounting.Integration.Tapes.Procedure

/-!
# The binary Markov integral needs only unary Gram messages

Target (d) for the paragraph "Fixed-arity Markov integral" of Appendix A of *Critical Ising and
Hard-Core Counting: compact self-contained proof*:

> The Gram entry `E[g_c g_c' | y]` is a Markov integral of arity at most `r − 1`: each touched
> factor loses at least one position, and already processed siblings retain their current
> transition laws. … In particular a binary integral needs just the unary Gram messages.

## Content

* `hyb_unary`: **hybrid message passing** (generalizes target (b), `integral_unary`). Against the hybrid law at stage `Tc` (nodes `≥ Tc`
  replaced by their representative lists), a unary product is computed by upward messages over
  the unprocessed nodes, each processed top `u` sending the leaf message
  `leafMsg R f u y = M⁻¹ ∑_i ∏_{w in subtree(u)} f_w(R u y i w)` (the average over its
  representatives).
* `PairFactor`: a factor of arity `≤ 2`, `x ↦ φ(x_a, x_b)` with `|φ| ≤ 1`
  (`PairFactor.toFactor`, `PairFactor.arity_le`; `Factor.exists_pairFactor`: if `N > 0`, every
  factor of arity `≤ 2` agrees pointwise with one of this form).
* `touchedProd_pair`: with the block assignment inserted, the product of the pair factors
  touching the block of `t` is a **unary** product `∏_w ublk w (a w)` of the outside
  configuration `a` (each touched pair factor loses a position).
* `binOracle`: the Gram oracle of the binary case, defined by hybrid message passing at stage
  `t + 1` (with the indicator of the parent state `y` as a unary factor).
  `binOracle_eq_gramTrue`: it computes the exact Gram matrix, so it is `0`-accurate.
* `binaryOutput`: **the deterministic procedure for binary integrals** (upward sweep, greedy
  representatives, Gram entries by unary messages), and `binaryOutput_error`:
  `|binaryOutput − E[∏_k φ_k(x_{a_k}, x_{b_k})]| ≤ N / √M`.

## Deviations from the paper

* Explicit bound `N/√M` (the per-node bound `1/√M` of `Procedure.lean` with `ζ = 0`).
* Exact real arithmetic; no rounding and no cost model (the paper's "rational conditioning" and
  bit-length bookkeeping are not formalized). The Gram matrix is the unnormalized one
  (`E[g_c g_c' ; parent state = y]`), which avoids division by the probability of `y`; the greedy
  rule is invariant under this rescaling (`isGreedy_smul`).
* No splitting into binary branching (see `Procedure.lean`).
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

/-! ### Sums of products over index vectors -/

theorem sum_uw_prod {N M : ℕ} [NeZero M] (S : Finset (Fin N)) (L : Fin N → Fin M → ℝ) :
    ∑ ι : Fin N → Fin M, MarkovForest.uw N M * ∏ u ∈ S, L u (ι u) =
      ∏ u ∈ S, ((M : ℝ)⁻¹ * ∑ i, L u i) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have huw : MarkovForest.uw N M = ∏ _u : Fin N, (M : ℝ)⁻¹ := by
    rw [MarkovForest.uw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have h1 : ∀ ι : Fin N → Fin M, MarkovForest.uw N M * ∏ u ∈ S, L u (ι u) =
      ∏ u, ((M : ℝ)⁻¹ * (if u ∈ S then L u (ι u) else 1)) := by
    intro ι
    rw [Finset.prod_mul_distrib, ← huw, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h1]
  have h2 : ∏ u ∈ S, ((M : ℝ)⁻¹ * ∑ i, L u i) =
      ∏ u, (if u ∈ S then (M : ℝ)⁻¹ * ∑ i, L u i else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← Fintype.prod_sum (fun u i => (M : ℝ)⁻¹ * (if u ∈ S then L u i else 1)), h2]
  refine Finset.prod_congr rfl fun u _ => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · simp [hM0]

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] (T : MarkovForest N σ)
  {M : ℕ} [NeZero M]

/-! ### Hybrid message passing -/

/-- The leaf message of a processed top `u`: the average over its representatives of the
unary product on its subtree. -/
noncomputable def leafMsg (R : Reps N σ M) (f : Fin N → σ → ℝ) (u : Fin N) (y : Option σ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ∏ w ∈ univ.filter (fun w => T.anc u w = true), f w (R u y i w)

theorem fiber_top {Tc : ℕ} {u : Fin N} (hu : u ∈ T.front Tc) :
    univ.filter (fun w : Fin N => ¬ w.val < Tc ∧ T.top Tc w = u) =
      univ.filter (fun w : Fin N => T.anc u w = true) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]; exact T.anc_top (not_lt.1 h1)
  · intro h
    have hu1 := (T.mem_front.1 hu).1
    have := T.anc_le w h
    exact ⟨by omega, T.top_unique hu w h⟩

/-- **Hybrid message passing.** The hybrid integral at stage `Tc` of a unary product equals the
message-passing value over the nodes `< Tc` with the leaf messages of the processed tops. -/
theorem hyb_unary (Tc : ℕ) (hTc : Tc ≤ N) (R : Reps N σ M) (f : Fin N → σ → ℝ) :
    T.hyb Tc R (fun z => ∏ w, f w (z w)) = T.mpValue f Tc (T.leafMsg R f) := by
  rw [← T.integral_unary_boundary f Tc hTc (T.leafMsg R f)]
  unfold hyb integral
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have h1 : ∀ ι : Fin N → Fin M, ∏ w, f w (T.decode Tc R x ι w) =
      (∏ w ∈ univ.filter (fun w : Fin N => w.val < Tc), f w (x w)) *
        ∏ u ∈ T.front Tc, ∏ w ∈ univ.filter (fun w => T.anc u w = true),
          f w (R u (T.pst u x) (ι u) w) := by
    intro ι
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun w : Fin N => w.val < Tc)]
    congr 1
    · refine Finset.prod_congr rfl fun w hw => ?_
      simp [decode, (Finset.mem_filter.1 hw).2]
    · rw [← Finset.prod_fiberwise_of_maps_to (g := T.top Tc) (t := T.front Tc)
        (fun w hw => T.top_mem_front (not_lt.1 (Finset.mem_filter.1 hw).2))]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [Finset.filter_filter, T.fiber_top hu]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw' := (Finset.mem_filter.1 hw).2
      have hle := T.anc_le w hw'
      have hu1 := (T.mem_front.1 hu).1
      have hnot : ¬ w.val < Tc := by omega
      simp only [decode, hnot, if_false, T.top_unique hu w hw']
  simp only [h1, mul_left_comm (uw N M), ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  exact sum_uw_prod (T.front Tc) (fun u i =>
    ∏ w ∈ univ.filter (fun w => T.anc u w = true), f w (R u (T.pst u x) i w))

end MarkovForest

/-! ### Pair factors -/

/-- A factor of arity at most two: `x ↦ φ(x_a, x_b)` (unary if `a = b` or `φ` ignores an
argument). -/
structure PairFactor (N : ℕ) (σ : Type*) where
  a : Fin N
  b : Fin N
  φ : σ → σ → ℝ
  abs_le : ∀ s s', |φ s s'| ≤ 1

/-- A pair factor as a `Factor` reading `{a, b}`. -/
def PairFactor.toFactor {N : ℕ} {σ : Type*} (f : PairFactor N σ) : Factor N σ where
  supp := {f.a, f.b}
  φ x := f.φ (x f.a) (x f.b)
  dependsOn := by
    intro x y h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    show f.φ (x f.a) (x f.b) = f.φ (y f.a) (y f.b)
    rw [h f.a (Or.inl rfl), h f.b (Or.inr rfl)]
  abs_le x := f.abs_le _ _

theorem PairFactor.arity_le {N : ℕ} {σ : Type*} (f : PairFactor N σ) : f.toFactor.arity ≤ 2 :=
  Finset.card_le_two

/-- Every factor of arity at most two is (pointwise) a pair factor. -/
theorem Factor.exists_pairFactor {N : ℕ} {σ : Type*} [Nonempty σ] (f : Factor N σ)
    (hf : f.arity ≤ 2) (hN : 0 < N) :
    ∃ g : PairFactor N σ, ∀ x, g.toFactor.φ x = f.φ x := by
  have hab : ∃ a b : Fin N, f.supp ⊆ {a, b} := by
    have hc : f.supp.card = 0 ∨ f.supp.card = 1 ∨ f.supp.card = 2 := by
      unfold Factor.arity at hf; omega
    rcases hc with h | h | h
    · rw [Finset.card_eq_zero] at h
      exact ⟨⟨0, hN⟩, ⟨0, hN⟩, by simp [h]⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, by simp [ha]⟩
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, by simp [hab]⟩
  obtain ⟨a, b, hsub⟩ := hab
  refine ⟨⟨a, b, fun s s' => f.φ (fun i => if i = a then s else s'), fun s s' => f.abs_le _⟩,
    fun x => ?_⟩
  show f.φ (fun i => if i = a then x a else x b) = f.φ x
  apply f.dependsOn
  intro i hi
  have := hsub hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  by_cases hia : i = a
  · simp [hia]
  · have hib : i = b := this.resolve_left hia
    subst hib
    simp [hia]

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] (T : MarkovForest N σ)
  {M : ℕ} [NeZero M]

/-- The value at a node `i` of the subtree of `t` of the block assignment `bb`. -/
def blk (t : Fin N) (R : Reps N σ M) (bb : Blk N σ M) (i : Fin N) : σ :=
  if i = t then bb.1 else R (T.top (t.val + 1) i) (some bb.1) (bb.2 (T.top (t.val + 1) i)) i

/-- The outside endpoint to which a touched pair factor is attached. -/
def pend (t : Fin N) (f : PairFactor N σ) : Fin N := if T.anc t f.a = true then f.b else f.a

/-- A touched pair factor as a unary function of its outside endpoint. -/
def pψ (t : Fin N) (R : Reps N σ M) (bb : Blk N σ M) (f : PairFactor N σ) (s : σ) : ℝ :=
  if T.anc t f.a = true then
    f.φ (T.blk t R bb f.a) (if T.anc t f.b = true then T.blk t R bb f.b else s)
  else f.φ s (T.blk t R bb f.b)

/-- Whether a pair factor touches the subtree of `t`. -/
def ptouched (t : Fin N) (f : PairFactor N σ) : Bool := T.anc t f.a || T.anc t f.b

/-- The unary block function at node `w`: the product of the touched pair factors attached
to `w`. -/
def ublk {K : ℕ} (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M) (bb : Blk N σ M)
    (w : Fin N) (s : σ) : ℝ :=
  ∏ k ∈ univ.filter (fun k => T.ptouched t (fs k) = true ∧ T.pend t (fs k) = w),
    T.pψ t R bb (fs k) s

theorem touched_toFactor_iff (t : Fin N) (f : PairFactor N σ) :
    T.touched t f.toFactor ↔ T.ptouched t f = true := by
  simp [touched, ptouched, PairFactor.toFactor]

theorem blockAsg_eq_blk {t i : Fin N} (R : Reps N σ M) (a : Fin N → σ) (bb : Blk N σ M)
    (h : T.anc t i = true) : T.blockAsg t R a bb i = T.blk t R bb i := by
  rw [T.blockAsg_of_anc R a bb h]; rfl

/-- **Each touched pair factor loses a position.** With the block assignment inserted, the
product of the touched pair factors is a unary product of the outside configuration. -/
theorem touchedProd_pair {K : ℕ} (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M)
    (a : Fin N → σ) (bb : Blk N σ M) :
    T.touchedProd (fun k => (fs k).toFactor) t (T.blockAsg t R a bb) =
      ∏ w, T.ublk fs t R bb w (a w) := by
  unfold touchedProd ublk
  have hfilt : univ.filter (fun k => T.touched t (fs k).toFactor) =
      univ.filter (fun k => T.ptouched t (fs k) = true) := by
    ext k; simp [T.touched_toFactor_iff]
  rw [hfilt]
  have hpt : ∀ k ∈ univ.filter (fun k => T.ptouched t (fs k) = true),
      (fs k).toFactor.φ (T.blockAsg t R a bb) = T.pψ t R bb (fs k) (a (T.pend t (fs k))) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    simp only [PairFactor.toFactor, pψ, pend]
    cases ha : T.anc t (fs k).a
    · have hb : T.anc t (fs k).b = true := by simpa [ptouched, ha] using hk'
      simp only [Bool.false_eq_true, if_false]
      rw [T.blockAsg_of_not_anc R a bb ha, T.blockAsg_eq_blk R a bb hb]
    · simp only [if_true]
      rw [T.blockAsg_eq_blk R a bb ha]
      cases hb : T.anc t (fs k).b
      · rw [T.blockAsg_of_not_anc R a bb hb]; simp
      · rw [T.blockAsg_eq_blk R a bb hb]; simp
  rw [Finset.prod_congr rfl hpt, ← Finset.prod_fiberwise
    (univ.filter (fun k => T.ptouched t (fs k) = true)) (fun k => T.pend t (fs k))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.filter_filter]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2.2]

/-! ### The Gram oracle of the binary case -/

/-- The indicator that the parent state of `t` is `y`, as a unary function at the parent of `t`
(at `t` itself, as a constant, if `t` is a root). -/
def indFn (t : Fin N) (y : Option σ) (w : Fin N) (s : σ) : ℝ :=
  match T.par t with
  | some p => if w = p then (if some s = y then 1 else 0) else 1
  | none => if w = t then (if (none : Option σ) = y then 1 else 0) else 1

theorem prod_indFn (t : Fin N) (y : Option σ) (R : Reps N σ M) (x : Fin N → σ)
    (ι : Fin N → Fin M) :
    ∏ w, T.indFn t y w (T.decode (t.val + 1) R x ι w) = if T.pst t x = y then 1 else 0 := by
  cases hp : T.par t with
  | none =>
    simp only [indFn, hp]
    rw [Finset.prod_ite_eq' univ t]
    simp [pst, hp]
  | some p =>
    simp only [indFn, hp]
    rw [Finset.prod_ite_eq' univ p]
    have hpt : p.val < t.val + 1 := Nat.lt_succ_of_lt (T.par_val_lt hp)
    simp [pst, hp, decode, hpt]

/-- The unary functions whose hybrid integral is the Gram entry `(bb, bb')` at node `t`. -/
def binGf {K : ℕ} (fs : Fin K → PairFactor N σ) (t : Fin N) (R : Reps N σ M) (y : Option σ)
    (bb bb' : Blk N σ M) (w : Fin N) (s : σ) : ℝ :=
  T.ublk fs t R bb w s * T.ublk fs t R bb' w s * T.indFn t y w s

/-- **The binary Gram oracle: unary messages.** The Gram entry is computed by hybrid message
passing over the unprocessed nodes `≤ t`, with leaf messages from the representatives of the
processed tops. -/
noncomputable def binOracle {K : ℕ} (fs : Fin K → PairFactor N σ) : GramOracle N σ M :=
  fun t R y bb bb' =>
    T.mpValue (T.binGf fs t R y bb bb') (t.val + 1) (T.leafMsg R (T.binGf fs t R y bb bb'))

/-- The unary-message oracle computes the exact Gram matrix. -/
theorem binOracle_eq_gramTrue {K : ℕ} (fs : Fin K → PairFactor N σ) (t : Fin N)
    (R : Reps N σ M) (y : Option σ) (bb bb' : Blk N σ M) :
    T.binOracle fs t R y bb bb' =
      T.gramTrue t R (T.touchedProd (fun k => (fs k).toFactor) t) y bb bb' := by
  unfold binOracle
  rw [← T.hyb_unary (t.val + 1) t.isLt R]
  unfold hyb gramTrue
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [binGf, Finset.prod_mul_distrib, T.prod_indFn, T.touchedProd_pair, qW]
  split_ifs <;> ring

/-- The unary-message oracle is `0`-accurate. -/
theorem binOracle_accurate {K : ℕ} (fs : Fin K → PairFactor N σ) :
    T.OracleAccurate (fun k => (fs k).toFactor) (T.binOracle (M := M) fs) 0 := by
  intro t R y
  refine ⟨1, zero_le_one, fun b b' => ?_⟩
  rw [one_mul, T.binOracle_eq_gramTrue, sub_self, abs_zero, zero_mul]

/-- **The deterministic procedure for binary Markov integrals**: the upward sweep with `M`
greedy representatives per parent state, whose Gram entries are computed by unary messages. -/
noncomputable def binaryOutput {K : ℕ} (fs : Fin K → PairFactor N σ) : ℝ :=
  T.output (T.binOracle (M := M) fs) (prodFactors (fun k => (fs k).toFactor))

/-- **(d) Error bound for binary Markov integrals.** For pair factors with `|φ_k| ≤ 1`,
`|binaryOutput − E[∏_k φ_k(x_{a_k}, x_{b_k})]| ≤ N / √M`: the error is at most `1/√M` per
original node. -/
theorem binaryOutput_error {K : ℕ} (fs : Fin K → PairFactor N σ) :
    |T.binaryOutput (M := M) fs - T.integralFactors (fun k => (fs k).toFactor)| ≤
      N / √(M : ℝ) := by
  have h := T.output_error (fun k => (fs k).toFactor) (T.binOracle (M := M) fs) le_rfl
    (T.binOracle_accurate fs)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  rw [binaryOutput]
  calc _ ≤ (N : ℝ) * (1 / √(M : ℝ)) := h
    _ = N / √(M : ℝ) := by ring

end MarkovForest

end CriticalCounting.Integration.Tapes
