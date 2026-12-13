import CriticalCounting.Integration.Tapes.MarkovTree

/-!
# Unary products by upward message passing (Appendix A, "Fixed-arity Markov integral")

Target (b) for the paragraph "Fixed-arity Markov integral" of Appendix A of *Critical Ising and
Hard-Core Counting: compact self-contained proof*:

> Proceed by induction on the arity `r`, with arity zero trivial (unary products can also be
> evaluated by ordinary upward messages).

## The recursion

For unary functions `f v : σ → ℝ`, the upward messages are
`m_v(s) = f_v(s) ∏_{u child of v} out_u(s)`, `out_u(y) = ∑_r κ_u(y, r) m_u(r)`,
and `E[∏_v f_v(x_v)] = ∏_{roots r} out_r(none)` (`integral_unary`).

We prove a slightly more general statement that is reused for the binary Markov integral:
messages are computed only for the nodes `< Tc`, while every node `u ≥ Tc` whose parent is
`< Tc` (or which is a root) sends a prescribed boundary message `bd u` (`front Tc` is the set of
these nodes). Then (`integral_unary_boundary`)
`E[∏_{w < Tc} f_w(x_w) · ∏_{u ∈ front Tc} bd_u(pst u x)] = ∏_{roots r} out_r(none)`.
The proof sums out the nodes `Tc - 1, …, 0` one at a time with `MarkovForest.integral_cond`.

## Deviations from the paper

None in substance: the paper's "ordinary upward messages" are made explicit. Messages are real
numbers (exact arithmetic); no cost model.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] (T : MarkovForest N σ)

/-- The children of `v`. -/
def children (v : Fin N) : Finset (Fin N) := univ.filter (fun u => T.par u = some v)

/-- `pidx u = p + 1` if `par u = some p`, and `0` at a root. -/
def pidx (u : Fin N) : ℕ :=
  match T.par u with
  | none => 0
  | some p => p.val + 1

/-- The nodes `u ≥ t` whose parent is `< t` (or which are roots). -/
def front (t : ℕ) : Finset (Fin N) := univ.filter (fun u => t ≤ u.val ∧ T.pidx u ≤ t)

theorem mem_children {v u : Fin N} : u ∈ T.children v ↔ T.par u = some v := by
  simp [children]

theorem lt_of_mem_children {v u : Fin N} (h : u ∈ T.children v) : v.val < u.val :=
  T.par_lt u v ((T.mem_children).1 h)

/-- Upward message of node `v` at state `s` (cutoff `Tc`, boundary messages `bd`). -/
def nodeMsg (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (v : Fin N) (s : σ) : ℝ :=
  f v s * ∏ u ∈ (T.children v).attach,
    (if u.1.val < Tc then ∑ r, T.κ u.1 (some s) r * nodeMsg f Tc bd u.1 r else bd u.1 (some s))
termination_by N - v.val
decreasing_by
  have h1 := T.lt_of_mem_children u.2
  have := u.1.isLt
  omega

/-- The message sent by `u` to its parent in state `y` (or, at a root, `y = none`). -/
def outMsg (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (u : Fin N)
    (y : Option σ) : ℝ :=
  if u.val < Tc then ∑ r, T.κ u y r * T.nodeMsg f Tc bd u r else bd u y

theorem nodeMsg_eq (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (v : Fin N)
    (s : σ) :
    T.nodeMsg f Tc bd v s = f v s * ∏ u ∈ T.children v, T.outMsg f Tc bd u (some s) := by
  rw [nodeMsg]
  congr 1
  exact Finset.prod_attach (T.children v) (fun u => T.outMsg f Tc bd u (some s))

/-- The value returned by message passing: the product of the root messages. -/
def mpValue (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) : ℝ :=
  ∏ u ∈ univ.filter (fun u : Fin N => T.par u = none), T.outMsg f Tc bd u none

/-- Plain message passing (no boundary): all nodes are processed. -/
def messages (f : Fin N → σ → ℝ) : ℝ := T.mpValue f N (fun _ _ => 0)

/-- The intermediate integrand after summing out the nodes `≥ t`. -/
def stageFn (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (t : ℕ)
    (x : Fin N → σ) : ℝ :=
  (∏ w ∈ univ.filter (fun w : Fin N => w.val < t), f w (x w)) *
    ∏ u ∈ T.front t, T.outMsg f Tc bd u (T.pst u x)

/-! ### Combinatorics of `pidx` and `front` -/

theorem pidx_le (u : Fin N) : T.pidx u ≤ u.val := by
  unfold pidx
  cases h : T.par u with
  | none => simp
  | some p => exact Nat.succ_le_of_lt (T.par_val_lt h)

theorem pidx_eq_zero_iff (u : Fin N) : T.pidx u = 0 ↔ T.par u = none := by
  unfold pidx
  cases T.par u <;> simp

theorem pidx_eq_succ_iff (u t : Fin N) : T.pidx u = t.val + 1 ↔ T.par u = some t := by
  unfold pidx
  cases T.par u with
  | none => simp
  | some p =>
    simp only [Nat.add_right_cancel_iff, Option.some.injEq]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩

theorem filter_lt_succ (t : Fin N) :
    univ.filter (fun v : Fin N => v.val < t.val + 1) =
      insert t (univ.filter (fun v : Fin N => v.val < t.val)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (h | h)
    · subst h; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt h

/-- The nodes `> t` whose parent is `< t` (or roots). -/
def front' (t : Fin N) : Finset (Fin N) :=
  univ.filter (fun u => t.val + 1 ≤ u.val ∧ T.pidx u ≤ t.val)

theorem front_eq_insert (t : Fin N) : T.front t.val = insert t (T.front' t) := by
  ext u
  simp only [front, front', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hu : u = t
    · exact Or.inl hu
    · exact Or.inr ⟨by have : u.val ≠ t.val := fun e => hu (Fin.ext e); omega, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · subst h; exact ⟨le_refl _, T.pidx_le u⟩
    · exact ⟨by omega, h2⟩

theorem not_mem_front' (t : Fin N) : t ∉ T.front' t := by
  simp [front']

theorem front_succ (t : Fin N) : T.front (t.val + 1) = T.front' t ∪ T.children t := by
  ext u
  simp only [front, front', children, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge (T.pidx u) (t.val + 1) with h | h
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ((T.pidx_eq_succ_iff u t).1 (by omega))
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨h1, by omega⟩
    · have := (T.pidx_eq_succ_iff u t).2 h
      have := T.pidx_le u
      exact ⟨by omega, by omega⟩

theorem disjoint_front'_children (t : Fin N) : Disjoint (T.front' t) (T.children t) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  simp only [front', Finset.mem_filter, Finset.mem_univ, true_and] at h1
  have := (T.pidx_eq_succ_iff u t).2 ((T.mem_children).1 h2)
  omega

theorem front_zero : T.front 0 = univ.filter (fun u : Fin N => T.par u = none) := by
  ext u
  simp only [front, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Nat.le_zero,
    T.pidx_eq_zero_iff]

theorem front_N : T.front N = ∅ := by
  ext u
  simp only [front, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro h
  exact absurd u.isLt (not_lt.2 h)

/-! ### The stage recursion -/

theorem stageFn_dependsOn (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (t : Fin N) :
    DependsOn (T.stageFn f Tc bd (t.val + 1)) {i : Fin N | i.val ≤ t.val} := by
  intro x x' h
  unfold stageFn
  congr 1
  · refine Finset.prod_congr rfl fun w hw => ?_
    rw [h w (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hw).2)]
  · refine Finset.prod_congr rfl fun u hu => ?_
    have hu' := (Finset.mem_filter.1 hu).2.2
    rw [T.pst_congr (x := x) (x' := x') fun p hp => h p ?_]
    have := (T.pidx_eq_succ_iff u p).2 hp
    show p.val ≤ t.val
    omega

theorem sum_stageFn_succ (f : Fin N → σ → ℝ) (Tc : ℕ) (bd : Fin N → Option σ → ℝ) (t : Fin N)
    (ht : t.val < Tc) (x : Fin N → σ) :
    ∑ s, T.κ t (T.pst t x) s * T.stageFn f Tc bd (t.val + 1) (update x t s) =
      T.stageFn f Tc bd t.val x := by
  have hstage : ∀ s, T.stageFn f Tc bd (t.val + 1) (update x t s) =
      (∏ w ∈ univ.filter (fun w : Fin N => w.val < t.val), f w (x w)) *
        (∏ u ∈ T.front' t, T.outMsg f Tc bd u (T.pst u x)) * T.nodeMsg f Tc bd t s := by
    intro s
    unfold stageFn
    rw [filter_lt_succ, Finset.prod_insert (by simp), T.front_succ,
      Finset.prod_union (T.disjoint_front'_children t), T.nodeMsg_eq]
    have hA : ∏ w ∈ univ.filter (fun w : Fin N => w.val < t.val), f w (update x t s w) =
        ∏ w ∈ univ.filter (fun w : Fin N => w.val < t.val), f w (x w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have : w ≠ t := fun e => by
        subst e; exact lt_irrefl _ (Finset.mem_filter.1 hw).2
      simp [this]
    have hB : ∏ u ∈ T.front' t, T.outMsg f Tc bd u (T.pst u (update x t s)) =
        ∏ u ∈ T.front' t, T.outMsg f Tc bd u (T.pst u x) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [T.pst_update_of_ne]
      intro hp
      have h1 := (T.pidx_eq_succ_iff u t).2 hp
      simp only [front', Finset.mem_filter, Finset.mem_univ, true_and] at hu
      omega
    have hC : ∏ u ∈ T.children t, T.outMsg f Tc bd u (T.pst u (update x t s)) =
        ∏ u ∈ T.children t, T.outMsg f Tc bd u (some s) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [pst, (T.mem_children).1 hu]
      simp
    rw [hA, hB, hC, update_self]
    ring
  simp only [hstage]
  have hout : T.outMsg f Tc bd t (T.pst t x) =
      ∑ s, T.κ t (T.pst t x) s * T.nodeMsg f Tc bd t s := by
    simp [outMsg, ht]
  unfold stageFn
  rw [T.front_eq_insert, Finset.prod_insert (T.not_mem_front' t), hout, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

variable [Nonempty σ]

theorem integral_stageFn (f : Fin N → σ → ℝ) (Tc : ℕ) (hTc : Tc ≤ N)
    (bd : Fin N → Option σ → ℝ) : ∀ t, t ≤ Tc →
    T.integral (T.stageFn f Tc bd t) = T.mpValue f Tc bd := by
  intro t
  induction t with
  | zero =>
    intro _
    have : T.stageFn f Tc bd 0 = fun _ => T.mpValue f Tc bd := by
      funext x
      unfold stageFn mpValue
      rw [T.front_zero]
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [pst, (Finset.mem_filter.1 hu).2]
      rfl
    rw [this, T.integral_const]
  | succ t ih =>
    intro ht
    have htN : t < N := by omega
    have h := T.integral_cond ⟨t, htN⟩ _ (T.stageFn_dependsOn f Tc bd ⟨t, htN⟩)
    rw [h]
    simp only [T.sum_stageFn_succ f Tc bd ⟨t, htN⟩ (show t < Tc by omega)]
    exact ih (by omega)

/-- **Message passing with boundary messages.** For `Tc ≤ N`,
`E[∏_{w < Tc} f_w(x_w) · ∏_{u ∈ front Tc} bd_u(pst u x)]` equals the product of the root
messages computed from the nodes `< Tc`, with the boundary nodes sending `bd`. -/
theorem integral_unary_boundary (f : Fin N → σ → ℝ) (Tc : ℕ) (hTc : Tc ≤ N)
    (bd : Fin N → Option σ → ℝ) :
    T.integral (fun x => (∏ w ∈ univ.filter (fun w : Fin N => w.val < Tc), f w (x w)) *
      ∏ u ∈ T.front Tc, bd u (T.pst u x)) = T.mpValue f Tc bd := by
  rw [← T.integral_stageFn f Tc hTc bd Tc le_rfl]
  congr 1
  funext x
  unfold stageFn
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have : ¬ u.val < Tc := not_lt.2 (Finset.mem_filter.1 hu).2.1
  simp [outMsg, this]

/-- **(b) Unary products by upward messages.** `E[∏_v f_v(x_v)] = messages f`. -/
theorem integral_unary (f : Fin N → σ → ℝ) :
    T.integral (fun x => ∏ w, f w (x w)) = T.messages f := by
  rw [messages, ← T.integral_unary_boundary f N le_rfl]
  congr 1
  funext x
  rw [T.front_N, Finset.prod_empty, mul_one]
  congr 1
  ext w
  simp

end MarkovForest

end CriticalCounting.Integration.Tapes
