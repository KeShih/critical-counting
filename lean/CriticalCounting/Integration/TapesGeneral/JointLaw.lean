import CriticalCounting.Integration.TapesGeneral.Components

/-!
# The component-tree law is a Markov tree; `trueV` is its conditional expectation

Justifies the recursion `CompTapes.trueV` of `Components.lean` against the explicit joint law
described in the paragraph "Locally normalized component tapes" of Appendix A of *Critical Ising
and Hard-Core Counting: compact self-contained proof*:

> Now let a rooted tree of components have entry labels `x` and a specified root entry law. Given
> entry `x`, component `a` uses … the normalized law `dν_a^x = h_a^x dP_a^x / Q_a^x` … each child
> is launched exactly once and a single local state gives its launch and entry label.
> Conditional on the parent tape, children draw independently at their indicated entries.

## The joint law (`cforest`)

The joint law of all components is itself a Markov forest on the components, with alphabet
`Option X × Ω` (launch label and tape) and the component tree as parent map:

* a root `a` draws its entry `x` from `π a` and its tape from `ν_a^x`;
* a child `c` of `a` reads its launch label `e = ent c ω_a` from the parent's tape (`none` if the
  parent is itself inactive) and draws its tape from `ν_c^x` if `e = some x`; an inactive
  component draws a dummy (uniform) tape and carries no observation.

## Main result

* `integral_cforest`: for real observations, the expectation under this joint law of the
  product of the observations of all active components equals
  `∏_{roots a} ∑_x π(a, x) · trueV a x`. The proof is ordinary upward message passing
  (`Tapes.MarkovForest.integral_unary`): the message of an active component is `trueV`, that of an
  inactive one is `1` (`msg_spec`).

## Deviations from the paper

* Real observations (`Tapes.MarkovForest.integral` is real); the root entry laws are probability
  vectors; inactive components carry uniform dummy tapes (never observed).
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

namespace CompTapes

open CriticalCounting.Integration.Tapes

variable {C : ℕ} {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω] [DecidableEq Ω]
  [Nonempty Ω] (D : CompTapes C X Ω ℝ)

/-- The uniform dummy tape law of an inactive component. -/
noncomputable def dum (_ω : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem sum_dum : ∑ ω : Ω, dum ω = 1 := by
  simp only [dum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The tape law of component `a` with launch label `e`. -/
noncomputable def kLaw (a : Fin C) : Option X → Ω → ℝ
  | none, ω => dum ω
  | some x, ω => D.nw a x ω

theorem sum_kLaw (a : Fin C) (e : Option X) : ∑ ω, D.kLaw a e ω = 1 := by
  cases e with
  | none => exact sum_dum
  | some x => exact D.sum_nw a x

theorem kLaw_nonneg (a : Fin C) (e : Option X) (ω : Ω) : 0 ≤ D.kLaw a e ω := by
  cases e with
  | none => simp only [kLaw, dum]; positivity
  | some x => exact D.nw_nonneg a x ω

/-- The launch label of `c` given the state of its parent. -/
def entOf (c : Fin C) : Option (Option X × Ω) → Option X
  | none => none
  | some (none, _) => none
  | some (some _, ω) => D.ent c ω

/-- The kernels of the joint law. -/
noncomputable def ck (π : Fin C → X → ℝ) (c : Fin C) (y : Option (Option X × Ω))
    (s : Option X × Ω) : ℝ :=
  if D.par c = none then
    (match s.1 with
      | some x => π c x * D.nw c x s.2
      | none => 0)
  else if s.1 = D.entOf c y then D.kLaw c s.1 s.2 else 0

/-- **The joint law of the component tree**, as a Markov forest over the components. -/
noncomputable def cforest (π : Fin C → X → ℝ) (hπ0 : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x = 1) : MarkovForest C (Option X × Ω) where
  par := D.par
  par_lt := D.par_lt
  κ := D.ck π
  κ_nonneg := by
    intro c y s
    obtain ⟨e, ω⟩ := s
    unfold ck
    split_ifs
    · cases e with
      | none => exact le_rfl
      | some x => exact mul_nonneg (hπ0 c x) (D.nw_nonneg c x ω)
    · exact D.kLaw_nonneg c e ω
    · exact le_rfl
  κ_sum := by
    intro c y
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    unfold ck
    by_cases hc : D.par c = none
    · simp only [hc, if_true, Finset.sum_const_zero, zero_add]
      simp only [← Finset.mul_sum, D.sum_nw, mul_one]
      exact hπ1 c hc
    · simp only [hc, if_false]
      cases he : D.entOf c y with
      | none =>
        simp only [if_true, Option.some_ne_none, if_false, Finset.sum_const_zero, add_zero]
        exact D.sum_kLaw c none
      | some x0 =>
        simp only [Option.some.injEq]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [reduceCtorEq, if_false, Finset.sum_const_zero, zero_add]
        exact D.sum_kLaw c (some x0)

/-- The observation of a component in state `(e, ω)`: `obs` if active, `1` if inactive. -/
def obsU (a : Fin C) (s : Option X × Ω) : ℝ :=
  match s.1 with
  | none => 1
  | some x => D.obs a x s.2

theorem cforest_children (π : Fin C → X → ℝ) (hπ0 : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x = 1) (a : Fin C) :
    (D.cforest π hπ0 hπ1).children a = D.children a := rfl

/-- The upward message out of a child `c` of an active or inactive parent. -/
theorem outMsg_child (π : Fin C → X → ℝ) (hπ0 : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x = 1) {a c : Fin C} (hc : c ∈ D.children a)
    (s : Option X × Ω) :
    (D.cforest π hπ0 hπ1).outMsg (D.obsU) C (fun _ _ => 0) c (some s) =
      ∑ ω, D.kLaw c (D.entOf c (some s)) ω *
        (D.cforest π hπ0 hπ1).nodeMsg (D.obsU) C (fun _ _ => 0) c (D.entOf c (some s), ω) := by
  have hp : D.par c ≠ none := by rw [(D.mem_children).1 hc]; exact Option.some_ne_none a
  unfold MarkovForest.outMsg
  rw [if_pos c.isLt, Fintype.sum_prod_type]
  show ∑ e, ∑ ω, D.ck π c (some s) (e, ω) * _ = _
  unfold ck
  simp only [hp, if_false, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- **Messages of the joint law.** An inactive component sends `1`; an active one at entry `x`
and tape `ω` has message `obs · ∏_c lift(trueV c)(ent c ω)`, so its outgoing message is
`trueV`. -/
theorem msg_spec (π : Fin C → X → ℝ) (hπ0 : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x = 1) (a : Fin C) :
    (∀ ω, (D.cforest π hπ0 hπ1).nodeMsg (D.obsU) C (fun _ _ => 0) a (none, ω) = 1) ∧
    (∀ x ω, (D.cforest π hπ0 hπ1).nodeMsg (D.obsU) C (fun _ _ => 0) a (some x, ω) =
      D.obs a x ω * ∏ c ∈ D.children a, liftV (D.trueV c) (D.ent c ω)) := by
  have hout : ∀ c ∈ D.children a, ∀ s : Option X × Ω,
      (D.cforest π hπ0 hπ1).outMsg (D.obsU) C (fun _ _ => 0) c (some s) =
        liftV (D.trueV c) (D.entOf c (some s)) := by
    intro c hc s
    have hlt := D.lt_of_mem_children hc
    obtain ⟨ih1, ih2⟩ := msg_spec π hπ0 hπ1 c
    rw [D.outMsg_child π hπ0 hπ1 hc s]
    cases he : D.entOf c (some s) with
    | none =>
      simp only [ih1, mul_one, liftV]
      exact D.sum_kLaw c none
    | some x' =>
      show ∑ ω, D.kLaw c (some x') ω * _ = D.trueV c x'
      simp only [ih2, kLaw]
      rw [D.trueV_eq]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
  refine ⟨fun ω => ?_, fun x ω => ?_⟩
  · rw [MarkovForest.nodeMsg_eq, cforest_children]
    rw [Finset.prod_congr rfl fun c hc => hout c hc (none, ω)]
    simp [obsU, entOf, liftV]
  · rw [MarkovForest.nodeMsg_eq, cforest_children]
    rw [Finset.prod_congr rfl fun c hc => hout c hc (some x, ω)]
    rfl
termination_by C - a.val

/-- **The recursion `trueV` computes the joint law.** For real observations and root entry
laws `π` (probability vectors), the expectation under the joint component-tree law of the
product of the observations of all active components is `∏_{roots a} ∑_x π(a,x) trueV a x`. -/
theorem integral_cforest (π : Fin C → X → ℝ) (hπ0 : ∀ a x, 0 ≤ π a x)
    (hπ1 : ∀ a, D.par a = none → ∑ x, π a x = 1) :
    (D.cforest π hπ0 hπ1).integral (fun z => ∏ a, D.obsU a (z a)) =
      ∏ a ∈ univ.filter (fun a : Fin C => D.par a = none), ∑ x, π a x * D.trueV a x := by
  rw [MarkovForest.integral_unary]
  unfold MarkovForest.messages MarkovForest.mpValue
  refine Finset.prod_congr rfl fun a ha => ?_
  have hr : D.par a = none := (Finset.mem_filter.1 ha).2
  unfold MarkovForest.outMsg
  rw [if_pos a.isLt, Fintype.sum_prod_type, Fintype.sum_option]
  show (∑ ω, D.ck π a none (none, ω) * _) + ∑ x, ∑ ω, D.ck π a none (some x, ω) * _ = _
  simp only [ck, hr, if_true, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [(D.msg_spec π hπ0 hπ1 a).2 x]
  rw [D.trueV_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

end CompTapes

end CriticalCounting.Integration.TapesGeneral
