import CritFPTAS.SCAnPoisson

/-!
# SCAn node PI-TRC (obligation `snan`, round 1): the Poisson constant is relabelling-invariant

Proof of the frozen statement `CritFPTAS.SCAn.Poisson.poissonConst_transport`
(`CritFPTAS/SCAnAddStmt.lean:93`) from the frozen statement PI-TR
(`poissonSolve_transport`, `SCAnAddStmt.lean:79`).

Node-file convention (`reports/SCAN-design.md`, plan check
`scratch/snan/PlanCheck.lean`): the node is declared as
`poissonConst_transport_node`, with exactly the plan-check signature. Its hypothesis `hTR` is the
instance of PI-TR at this pair of systems. In addition, `snan2_poissonConst_transport_proof` states
the implication PI-TR ⟹ PI-TRC with PI-TR as an explicit hypothesis, verbatim, and with the
conclusion verbatim the frozen statement of PI-TRC.

Sources. `words.md` §2: "the bounded blocks have finitely many possible systems";
`projection.md` §1.1: "bounded linear maps on finitely many assignments".

Proof. The relabelling `h ↦ h ∘ e` is an isometry of the sup norm (private helper
`snan2_norm_comp_equiv`).
PI-TR says that the solver `T'` of the relabelled system satisfies `(T' h') ∘ e = T (h' ∘ e)`.
So `‖T' h'‖ = ‖T (h' ∘ e)‖ ≤ ‖T‖ ‖h'‖`, and, writing `h = (h ∘ e.symm) ∘ e`,
`‖T h‖ = ‖T' (h ∘ e.symm)‖ ≤ ‖T'‖ ‖h‖`. Both operator norms bound each other.

Reuse: `CritFPTAS.SCAn.Poisson.norm_poissonSolve_le` (proved in `SCAnPoisson`); Mathlib
`ContinuousLinearMap.opNorm_le_bound`, `LinearMap.coe_toContinuousLinearMap'`,
`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`, `Equiv.apply_symm_apply`, `le_antisymm`.
-/

universe u₁ u₂ u₃ u₄ u₅

namespace CritFPTAS.SCAn.Poisson

open Finset

/-- Relabelling the coordinates of a function on a finite type along a bijection preserves its
sup norm. -/
private theorem snan2_norm_comp_equiv {Ω Ω' E : Type*} [Fintype Ω] [Fintype Ω']
    [SeminormedAddCommGroup E]
    (e : Ω ≃ Ω') (h : Ω' → E) : ‖(fun x => h (e x))‖ = ‖h‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun x => norm_le_pi_norm h (e x)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => ?_
    have hy : h y = (fun x => h (e x)) (e.symm y) := by simp
    rw [hy]
    exact norm_le_pi_norm (fun x => h (e x)) (e.symm y)

/-- The operator norm of the solver is at most any constant `c ≥ 0` that bounds it pointwise. -/
private theorem snan2_poissonConst_le_of_bound {𝕜 Ω V : Type*} [RCLike 𝕜] [Fintype Ω]
    {μ : Ω → ℝ} {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)] {sites : Finset V} {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ h : Ω → 𝕜, ‖poissonSolve μ s sites h‖ ≤ c * ‖h‖) :
    poissonConst (𝕜 := 𝕜) μ s sites ≤ c := by
  unfold poissonConst
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun h => ?_
  rw [LinearMap.coe_toContinuousLinearMap']
  exact hb h

/-- **PI-TRC node** (plan-check signature). Source, `words.md` §2: "the bounded blocks have
finitely many possible systems"; `projection.md` §1.1: "bounded linear maps on finitely many
assignments". Under the relabelling of PI-TR (hypothesis `hTR`, the PI-TR instance at this pair of
systems), the solver's operator norm (sup norms) is unchanged. -/
theorem poissonConst_transport_node {𝕜 Ω Ω' V V' : Type*} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']
    {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V')
    (hTR : ∀ (h : Ω' → 𝕜) (ω : Ω),
      poissonSolve μ' s' (sites.map τ) h (e ω) = poissonSolve μ s sites (fun x => h (e x)) ω) :
    poissonConst (𝕜 := 𝕜) μ' s' (sites.map τ) = poissonConst (𝕜 := 𝕜) μ s sites := by
  -- `(T' h') ∘ e = T (h' ∘ e)`, as functions.
  have hfun : ∀ h' : Ω' → 𝕜, (fun x => poissonSolve μ' s' (sites.map τ) h' (e x)) =
      poissonSolve μ s sites (fun x => h' (e x)) := fun h' => funext (hTR h')
  apply le_antisymm
  · -- `‖T'‖ ≤ ‖T‖`.
    refine snan2_poissonConst_le_of_bound (by unfold poissonConst; exact norm_nonneg _)
      fun h' => ?_
    rw [← snan2_norm_comp_equiv e (poissonSolve μ' s' (sites.map τ) h'), hfun h',
      ← snan2_norm_comp_equiv e h']
    exact norm_poissonSolve_le μ s sites _
  · -- `‖T‖ ≤ ‖T'‖`, via `h = (h ∘ e.symm) ∘ e`.
    refine snan2_poissonConst_le_of_bound (by unfold poissonConst; exact norm_nonneg _)
      fun h => ?_
    have hh : h = fun x => (fun y => h (e.symm y)) (e x) := by
      funext x; simp
    rw [hh, ← hfun (fun y => h (e.symm y)),
      snan2_norm_comp_equiv e (poissonSolve μ' s' (sites.map τ) (fun y => h (e.symm y))),
      snan2_norm_comp_equiv e (fun y => h (e.symm y))]
    exact norm_poissonSolve_le μ' s' (sites.map τ) _

set_option linter.unusedVariables false in
/-- **PI-TRC from PI-TR** (implication form). The hypothesis `H_poissonSolve_transport` is
verbatim the frozen statement PI-TR (`SCAnAddStmt.lean:79`) and the conclusion is verbatim the
frozen statement PI-TRC (`SCAnAddStmt.lean:93`), except that the five `Type*` binders are named
universes `u₁ … u₅`, shared by hypothesis and conclusion (a hypothesis cannot be universe
polymorphic; this is the instance the assembly uses). Source, `words.md` §2: "the bounded blocks have finitely
many possible systems"; `projection.md` §1.1: "bounded linear maps on finitely many
assignments".

The `set_option` above only silences the unused-binder warning for the names `hμ`, `hs` inside the
verbatim hypothesis. -/
theorem snan2_poissonConst_transport_proof
    (H_poissonSolve_transport : ∀ {𝕜 : Type u₁} {Ω : Type u₂} {Ω' : Type u₃} {V : Type u₄}
      {V' : Type u₅} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']
      {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
      {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
      {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
      (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (h : Ω' → 𝕜) (ω : Ω),
      poissonSolve μ' s' (sites.map τ) h (e ω) = poissonSolve μ s sites (fun x => h (e x)) ω)
    {𝕜 : Type u₁} {Ω : Type u₂} {Ω' : Type u₃} {V : Type u₄} {V' : Type u₅} [RCLike 𝕜]
    [Fintype Ω] [Fintype Ω']
    {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) :
    poissonConst (𝕜 := 𝕜) μ' s' (sites.map τ) = poissonConst (𝕜 := 𝕜) μ s sites :=
  poissonConst_transport_node e τ (fun h ω => H_poissonSolve_transport e τ hμ hs h ω)

end CritFPTAS.SCAn.Poisson
