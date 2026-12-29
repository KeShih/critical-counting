import CritFPTAS.SCAnPoisson

/-!
# snan node 1 (PI-TR): the Poisson solver commutes with relabelling

Obligation `snan`, round 1, node **PI-TR** (design log `formalization/reports/SCAN-design.md`
§11.3, row 1). Frozen statement: `CritFPTAS.SCAn.Poisson.poissonSolve_transport`
(`lean/CritFPTAS/SCAnAddStmt.lean`, line 81). This file proves it under the node name
`poissonSolve_transport_node`, with exactly the signature of the node stub in
`scratch/snan/PlanCheck.lean` (which is the frozen statement with the
name suffixed `_node`). It assumes nothing (`may_assume = []`).

Source, `words.md` §2: "the bounded blocks have finitely many possible systems". This node is
the relabelling step that lets one constant serve isomorphic systems.

## Proof

Let `L := LinearEquiv.funCongrLeft 𝕜 𝕜 e`, so `L h = h ∘ e`, and write
`T = poissonOp μ s sites + meanProj μ`, `T' = poissonOp μ' s' (sites.map τ) + meanProj μ'`.

1. Pointwise step: `T (h ∘ e) = (T' h) ∘ e` for every `h`. The class of `e ω` at site `τ v` is the
   image under `e` of the class of `ω` at `v` (`snan1_cls_map`), so `P'_{τ v}` and `P_v` match
   (`snan1_condExp`); the mean matches by reindexing along `e` (`snan1_meanProj`); and the sum over
   `sites.map τ` reindexes to `sites` (`snan1_poissonOp`). Hence `T = L ∘ T' ∘ L⁻¹`, i.e.
   `T = L.conjRingEquiv T'` (`snan1_conj`).
2. Algebraic step: a ring isomorphism commutes with `Ring.inverse` (`snan1_map_ringInverse`; by
   cases on `IsUnit`: on units the inverse is unique, on non-units both sides are `0`). So
   `poissonSolve μ s sites = L ∘ poissonSolve μ' s' (sites.map τ) ∘ L⁻¹`; evaluate at `h ∘ e`,
   then at `ω`.

No positivity or connectivity hypothesis is used.

## Reuse

`SCAnPoisson`: `poissonSolve`, `poissonOp`, `meanProj`, `condExp`, `cls`, `mem_cls`,
`condExp_apply`, `meanProj_apply`, `poissonOp_apply`. Mathlib: `LinearEquiv.funCongrLeft`,
`LinearEquiv.funCongrLeft_apply`, `LinearEquiv.funCongrLeft_symm`, `LinearMap.funLeft_apply`,
`LinearEquiv.conjRingEquiv`, `Ring.mul_inverse_cancel`, `Ring.inverse_mul_cancel`,
`Ring.inverse_non_unit`, `IsUnit.map`, `map_zero`, `map_mul`, `map_one`, `Finset.mem_map_equiv`,
`Finset.sum_map`, `Fintype.sum_equiv`.
Negative search: no lemma `f x⁻¹ʳ = (f x)⁻¹ʳ` for a `MulEquiv`/`RingEquiv`/`AlgEquiv` at the
pin (grep `⁻¹ʳ` with `map`/`Equiv`/`conj`), hence the private helper `snan1_map_ringInverse`.

## Status

Proved: no `sorry`; `#print axioms` standard (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CritFPTAS.SCAn.Poisson

open Finset

/-- A ring isomorphism commutes with `Ring.inverse` (no Mathlib lemma at the pin). -/
private theorem snan1_map_ringInverse {A B : Type*} [Semiring A] [Semiring B] (f : A ≃+* B)
    (x : A) : f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases hx : IsUnit x
  · have hfx : IsUnit (f x) := hx.map f
    have h1 : f x * f (Ring.inverse x) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
    calc f (Ring.inverse x) = Ring.inverse (f x) * f x * f (Ring.inverse x) := by
          rw [Ring.inverse_mul_cancel _ hfx, one_mul]
      _ = Ring.inverse (f x) := by rw [mul_assoc, h1, mul_one]
  · have hfx : ¬ IsUnit (f x) := by
      intro h
      apply hx
      have h2 := h.map f.symm
      rwa [RingEquiv.symm_apply_apply] at h2
    rw [Ring.inverse_non_unit x hx, Ring.inverse_non_unit _ hfx, map_zero]

section Transport

variable {𝕜 Ω Ω' V V' : Type*} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']

/-- The `s' (τ v)`-class of `e ω` is the image under `e` of the `s v`-class of `ω`. -/
private theorem snan1_cls_map {s : V → Ω → Ω → Prop} {s' : V' → Ω' → Ω' → Prop}
    [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)] (e : Ω ≃ Ω') (τ : V ↪ V') {v : V}
    (hs : ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (ω : Ω) :
    cls s' (τ v) (e ω) = (cls s v ω).map e.toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, mem_cls, mem_cls, ← hs, Equiv.apply_symm_apply]

/-- `P'_{τ v} h (e ω) = P_v (h ∘ e) ω`. -/
private theorem snan1_condExp {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    (e : Ω ≃ Ω') (τ : V ↪ V') {v : V} (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (h : Ω' → 𝕜) (ω : Ω) :
    condExp μ' s' (τ v) h (e ω) = condExp μ s v (fun x => h (e x)) ω := by
  rw [condExp_apply, condExp_apply, snan1_cls_map e τ hs ω, Finset.sum_map, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, hμ]

/-- `Π' h (e ω) = Π (h ∘ e) ω`. -/
private theorem snan1_meanProj {μ : Ω → ℝ} {μ' : Ω' → ℝ} (e : Ω ≃ Ω')
    (hμ : ∀ ω, μ' (e ω) = μ ω) (h : Ω' → 𝕜) (ω : Ω) :
    meanProj μ' h (e ω) = meanProj μ (fun x => h (e x)) ω := by
  rw [meanProj_apply, meanProj_apply,
    Fintype.sum_equiv e (fun x => (μ x : 𝕜)) (fun x => (μ' x : 𝕜)) (fun x => by rw [hμ]),
    Fintype.sum_equiv e (fun x => (μ x : 𝕜) * h (e x)) (fun x => (μ' x : 𝕜) * h x)
      (fun x => by rw [hμ])]

/-- `T'_{sites.map τ} h (e ω) = T_{sites} (h ∘ e) ω` for the site sums. -/
private theorem snan1_poissonOp {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (h : Ω' → 𝕜) (ω : Ω) :
    poissonOp μ' s' (sites.map τ) h (e ω) = poissonOp μ s sites (fun x => h (e x)) ω := by
  rw [poissonOp_apply, poissonOp_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [snan1_condExp e τ hμ (hs v hv) h ω]

/-- The operator `T = Σ_v (I − P_v) + Π` is the conjugate of `T'` by `L : h ↦ h ∘ e`. -/
private theorem snan1_conj {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) :
    poissonOp (𝕜 := 𝕜) μ s sites + meanProj μ =
      (LinearEquiv.funCongrLeft 𝕜 𝕜 e).conjRingEquiv
        (poissonOp (𝕜 := 𝕜) μ' s' (sites.map τ) + meanProj μ') := by
  set L := LinearEquiv.funCongrLeft 𝕜 𝕜 e with hL
  have hLapp : ∀ (g : Ω' → 𝕜) (x : Ω), L g x = g (e x) := fun g x => by
    rw [hL, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have key : ∀ g : Ω' → 𝕜,
      (poissonOp (𝕜 := 𝕜) μ s sites + meanProj μ : Module.End 𝕜 (Ω → 𝕜)) (L g) =
      L ((poissonOp (𝕜 := 𝕜) μ' s' (sites.map τ) + meanProj μ' : Module.End 𝕜 (Ω' → 𝕜)) g) := by
    intro g
    funext ω
    rw [hLapp, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
      snan1_poissonOp e τ hμ hs g ω, snan1_meanProj e hμ g ω]
    rfl
  apply LinearMap.ext
  intro g
  have hg : g = L (L.symm g) := (L.apply_symm_apply g).symm
  rw [hg, key]
  simp [LinearEquiv.conjRingEquiv_apply_apply]

/-- **PI-TR** (proved). Frozen statement `poissonSolve_transport` (`SCAnAddStmt.lean`, line 81),
under the node name. Source, `words.md` §2: "the bounded blocks have finitely many possible
systems". Relabelling a finite system along a bijection `e` of configurations and an embedding
`τ` of sites commutes with the fixed solver. -/
theorem poissonSolve_transport_node {𝕜 Ω Ω' V V' : Type*} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']
    {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (h : Ω' → 𝕜) (ω : Ω) :
    poissonSolve μ' s' (sites.map τ) h (e ω) = poissonSolve μ s sites (fun x => h (e x)) ω := by
  set L := LinearEquiv.funCongrLeft 𝕜 𝕜 e with hL
  have hLapp : ∀ (g : Ω' → 𝕜) (x : Ω), L g x = g (e x) := fun g x => by
    rw [hL, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have hconj := snan1_conj (𝕜 := 𝕜) e τ hμ hs
  have hinv : poissonSolve (𝕜 := 𝕜) μ s sites =
      L.conjRingEquiv (poissonSolve (𝕜 := 𝕜) μ' s' (sites.map τ)) := by
    unfold poissonSolve
    rw [hconj, snan1_map_ringInverse]
  have hfun : (fun x => h (e x)) = L h := funext fun x => (hLapp h x).symm
  rw [hinv, hfun]
  simp [LinearEquiv.conjRingEquiv_apply_apply, hLapp]

end Transport

end CritFPTAS.SCAn.Poisson
