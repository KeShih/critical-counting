import CritFPTAS.PartitionFunction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Relation

/-!
# SCAn / POISSON-INV: inverting `Σ_v (I − P_v)` on the mean-zero space of a finite system

Obligation `snan` (spin-core shared analysis nodes), node **POISSON-INV**
(`SPINCORE-SIMPLIFIED.md` §3.2 M-14: "the (K1) block inversion = the (W4) inversion").
Design log: `formalization/reports/SCAN-design.md` §POISSON-INV.

## Source

`proof/words.md` §2, proof of (W4):

> For fixed exterior of a block solve `Σ_{v∈B}(I−P_v)g_B = (I−P_B)h` on its conditional mean-zero
> space, omitting pinned sites. The operator is positive definite there by connectivity of flips,
> and the bounded blocks have finitely many possible systems.

`proof/projection.md` §1.1, end of the proof of (K1):

> At each fixed shell assignment the remaining difference has mean zero under the actual conditional
> interior law. Expand it as a sum of single-site centered residuals by inverting the sum of `I−P_z`
> on the conditional mean-zero space as in (W4). … For `P_z` given all other spins,
> `(I−P_z)h = D_z(h(1)−h(0))`, using zero when an occupied neighbor forbids a flip. This gives the
> required omissions and bounded linear maps on finitely many assignments.

## Statements

Generic finite system: a finite configuration set `Ω`, positive weights `μ`, sites `v ∈ sites` with
an equivalence `s v` ("agree off `v`"), `P_v = condExp μ s v` (the `μ`-average over the `s v`-class).
The solver is a **fixed definition**, `poissonSolve = Ring.inverse (Σ_v (I − P_v) + Π)`, with `Π`
the `μ`-mean projection onto constants; it is linear (hence the coefficients built from it are
holomorphic in any parameter entering linearly through the right side, as (K1) needs) and bounded
by its operator norm `poissonConst` (a definition).

* `poisson_inv` (frozen target): for `μ > 0`, equivalences `s v`, and a connected flip graph, every
  `μ`-mean-zero `h` satisfies `Σ_v (I − P_v)(poissonSolve h) = h`, and `poissonSolve h` has mean zero.
* `norm_poissonSolve_le` (proved): `‖poissonSolve h‖ ≤ poissonConst · ‖h‖`.
* Hard-core instance (consumer forms of (K1) and (W4)): configurations = independent subsets of a
  finite site set `S` of a graph `G`, per-site activities `λ_v > 0` (pins are encoded by removing
  sites from `S`). `hc_flip` (HC-FLIP): `(I − P_v) g = D_v · (g(v←1) − g(v←0))`, with
  `D_v = σ_v − λ_v/(1+λ_v) · ∏_{w∼v}(1−σ_w)`; `hc_conn` (HC-CONN): the flip graph is connected;
  `hc_poisson_expansion` (proved from the nodes): every mean-zero `W` equals
  `Σ_{v∈S} D_v · (g(v←1) − g(v←0))` with `g = poissonSolve W` — the coefficient omits `σ_v`.

## Consumer note: pin encoding versus the source `D_z`

Pins are encoded by deleting sites, so `hcD` takes its product only over the occupied sites
`w ∈ I ⊆ S`. The source `D_z` (`projection.md:10`) takes it over **all** graph neighbours, pinned
shell sites included. The two agree when every neighbour of `v ∈ S` outside `S` is vacant. When
an occupied pin forbids a site, that site is deleted, and the source `D_z` vanishes there
(`σ_z = 0`, and the product contains an occupied neighbour). Each consumer ((K1), the (W4)
leaves, levels (N7)) therefore needs a short bridge lemma between the two forms. This is a
consumer obligation, recorded in the design log §2.3. Uniform constants over the finitely many
block systems are in `SCAnAddStmt.lean` (frozen statements; design log §11).

## Status

**All proved** (no `sorry`; axioms `propext, Classical.choice, Quot.sound`). Statements identical to
the frozen copy (`frozen-snapshots/snan/SCAnPoisson.lean`); one proved helper added (`hc_cls_sum`).

## Proof DAG

* PI-ORTH `sum_mul_sub_condExp` — `Σ_ω μ f (g − P_v g) = 0` for `f` constant on `s v`-classes;
* PI-KER `const_of_poissonOp_eq_zero` — `Σ_v (I−P_v) g = 0 ⇒ g` constant (energy identity + connectivity);
* PI-UNIT `isUnit_poissonOp_add_meanProj` — from PI-KER and PI-ORTH (finite dimension);
* `poisson_inv` — from PI-UNIT and PI-ORTH;
* HC-FLIP, HC-CONN; `hc_poisson_expansion` from `poisson_inv`, HC-FLIP, HC-CONN.

Reused: `CritFPTAS.IsIndep`, `CritFPTAS.indepSets` (`PartitionFunction.lean`); Mathlib
`LinearMap.isUnit_iff_ker_eq_bot`, `Ring.mul_inverse_cancel`, `LinearMap.toContinuousLinearMap`.
Negative search: no single-site conditional expectation / Dirichlet form / Poisson-equation
inversion in the main line or the previous project (grep `condExp`, `Dirichlet`, `Glauber`,
`heat-bath`, `single-site`); Mathlib's `condExp` is measure-theoretic and has no finite flip
inversion.
-/

namespace CritFPTAS.SCAn.Poisson

open Finset

/-! ### The generic finite system (definitions, sorry-free) -/

section Generic

variable {Ω V 𝕜 : Type*} [Fintype Ω] [RCLike 𝕜]

/-- The `s v`-class of `ω`. -/
def cls (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (v : V) (ω : Ω) : Finset Ω :=
  univ.filter (s v ω)

/-- **`P_v`**: conditional expectation at site `v` — the `μ`-average over the `s v`-class. -/
noncomputable def condExp (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (v : V) :
    (Ω → 𝕜) →ₗ[𝕜] (Ω → 𝕜) :=
  LinearMap.pi fun ω => ((∑ ω' ∈ cls s v ω, (μ ω' : 𝕜))⁻¹) •
    ∑ ω' ∈ cls s v ω, (μ ω' : 𝕜) • LinearMap.proj ω'

/-- **`Σ_{v ∈ sites} (I − P_v)`**. -/
noncomputable def poissonOp (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)]
    (sites : Finset V) : (Ω → 𝕜) →ₗ[𝕜] (Ω → 𝕜) :=
  ∑ v ∈ sites, (LinearMap.id - condExp μ s v)

/-- The `μ`-mean `(Σμ)⁻¹ Σ_ω μ_ω g_ω`. -/
noncomputable def meanForm (μ : Ω → ℝ) : (Ω → 𝕜) →ₗ[𝕜] 𝕜 :=
  ((∑ ω, (μ ω : 𝕜))⁻¹) • ∑ ω, (μ ω : 𝕜) • LinearMap.proj ω

/-- `Π`: the projection onto constants, `g ↦ (mean g)·1`. -/
noncomputable def meanProj (μ : Ω → ℝ) : (Ω → 𝕜) →ₗ[𝕜] (Ω → 𝕜) :=
  LinearMap.pi fun _ => meanForm μ

/-- **The Poisson solver** (a fixed definition): `(Σ_v (I − P_v) + Π)⁻¹`. -/
noncomputable def poissonSolve (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)]
    (sites : Finset V) : (Ω → 𝕜) →ₗ[𝕜] (Ω → 𝕜) :=
  Ring.inverse (poissonOp μ s sites + meanProj μ)

/-- Its bound (sup norm on `Ω → 𝕜`): the operator norm (a definition). -/
noncomputable def poissonConst (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)]
    (sites : Finset V) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (poissonSolve (𝕜 := 𝕜) μ s sites)‖

/-! ### Basic evaluation lemmas (proved) -/

theorem mem_cls {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)] {v : V} {ω ω' : Ω} :
    ω' ∈ cls s v ω ↔ s v ω ω' := by
  simp [cls]

theorem condExp_apply (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)] (v : V)
    (g : Ω → 𝕜) (ω : Ω) :
    condExp μ s v g ω =
      (∑ ω' ∈ cls s v ω, (μ ω' : 𝕜))⁻¹ * ∑ ω' ∈ cls s v ω, (μ ω' : 𝕜) * g ω' := by
  simp [condExp, LinearMap.pi_apply, LinearMap.sum_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

theorem meanProj_apply (μ : Ω → ℝ) (g : Ω → 𝕜) (ω : Ω) :
    meanProj μ g ω = (∑ ω, (μ ω : 𝕜))⁻¹ * ∑ ω', (μ ω' : 𝕜) * g ω' := by
  simp [meanProj, meanForm, LinearMap.pi_apply, LinearMap.sum_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul]

theorem poissonOp_apply (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)]
    (sites : Finset V) (g : Ω → 𝕜) (ω : Ω) :
    poissonOp μ s sites g ω = ∑ v ∈ sites, (g ω - condExp μ s v g ω) := by
  simp [poissonOp, LinearMap.sum_apply]

/-! ### Nodes -/

/-- **PI-ORTH** (proved). `I − P_v` maps into functions of zero `μ`-mass on every `s v`-class; hence
`Σ_ω μ_ω f_ω (g − P_v g)_ω = 0` whenever `f` is constant on `s v`-classes (with `f = 1`: `P_v`
preserves the mean; with `f = conj(P_v g)`: the energy identity). Source: `words.md` §2, "solve …
on its conditional mean-zero space". -/
theorem sum_mul_sub_condExp {μ : Ω → ℝ} {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)]
    (hμ : ∀ ω, 0 < μ ω) {v : V} (hs : Equivalence (s v)) (f g : Ω → 𝕜)
    (hf : ∀ a b, s v a b → f a = f b) :
    ∑ ω, (μ ω : 𝕜) * f ω * (g ω - condExp μ s v g ω) = 0 := by
  classical
  set Z : Ω → 𝕜 := fun ω => ∑ ω' ∈ cls s v ω, (μ ω' : 𝕜) with hZdef
  have hcls : ∀ a b, s v a b → cls s v a = cls s v b := by
    intro a b hab
    ext x
    simp only [mem_cls]
    exact ⟨fun h => hs.trans (hs.symm hab) h, fun h => hs.trans hab h⟩
  have hZcls : ∀ a b, s v a b → Z a = Z b := fun a b hab => by simp only [Z, hcls a b hab]
  have hZne : ∀ a, Z a ≠ 0 := by
    intro a
    have hpos : (0 : ℝ) < ∑ ω' ∈ cls s v a, μ ω' :=
      Finset.sum_pos (fun _ _ => hμ _) ⟨a, mem_cls.2 (hs.refl a)⟩
    have e : Z a = ((∑ ω' ∈ cls s v a, μ ω' : ℝ) : 𝕜) := by simp only [Z]; push_cast; rfl
    rw [e]
    exact_mod_cast hpos.ne'
  have key : ∑ ω, (μ ω : 𝕜) * f ω * condExp μ s v g ω = ∑ ω, (μ ω : 𝕜) * f ω * g ω := by
    simp_rw [condExp_apply]
    calc ∑ ω, (μ ω : 𝕜) * f ω * ((Z ω)⁻¹ * ∑ ω' ∈ cls s v ω, (μ ω' : 𝕜) * g ω')
        = ∑ ω, ∑ ω', if s v ω ω' then
            (μ ω : 𝕜) * f ω * (Z ω)⁻¹ * ((μ ω' : 𝕜) * g ω') else 0 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [cls, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          split_ifs <;> ring
      _ = ∑ ω', ∑ ω, if s v ω ω' then
            (μ ω : 𝕜) * f ω * (Z ω)⁻¹ * ((μ ω' : 𝕜) * g ω') else 0 := Finset.sum_comm
      _ = ∑ ω', (μ ω' : 𝕜) * g ω' * f ω' * (Z ω')⁻¹ * Z ω' := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          have : ∀ ω, (if s v ω ω' then
              (μ ω : 𝕜) * f ω * (Z ω)⁻¹ * ((μ ω' : 𝕜) * g ω') else 0) =
              if s v ω' ω then (μ ω' : 𝕜) * g ω' * f ω' * (Z ω')⁻¹ * (μ ω : 𝕜) else 0 := by
            intro ω
            by_cases h : s v ω ω'
            · rw [if_pos h, if_pos (hs.symm h), hf ω ω' h, hZcls ω ω' h]; ring
            · rw [if_neg h, if_neg (fun h' => h (hs.symm h'))]
          simp_rw [this]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          rfl
      _ = ∑ ω', (μ ω' : 𝕜) * f ω' * g ω' := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [mul_assoc _ (Z ω')⁻¹, inv_mul_cancel₀ (hZne ω')]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, key, sub_self]

/-- **PI-KER** (proved). Source, `words.md` §2: "The operator is positive definite there by connectivity
of flips." If `Σ_v (I − P_v) g = 0` then `g` is constant. -/
theorem const_of_poissonOp_eq_zero {μ : Ω → ℝ} {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)]
    {sites : Finset V} (hμ : ∀ ω, 0 < μ ω) (hs : ∀ v ∈ sites, Equivalence (s v))
    (hconn : ∀ a b : Ω, Relation.ReflTransGen (fun x y => ∃ v ∈ sites, s v x y) a b)
    {g : Ω → 𝕜} (hg : poissonOp μ s sites g = 0) (a b : Ω) : g a = g b := by
  classical
  -- `P_v g` is constant on classes
  have hPc : ∀ v ∈ sites, ∀ a b, s v a b → condExp μ s v g a = condExp μ s v g b := by
    intro v hv a b hab
    have hcl : cls s v a = cls s v b := by
      ext x; simp only [mem_cls]
      exact ⟨fun h => (hs v hv).trans ((hs v hv).symm hab) h, fun h => (hs v hv).trans hab h⟩
    rw [condExp_apply, condExp_apply, hcl]
  -- the energy of each site term
  have hener : ∀ v ∈ sites, ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * (g ω - condExp μ s v g ω) =
      ((∑ ω, μ ω * ‖g ω - condExp μ s v g ω‖ ^ 2 : ℝ) : 𝕜) := by
    intro v hv
    have horth := sum_mul_sub_condExp (𝕜 := 𝕜) hμ (hs v hv)
      (fun ω => (starRingEnd 𝕜) (condExp μ s v g ω)) g
      (fun a b hab => by simp only [hPc v hv a b hab])
    have e : ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * (g ω - condExp μ s v g ω) =
        ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - condExp μ s v g ω) *
          (g ω - condExp μ s v g ω) := by
      have : ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * (g ω - condExp μ s v g ω) =
          ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω - condExp μ s v g ω) *
            (g ω - condExp μ s v g ω) +
          ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (condExp μ s v g ω) *
            (g ω - condExp μ s v g ω) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [map_sub]; ring
      rw [this, horth, add_zero]
    rw [e]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, RCLike.conj_mul]
  -- total energy vanishes
  have htot : ∑ v ∈ sites, ∑ ω, μ ω * ‖g ω - condExp μ s v g ω‖ ^ 2 = 0 := by
    have h0 : ∑ ω, (μ ω : 𝕜) * (starRingEnd 𝕜) (g ω) * poissonOp μ s sites g ω = 0 := by
      rw [hg]; simp
    simp_rw [poissonOp_apply, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    rw [Finset.sum_congr rfl (fun v hv => hener v hv)] at h0
    have h1 : ((∑ v ∈ sites, ∑ ω, μ ω * ‖g ω - condExp μ s v g ω‖ ^ 2 : ℝ) : 𝕜) = 0 := by
      push_cast at h0 ⊢; exact h0
    exact_mod_cast h1
  have hzero : ∀ v ∈ sites, ∀ ω, g ω = condExp μ s v g ω := by
    intro v hv ω
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hμ ω).le (sq_nonneg _))).1 htot v hv
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ =>
      mul_nonneg (hμ ω).le (sq_nonneg _))).1 h1 ω (Finset.mem_univ _)
    have h3 : ‖g ω - condExp μ s v g ω‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (hμ ω).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h3))
  -- propagate along the connected flip graph
  induction hconn a b with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨v, hv, hsv⟩ := hbc
    rw [ih, hzero v hv, hzero v hv _, hPc v hv _ _ hsv]

/-! ### PI-UNIT and the target (proved from the nodes) -/

theorem sum_mul_poissonOp {μ : Ω → ℝ} {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)]
    {sites : Finset V} (hμ : ∀ ω, 0 < μ ω) (hs : ∀ v ∈ sites, Equivalence (s v)) (g : Ω → 𝕜) :
    ∑ ω, (μ ω : 𝕜) * poissonOp μ s sites g ω = 0 := by
  simp_rw [poissonOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v hv => ?_
  have := sum_mul_sub_condExp hμ (hs v hv) (fun _ => (1 : 𝕜)) g (fun _ _ _ => rfl)
  simpa using this

theorem sum_mu_ne_zero [Nonempty Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) :
    (∑ ω, (μ ω : 𝕜)) ≠ 0 := by
  have hpos : 0 < ∑ ω, μ ω := Finset.sum_pos (fun ω _ => hμ ω) Finset.univ_nonempty
  have : (∑ ω, (μ ω : 𝕜)) = ((∑ ω, μ ω : ℝ) : 𝕜) := by push_cast; rfl
  rw [this]
  exact_mod_cast hpos.ne'

theorem sum_mul_meanProj [Nonempty Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (g : Ω → 𝕜) :
    ∑ ω, (μ ω : 𝕜) * meanProj μ g ω = ∑ ω, (μ ω : 𝕜) * g ω := by
  simp_rw [meanProj_apply]
  rw [← Finset.sum_mul, ← mul_assoc, mul_inv_cancel₀ (sum_mu_ne_zero hμ), one_mul]

/-- **PI-UNIT**: `Σ_v (I − P_v) + Π` is invertible (finite dimension; kernel trivial by PI-KER and
PI-ORTH). -/
theorem isUnit_poissonOp_add_meanProj {μ : Ω → ℝ} {s : V → Ω → Ω → Prop}
    [∀ v, DecidableRel (s v)] {sites : Finset V} (hμ : ∀ ω, 0 < μ ω)
    (hs : ∀ v ∈ sites, Equivalence (s v))
    (hconn : ∀ a b : Ω, Relation.ReflTransGen (fun x y => ∃ v ∈ sites, s v x y) a b) :
    IsUnit (poissonOp (𝕜 := 𝕜) μ s sites + meanProj μ) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · funext ω; exact (IsEmpty.false ω).elim
  rw [LinearMap.add_apply] at hg
  -- the mean of `g` vanishes
  have hmean : ∑ ω, (μ ω : 𝕜) * g ω = 0 := by
    have h1 := congrArg (fun F : Ω → 𝕜 => ∑ ω, (μ ω : 𝕜) * F ω) hg
    simp only [Pi.add_apply, Pi.zero_apply, mul_add, Finset.sum_add_distrib, mul_zero,
      Finset.sum_const_zero] at h1
    rw [sum_mul_poissonOp hμ hs, sum_mul_meanProj hμ, zero_add] at h1
    exact h1
  have hP0 : meanProj μ g = 0 := by
    funext ω; rw [meanProj_apply, hmean, mul_zero]; rfl
  rw [hP0, add_zero] at hg
  have hc := const_of_poissonOp_eq_zero hμ hs hconn hg
  have ω₀ : Ω := hΩ.some
  have hg0 : g ω₀ = 0 := by
    have : ∑ ω, (μ ω : 𝕜) * g ω = (∑ ω, (μ ω : 𝕜)) * g ω₀ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by rw [hc ω ω₀]
    rw [this] at hmean
    exact (mul_eq_zero.mp hmean).resolve_left (sum_mu_ne_zero hμ)
  funext ω; rw [hc ω ω₀, hg0]; rfl

/-- **POISSON-INV** (frozen target). Source, `words.md` §2: "solve `Σ_{v∈B}(I−P_v)g_B = (I−P_B)h` on its
conditional mean-zero space, omitting pinned sites. The operator is positive definite there by
connectivity of flips"; `projection.md` §1.1: "inverting the sum of `I−P_z` on the conditional
mean-zero space as in (W4)".

For positive weights, site equivalences and a connected flip graph, the fixed solver
`poissonSolve` inverts `Σ_v (I − P_v)` on `μ`-mean-zero functions, with a mean-zero solution. -/
theorem poisson_inv {μ : Ω → ℝ} {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)]
    {sites : Finset V} (hμ : ∀ ω, 0 < μ ω) (hs : ∀ v ∈ sites, Equivalence (s v))
    (hconn : ∀ a b : Ω, Relation.ReflTransGen (fun x y => ∃ v ∈ sites, s v x y) a b)
    (h : Ω → 𝕜) (hh : ∑ ω, (μ ω : 𝕜) * h ω = 0) :
    poissonOp μ s sites (poissonSolve μ s sites h) = h ∧
      ∑ ω, (μ ω : 𝕜) * poissonSolve μ s sites h ω = 0 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨funext fun ω => (IsEmpty.false ω).elim, by simp⟩
  set T := poissonOp (𝕜 := 𝕜) μ s sites
  set P0 := meanProj (𝕜 := 𝕜) μ
  have hU := isUnit_poissonOp_add_meanProj (𝕜 := 𝕜) hμ hs hconn
  set g := poissonSolve μ s sites h with hgdef
  have hTg : (T + P0) g = h := by
    have := Ring.mul_inverse_cancel (T + P0) hU
    have e := LinearMap.congr_fun this h
    simpa [poissonSolve, hgdef] using e
  have hmean : ∑ ω, (μ ω : 𝕜) * g ω = 0 := by
    have h1 := congrArg (fun F : Ω → 𝕜 => ∑ ω, (μ ω : 𝕜) * F ω) hTg
    simp only [LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1
    rw [sum_mul_poissonOp hμ hs, sum_mul_meanProj hμ, zero_add, hh] at h1
    exact h1
  have hP0 : P0 g = 0 := by
    funext ω; simp only [P0]; rw [meanProj_apply, hmean, mul_zero]; rfl
  refine ⟨?_, hmean⟩
  rw [LinearMap.add_apply, hP0, add_zero] at hTg
  exact hTg

/-- The bound: `‖poissonSolve h‖ ≤ poissonConst · ‖h‖` (sup norms; "bounded linear maps on finitely
many assignments", `projection.md` §1.1). -/
theorem norm_poissonSolve_le (μ : Ω → ℝ) (s : V → Ω → Ω → Prop) [∀ v, DecidableRel (s v)]
    (sites : Finset V) (h : Ω → 𝕜) :
    ‖poissonSolve μ s sites h‖ ≤ poissonConst (𝕜 := 𝕜) μ s sites * ‖h‖ :=
  (LinearMap.toContinuousLinearMap (poissonSolve (𝕜 := 𝕜) μ s sites)).le_opNorm h

end Generic

/-! ### The hard-core instance (consumer forms of (K1) and (W4)) -/

section HardCore

variable {V 𝕜 : Type*} [DecidableEq V] [RCLike 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Configurations: independent subsets of the free site set `S` (pins are encoded by deleting
sites: a vacant pin is absent, an occupied pin deletes its neighbours). -/
abbrev hcΩ (S : Finset V) : Type _ := {I : Finset V // I ∈ indepSets G S}

/-- Hard-core weight with per-site activities: `∏_{v ∈ I} λ_v`. -/
noncomputable def hcWt (S : Finset V) (lam : V → ℝ) (I : hcΩ G S) : ℝ := ∏ v ∈ I.1, lam v

/-- "Agree off `v`". -/
def hcAgree (S : Finset V) (v : V) (I J : hcΩ G S) : Prop := I.1.erase v = J.1.erase v

instance (S : Finset V) (v : V) : DecidableRel (hcAgree G S v) := fun I J => by
  unfold hcAgree; infer_instance

/-- `D_v = σ_v − λ_v/(1+λ_v) ∏_{w∼v} V_w` (`projection.md` §1, with per-site activity `λ_v`). -/
noncomputable def hcD (lam : V → ℝ) (v : V) (I : Finset V) : ℝ :=
  (if v ∈ I then 1 else 0) - lam v / (1 + lam v) * (if ∀ w ∈ I, ¬ G.Adj v w then 1 else 0)

/-- Extension of `g` by zero to all subsets ("using zero when an occupied neighbor forbids a flip"). -/
noncomputable def gExt {S : Finset V} (g : hcΩ G S → 𝕜) (J : Finset V) : 𝕜 :=
  if h : J ∈ indepSets G S then g ⟨J, h⟩ else 0

omit [DecidableEq V] in
theorem mem_indepSets_iff {S I : Finset V} : I ∈ indepSets G S ↔ I ⊆ S ∧ IsIndep G I := by
  unfold indepSets; simp

omit [DecidableEq V] in
theorem hcWt_pos {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) (I : hcΩ G S) :
    0 < hcWt G S lam I :=
  Finset.prod_pos fun v hv => hlam v (((mem_indepSets_iff G).1 I.2).1 hv)

theorem hcAgree_equiv (S : Finset V) (v : V) : Equivalence (hcAgree G S v) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The `hcAgree v`-class of `I` is `{I∖v} ∪ {I∖v ∪ {v}}` (the second only when feasible). -/
theorem hc_cls_sum {S : Finset V} {v : V} (I : hcΩ G S) (F : Finset V → 𝕜) :
    ∑ J ∈ cls (hcAgree G S) v I, F J.1 =
      F (I.1.erase v) + (if insert v (I.1.erase v) ∈ indepSets G S then
        F (insert v (I.1.erase v)) else 0) := by
  classical
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff G).1 I.2
  set I0 := I.1.erase v with hI0def
  have hv0 : v ∉ I0 := Finset.notMem_erase v I.1
  have hI0 : I0 ∈ indepSets G S :=
    (mem_indepSets_iff G).2 ⟨(Finset.erase_subset _ _).trans hIS, fun a ha b hb =>
      hII a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
  have hne : I0 ≠ insert v I0 := fun h => hv0 (h ▸ Finset.mem_insert_self v I0)
  have hidem : I0 = I0.erase v := by rw [hI0def, Finset.erase_idem]
  rw [cls, Finset.sum_filter]
  have e1 : (∑ J : hcΩ G S, if hcAgree G S v I J then F J.1 else 0) =
      ∑ J ∈ indepSets G S, if I0 = J.erase v then F J else 0 :=
    Finset.sum_coe_sort (indepSets G S) (fun J => if I0 = J.erase v then F J else 0)
  rw [e1, ← Finset.sum_filter]
  have hfil : (indepSets G S).filter (fun J => I0 = J.erase v) =
      if insert v I0 ∈ indepSets G S then {I0, insert v I0} else {I0} := by
    ext J
    simp only [Finset.mem_filter]
    split_ifs with h1
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hJe⟩
        by_cases hvJ : v ∈ J
        · right; rw [hJe, Finset.insert_erase hvJ]
        · left; rw [hJe, Finset.erase_eq_of_notMem hvJ]
      · rintro (rfl | rfl)
        · exact ⟨hI0, hidem⟩
        · exact ⟨h1, (Finset.erase_insert hv0).symm⟩
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hJ, hJe⟩
        by_cases hvJ : v ∈ J
        · exfalso; apply h1
          have : J = insert v I0 := by rw [hJe, Finset.insert_erase hvJ]
          rw [← this]; exact hJ
        · rw [hJe, Finset.erase_eq_of_notMem hvJ]
      · rintro rfl; exact ⟨hI0, hidem⟩
  rw [hfil]
  split_ifs with h1
  · rw [Finset.sum_pair hne]
  · rw [Finset.sum_singleton, add_zero]

/-- **HC-FLIP** (proved). Source, `projection.md` §1.1: "For `P_z` given all other spins,
`(I−P_z)h = D_z(h(1)−h(0))`, using zero when an occupied neighbor forbids a flip." -/
theorem hc_flip {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) {v : V} (hv : v ∈ S)
    (g : hcΩ G S → 𝕜) (I : hcΩ G S) :
    g I - condExp (hcWt G S lam) (hcAgree G S) v g I =
      (hcD G lam v I.1 : 𝕜) * (gExt G g (insert v (I.1.erase v)) - gExt G g (I.1.erase v)) := by
  classical
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff G).1 I.2
  set I0 := I.1.erase v with hI0def
  have hv0 : v ∉ I0 := Finset.notMem_erase v I.1
  set p : 𝕜 := ∏ w ∈ I0, (lam w : 𝕜) with hpdef
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw =>
    RCLike.ofReal_ne_zero.2 (hlam w (hIS (Finset.mem_of_mem_erase hw))).ne'
  have hlv : 0 < lam v := hlam v hv
  have h1l : (1 + (lam v : 𝕜)) ≠ 0 := by
    have : (1 + lam v : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hwt : ∀ J : hcΩ G S, (hcWt G S lam J : 𝕜) = ∏ w ∈ J.1, (lam w : 𝕜) := fun J => by
    simp [hcWt]
  have hgJ : ∀ J : hcΩ G S, g J = gExt G g J.1 := fun J => by simp [gExt, J.2]
  have hprod1 : ∏ w ∈ insert v I0, (lam w : 𝕜) = (lam v : 𝕜) * p := Finset.prod_insert hv0
  have hsum1 : ∑ J ∈ cls (hcAgree G S) v I, (hcWt G S lam J : 𝕜) =
      p + (if insert v I0 ∈ indepSets G S then (lam v : 𝕜) * p else 0) := by
    simp_rw [hwt]
    rw [hc_cls_sum G I (fun K => ∏ w ∈ K, (lam w : 𝕜)), hprod1]
  have hsum2 : ∑ J ∈ cls (hcAgree G S) v I, (hcWt G S lam J : 𝕜) * g J =
      p * gExt G g I0 + (if insert v I0 ∈ indepSets G S then
        (lam v : 𝕜) * p * gExt G g (insert v I0) else 0) := by
    simp_rw [hwt, hgJ]
    rw [hc_cls_sum G I (fun K => (∏ w ∈ K, (lam w : 𝕜)) * gExt G g K), hprod1]
  rw [condExp_apply, hsum1, hsum2]
  unfold hcD
  by_cases hvI : v ∈ I.1
  · have hI1eq : insert v I0 = I.1 := Finset.insert_erase hvI
    have hfeas : insert v I0 ∈ indepSets G S := hI1eq ▸ I.2
    have hnbr : ∀ w ∈ I.1, ¬ G.Adj v w := fun w hw => hII v hvI w hw
    rw [if_pos hfeas, if_pos hfeas, if_pos hvI, if_pos hnbr, hgJ I, ← hI1eq]
    push_cast
    field_simp
    ring
  · have hI0eq : I0 = I.1 := Finset.erase_eq_of_notMem hvI
    rw [if_neg hvI, hgJ I, ← hI0eq]
    by_cases hfeas : insert v I0 ∈ indepSets G S
    · have hnbr : ∀ w ∈ I0, ¬ G.Adj v w := by
        intro w hw hadj
        exact ((mem_indepSets_iff G).1 hfeas).2 v (Finset.mem_insert_self v I0) w
          (Finset.mem_insert_of_mem hw) hadj
      rw [if_pos hfeas, if_pos hfeas, if_pos hnbr]
      push_cast
      field_simp
      ring
    · have hnbr : ¬ ∀ w ∈ I0, ¬ G.Adj v w := by
        intro hn
        apply hfeas
        refine (mem_indepSets_iff G).2 ⟨Finset.insert_subset hv (hI0eq ▸ hIS), ?_⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact G.irrefl hxy
          · exact hn y hy' hxy
        · rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact hn x hx' hxy.symm
          · exact hII x (hI0eq ▸ hx') y (hI0eq ▸ hy') hxy
      rw [if_neg hfeas, if_neg hfeas, if_neg hnbr]
      simp only [add_zero]
      field_simp
      push_cast
      ring

/-- **HC-CONN** (proved). Source, `words.md` §2: "connectivity of flips"; "The graph of feasible flips
has Hamming distance as its metric by removing occupations before adding them." -/
theorem hc_conn (S : Finset V) (a b : hcΩ G S) :
    Relation.ReflTransGen (fun x y => ∃ v ∈ S, hcAgree G S v x y) a b := by
  set R : hcΩ G S → hcΩ G S → Prop := fun x y => ∃ v ∈ S, hcAgree G S v x y
  have he : (∅ : Finset V) ∈ indepSets G S :=
    (mem_indepSets_iff G).2 ⟨Finset.empty_subset _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  set e : hcΩ G S := ⟨∅, he⟩
  have key : ∀ n : ℕ, ∀ x : hcΩ G S, x.1.card = n →
      Relation.ReflTransGen R x e ∧ Relation.ReflTransGen R e x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have : x = e := Subtype.ext (Finset.card_eq_zero.mp hx)
      subst this
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro x hx
      obtain ⟨v, hv⟩ : x.1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨hxS, hxI⟩ := (mem_indepSets_iff G).1 x.2
      have hmem : x.1.erase v ∈ indepSets G S :=
        (mem_indepSets_iff G).2 ⟨(Finset.erase_subset _ _).trans hxS, fun a ha b hb =>
          hxI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
      set x' : hcΩ G S := ⟨x.1.erase v, hmem⟩
      have hcard : x'.1.card = k := by
        simp only [x', Finset.card_erase_of_mem hv, hx]; rfl
      have hR : R x x' := ⟨v, hxS hv, by simp [hcAgree, x']⟩
      have hR' : R x' x := ⟨v, hxS hv, by simp [hcAgree, x']⟩
      obtain ⟨h1, h2⟩ := ih x' hcard
      exact ⟨Relation.ReflTransGen.head hR h1, h2.tail hR'⟩
  exact ((key _ a rfl).1).trans ((key _ b rfl).2)

/-- **Consumer form of (K1)/(W4)** (proved from `poisson_inv`, HC-FLIP, HC-CONN): every mean-zero `W`
is a sum of single-site centered residuals `D_v · c_v` with coefficients
`c_v = g(v←1) − g(v←0)` omitting `σ_v`, `g = poissonSolve W`. -/
theorem hc_poisson_expansion {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v)
    (W : hcΩ G S → 𝕜) (hW : ∑ I, (hcWt G S lam I : 𝕜) * W I = 0) (I : hcΩ G S) :
    W I = ∑ v ∈ S, (hcD G lam v I.1 : 𝕜) *
      (gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (insert v (I.1.erase v)) -
        gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (I.1.erase v)) := by
  obtain ⟨hT, -⟩ := poisson_inv (hcWt_pos G hlam) (fun v _ => hcAgree_equiv G S v)
    (hc_conn G S) W hW
  conv_lhs => rw [← hT]
  rw [poissonOp_apply]
  exact Finset.sum_congr rfl fun v hv => hc_flip G hlam hv _ I

end HardCore

end CritFPTAS.SCAn.Poisson
