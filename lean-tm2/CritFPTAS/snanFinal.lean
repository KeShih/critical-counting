import CritFPTAS.SCAnA20
import CritFPTAS.SCAnDanskin
import CritFPTAS.snan1_piTransport
import CritFPTAS.snan2_piTransportConst
import CritFPTAS.snan3_hcRelabel
import CritFPTAS.snan4_hcUniform
import CritFPTAS.snan5_hcExpansionUniform
import CritFPTAS.snan6_mvholFPS

/-!
# `snan` assembly (round 1): the six additive statements, proved from the node files

Obligation `snan` (spin-core shared analysis nodes MVHOL, POISSON-INV, DANSKIN, A20-fin), round 1.
Design log: `formalization/reports/SCAN-design.md` §11 (plan §11.3–§11.4, round log §11.8).

This is the **assembly file**. It restates, **verbatim and under the same names**, the six frozen
statements of `CritFPTAS/SCAnAddStmt.lean` (frozen copy
`frozen/snan/SCAnAddStmt.lean`, SHA-256
`c57504cc703d07e5e0fa12fe40fc71648cecf0919795fbc4848c03d32f2a5855`), and proves each one by
applying its node theorem `<name>_node` from the node file `CritFPTAS/snanN_*.lean`. Each node's
`may_assume` hypothesis is an instance of an earlier frozen statement and is discharged by that
statement, proved earlier in this file (topological order of the acyclic assumption graph):

```
PI-TR  ←  PI-TRC  ←  HC-RELABEL  ←  HC-UNIF  ←  HC-EXP-UNIF        MV-E (independent)
```

| Node | Frozen statement (proved here) | Node theorem (file) | Hypothesis discharged by |
|---|---|---|---|
| PI-TR | `Poisson.poissonSolve_transport` | `poissonSolve_transport_node` (`snan1_piTransport`) | — |
| PI-TRC | `Poisson.poissonConst_transport` | `poissonConst_transport_node` (`snan2_piTransportConst`) | `poissonSolve_transport` |
| HC-RELABEL | `Poisson.hc_poissonConst_relabel` | `hc_poissonConst_relabel_node` (`snan3_hcRelabel`) | `poissonConst_transport` |
| HC-UNIF | `Poisson.hc_poissonConst_uniform` | `hc_poissonConst_uniform_node` (`snan4_hcUniform`) | `hc_poissonConst_relabel` |
| HC-EXP-UNIF | `Poisson.hc_poisson_expansion_uniform` | `hc_poisson_expansion_uniform_node` (`snan5_hcExpansionUniform`) | `hc_poissonConst_uniform` |
| MV-E | `MVHol.mvhol_hasFPowerSeriesOnBall` | `mvhol_hasFPowerSeriesOnBall_node` (`snan6_mvholFPS`) | — |

The round-0 targets of `snan` are proved in the imported modules and are not restated:
`CritFPTAS.SCAn.A20.a20_fin`, `…A20.a20_mem_convexHull` (`SCAnA20`), `…Danskin.danskin`
(`SCAnDanskin`), `…Poisson.poisson_inv`, `…Poisson.hc_poisson_expansion`,
`…Poisson.norm_poissonSolve_le` (`SCAnPoisson`), `…MVHol.mvhol_analyticOnNhd`,
`…MVHol.mvhol_c2_bounds`, `…MVHol.mvhol_taylor`, `…MVHol.mvhol_block_coeffs` (`SCAnMVHol`).
The closure of this module therefore contains the whole obligation; it is the single module
to splice (design log §10). **Never import `CritFPTAS.SCAnAddStmt` together with this file**: it
declares the same names as unproved stubs.

No new definitions. Every object is a fully proved definition of `SCAnPoisson.lean`
(`poissonSolve`, `poissonConst`, `poissonOp`, `hcΩ`, `hcWt`, `hcAgree`, `hcD`, `gExt`) or of
`SCAnMVHol.lean` (`mvTaylor`). No hypothesis remains beyond those in the frozen statements.

## Sources

* `proof/words.md` §2, proof of (W4): "For fixed exterior of a block solve
  `Σ_{v∈B}(I−P_v)g_B = (I−P_B)h` on its conditional mean-zero space, omitting pinned sites. The
  operator is positive definite there by connectivity of flips, and the bounded blocks have
  finitely many possible systems. The right side is bounded by `C‖W‖_∞` by the Lipschitz
  estimate."
* `proof/projection.md` §1.1, end of the proof of (K1): "Expand it as a sum of single-site
  centered residuals by inverting the sum of `I−P_z` on the conditional mean-zero space as in
  (W4). The strict interior conditional law is independent of the shell probabilities. … This
  gives the required omissions and bounded linear maps on finitely many assignments."
* `proof/shortening.md` §4: "Coefficients of total order `l` on a regular block cost at most
  `C^{1+l}` by Cauchy's estimate in the fixed polydisc … This uses the power series with a fixed
  child order."

## Status

All six statements proved, with no unproved declaration in the closure. `#print axioms` is
`propext, Classical.choice, Quot.sound` for each (scratch check
`scratch/snan/SCAnConsumers2.lean`).

Statement identity (design log §11.8): the six headers are textually identical to the frozen
file (comments stripped). The elaborated types of the five `Poisson` statements are identical
to those of the frozen file (`pp.all` and `repr`, up to hygienic binder names). For MV-E the
elaborated type differs only in the instance path for `NormedCommRing ℂ`: this file's larger
import closure (through `SCAnA20`/`SCAnDanskin`) contains `Mathlib.Analysis.CStarAlgebra.Classes`,
so elaboration picks `CommCStarAlgebra.toNormedCommRing` instead of
`NormedField.toNormedCommRing`. The kernel accepts the frozen elaborated type as the type of
this theorem (`scratch/snan/asm/FrozenKernelCheck.lean`), so the
two types are definitionally equal.
-/

universe u

namespace CritFPTAS.SCAn.Poisson

open Finset

/-! ### ADD-1: transport of a finite system (generic) -/

section Transport

/-- **PI-TR** (frozen; proved). Source, `words.md` §2: "the bounded blocks have finitely many
possible systems". This node is the relabelling step that lets one constant serve isomorphic
systems.

Relabel a finite system `(Ω, μ, s, sites)` along a bijection `e : Ω ≃ Ω'` of configurations and
an embedding `τ : V ↪ V'` of sites, with `μ' ∘ e = μ` and `s' (τ v)` matching `s v` along `e` at
every site in `sites`. Then the fixed solver commutes with the relabelling:
`(poissonSolve μ' s' (sites.map τ) h) ∘ e = poissonSolve μ s sites (h ∘ e)`.

Proof: the node theorem `poissonSolve_transport_node`
(`CritFPTAS/snan1_piTransport.lean`). -/
theorem poissonSolve_transport {𝕜 Ω Ω' V V' : Type*} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']
    {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) (h : Ω' → 𝕜) (ω : Ω) :
    poissonSolve μ' s' (sites.map τ) h (e ω) = poissonSolve μ s sites (fun x => h (e x)) ω :=
  poissonSolve_transport_node e τ hμ hs h ω

/-- **PI-TRC** (frozen; proved). Source, `words.md` §2: "the bounded blocks have finitely many
possible systems"; `projection.md` §1.1: "bounded linear maps on finitely many assignments".

Under the relabelling of PI-TR, the solver's operator norm (sup norms) is unchanged.

Proof: the node theorem `poissonConst_transport_node`
(`CritFPTAS/snan2_piTransportConst.lean`); its hypothesis is discharged by
`poissonSolve_transport` (above). -/
theorem poissonConst_transport {𝕜 Ω Ω' V V' : Type*} [RCLike 𝕜] [Fintype Ω] [Fintype Ω']
    {μ : Ω → ℝ} {μ' : Ω' → ℝ} {s : V → Ω → Ω → Prop}
    {s' : V' → Ω' → Ω' → Prop} [∀ v, DecidableRel (s v)] [∀ v, DecidableRel (s' v)]
    {sites : Finset V} (e : Ω ≃ Ω') (τ : V ↪ V') (hμ : ∀ ω, μ' (e ω) = μ ω)
    (hs : ∀ v ∈ sites, ∀ a b, s' (τ v) (e a) (e b) ↔ s v a b) :
    poissonConst (𝕜 := 𝕜) μ' s' (sites.map τ) = poissonConst (𝕜 := 𝕜) μ s sites :=
  poissonConst_transport_node e τ (fun h ω => poissonSolve_transport e τ hμ hs h ω)

end Transport

/-! ### ADD-1: the hard-core instance, uniformly over finitely many systems -/

section HardCoreUniform

/-- **HC-RELABEL** (frozen; proved). Source, `words.md` §2: "the bounded blocks have finitely many
possible systems".

A hard-core system `(G, S, λ)` (pins by deletion) has the same Poisson constant as its copy on
`Fin m`: given an enumeration `τ : Fin m ↪ V` with image `S`, take any graph `H` on `Fin m` with
`H.Adj i j ↔ G.Adj (τ i) (τ j)` and activities `λ ∘ τ`.

Proof: the node theorem `hc_poissonConst_relabel_node`
(`CritFPTAS/snan3_hcRelabel.lean`); its hypothesis is discharged by
`poissonConst_transport` (above). -/
theorem hc_poissonConst_relabel {𝕜 V : Type*} [RCLike 𝕜] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (lam : V → ℝ) {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (τ : Fin m ↪ V) (hτ : Finset.univ.map τ = S)
    (hH : ∀ i j, H.Adj i j ↔ G.Adj (τ i) (τ j)) :
    poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S =
      poissonConst (𝕜 := 𝕜) (hcWt H Finset.univ (fun i => lam (τ i))) (hcAgree H Finset.univ)
        Finset.univ :=
  hc_poissonConst_relabel_node G S lam H τ hτ hH
    (fun e hμ hs => poissonConst_transport (μ' := hcWt G S lam) e τ hμ hs)

/-- **HC-UNIF** (frozen; proved). Source, `words.md` §2: "The operator is positive definite there by
connectivity of flips, and the bounded blocks have finitely many possible systems";
`projection.md` §1.1: "bounded linear maps on finitely many assignments".

For every finite set `Λ` of activities and every size bound `k` there is one constant `C`. It
bounds the Poisson constant of every hard-core system with at most `k` free sites and activities
in `Λ`, on any vertex type and any graph.

Proof: the node theorem `hc_poissonConst_uniform_node`
(`CritFPTAS/snan4_hcUniform.lean`); its hypothesis is discharged by
`hc_poissonConst_relabel` (above). -/
theorem hc_poissonConst_uniform {𝕜 : Type*} [RCLike 𝕜] (Λ : Finset ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (lam : V → ℝ), S.card ≤ k → (∀ v ∈ S, lam v ∈ Λ) →
        poissonConst (𝕜 := 𝕜) (hcWt G S lam) (hcAgree G S) S ≤ C :=
  hc_poissonConst_uniform_node Λ k
    (fun _ _ G _ S lam _ H _ τ hτ hH => hc_poissonConst_relabel G S lam H τ hτ hH)

/-- **HC-EXP-UNIF** (frozen; proved; consumer form of (W4) and (K1)). Source, `words.md` §2: "For
fixed exterior of a block solve `Σ_{v∈B}(I−P_v)g_B = (I−P_B)h` on its conditional mean-zero space,
omitting pinned sites. The operator is positive definite there by connectivity of flips, and the
bounded blocks have finitely many possible systems"; `projection.md` §1.1: "Expand it as a sum of
single-site centered residuals by inverting the sum of `I−P_z` on the conditional mean-zero space
as in (W4). … This gives the required omissions and bounded linear maps on finitely many
assignments."

For positive activities in a finite set `Λ` and size bound `k` there is one constant `C`. On every
hard-core system with at most `k` free sites and activities in `Λ`, every mean-zero `W` satisfies
the following, with `g = poissonSolve W`:
(i) `Σ_v (I − P_v) g = W` (the (W4) form);
(ii) `W = Σ_v D_v (g(v←1) − g(v←0))` (the (K1) form; the coefficient omits `σ_v`);
(iii) `‖g‖ ≤ C‖W‖`;
(iv) `‖gExt g J‖ ≤ C‖W‖` for every `J` (the bound on the coefficients).

Pins are encoded by deletion. The bridge to the source `D_z`, whose product runs over all graph
neighbours, is a consumer obligation (design log §2.3).

Proof: the node theorem `hc_poisson_expansion_uniform_node`
(`CritFPTAS/snan5_hcExpansionUniform.lean`); its hypothesis is discharged by
`hc_poissonConst_uniform` (above). -/
theorem hc_poisson_expansion_uniform {𝕜 : Type*} [RCLike 𝕜] (Λ : Finset ℝ)
    (hΛ : ∀ a ∈ Λ, 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (lam : V → ℝ), S.card ≤ k → (∀ v ∈ S, lam v ∈ Λ) →
      ∀ W : hcΩ G S → 𝕜, ∑ I, (hcWt G S lam I : 𝕜) * W I = 0 →
        poissonOp (hcWt G S lam) (hcAgree G S) S
            (poissonSolve (hcWt G S lam) (hcAgree G S) S W) = W ∧
        (∀ I : hcΩ G S, W I = ∑ v ∈ S, (hcD G lam v I.1 : 𝕜) *
          (gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (insert v (I.1.erase v)) -
            gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) (I.1.erase v))) ∧
        ‖poissonSolve (hcWt G S lam) (hcAgree G S) S W‖ ≤ C * ‖W‖ ∧
        ∀ J : Finset V, ‖gExt G (poissonSolve (hcWt G S lam) (hcAgree G S) S W) J‖ ≤ C * ‖W‖ :=
  hc_poisson_expansion_uniform_node Λ hΛ k (hc_poissonConst_uniform Λ k)

end HardCoreUniform

end CritFPTAS.SCAn.Poisson

namespace CritFPTAS.SCAn.MVHol

/-! ### ADD-2: composition-ready form of MVHOL -/

/-- **MV-E** (frozen; proved). Source, `shortening.md` §4: "Coefficients of total order `l` on a
regular block cost at most `C^{1+l}` by Cauchy's estimate in the fixed polydisc … This uses the
power series with a fixed child order"; and (Z5) "the recursion is holomorphic". Design log J5:
"`HasFPowerSeriesOnBall` at radius `R/3` follows from the two conjuncts [of `mvhol_taylor`]".

A function holomorphic and bounded by `K` on the polydisc `ball c R` has its Taylor series
`mvTaylor f c` as a power series on the ball of radius `R/3`. This is the form Mathlib's
composition of power series uses.

Proof: the node theorem `mvhol_hasFPowerSeriesOnBall_node`
(`CritFPTAS/snan6_mvholFPS.lean`). -/
theorem mvhol_hasFPowerSeriesOnBall {N : ℕ} {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ} {R K : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hK : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ K) :
    HasFPowerSeriesOnBall f (mvTaylor f c) c (ENNReal.ofReal (R / 3)) :=
  mvhol_hasFPowerSeriesOnBall_node hR hf hK

end CritFPTAS.SCAn.MVHol
