import CritFPTAS.SCCubeDefsDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# sncube round-1 node CUBE-JAC: `cube_jac_zero_node`

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (node 4, may_assume `cube_ibp`,
`piola`, `cof_face`).  Frozen statement: `SCCubeDet.lean:114` (`CritFPTAS.SCCube.cube_jac_zero`).

Source (`proof/projection.md:167`, quoted in the frozen docstring): "Each nonconstant minor is the
divergence, over its selected coordinates, of the first row's displacement times its cofactors.
Derivatives of the cofactors cancel by equality of mixed derivatives and antisymmetry. On the face
of the first coordinate the displacement component vanishes. On a different selected face the
cofactor includes a row of tangential derivatives of that face's component, all zero. The integral
assertion follows by integration by parts."

Proof.  Pick a row `i₀`.  With `M v = [∂_{σ l} F_k(v)]` and the flux `G_j = F_{i₀} · adj(M)_{j,i₀}`,
the product rule along coordinate lines (`pderiv_mul`) and the Laplace expansion along row `i₀`
(`Matrix.det_eq_sum_mul_adjugate_row`) give `Σ_j ∂_{σ j} G_j = det M + F_{i₀} Σ_j ∂_{σ j}
adj(M)_{j,i₀} = det M` (PIOLA, hypothesis `h_piola`).  Each `G_j` is `C¹` (the adjugate entry is the
determinant of `M.updateRow i₀ (Pi.single j 1)`, a polynomial in the `C¹` entries, `contDiff_det`)
and vanishes on the faces `u_{σ j} ∈ {0,1}` of the cube (`j = i₀`: `hface`; `j ≠ i₀`: COF-FACE,
hypothesis `h_cof`).  Hence `∫ det M = Σ_j ∫ ∂_{σ j} G_j = 0` (CUBE-IBP, hypothesis `h_ibp`).

Contents.  Helpers (namespace `CritFPTAS.SCCube.N_cube_jac_zero`): `contDiff_det`, `pderiv_eq_fun`,
`contDiff_pderiv`, `continuous_pderiv_one`, `pderiv_mul`, `jacM`, `cofA`, `fluxG`,
`contDiff_cofA`, `contDiff_fluxG`, `fluxG_face`, `det_eq_sum_pderiv_fluxG`.  Node: `cube_jac_zero_node` (template
signature of `frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`).  Also
`cube_jac_zero_proof`: the frozen statement of `cube_jac_zero`, verbatim, under the three frozen
statements `cube_ibp`, `piola`, `cof_face` (fully quantified, as explicit hypotheses).  Checked
(scratch `scratch/sncube/cjz/`): the type of `cube_jac_zero_node` equals the template's;
`cube_jac_zero_proof @cube_ibp @piola @cof_face` has exactly (`Expr` equality) the type of the frozen
`cube_jac_zero` (the binders of `cube_jac_zero_proof` themselves agree with the frozen statements
up to universe-level normalization, `max (u+1) 1 = u+1`, an artefact of explicit universe names).

Reused: Mathlib `Matrix.det_eq_sum_mul_adjugate_row`, `Matrix.adjugate_apply`,
`Matrix.updateRow_apply`, `Matrix.det_apply'`, `ContDiff.sum`, `contDiff_prod`,
`ContDiff.fderiv_right`, `ContDiff.clm_apply`, `ContDiff.continuous_fderiv`, `ContDiff.mul`,
`hasDerivAt_update`, `deriv_mul`, `Function.update_eq_self`, `integral_finsetSum`,
`Continuous.integrableOn_Icc`; `CritFPTAS.SCCube.pderiv_eq_fderiv` (SCCubeDefsDet).
Complete (no placeholders); imports only the complete module `SCCubeDefsDet` and Mathlib.  The
template binder `hσ` is unused (injectivity enters only through `h_cof`); its lint is silenced.
-/

namespace CritFPTAS.SCCube

open Finset MeasureTheory

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

namespace N_cube_jac_zero

/-- Determinants of matrices with `C^k` entries are `C^k` (Leibniz formula). -/
theorem contDiff_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type*} [Fintype n]
    [DecidableEq n] {k : WithTop ℕ∞} (N : E → Matrix n n ℂ)
    (h : ∀ a b, ContDiff ℝ k fun v => N v a b) :
    ContDiff ℝ k fun v => (N v).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun π _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

/-- For a differentiable `F`, `pderiv F e` is the function `v ↦ DF(v) e_e`. -/
theorem pderiv_eq_fun {F : (Q → ℝ) → ℂ} (hF : Differentiable ℝ F) (e : Q) :
    pderiv F e = fun v => fderiv ℝ F v (Pi.single e 1) :=
  funext fun v => pderiv_eq_fderiv (hF v) e

/-- Partial derivatives of `C²` functions are `C¹`. -/
theorem contDiff_pderiv {F : (Q → ℝ) → ℂ} (hF : ContDiff ℝ 2 F) (e : Q) :
    ContDiff ℝ 1 (pderiv F e) := by
  rw [pderiv_eq_fun (hF.differentiable (by norm_num)) e]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Partial derivatives of `C¹` functions are continuous. -/
theorem continuous_pderiv_one {F : (Q → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) (e : Q) :
    Continuous (pderiv F e) := by
  rw [pderiv_eq_fun (hF.differentiable (by norm_num)) e]
  exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The product rule for partial derivatives. -/
theorem pderiv_mul {f g : (Q → ℝ) → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : Q) (u : Q → ℝ) :
    pderiv (fun v => f v * g v) e u = pderiv f e u * g u + f u * pderiv g e u := by
  have hupd : Differentiable ℝ (fun x : ℝ => Function.update u e x) :=
    fun x => (hasDerivAt_update u e x).differentiableAt
  have hc : DifferentiableAt ℝ (fun x : ℝ => f (Function.update u e x)) (u e) :=
    (hf.comp hupd) (u e)
  have hd : DifferentiableAt ℝ (fun x : ℝ => g (Function.update u e x)) (u e) :=
    (hg.comp hupd) (u e)
  simp only [pderiv]
  rw [deriv_fun_mul hc hd, Function.update_eq_self]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The Jacobian-type matrix `M(v) = [∂_{σ l} F_k(v)]_{k,l}`. -/
noncomputable def jacM (F : J → (Q → ℝ) → ℂ) (σ : J → Q) (v : Q → ℝ) : Matrix J J ℂ :=
  Matrix.of fun k l => pderiv (F k) (σ l) v

/-- The cofactor `adj(M)_{j,i₀}` as a function of the point. -/
noncomputable def cofA (F : J → (Q → ℝ) → ℂ) (σ : J → Q) (i₀ j : J) (v : Q → ℝ) : ℂ :=
  (jacM F σ v).adjugate j i₀

/-- The flux `G_j = F_{i₀} · adj(M)_{j,i₀}` ("the first row's displacement times its cofactors"). -/
noncomputable def fluxG (F : J → (Q → ℝ) → ℂ) (σ : J → Q) (i₀ j : J) (v : Q → ℝ) : ℂ :=
  F i₀ v * cofA F σ i₀ j v

/-- The cofactor entries of `M` are `C¹` when the `F_k` are `C²`. -/
theorem contDiff_cofA (σ : J → Q) (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i))
    (i₀ j : J) : ContDiff ℝ 1 (cofA F σ i₀ j) := by
  have h : cofA F σ i₀ j = fun v => ((jacM F σ v).updateRow i₀ (Pi.single j 1)).det :=
    funext fun v => Matrix.adjugate_apply _ _ _
  rw [h]
  refine contDiff_det _ fun a b => ?_
  by_cases ha : a = i₀
  · simp only [Matrix.updateRow_apply, if_pos ha]
    exact contDiff_const
  · simp only [Matrix.updateRow_apply, if_neg ha, jacM, Matrix.of_apply]
    exact contDiff_pderiv (hF a) (σ b)

/-- The fluxes are `C¹`. -/
theorem contDiff_fluxG (σ : J → Q) (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i))
    (i₀ j : J) : ContDiff ℝ 1 (fluxG F σ i₀ j) :=
  ((hF i₀).of_le (by norm_num)).mul (contDiff_cofA σ F hF i₀ j)

omit [Fintype Q] in
/-- The flux `G_j` vanishes on the faces `u_{σ j} ∈ {0,1}` of the cube: for `j = i₀` because
`F_{i₀}` does, for `j ≠ i₀` because the cofactor does (COF-FACE). -/
theorem fluxG_face (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0) (i₀ : J)
    (h_cof : ∀ (i₀ j : J), j ≠ i₀ → ∀ u : Q → ℝ, u ∈ unitCube Q →
      (u (σ j) = 0 ∨ u (σ j) = 1) →
        (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0)
    (j : J) (u : Q → ℝ) (hu : u ∈ unitCube Q) (hf : u (σ j) = 0 ∨ u (σ j) = 1) :
    fluxG F σ i₀ j u = 0 := by
  by_cases hj : j = i₀
  · subst hj
    simp only [fluxG, hface j u hu hf, zero_mul]
  · have h0 : cofA F σ i₀ j u = 0 := h_cof i₀ j hj u hu hf
    simp only [fluxG, h0, mul_zero]

/-- The divergence identity: `det M = Σ_j ∂_{σ j} G_j` pointwise, given PIOLA at `u`. -/
theorem det_eq_sum_pderiv_fluxG (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (i₀ : J) (u : Q → ℝ)
    (h_piola : ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀)
      (σ j) u = 0) :
    (jacM F σ u).det = ∑ j, pderiv (fluxG F σ i₀ j) (σ j) u := by
  have hF1 : Differentiable ℝ (F i₀) := (hF i₀).differentiable (by norm_num)
  have hA1 : ∀ j, Differentiable ℝ (cofA F σ i₀ j) :=
    fun j => (contDiff_cofA σ F hF i₀ j).differentiable (by norm_num)
  have hpiola' : ∑ j, pderiv (cofA F σ i₀ j) (σ j) u = 0 := h_piola
  calc (jacM F σ u).det = ∑ j, jacM F σ u i₀ j * (jacM F σ u).adjugate j i₀ :=
        Matrix.det_eq_sum_mul_adjugate_row _ i₀
    _ = ∑ j, (pderiv (F i₀) (σ j) u * cofA F σ i₀ j u +
          F i₀ u * pderiv (cofA F σ i₀ j) (σ j) u) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpiola', mul_zero, add_zero]
        rfl
    _ = ∑ j, pderiv (fluxG F σ i₀ j) (σ j) u :=
        Finset.sum_congr rfl fun j _ => (pderiv_mul hF1 (hA1 j) (σ j) u).symm

end N_cube_jac_zero

set_option linter.unusedVariables false in
open N_cube_jac_zero in
/-- **Node CUBE-JAC** (round-1 template signature; `may_assume`: `cube_ibp`, `piola`, `cof_face`,
as instances).  `projection.md:163`/`:167`: "Each nonconstant minor is the divergence, over its
selected coordinates, of the first row's displacement times its cofactors. … The integral assertion
follows by integration by parts." -/
theorem cube_jac_zero_node {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (σ : J → Q)
    (hσ : Function.Injective σ) (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0)
    -- may_assume: cube_ibp, piola, cof_face (instances)
    (h_ibp : ∀ (G : (Q → ℝ) → ℂ), ContDiff ℝ 1 G → ∀ q : Q,
      (∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0) →
        ∫ u in unitCube Q, pderiv G q u = 0)
    (h_piola : ∀ (i₀ : J) (u : Q → ℝ),
      ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀) (σ j) u =
        0)
    (h_cof : ∀ (i₀ j : J), j ≠ i₀ → ∀ u : Q → ℝ, u ∈ unitCube Q →
      (u (σ j) = 0 ∨ u (σ j) = 1) →
        (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0) :
    ∫ u in unitCube Q, (Matrix.of fun i j : J => pderiv (F i) (σ j) u).det = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty J›
  have hint : ∀ j, Integrable (pderiv (fluxG F σ i₀ j) (σ j)) (volume.restrict (unitCube Q)) :=
    fun j => (continuous_pderiv_one (contDiff_fluxG σ F hF i₀ j) (σ j)).integrableOn_Icc
  calc ∫ u in unitCube Q, (Matrix.of fun i j : J => pderiv (F i) (σ j) u).det
      = ∫ u in unitCube Q, ∑ j, pderiv (fluxG F σ i₀ j) (σ j) u := by
        congr 1
        funext u
        exact det_eq_sum_pderiv_fluxG σ F hF i₀ u (h_piola i₀ u)
    _ = ∑ j, ∫ u in unitCube Q, pderiv (fluxG F σ i₀ j) (σ j) u :=
        integral_finsetSum _ fun j _ => hint j
    _ = 0 := Finset.sum_eq_zero fun j _ =>
        h_ibp _ (contDiff_fluxG σ F hF i₀ j) (σ j) (fluxG_face σ F hface i₀ h_cof j)

end CritFPTAS.SCCube

namespace CritFPTAS.SCCube

open Finset MeasureTheory

universe uQ uJ

/-- **CUBE-JAC from its `may_assume` nodes.**  The frozen statement of `cube_jac_zero`
(`SCCubeDet.lean:114`), verbatim after the first three binders, which are the frozen statements of
`cube_ibp`, `piola` and `cof_face` (`SCCubeDet.lean:77,87,97`), verbatim and fully quantified (at
the universes `uQ` of `Q` and `uJ` of `J`).  Proved from `cube_jac_zero_node`. -/
theorem cube_jac_zero_proof
    (cube_ibp : ∀ {Q : Type uQ} [Fintype Q] [DecidableEq Q] (G : (Q → ℝ) → ℂ)
      (_hG : ContDiff ℝ 1 G) (q : Q)
      (_hface : ∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0),
      ∫ u in unitCube Q, pderiv G q u = 0)
    (piola : ∀ {Q : Type uQ} [Fintype Q] [DecidableEq Q] {J : Type uJ} [Fintype J]
      [DecidableEq J] (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
      (_hF : ∀ i, ContDiff ℝ 2 (F i)) (i₀ : J) (u : Q → ℝ),
      ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀) (σ j) u =
        0)
    (cof_face : ∀ {Q : Type uQ} [Fintype Q] [DecidableEq Q] {J : Type uJ} [Fintype J]
      [DecidableEq J] (σ : J → Q) (_hσ : Function.Injective σ)
      (F : J → (Q → ℝ) → ℂ) (_hF : ∀ i, ContDiff ℝ 1 (F i))
      (_hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0)
      (i₀ j : J) (_hj : j ≠ i₀) (u : Q → ℝ) (_hu : u ∈ unitCube Q)
      (_hσj : u (σ j) = 0 ∨ u (σ j) = 1),
      (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0)
    {Q : Type uQ} [Fintype Q] [DecidableEq Q]
    {J : Type uJ} [Fintype J] [DecidableEq J] [Nonempty J] (σ : J → Q)
    (hσ : Function.Injective σ) (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0) :
    ∫ u in unitCube Q, (Matrix.of fun i j : J => pderiv (F i) (σ j) u).det = 0 :=
  cube_jac_zero_node σ hσ F hF hface (fun G hG q hf => cube_ibp G hG q hf)
    (fun i₀ u => piola σ F hF i₀ u)
    (fun i₀ j hj u hu hσj =>
      cof_face σ hσ F (fun i => (hF i).of_le (by norm_num)) hface i₀ j hj u hu hσj)

end CritFPTAS.SCCube
