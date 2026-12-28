import CritFPTAS.SCCubeDefsDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# sncube node COF-FACE (`cof_face`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 3, hint §10.3.3.
Frozen statement: `SCCubeDet.lean:97` (`CritFPTAS.SCCube.cof_face`).  No `may_assume`.

Source (`proof/projection.md:167`): "On a different selected face the cofactor includes a row of
tangential derivatives of that face's component, all zero."

Proof.  `adj(M)_{j,i₀} = det (M.updateRow i₀ (Pi.single j 1))` (`Matrix.adjugate_apply`).  For
`l ≠ j`, `σ l ≠ σ j`, and the line `x ↦ F_j(update u (σ l) x)` vanishes on `[0,1]` (the point stays
in the cube and on the face `u_{σ j} ∈ {0,1}`), so its derivative at `u_{σ l} ∈ [0,1]` is `0`
(uniqueness of derivatives within `Icc 0 1`).  Hence row `j` of the updated matrix is
`M_{jj} • (row i₀)`; subtracting (`Matrix.det_updateRow_add_smul_self`) leaves a zero row
(`Matrix.det_eq_zero_of_row_eq_zero`).

Reused (Mathlib): `Matrix.adjugate_apply`, `Matrix.det_updateRow_add_smul_self`,
`Matrix.det_eq_zero_of_row_eq_zero`, `Matrix.updateRow_self`, `Matrix.updateRow_ne`,
`UniqueDiffWithinAt.eq_deriv`, `uniqueDiffOn_Icc`, `HasDerivWithinAt.congr_of_mem`,
`hasDerivWithinAt_const`, `hasDerivAt_update`, `ContDiff.differentiable` (with `one_ne_zero`).
Reused (bundle): `CritFPTAS.SCCube.pderiv`, `unitCube` (`SCCubeCalc`).

Helpers live in `CritFPTAS.SCCube.N_cof_face`.  The node theorem `cof_face_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`), and `cof_face_proof` restates
it verbatim with the frozen type of `cof_face`.
-/

namespace CritFPTAS.SCCube

open Finset MeasureTheory

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

namespace N_cof_face

/-- A function `ℝ → ℂ` that is differentiable at a point `x ∈ [0,1]` and vanishes on `[0,1]` has
derivative zero at `x` (uniqueness of derivatives within `[0,1]`). -/
theorem deriv_eq_zero_of_eqOn_Icc {f : ℝ → ℂ} {x : ℝ} (hd : DifferentiableAt ℝ f x)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = 0) : deriv f x = 0 := by
  have h1 : HasDerivWithinAt f (deriv f x) (Set.Icc 0 1) x := hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Set.Icc 0 1) x :=
    (hasDerivWithinAt_const x (Set.Icc (0 : ℝ) 1) (0 : ℂ)).congr_of_mem h0 hx
  exact (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ h1 h2

omit [Fintype Q] in
/-- Moving one coordinate of a cube point inside `[0,1]` stays in the cube. -/
theorem update_mem_unitCube {u : Q → ℝ} (hu : u ∈ unitCube Q) (e : Q) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : Function.update u e y ∈ unitCube Q := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rcases eq_or_ne q e with rfl | hq
    · simpa using hy.1
    · simpa [Function.update_of_ne hq] using hu.1 q
  · rcases eq_or_ne q e with rfl | hq
    · simpa using hy.2
    · simpa [Function.update_of_ne hq] using hu.2 q

/-- Tangential derivatives of a function vanishing on the faces `u_a ∈ {0,1}` of the cube vanish at
every cube point of those faces: for `e ≠ a`, `∂_e G(u) = 0`. -/
theorem pderiv_face_zero {G : (Q → ℝ) → ℂ} (hG : Differentiable ℝ G) (a e : Q) (hae : e ≠ a)
    (hface : ∀ u, u ∈ unitCube Q → (u a = 0 ∨ u a = 1) → G u = 0)
    (u : Q → ℝ) (hu : u ∈ unitCube Q) (ha : u a = 0 ∨ u a = 1) : pderiv G e u = 0 := by
  unfold pderiv
  apply deriv_eq_zero_of_eqOn_Icc
  · exact (hG _).comp (u e) (hasDerivAt_update u e (u e)).differentiableAt
  · exact ⟨hu.1 e, hu.2 e⟩
  · intro y hy
    apply hface _ (update_mem_unitCube hu e hy)
    rw [Function.update_of_ne (Ne.symm hae)]
    exact ha

end N_cof_face

/-- **Node COF-FACE** (`projection.md:167`: "On a different selected face the cofactor includes a
row of tangential derivatives of that face's component, all zero."), template signature. -/
theorem cof_face_node {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q)
    (hσ : Function.Injective σ)
    (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0)
    (i₀ j : J) (hj : j ≠ i₀) (u : Q → ℝ) (hu : u ∈ unitCube Q)
    (hσj : u (σ j) = 0 ∨ u (σ j) = 1) :
    (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0 := by
  set M : Matrix J J ℂ := Matrix.of fun k l => pderiv (F k) (σ l) u with hM
  rw [Matrix.adjugate_apply]
  set A : Matrix J J ℂ := M.updateRow i₀ (Pi.single j 1) with hA
  -- row `j` of `A` is `M_{jj}` times row `i₀ = e_j`
  have hrowj : ∀ l, A j l = M j j * A i₀ l := by
    intro l
    simp only [hA, Matrix.updateRow_self, Matrix.updateRow_ne hj]
    by_cases hl : l = j
    · subst hl
      simp
    · simp only [Pi.single_apply, hl, if_false, mul_zero]
      simp only [hM, Matrix.of_apply]
      exact N_cof_face.pderiv_face_zero ((hF j).differentiable one_ne_zero) (σ j) (σ l)
        (hσ.ne hl) (hface j) u hu hσj
  rw [← Matrix.det_updateRow_add_smul_self A hj (-(M j j))]
  refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
  rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, hrowj l, smul_eq_mul]
  ring

/-- The frozen statement of `cof_face` (`SCCubeDet.lean:97`), verbatim, proved by `cof_face_node`. -/
theorem cof_face_proof {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q) (hσ : Function.Injective σ)
    (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0)
    (i₀ j : J) (hj : j ≠ i₀) (u : Q → ℝ) (hu : u ∈ unitCube Q)
    (hσj : u (σ j) = 0 ∨ u (σ j) = 1) :
    (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0 :=
  cof_face_node σ hσ F hF hface i₀ j hj u hu hσj

end CritFPTAS.SCCube
