import CritFPTAS.SCCubeDefsDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# sncube round 1, node PIOLA (`piola`, `SCCubeDet.lean:87`)

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (round-1 plan, node 2).

Source (`proof/projection.md:167`): "Each nonconstant minor is the divergence, over its selected
coordinates, of the first row's displacement times its cofactors. Derivatives of the cofactors
cancel by equality of mixed derivatives and antisymmetry."

Statement (frozen, template signature `piola_node`): for `C²` functions `F_k : ℝ^Q → ℂ` and any
coordinate map `σ : J → Q` (injectivity is not needed), the cofactor row `j ↦ adj(M)_{j,i₀}` of
`M = [∂_{σ l} F_k]_{k,l}` is divergence-free: `Σ_j ∂_{σ j} adj(M)_{j,i₀} = 0`.

Proof.
1. `adj(M)_{j,i₀} = det (M.updateRow i₀ e_j)` (`Matrix.adjugate_apply`).
2. Along the line `x ↦ update u (σ j) x`, the derivative of a determinant is the sum over rows of
   the determinant with that row differentiated (`hasDerivAt_det`, Leibniz formula
   `Matrix.det_apply'`, `HasDerivAt.sum`, `HasDerivAt.finsetProd`). Row `i₀` is constant; row
   `k ≠ i₀` differentiates to `l ↦ D²F_k(u)(e_{σ j}, e_{σ l})` (`hasDerivAt_line`,
   `HasFDerivAt.clm_apply`, `pderiv_eq_fderiv`).
3. The second derivative is symmetric (`ContDiffAt.isSymmSndFDerivAt`, `minSmoothness ℝ 2 = 2`).
4. For `k ≠ i₀`, `Φ(a,b) = det((N.updateRow i₀ a).updateRow k b)` is linear in `b`
   (`det_updateRow_eq_sum`, via `Matrix.det_eq_sum_mul_adjugate_row`) and antisymmetric in `(a,b)`
   (`det_swap_rows`, via `Matrix.det_permute` with a transposition), so
   `Σ_j Σ_l H_{jl} Φ(e_j,e_l) = 0` for symmetric `H` (`sum_sym_antisym`).

Helpers live in `CritFPTAS.SCCube.N_piola` (design log §10.1 rule 4).
Reused (Mathlib): `Matrix.adjugate_apply`, `Matrix.det_eq_sum_mul_adjugate_row`,
`Matrix.updateRow_self`, `Matrix.updateRow_ne`, `Matrix.updateRow_idem`, `Matrix.updateRow_apply`,
`Matrix.det_permute`, `Equiv.Perm.sign_swap`, `Matrix.det_apply'`,
`Matrix.det_eq_zero_of_row_eq_zero`, `HasDerivAt.sum`, `HasDerivAt.finsetProd`,
`HasDerivAt.const_mul`, `HasFDerivAt.clm_apply`, `HasFDerivAt.comp_hasDerivAt`, `hasDerivAt_update`,
`ContDiff.fderiv_right`, `ContDiff.differentiable`, `ContDiffAt.isSymmSndFDerivAt`,
`Fintype.sum_equiv`, `Finset.mul_prod_erase`, `Finset.sum_comm`.
Reused (CritFPTAS): `pderiv`, `pderiv_eq_fderiv` (`SCCubeCalc`, `SCCubeDefsDet`).
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_piola

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Linearity of the determinant in row `k`, expanded in the standard basis. -/
theorem det_updateRow_eq_sum (B : Matrix J J ℂ) (k : J) (b : J → ℂ) :
    (B.updateRow k b).det = ∑ l, b l * (B.updateRow k (Pi.single l 1)).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ k]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]

/-- Exchanging the contents of two distinct rows changes the sign of the determinant. -/
theorem det_swap_rows (N : Matrix J J ℂ) {i k : J} (hik : i ≠ k) (a b : J → ℂ) :
    ((N.updateRow i a).updateRow k b).det = -((N.updateRow i b).updateRow k a).det := by
  have h := Matrix.det_permute (Equiv.swap i k) ((N.updateRow i b).updateRow k a)
  have hsub : ((N.updateRow i b).updateRow k a).submatrix (Equiv.swap i k) id =
      (N.updateRow i a).updateRow k b := by
    ext r c
    simp only [Matrix.submatrix_apply, id, Matrix.updateRow_apply]
    by_cases hr : r = i
    · subst hr
      simp [Equiv.swap_apply_left, hik]
    · by_cases hr' : r = k
      · subst hr'
        simp [Equiv.swap_apply_right, hik]
      · simp [Equiv.swap_apply_of_ne_of_ne hr hr', hr, hr']
  rw [hsub, Equiv.Perm.sign_swap hik] at h
  rw [h]
  simp

omit [DecidableEq J] in
/-- A symmetric kernel paired with an antisymmetric one sums to zero. -/
theorem sum_sym_antisym (H Φ : J → J → ℂ) (hH : ∀ j l, H j l = H l j)
    (hΦ : ∀ j l, Φ j l = -Φ l j) : ∑ j, ∑ l, H j l * Φ j l = 0 := by
  have h : ∑ j, ∑ l, H j l * Φ j l = -∑ j, ∑ l, H j l * Φ j l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hH b a, hΦ b a]
    ring
  exact self_eq_neg.mp h

/-- The algebraic core of PIOLA: for `k ≠ i₀` and a symmetric `H`,
`Σ_j det((N.updateRow i₀ e_j).updateRow k (H j)) = 0`. -/
theorem sum_det_updateRow_sym (N : Matrix J J ℂ) {i₀ k : J} (hk : k ≠ i₀) (H : J → J → ℂ)
    (hH : ∀ j l, H j l = H l j) :
    ∑ j, ((N.updateRow i₀ (Pi.single j 1)).updateRow k (H j)).det = 0 := by
  rw [Finset.sum_congr rfl fun j _ => det_updateRow_eq_sum _ k (H j)]
  exact sum_sym_antisym H _ hH fun j l => det_swap_rows N hk.symm _ _

/-- Derivative of a determinant along a curve of matrices: the sum over rows of the determinant
with that row replaced by its derivative (Leibniz formula). -/
theorem hasDerivAt_det {A : ℝ → Matrix J J ℂ} {A' : Matrix J J ℂ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) x) :
    HasDerivAt (fun t => (A t).det) (∑ k, ((A x).updateRow k (A' k)).det) x := by
  have hfun : (fun t => (A t).det) = fun t => ∑ π : Equiv.Perm J,
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i, A t (π i) i := by
    funext t
    rw [Matrix.det_apply']
  have hval : ∑ k, ((A x).updateRow k (A' k)).det = ∑ π : Equiv.Perm J,
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ∑ i, (∏ j ∈ univ.erase i, A x (π j) j) * A' (π i) i := by
    simp_rw [Matrix.det_apply']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    symm
    refine Fintype.sum_equiv π _ _ fun i => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Matrix.updateRow_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateRow_ne]
    exact fun hπ => (Finset.ne_of_mem_erase hj) (π.injective hπ)
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun π _ => ?_
  refine HasDerivAt.const_mul _ ?_
  have hp := HasDerivAt.fun_finsetProd (u := univ) (f := fun i t => A t (π i) i)
    (f' := fun i => A' (π i) i) (fun i _ => h (π i) i)
  simpa only [smul_eq_mul] using hp

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The line derivative `x ↦ G(update u e x)` at `x = u e` of a function with Fréchet derivative
`G'` at `u` is `G' e_e`. -/
theorem hasDerivAt_line {G : (Q → ℝ) → ℂ} {G' : (Q → ℝ) →L[ℝ] ℂ} {u : Q → ℝ} (e : Q)
    (hG : HasFDerivAt G G' u) :
    HasDerivAt (fun x : ℝ => G (Function.update u e x)) (G' (Pi.single e 1)) (u e) := by
  have h2 : HasFDerivAt G G' (Function.update u e (u e)) := by
    rw [Function.update_eq_self]; exact hG
  exact h2.comp_hasDerivAt (u e) (hasDerivAt_update u e (u e))

end N_piola

open N_piola

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

/-- **Node PIOLA** (`projection.md:167`: "Each nonconstant minor is the divergence, over its
selected coordinates, of the first row's displacement times its cofactors. Derivatives of the
cofactors cancel by equality of mixed derivatives and antisymmetry."): for `C²` functions `F_k` and
any coordinate map `σ`, the cofactor row `j ↦ adj(M)_{j,i₀} = cof(M)_{i₀,j}` of
`M = [∂_{σ l} F_k]_{k,l}` is divergence-free: `Σ_j ∂_{σ j} adj(M)_{j,i₀} = 0`. -/
theorem piola_node {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (i₀ : J) (u : Q → ℝ) :
    ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀) (σ j) u =
      0 := by
  classical
  -- the second partials `H k a b = D²F_k(u)(e_{σ a}, e_{σ b})`, symmetric in `(a, b)`
  set H : J → J → J → ℂ := fun k a b =>
    fderiv ℝ (fderiv ℝ (F k)) u (Pi.single (σ a) 1) (Pi.single (σ b) 1) with hHdef
  have hsymm : ∀ k a b, H k a b = H k b a := fun k a b =>
    ((hF k).contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  have hdiff1 : ∀ k, Differentiable ℝ (F k) := fun k => (hF k).differentiable (by norm_num)
  have hdiff2 : ∀ k, Differentiable ℝ (fderiv ℝ (F k)) := fun k =>
    ((hF k).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- the line derivative of an entry of `M`
  have hentry : ∀ j k l, HasDerivAt (fun x => pderiv (F k) (σ l) (Function.update u (σ j) x))
      (H k j l) (u (σ j)) := by
    intro j k l
    have hfun : (fun x => pderiv (F k) (σ l) (Function.update u (σ j) x)) =
        fun x => fderiv ℝ (F k) (Function.update u (σ j) x) (Pi.single (σ l) 1) := by
      funext x
      exact pderiv_eq_fderiv (hdiff1 k _) _
    rw [hfun]
    have h1 := ((hdiff2 k) u).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single (σ l) (1 : ℝ)) u)
    rw [ContinuousLinearMap.comp_zero, zero_add] at h1
    exact hasDerivAt_line (σ j) h1
  -- the line derivative of one cofactor
  set N : Matrix J J ℂ := Matrix.of fun k l => pderiv (F k) (σ l) u with hNdef
  have hterm : ∀ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀)
      (σ j) u = ∑ k, ((N.updateRow i₀ (Pi.single j 1)).updateRow k
        (((Matrix.of fun k l => H k j l).updateRow i₀ 0) k)).det := by
    intro j
    have hfun : (fun x => (Matrix.of fun k l => pderiv (F k) (σ l)
        (Function.update u (σ j) x)).adjugate j i₀) = fun x =>
        ((Matrix.of fun k l => pderiv (F k) (σ l) (Function.update u (σ j) x)).updateRow i₀
          (Pi.single j 1)).det := by
      funext x
      rw [Matrix.adjugate_apply]
    have hd : HasDerivAt (fun x => ((Matrix.of fun k l => pderiv (F k) (σ l)
        (Function.update u (σ j) x)).updateRow i₀ (Pi.single j 1)).det)
        (∑ k, (((Matrix.of fun k l => pderiv (F k) (σ l)
          (Function.update u (σ j) (u (σ j)))).updateRow i₀ (Pi.single j 1)).updateRow k
          (((Matrix.of fun k l => H k j l).updateRow i₀ 0) k)).det) (u (σ j)) := by
      refine hasDerivAt_det fun k l => ?_
      by_cases hk : k = i₀
      · subst hk
        simp only [Matrix.updateRow_self, Pi.zero_apply]
        exact hasDerivAt_const _ _
      · simp only [Matrix.updateRow_ne hk, Matrix.of_apply]
        exact hentry j k l
    rw [Function.update_eq_self] at hd
    rw [← hfun] at hd
    exact hd.deriv
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i₀
  · subst hk
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l => ?_
    simp
  · have h := sum_det_updateRow_sym N hk (H k) (hsymm k)
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [Matrix.updateRow_ne hk]
    rfl

/-- The frozen statement `piola`, verbatim (alias of `piola_node`). -/
theorem piola_proof {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (i₀ : J) (u : Q → ℝ) :
    ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀) (σ j) u =
      0 :=
  piola_node σ F hF i₀ u

end CritFPTAS.SCCube
