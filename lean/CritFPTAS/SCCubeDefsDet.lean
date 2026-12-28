import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CritFPTAS.SCCubeCalc
import CritFPTAS.SCCubeDefsTies

/-!
# SNCUBE definitions and proved infrastructure, part D: the (K10) objects

Workstream `sncube`; design log `reports/SCCUBE-design.md` (§10, round-1 plan).  **Sorry-free.**
Split out of the frozen `SCCubeDet.lean` in round 1 (2026-12-23): every definition and every proved
helper of the (K10) file, verbatim (same names, namespace, statements and bodies), so that provers
can import them without importing an open `sorry`.  The open nodes (`cube_jac_zero` and its
sub-nodes, `k10_phase` and its sub-nodes), the proved node `k10_unphased` and the assembled target
`k10` stay in the frozen skeleton `SCCubeDet.lean`.

Source: `proof/projection.md` §3 (quoted in `SCCubeDet.lean`).  `B_i(q,e) = −∂_{u_e} V_{i,q}` (K8),
`B_i°(q,e) = 1_{q≠e} B_i(q,e)`, phases `ρ_q` i.i.d. from a finite law with `Eρ = 1`,
`Eρ^b = 0` for `2 ≤ b ≤ N` (`PhaseLaw`).

Contents.  Definitions (frozen round 0): `Bmat`, `PhaseLaw`, `rhoAvg`, `injOut`, `phasedDet`,
`plainDet`, `k10Sum`, `k10Plain`.  Proved helpers (round 0): `pderiv_eq_fderiv`,
`continuous_pderiv`, `pderiv_neg`.  New proved bridges (round 1; the review's
"one finite-expectation API" nit, no statement changed): `rhoAvg_eq_prodAvg` (`rhoAvg` is
`prodAvg` with i.i.d. coordinates, by `rfl`), `rhoAvg_prod` (independence of the phases, from
`prodAvg_prod`), `statusAvg_eq_prodAvg` (the (K7) Bernoulli average is `prodAvg` with Bernoulli
coordinate laws).
-/

namespace CritFPTAS.SCCube

open Finset MeasureTheory

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

/-- `B_i(q,e) = −∂_{u_e} V_{i,q}` (K8). -/
noncomputable def Bmat (V : ι → Q → (Q → ℝ) → ℂ) (i : ι) (q e : Q) (u : Q → ℝ) : ℂ :=
  -pderiv (V i q) e u

/-- A finite phase law: weights `p ≥ 0` summing to one, `E W = 1`, `E W^b = 0` for `2 ≤ b ≤ N`. -/
structure PhaseLaw (K N : ℕ) (p : Fin K → ℝ) (W : Fin K → ℂ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1
  mean_one : ∑ k, (p k : ℂ) * W k = 1
  moments_zero : ∀ b, 2 ≤ b → b ≤ N → ∑ k, (p k : ℂ) * W k ^ b = 0

/-- `E_ρ[G(ρ)]` for i.i.d. phases `ρ_q` with the finite law `(p, W)`. -/
noncomputable def rhoAvg {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (G : (Q → ℂ) → ℂ) : ℂ :=
  ∑ k : Q → Fin K, (∏ q, (p (k q) : ℂ)) * G (fun q => W (k q))

/-- The injective output assignments `(q_i)_{i∈J}` ("distinct"). -/
noncomputable def injOut (J : Finset ι) : Finset (J → Q) := Finset.univ.filter Function.Injective

/-- `det[ρ_{q_i} B_i°(q_i,q_j)]_{i,j∈J}`. -/
noncomputable def phasedDet (B : ι → Q → Q → ℂ) (ρ : Q → ℂ) (J : Finset ι) (σ : J → Q) : ℂ :=
  (Matrix.of fun i j : J => ρ (σ i) * (if σ i = σ j then 0 else B i (σ i) (σ j))).det

/-- `det[B_i(q_i,q_j)]_{i,j∈J}`. -/
noncomputable def plainDet (B : ι → Q → Q → ℂ) (J : Finset ι) (σ : J → Q) : ℂ :=
  (Matrix.of fun i j : J => B i (σ i) (σ j)).det

/-- The (K10) summand at fixed `u, ρ`:
`Σ_{J⊆I} ∏_{i∈I∖J} Y'_i Σ_{(q_i) distinct} det[ρ_{q_i} B_i°(q_i,q_j)]`, `Y'_i = Y_i + Σ_q ρ_q B_i(q,q)`. -/
noncomputable def k10Sum (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) (ρ : Q → ℂ) : ℂ :=
  ∑ J ∈ I.powerset, (∏ i ∈ I \ J, (Y i + ∑ q, ρ q * B i q q)) *
    ∑ σ ∈ (injOut J : Finset (J → Q)), phasedDet B ρ J σ

/-- The unphased sum `Σ_{J⊆I} ∏_{i∈I∖J} Y_i Σ_{(q_i) distinct} det[B_i(q_i,q_j)]` (the coefficient
extraction of `∏_i(1 + s_iY_i) det(I − Σ_i s_i DV_i)`). -/
noncomputable def k10Plain (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) : ℂ :=
  ∑ J ∈ I.powerset, (∏ i ∈ I \ J, Y i) * ∑ σ ∈ (injOut J : Finset (J → Q)), plainDet B J σ

/-- Partial derivatives are directional derivatives along the basis vectors. -/
theorem pderiv_eq_fderiv {F : (Q → ℝ) → ℂ} {u : Q → ℝ} (hF : DifferentiableAt ℝ F u) (e : Q) :
    pderiv F e u = fderiv ℝ F u (Pi.single e 1) := by
  unfold pderiv
  have h1 : HasDerivAt (Function.update u e) (Pi.single e 1) (u e) := hasDerivAt_update u e (u e)
  have h2 : HasFDerivAt F (fderiv ℝ F u) (Function.update u e (u e)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (u e) h1).deriv

/-- Partial derivatives of `C²` functions are continuous. -/
theorem continuous_pderiv {F : (Q → ℝ) → ℂ} (hF : ContDiff ℝ 2 F) (e : Q) :
    Continuous (pderiv F e) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h : pderiv F e = fun u => fderiv ℝ F u (Pi.single e 1) :=
    funext fun u => pderiv_eq_fderiv (hd u) e
  rw [h]
  exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

omit [Fintype Q] in
theorem pderiv_neg (F : (Q → ℝ) → ℂ) (e : Q) (u : Q → ℝ) :
    pderiv (fun u => -F u) e u = -pderiv F e u := by
  unfold pderiv
  exact deriv.neg

/-! ## Bridges to the product-law expectation `prodAvg` (round 1) -/

/-- `rhoAvg` is the product-law expectation `prodAvg` with every coordinate drawn from `(p, W)`. -/
theorem rhoAvg_eq_prodAvg {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (G : (Q → ℂ) → ℂ) :
    rhoAvg p W G =
      prodAvg (Ω := fun _ : Q => Fin K) (fun _ => p) (fun k => G (fun q => W (k q))) :=
  rfl

/-- Independence of the phases: `E_ρ ∏_q h_q(ρ_q) = ∏_q E h_q(W)`. -/
theorem rhoAvg_prod {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (h : Q → ℂ → ℂ) :
    rhoAvg p W (fun ρ => ∏ q, h q (ρ q)) = ∏ q, ∑ k, (p k : ℂ) * h q (W k) := by
  rw [rhoAvg_eq_prodAvg]
  exact prodAvg_prod (Ω := fun _ : Q => Fin K) (fun _ => p) (fun q k => h q (W k))

/-- The (K7) Bernoulli status average is `prodAvg` with the Bernoulli coordinate laws. -/
theorem statusAvg_eq_prodAvg {E : Type*} [Fintype E] [DecidableEq E] (π : E → ℝ)
    (F : (E → Bool) → ℂ) :
    statusAvg π F =
      prodAvg (Ω := fun _ : E => Bool) (fun e b => if b then π e else 1 - π e) F := by
  unfold statusAvg prodAvg statusWt
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_prod]

end CritFPTAS.SCCube
