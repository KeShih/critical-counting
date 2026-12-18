import CriticalCounting.Walks.Prop31.Sec8.Ops
import CriticalCounting.Walks.Prop31.FC.Ops

/-!
# Glue/Unitary: the weighted `ℓ²` model and `EuclideanSpace ℂ ι` are unitarily equivalent

Lane L12 (glue) of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §6, tex 476–480):

> Set `ℋ_s = ⊕_{|T| ≤ s} L²(χ_T)` with product probabilities on each summand.

and blueprint B2 O5 ("`ℋ_s` as `EuclideanSpace ℂ (AsgS W s)` via the unitary scaling
`û(a) = √π(a) u(a)`"). Lanes L4/L8 work on the weighted space `ι → ℂ` with
`⟪u, z⟫_w = Σ_a w_a conj(u_a) z_a` (`Transport.ip`, `nsq`, `nrm`); lane L7 works on
`EuclideanSpace ℂ ι` (`FC.diagCLM`, `FC.liftCLM`). This file is the dictionary.

## Contents

* `toW w : (ι → ℂ) →ₗ[ℂ] E`, `u ↦ (√w_a u_a)_a`, and `ofW w` (its inverse for `w > 0`);
  `inner_toW` (`⟪toW u, toW z⟫ = ip w u z`), `norm_toW` (`‖toW u‖ = nrm w u`), `equivW`
  (the linear equivalence; it is isometric by `inner_toW`).
* `pullOp w T = ofW ∘ T ∘ toW` (operators of `E` as operators of the weighted space) and
  `pushOp w A` (the converse); algebra (`pullOp_mul`, `_add`, `_sub`, `_smul`, `_one`, `_sum`),
  `ip_pullOp_adjoint` (adjoints are transported: `(pullOp T)^* = pullOp T†`), diagonal
  multipliers commute with the scaling (`pullOp_diagCLM`, `pullOp_diagCLM_cx`: `= dgL k`), operator
  norms (`opLe_pullOp_iff`: L8's `OpLe w (pullOp T) β ↔ ‖T‖ ≤ β`), seminorms (`snE`).
* `dualSim Ψ = (Ψ⁻¹)†` and `adjoint_liftCLM`: `(liftCLM Ψ g)† = liftCLM (dualSim Ψ) ḡ`,
  `liftCLM_dualSim_dualSim` (the dual of the dual lifts as `Ψ`).
* `eq_of_ip_eq`: the weighted inner product is nondegenerate for `w > 0`.

## Deviations
None. Positivity `w > 0` is assumed where the inverse scaling is used (L6's weights `π(a) > 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-! ### The scaling -/

/-- `√w_a` as a complex number. -/
def sqw (w : ι → ℝ) (a : ι) : ℂ := ((√(w a) : ℝ) : ℂ)

variable {w : ι → ℝ}

lemma sqw_ne (hw : ∀ a, 0 < w a) (a : ι) : sqw w a ≠ 0 := by
  unfold sqw; exact_mod_cast (Real.sqrt_pos.mpr (hw a)).ne'

lemma conj_sqw (a : ι) : conj (sqw w a) = sqw w a := Complex.conj_ofReal _

lemma sqw_mul_sqw (hw0 : ∀ a, 0 ≤ w a) (a : ι) : sqw w a * sqw w a = (w a : ℂ) := by
  unfold sqw; exact_mod_cast Real.mul_self_sqrt (hw0 a)

variable (w)

/-- The unitary scaling `u ↦ (√w_a u_a)_a` into `EuclideanSpace ℂ ι`. -/
def toW : (ι → ℂ) →ₗ[ℂ] E where
  toFun u := WithLp.toLp 2 (fun a => sqw w a * u a)
  map_add' u v := by ext a; simp [mul_add]
  map_smul' c u := by ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    PiLp.smul_apply]; ring

/-- The inverse scaling `x ↦ (x_a / √w_a)_a`. -/
def ofW : E →ₗ[ℂ] (ι → ℂ) where
  toFun x a := x a / sqw w a
  map_add' x y := by funext a; simp [add_div]
  map_smul' c x := by funext a; simp [mul_div_assoc]

lemma toW_apply (u : ι → ℂ) (a : ι) : toW w u a = sqw w a * u a := rfl

lemma ofW_apply (x : E) (a : ι) : ofW w x a = x a / sqw w a := rfl

variable {w}

lemma toW_ofW (hw : ∀ a, 0 < w a) (x : E) : toW w (ofW w x) = x := by
  ext a; rw [toW_apply, ofW_apply]; field_simp [sqw_ne hw a]

lemma ofW_toW (hw : ∀ a, 0 < w a) (u : ι → ℂ) : ofW w (toW w u) = u := by
  funext a; rw [ofW_apply, toW_apply]; field_simp [sqw_ne hw a]

/-- The scaling as a linear equivalence (isometric: `inner_toW`). -/
def equivW (hw : ∀ a, 0 < w a) : (ι → ℂ) ≃ₗ[ℂ] E :=
  LinearEquiv.ofLinearMap (toW w) (ofW w) (LinearMap.ext fun x => toW_ofW hw x)
    (LinearMap.ext fun u => ofW_toW hw u)

/-- **Unitarity**: `⟪toW u, toW z⟫ = ⟪u, z⟫_w`. -/
lemma inner_toW (hw0 : ∀ a, 0 ≤ w a) (u z : ι → ℂ) :
    inner ℂ (toW w u) (toW w z) = ip w u z := by
  rw [PiLp.inner_apply, ip]
  refine sum_congr rfl fun a _ => ?_
  rw [toW_apply, toW_apply, RCLike.inner_apply, map_mul, conj_sqw, ← sqw_mul_sqw hw0 a]
  ring

lemma norm_toW_sq (hw0 : ∀ a, 0 ≤ w a) (u : ι → ℂ) : ‖toW w u‖ ^ 2 = nsq w u := by
  rw [EuclideanSpace.norm_sq_eq, nsq]
  refine sum_congr rfl fun a _ => ?_
  rw [toW_apply, norm_mul, mul_pow, sqw, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw0 a)]

/-- **Isometry**: `‖toW u‖ = nrm w u`. -/
lemma norm_toW (hw0 : ∀ a, 0 ≤ w a) (u : ι → ℂ) : ‖toW w u‖ = nrm w u := by
  rw [nrm, ← norm_toW_sq hw0, Real.sqrt_sq (norm_nonneg _)]

lemma nrm_ofW (hw : ∀ a, 0 < w a) (x : E) : nrm w (ofW w x) = ‖x‖ := by
  rw [← norm_toW (fun a => (hw a).le), toW_ofW hw]

/-- The weighted inner product is nondegenerate. -/
lemma eq_of_ip_eq (hw : ∀ a, 0 < w a) {x y : ι → ℂ} (h : ∀ u, ip w u x = ip w u y) : x = y := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  have : toW w x = toW w y := by
    refine ext_inner_left ℂ fun v => ?_
    rw [← toW_ofW hw v, inner_toW hw0, inner_toW hw0, h]
  rw [← ofW_toW hw x, this, ofW_toW hw]

/-! ### Operators -/

variable (w)

/-- An operator of `E` as an operator of the weighted space: `ofW ∘ T ∘ toW`. -/
def pullOp (T : E →L[ℂ] E) : Op ι := ofW w ∘ₗ ((T : E →ₗ[ℂ] E) ∘ₗ toW w)

/-- An operator of the weighted space as an operator of `E`: `toW ∘ A ∘ ofW`. -/
def pushOp (A : Op ι) : E →L[ℂ] E := LinearMap.toContinuousLinearMap (toW w ∘ₗ A ∘ₗ ofW w)

/-- The complex diagonal multiplier on the weighted space. -/
def mulL (g : ι → ℂ) : Op ι where
  toFun u a := g a * u a
  map_add' u v := by funext a; simp [mul_add]
  map_smul' c u := by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma pullOp_apply (T : E →L[ℂ] E) (u : ι → ℂ) : pullOp w T u = ofW w (T (toW w u)) := rfl

lemma pushOp_apply (A : Op ι) (x : E) : pushOp w A x = toW w (A (ofW w x)) := rfl

lemma mulL_apply (g : ι → ℂ) (u : ι → ℂ) (a : ι) : mulL g u a = g a * u a := rfl

lemma dgL_eq_mulL (k : ι → ℝ) : dgL k = mulL (cx k) := by
  refine LinearMap.ext fun u => funext fun a => ?_
  simp [dgL_apply, mulL_apply, dg, cx]

variable {w}

lemma toW_pullOp (hw : ∀ a, 0 < w a) (T : E →L[ℂ] E) (u : ι → ℂ) :
    toW w (pullOp w T u) = T (toW w u) := toW_ofW hw _

lemma pushOp_toW (hw : ∀ a, 0 < w a) (A : Op ι) (u : ι → ℂ) :
    pushOp w A (toW w u) = toW w (A u) := by rw [pushOp_apply, ofW_toW hw]

lemma pullOp_pushOp (hw : ∀ a, 0 < w a) (A : Op ι) : pullOp w (pushOp w A) = A := by
  refine LinearMap.ext fun u => ?_; rw [pullOp_apply, pushOp_toW hw, ofW_toW hw]

lemma nrm_pullOp (hw : ∀ a, 0 < w a) (T : E →L[ℂ] E) (u : ι → ℂ) :
    nrm w (pullOp w T u) = ‖T (toW w u)‖ := by
  rw [← norm_toW (fun a => (hw a).le), toW_pullOp hw]

lemma ip_pullOp_right (hw : ∀ a, 0 < w a) (T : E →L[ℂ] E) (z u : ι → ℂ) :
    ip w z (pullOp w T u) = inner ℂ (toW w z) (T (toW w u)) := by
  rw [← inner_toW (fun a => (hw a).le), toW_pullOp hw]

/-- **Adjoints are transported**: `⟪pullOp T u, z⟫_w = ⟪u, pullOp T† z⟫_w`. -/
lemma ip_pullOp_adjoint (hw : ∀ a, 0 < w a) (T : E →L[ℂ] E) (u z : ι → ℂ) :
    ip w (pullOp w T u) z = ip w u (pullOp w (ContinuousLinearMap.adjoint T) z) := by
  rw [ip_pullOp_right hw, ContinuousLinearMap.adjoint_inner_right,
    ← inner_toW (fun a => (hw a).le), toW_pullOp hw]

lemma pullOp_mul (hw : ∀ a, 0 < w a) (S T : E →L[ℂ] E) :
    pullOp w (S * T) = pullOp w S ∘ₗ pullOp w T := by
  refine LinearMap.ext fun u => ?_
  show ofW w ((S * T) (toW w u)) = ofW w (S (toW w (ofW w (T (toW w u)))))
  rw [toW_ofW hw]; rfl

lemma pullOp_add (S T : E →L[ℂ] E) : pullOp w (S + T) = pullOp w S + pullOp w T := by
  refine LinearMap.ext fun u => ?_; simp [pullOp_apply]

lemma pullOp_sub (S T : E →L[ℂ] E) : pullOp w (S - T) = pullOp w S - pullOp w T := by
  refine LinearMap.ext fun u => ?_; simp [pullOp_apply]

lemma pullOp_smul (c : ℂ) (T : E →L[ℂ] E) : pullOp w (c • T) = c • pullOp w T := by
  refine LinearMap.ext fun u => ?_; simp [pullOp_apply]

lemma pullOp_one (hw : ∀ a, 0 < w a) : pullOp w (1 : E →L[ℂ] E) = LinearMap.id := by
  refine LinearMap.ext fun u => ?_; simp [pullOp_apply, ofW_toW hw]

lemma pullOp_sum {κ : Type*} (t : Finset κ) (T : κ → E →L[ℂ] E) :
    pullOp w (∑ k ∈ t, T k) = ∑ k ∈ t, pullOp w (T k) := by
  classical
  induction t using Finset.induction_on with
  | empty => refine LinearMap.ext fun u => ?_; simp [pullOp_apply]
  | insert k t hk ih => rw [sum_insert hk, sum_insert hk, pullOp_add, ih]

/-- Diagonal multipliers commute with the scaling. -/
lemma pullOp_diagCLM (hw : ∀ a, 0 < w a) (g : ι → ℂ) : pullOp w (diagCLM g) = mulL g := by
  refine LinearMap.ext fun u => funext fun a => ?_
  rw [pullOp_apply, ofW_apply, diagCLM_apply, toW_apply, mulL_apply]
  field_simp [sqw_ne hw a]

/-- Real diagonal multipliers: `pullOp (diag k) = dgL k` (L8's real diagonal). -/
lemma pullOp_diagCLM_cx (hw : ∀ a, 0 < w a) (k : ι → ℝ) : pullOp w (diagCLM (cx k)) = dgL k := by
  rw [pullOp_diagCLM hw, dgL_eq_mulL]

lemma nrm_dg_eq (hw : ∀ a, 0 < w a) (k : ι → ℝ) (u : ι → ℂ) :
    nrm w (dg k u) = ‖diagCLM (cx k) (toW w u)‖ := by
  rw [← nrm_pullOp hw, pullOp_diagCLM_cx hw, dgL_apply]

/-- **Operator norms**: L8's `OpLe w (pullOp T) β ↔ ‖T‖ ≤ β`. -/
lemma opLe_pullOp_iff (hw : ∀ a, 0 < w a) {T : E →L[ℂ] E} {β : ℝ} (hβ : 0 ≤ β) :
    OpLe w (pullOp w T) β ↔ ‖T‖ ≤ β := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  constructor
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hβ fun x => ?_
    have := h (ofW w x)
    rwa [nrm_pullOp hw, toW_ofW hw, nrm_ofW hw] at this
  · intro h u
    rw [nrm_pullOp hw, ← norm_toW hw0]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable (w)

/-- A seminorm of the weighted space as a seminorm of `E`. -/
def snE (D : Seminorm ℂ (ι → ℂ)) : Seminorm ℂ E := D.comp (ofW w)

variable {w}

lemma snE_toW (hw : ∀ a, 0 < w a) (D : Seminorm ℂ (ι → ℂ)) (u : ι → ℂ) :
    snE w D (toW w u) = D u := by
  rw [snE, Seminorm.comp_apply, ofW_toW hw]

/-! ### The dual similarity -/

/-- `dualSim Ψ = (Ψ⁻¹)†`, the similarity of the opposite sign (B2 O9: `Ψ = (Φ^†)⁻¹`). -/
def dualSim (Ψ : E ≃L[ℂ] E) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint (Ψ.symm : E →L[ℂ] E))
    (ContinuousLinearMap.adjoint (Ψ : E →L[ℂ] E))
    (fun x => ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)
    (fun x => ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)

/-- `liftCLM (dualSim Ψ) g = (liftCLM Ψ ḡ)†`. -/
lemma liftCLM_dualSim (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) :
    liftCLM (dualSim Ψ) g =
      ContinuousLinearMap.adjoint (liftCLM Ψ (fun a => conj (g a))) := by
  ext1 x
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, liftCLM_apply, liftCLM_apply]
  change inner ℂ v (ContinuousLinearMap.adjoint (Ψ.symm : E →L[ℂ] E)
    (diagCLM g (ContinuousLinearMap.adjoint (Ψ : E →L[ℂ] E) x))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left
    (diagCLM g), adjoint_diagCLM, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- **Adjoint of a lift**: `(liftCLM Ψ g)† = liftCLM (dualSim Ψ) ḡ`. -/
lemma adjoint_liftCLM (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) :
    ContinuousLinearMap.adjoint (liftCLM Ψ g) = liftCLM (dualSim Ψ) (fun a => conj (g a)) := by
  rw [liftCLM_dualSim]
  congr 2; funext a; exact (Complex.conj_conj _).symm

lemma liftCLM_dualSim_dualSim (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) :
    liftCLM (dualSim (dualSim Ψ)) g = liftCLM Ψ g := by
  rw [liftCLM_dualSim, liftCLM_dualSim, ContinuousLinearMap.adjoint_adjoint]
  congr 1; funext a; exact Complex.conj_conj _

/-- The lift error is transported with its adjoint:
`(liftCLM Ψ g − diag g)† = liftCLM (dualSim Ψ) ḡ − diag ḡ`. -/
lemma adjoint_liftErr (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) :
    ContinuousLinearMap.adjoint (liftCLM Ψ g - diagCLM g) =
      liftCLM (dualSim Ψ) (fun a => conj (g a)) - diagCLM (fun a => conj (g a)) := by
  rw [map_sub, adjoint_liftCLM, adjoint_diagCLM]

end CriticalCounting.Walks.Prop31.Glue
