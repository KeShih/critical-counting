import CriticalCounting.Walks.Prop31.Transport.Cond

/-!
# Sec8/Ops: abstract same-sign lifts on the weighted `ℓ²` space (B3 §1.3, I-Lift)

Lane L8. Paper (§6, tex 476–495, quoted from B2): "A function `f` of the assignment becomes
`f̃ = Φ f Φ^{-1}` … Use the adjoints for real symbols as `f̃^-`, extending complex linearly. An
unspecified tilde permits either sign. Products and analytic identities are preserved."

We work on Lane L4's space (`Transport/Hilb.lean`): vectors `ι → ℂ` (`ι` finite), weighted inner
product `ip w`, squared norm `nsq w`, norm `nrm w`, real diagonal multipliers `dg k`.

`LiftSys w` packages the two lifts (`L true` = plus, `L false` = minus) as maps from symbols
`ι → ℂ` to linear operators that are, for each sign, **multiplicative, additive and unital**
(this is exactly what conjugation by one common similarity gives — the coordinator's note on
I-AO: all lifts of one sign come from one similarity) and **adjoint to each other** on conjugate
symbols. The functional calculus of I-Lift(c) is then *by definition*: `T(ỹ, ỹ')` is the lift of
the symbol `T ∘ (y, y')`.

Main definitions: `Op`, `cx` (real symbol as complex), `dgL` (diagonal as a linear map),
`LiftSys`, `LiftSys.Lr` (lift of a real symbol), `LiftSys.err` (`f̃ - f`), `nrmSN` and `sumSN`
(sum-of-norms seminorms), `OpLe` (operator-norm bound).
Main lemmas: `map_zero`, `map_sub`, `map_neg`, `map_sum`, `map_smul_const`, `comm`, `Lr_adj`
(`(f̃^±)^* = f̃^∓` for real `f`), `err_adj`.

Deviation: the lift is abstract (any multiplicative, unital, additive, adjoint-paired family);
L6's `liftP`/`liftM` must be shown to form a `LiftSys` at assembly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {ι : Type*} [Fintype ι]

/-- Linear operators on `ι → ℂ`. -/
abbrev Op (ι : Type*) := (ι → ℂ) →ₗ[ℂ] (ι → ℂ)

/-- A real symbol viewed as a complex one. -/
def cx (k : ι → ℝ) : ι → ℂ := fun x => (k x : ℂ)

/-- The real diagonal multiplier as a linear map. -/
def dgL (k : ι → ℝ) : Op ι where
  toFun := dg k
  map_add' := dg_add k
  map_smul' a u := dg_smul k a u

@[simp] lemma dgL_apply (k : ι → ℝ) (u : ι → ℂ) : dgL k u = dg k u := rfl

/-- The two lifts of one assignment system. -/
structure LiftSys (ι : Type*) [Fintype ι] (w : ι → ℝ) where
  L : Bool → (ι → ℂ) → Op ι
  map_mul : ∀ s f g, L s (f * g) = L s f ∘ₗ L s g
  map_add : ∀ s f g, L s (f + g) = L s f + L s g
  map_const : ∀ s (c : ℂ), L s (fun _ => c) = c • LinearMap.id
  adj : ∀ s f u z, ip w (L s f u) z = ip w u (L (!s) (star f) z)

namespace LiftSys

variable {w : ι → ℝ} (Λ : LiftSys ι w)

lemma map_zero (s : Bool) : Λ.L s 0 = 0 := by
  have := Λ.map_const s 0
  rw [zero_smul] at this
  exact this

lemma map_one (s : Bool) : Λ.L s 1 = LinearMap.id := by
  have := Λ.map_const s 1
  rw [one_smul] at this
  exact this

lemma map_neg (s : Bool) (f : ι → ℂ) : Λ.L s (-f) = -Λ.L s f := by
  have h := Λ.map_add s f (-f)
  rw [add_neg_cancel, map_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma map_sub (s : Bool) (f g : ι → ℂ) : Λ.L s (f - g) = Λ.L s f - Λ.L s g := by
  rw [sub_eq_add_neg, Λ.map_add, Λ.map_neg, ← sub_eq_add_neg]

lemma map_sum (s : Bool) {κ : Type*} (t : Finset κ) (f : κ → ι → ℂ) :
    Λ.L s (∑ k ∈ t, f k) = ∑ k ∈ t, Λ.L s (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [map_zero]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, Λ.map_add, ih]

lemma map_smul_const (s : Bool) (c : ℂ) (f : ι → ℂ) :
    Λ.L s (fun x => c * f x) = c • Λ.L s f := by
  have h := Λ.map_mul s (fun _ => c) f
  rw [Λ.map_const] at h
  have e : (fun x => c * f x) = (fun _ => c) * f := rfl
  rw [e, h]; ext u x; simp

lemma comm (s : Bool) (f g : ι → ℂ) : Λ.L s f ∘ₗ Λ.L s g = Λ.L s g ∘ₗ Λ.L s f := by
  rw [← Λ.map_mul, ← Λ.map_mul, mul_comm]

lemma comm_apply (s : Bool) (f g : ι → ℂ) (u : ι → ℂ) :
    Λ.L s f (Λ.L s g u) = Λ.L s g (Λ.L s f u) := by
  have := congrArg (fun T : Op ι => T u) (Λ.comm s f g); simpa using this

lemma mul_apply (s : Bool) (f g : ι → ℂ) (u : ι → ℂ) :
    Λ.L s (f * g) u = Λ.L s f (Λ.L s g u) := by rw [Λ.map_mul]; rfl

/-- Lift of a real symbol. -/
def Lr (s : Bool) (k : ι → ℝ) : Op ι := Λ.L s (cx k)

/-- The lift error `f̃^s - f` of a real symbol. -/
def err (s : Bool) (k : ι → ℝ) : Op ι := Λ.Lr s k - dgL k

lemma star_cx (k : ι → ℝ) : star (cx k) = cx k := by
  funext x; simp [cx]

/-- `(f̃^s)^* = f̃^{¬s}` for real `f`. -/
lemma Lr_adj (s : Bool) (k : ι → ℝ) (u z : ι → ℂ) :
    ip w (Λ.Lr s k u) z = ip w u (Λ.Lr (!s) k z) := by
  unfold Lr; rw [Λ.adj, star_cx]

lemma err_adj (s : Bool) (k : ι → ℝ) (u z : ι → ℂ) :
    ip w (Λ.err s k u) z = ip w u (Λ.err (!s) k z) := by
  unfold err
  simp only [LinearMap.sub_apply, dgL_apply]
  rw [ip_sub_left, ip_sub_right, Λ.Lr_adj, ip_dg_left]

lemma Lr_eq (s : Bool) (k : ι → ℝ) (u : ι → ℂ) : Λ.Lr s k u = dg k u + Λ.err s k u := by
  simp [err]

end LiftSys

/-! ### Seminorms and operator bounds -/

variable {w : ι → ℝ}

/-- `nrm w (a • u) = ‖a‖ nrm w u`. -/
lemma nrm_smul (a : ℂ) (u : ι → ℂ) : nrm w (a • u) = ‖a‖ * nrm w u := by
  unfold nrm; rw [nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The sum-of-norms seminorm `u ↦ Σ_k ‖T_k u‖`. -/
def sumSN (hw : ∀ x, 0 ≤ w x) {κ : Type*} (t : Finset κ) (T : κ → Op ι) :
    Seminorm ℂ (ι → ℂ) where
  toFun u := ∑ k ∈ t, nrm w (T k u)
  map_zero' := by simp [nrm, nsq]
  add_le' u v := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => by rw [map_add]; exact nrm_add_le hw _ _
  neg' u := by
    refine sum_congr rfl fun k _ => ?_
    rw [map_neg]; unfold nrm; rw [nsq_neg]
  smul' a u := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, nrm_smul]

lemma sumSN_apply (hw : ∀ x, 0 ≤ w x) {κ : Type*} (t : Finset κ) (T : κ → Op ι) (u : ι → ℂ) :
    sumSN hw t T u = ∑ k ∈ t, nrm w (T k u) := rfl

/-- `(Σ_k ‖T_k u‖)² ≤ |t| Σ_k ‖T_k u‖²`. -/
lemma sumSN_sq_le (hw : ∀ x, 0 ≤ w x) {κ : Type*} (t : Finset κ) (T : κ → Op ι) (u : ι → ℂ) :
    sumSN hw t T u ^ 2 ≤ t.card * ∑ k ∈ t, nsq w (T k u) := by
  rw [sumSN_apply]
  have h := sq_sum_le_card_mul_sum_sq (s := t) (f := fun k => nrm w (T k u))
  simpa [nrm_sq hw] using h

/-- `‖T_k u‖ ≤ Σ_k ‖T_k u‖`. -/
lemma nrm_le_sumSN (hw : ∀ x, 0 ≤ w x) {κ : Type*} {t : Finset κ} (T : κ → Op ι) {k : κ}
    (hk : k ∈ t) (u : ι → ℂ) : nrm w (T k u) ≤ sumSN hw t T u := by
  rw [sumSN_apply]
  exact single_le_sum (f := fun k => nrm w (T k u)) (fun _ _ => nrm_nonneg _) hk

/-- Operator-norm bound `‖T‖ ≤ β`. -/
def OpLe (w : ι → ℝ) (T : Op ι) (β : ℝ) : Prop := ∀ u, nrm w (T u) ≤ β * nrm w u

end CriticalCounting.Walks.Prop31.Sec8
