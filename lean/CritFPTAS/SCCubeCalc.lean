import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# SNCUBE: the cube calculus, part 1 — the status law (K7) and the vector field (K8)

Workstream `sncube` (spin-core generic layer, `reports/simplify/SPINCORE-SIMPLIFIED.md` §6.1 Phase 1,
"the (K7)/(K8)/(K10) cube calculus"); design log `reports/SCCUBE-design.md`.  Graph-free: the
coordinates `u_q ∈ [0,1]` are indexed by an arbitrary finite type `Q` (the ordered edges in the
source), statuses by an arbitrary finite type `E` (the real terminal occurrences).

Sources (verbatim excerpts; `proof/projection.md` §2):

* (K7): "For each real terminal occurrence `(v,a)`, promote the cut to `a` independently with
  probability `h(u_{va})` given the coordinates. … For a fixed slot write `R_z` for the status
  average of `C_z D_z` … `R_z = R_z^0 ∏_{v∈T_z}(1 − h(u_{vz}))`, (K7) where `R_z^0` uses those marks
  forced absent. Indeed any of them removes `z` when promoted. … Consequently `R_z^0` is
  independent of every `u_q, q ∈ Q_z`."
* (K8): "Within `Q_z` fix an order. Write `W_q = 1 − h(u_q)` for `(v,z), v ∈ T_z` and `1` otherwise.
  Put `L_q = (∫_0^1 W_q(s) ds) f_±(u_q)` … Define a vector field with nonzero components only on
  this set by `V_{z,q} = R_z^0 ∏_{p<q} L_p (∫_0^{u_q}(W_q(s) − L_q(s)) ds) ∏_{p>q} W_p`. The
  component vanishes on its own two faces. Differentiating in `u_q` and telescoping gives
  `div V_z = R_z − R̃_z`, `R̃_z = R_z^0 ∏_{q∈Q_z} L_q`, `B_z(q,e) = −∂_{u_e} V_{z,q}`. (K8)"

## Generic form (design log §3.1)

* (K7) `k7_status_factor`: for independent Bernoulli(`π_e`) statuses and any `F` vanishing when a
  status in `T` is promoted, the status average equals the average of `F` with `T` forced absent,
  times `∏_{e∈T}(1−π_e)`; `k7_indep`: the forced average does not depend on `π_e`, `e ∈ T`.  The
  structural fact that the remaining statuses do not read the `Q_z` coordinates ("the other
  terminal occurrences avoid `Q_z`") is the consumer's (it is about the source's layout).
* (K8) `k8_field`: for one-variable `W_q, f_q` (continuous, `∫_0^1 f_q = 1`) and `R⁰` not reading the
  `Q_z` coordinates, the field `k8Field` vanishes on its own faces and its divergence is
  `R⁰ ∏ W − R⁰ ∏ L`.  `R = R⁰ ∏ W` is (K7) in the consumer's instance.
* Partial derivatives are one-variable derivatives along `Function.update` (`pderiv`).

## Statements (frozen; hashes in the design log)

Targets: `k7_status_factor`, `k7_indep`, `k8_field`.
Nodes: `telescope_prod` (the (K8)/TELESCOPE identity), `Gq_zero`, `Gq_one`, `k8Field_face`,
`k8Field_update`, `pderiv_k8Field` (all proved); (K7) helpers `statusAvg_split`,
`update_funSplitAt_symm`, `k7_one`, `statusAvg_indep_one` (proved).  Sorry-free.

Reused: Mathlib `Finset.prod_add_ordered`, `Continuous.integral_hasStrictDerivAt`,
`intervalIntegral.integral_sub`, `intervalIntegral.integral_const_mul`, `Equiv.funSplitAt`,
`Fintype.prod_eq_mul_prod_subtype_ne`, `Fintype.sum_prod_type`, `Fintype.sum_bool`.
(Docstring corrected in round 1: the node is `pderiv_k8Field`, and `Fintype.prod_sum` is not used
here.)  **Consumer obligation K8-SMOOTH**: (K10) needs the fields `k8Field` to be `C²` on `ℝ^Q`;
this holds when `W = 1 − h` and `f_±` are `C²` (`h` extended by its constant plateaux, `f_±` by zero;
`C^∞` in the source), not merely `C¹`.
-/

namespace CritFPTAS.SCCube

open Finset

/-! ## Partial derivatives and the unit cube -/

/-- The partial derivative of `F : (Q → ℝ) → ℂ` in the coordinate `e` at `u`. -/
noncomputable def pderiv {Q : Type*} [DecidableEq Q] (F : (Q → ℝ) → ℂ) (e : Q) (u : Q → ℝ) : ℂ :=
  deriv (fun x : ℝ => F (Function.update u e x)) (u e)

/-- The unit cube `[0,1]^Q`. -/
def unitCube (Q : Type*) : Set (Q → ℝ) := Set.Icc 0 1

/-! ## (K7): the status law -/

section K7

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Bernoulli product weight of a status configuration (`true` = promoted). -/
def statusWt (π : E → ℝ) (σ : E → Bool) : ℝ := ∏ e, if σ e then π e else 1 - π e

/-- The status average `E_S[F]` under independent Bernoulli(`π_e`) statuses. -/
noncomputable def statusAvg (π : E → ℝ) (F : (E → Bool) → ℂ) : ℂ :=
  ∑ σ : E → Bool, (statusWt π σ : ℂ) * F σ

/-- Force the statuses in `T` absent. -/
def forceAbsent (T : Finset E) (σ : E → Bool) : E → Bool := fun e => if e ∈ T then false else σ e

/-- Splitting the status average at one coordinate `e₀`: `E_S[H] = Σ_b Σ_τ w_b(e₀) P(τ) H(b, τ)`. -/
theorem statusAvg_split (π : E → ℝ) (e₀ : E) (H : (E → Bool) → ℂ) :
    statusAvg π H = ∑ b : Bool, ∑ τ : {j // j ≠ e₀} → Bool,
      (((if b then π e₀ else 1 - π e₀) * ∏ j, if τ j then π j else 1 - π j : ℝ) : ℂ) *
        H ((Equiv.funSplitAt e₀ Bool).symm (b, τ)) := by
  unfold statusAvg
  rw [← Equiv.sum_comp (Equiv.funSplitAt e₀ Bool).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun τ _ => ?_
  congr 2
  unfold statusWt
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ e₀]
  congr 1
  · simp [Equiv.funSplitAt_symm_apply]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Equiv.funSplitAt_symm_apply, j.2]

omit [Fintype E] in
theorem update_funSplitAt_symm (e₀ : E) (b b' : Bool) (τ : {j // j ≠ e₀} → Bool) :
    Function.update ((Equiv.funSplitAt e₀ Bool).symm (b, τ)) e₀ b' =
      (Equiv.funSplitAt e₀ Bool).symm (b', τ) := by
  funext j
  by_cases hj : j = e₀
  · subst hj; simp [Equiv.funSplitAt_symm_apply]
  · rw [Function.update_of_ne hj]; simp [Equiv.funSplitAt_symm_apply, hj]

/-- **(K7), one coordinate**: if `F` vanishes when `e₀` is promoted, then
`E_S[F] = (1 − π_{e₀}) E_S[F(e₀ absent)]`. -/
theorem k7_one (π : E → ℝ) (e₀ : E) (F : (E → Bool) → ℂ)
    (hF : ∀ σ, σ e₀ = true → F σ = 0) :
    statusAvg π F =
      statusAvg π (fun σ => F (Function.update σ e₀ false)) * ((1 - π e₀ : ℝ) : ℂ) := by
  rw [statusAvg_split π e₀ F, statusAvg_split π e₀]
  simp only [update_funSplitAt_symm, Fintype.sum_bool]
  have h0 : ∀ τ : {j // j ≠ e₀} → Bool, F ((Equiv.funSplitAt e₀ Bool).symm (true, τ)) = 0 :=
    fun τ => hF _ (by simp [Equiv.funSplitAt_symm_apply])
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, if_true, Bool.false_eq_true, if_false]
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

/-- A function not reading the coordinate `e₀` has a status average independent of `π_{e₀}`. -/
theorem statusAvg_indep_one (π π' : E → ℝ) (e₀ : E) (hπ : ∀ e, e ≠ e₀ → π' e = π e)
    (H : (E → Bool) → ℂ) (hH : ∀ σ b, H (Function.update σ e₀ b) = H σ) :
    statusAvg π' H = statusAvg π H := by
  rw [statusAvg_split π' e₀ H, statusAvg_split π e₀ H]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  have hHb : ∀ τ : {j // j ≠ e₀} → Bool, H ((Equiv.funSplitAt e₀ Bool).symm (true, τ)) =
      H ((Equiv.funSplitAt e₀ Bool).symm (false, τ)) := by
    intro τ
    rw [← update_funSplitAt_symm e₀ false true τ, hH]
  have hP : ∀ τ : {j // j ≠ e₀} → Bool, (∏ j, if τ j then π' j else 1 - π' j) =
      ∏ j, if τ j then π j else 1 - π j := fun τ =>
    Finset.prod_congr rfl fun j _ => by rw [hπ j j.2]
  simp only [hHb, hP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

/-- **(K7)** (`proof/projection.md` §2, verbatim in the module docstring): if `F` vanishes whenever
a status in `T` is promoted, then `E_S[F] = E_S[F(T absent)] ∏_{e∈T}(1 − π_e)`. -/
theorem k7_status_factor (π : E → ℝ) (T : Finset E) (F : (E → Bool) → ℂ)
    (hF : ∀ σ, (∃ e ∈ T, σ e = true) → F σ = 0) :
    statusAvg π F =
      statusAvg π (fun σ => F (forceAbsent T σ)) * ∏ e ∈ T, ((1 - π e : ℝ) : ℂ) := by
  classical
  induction T using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    unfold statusAvg forceAbsent
    simp
  | insert e₀ T he₀ ih =>
    -- force `e₀` first, then the rest
    have h1 := k7_one π e₀ F fun σ h => hF σ ⟨e₀, Finset.mem_insert_self _ _, h⟩
    set G : (E → Bool) → ℂ := fun σ => F (Function.update σ e₀ false) with hG
    have hGv : ∀ σ, (∃ e ∈ T, σ e = true) → G σ = 0 := by
      intro σ ⟨e, he, hσ⟩
      have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
      exact hF _ ⟨e, Finset.mem_insert_of_mem he, by rw [Function.update_of_ne hne]; exact hσ⟩
    have h2 := ih G hGv
    have hfa : ∀ σ, G (forceAbsent T σ) = F (forceAbsent (insert e₀ T) σ) := by
      intro σ
      simp only [hG]
      congr 1
      funext e
      by_cases he : e = e₀
      · subst he
        simp [forceAbsent]
      · rw [Function.update_of_ne he]
        simp only [forceAbsent, Finset.mem_insert, he, false_or]
    rw [h1, h2, Finset.prod_insert he₀]
    simp_rw [hfa]
    ring

/-- **(K7), independence**: the forced average does not depend on `π_e` for `e ∈ T`
("`R_z^0` is independent of every `u_q, q ∈ Q_z`", at the level of the status law). -/
theorem k7_indep (π π' : E → ℝ) (T : Finset E) (h : ∀ e ∉ T, π' e = π e)
    (F : (E → Bool) → ℂ) :
    statusAvg π' (fun σ => F (forceAbsent T σ)) = statusAvg π (fun σ => F (forceAbsent T σ)) := by
  classical
  induction T using Finset.induction_on generalizing π' F with
  | empty =>
    have : π' = π := funext fun e => h e (Finset.notMem_empty e)
    rw [this]
  | insert e₀ T he₀ ih =>
    set π'' : E → ℝ := Function.update π' e₀ (π e₀) with hπ''
    have h'' : ∀ e ∉ T, π'' e = π e := by
      intro e he
      by_cases hee : e = e₀
      · subst hee; simp [hπ'']
      · rw [hπ'', Function.update_of_ne hee]
        exact h e (by simp [hee, he])
    have hstep : statusAvg π' (fun σ => F (forceAbsent (insert e₀ T) σ)) =
        statusAvg π'' (fun σ => F (forceAbsent (insert e₀ T) σ)) := by
      refine statusAvg_indep_one π'' π' e₀ (fun e he => ?_) _ fun σ b => ?_
      · rw [hπ'', Function.update_of_ne he]
      · congr 1
        funext e
        by_cases hee : e = e₀
        · subst hee; simp [forceAbsent]
        · rw [show forceAbsent (insert e₀ T) (Function.update σ e₀ b) e =
            (if e ∈ insert e₀ T then false else Function.update σ e₀ b e) from rfl,
            Function.update_of_ne hee]
          rfl
    have hG : ∀ σ, F (forceAbsent (insert e₀ T) σ) =
        (fun τ => F (Function.update τ e₀ false)) (forceAbsent T σ) := by
      intro σ
      simp only
      congr 1
      funext e
      by_cases hee : e = e₀
      · subst hee; simp [forceAbsent]
      · rw [Function.update_of_ne hee]
        simp only [forceAbsent, Finset.mem_insert, hee, false_or]
    rw [hstep]
    simp_rw [hG]
    exact ih π'' h'' (fun τ => F (Function.update τ e₀ false))

end K7

/-! ## (K8): the vector field -/

section K8

variable {Q : Type*} [Fintype Q] [DecidableEq Q] [LinearOrder Q]

/-- `L_q = (∫_0^1 W_q) f_q`. -/
noncomputable def Lq (W f : Q → ℝ → ℝ) (q : Q) (x : ℝ) : ℝ := (∫ s in (0 : ℝ)..1, W q s) * f q x

/-- `G_q(x) = ∫_0^x (W_q − L_q)`. -/
noncomputable def Gq (W f : Q → ℝ → ℝ) (q : Q) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (W q s - Lq W f q s)

/-- The (K8) vector field: `V_q = R⁰ ∏_{p<q} L_p (∫_0^{u_q}(W_q − L_q)) ∏_{p>q} W_p` on `Q_z`,
zero off `Q_z`. -/
noncomputable def k8Field (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ) (q : Q)
    (u : Q → ℝ) : ℂ :=
  if q ∈ Qz then R0 u * (((∏ p ∈ Qz.filter (· < q), Lq W f p (u p)) * Gq W f q (u q) *
    ∏ p ∈ Qz.filter (q < ·), W p (u p) : ℝ) : ℂ) else 0

/-- `R = R⁰ ∏_{q∈Q_z} W_q` (this is `R_z` by (K7) in the consumer's instance). -/
noncomputable def k8R (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W : Q → ℝ → ℝ) (u : Q → ℝ) : ℂ :=
  R0 u * ((∏ q ∈ Qz, W q (u q) : ℝ) : ℂ)

/-- The physical output `R̃ = R⁰ ∏_{q∈Q_z} L_q`. -/
noncomputable def k8Rt (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ) (u : Q → ℝ) : ℂ :=
  R0 u * ((∏ q ∈ Qz, Lq W f q (u q) : ℝ) : ℂ)

omit [Fintype Q] [DecidableEq Q] in
/-- **TELESCOPE** (`projection.md:128`, "Differentiating in `u_q` and telescoping"):
`Σ_q ∏_{p<q} L_p (W_q − L_q) ∏_{p>q} W_p = ∏ W − ∏ L`. -/
theorem telescope_prod (s : Finset Q) (A B : Q → ℝ) :
    ∑ q ∈ s, (∏ p ∈ s.filter (· < q), B p) * (A q - B q) * ∏ p ∈ s.filter (q < ·), A p =
      ∏ q ∈ s, A q - ∏ q ∈ s, B q := by
  have h := Finset.prod_add_ordered s A (fun q => B q - A q)
  simp only [add_sub_cancel] at h
  rw [h, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

omit [Fintype Q] [DecidableEq Q] [LinearOrder Q] in
theorem Gq_zero (W f : Q → ℝ → ℝ) (q : Q) : Gq W f q 0 = 0 := by
  simp [Gq]

omit [Fintype Q] [DecidableEq Q] [LinearOrder Q] in
/-- `G_q(1) = ∫W − (∫W)(∫f) = 0` when `∫_0^1 f_q = 1`. -/
theorem Gq_one (W f : Q → ℝ → ℝ) (q : Q) (hW : Continuous (W q)) (hf : Continuous (f q))
    (hf1 : ∫ s in (0 : ℝ)..1, f q s = 1) : Gq W f q 1 = 0 := by
  unfold Gq Lq
  rw [intervalIntegral.integral_sub (f := W q) (g := fun s => (∫ s in (0 : ℝ)..1, W q s) * f q s)
    (hW.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hf1, mul_one, sub_self]

omit [Fintype Q] in
/-- "The component vanishes on its own two faces." -/
theorem k8Field_face (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ) (q : Q)
    (hW : Continuous (W q)) (hf : Continuous (f q)) (hf1 : ∫ s in (0 : ℝ)..1, f q s = 1)
    (u : Q → ℝ) (hu : u q = 0 ∨ u q = 1) : k8Field Qz R0 W f q u = 0 := by
  unfold k8Field
  split_ifs
  · rcases hu with h | h <;> rw [h]
    · rw [Gq_zero]; simp
    · rw [Gq_one W f q hW hf hf1]; simp
  · rfl

omit [Fintype Q] in
/-- Along the coordinate `q`, the field is `R⁰ · A · G_q(x) · B` with `A, B` fixed. -/
theorem k8Field_update (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ) (q : Q) (hq : q ∈ Qz)
    (hR0 : ∀ u x, R0 (Function.update u q x) = R0 u) (u : Q → ℝ) (x : ℝ) :
    k8Field Qz R0 W f q (Function.update u q x) =
      R0 u * (((∏ p ∈ Qz.filter (· < q), Lq W f p (u p)) * Gq W f q x *
        ∏ p ∈ Qz.filter (q < ·), W p (u p) : ℝ) : ℂ) := by
  unfold k8Field
  have h1 : ∏ p ∈ Qz.filter (· < q), Lq W f p (Function.update u q x p) =
      ∏ p ∈ Qz.filter (· < q), Lq W f p (u p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Function.update_of_ne (ne_of_lt (Finset.mem_filter.1 hp).2)]
  have h2 : ∏ p ∈ Qz.filter (q < ·), W p (Function.update u q x p) =
      ∏ p ∈ Qz.filter (q < ·), W p (u p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Function.update_of_ne (ne_of_gt (Finset.mem_filter.1 hp).2)]
  rw [if_pos hq, hR0, Function.update_self, h1, h2]

omit [Fintype Q] in
/-- The derivative of the field in its own coordinate (FTC). -/
theorem pderiv_k8Field (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ) (q : Q) (hq : q ∈ Qz)
    (hR0 : ∀ u x, R0 (Function.update u q x) = R0 u) (hW : Continuous (W q))
    (hf : Continuous (f q)) (u : Q → ℝ) :
    pderiv (k8Field Qz R0 W f q) q u =
      R0 u * (((∏ p ∈ Qz.filter (· < q), Lq W f p (u p)) * (W q (u q) - Lq W f q (u q)) *
        ∏ p ∈ Qz.filter (q < ·), W p (u p) : ℝ) : ℂ) := by
  unfold pderiv
  simp_rw [k8Field_update Qz R0 W f q hq hR0 u]
  have hcont : Continuous (fun s => W q s - Lq W f q s) :=
    hW.sub (continuous_const.mul hf)
  have hG : HasDerivAt (Gq W f q) (W q (u q) - Lq W f q (u q)) (u q) :=
    (hcont.integral_hasStrictDerivAt 0 (u q)).hasDerivAt
  have hD : HasDerivAt (fun x => R0 u * (((∏ p ∈ Qz.filter (· < q), Lq W f p (u p)) *
      Gq W f q x * ∏ p ∈ Qz.filter (q < ·), W p (u p) : ℝ) : ℂ))
      (R0 u * (((∏ p ∈ Qz.filter (· < q), Lq W f p (u p)) * (W q (u q) - Lq W f q (u q)) *
        ∏ p ∈ Qz.filter (q < ·), W p (u p) : ℝ) : ℂ)) (u q) :=
    (((hG.const_mul _).mul_const _).ofReal_comp).const_mul _
  exact hD.deriv

omit [Fintype Q] in
/-- **(K8)** (`proof/projection.md` §2, verbatim in the module docstring): for continuous
`W_q, f_q` with `∫_0^1 f_q = 1` and `R⁰` not reading the `Q_z` coordinates, every component of the
field vanishes on its own two faces, and `div V = R⁰ ∏ W − R⁰ ∏ L`. -/
theorem k8_field (Qz : Finset Q) (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ)
    (hW : ∀ q, Continuous (W q)) (hf : ∀ q, Continuous (f q))
    (hf1 : ∀ q, ∫ s in (0 : ℝ)..1, f q s = 1)
    (hR0 : ∀ q ∈ Qz, ∀ u x, R0 (Function.update u q x) = R0 u) :
    (∀ q u, (u q = 0 ∨ u q = 1) → k8Field Qz R0 W f q u = 0) ∧
    (∀ u, ∑ q ∈ Qz, pderiv (k8Field Qz R0 W f q) q u = k8R Qz R0 W u - k8Rt Qz R0 W f u) := by
  refine ⟨fun q u hu => k8Field_face Qz R0 W f q (hW q) (hf q) (hf1 q) u hu, fun u => ?_⟩
  rw [Finset.sum_congr rfl fun q hq => pderiv_k8Field Qz R0 W f q hq (hR0 q hq) (hW q) (hf q) u]
  rw [← Finset.mul_sum, k8R, k8Rt, ← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sum]
  congr 2
  exact telescope_prod Qz (fun q => W q (u q)) (fun q => Lq W f q (u q))

end K8

end CritFPTAS.SCCube
