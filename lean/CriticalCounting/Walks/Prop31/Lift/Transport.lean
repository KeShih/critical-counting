import CriticalCounting.Walks.Prop31.Lift.Induction
import CriticalCounting.Walks.Prop31.FC.Fit

/-!
# Walks Prop 3.1, lane L6: `ℋ_s` as a Euclidean space; Lemma 4.1 from the root perturbation (B2 S6.14)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 518–521):

> At order `R` apply (eq:diag) to the root prefix; the lifted angles differ from the true ones by
> `≤ β` [...] Integrate the joint resolvents on fixed contours inside the analytic domain. The
> diagonal resolvents are bounded, as are their perturbations by the Neumann series. Similarity
> gives a bounded operator `f̃_D`. Its empty input in (eq:blocks) gives (eq:mixed).

Blueprint B2 S6.14 (EXPANDED) and O5 ("`ℋ_s` as `EuclideanSpace ℂ (AsgS W s)` via the unitary
scaling `û(a) = √π(a) u(a)`, recommended").

## Contents

* `AsgS Ω s` (the index set `𝒜_s` as a type), `toE`/`fromE` (the unitary scaling and its inverse),
  `norm_toE_sq : ‖toE u‖² = nrm2 ρ s u`.
* `phiCLE ρ α s : E ≃L[ℂ] E`: the coordinate change `Φ` in orthonormal coordinates (S6.1 gives
  invertibility); `liftCLM_phiCLE`: `liftCLM Φ̂ (f ∘ val) (toE u) = toE (f̃⁺ u)`, i.e. the plus lift
  *is* the similarity transform of FC.0 (`liftCLM` of lane L7).
* `mixed_bound_of_nhds` (S6.14, abstract form): for a fixed open `U ⊇ [0, A₀]^N` there are `γ > 0`,
  `K` (depending only on `N, U, A₀`) such that for any word family, any `R` and any `N` real
  assignment functions `z_l` with values in `[0, A₀]` whose plus lifts are within `γ` of their
  diagonal multipliers on `ℋ_R`, and every `f` holomorphic on `U` with `|f| ≤ 1`:
  `c_R² Σ_{|a| = R} π(a) |∂_a (f ∘ z)(∅)|² ≤ K²`. (Uses L7's `FC.lift_bound_of_nhds`.)

## Deviations
None (the readout's coordinates are arbitrary real assignment functions here; the angles of
directed starts are plugged in in `Lemma41.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg FC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The index set `𝒜_s` of `ℋ_s` as a type. -/
abbrev AsgS (Ω : ι → Type*) (s : ℕ) := {a : Asg Ω // sz a ≤ s}

section Scaling

variable (ρ : ∀ j, Ω j → ℝ) (s : ℕ)

/-- Orthonormal coordinates: `û(a) = √π(a) u(a)` on `𝒜_s`. -/
def toE (u : Asg Ω → ℂ) : EuclideanSpace ℂ (AsgS Ω s) :=
  WithLp.toLp 2 (fun a => ((√(wt ρ a.1) : ℝ) : ℂ) * u a.1)

/-- The inverse scaling (extended by `0` outside `𝒜_s`). -/
def fromE (x : EuclideanSpace ℂ (AsgS Ω s)) : Asg Ω → ℂ :=
  fun a => if h : sz a ≤ s then x ⟨a, h⟩ / ((√(wt ρ a) : ℝ) : ℂ) else 0

lemma toE_apply (u : Asg Ω → ℂ) (a : AsgS Ω s) :
    toE ρ s u a = ((√(wt ρ a.1) : ℝ) : ℂ) * u a.1 := rfl

variable {ρ}

lemma sqrt_wt_ne {hρ : ∀ j ω, 0 < ρ j ω} (a : Asg Ω) : ((√(wt ρ a) : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(wt ρ a) := Real.sqrt_pos.mpr (wt_pos hρ a)
  exact_mod_cast this.ne'

lemma toE_fromE (hρ : ∀ j ω, 0 < ρ j ω) (x : EuclideanSpace ℂ (AsgS Ω s)) :
    toE ρ s (fromE ρ s x) = x := by
  ext a
  rw [toE_apply, fromE, dif_pos a.2]
  have := sqrt_wt_ne (hρ := hρ) a.1
  field_simp

lemma fromE_toE (hρ : ∀ j ω, 0 < ρ j ω) (u : Asg Ω → ℂ) {a : Asg Ω} (ha : sz a ≤ s) :
    fromE ρ s (toE ρ s u) a = u a := by
  rw [fromE, dif_pos ha, toE_apply]
  have := sqrt_wt_ne (hρ := hρ) a
  field_simp

lemma toE_congr {u v : Asg Ω → ℂ} (h : ∀ a, sz a ≤ s → u a = v a) : toE ρ s u = toE ρ s v := by
  ext a; rw [toE_apply, toE_apply, h a.1 a.2]

lemma toE_add (u v : Asg Ω → ℂ) : toE ρ s (u + v) = toE ρ s u + toE ρ s v := by
  ext a; simp only [toE_apply, Pi.add_apply, PiLp.add_apply]; ring

lemma toE_sub (u v : Asg Ω → ℂ) : toE ρ s (u - v) = toE ρ s u - toE ρ s v := by
  ext a; simp only [toE_apply, Pi.sub_apply, PiLp.sub_apply]; ring

lemma toE_smul (c : ℂ) (u : Asg Ω → ℂ) : toE ρ s (c • u) = c • toE ρ s u := by
  ext a; simp only [toE_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma fromE_add (x y : EuclideanSpace ℂ (AsgS Ω s)) :
    fromE ρ s (x + y) = fromE ρ s x + fromE ρ s y := by
  funext a; simp only [fromE, Pi.add_apply, PiLp.add_apply]
  split_ifs <;> ring

lemma fromE_smul (c : ℂ) (x : EuclideanSpace ℂ (AsgS Ω s)) :
    fromE ρ s (c • x) = c • fromE ρ s x := by
  funext a; simp only [fromE, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `‖û‖² = Σ_{a ∈ 𝒜_s} π(a) |u(a)|²`. -/
lemma norm_toE_sq (hρ : ∀ j ω, 0 < ρ j ω) (u : Asg Ω → ℂ) : ‖toE ρ s u‖ ^ 2 = nrm2 ρ s u := by
  rw [EuclideanSpace.norm_sq_eq, nrm2]
  rw [Finset.sum_subtype (As s) (p := fun a : Asg Ω => sz a ≤ s) (fun a => mem_As)]
  refine sum_congr rfl fun a _ => ?_
  rw [toE_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (wt_pos hρ a.1).le]

end Scaling

/-! ### Locality of `Φ`, `Φ⁻¹` and the similarity on `ℋ_s` -/

lemma phi_congr (α : ℝ) {g g' : Asg Ω → ℂ} {a : Asg Ω} (h : ∀ b, Sub b a → g b = g' b) :
    phi α g a = phi α g' a := by
  rw [phi_apply', phi_apply']
  congr 1
  exact sum_congr rfl fun b hb => by rw [h b (mem_subs.mp hb)]

lemma phiInv_congr (α : ℝ) {u u' : Asg Ω → ℂ} {a : Asg Ω} (h : ∀ b, Sub b a → u b = u' b) :
    phiInv α u a = phiInv α u' a := by
  unfold phiInv
  exact sum_congr rfl fun b hb => by rw [h b (mem_subs.mp hb)]

lemma phi_smul (α : ℝ) (c : ℂ) (g : Asg Ω → ℂ) : phi α (c • g) = c • phi α g := by
  funext a
  simp only [phi_apply', Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun b _ => by ring

lemma phiInv_add (α : ℝ) (u v : Asg Ω → ℂ) : phiInv α (u + v) = phiInv α u + phiInv α v := by
  funext a; simp only [phiInv, Pi.add_apply, add_div, sum_add_distrib]

lemma phiInv_smul (α : ℝ) (c : ℂ) (u : Asg Ω → ℂ) : phiInv α (c • u) = c • phiInv α u := by
  funext a; simp only [phiInv, Pi.smul_apply, smul_eq_mul, mul_sum, mul_div_assoc]

section Sim

variable {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (α : ℝ) (s : ℕ)

/-- `Φ` in orthonormal coordinates, as a linear map. -/
def phiHat : EuclideanSpace ℂ (AsgS Ω s) →ₗ[ℂ] EuclideanSpace ℂ (AsgS Ω s) where
  toFun x := toE ρ s (phi α (fromE ρ s x))
  map_add' x y := by rw [fromE_add, phi_add, toE_add]
  map_smul' c x := by rw [fromE_smul, phi_smul, toE_smul]; rfl

/-- `Φ⁻¹` in orthonormal coordinates, as a linear map. -/
def phiInvHat : EuclideanSpace ℂ (AsgS Ω s) →ₗ[ℂ] EuclideanSpace ℂ (AsgS Ω s) where
  toFun x := toE ρ s (phiInv α (fromE ρ s x))
  map_add' x y := by rw [fromE_add, phiInv_add, toE_add]
  map_smul' c x := by rw [fromE_smul, phiInv_smul, toE_smul]; rfl

include hρ in
/-- `fromE ∘ toE` is the identity on `𝒜_s`, which is all that `Φ`, `Φ⁻¹` read below `𝒜_s`. -/
lemma toE_phi_fromE_toE (u : Asg Ω → ℂ) :
    toE ρ s (phi α (fromE ρ s (toE ρ s u))) = toE ρ s (phi α u) :=
  toE_congr s fun _ ha => phi_congr α fun _ hb => fromE_toE s hρ u ((sz_le_of_sub hb).trans ha)

include hρ in
lemma toE_phiInv_fromE_toE (u : Asg Ω → ℂ) :
    toE ρ s (phiInv α (fromE ρ s (toE ρ s u))) = toE ρ s (phiInv α u) :=
  toE_congr s fun _ ha => phiInv_congr α fun _ hb => fromE_toE s hρ u ((sz_le_of_sub hb).trans ha)

variable {α}

/-- `Φ̂ = toE ∘ Φ ∘ fromE` as a continuous linear equivalence of `ℋ_s` (S6.1). -/
def phiCLE (hα : 0 < α) : EuclideanSpace ℂ (AsgS Ω s) ≃L[ℂ] EuclideanSpace ℂ (AsgS Ω s) :=
  (LinearEquiv.ofLinearMap (phiHat (ρ := ρ) α s) (phiInvHat (ρ := ρ) α s)
    (by
      ext1 x
      change toE ρ s (phi α (fromE ρ s (toE ρ s (phiInv α (fromE ρ s x))))) = x
      rw [toE_phi_fromE_toE hρ, phi_phiInv hα, toE_fromE s hρ])
    (by
      ext1 x
      change toE ρ s (phiInv α (fromE ρ s (toE ρ s (phi α (fromE ρ s x))))) = x
      rw [toE_phiInv_fromE_toE hρ, phiInv_phi hα, toE_fromE s hρ])).toContinuousLinearEquiv

lemma phiCLE_toE (hα : 0 < α) (u : Asg Ω → ℂ) :
    phiCLE hρ s hα (toE ρ s u) = toE ρ s (phi α u) := by
  change toE ρ s (phi α (fromE ρ s (toE ρ s u))) = _
  exact toE_phi_fromE_toE hρ α s u

lemma phiCLE_symm_toE (hα : 0 < α) (u : Asg Ω → ℂ) :
    (phiCLE hρ s hα).symm (toE ρ s u) = toE ρ s (phiInv α u) := by
  change toE ρ s (phiInv α (fromE ρ s (toE ρ s u))) = _
  exact toE_phiInv_fromE_toE hρ α s u

lemma diagCLM_toE (f : Asg Ω → ℂ) (u : Asg Ω → ℂ) :
    diagCLM (fun a : AsgS Ω s => f a.1) (toE ρ s u) = toE ρ s (mulF f u) := by
  ext a; rw [diagCLM_apply, toE_apply, toE_apply, mulF]; ring

/-- The plus lift in orthonormal coordinates is L7's `liftCLM` by the similarity `Φ̂`. -/
theorem liftCLM_phiCLE (hα : 0 < α) (f : Asg Ω → ℂ) (u : Asg Ω → ℂ) :
    liftCLM (phiCLE hρ s hα) (fun a : AsgS Ω s => f a.1) (toE ρ s u) = toE ρ s (liftP α f u) := by
  rw [liftCLM_apply, phiCLE_symm_toE, diagCLM_toE, phiCLE_toE]
  rfl

end Sim

/-! ### Operator norms from weighted bounds and back -/

section Norms

variable {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {s : ℕ}

include hρ in
lemma opNorm_le_of_nrm2 {T : EuclideanSpace ℂ (AsgS Ω s) →L[ℂ] EuclideanSpace ℂ (AsgS Ω s)}
    {F : (Asg Ω → ℂ) → Asg Ω → ℂ} (hT : ∀ u, T (toE ρ s u) = toE ρ s (F u)) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ u, nrm2 ρ s (F u) ≤ c ^ 2 * nrm2 ρ s u) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [← toE_fromE s hρ x, hT]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toE_sq s hρ, norm_toE_sq s hρ]
  exact hb _

include hρ in
lemma nrm2_le_of_opNorm {T : EuclideanSpace ℂ (AsgS Ω s) →L[ℂ] EuclideanSpace ℂ (AsgS Ω s)}
    {F : (Asg Ω → ℂ) → Asg Ω → ℂ} (hT : ∀ u, T (toE ρ s u) = toE ρ s (F u)) {K : ℝ}
    (hK : ‖T‖ ≤ K) (u : Asg Ω → ℂ) : nrm2 ρ s (F u) ≤ K ^ 2 * nrm2 ρ s u := by
  rw [← norm_toE_sq s hρ, ← norm_toE_sq s hρ, ← hT, ← mul_pow]
  have h1 := T.le_opNorm (toE ρ s u)
  have h2 : ‖T‖ * ‖toE ρ s u‖ ≤ K * ‖toE ρ s u‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2

end Norms

/-! ### S6.14, abstract form -/

/-- **B2 S6.14 (abstract)**: for a fixed open `U ⊇ [0, A₀]^N` there are `γ > 0` and `K` such that
whenever the plus lifts of `N` real assignment functions with values in `[0, A₀]` are within `γ`
of their diagonal multipliers on `ℋ_R`, every `f` holomorphic and bounded by one on `U` has
`c_R² Σ_{|a| = R} π(a) |∂_a (f ∘ z)(∅)|² ≤ K²`. -/
theorem mixed_bound_of_nhds {N : ℕ} (U : Set (Fin N → ℂ)) (hU : IsOpen U) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (hbox : ∀ y : Fin N → ℝ, (∀ l, 0 ≤ y l ∧ y l ≤ A₀) → (fun l => (y l : ℂ)) ∈ U) :
    ∃ γ K : ℝ, 0 < γ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
      [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (ρ : ∀ j, Ω j → ℝ), (∀ j ω, 0 < ρ j ω) →
      ∀ (α : ℝ), 0 < α → ∀ (R : ℕ) (z : Fin N → Asg Ω → ℝ), (∀ l a, 0 ≤ z l a ∧ z l a ≤ A₀) →
      (∀ l u, nrm2 ρ R (fun a => liftP α (fun a => (z l a : ℂ)) u a - mulF (fun a => (z l a : ℂ)) u a)
        ≤ γ ^ 2 * nrm2 ρ R u) →
      ∀ f : (Fin N → ℂ) → ℂ, DifferentiableOn ℂ f U → (∀ ζ ∈ U, ‖f ζ‖ ≤ 1) →
        cK α R ^ 2 * ∑ a ∈ univ.filter (fun a : Asg Ω => sz a = R),
          wt ρ a * ‖mdiff (fun a => f (fun l => (z l a : ℂ))) emp a‖ ^ 2 ≤ K ^ 2 := by
  obtain ⟨γ, K, hγ, hFC⟩ := lift_bound_of_nhds U hU A₀ hA₀ hbox
  refine ⟨γ, K, hγ, ?_⟩
  intro ι _ _ Ω _ _ ρ hρ α hα R z hz hpert f hf hf1
  set Ψ := phiCLE hρ R hα
  have hlift : ∀ l, ‖liftCLM Ψ (fun a : AsgS Ω R => ((z l a.1 : ℝ) : ℂ))
      - diagCLM (fun a : AsgS Ω R => ((z l a.1 : ℝ) : ℂ))‖ ≤ γ := by
    intro l
    refine opNorm_le_of_nrm2 hρ (F := fun u a => liftP α (fun a => (z l a : ℂ)) u a
      - mulF (fun a => (z l a : ℂ)) u a) (fun u => ?_) hγ.le (hpert l)
    rw [sub_apply, liftCLM_phiCLE hρ R hα (fun a => (z l a : ℂ)),
      diagCLM_toE R (fun a => (z l a : ℂ)), ← toE_sub]
    rfl
  have hK := hFC Ψ (fun l a => z l a.1) (fun l a => hz l a.1) hlift f hf hf1
  have hb := nrm2_le_of_opNorm hρ (T := liftCLM Ψ (fun a : AsgS Ω R =>
      f (fun l => ((z l a.1 : ℝ) : ℂ))))
    (F := liftP α (fun a => f (fun l => (z l a : ℂ))))
    (fun u => liftCLM_phiCLE hρ R hα (fun a => f (fun l => (z l a : ℂ))) u) hK eEmp
  rw [Sys.nrm2_eEmp, mul_one] at hb
  refine le_trans ?_ hb
  rw [nrm2, mul_sum]
  have hsub : univ.filter (fun a : Asg Ω => sz a = R) ⊆ As R := fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha; rw [mem_As]; omega
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
    mul_nonneg (wt_pos hρ a).le (sq_nonneg _))
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [liftP_eEmp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha]
  ring

end CriticalCounting.Walks.Prop31.Lift
