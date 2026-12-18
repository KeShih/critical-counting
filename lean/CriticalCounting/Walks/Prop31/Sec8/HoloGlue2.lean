import CriticalCounting.Walks.Prop31.Sec8.HoloGlue
import CriticalCounting.Walks.Prop31.Sec8.HoloFirst
import CriticalCounting.Walks.Prop31.Sec8.FirstRow

/-!
# Sec8/HoloGlue2: `FstPert` (first-factor rows) from the formalized analytic data

Lane L8 (analytic inputs of §8). Paper (§8, tex 678–680):

> For the first factor use centered offsets `z_i − z̄` at a moving mean. … The analytic
> observation with `l = √Var h` proves (eq:pert). In the first case this holds uniformly along the
> line of constant tuples. Thus the first bound of (eq:event) has a fixed constant.

L8's cross-lane hypothesis `FstPert hw Λ σ Yr Cp γ` (`FirstRow.lean`) asks for
`PertHyp w Cp γ (fstRow hw Λ σ Yr (fun _ => t) y)` at every row `y` and every tilt vector `t`
(`0 ≤ t ≤ d`, `E t = 1`). Here it is derived from `first_AOIn` (`HoloFirst`) through L12's
`Glue.pertHyp_of_ao_w`:

* inputs `z_l = Yr(y·l)` (`l : Fin d`), box `[0,2]^d`, Taylor data `meanTD` (offsets `z_j − z̄`),
  `κ_i = k1 d t θ i` with `θ = thetaF d`;
* (A4) `D` domination: the centred offset error `ẽrr(z_j) − d⁻¹ Σ_l ẽrr(z_l)` is bounded by
  `Σ_l ‖ẽrr(z_l) u‖ ≤ fstD u` (`nrm_center_le`), both signs;
* `B² = Var z + Var t ≥ |z_j − z̄|²/d` and `≥ Var t`, so `c_B = 1/√d`.

**`fstPert_holo`**: `IsSimLift Λ σ Ψ`, reference angles in `[0,2]`, and input closeness
`OpLe w (Λ.err σ (Yr (y·k))) γ` (all rows `y`, slots `k`) with `γ ≤ rF d hd / 4` give
`FstPert hw Λ σ Yr (CFst d hd) γ`, with the fixed constant
`CFst d hd = aoConst d (K0 …) (K1 …) 1 (MF d hd) (rF d hd) (CFh d hd) (1/√d)`.

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord CriticalCounting.Walks.Prop31.Glue Transport

variable {d : ℕ}

/-! ### The fixed data of `first_AOIn` -/

/-- Tube width of the first factor. -/
def rF (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (first_AOIn hd)
/-- Bound of the first factor. -/
def MF (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (Classical.choose_spec (first_AOIn hd))
/-- The (H1) constant of the first factor. -/
def CFh (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (first_AOIn hd)))

lemma first_spec (hd : 2 ≤ d) : ∀ (h : Fin d → ℝ) (θ : ℝ), slotAvg h = 1 → (∀ i, 0 ≤ h i) →
    (∀ i, h i ≤ d) → 0 < θ → θ ≤ 1 →
    AOIn (lo0 d) (hi2 d) (rF d hd) (meanTD (by omega) 0 2 (rF d hd)) (U1 d)
      (fun i => k1 d h θ i) (MF d hd) (fun i => ((h i ^ θ : ℝ) : ℂ)) (CFh d hd)
      (√(Sec8.var h)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (first_AOIn hd)))

lemma rF_pos (hd : 2 ≤ d) : 0 < rF d hd :=
  (first_spec hd (fun _ => 1) (1 / 4) (slotAvg_const hd 1) (fun _ => zero_le_one)
    (fun _ => by have := Sec8.two_le_d hd; linarith) (by norm_num) (by norm_num)).hr

/-- The fixed constant of (eq:pert) for the first-factor rows. -/
def CFst (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  aoConst d (FC.K0 (lo0 d) (hi2 d) (rF d hd / 2)) (FC.K1 (lo0 d) (hi2 d) (rF d hd / 2)) 1
    (MF d hd) (rF d hd) (CFh d hd) (cBch d)

/-! ### Linear algebra of the lift errors -/

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

lemma nrm_zero' : nrm w (0 : ι → ℂ) = 0 := by simp [nrm, nsq]

lemma nrm_sum_le (hw : ∀ a, 0 ≤ w a) {κ : Type*} (s : Finset κ) (x : κ → ι → ℂ) :
    nrm w (∑ k ∈ s, x k) ≤ ∑ k ∈ s, nrm w (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add_le hw _ _).trans (add_le_add le_rfl ih)

/-- The centred combination `x_j − d⁻¹ Σ_l x_l` is bounded by `Σ_l ‖x_l‖`. -/
lemma nrm_center_le (hw : ∀ a, 0 ≤ w a) (hd : 1 ≤ d) (x : Fin d → ι → ℂ) (j : Fin d) :
    nrm w (x j - (d : ℂ)⁻¹ • ∑ l, x l) ≤ ∑ l, nrm w (x l) := by
  have e : x j - (d : ℂ)⁻¹ • ∑ l, x l =
      ∑ l, ((if l = j then (1 : ℂ) else 0) - (d : ℂ)⁻¹) • x l := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum]
  rw [e]
  refine (nrm_sum_le hw _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [nrm_smul]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : ‖(if l = j then (1 : ℂ) else 0) - (d : ℂ)⁻¹‖ ≤ 1 := by
    have hinv : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
    have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd'
    split_ifs
    · rw [hinv, show (1 : ℂ) - (((d : ℝ)⁻¹ : ℝ) : ℂ) = ((1 - (d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [hinv, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
  calc _ ≤ 1 * nrm w (x l) := mul_le_mul_of_nonneg_right hc (nrm_nonneg _)
    _ = _ := one_mul _

lemma dgL_const_mul (c : ℝ) (k : ι → ℝ) : dgL (fun a => c * k a) = (c : ℂ) • dgL k := by
  ext u a; simp [dg]; ring

lemma err_const_mul (Λ : LiftSys ι w) (σ : Bool) (c : ℝ) (k : ι → ℝ) :
    Λ.err σ (fun a => c * k a) = (c : ℂ) • Λ.err σ k := by
  unfold LiftSys.err LiftSys.Lr
  have e : cx (fun a => c * k a) = fun a => (c : ℂ) * cx k a := by funext a; simp [cx]
  rw [e, Λ.map_smul_const, dgL_const_mul, smul_sub]

/-- The lift error of a centred symbol. -/
lemma err_center (Λ : LiftSys ι w) (σ : Bool) (z : Fin d → ι → ℝ) (j : Fin d) (u : ι → ℂ) :
    Λ.err σ (fun a => z j a - slotAvg (fun l => z l a)) u =
      Λ.err σ (z j) u - (d : ℂ)⁻¹ • ∑ l, Λ.err σ (z l) u := by
  have e : (fun a => z j a - slotAvg (fun l => z l a)) =
      fun a => z j a + ((-1 : ℝ) * (((d : ℝ)⁻¹ * ∑ l, z l a))) := by
    funext a; simp only [slotAvg]; ring
  have hlin : ∀ (f g : ι → ℝ), Λ.err σ (fun a => f a + g a) = Λ.err σ f + Λ.err σ g := by
    intro f g
    unfold LiftSys.err LiftSys.Lr
    have e1 : cx (fun a => f a + g a) = cx f + cx g := by funext a; simp [cx]
    have e2 : dgL (fun a => f a + g a) = dgL f + dgL g := by ext u a; simp [dg, add_mul]
    rw [e1, Λ.map_add, e2]; abel
  have hsum : ∀ (s : Finset (Fin d)), Λ.err σ (fun a => ∑ l ∈ s, z l a) = ∑ l ∈ s, Λ.err σ (z l) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have e0 : (fun a => ∑ l ∈ (∅ : Finset (Fin d)), z l a) = fun _ => (0 : ℝ) := by
        funext a; simp
      rw [e0, Finset.sum_empty]
      unfold LiftSys.err LiftSys.Lr
      have e1 : cx (fun _ : ι => (0 : ℝ)) = fun _ => (0 : ℂ) := by funext a; simp [cx]
      rw [e1, Λ.map_const]; ext u a; simp [dg]
    | insert b s hb ih =>
      have e3 : (fun a => ∑ l ∈ insert b s, z l a) = fun a => z b a + ∑ l ∈ s, z l a := by
        funext a; rw [Finset.sum_insert hb]
      rw [e3, hlin, ih, Finset.sum_insert hb]
  rw [e, hlin, err_const_mul, err_const_mul, hsum]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_smul]
  push_cast
  rw [sub_eq_add_neg, neg_one_mul, neg_smul]

/-! ### `FstPert` -/

variable [DecidableEq ι]

/-- **L8's `FstPert` (first-factor rows) from the formalized analytic data.** -/
theorem fstPert_holo (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {σ : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ σ Ψ)
    {Yr : Word d → ι → ℝ} (hYr : ∀ y a, Yr y a ∈ Icc (0 : ℝ) 2) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ rF d hd / 4) (hzw : ∀ (y : Word d) (k : Fin d), OpLe w (Λ.err σ (Yr (y ++ [k]))) γ) :
    FstPert (fun a => (hw a).le) Λ σ Yr (CFst d hd) γ := by
  intro y t ht0 htd hm
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  have hd0 : 0 < d := by omega
  have hθ0 := thetaF_pos hd
  have hθ1 : thetaF d ≤ 1 := (thetaF_le d).trans (by norm_num)
  have hA := first_spec hd t (thetaF d) hm ht0 htd hθ0 hθ1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Sec8.d_pos hd)
  set z : Fin d → ι → ℝ := fun l => Yr (y ++ [l])
  have hzbox : ∀ a, Box (fun l => z l a) := fun a l => hYr _ a
  have hsym : ∀ (f : (Fin d → ℂ) → ℂ) a, symOf z f a = f (ofRealV fun l => z l a) :=
    fun _ _ => rfl
  -- the offsets at real points
  have hξ : ∀ j, symOf z ((meanTD (N := d) hd0 0 2 (rF d hd)).ξ j) =
      cx (fun a => z j a - slotAvg (fun l => z l a)) := by
    intro j; funext a
    rw [hsym]
    simp only [meanTD, meanV, ofRealV, cx, slotAvg]
    push_cast; ring
  refine pertHyp_of_ao_w hw hΨ hd0 (lo0 d) (hi2 d) (rF_pos hd) hγ0 hγ (lo_le_hi2 d) z
    (fun l a => ?_) (fun l => hzw y l) (meanTD hd0 0 2 (rF d hd)) hA.hU hA.hRU
    (fun i => k1 d t (thetaF d) i) hA.hκ hA.hM _ hA.h0 zero_le_one hA.hV hA.hC hA.hl hA.hH1
    (fstRow hw0 Λ σ Yr (fun _ => t) y) (fun i a => ?_) (fun i => ?_) (fun i => ?_)
    (inv_pos.mpr hsd) (fun a j => ?_) (fun a => ?_) (fun j u => ?_)
  · simpa [lo0, hi2] using hYr (y ++ [l]) a
  · -- real restriction
    rw [hsym, k1_ofReal hd t (thetaF d) (hzbox a)]
    rfl
  · -- `A_i` is the lift error of `K_i`
    show ((t i ^ thetaF d : ℝ) : ℂ) • (Λ.Lr σ (KstS d Yr y i) - dgL (KstS d Yr y i)) =
      Λ.err σ (fun a => t i ^ thetaF d * KstS d Yr y i a)
    rw [err_const_mul]; rfl
  · show ((t i ^ thetaF d : ℝ) : ℂ) • (Λ.Lr (!σ) (KstS d Yr y i) - dgL (KstS d Yr y i)) =
      Λ.err (!σ) (fun a => t i ^ thetaF d * KstS d Yr y i a)
    rw [err_const_mul]; rfl
  · -- `c_B |ξ_j| ≤ B`
    rw [hξ]
    simp only [cx, Complex.norm_real, Real.norm_eq_abs]
    show (√(d : ℝ))⁻¹ * |z j a - slotAvg (fun l => z l a)| ≤
      √(Sec8.var (refCh Yr y a) + Sec8.var t)
    have hv : (z j a - slotAvg (fun l => z l a)) ^ 2 ≤ d * Sec8.var (refCh Yr y a) := by
      have e : refCh Yr y a = fun l => z l a := rfl
      have hd' := (Sec8.d_pos hd).ne'
      rw [e, Sec8.var]
      set m := slotAvg (fun l => z l a)
      show _ ≤ (d : ℝ) * ((∑ i, (z i a - m) ^ 2) / d)
      have e2 : (d : ℝ) * ((∑ i, (z i a - m) ^ 2) / d) = ∑ i, (z i a - m) ^ 2 := by
        field_simp
      rw [e2]
      exact Finset.single_le_sum (f := fun l => (z l a - m) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [inv_mul_le_iff₀ hsd, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (hv.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Sec8.var_nonneg _))
      (Nat.cast_nonneg _)
  · -- `c_B l ≤ B`
    show (√(d : ℝ))⁻¹ * √(Sec8.var t) ≤ √(Sec8.var (refCh Yr y a) + Sec8.var t)
    have h1 : (√(d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by
        have := Sec8.two_le_d hd; linarith))
    calc (√(d : ℝ))⁻¹ * √(Sec8.var t) ≤ 1 * √(Sec8.var t) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Sec8.var_nonneg _))
  · -- (A4): the offset errors are dominated by `fstD`
    rw [hξ, LiftSys.star_cx, ← err_eq_errC, ← err_eq_errC, err_center, err_center]
    have hdom : ∀ τ : Bool, ∑ l, nrm w (Λ.err τ (z l) u) ≤
        (fstD hw0 Λ Yr y) u := by
      intro τ
      show ∑ l, nrm w (Λ.err τ (z l) u) ≤
        ∑ k : Bool × Fin d, nrm w (Λ.err k.1 (Yr (y ++ [k.2])) u)
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun b : Bool => ∑ l : Fin d,
        nrm w (Λ.err b (Yr (y ++ [l])) u)) (fun _ _ => Finset.sum_nonneg fun _ _ => nrm_nonneg _)
        (Finset.mem_univ τ)
    exact ⟨(nrm_center_le hw0 (by omega) (fun l => Λ.err σ (z l) u) j).trans (hdom σ),
      (nrm_center_le hw0 (by omega) (fun l => Λ.err (!σ) (z l) u) j).trans (hdom (!σ))⟩

end CriticalCounting.Walks.Prop31.Sec8.Holo
