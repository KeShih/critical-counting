import CriticalCounting.Walks.Prop31.WordA.CalRow
import CriticalCounting.Walks.Prop31.Glue.ChordAO

/-!
# Walks Prop 3.1, lane L16: (eq:pert) for the calibrated rows in Lemma 7.1's model (B4.1.6)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.1):

> Thus `Z_j` satisfies the hypotheses of Lemma 7.1 with the calibrated rows: (eq:row) by
> (eq:realcal), and (eq:pert) by the analytic observation, the inputs being replaced by commuting
> operators differing by at most `γ` in norm.

Blueprint B4.1.6: "(eq:pert): apply the analytic observation (I4) to the row function
`(y, y', J) ↦ K_i(y,y',J) := (1 − J²) b_i(y,y') exp(h(F(y)−y_*, F(y')−y_*) − h(y_i − y_*, y'_i − y_*))`
[...] Offsets `X_i` (`2d` real offsets) and `J`; `B² = E_i|X_i|² + J`. [...] provided `γ_0 ≤ c/(4b)`."

## Main statements
* `calIn y y' J : Fin (2d+1) → ι → ℝ` (the input map: `iy k ↦ y_k`, `iy' k ↦ y'_k`, `iJ ↦ J`).
* `Ccal d hd b = aoConst (2d+1) (K₀) (K₁) 1 (M_Ch e²) r_cal 0 (1/√d)` (polynomial in `b`:
  `r_cal ≍ 1/b`).
* **`pertHyp_cal`**: L8's `PertHyp w (Ccal d hd b) γ R` for every L4 row `R` whose diagonal is
  L10's calibrated row `calibK d κ₀ b (y·a) (y'·a) (J a)`, errors the lift errors of `K_i`
  (`A_i = Λ.err s K_i`, `A_i^* = Λ.err (¬s) K_i`), `B = √(B0sq + J)`, and seminorm `D` dominating all
  input errors (both signs), given: inputs in `[0,2]`, `J ∈ {0,1}`, input closeness
  `OpLe w (Λ.err s (calIn … l)) γ` with `γ ≤ r_cal/4`, `0 < κ₀ ≤ kap d`, `b ≥ 1`.
  Together with L10's `realcal_rowform` (row1, row2), this is L4's `RowHyp` of the calibrated rows
  (`rowHyp_cal`).

## Deviations
None beyond the fixed existential constants of L8 (`M_Ch`) and `FCx.lean` (`r_F`, `K_F`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Sec8.Holo
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.AngularLoss CriticalCounting.AngularLoss.Chord

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

/-- The inputs of a calibrated row: `iy k ↦ y_k`, `iy' k ↦ y'_k`, `iJ ↦ J`. -/
def calIn (y y' : Fin d → ι → ℝ) (J : ι → ℝ) (l : Fin (2 * d + 1)) : ι → ℝ :=
  if h : (l : ℕ) < d then y ⟨l, h⟩
  else if h' : (l : ℕ) < 2 * d then y' ⟨l - d, by omega⟩ else J

lemma calIn_iy (y y' : Fin d → ι → ℝ) (J : ι → ℝ) (k : Fin d) : calIn y y' J (iy k) = y k := by
  simp [calIn, iy, k.2]

lemma calIn_iy' (y y' : Fin d → ι → ℝ) (J : ι → ℝ) (k : Fin d) :
    calIn y y' J (iy' k) = y' k := by
  have h1 : ¬ ((iy' k : Fin (2 * d + 1)) : ℕ) < d := by simp only [iy']; omega
  have h2 : ((iy' k : Fin (2 * d + 1)) : ℕ) < 2 * d := iy'_lt k
  rw [calIn, dif_neg h1, dif_pos h2]
  congr 1; ext; simp [iy']

lemma calIn_iJ (y y' : Fin d → ι → ℝ) (J : ι → ℝ) : calIn y y' J (iJ d) = J := by
  have h1 : ¬ ((iJ d : Fin (2 * d + 1)) : ℕ) < d := by simp only [iJ]; omega
  rw [calIn, dif_neg h1, dif_neg iJ_not_lt]

/-- The fixed `c_B = 1/√d`. -/
def cBcal (d : ℕ) : ℝ := (√(d : ℝ))⁻¹

/-- **The constant of (eq:pert) for the calibrated rows** (polynomial in `b`). -/
def Ccal (d : ℕ) (hd : 2 ≤ d) (b : ℝ) : ℝ :=
  aoConst (2 * d + 1) (FC.K0 (loCh d) (hiCh d) (rcal d b / 2))
    (FC.K1 (loCh d) (hiCh d) (rcal d b / 2)) 1 (Mch d hd * Real.exp 2) (rcal d b) 0 (cBcal d)

/-- `(x_l − aCh_l)² ≤ d (B0sq + J)` for every input. -/
lemma sq_offset_le_cal (hd : 2 ≤ d) (y y' : Fin d → ι → ℝ) (J : ι → ℝ)
    (hJ : ∀ a, J a = 0 ∨ J a = 1) (a : ι) (l : Fin (2 * d + 1)) :
    (calIn y y' J l a - aCh d l) ^ 2 ≤
      d * (B0sq (fun k => y k a) (fun k => y' k a) + J a) := by
  have hd0 := Sec8.d_pos hd
  have hJ0 : 0 ≤ J a := by rcases hJ a with h | h <;> rw [h] <;> norm_num
  have hE1 := AngularLoss.energy_nonneg (fun k => y k a)
  have hE2 := AngularLoss.energy_nonneg (fun k => y' k a)
  rcases idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [calIn_iy, aCh_iy]
    have := energy_ge_single hd (fun k => y k a) k
    rw [div_le_iff₀ hd0] at this
    unfold B0sq; nlinarith
  · rw [calIn_iy', aCh_iy']
    have := energy_ge_single hd (fun k => y' k a) k
    rw [div_le_iff₀ hd0] at this
    unfold B0sq; nlinarith
  · rw [calIn_iJ, aCh_iJ, sub_zero]
    have hJ2 : J a ^ 2 = J a := by rcases hJ a with h | h <;> rw [h] <;> norm_num
    have h1 : (1 : ℝ) ≤ d := by have := Sec8.two_le_d hd; linarith
    unfold B0sq; nlinarith

/-- **(eq:pert) for a calibrated row (B4.1.6)**, in L8's `PertHyp` form on Lemma 7.1's model. -/
theorem pertHyp_cal (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ) {κ₀ b γ : ℝ}
    (hκ0 : 0 < κ₀) (hκ : κ₀ ≤ kap d) (hb : 1 ≤ b) (hγ0 : 0 ≤ γ) (hγ : γ ≤ rcal d b / 4)
    (y y' : Fin d → ι → ℝ) (J : ι → ℝ) (hy : ∀ k a, y k a ∈ Icc (0 : ℝ) 2)
    (hy' : ∀ k a, y' k a ∈ Icc (0 : ℝ) 2) (hJ : ∀ a, J a = 0 ∨ J a = 1)
    (hzw : ∀ l, OpLe w (Λ.err s (calIn y y' J l)) γ) (R : Row d ι)
    (hK : ∀ i a, R.K i a = calibK d κ₀ b (fun k => y k a) (fun k => y' k a) (J a) i)
    (hA : ∀ i, R.A i = Λ.err s (R.K i)) (hAs : ∀ i, R.As i = Λ.err (!s) (R.K i))
    (hB : ∀ a, R.B a = √(B0sq (fun k => y k a) (fun k => y' k a) + J a))
    (hD : ∀ l u, nrm w (Λ.err s (calIn y y' J l) u) ≤ R.D u ∧
      nrm w (Λ.err (!s) (calIn y y' J l) u) ≤ R.D u) :
    PertHyp w (Ccal d hd b) γ R := by
  have hA0 := cal_AOIn hd hκ0 hκ hb
  have hd0 : 0 < d := by omega
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Sec8.d_pos hd)
  set z : Fin (2 * d + 1) → ι → ℝ := calIn y y' J
  have hsym : ∀ (f : (Fin (2 * d + 1) → ℂ) → ℂ) a,
      symOf z f a = f (ofRealV fun l => z l a) := fun _ _ => rfl
  have hξ : ∀ j a, symOf z ((calTD hd hb).ξ j) a = ((z j a - aCh d j : ℝ) : ℂ) := by
    intro j a; rw [hsym]; simp [calTD, constTD, nCh, ofRealV]
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  refine pertHyp_of_ao_w hw hΨ hd0 (loCh d) (hiCh d) hA0.hr hγ0 hγ (loCh_le_hiCh d) z
    (fun l a => ?_) hzw (calTD hd hb) hA0.hU hA0.hRU (fun i => kcal d κ₀ b i) hA0.hκ hA0.hM
    (fun _ => 1) hA0.h0 zero_le_one hA0.hV le_rfl le_rfl hA0.hH1 R (fun i a => ?_) hA hAs
    (inv_pos.mpr hsd) (fun a j => ?_) (fun a => ?_) (fun j u => ?_)
  · -- inputs in the box
    rcases idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · simp only [z, calIn_iy]; simpa [loCh, hiCh, iy_lt k] using hy k a
    · simp only [z, calIn_iy']; simpa [loCh, hiCh, iy'_lt k] using hy' k a
    · simp only [z, calIn_iJ, loCh, hiCh, if_neg iJ_not_lt]
      rcases hJ a with h | h <;> rw [h] <;> norm_num
  · -- real restriction of `κ_i`
    rw [hsym, kcal_ofReal, hK]
    have e1 : (fun k => z (iy k) a) = fun k => y k a := by funext k; simp [z, calIn_iy]
    have e2 : (fun k => z (iy' k) a) = fun k => y' k a := by funext k; simp [z, calIn_iy']
    have e3 : z (iJ d) a = J a := by simp [z, calIn_iJ]
    rw [e1, e2, e3]
  · -- `c_B |ξ_j| ≤ B`
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, hB]
    have hX := sq_offset_le_cal hd y y' J hJ a j
    have hX0 : 0 ≤ B0sq (fun k => y k a) (fun k => y' k a) + J a := by
      have := AngularLoss.energy_nonneg (fun k => y k a)
      have := AngularLoss.energy_nonneg (fun k => y' k a)
      have hJ0 : 0 ≤ J a := by rcases hJ a with h | h <;> rw [h] <;> norm_num
      unfold B0sq; linarith
    show (√(d : ℝ))⁻¹ * |z j a - aCh d j| ≤ √(B0sq (fun k => y k a) (fun k => y' k a) + J a)
    rw [inv_mul_le_iff₀ hsd, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hX
  · -- `c_B l ≤ B` with `l = 0`
    rw [mul_zero, hB]; exact Real.sqrt_nonneg _
  · -- offset errors are input errors
    have hsymj : symOf z ((calTD hd hb).ξ j) = fun a => cx (z j) a - ((aCh d j : ℝ) : ℂ) := by
      funext a; rw [hξ j a]; push_cast; rfl
    have hstar : star (symOf z ((calTD hd hb).ξ j)) = fun a => cx (z j) a - ((aCh d j : ℝ) : ℂ) := by
      rw [hsymj]; funext a; simp [cx]
    rw [hstar, hsymj, errC_sub_const, errC_sub_const, ← err_eq_errC, ← err_eq_errC]
    exact hD j u

/-- **L4's `RowHyp` for a calibrated row**: (eq:row) from L10's `realcal_rowform`, (eq:pert) from
`pertHyp_cal`, constants `C = max(C_cal, C̄_R + C_R, 1)`, `c = cR d`. -/
theorem rowHyp_cal (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ) {κ₀ b γ : ℝ}
    (hκ0 : 0 < κ₀) (hκ : κ₀ ≤ kap d) (hb : 1 ≤ b) (hγ0 : 0 ≤ γ) (hγ : γ ≤ rcal d b / 4)
    (y y' : Fin d → ι → ℝ) (J : ι → ℝ) (hy : ∀ k a, y k a ∈ Icc (0 : ℝ) 2)
    (hy' : ∀ k a, y' k a ∈ Icc (0 : ℝ) 2) (hJ : ∀ a, J a = 0 ∨ J a = 1)
    (hzw : ∀ l, OpLe w (Λ.err s (calIn y y' J l)) γ) (R : Row d ι)
    (hK : ∀ i a, R.K i a = calibK d κ₀ b (fun k => y k a) (fun k => y' k a) (J a) i)
    (hA : ∀ i, R.A i = Λ.err s (R.K i)) (hAs : ∀ i, R.As i = Λ.err (!s) (R.K i))
    (hB : ∀ a, R.B a = √(B0sq (fun k => y k a) (fun k => y' k a) + J a))
    (hD : ∀ l u, nrm w (Λ.err s (calIn y y' J l) u) ≤ R.D u ∧
      nrm w (Λ.err (!s) (calIn y y' J l) u) ≤ R.D u)
    (hadj : ∀ i u z, ip w (R.A i u) z = ip w u (R.As i z)) :
    RowHyp w (max (max (Ccal d hd b) (CRbar d κ₀ b + CR d)) 1) (cR d) γ R := by
  have : NeZero d := ⟨by omega⟩
  have hP := pertHyp_cal hd hw hΨ hκ0 hκ hb hγ0 hγ y y' J hy hy' hJ hzw R hK hA hAs hB hD
  have hbox : ∀ a, Box (fun k => y k a) := fun a k => hy k a
  have hbox' : ∀ a, Box (fun k => y' k a) := fun a k => hy' k a
  have hrow := fun a => realcal_rowform hd hκ0 hκ (by linarith : (0 : ℝ) < b) (hbox a) (hbox' a)
    (hJ a)
  have hreal := fun a => realcal hd hκ0 hκ (by linarith : (0 : ℝ) < b) (hbox a) (hbox' a) (hJ a)
  set C := max (max (Ccal d hd b) (CRbar d κ₀ b + CR d)) 1
  have hC1 : Ccal d hd b ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : CRbar d κ₀ b + CR d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hD0 : ∀ u, 0 ≤ R.D u := fun u => apply_nonneg _ _
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  refine ⟨fun i a => ?_, fun a => ?_, fun a => ?_, fun i a => ?_, hadj, fun i u => ?_,
    fun z u => ?_⟩
  · rw [hK]; exact (hreal a).1 i
  · rw [hB]; exact Real.sqrt_nonneg _
  · have h := (hrow a).1
    simp only [Row.K2, hK, hB] at h ⊢; exact h
  · have h := (hrow a).2 i
    have hB2 : 0 ≤ (√(B0sq (fun k => y k a) (fun k => y' k a) + J a)) ^ 2 := sq_nonneg _
    simp only [Row.Kbar, hK, hB] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right hC2 hB2)
  · refine (hP.pert1 i u).trans (mul_le_mul_of_nonneg_right hC1 ?_)
    have := nrm_nonneg (w := w) (dg R.B u)
    have : 0 ≤ γ * nrm w (dg R.B u) := mul_nonneg hγ0 this
    linarith [hD0 u]
  · refine (hP.pert2 z u).trans (mul_le_mul_of_nonneg_right hC1 ?_)
    have h1 := nrm_nonneg (w := w) (dg R.B u)
    have h2 := nrm_nonneg (w := w) (dg R.B z)
    have := hD0 u; have := hD0 z
    positivity

end CriticalCounting.Walks.Prop31.WordA
