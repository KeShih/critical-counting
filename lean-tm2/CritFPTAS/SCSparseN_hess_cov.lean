import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [HESS-COV] `hess_cov`

Proves `HessCovStmt d` (`SCSparseDefsNodes.lean:128`; `proof/sparse.md:206`).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SCArms SCClock

section

variable {V : Type*} [DecidableEq V]

/-- Single-site spin-ratio factor `X(σ) / ℓ_y(σ)`. -/
private def hess_cov_alpha (d : ℕ) (y : ℂ) (b : Bool) : ℂ :=
  (xSpin d b : ℂ) / ellC d y b

/-- Nonvanishing of `ℓ_u(σ)` for `u ∈ [0, 1)` and `d ≥ 2`. -/
private lemma hess_cov_ellC_u_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (b : Bool) : ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold ellC xSpin
  cases b
  · have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by
      have : 0 ≤ u * (1 / ((d : ℝ) - 1)) := mul_nonneg hu0 (by positivity)
      linarith
    intro h
    have h' : ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')
  · have hpos : (0 : ℝ) < 1 - u := by linarith
    intro h
    have h' : ((1 - u : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa [sub_eq_add_neg] using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')

/-- Nonvanishing of `ℓ_y(σ)` from `ℓ_y(false) ≠ 0` and `y ≠ 1`. -/
private lemma hess_cov_ellC_y_ne_zero {d : ℕ} {y : ℂ} (hy0 : ellC d y false ≠ 0) (hy1 : y ≠ 1)
    (b : Bool) : ellC d y b ≠ 0 := by
  cases b
  · exact hy0
  · unfold ellC xSpin
    simp only [if_true]
    push_cast
    intro h
    exact hy1 (by linear_combination -h)

/-- Difference of `X(σ)/ℓ_y(σ)` between occupied and vacant spins equals `kappaC`. -/
private lemma hess_cov_alpha_diff {d : ℕ} (hd : 2 ≤ d) {y : ℂ} (hy0 : ellC d y false ≠ 0)
    (hy1 : y ≠ 1) :
    hess_cov_alpha d y true - hess_cov_alpha d y false = kappaC d y := by
  have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (d : ℂ) - 1 ≠ 0 := by
    have h' : ((d : ℝ) - 1 : ℝ) ≠ 0 := hd1R.ne'
    exact_mod_cast h'
  have h1y : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy1.symm
  unfold hess_cov_alpha kappaC ellC xSpin at *
  simp only [Bool.false_eq_true, if_false, if_true] at *
  push_cast at *
  have hd1y : ((d : ℂ) - 1) + y ≠ 0 := by
    intro h
    apply hy0
    have heq : (1 : ℂ) + y * (1 / ((d : ℂ) - 1)) = (((d : ℂ) - 1) + y) / ((d : ℂ) - 1) := by
      field_simp
    rw [heq, h, zero_div]
  have h1 : (1 : ℂ) + y * (-1 : ℂ) = 1 - y := by ring
  rw [h1]
  field_simp

/-- Nonvanishing of `fNum` at the reference labels `cl u`. -/
private lemma hess_cov_fNum_cl_u_ne_zero [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    fNum H X d u Y' D ω (cl u) ≠ 0 := by
  have hnum : fNum H X d u Y' D ω (cl u) =
      ((∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v : ℝ) : ℂ) := by
    unfold fNum
    push_cast
    refine sum_congr rfl fun I _ => ?_
    have h1 : ∏ k ∈ Y', ellC d (cl u k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) = 1 :=
      prod_eq_one fun k hk => by
        simpa [cl] using div_self (hess_cov_ellC_u_ne_zero hd (hu k hk).1 (hu k hk).2 (decide (k ∈ I)))
    rw [h1, mul_one]
  have hpos : (1 : ℝ) ≤ ∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v := by
    have h0 : (∅ : Finset V) ∈ indepSets H (jSet H (extAct d X u) D ω) :=
      mem_indepSets.2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
    have := single_le_sum (f := fun I => ∏ v ∈ I, extAct d X u v)
      (fun I _ => prod_nonneg fun v _ => hact v) h0
    simpa using this
  rw [hnum]
  exact_mod_cast (show (∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v) ≠ 0
    by linarith)

/-- Off-diagonal `hessLog` is invariant under dividing by a nonzero constant. -/
private lemma hess_cov_hessLog_div_const (G : (V → ℂ) → ℂ) {c : ℂ} (hc : c ≠ 0)
    {i j : V} (hij : i ≠ j) (y : V → ℂ) :
    hessLog (fun z => G z / c) i j y = hessLog G i j y := by
  unfold hessLog d2Part dPart
  rw [if_neg hij, if_neg hij]
  by_cases hGy : G y = 0
  · simp [hGy]
  · field_simp

/-- Single-configuration summand of `fNum`. -/
private def hess_cov_fTerm (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' : Finset V) (y : V → ℂ)
    (I : Finset V) : ℂ :=
  ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
    ∏ k ∈ Y', ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))

/-- First finite difference of a single summand of `fNum`. -/
private lemma hess_cov_fTerm_dPart (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' : Finset V)
    (y : V → ℂ) {i : V} (hi : i ∈ Y') (I : Finset V)
    (hyi : ellC d (y i) (decide (i ∈ I)) ≠ 0) :
    hess_cov_fTerm X d u Y' (Function.update y i 1) I -
      hess_cov_fTerm X d u Y' (Function.update y i 0) I =
      hess_cov_alpha d (y i) (decide (i ∈ I)) * hess_cov_fTerm X d u Y' y I := by
  unfold hess_cov_fTerm
  have hupd : ∀ z : ℂ,
      ∏ k ∈ Y', ellC d (Function.update y i z k) (decide (k ∈ I)) /
          ellC d (u k : ℂ) (decide (k ∈ I)) =
        (ellC d z (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I))) *
          ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) /
            ellC d (u k : ℂ) (decide (k ∈ I)) := by
    intro z
    rw [← mul_prod_erase Y' _ hi, Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hyprod : ∏ k ∈ Y', ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) =
      (ellC d (y i) (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I))) *
        ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) /
          ellC d (u k : ℂ) (decide (k ∈ I)) :=
    (mul_prod_erase Y' _ hi).symm
  have hdiff : ellC d 1 (decide (i ∈ I)) - ellC d 0 (decide (i ∈ I)) =
      (xSpin d (decide (i ∈ I)) : ℂ) := by
    unfold ellC; ring
  have hfac : hess_cov_alpha d (y i) (decide (i ∈ I)) *
      (ellC d (y i) (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I))) =
      (xSpin d (decide (i ∈ I)) : ℂ) / ellC d (u i : ℂ) (decide (i ∈ I)) := by
    unfold hess_cov_alpha
    exact div_mul_div_cancel₀ hyi
  rw [hupd 1, hupd 0, hyprod]
  calc ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
        (ellC d 1 (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I)) *
          ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))) -
      ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
        (ellC d 0 (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I)) *
          ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)))
      = ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
        ((ellC d 1 (decide (i ∈ I)) - ellC d 0 (decide (i ∈ I))) /
          ellC d (u i : ℂ) (decide (i ∈ I)) *
          ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))) := by
        ring
    _ = ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) *
        ((hess_cov_alpha d (y i) (decide (i ∈ I)) *
          (ellC d (y i) (decide (i ∈ I)) / ellC d (u i : ℂ) (decide (i ∈ I)))) *
          ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))) := by
        rw [hdiff, ← hfac]
    _ = _ := by ring

/-- Second mixed finite difference of a single summand of `fNum`. -/
private lemma hess_cov_fTerm_d2Part (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' : Finset V)
    (y : V → ℂ) {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (I : Finset V)
    (hyi : ellC d (y i) (decide (i ∈ I)) ≠ 0) (hyj : ellC d (y j) (decide (j ∈ I)) ≠ 0) :
    (hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 1) I -
      hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 0) I) -
    (hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 1) I -
      hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 0) I) =
      hess_cov_alpha d (y i) (decide (i ∈ I)) * hess_cov_alpha d (y j) (decide (j ∈ I)) *
        hess_cov_fTerm X d u Y' y I := by
  have h1 : ellC d (Function.update y i 1 j) (decide (j ∈ I)) ≠ 0 := by
    rwa [Function.update_of_ne hij.symm]
  have h0 : ellC d (Function.update y i 0 j) (decide (j ∈ I)) ≠ 0 := by
    rwa [Function.update_of_ne hij.symm]
  rw [hess_cov_fTerm_dPart X d u Y' (Function.update y i 1) hj I h1,
    hess_cov_fTerm_dPart X d u Y' (Function.update y i 0) hj I h0,
    Function.update_of_ne hij.symm, Function.update_of_ne hij.symm, ← mul_sub,
    hess_cov_fTerm_dPart X d u Y' y hi I hyi]
  ring

/-- Pointwise conversion between `rootAct` and `rootActC` at an occupied test root. -/
private lemma hess_cov_point {d : ℕ} {u : ℝ} {y : ℂ} (hu1 : u ≠ 1)
    (hu0 : ellC d (u : ℂ) false ≠ 0) (hy0 : ellC d y false ≠ 0) :
    ((rootAct d u : ℝ) : ℂ) * (ellC d y true / ellC d (u : ℂ) true) =
      ellC d y false / ellC d (u : ℂ) false * rootActC d y := by
  have hu1' : (1 : ℂ) - (u : ℂ) ≠ 0 := by
    intro h; apply hu1; exact_mod_cast (sub_eq_zero.1 h).symm
  unfold ellC xSpin at *
  unfold rootAct rootActC
  simp only [Bool.false_eq_true, if_false, if_true] at *
  push_cast at *
  have e1 : (1 : ℂ) + (u : ℂ) * -1 = 1 - u := by ring
  have e2 : (1 : ℂ) + y * -1 = 1 - y := by ring
  have e3 : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) = 1 + (u : ℂ) * (1 / ((d : ℂ) - 1)) := by ring
  have e4 : (1 : ℂ) + y / ((d : ℂ) - 1) = 1 + y * (1 / ((d : ℂ) - 1)) := by ring
  have hu0' : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) ≠ 0 := by rw [e3]; exact hu0
  have hy0' : (1 : ℂ) + y / ((d : ℂ) - 1) ≠ 0 := by rw [e4]; exact hy0
  rw [e1, e2, div_mul_div_comm, mul_div_assoc]
  field_simp

/-- Each summand of `fNum` factors into the vacancy prefactor times the `actLab` weight. -/
private lemma hess_cov_fTerm_eq_prod (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' : Finset V)
    (hY : ∀ k ∈ Y', k ∈ X ∧ u k ≠ 1 ∧ ellC d (u k : ℂ) false ≠ 0)
    (y : V → ℂ) (hy : ∀ k ∈ Y', ellC d (y k) false ≠ 0) (I : Finset V) :
    hess_cov_fTerm X d u Y' y I =
      (∏ k ∈ Y', ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ v ∈ I, actLab X d u Y' y v := by
  classical
  unfold hess_cov_fTerm
  have hY1 : ∏ k ∈ Y', ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false := by
    rw [← prod_filter_mul_prod_filter_not Y' (· ∈ I)]
    congr 1
    · exact prod_congr rfl fun k hk => by rw [decide_eq_true (mem_filter.1 hk).2]
    · exact prod_congr rfl fun k hk => by rw [decide_eq_false (mem_filter.1 hk).2]
  have hY2 : ∏ k ∈ Y', ellC d (y k) false / ellC d (u k : ℂ) false =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false :=
    (prod_filter_mul_prod_filter_not Y' (· ∈ I) _).symm
  have hI1 : ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) =
      (∏ v ∈ I.filter (· ∈ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    push_cast
    exact (prod_filter_mul_prod_filter_not I (· ∈ Y') _).symm
  have hI2 : ∏ v ∈ I, actLab X d u Y' y v =
      (∏ v ∈ I.filter (· ∈ Y'), rootActC d (y v)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    rw [← prod_filter_mul_prod_filter_not I (· ∈ Y')]
    congr 1
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_pos (mem_filter.1 hv).2]
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_neg (mem_filter.1 hv).2]
  have hfil : I.filter (· ∈ Y') = Y'.filter (· ∈ I) := by
    ext v; simp [and_comm]
  have hpt : (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
      ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ v ∈ Y'.filter (· ∈ I), rootActC d (y v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hkY := (mem_filter.1 hk).1
    obtain ⟨hkX, hu1, hu0⟩ := hY k hkY
    have hext : extAct d X u k = rootAct d (u k) := by unfold extAct; rw [if_pos hkX]
    rw [hext]
    exact hess_cov_point hu1 hu0 (hy k hkY)
  rw [hY1, hI1, hY2, hI2, hfil]
  calc (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
        (∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ((∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false)
      = ((∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ((∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false) := by ring
    _ = _ := by rw [hpt]; ring

end

/-- **[HESS-COV]** (`proof/sparse.md:206`, `SCSparseDefsNodes.lean:128`). -/
theorem hess_cov_proof {d : ℕ} (hd : 2 ≤ d) : HessCovStmt d := by
  intro V _ _ H _ X u Y' D ω hu hact _hJ y hy hZ i hi j hj hij hyi hyj
  set J := jSet H (extAct d X u) D ω
  set b := actLab X d u Y' y
  set P : ℂ := ∏ k ∈ Y', ellC d (y k) false / ellC d (u k : ℂ) false
  set Z : ℂ := SCGen.Zf H b J
  set Si : ℂ := ∑ I ∈ (indepSets H J).filter (fun I => i ∈ I), ∏ v ∈ I, b v
  set Sj : ℂ := ∑ I ∈ (indepSets H J).filter (fun I => j ∈ I), ∏ v ∈ I, b v
  set Sij : ℂ := ∑ I ∈ (indepSets H J).filter (fun I => i ∈ I ∧ j ∈ I), ∏ v ∈ I, b v
  set ai : ℂ := hess_cov_alpha d (y i) false
  set aj : ℂ := hess_cov_alpha d (y j) false
  set ki : ℂ := kappaC d (y i)
  set kj : ℂ := kappaC d (y j)
  have hc : fNum H X d u Y' D ω (cl u) ≠ 0 :=
    hess_cov_fNum_cl_u_ne_zero H X hd u Y' D ω hact (fun k hk => ⟨(hu k hk).2.1, (hu k hk).2.2⟩)
  have hFw : Fw H X d u Y' D ω = fun z => fNum H X d u Y' D ω z / fNum H X d u Y' D ω (cl u) := rfl
  rw [hFw, hess_cov_hessLog_div_const _ hc hij y]
  have hY : ∀ k ∈ Y', k ∈ X ∧ u k ≠ 1 ∧ ellC d (u k : ℂ) false ≠ 0 := fun k hk =>
    ⟨(hu k hk).1, (hu k hk).2.2.ne, hess_cov_ellC_u_ne_zero hd (hu k hk).2.1 (hu k hk).2.2 false⟩
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun k hk =>
    div_ne_zero (hy k hk) (hY k hk).2.2
  have hterm : ∀ I : Finset V, hess_cov_fTerm X d u Y' y I = P * ∏ v ∈ I, b v :=
    hess_cov_fTerm_eq_prod X d u Y' hY y hy
  have hαi : ∀ I : Finset V, hess_cov_alpha d (y i) (decide (i ∈ I)) =
      ai + ki * (if i ∈ I then (1 : ℂ) else 0) := by
    intro I
    by_cases h : i ∈ I
    · simp only [h, decide_true, if_true, mul_one, ki, ai]
      rw [← hess_cov_alpha_diff hd (hy i hi) hyi]
      ring
    · simp only [h, decide_false, if_false, mul_zero, add_zero, ai]
  have hαj : ∀ I : Finset V, hess_cov_alpha d (y j) (decide (j ∈ I)) =
      aj + kj * (if j ∈ I then (1 : ℂ) else 0) := by
    intro I
    by_cases h : j ∈ I
    · simp only [h, decide_true, if_true, mul_one, kj, aj]
      rw [← hess_cov_alpha_diff hd (hy j hj) hyj]
      ring
    · simp only [h, decide_false, if_false, mul_zero, add_zero, aj]
  have hSi : ∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * (if i ∈ I then (1 : ℂ) else 0) = Si := by
    rw [show Si = ∑ I ∈ indepSets H J, (if i ∈ I then ∏ v ∈ I, b v else 0) by
      simp only [Si, sum_filter]]
    exact sum_congr rfl fun I _ => by split_ifs <;> simp
  have hSj : ∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * (if j ∈ I then (1 : ℂ) else 0) = Sj := by
    rw [show Sj = ∑ I ∈ indepSets H J, (if j ∈ I then ∏ v ∈ I, b v else 0) by
      simp only [Sj, sum_filter]]
    exact sum_congr rfl fun I _ => by split_ifs <;> simp
  have hSij : ∑ I ∈ indepSets H J,
      (∏ v ∈ I, b v) * ((if i ∈ I then (1 : ℂ) else 0) * (if j ∈ I then (1 : ℂ) else 0)) = Sij := by
    rw [show Sij = ∑ I ∈ indepSets H J, (if i ∈ I ∧ j ∈ I then ∏ v ∈ I, b v else 0) by
      simp only [Sij, sum_filter]]
    exact sum_congr rfl fun I _ => by
      by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I <;> simp [hiI, hjI]
  have hf0 : fNum H X d u Y' D ω y = P * Z := by
    change ∑ I ∈ indepSets H J, hess_cov_fTerm X d u Y' y I = P * ∑ I ∈ indepSets H J, ∏ v ∈ I, b v
    rw [mul_sum]
    exact sum_congr rfl fun I _ => hterm I
  have hdi : dPart (fNum H X d u Y' D ω) i y = P * (ai * Z + ki * Si) := by
    unfold dPart
    change ∑ I ∈ indepSets H J, hess_cov_fTerm X d u Y' (Function.update y i 1) I -
        ∑ I ∈ indepSets H J, hess_cov_fTerm X d u Y' (Function.update y i 0) I = _
    rw [← sum_sub_distrib]
    calc ∑ I ∈ indepSets H J, (hess_cov_fTerm X d u Y' (Function.update y i 1) I -
            hess_cov_fTerm X d u Y' (Function.update y i 0) I)
        = ∑ I ∈ indepSets H J,
            (P * ai * (∏ v ∈ I, b v) +
              P * ki * ((∏ v ∈ I, b v) * (if i ∈ I then (1 : ℂ) else 0))) := by
          refine sum_congr rfl fun I _ => ?_
          rw [hess_cov_fTerm_dPart X d u Y' y hi I
            (hess_cov_ellC_y_ne_zero (hy i hi) hyi _), hterm I, hαi I]
          ring
      _ = P * ai * Z + P * ki * Si := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hSi]; rfl
      _ = P * (ai * Z + ki * Si) := by ring
  have hdj : dPart (fNum H X d u Y' D ω) j y = P * (aj * Z + kj * Sj) := by
    unfold dPart
    change ∑ I ∈ indepSets H J, hess_cov_fTerm X d u Y' (Function.update y j 1) I -
        ∑ I ∈ indepSets H J, hess_cov_fTerm X d u Y' (Function.update y j 0) I = _
    rw [← sum_sub_distrib]
    calc ∑ I ∈ indepSets H J, (hess_cov_fTerm X d u Y' (Function.update y j 1) I -
            hess_cov_fTerm X d u Y' (Function.update y j 0) I)
        = ∑ I ∈ indepSets H J,
            (P * aj * (∏ v ∈ I, b v) +
              P * kj * ((∏ v ∈ I, b v) * (if j ∈ I then (1 : ℂ) else 0))) := by
          refine sum_congr rfl fun I _ => ?_
          rw [hess_cov_fTerm_dPart X d u Y' y hj I
            (hess_cov_ellC_y_ne_zero (hy j hj) hyj _), hterm I, hαj I]
          ring
      _ = P * aj * Z + P * kj * Sj := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hSj]; rfl
      _ = P * (aj * Z + kj * Sj) := by ring
  have hd2 : d2Part (fNum H X d u Y' D ω) i j y =
      P * (ai * aj * Z + ai * kj * Sj + ki * aj * Si + ki * kj * Sij) := by
    unfold d2Part dPart
    change (∑ I ∈ indepSets H J,
          hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 1) I -
        ∑ I ∈ indepSets H J,
          hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 0) I) -
      (∑ I ∈ indepSets H J,
          hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 1) I -
        ∑ I ∈ indepSets H J,
          hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 0) I) = _
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    calc ∑ I ∈ indepSets H J,
          ((hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 1) I -
            hess_cov_fTerm X d u Y' (Function.update (Function.update y i 1) j 0) I) -
          (hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 1) I -
            hess_cov_fTerm X d u Y' (Function.update (Function.update y i 0) j 0) I))
        = ∑ I ∈ indepSets H J,
            (((P * (ai * aj) * (∏ v ∈ I, b v) +
                P * (ai * kj) * ((∏ v ∈ I, b v) * (if j ∈ I then (1 : ℂ) else 0))) +
                P * (ki * aj) * ((∏ v ∈ I, b v) * (if i ∈ I then (1 : ℂ) else 0))) +
                P * (ki * kj) * ((∏ v ∈ I, b v) *
                  ((if i ∈ I then (1 : ℂ) else 0) * (if j ∈ I then (1 : ℂ) else 0)))) := by
          refine sum_congr rfl fun I _ => ?_
          rw [hess_cov_fTerm_d2Part X d u Y' y hi hj hij I
            (hess_cov_ellC_y_ne_zero (hy i hi) hyi _)
            (hess_cov_ellC_y_ne_zero (hy j hj) hyj _), hterm I, hαi I, hαj I]
          ring
      _ = P * (ai * aj) * Z + P * (ai * kj) * Sj + P * (ki * aj) * Si + P * (ki * kj) * Sij := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hSi, hSj, hSij]
          rfl
      _ = P * (ai * aj * Z + ai * kj * Sj + ki * aj * Si + ki * kj * Sij) := by ring
  unfold hessLog
  rw [if_neg hij, hf0, hdi, hdj, hd2]
  change (P * Z * (P * (ai * aj * Z + ai * kj * Sj + ki * aj * Si + ki * kj * Sij)) -
      P * (ai * Z + ki * Si) * (P * (aj * Z + kj * Sj))) / (P * Z) ^ 2 =
    ki * kj * (Sij / Z - Si / Z * (Sj / Z))
  have hZ' : Z ≠ 0 := hZ
  field_simp [hP, hZ']
  ring

namespace N

/-- **[HESS-COV]** (`proof/sparse.md:206`, `SCSparseDefsNodes.lean:128`). -/
theorem hess_cov {d : ℕ} (hd : 2 ≤ d) : HessCovStmt d :=
  hess_cov_proof hd

end N

end SCSparse
end CritFPTAS
