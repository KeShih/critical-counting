import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [FW-AFF] `fw_aff` (PROVED)

`FwAffStmt` (frozen, `SCSparseDefsNodes.lean`; sparse.md:19 "Thus `f_ω(u)=0` and `∂_if_ω(u)=μ_i`"):
`F_ω` depends only on the test labels, is affine in each of them, and `F_ω(u) = 1`.
Proof: in every summand of `fNum` the factor at `i` is `ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) = 1/ℓ_u + y_i X/ℓ_u`
(affine in `y_i`) and the other factors do not involve `y_i` (`fNum_update`); at `y = u` every factor is
`1` and `fNum(u) = Z_J ≥ 1` (the empty set contributes `1`, activities are nonnegative).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SCArms SCClock

section

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)

/-- `fNum` along the coordinate `i ∈ Y'` is affine: `fNum(y_i ← z) = A + z B`. -/
theorem fNum_update (y : V → ℂ) {i : V} (hi : i ∈ Y') :
    ∃ A B : ℂ, ∀ z : ℂ, fNum H X d u Y' D ω (Function.update y i z) = A + z * B := by
  set J := jSet H (extAct d X u) D ω
  let c : Finset V → ℂ := fun I => ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ)
  let R : Finset V → ℂ := fun I =>
    ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))
  let e : Finset V → ℂ := fun I => ellC d (u i : ℂ) (decide (i ∈ I))
  let x : Finset V → ℂ := fun I => (xSpin d (decide (i ∈ I)) : ℂ)
  refine ⟨∑ I ∈ indepSets H J, c I * (1 / e I) * R I, ∑ I ∈ indepSets H J, c I * (x I / e I) * R I,
    fun z => ?_⟩
  unfold fNum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_prod_erase Y' _ hi]
  have hrest : ∏ k ∈ Y'.erase i, ellC d (Function.update y i z k) (decide (k ∈ I)) /
      ellC d (u k : ℂ) (decide (k ∈ I)) = R I := by
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  show c I * (ellC d z (decide (i ∈ I)) / e I * R I) = c I * (1 / e I) * R I + z * (c I * (x I / e I) * R I)
  unfold ellC
  rw [add_div]
  ring

/-- **[FW-AFF]**: multiaffinity of `F_ω`. -/
theorem fw_isMultiAffine : IsMultiAffine Y' (Fw H X d u Y' D ω) := by
  refine ⟨fun y y' hyy' => ?_, fun i hi y => ?_⟩
  · unfold Fw fNum
    congr 1
    refine sum_congr rfl fun I _ => ?_
    congr 1
    exact prod_congr rfl fun k hk => by rw [hyy' k hk]
  · obtain ⟨A, B, hAB⟩ := fNum_update H X d u Y' D ω y hi
    have hy : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
    unfold dPart Fw
    conv_lhs => rw [hy]
    rw [hAB (y i), hAB 0, hAB 1]
    ring

/-- `F_ω(u) = 1` for nonnegative activities and reference labels in `[0,1)` (`d ≥ 2`). -/
theorem fw_cl_one (hd : 2 ≤ d) (hact : ∀ v, 0 ≤ extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    Fw H X d u Y' D ω (cl u) = 1 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hne : ∀ k ∈ Y', ∀ b : Bool, ellC d (u k : ℂ) b ≠ 0 := by
    intro k hk b
    unfold ellC xSpin
    cases b
    · -- vacant: `1 + u/(d−1) ≥ 1`
      have hpos : (0 : ℝ) < 1 + u k * (1 / ((d : ℝ) - 1)) := by
        have : 0 ≤ u k * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu k hk).1 (by positivity)
        linarith
      intro h
      have h' : ((1 + u k * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
        push_cast at h ⊢; simpa using h
      exact hpos.ne' (Complex.ofReal_eq_zero.1 h')
    · -- occupied: `1 − u ≠ 0`
      have hpos : (0 : ℝ) < 1 - u k := by linarith [(hu k hk).2]
      intro h
      have h' : ((1 - u k : ℝ) : ℂ) = 0 := by
        push_cast at h ⊢; simpa [sub_eq_add_neg] using h
      exact hpos.ne' (Complex.ofReal_eq_zero.1 h')
  have hnum : fNum H X d u Y' D ω (cl u) =
      ((∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v : ℝ) : ℂ) := by
    unfold fNum
    push_cast
    refine sum_congr rfl fun I _ => ?_
    have h1 : ∏ k ∈ Y', ellC d (cl u k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) = 1 :=
      prod_eq_one fun k hk => by simpa [cl] using div_self (hne k hk (decide (k ∈ I)))
    rw [h1, mul_one]
  have hpos : (1 : ℝ) ≤ ∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v := by
    have h0 : (∅ : Finset V) ∈ indepSets H (jSet H (extAct d X u) D ω) :=
      mem_indepSets.2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
    have := single_le_sum (f := fun I => ∏ v ∈ I, extAct d X u v)
      (fun I _ => prod_nonneg fun v _ => hact v) h0
    simpa using this
  unfold Fw
  rw [hnum]
  refine div_self ?_
  exact_mod_cast (show (∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v) ≠ 0
    by linarith)

end

/-- **[FW-AFF]** (sparse.md:19). -/
theorem fw_aff_proof {d : ℕ} (hd : 2 ≤ d) : FwAffStmt d := by
  intro V _ _ H _ X u Y' D ω
  exact ⟨fw_isMultiAffine H X d u Y' D ω, fun hact hu => fw_cl_one H X d u Y' D ω hd hact hu⟩

end SCSparse
end CritFPTAS
