import CritFPTAS.SCCutsSparseAsm
import CritFPTAS.SCPositiveFinal

/-!
# CUTS-SPARSE node [P18-SCALAR]: PROVED (the instantiation of (P18) with POSITIVE (F7))

`theorem N.p18_scalar_proof (hd) : P18ScalarStmt d`, the exact frozen type of the node
`N.p18_scalar` (`SCCutsSparseNodes.lean`). Imports only `SCCutsSparseAsm` (sorry-free) and the root
module `SCPositiveFinal` (POSITIVE, sorry-free in the root).

Source (cuts.md:225): "Use the centered observable `Y_i`. … start with the scalar test of `Y_i`,
using the shifted linear estimate (F7) as for (L7)."

Proof. Each row `i ∈ J` is split into two single-origin rows of POSITIVE (`RowsKernel` allows one
kernel origin per row; SCPOSITIVE-design note 5): `(i, false)` with kernel origin `x_i`, length `0`
and coefficient `−1_{x_i}`, and `(i, true)` with the shifted kernel origin `a_i ∼ x_i`, length `0` and
coefficient `−s_{a_ix_i}1_{a_i}`; weights `1_J`. Their weight per origin is `≤ 2m·1_A`, so (F6) case 1
(root `SCPositive.pos_f6_case1_final`, `Θ = Θ_dy(K_t, A)`) gives (F6), and (F7) (root
`SCPositive.pos_pot`) gives `log E_μe^{s·X} ≤ C(Θ + |s|ᵀJ|s|)` and `|s|ᵀJ|s| ≤ C‖s‖²`. With
`s_{(i,·)} = v_i`, `s·X = Σ_iv_i(−(σ_{x_i}−Eσ_{x_i}) − s_{a_ix_i}(σ_{a_i}−Eσ_{a_i})) = Σ_iv_iY_i`
because `E_μY_i = 0` (`sRow_mul_eq`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

theorem p18_scalar_proof {d : ℕ} (hd : 2 ≤ d) : P18ScalarStmt d := by
  intro Kt m hKt
  obtain ⟨CT, hCT, HF6⟩ := SCPositive.pos_f6_case1_final hd Kt (2 * m) 1 hKt (by positivity)
    zero_le_one
  obtain ⟨Cp, hCp, HP⟩ := SCPositive.pos_pot hd CT hCT
  refine ⟨Cp * (1 + 2 * Cp), by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ a x J hJ hmult v
  classical
  have hl := lamc_pos hd
  -- the split rows
  let R : SCPositive.PosRows (ι × Bool) V :=
    { org := fun j => x j.1
      sorg := fun j => if j.2 ∧ j.1 ∈ J then a j.1 else x j.1
      len := fun _ => 0
      wt := fun j => if j.1 ∈ J then 1 else 0
      coef := fun j y => if j.1 ∈ J then
          (if j.2 then (if y = a j.1 then -SCCutsPre.sRow (SCCutsPre.muC G d) (a j.1) (x j.1) else 0)
           else (if y = x j.1 then -1 else 0)) else 0
      sc := fun _ => 0 }
  have hG0 : ∀ u y, 0 ≤ Walks.greenLen G d 0 u y := fun u y => SCPos0.greenLen_nonneg G d 0 u y
  have hG1 : ∀ u, Walks.greenLen G d 0 u u = 1 := fun u => SCTransport.v0b_greenLen_zero_self G d u
  have hRK : SCPositive.RowsKernel G d 1 R := by
    intro j
    obtain ⟨i, b⟩ := j
    refine ⟨by show (0 : ℝ) ≤ if i ∈ J then 1 else 0; split_ifs <;> norm_num, ?_, fun y => ?_⟩
    · show (if b = true ∧ i ∈ J then a i else x i) = x i ∨ G.Adj (x i) (if b = true ∧ i ∈ J then a i else x i)
      split_ifs with h
      · exact Or.inr (hJ i h.2).1.symm
      · exact Or.inl rfl
    · show |(if i ∈ J then (if b = true then (if y = a i then -SCCutsPre.sRow (SCCutsPre.muC G d) (a i) (x i)
          else 0) else (if y = x i then -1 else 0)) else 0 : ℝ)| ≤
        1 * Walks.greenLen G d 0 (if b = true ∧ i ∈ J then a i else x i) y
      rw [one_mul]
      by_cases hi : i ∈ J
      · have hs := sRow_mem G hd (hJ i hi).1
        cases b with
        | true =>
          simp only [hi, if_true, and_self]
          by_cases hy : y = a i
          · subst hy; rw [if_pos rfl, hG1, abs_neg, abs_of_nonneg hs.1]; exact hs.2
          · rw [if_neg hy, abs_zero]; exact hG0 _ _
        | false =>
          simp only [hi, if_true, Bool.false_eq_true, false_and, if_false]
          by_cases hy : y = x i
          · subst hy; rw [if_pos rfl, hG1]; norm_num
          · rw [if_neg hy, abs_zero]; exact hG0 _ _
      · simp only [hi, if_false, abs_zero]; exact hG0 _ _
  -- weight per origin
  have hOrg : ∀ z, SCPositive.orgWt R z ≤ 2 * (m : ℝ) * SCTransport.ind A z := by
    intro z
    have hJf : J.filter (fun i => x i = z) = univ.filter (fun i => i ∈ J ∧ x i = z) := by
      ext i; simp
    have e : SCPositive.orgWt R z = 2 * ((J.filter (fun i => x i = z)).card : ℝ) := by
      unfold SCPositive.orgWt
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [hJf, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ((if x i = z then (if i ∈ J then (1 : ℝ) else 0) else 0) +
          (if x i = z then (if i ∈ J then (1 : ℝ) else 0) else 0)) =
        2 * (if i ∈ J ∧ x i = z then 1 else 0)
      by_cases h1 : i ∈ J <;> by_cases h2 : x i = z <;> simp [h1, h2] <;> norm_num
    rw [e]
    unfold SCTransport.ind
    by_cases hz : z ∈ A
    · rw [if_pos hz, mul_one]
      have := hmult z
      have h' : ((J.filter (fun i => x i = z)).card : ℝ) ≤ m := by exact_mod_cast this
      linarith
    · rw [if_neg hz, mul_zero]
      have : J.filter (fun i => x i = z) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi h => hz ?_
        rw [← h]; exact (hJ i hi).2
      rw [this]; simp
  have hF6 := HF6 V G hdeg A (ι × Bool) R hRK hOrg
  have hΘ := SCLarge.thetaDy_nonneg' G d Kt A
  obtain ⟨τ, -, -, -, -, hJq, Hlaw⟩ := HP V G hdeg (SCTransport.thetaDy G d Kt A) hΘ (ι × Bool)
    R.mat hF6
  have hsub : SCPositive.IsSubcrit d (fun _ : V => lamc d) := fun _ => ⟨hl.le, le_rfl⟩
  obtain ⟨Hlog, -⟩ := Hlaw (fun _ => lamc d) hsub
  set s : ι × Bool → ℝ := fun j => if j.1 ∈ J then v j.1 else 0 with hs
  have h1 := Hlog s
  have h2 := (hJq (fun j => |s j|)).2
  -- the identity `s·X = Σ_i v_i Y_i`
  have hid : ∀ σ, ∑ i ∈ J, v i * SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) (x i) σ =
      ∑ j, s j * SCPositive.rowX G (fun _ => lamc d) R.mat σ j := by
    intro σ
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
    have h0 : ∑ i ∈ univ.filter (fun i => i ∉ J),
        (s (i, true) * SCPositive.rowX G (fun _ => lamc d) R.mat σ (i, true) +
          s (i, false) * SCPositive.rowX G (fun _ => lamc d) R.mat σ (i, false)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_filter] at hi
        simp only [hs, hi.2, if_false, zero_mul, add_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmat : ∀ (b : Bool) (y : V), R.mat (i, b) y = R.coef (i, b) y := fun b y => by
      show Real.sqrt (if i ∈ J then 1 else 0) * _ = _
      rw [if_pos hi, Real.sqrt_one, one_mul]
    have hXt : SCPositive.rowX G (fun _ => lamc d) R.mat σ (i, true) =
        -SCCutsPre.sRow (SCCutsPre.muC G d) (a i) (x i) *
          SCPositive.centSpin G (fun _ => lamc d) σ (a i) := by
      unfold SCPositive.rowX
      simp only [hmat]
      show ∑ y, (if i ∈ J then (if true = true then (if y = a i then
          -SCCutsPre.sRow (SCCutsPre.muC G d) (a i) (x i) else 0) else (if y = x i then -1 else 0))
          else 0) * SCPositive.centSpin G (fun _ => lamc d) σ y = _
      simp only [hi, if_true]
      rw [Finset.sum_eq_single (a i) (fun y _ hy => by rw [if_neg hy, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hXf : SCPositive.rowX G (fun _ => lamc d) R.mat σ (i, false) =
        -SCPositive.centSpin G (fun _ => lamc d) σ (x i) := by
      unfold SCPositive.rowX
      simp only [hmat]
      show ∑ y, (if i ∈ J then (if false = true then (if y = a i then
          -SCCutsPre.sRow (SCCutsPre.muC G d) (a i) (x i) else 0) else (if y = x i then -1 else 0))
          else 0) * SCPositive.centSpin G (fun _ => lamc d) σ y = _
      simp only [hi, if_true, Bool.false_eq_true, if_false]
      rw [Finset.sum_eq_single (x i) (fun y _ hy => by rw [if_neg hy, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, neg_one_mul]
    rw [hXt, hXf]
    simp only [hs, hi, if_true]
    have hc := sRow_mul_eq G hd (a i) (x i)
    have hEa : SCPositive.hcMean G (fun _ => lamc d) (a i) =
        SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (a i)) := rfl
    have hEx : SCPositive.hcMean G (fun _ => lamc d) (x i) =
        SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB (x i)) := rfl
    unfold SCPositive.centSpin SCCutsPre.Yrow
    rw [hEa, hEx]
    have hsa : SCPositive.spinR σ (a i) = SCCutsPre.occB (a i) σ := rfl
    have hsx : SCPositive.spinR σ (x i) = SCCutsPre.occB (x i) σ := rfl
    rw [hsa, hsx]
    linear_combination (v i) * hc
  -- `Σ_j |s_j|² = 2Σ_{i∈J}v_i²`
  have hs2 : ∑ j, |s j| ^ 2 = 2 * ∑ i ∈ J, v i ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sq_abs]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
    have h0 : ∑ i ∈ univ.filter (fun i => i ∉ J), (s (i, true) ^ 2 + s (i, false) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_filter] at hi; simp [hs, hi.2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by simp only [hs, hi, if_true]; ring
  have hmu : SCProb.hcMu G (fun _ => lamc d) = SCCutsPre.muC G d := rfl
  rw [hmu] at h1
  have hfun : (fun σ => ∑ i ∈ J, v i * SCCutsPre.Yrow (SCCutsPre.muC G d) (a i) (x i) σ) =
      (fun σ => ∑ j, s j * SCPositive.rowX G (fun _ => lamc d) R.mat σ j) := funext hid
  rw [hfun]
  have hv0 : 0 ≤ ∑ i ∈ J, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc SCPositive.logMGF (SCCutsPre.muC G d) (fun σ => ∑ j, s j * SCPositive.rowX G (fun _ => lamc d) R.mat σ j)
      ≤ Cp * (SCTransport.thetaDy G d Kt A +
          ∑ i, ∑ j, |s i| * SCPositive.jMat G d τ (SCPositive.absMat R.mat) i j * |s j|) := h1
    _ ≤ Cp * (SCTransport.thetaDy G d Kt A + Cp * (2 * ∑ i ∈ J, v i ^ 2)) := by
        rw [← hs2]; exact mul_le_mul_of_nonneg_left (by linarith) hCp
    _ ≤ Cp * (1 + 2 * Cp) * (SCTransport.thetaDy G d Kt A + ∑ i ∈ J, v i ^ 2) := by
        nlinarith [mul_nonneg hCp hΘ, mul_nonneg hCp hv0, mul_nonneg (mul_nonneg hCp hCp) hΘ]

/-- The proof has exactly the frozen type of the node. -/
example {d : ℕ} (hd : 2 ≤ d) : P18ScalarStmt d = type_of% (p18_scalar_proof hd) := rfl

end CritFPTAS.SCCutsSparse.N
