import CritFPTAS.SCChainDefs
import CritFPTAS.SCClkHardN_mean_pi
import CritFPTAS.ScaleDampNeg
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.ScaleDampCycle
import CritFPTAS.SCInterpN_i6_rect
import CritFPTAS.SCN10Defs

/-!
Node `r6_mean_score` (`proof/chain.md:110–115`), hypotheses exactly the frozen ones (`SCChainNodes.lean:91`):
`RetainBasicStmt`, `AuxGraphIdStmt`, `OccLipCovsumStmt`, `SCInterp.I6RStmt`, `SCSparse.FwCondStmt`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH Finset

section r6

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `hcE` of an affine function (`SCClockHC.lean:39`). -/
lemma r6_hcE_affine (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (c₀ c₁ : ℝ) (f : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => c₀ + c₁ * f J) = c₀ + c₁ * SCClock.hcE G b T f := by
  have hZ := (SCClock.Zw_pos (G := G) hb T).ne'
  unfold SCClock.hcE
  have h1 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (c₀ + c₁ * f J) =
      c₀ * SCClock.Zw G b T + c₁ * ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * f J := by
    unfold SCClock.Zw
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun J _ => by ring
  rw [h1]
  field_simp

/-- Occupancies lie in `[0, 1]` (`SCClockHC.lean:46`). -/
lemma r6_hcOcc_mem (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (i : V) : 0 ≤ SCClock.hcOcc G b T i ∧ SCClock.hcOcc G b T i ≤ 1 := by
  have h01 : ∀ J : Finset V, 0 ≤ SCClock.occ i J ∧ SCClock.occ i J ≤ 1 := fun J => by
    unfold SCClock.occ; split_ifs <;> norm_num
  unfold SCClock.hcOcc
  refine ⟨SCN10.hcE_nonneg hb fun J _ => (h01 J).1, ?_⟩
  have := SCN10.hcE_mono (G := G) hb (T := T) (f := SCClock.occ i) (f' := fun _ => 1)
    fun J _ => (h01 J).2
  rwa [SCClock.hcE_const hb] at this

/-- Isolated-vertex factorization, real form of `SCInterpN_seg_bound.lean:908` (private there). -/
lemma r6_sum_exH_factor (P : DirectedProblem V d) (l : List V) (b : V → ℝ) (f : Finset V → ℝ)
    (hf : ∀ I : Finset V, f I = f (I ∩ SCClkRows.extV P l)) :
    ∑ I ∈ indepSets (SCForest.exH P l) univ, (∏ v ∈ I, b v) * f I =
      (∑ K ∈ (univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v) *
        ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ v ∈ J, b v) * f J := by
  set E := SCClkRows.extV P l
  set O := univ \ E
  have hEO_disj : Disjoint E O := disjoint_sdiff_self_right
  have hEO_union : E ∪ O = univ := union_sdiff_of_subset (subset_univ E)
  have hprod_sum :
      (∑ K ∈ O.powerset, ∏ v ∈ K, b v) * ∑ J ∈ indepSets P.GS E, (∏ v ∈ J, b v) * f J =
        ∑ p ∈ indepSets P.GS E ×ˢ O.powerset, (∏ v ∈ p.1, b v) * (∏ v ∈ p.2, b v) * f p.1 := by
    rw [sum_mul, sum_product_right]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  rw [hprod_sum]
  refine sum_bij' (fun I _ => (I ∩ E, I ∩ O)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have hInd := (SCClock.mem_indepSets.1 hI).2
    refine mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨inter_subset_right, ?_⟩,
      mem_powerset.2 inter_subset_right⟩
    intro x hx y hy hadj
    have hxE := (mem_inter.1 hx).2
    have hyE := (mem_inter.1 hy).2
    have hxl : x ∉ l.toFinset := (mem_sdiff.1 hxE).2
    have hyl : y ∉ l.toFinset := (mem_sdiff.1 hyE).2
    exact hInd x (mem_inter.1 hx).1 y (mem_inter.1 hy).1 ⟨hadj, hxl, hyl⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨hJ, hK⟩
    have hJind := (SCClock.mem_indepSets.1 hJ).2
    have hKO := mem_powerset.1 hK
    refine SCClock.mem_indepSets.2 ⟨subset_univ _, fun x hx y hy hadj => ?_⟩
    have hxS : x ∈ P.S := hadj.1.2.1
    have hyS : y ∈ P.S := hadj.1.2.2
    have hxE : x ∈ E := mem_sdiff.2 ⟨hxS, hadj.2.1⟩
    have hyE : y ∈ E := mem_sdiff.2 ⟨hyS, hadj.2.2⟩
    have hxJ : x ∈ p.1 := by
      rcases mem_union.1 hx with h | h
      · exact h
      · exact absurd hxE (disjoint_left.1 hEO_disj.symm (hKO h))
    have hyJ : y ∈ p.1 := by
      rcases mem_union.1 hy with h | h
      · exact h
      · exact absurd hyE (disjoint_left.1 hEO_disj.symm (hKO h))
    exact hJind x hxJ y hyJ hadj.1
  · intro I _
    rw [← inter_union_distrib_left, hEO_union, inter_univ]
  · intro p hp
    rcases mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hKO := mem_powerset.1 hK
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxE⟩
        · exact hx
        · exact absurd hxE (disjoint_left.1 hEO_disj.symm (hKO hx))
      · intro hx; exact ⟨Or.inl hx, hJE hx⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxO⟩
        · exact absurd (hJE hx) (disjoint_left.1 hEO_disj.symm hxO)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hKO hx⟩
  · intro I _
    have hdisj : Disjoint (I ∩ E) (I ∩ O) := hEO_disj.mono inter_subset_right inter_subset_right
    have hunion : I = (I ∩ E) ∪ (I ∩ O) := by
      rw [← inter_union_distrib_left, hEO_union, inter_univ]
    conv_lhs => rw [hunion, prod_union hdisj]
    rw [← hunion, hf I]

/-- Occupancy on `exH P l` over `univ` equals occupancy on `P.GS` over `extV P l`. -/
lemma r6_hcOcc_exH (P : DirectedProblem V d) (l : List V) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {i : V} (hi : i ∈ SCClkRows.extV P l) :
    SCClock.hcOcc (SCForest.exH P l) b univ i = SCClock.hcOcc P.GS b (SCClkRows.extV P l) i := by
  have hnum := r6_sum_exH_factor P l b (SCClock.occ i) (fun I => by
    unfold SCClock.occ; simp only [mem_inter, hi, and_true])
  have hden := r6_sum_exH_factor P l b (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at hden
  have hK : 0 < ∑ K ∈ (univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v := by
    have h1 := single_le_sum (f := fun K : Finset V => ∏ v ∈ K, b v)
      (fun K _ => prod_nonneg fun v _ => hb v) (empty_mem_powerset (univ \ SCClkRows.extV P l))
    simp only [prod_empty] at h1
    linarith
  unfold SCClock.hcOcc SCClock.hcE SCClock.Zw
  rw [hnum, hden, mul_div_mul_left _ _ hK.ne']

/-- `ℓ_y(σ)` at a real label is real (`SCSparseDefs.lean:91`). -/
lemma r6_ellC_ofReal (y : ℝ) (σ : Bool) :
    SCSparse.ellC d (y : ℂ) σ = ((1 + y * SCSparse.xSpin d σ : ℝ) : ℂ) := by
  unfold SCSparse.ellC; push_cast; ring

/-- `ℓ_y(σ) > 0` for `0 ≤ y < 1` (`SCSparseDefs.lean:88`). -/
lemma r6_ell_pos (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (σ : Bool) :
    0 < 1 + y * SCSparse.xSpin d σ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  cases σ
  · simp only [SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
    have : 0 ≤ y * (1 / ((d : ℝ) - 1)) := mul_nonneg h0 (by positivity)
    linarith
  · simp only [SCSparse.xSpin, ↓reduceIte]; linarith

/-- `F_ω(u) = 1` (`SCSparseDefs.lean:197`). -/
lemma r6_Fw_cl (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ)
    (Y D ω : Finset V) (hnn : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) :
    SCSparse.Fw H X d u Y D ω (SCSparse.cl u) = 1 := by
  unfold SCSparse.Fw
  have hne : SCSparse.fNum H X d u Y D ω (SCSparse.cl u) ≠ 0 := by
    have h : SCSparse.fNum H X d u Y D ω (SCSparse.cl u) =
        ((SCClock.Zw H (SCArms.extAct d X u) (SCArms.jSet H (SCArms.extAct d X u) D ω) : ℝ) : ℂ) := by
      unfold SCSparse.fNum SCClock.Zw
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun I _ => ?_
      have h1 : ∏ i ∈ Y, SCSparse.ellC d (SCSparse.cl u i) (decide (i ∈ I)) /
          SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) = 1 := by
        refine prod_eq_one fun i hi => div_self ?_
        show SCSparse.ellC d ((u i : ℝ) : ℂ) _ ≠ 0
        rw [r6_ellC_ofReal]
        exact Complex.ofReal_ne_zero.2 (r6_ell_pos hd (hu i hi).1 (hu i hi).2 _).ne'
      rw [h1, mul_one]
    rw [h]
    exact Complex.ofReal_ne_zero.2 (SCClock.Zw_pos hnn _).ne'
  exact div_self hne

/-- Partition of a sum over configurations by their trace on `D`. -/
lemma r6_sum_partition {M : Type*} [AddCommMonoid M] (D : Finset V) (s : Finset (Finset V))
    (g : Finset V → M) :
    ∑ ω ∈ D.powerset, ∑ I ∈ s, (if I ∩ D = ω then g I else 0) = ∑ I ∈ s, g I := by
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_ite_eq]
  exact if_pos (mem_powerset.2 inter_subset_right)

/-- The neutral mean of `∂_i log F_ω(u)` is the exterior mean of `X_i / ℓ_{u_i}` (`chain.md:113`). -/
lemma r6_nuExp_gradLog (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ)
    (Y D : Finset V) (hnn : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hpos : ∀ i ∈ Y, 0 < SCArms.extAct d X u i) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1)
    (hFar : SCSparse.FarFromD H D Y) {i : V} (hi : i ∈ Y) :
    nuExp H X d u D (fun ω =>
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re) =
      SCClock.hcE H (SCArms.extAct d X u) univ (fun I =>
        SCSparse.xSpin d (decide (i ∈ I)) / (1 + u i * SCSparse.xSpin d (decide (i ∈ I)))) := by
  have hZt : 0 < SCClock.Zw H (SCArms.extAct d X u) univ := SCClock.Zw_pos hnn univ
  have hratio : ∀ (c : ℂ) (I : Finset V),
      ∏ j ∈ Y, SCSparse.ellC d (Function.update (SCSparse.cl u) i c j) (decide (j ∈ I)) /
          SCSparse.ellC d (u j : ℂ) (decide (j ∈ I)) =
        SCSparse.ellC d c (decide (i ∈ I)) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) := by
    intro c I
    rw [prod_eq_single_of_mem i hi]
    · rw [Function.update_self]
    · intro j hj hji
      rw [Function.update_of_ne hji]
      refine div_self ?_
      show SCSparse.ellC d ((u j : ℝ) : ℂ) _ ≠ 0
      rw [r6_ellC_ofReal]
      exact Complex.ofReal_ne_zero.2 (r6_ell_pos hd (hu j hj).1 (hu j hj).2 _).ne'
  have hω : ∀ ω ∈ D.powerset,
      ((nuLaw H X d u D ω : ℝ) : ℂ) *
          SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) =
        (((SCClock.Zw H (SCArms.extAct d X u) univ)⁻¹ : ℝ) : ℂ) * ∑ I ∈ indepSets H univ, (if I ∩ D = ω then
          ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) * ((SCSparse.ellC d 1 (decide (i ∈ I)) -
            SCSparse.ellC d 0 (decide (i ∈ I))) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)))
          else 0) := by
    intro ω hω
    have hωD : ω ⊆ D := mem_powerset.1 hω
    have h1 := H_fwc V H X u Y D hnn hpos hu hFar ω hωD (Function.update (SCSparse.cl u) i 1)
    have h0 := H_fwc V H X u Y D hnn hpos hu hFar ω hωD (Function.update (SCSparse.cl u) i 0)
    simp only [hratio] at h1 h0
    have hnu : nuLaw H X d u D ω = (SCClock.Zw H (SCArms.extAct d X u) univ)⁻¹ *
        ∑ I ∈ indepSets H univ, (if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) := by
      unfold nuLaw SCClock.hcE
      rw [div_eq_inv_mul]
      congr 1
      exact sum_congr rfl fun I _ => by by_cases hI : I ∩ D = ω <;> simp [hI]
    unfold SCSparse.gradLog SCSparse.dPart
    rw [r6_Fw_cl hd H X u Y D ω hnn hu, div_one, hnu]
    calc (((SCClock.Zw H (SCArms.extAct d X u) univ)⁻¹ *
            ∑ I ∈ indepSets H univ, (if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) : ℝ) : ℂ) *
          (SCSparse.Fw H X d u Y D ω (Function.update (SCSparse.cl u) i 1) -
            SCSparse.Fw H X d u Y D ω (Function.update (SCSparse.cl u) i 0))
        = (((SCClock.Zw H (SCArms.extAct d X u) univ)⁻¹ : ℝ) : ℂ) *
          (SCSparse.Fw H X d u Y D ω (Function.update (SCSparse.cl u) i 1) *
              ((∑ I ∈ indepSets H univ, (if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) : ℝ) : ℂ) -
            SCSparse.Fw H X d u Y D ω (Function.update (SCSparse.cl u) i 0) *
              ((∑ I ∈ indepSets H univ, (if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = _ := by
          rw [← h1, ← h0, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun I _ => ?_
          split_ifs
          · ring
          · ring
  unfold nuExp
  have hre : ∀ ω, nuLaw H X d u D ω *
      (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re =
      (((nuLaw H X d u D ω : ℝ) : ℂ) *
        SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re :=
    fun ω => (Complex.re_ofReal_mul _ _).symm
  rw [sum_congr rfl fun ω _ => hre ω, ← Complex.re_sum, sum_congr rfl hω, ← mul_sum,
    r6_sum_partition]
  have hψ : ∀ I : Finset V, ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) * ((SCSparse.ellC d 1 (decide (i ∈ I)) -
      SCSparse.ellC d 0 (decide (i ∈ I))) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) =
      (((∏ v ∈ I, SCArms.extAct d X u v) * (SCSparse.xSpin d (decide (i ∈ I)) /
        (1 + u i * SCSparse.xSpin d (decide (i ∈ I)))) : ℝ) : ℂ) := by
    intro I
    rw [r6_ellC_ofReal]
    unfold SCSparse.ellC
    push_cast
    ring
  rw [sum_congr rfl fun I _ => hψ I, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold SCClock.hcE
  rw [div_eq_inv_mul]

/-- Coefficients of the score of a root with label `x` as an affine function of its occupancy. -/
lemma r6_const_eq (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    SCSparse.xSpin d false / (1 + x * SCSparse.xSpin d false) =
        1 / ((d : ℝ) - 1) / SCScores.labB d x ∧
      SCSparse.xSpin d true / (1 + x * SCSparse.xSpin d true) -
          SCSparse.xSpin d false / (1 + x * SCSparse.xSpin d false) =
        SCScores.labActD d x / (lamc d * (1 - x) / SCScores.labB d x) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hx1 : 1 - x ≠ 0 := by linarith
  have hlam : lamc d ≠ 0 := (lamc_pos hd).ne'
  have hdx : (d : ℝ) - 1 + x ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hB : SCScores.labB d x = ((d : ℝ) - 1 + x) / ((d : ℝ) - 1) := by
    unfold SCScores.labB; field_simp
  have e1 : SCSparse.xSpin d true / (1 + x * SCSparse.xSpin d true) = -1 / (1 - x) := by
    simp only [SCSparse.xSpin, ↓reduceIte]; ring_nf
  have e2 : SCSparse.xSpin d false / (1 + x * SCSparse.xSpin d false) = 1 / ((d : ℝ) - 1 + x) := by
    simp only [SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
    field_simp
  have e3 : SCScores.labActD d x / (lamc d * (1 - x) / SCScores.labB d x) =
      -(d : ℝ) / (((d : ℝ) - 1 + x) * (1 - x)) := by
    unfold SCScores.labActD
    rw [hB]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [e2, hB]; field_simp
  · rw [e1, e2, e3, div_sub_div _ _ hx1 hdx,
      div_eq_div_iff (mul_ne_zero hx1 hdx) (mul_ne_zero hdx hx1)]
    ring

/-- The mean score at a root with label `x < 1` is affine in its exterior occupancy. -/
lemma r6_mean_score_occ (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (Y D : Finset V)
    (hYX : Y ⊆ SCForest.exX P l) (hnn : ∀ v, 0 ≤ SCArms.extAct d (SCForest.exX P l) u v)
    (hpos : ∀ i ∈ Y, 0 < SCArms.extAct d (SCForest.exX P l) u i)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (hFar : SCSparse.FarFromD (SCForest.exH P l) D Y)
    {i : V} (hi : i ∈ Y) :
    nuExp (SCForest.exH P l) (SCForest.exX P l) d u D (fun ω =>
        (SCSparse.gradLog (SCSparse.Fw (SCForest.exH P l) (SCForest.exX P l) d u Y D ω) i
          (SCSparse.cl u)).re) =
      1 / ((d : ℝ) - 1) / SCScores.labB d (u i) +
        SCScores.labActD d (u i) / (lamc d * (1 - u i) / SCScores.labB d (u i)) *
          SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P l) u) (SCClkRows.extV P l) i := by
  rw [r6_nuExp_gradLog hd H_fwc _ _ u Y D hnn hpos hu hFar hi]
  obtain ⟨hc1, hc2⟩ := r6_const_eq hd (hu i hi).1 (hu i hi).2
  have hψ : (fun I : Finset V => SCSparse.xSpin d (decide (i ∈ I)) /
      (1 + u i * SCSparse.xSpin d (decide (i ∈ I)))) =
      fun I => SCSparse.xSpin d false / (1 + u i * SCSparse.xSpin d false) +
        (SCSparse.xSpin d true / (1 + u i * SCSparse.xSpin d true) -
          SCSparse.xSpin d false / (1 + u i * SCSparse.xSpin d false)) * SCClock.occ i I := by
    funext I
    unfold SCClock.occ
    by_cases hiI : i ∈ I <;> simp [hiI]
  rw [hψ, r6_hcE_affine _ hnn, hc2, hc1]
  unfold SCClock.hcOcc
  rw [← SCClock.hcOcc, ← SCClock.hcOcc,
    r6_hcOcc_exH P l hnn (SCClkHard.L.root_mem_extV (hYX hi))]

/-- The exterior score `z_i(v)` is affine in the occupancy (`SCClkHardN_mean_pi.lean:344`). -/
lemma r6_maZ_occ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {v : V → ℝ}
    (hv : v ∈ SCScores.cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l)
    (hvi : v i < 1) :
    SCScores.maZ (SCForest.exX P l) (SCScores.labCoef P l) v i =
      1 / ((d : ℝ) - 1) / SCScores.labB d (v i) +
        SCScores.labActD d (v i) / (lamc d * (1 - v i) / SCScores.labB d (v i)) *
          SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P l) v) (SCClkRows.extV P l) i := by
  rw [← SCClkHard.N.mean_pi_hcE_fHard_eq_maZ hd P l hv hi]
  have hb : ∀ w, 0 ≤ SCScores.labAct P l v w := fun w => (SCClkHard.L.labAct_nonneg_le hd hv w).1
  have hiT := SCClkHard.L.root_mem_extV hi
  have hB : 0 < SCScores.labB d (v i) :=
    lt_of_lt_of_le one_pos (SCClkHard.N.mean_pi_one_le_labB hd (hv i hi).1)
  have hai : SCScores.labAct P l v i = lamc d * (1 - v i) / SCScores.labB d (v i) := by
    unfold SCScores.labAct; rw [if_pos hi]
  have hapos : 0 < lamc d * (1 - v i) / SCScores.labB d (v i) :=
    div_pos (mul_pos (lamc_pos hd) (by linarith)) hB
  have hW := (SCClock.Zw_pos (G := P.GS) hb (SCClkRows.extV P l)).ne'
  unfold SCClkHard.fHard
  rw [r6_hcE_affine P.GS hb]
  congr 1
  have hvac : SCClock.hcE P.GS (SCScores.labAct P l v) (SCClkRows.extV P l)
      (fun I => if I ∩ SCClkRows.nbH P l i = ∅ then (1 : ℝ) else 0) =
      SCClock.Zw P.GS (SCScores.labAct P l v) (delN P.GS (SCClkRows.extV P l) i) /
        SCClock.Zw P.GS (SCScores.labAct P l v) (SCClkRows.extV P l) := by
    unfold SCClock.hcE
    congr 1
    unfold SCClock.Zw
    rw [← SCClkHard.N.mean_pi_indep_filter_nbH P l hi, sum_filter]
    exact sum_congr rfl fun I _ => by
      by_cases hI : I ∩ SCClkRows.nbH P l i = ∅ <;> simp [hI]
  change SCScores.labActD d (v i) * SCClock.hcE P.GS (SCScores.labAct P l v) (SCClkRows.extV P l)
      (fun I => if I ∩ SCClkRows.nbH P l i = ∅ then (1 : ℝ) else 0) =
    SCScores.labActD d (v i) / (lamc d * (1 - v i) / SCScores.labB d (v i)) *
      SCClock.hcOcc P.GS (SCScores.labAct P l v) (SCClkRows.extV P l) i
  have hl : lamc d ≠ 0 := (lamc_pos hd).ne'
  have h1v : 1 - v i ≠ 0 := by linarith
  rw [hvac, SCClock.hcOcc_eq hb hiT, hai]
  field_simp

/-- `Z(G[T]) = Z(G_S[T])` for `T ⊆ S` (`SCStaticN_transport.lean:168`). -/
lemma r6_Z_GS (P : DirectedProblem V d) {T : Finset V} (hT : T ⊆ P.S) (lam : ℝ) :
    CritFPTAS.Z P.GS lam T = CritFPTAS.Z P.G lam T := by
  have hI : indepSets P.GS T = indepSets P.G T := by
    ext I
    simp only [indepSets, mem_filter, mem_powerset]
    refine and_congr_right fun hIT => ?_
    constructor
    · intro h x hx y hy hadj
      exact h x hx y hy ⟨hadj, hT (hIT hx), hT (hIT hy)⟩
    · intro h x hx y hy hadj
      exact h x hx y hy hadj.1
  unfold CritFPTAS.Z
  rw [hI]

/-- Changing labels off `Y` from the cube to `[0, p₀]` costs at most `3` per site in `labF`. -/
lemma r6_labF_compare (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {Y : Finset V}
    (hYX : Y ⊆ SCForest.exX P l) {u v : V → ℝ} (hu : u ∈ SCScores.cube (SCForest.exX P l))
    (hv : ∀ i ∈ SCForest.exX P l, 0 ≤ v i ∧ v i ≤ p0 d) (hYeq : ∀ i ∈ Y, v i = u i) :
    (1 / 3 : ℝ) ^ (SCForest.exX P l \ Y).card * SCScores.labF P l u ≤ SCScores.labF P l v := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : p0 d ≤ 1 / 3 := by
    unfold p0; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  unfold SCScores.labF
  rw [← SCN10.hcE_const_mul]
  refine SCN10.hcE_mono (fun _ => (lamc_pos hd).le) fun J _ => ?_
  have hX : ∀ i, -1 ≤ AH.Xsp (d := d) J (some i) ∧ AH.Xsp (d := d) J (some i) ≤ 1 := by
    intro i
    have e : AH.Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
    have hq0 : 0 < qd d := qd_pos hd
    have hq : 1 / 2 ≤ qd d := by
      unfold qd; rw [le_div_iff₀ (by linarith)]; linarith
    rw [e]
    split_ifs
    · norm_num
    · rw [sub_zero]
      have h1 : 1 ≤ 1 / qd d := by
        rw [le_div_iff₀ hq0]
        have : qd d ≤ 1 := by unfold qd; rw [div_le_one (by linarith)]; linarith
        linarith
      have h2 : 1 / qd d ≤ 2 := by rw [div_le_iff₀ hq0]; linarith
      constructor <;> linarith
  rw [← prod_sdiff hYX, ← prod_sdiff hYX (f := fun i => 1 + v i * AH.Xsp (d := d) J (some i))]
  have hYpart : ∏ i ∈ Y, (1 + u i * AH.Xsp (d := d) J (some i)) =
      ∏ i ∈ Y, (1 + v i * AH.Xsp (d := d) J (some i)) :=
    prod_congr rfl fun i hi => by rw [hYeq i hi]
  rw [hYpart, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i hi => ?_)
  · rw [← prod_const (1 / 3 : ℝ), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · have hi' := (mem_sdiff.1 hi).1
      have hX1 := (hX i).1
      have h0 := (hu i hi').1
      have h1 := (hu i hi').2
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ AH.Xsp (d := d) J (some i) + 1)]
    · have hi' := (mem_sdiff.1 hi).1
      have hXi := hX i
      have hu0 := (hu i hi').1
      have hu1 := (hu i hi').2
      have hv0 := (hv i hi').1
      have hv1 := (hv i hi').2
      nlinarith
  · have hi' := hYX hi
    have := (hX i).1
    have hv0 := (hv i hi').1
    have hv1 := (hv i hi').2
    nlinarith

/-- One AM-GM split of the charge exponential (`chain.md:113`). -/
lemma r6_exp_split {cZ κ R T θ : ℝ} (hcZ1 : cZ ≤ 1 / 2) (hR : 0 ≤ R)
    (hT : 0 ≤ T) (hθ : 2 * cZ * κ ≤ θ) :
    Real.exp (cZ * (1 + Real.log (1 + T) + κ * R)) ≤
      Real.exp cZ / 2 * (1 + T + Real.exp (θ * R)) := by
  have hA0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp (cZ * Real.log (1 + T)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (cZ * (κ * R)) := ⟨_, rfl⟩
  have e1 : Real.exp (cZ * (1 + Real.log (1 + T) + κ * R)) = Real.exp cZ * (p * q) := by
    rw [hp, hq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp2 : p * p ≤ 1 + T := by
    rw [hp, ← Real.exp_add]
    calc Real.exp (cZ * Real.log (1 + T) + cZ * Real.log (1 + T))
        ≤ Real.exp (Real.log (1 + T)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hcZ1 hA0])
      _ = 1 + T := Real.exp_log (by linarith)
  have hq2 : q * q ≤ Real.exp (θ * R) := by
    rw [hq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hθ hR])
  have hpq : p * q ≤ (1 + T + Real.exp (θ * R)) / 2 := by nlinarith [sq_nonneg (p - q)]
  rw [e1]
  have hec : 0 ≤ Real.exp cZ := (Real.exp_pos _).le
  calc Real.exp cZ * (p * q) ≤ Real.exp cZ * ((1 + T + Real.exp (θ * R)) / 2) :=
        mul_le_mul_of_nonneg_left hpq hec
    _ = _ := by ring

/-- The final numeric step of the charge moment. -/
lemma r6_moment_numeric {cZ CI : ℝ} (n : ℕ) (hcZ1 : cZ ≤ 1 / 2) :
    Real.exp cZ / 2 * (1 + (2 * (n : ℝ) + 2) ^ CI + 2) ≤ (2 * (n : ℝ) + 2) ^ (max CI 0 + 3) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith
  have hX0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CI := Real.rpow_nonneg (by linarith) _
  have hY := Real.one_le_rpow hY1 (le_max_right CI 0)
  have hXY := Real.rpow_le_rpow_of_exponent_le hY1 (le_max_left CI 0)
  have h8 : (8 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
  have hec : Real.exp cZ ≤ 3 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp cZ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have hec0 : 0 ≤ Real.exp cZ := (Real.exp_pos _).le
  rw [Real.rpow_add (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hec) (by linarith : (0 : ℝ) ≤ 3 + (2 * (n : ℝ) + 2) ^ CI),
    mul_nonneg (by linarith : (0 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ max CI 0) (sub_nonneg.2 h8)]

/-- `(B₁ + B₂x)² ≤ 2(B₁ + B₂y)² + 2B₂²|x − y|` for `x, y ∈ [0, 1]`. -/
lemma r6_sq_bound {B₁ B₂ x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (B₁ + B₂ * x) ^ 2 ≤ 2 * (B₁ + B₂ * y) ^ 2 + 2 * B₂ ^ 2 * |x - y| := by
  have hxy : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hsq : (x - y) ^ 2 ≤ |x - y| := by
    have := abs_nonneg (x - y); rw [← sq_abs]; nlinarith
  have h2 : B₂ ^ 2 * (x - y) ^ 2 ≤ B₂ ^ 2 * |x - y| := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  nlinarith [sq_nonneg (B₁ + B₂ * y - B₂ * (x - y))]

/-- The log bookkeeping of the scalar `K₀ = Kext · labF(lab₀)` (`chain.md:113`). -/
lemma r6_hz {h c z LK LT a3 b3 LU LC E LN Lp lc ER KR Z6 : ℝ} (hT : h * LK + c * z ≤ LT)
    (hLo : -a3 + LU + LC + -E - LN ≤ LK) (hh0 : 0 ≤ h) (ha3 : a3 ≤ b3) (hU : -ER ≤ LU)
    (hC : -LC ≤ lc) (hN : LN ≤ Lp) (hZ : Z6 = 1 + LT + KR) (hKR : KR = h * ER) :
    c * z ≤ Z6 - 1 + h * b3 + h * E + h * lc + h * Lp := by
  have hLK : -(b3 + ER + lc + E + Lp) ≤ LK := by linarith
  have := mul_le_mul_of_nonneg_left hLK hh0
  rw [hZ, hKR]
  nlinarith

/-- The final combination of the two estimates into `C₆ (Z₆ + b_* + log⁺ N)`. -/
lemma r6_combine {S z B₂ CL bS c h lc Cb L Z6 α g3 : ℝ}
    (hS : S ≤ 2 * z + 2 * B₂ ^ 2 * (CL * bS))
    (hz : c * z ≤ Z6 - 1 + h * (bS * g3) + h * (Cb * bS) + h * lc + h * L) (hαc : α * c = 2)
    (hα0 : 0 < α) (hh0 : 0 < h) (hlc0 : 0 ≤ lc) (hg : 0 ≤ g3 + Cb) (hCL : 0 ≤ CL) (hbS : 0 ≤ bS)
    (hL : 0 ≤ L) (hZ6 : 1 ≤ Z6) :
    S ≤ (α * (1 + h * lc) + α * h * (g3 + Cb) + α * h + 2 * B₂ ^ 2 * CL) * (Z6 + bS + L) := by
  have h2z : 2 * z ≤ α * (Z6 - 1 + h * (bS * g3) + h * (Cb * bS) + h * lc + h * L) := by
    have := mul_le_mul_of_nonneg_left hz hα0.le
    have e : α * (c * z) = 2 * z := by rw [← mul_assoc, hαc]
    linarith
  have hA1 : 0 ≤ α * h * lc := mul_nonneg (mul_nonneg hα0.le hh0.le) hlc0
  have hA2 : 0 ≤ α * h * (g3 + Cb) := mul_nonneg (mul_nonneg hα0.le hh0.le) hg
  have hA3 : 0 ≤ α * h := mul_nonneg hα0.le hh0.le
  have hA4 : 0 ≤ 2 * B₂ ^ 2 * CL := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCL
  have p1 : α * h * lc ≤ α * h * lc * Z6 := le_mul_of_one_le_right hA1 hZ6
  have p2 : 0 ≤ (α * h * (g3 + Cb) + α * h + 2 * B₂ ^ 2 * CL) * Z6 :=
    mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (α * (1 + h * lc) + α * h) * bS := mul_nonneg (by nlinarith) hbS
  have p4 : 0 ≤ (α * (1 + h * lc) + α * h * (g3 + Cb) + 2 * B₂ ^ 2 * CL) * L :=
    mul_nonneg (by nlinarith) hL
  have p5 : 0 ≤ α * h * (g3 + Cb) * L := mul_nonneg hA2 hL
  nlinarith

end r6

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 15 (`proof/chain.md:110–115`): neutral mean-score bound. -/
theorem r6_mean_score_proof {mQ : ℕ} (Qd : Quadrature d mQ) (H_ret : RetainBasicStmt d)
    (H_aux : AuxGraphIdStmt d) (H_lip : OccLipCovsumStmt d) (H_I6R : SCInterp.I6RStmt d Qd)
    (H_fwc : SCSparse.FwCondStmt d) : R6MeanScoreStmt d := by
  intro a ha
  obtain ⟨Cb, hCb, hAux⟩ := H_aux a ha
  obtain ⟨CH, -, hAux'⟩ := hAux a ha le_rfl
  obtain ⟨CL, hCL, hLip⟩ := H_lip
  obtain ⟨h, c, c₀, hh, hc, hc₀, hI⟩ := H_I6R
  obtain ⟨rb, hrb⟩ := hI 0 le_rfl
  obtain ⟨bexp, hbexp⟩ := hrb rb le_rfl
  obtain ⟨CI, hCI⟩ := hbexp bexp le_rfl
  obtain ⟨Ccyc, hcyc⟩ := bareCycle_unif_proof hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hp0 : 0 < p0 d ∧ p0 d < 1 := by
    unfold p0
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hcs : 0 < cstar d := by
    unfold cstar
    have h4 : (1 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
    have : ((d : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4
    exact inv_pos.2 (by linarith)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max Ccyc 0 + 1 + ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) :=
    ⟨_, rfl⟩
  have hM0 : 0 < M := by
    have h1 := le_max_right Ccyc 0
    have h2 : (0 : ℝ) ≤ ((rb + 1 : ℕ) : ℝ) * (d : ℝ) ^ (rb + 1) := by positivity
    rw [hMdef]; linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 / (2 * M) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = h * ((bexp : ℝ) * Real.log 2) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef]; exact mul_nonneg hh0.le (mul_nonneg (Nat.cast_nonneg _) hl2.le)
  obtain ⟨cZ, hcZdef⟩ : ∃ cZ : ℝ, cZ = min (1 / 2) (θ / (2 * (κ + 1))) := ⟨_, rfl⟩
  have hcZ0 : 0 < cZ := by rw [hcZdef]; exact lt_min (by norm_num) (div_pos hθ0 (by linarith))
  have hcZ1 : cZ ≤ 1 / 2 := by rw [hcZdef]; exact min_le_left _ _
  have hcZθ : 2 * cZ * κ ≤ θ := by
    have h1 : cZ ≤ θ / (2 * (κ + 1)) := by rw [hcZdef]; exact min_le_right _ _
    have h2 : cZ * (2 * (κ + 1)) ≤ θ := (le_div_iff₀ (by linarith)).1 h1
    nlinarith
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 1 / ((d : ℝ) - 1) / SCScores.labB d (p0 d) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ,
      B = SCScores.labActD d (p0 d) / (lamc d * (1 - p0 d) / SCScores.labB d (p0 d)) := ⟨_, rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ x : ℝ, x = |Real.log (cstar d)| := ⟨_, rfl⟩
  have hlc0 : 0 ≤ lc := by rw [hlc]; exact abs_nonneg _
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = 2 / c := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαc : α * c = 2 := by rw [hα]; field_simp
  have hA1 : 0 ≤ α * (1 + h * lc) := mul_nonneg hα0.le (by nlinarith)
  have hA2 : 0 ≤ α * h * (Real.log 3 + Cb) := mul_nonneg (mul_nonneg hα0.le hh0.le) (by linarith)
  have hA3 : 0 ≤ α * h := mul_nonneg hα0.le hh0.le
  have hA4 : 0 ≤ 2 * B₂ ^ 2 * CL := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCL
  refine ⟨cZ, max CI 0 + 3,
    α * (1 + h * lc) + α * h * (Real.log 3 + Cb) + α * h + 2 * B₂ ^ 2 * CL, hcZ0,
    by linarith, ?_⟩
  intro V _ _ P Dp n hn hD t
  classical
  have hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hD
  have hDp0 : ∀ v, 0 ≤ Dp v := fun v => (hDp v).1
  have hR0 : ∀ w : Word d t, 0 ≤ P.dampCharge Dp rb t w := fun w =>
    sdl_cumSum_nonneg P.liveP _ (P.sdl_charge_nonneg Dp hDp0 rb) t w
  have hrl : ∀ (w : Word d t) (ρ : Fin t → Fin mQ),
      SCInterp.rootLabR P Qd w ρ 0 0 = fun _ => p0 d := by
    intro w ρ; funext i; simp [SCInterp.rootLabR]
  have hcube0 : ∀ (w : Word d t) (U : Finset V),
      SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) U ∈
        SCScores.cube (SCForest.exX P (SCGreen.barePath P w)) := fun w U =>
    SCInterp.pinGlue_mem_cube _ _ _ _ fun _ _ => ⟨hp0.1.le, hp0.2.le⟩
  have hterm_nn : ∀ (w : Word d t) (lab : V → ℝ),
      lab ∈ SCScores.cube (SCForest.exX P (SCGreen.barePath P w)) →
      0 ≤ (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) lab) ^ h *
        Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w) lab) := fun w lab hlab =>
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (SCInterp.I6R.Kext_nonneg hd P hDp rb bexp w)
      (SCInterp.I6R.labF_pos hd P _ hlab).le) _) (Real.exp_pos _).le
  obtain ⟨Sw, hSw⟩ : ∃ f : Word d t → ℝ, ∀ w, f w =
      ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).powerset,
        (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
            (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) U)) ^ h *
          Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
            (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) U)) := ⟨_, fun _ => rfl⟩
  have hS_nn : ∀ w, 0 ≤ Sw w := fun w => by
    rw [hSw w]; exact sum_nonneg fun U _ => hterm_nn w _ (hcube0 w U)
  have hI6 := hCI V P Dp n hn hD t (SCInterp.ordRoots P)
    (SCInterp.yselOK_ordRoots P Dp hDp0 rb le_rfl t) 0 0 (by linarith) (by linarith)
    (by rw [abs_zero]; exact hc₀.le)
  obtain ⟨Tw, hTw⟩ : ∃ f : Word d t → ℝ, ∀ w, f w = if P.live w then Sw w else 0 :=
    ⟨_, fun _ => rfl⟩
  have hTw_nn : ∀ w, 0 ≤ Tw w := fun w => by
    rw [hTw w]
    split_ifs
    · exact hS_nn w
    · exact le_rfl
  have hTw_sum : ∑ w : Word d t, mass d t * Tw w ≤ (2 * (n : ℝ) + 2) ^ CI := by
    refine le_trans (le_of_eq ?_) hI6
    unfold SCInterp.augLiveAt
    refine sum_congr rfl fun w _ => ?_
    rw [hTw w]
    split_ifs with hw
    · rw [hSw w]
      congr 1
      simp only [hrl w]
      rw [← sum_mul, AH.postW_sum Qd hd w, one_mul]
    · simp
  obtain ⟨Z6, hZ6⟩ : ∃ f : Word d t → ℝ, ∀ w,
      f w = 1 + Real.log (1 + Tw w) + κ * P.dampCharge Dp rb t w := ⟨_, fun _ => rfl⟩
  have hZ6_1 : ∀ w, 1 ≤ Z6 w := fun w => by
    rw [hZ6 w]
    have h1 : 0 ≤ Real.log (1 + Tw w) := Real.log_nonneg (by linarith [hTw_nn w])
    have h2 : 0 ≤ κ * P.dampCharge Dp rb t w := mul_nonneg hκ0 (hR0 w)
    linarith
  refine ⟨Z6, ⟨hZ6_1, ?_⟩, ?_⟩
  · -- the exponential moment of `Z6`
    have hcyc' : UnifRem P.bareLiveP P.bareCycleCharge (max Ccyc 0) :=
      fun k t w => le_trans (hcyc V P k t w) (le_max_left _ _)
    have hexp : ∑ w : Word d t, mass d t * Real.exp (θ * P.dampCharge Dp rb t w) ≤ 2 := by
      have := P.sdl_expmom hd hcyc' hn hD rb (M := M) (le_of_eq hMdef.symm) hM0 t
      rw [hθdef]; exact this
    have hmass := CritTree.sum_mass hd t
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    have hpt : ∀ w : Word d t, mass d t * Real.exp (cZ * Z6 w) ≤
        Real.exp cZ / 2 * (mass d t + mass d t * Tw w +
          mass d t * Real.exp (θ * P.dampCharge Dp rb t w)) := by
      intro w
      rw [hZ6 w]
      have := mul_le_mul_of_nonneg_left
        (r6_exp_split hcZ1 (hR0 w) (hTw_nn w) hcZθ) hm
      calc _ ≤ _ := this
        _ = _ := by ring
    calc ∑ w : Word d t, mass d t * Real.exp (cZ * Z6 w)
        ≤ ∑ w : Word d t, Real.exp cZ / 2 * (mass d t + mass d t * Tw w +
            mass d t * Real.exp (θ * P.dampCharge Dp rb t w)) := sum_le_sum fun w _ => hpt w
      _ = Real.exp cZ / 2 * (∑ w : Word d t, mass d t + ∑ w : Word d t, mass d t * Tw w +
            ∑ w : Word d t, mass d t * Real.exp (θ * P.dampCharge Dp rb t w)) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      _ ≤ Real.exp cZ / 2 * (1 + (2 * (n : ℝ) + 2) ^ CI + 2) := by
          rw [hmass]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hTw_sum) hexp)
            (by positivity)
      _ ≤ (2 * (n : ℝ) + 2) ^ (max CI 0 + 3) := r6_moment_numeric n hcZ1
  · -- the pointwise bound
    intro w hw par L m hpar
    dsimp only
    intro u hu
    have hbl : P.bareLiveP t w := P.sdl_bareLive_of_live w hw
    obtain ⟨hYo, hYX, -, hFar, hlab⟩ := H_ret V P w par m L a u
    have hnn := (hlab ha hu).2
    obtain ⟨hN, -, -, hlow, -, -⟩ := hAux' V P w hbl par L m hpar u hu
    have huY : ∀ i ∈ retainRoots P w par m, u i = p0 d := hu.1
    have hucube : u ∈ SCScores.cube (SCForest.exX P (SCGreen.barePath P w)) := by
      intro i hi
      by_cases hiY : i ∈ retainRoots P w par m
      · rw [huY i hiY]; exact ⟨hp0.1.le, hp0.2.le⟩
      · have := hu.2 i (mem_sdiff.2 ⟨hi, hiY⟩); exact ⟨this.1, by linarith⟩
    have hu01 : ∀ i ∈ retainRoots P w par m, 0 ≤ u i ∧ u i < 1 := fun i hi => by
      rw [huY i hi]; exact ⟨hp0.1.le, hp0.2⟩
    have hpos : ∀ i ∈ retainRoots P w par m,
        0 < SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u i := by
      intro i hi
      unfold SCArms.extAct SCArms.rootAct
      rw [if_pos (hYX hi), huY i hi]
      have : 0 ≤ p0 d / ((d : ℝ) - 1) := div_nonneg hp0.1.le (by linarith)
      exact div_pos (mul_pos (lamc_pos hd) (by linarith [hp0.2])) (by linarith)
    have hl0Y : ∀ i ∈ retainRoots P w par m,
        SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅ i = p0 d := fun i hi => by
      simp only [SCInterp.pinGlue, if_pos (hYo hi)]
    have hl0X : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w),
        0 ≤ SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅ i ∧
          SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅ i ≤ p0 d := by
      intro i _
      unfold SCInterp.pinGlue
      split_ifs with h1 h2
      · exact ⟨hp0.1.le, le_rfl⟩
      · exact absurd h2 (Finset.notMem_empty i)
      · exact ⟨le_rfl, hp0.1.le⟩
    have hl0cube := hcube0 w ∅
    -- the scores on `Y` are affine in the occupancies
    have hscoreU := fun i (hi : i ∈ retainRoots P w par m) =>
      r6_mean_score_occ hd H_fwc P (SCGreen.barePath P w) u (retainRoots P w par m)
        (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) par L)
        hYX hnn hpos hu01 hFar hi
    have hscore0 := fun i (hi : i ∈ retainRoots P w par m) =>
      r6_maZ_occ hd P (SCGreen.barePath P w) hl0cube (hYX hi) (by rw [hl0Y i hi]; exact hp0.2)
    have hbU : ∀ v, 0 ≤ SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u v ∧
        SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u v ≤ lamc d :=
      SCClkHard.L.labAct_nonneg_le hd hucube
    have hb0 : ∀ v, 0 ≤ SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) v ∧
        SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) v ≤ lamc d :=
      SCClkHard.L.labAct_nonneg_le hd hl0cube
    have hkb : ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
        bStar P w par m := by
      have h1 : SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m ⊆
          (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
            (SCInterp.ordRoots P w \ retainRoots P w par m) := by
        intro v hv
        rw [mem_sdiff] at hv
        by_cases hvo : v ∈ SCInterp.ordRoots P w
        · exact mem_union_right _ (mem_sdiff.2 ⟨hvo, hv.2⟩)
        · exact mem_union_left _ (mem_sdiff.2 ⟨hv.1, hvo⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
          SCInterp.nExc P w := Nat.le_add_left _ _
      have h4 := h2.trans (Nat.add_le_add_right h3 _)
      have h4' : ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
          (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) := by
        exact_mod_cast h4
      unfold bStar
      linarith only [h4']
    have hlip : ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
        |SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u)
            (SCClkRows.extV P (SCGreen.barePath P w)) i -
          SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
            (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅))
            (SCClkRows.extV P (SCGreen.barePath P w)) i| ≤ CL * bStar P w par m := by
      refine le_trans (hLip V P w hbl (SCClkRows.extV P (SCGreen.barePath P w)) _ _ subset_rfl
        hb0 hbU (fun v hv => by simp only [SCArms.extAct, if_neg hv])) ?_
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hkb) hCL
      refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
      rw [mem_filter] at hv
      refine mem_sdiff.2 ⟨hv.1, fun hvY => hv.2 ?_⟩
      unfold SCArms.extAct
      rw [if_pos hv.1, if_pos hv.1, hl0Y v hvY, huY v hvY]
    have hzsum : ∑ i ∈ retainRoots P w par m,
        SCScores.maZ (SCForest.exX P (SCGreen.barePath P w))
          (SCScores.labCoef P (SCGreen.barePath P w))
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) i ^ 2 ≤
        SCScores.hcZsq P (SCGreen.barePath P w)
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) := by
      unfold SCScores.hcZsq SCScores.maZsq
      exact sum_le_sum_of_subset_of_nonneg hYX fun _ _ _ => sq_nonneg _
    have hδsum : ∑ i ∈ retainRoots P w par m,
        |SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u)
            (SCClkRows.extV P (SCGreen.barePath P w)) i -
          SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
            (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅))
            (SCClkRows.extV P (SCGreen.barePath P w)) i| ≤ CL * bStar P w par m :=
      le_trans (sum_le_sum_of_subset_of_nonneg hYX fun _ _ _ => abs_nonneg _) hlip
    -- Step B: `(I6)` bounds `‖z(lab₀)‖²` by `Z6`, `b_*` and `log⁺ N`
    have hL5 := r6_labF_compare hd P (SCGreen.barePath P w) hYX hucube hl0X
      (fun i hi => by rw [hl0Y i hi, huY i hi])
    have hUb := (P.dampU_bounds Dp hDp rb bexp w hw).1
    have hUpos : 0 < P.dampU Dp rb bexp t w :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hUb
    have hlogU : -((bexp : ℝ) * P.dampCharge Dp rb t w * Real.log 2) ≤
        Real.log (P.dampU Dp rb bexp t w) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hUb
      rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at this
      linarith only [this]
    have hZext : CritFPTAS.Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) =
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) := by
      rw [SCClock.Zw_const]
      exact (r6_Z_GS P (T := SCClkRows.extV P (SCGreen.barePath P w)) sdiff_subset _).symm
    have hZS : 0 < CritFPTAS.Z P.G (lamc d) P.S := Z_pos (lamc_pos hd).le _
    have hZS' := hZS.ne'
    have hcs' := hcs.ne'
    have hKu : SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) u =
        P.dampU Dp rb bexp t w * cstar d * ((qd d)⁻¹ ^ t * Ze P (SCGreen.barePath P w) u /
          (cstar d * CritFPTAS.Z P.G (lamc d) P.S)) := by
      unfold SCInterp.Kext Ze
      rw [hZext]
      field_simp
    have hKext0 := SCInterp.I6R.Kext_nonneg hd P hDp rb bexp w
    obtain ⟨N, hNdef⟩ : ∃ x, x = auxN (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) d u (retainRoots P w par m)
        (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) par L) (ownerIdxNat P w) t := ⟨_, rfl⟩
    rw [← hNdef] at hN hlow ⊢
    obtain ⟨bS, hbSdef⟩ : ∃ x, x = bStar P w par m := ⟨_, rfl⟩
    rw [← hbSdef] at hlow hkb hδsum ⊢
    have hbS0 : 0 ≤ bS := by rw [hbSdef]; unfold bStar; positivity
    obtain ⟨k, hkdef⟩ : ∃ x, x = (SCForest.exX P (SCGreen.barePath P w) \
        retainRoots P w par m).card := ⟨_, rfl⟩
    rw [← hkdef] at hkb hL5
    have h3k : (0 : ℝ) < (1 / 3) ^ k := pow_pos (by norm_num) _
    have hLo_pos : 0 < (1 / 3 : ℝ) ^ k * P.dampU Dp rb bexp t w * cstar d *
        (Real.exp (-(Cb * bS)) / N) :=
      mul_pos (mul_pos (mul_pos h3k hUpos) hcs) (div_pos (Real.exp_pos _) hN)
    have h1 : P.dampU Dp rb bexp t w * cstar d * (Real.exp (-(Cb * bS)) / N) ≤
        SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) u := by
      rw [hKu]; exact mul_le_mul_of_nonneg_left hlow (mul_nonneg hUpos.le hcs.le)
    have hK0low : (1 / 3 : ℝ) ^ k * P.dampU Dp rb bexp t w * cstar d *
        (Real.exp (-(Cb * bS)) / N) ≤
        SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) := by
      calc _ = (1 / 3 : ℝ) ^ k * (P.dampU Dp rb bexp t w * cstar d *
            (Real.exp (-(Cb * bS)) / N)) := by ring
        _ ≤ (1 / 3 : ℝ) ^ k *
            (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) u) :=
          mul_le_mul_of_nonneg_left h1 h3k.le
        _ = SCInterp.Kext P Dp rb bexp w *
            ((1 / 3 : ℝ) ^ k * SCScores.labF P (SCGreen.barePath P w) u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL5 hKext0
    have hK0pos := lt_of_lt_of_le hLo_pos hK0low
    have hlogLo := Real.log_le_log hLo_pos hK0low
    rw [Real.log_mul (mul_pos (mul_pos h3k hUpos) hcs).ne' (div_pos (Real.exp_pos _) hN).ne',
      Real.log_mul (mul_pos h3k hUpos).ne' hcs.ne', Real.log_mul h3k.ne' hUpos.ne',
      Real.log_div (Real.exp_pos _).ne' hN.ne', Real.log_exp, Real.log_pow, one_div,
      Real.log_inv] at hlogLo
    have hT0 : (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅)) ^ h *
        Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅)) ≤ Tw w := by
      rw [hTw w, if_pos hw, hSw w]
      exact single_le_sum (fun U _ => hterm_nn w _ (hcube0 w U)) (empty_mem_powerset _)
    have hT0pos := mul_pos (Real.rpow_pos_of_pos hK0pos h) (Real.exp_pos
      (c * SCScores.hcZsq P (SCGreen.barePath P w)
        (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅)))
    have hlogT := Real.log_le_log hT0pos
      (le_trans hT0 (by linarith only [hTw_nn w] : Tw w ≤ 1 + Tw w))
    rw [Real.log_mul (Real.rpow_pos_of_pos hK0pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hK0pos, Real.log_exp] at hlogT
    have hz := r6_hz hlogT (by linarith only [hlogLo] :
        -((k : ℝ) * Real.log 3) + Real.log (P.dampU Dp rb bexp t w) + Real.log (cstar d) +
          -(Cb * bS) - Real.log N ≤
        Real.log (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
          (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅)))
      hh0.le (mul_le_mul_of_nonneg_right hkb hl3) hlogU (by rw [hlc]; exact neg_le_abs _ : -Real.log (cstar d) ≤ lc)
      (le_max_right 0 (Real.log N)) (hZ6 w)
      (by rw [hκdef]; ring : κ * P.dampCharge Dp rb t w =
        h * ((bexp : ℝ) * P.dampCharge Dp rb t w * Real.log 2))
    -- Step A and the final combination
    refine r6_combine ?_ hz hαc hα0 hh0 hlc0 (by linarith only [hl3, hCb]) hCL hbS0
      (le_max_left _ _) (hZ6_1 w)
    calc _ ≤ ∑ i ∈ retainRoots P w par m,
          (2 * SCScores.maZ (SCForest.exX P (SCGreen.barePath P w))
            (SCScores.labCoef P (SCGreen.barePath P w))
            (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) i ^ 2 +
          2 * B₂ ^ 2 *
            |SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u)
                (SCClkRows.extV P (SCGreen.barePath P w)) i -
              SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
                (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅))
                (SCClkRows.extV P (SCGreen.barePath P w)) i|) := by
          refine sum_le_sum fun i hi => ?_
          have hm1 := r6_hcOcc_mem P.GS (fun v => (hbU v).1)
            (SCClkRows.extV P (SCGreen.barePath P w)) i
          have hm2 := r6_hcOcc_mem P.GS (fun v => (hb0 v).1)
            (SCClkRows.extV P (SCGreen.barePath P w)) i
          rw [hscoreU i hi, hscore0 i hi, huY i hi, hl0Y i hi, ← hB₁, ← hB₂]
          exact r6_sq_bound hm1.1 hm1.2 hm2.1 hm2.2
      _ = 2 * ∑ i ∈ retainRoots P w par m,
            SCScores.maZ (SCForest.exX P (SCGreen.barePath P w))
              (SCScores.labCoef P (SCGreen.barePath P w))
              (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅) i ^ 2 +
          2 * B₂ ^ 2 * ∑ i ∈ retainRoots P w par m,
            |SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u)
                (SCClkRows.extV P (SCGreen.barePath P w)) i -
              SCClock.hcOcc P.GS (SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w))
                (SCInterp.pinGlue (SCInterp.ordRoots P w) (fun _ => p0 d) ∅))
                (SCClkRows.extV P (SCGreen.barePath P w)) i| := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hzsum (by norm_num))
          (mul_le_mul_of_nonneg_left hδsum (mul_nonneg (by norm_num) (sq_nonneg B₂)))

end N
end SCChain
end CritFPTAS
