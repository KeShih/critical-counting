import CritFPTAS.SCInterpBasic
import CritFPTAS.SCForestCharge
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_pin_J

/-!
# SC-INTERP node `[I7]` (`i7_glue`): Hessian comparison with score-weighted error budget

Proves `CritFPTAS.SCInterp.N.i7_glue_proof : I7Stmt d` (`interpolation.md:149–155`) from
`SCSparse.SparseCoreStmt d` and `P3Stmt d`, matching `SCInterpNodes.lean:105` verbatim.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-- Bridge `SCInterp.condOcc` to `SCObs.condOcc` at nonnegative activities (`SCInterpBridge.lean:24`). -/
private lemma condOcc_eq_obs_local {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (S I : Finset V) (i : V) :
    condOcc H b S (I ∩ S) i = SCObs.condOcc H b S i I := by
  have hZ : SCClock.Zw H b univ ≠ 0 := (SCClock.Zw_pos hb univ).ne'
  unfold condOcc SCObs.condOcc SCClock.hcE
  rw [div_div_div_cancel_right₀ hZ]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ∩ S = I ∩ S <;> simp [h]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ∩ S = I ∩ S <;> simp [h]

/-- `ellC d u b ≠ 0` for real `u ∈ [0, 1)` (`SCSparseDefs.lean:94`). -/
private lemma ellC_ofReal_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1)
    (b : Bool) : SCSparse.ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold SCSparse.ellC SCSparse.xSpin
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by positivity
    have hcast : (1 : ℂ) + (u : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
        ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  · simp only [↓reduceIte]
    have hpos : (0 : ℝ) < 1 - u := by linarith
    have hcast : (1 : ℂ) + (u : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- Affine score formula `gradLog Fw i (cl u) = α_i + κ_i · hcOcc J i` (`interpolation.md:154`). -/
private lemma gradLog_Fw_cl_u {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d)
    (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hu : ∀ j ∈ Y', 0 ≤ u j ∧ u j < 1) {i : V} (hi : i ∈ Y') :
    SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) =
      (((1 / (((d : ℝ) - 1) + u i)) +
        (-(1 / (1 - u i)) - 1 / (((d : ℝ) - 1) + u i)) *
          SCClock.hcOcc H (SCArms.extAct d X u)
            (SCArms.jSet H (SCArms.extAct d X u) D ω) i : ℝ) : ℂ) := by
  set act := SCArms.extAct d X u
  set J := SCArms.jSet H act D ω
  set α : ℝ := 1 / (((d : ℝ) - 1) + u i)
  set κ : ℝ := -(1 / (1 - u i)) - 1 / (((d : ℝ) - 1) + u i)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hi0 : 0 ≤ u i := (hu i hi).1
  have hi1 : u i < 1 := (hu i hi).2
  have h1u : (0 : ℝ) < 1 - u i := by linarith
  have hdu : (0 : ℝ) < ((d : ℝ) - 1) + u i := by linarith
  have hZpos : 0 < SCClock.Zw H act J := SCClock.Zw_pos hact J
  have hZne : SCClock.Zw H act J ≠ 0 := hZpos.ne'
  have hZneC : ((SCClock.Zw H act J : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZne
  have hfNum_u : SCSparse.fNum H X d u Y' D ω (SCSparse.cl u) =
      ((SCClock.Zw H act J : ℝ) : ℂ) := by
    unfold SCSparse.fNum SCSparse.cl SCClock.Zw
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    have hprod : ∏ j ∈ Y', SCSparse.ellC d (u j : ℂ) (decide (j ∈ I)) /
        SCSparse.ellC d (u j : ℂ) (decide (j ∈ I)) = 1 :=
      Finset.prod_eq_one fun j hj =>
        div_self (ellC_ofReal_ne_zero hd (hu j hj).1 (hu j hj).2 _)
    rw [hprod, mul_one]
  have hfNum_upd : ∀ z : ℂ,
      SCSparse.fNum H X d u Y' D ω (Function.update (SCSparse.cl u) i z) =
        ∑ I ∈ indepSets H J, ((∏ v ∈ I, act v : ℝ) : ℂ) *
          (SCSparse.ellC d z (decide (i ∈ I)) /
            SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) := by
    intro z
    unfold SCSparse.fNum
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    rw [Finset.prod_eq_single i]
    · simp only [Function.update_self]
    · intro j hj hji
      simp only [Function.update_of_ne hji, SCSparse.cl]
      exact div_self (ellC_ofReal_ne_zero hd (hu j hj).1 (hu j hj).2 _)
    · intro hni
      exact absurd hi hni
  have hdiff : ∀ I : Finset V,
      (SCSparse.ellC d 1 (decide (i ∈ I)) - SCSparse.ellC d 0 (decide (i ∈ I))) /
          SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) =
        ((α + κ * SCClock.occ i I : ℝ) : ℂ) := by
    intro I
    unfold SCSparse.ellC SCSparse.xSpin SCClock.occ
    by_cases hiI : i ∈ I
    · simp only [hiI, decide_true, ↓reduceIte]
      have hnum : (1 : ℂ) + 1 * ((-1 : ℝ) : ℂ) - (1 + 0 * ((-1 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) := by
        push_cast; ring
      have hden : (1 : ℂ) + (u i : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u i : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, hden, ← Complex.ofReal_div]
      congr 1
      dsimp only [α, κ]
      ring
    · simp only [hiI, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnum : (1 : ℂ) + 1 * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) -
          (1 + 0 * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ)) = ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) := by
        push_cast; ring
      have hden : (1 : ℂ) + (u i : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
          ((1 + u i * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, hden, ← Complex.ofReal_div]
      congr 1
      dsimp only [α, κ]
      have hne1 : (d : ℝ) - 1 ≠ 0 := hd1.ne'
      have hne2 : ((d : ℝ) - 1) + u i ≠ 0 := hdu.ne'
      field_simp
      ring
  have hFw_u : SCSparse.Fw H X d u Y' D ω (SCSparse.cl u) = 1 := by
    unfold SCSparse.Fw
    rw [hfNum_u, div_self hZneC]
  have hdPart_eq : SCSparse.dPart (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) =
      ((∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) : ℝ) : ℂ) /
        ((SCClock.Zw H act J : ℝ) : ℂ) := by
    unfold SCSparse.dPart SCSparse.Fw
    rw [hfNum_u, hfNum_upd 1, hfNum_upd 0, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    calc ((∏ v ∈ I, act v : ℝ) : ℂ) *
            (SCSparse.ellC d 1 (decide (i ∈ I)) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) -
          ((∏ v ∈ I, act v : ℝ) : ℂ) *
            (SCSparse.ellC d 0 (decide (i ∈ I)) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)))
        = ((∏ v ∈ I, act v : ℝ) : ℂ) *
            ((SCSparse.ellC d 1 (decide (i ∈ I)) - SCSparse.ellC d 0 (decide (i ∈ I))) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) := by ring
      _ = ((∏ v ∈ I, act v : ℝ) : ℂ) * ((α + κ * SCClock.occ i I : ℝ) : ℂ) := by rw [hdiff I]
      _ = (((∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  unfold SCSparse.gradLog
  rw [hFw_u, div_one, hdPart_eq, ← Complex.ofReal_div]
  congr 1
  have hsum : ∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) =
      α * SCClock.Zw H act J +
        κ * ∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * SCClock.occ i I := by
    unfold SCClock.Zw
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hsum, add_div, mul_div_cancel_right₀ _ hZne, mul_div_assoc]
  rfl

/-- `hcOcc` on `jSet H act ∅ ∅` equals unconditional occupancy `hcE H act univ (occ i)` (`SCArmsDefs.lean:180`). -/
private lemma hcOcc_jSet_empty {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (act : V → ℝ) (i : V) :
    SCClock.hcOcc H act (SCArms.jSet H act ∅ ∅) i = SCClock.hcE H act univ (SCClock.occ i) := by
  set J₀ := SCArms.jSet H act ∅ ∅
  have hsum : ∀ f : Finset V → ℝ,
      ∑ I ∈ indepSets H J₀, (∏ v ∈ I, act v) * f I =
        ∑ I ∈ indepSets H univ, (∏ v ∈ I, act v) * f I := by
    intro f
    refine Finset.sum_subset ?_ ?_
    · intro I hI
      exact SCClock.mem_indepSets.2 ⟨subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    · intro I hI hIn
      have hInd := (SCClock.mem_indepSets.1 hI).2
      have hnsub : ¬ I ⊆ J₀ := fun hsub => hIn (SCClock.mem_indepSets.2 ⟨hsub, hInd⟩)
      rw [Finset.not_subset] at hnsub
      obtain ⟨v, hvI, hvJ⟩ := hnsub
      have hv0 : act v = 0 := by
        by_contra hne
        exact hvJ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.notMem_empty _, hne,
            fun _ hz => (Finset.notMem_empty _ hz).elim⟩)
      rw [Finset.prod_eq_zero hvI hv0, zero_mul]
  have hZ : SCClock.Zw H act J₀ = SCClock.Zw H act univ := by
    unfold SCClock.Zw
    have := hsum (fun _ => 1)
    simpa only [mul_one] using this
  unfold SCClock.hcOcc SCClock.hcE
  rw [hsum (SCClock.occ i), hZ]

/-- Linearity of `hcE` on `K * ((f + g) / 2)` (`SCClockHC.lean:39`). -/
private lemma hcE_mul_avg {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (K : ℝ) (f g : Finset V → ℝ) :
    SCClock.hcE H b T (fun I => K * ((f I + g I) / 2)) =
      K * ((SCClock.hcE H b T f + SCClock.hcE H b T g) / 2) := by
  unfold SCClock.hcE
  have hnum : ∑ I ∈ indepSets H T, (∏ v ∈ I, b v) * (K * ((f I + g I) / 2)) =
      K * (((∑ I ∈ indepSets H T, (∏ v ∈ I, b v) * f I) +
        ∑ I ∈ indepSets H T, (∏ v ∈ I, b v) * g I) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hnum]
  ring

/-- Admissible labels satisfy the activity hypotheses of `P3Stmt` with `lm = λ_c a / 2` (`SCInterpDefs.lean:273`). -/
private lemma extAct_p3_hyp {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {X Y' : Finset V} {u : V → ℝ} (hu : SCArms.LabelsAdm a X Y' Y' u) :
    (∀ v ∈ X, SCArms.extAct d X u v = 0 ∨
      (lamc d * a / 2 ≤ SCArms.extAct d X u v ∧ SCArms.extAct d X u v ≤ lamc d)) ∧
    (∀ v ∉ X, SCArms.extAct d X u v = lamc d) := by
  have hl := lamc_pos hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlow : ∀ x : ℝ, 0 ≤ x → x ≤ 1 - a →
      lamc d * a / 2 ≤ SCArms.rootAct d x ∧ SCArms.rootAct d x ≤ lamc d := by
    intro x h0 h1a
    have h1 : x ≤ 1 := by linarith
    refine ⟨?_, (SCArms.rootAct_mem hd h0 h1).2⟩
    unfold SCArms.rootAct
    have hden_pos : (0 : ℝ) < 1 + x / ((d : ℝ) - 1) := by
      have : 0 ≤ x / ((d : ℝ) - 1) := div_nonneg h0 (by linarith)
      linarith
    have hden_le : 1 + x / ((d : ℝ) - 1) ≤ 2 := by
      have : x / ((d : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    rw [div_le_div_iff₀ two_pos hden_pos]
    have hnum : lamc d * a ≤ lamc d * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    nlinarith [mul_pos hl ha]
  have hroot1 : SCArms.rootAct d 1 = 0 := by
    unfold SCArms.rootAct; simp
  refine ⟨fun v hvX => ?_, fun v hvX => by unfold SCArms.extAct; rw [if_neg hvX]⟩
  unfold SCArms.extAct
  rw [if_pos hvX]
  by_cases hvY : v ∈ Y'
  · exact Or.inr (hlow (u v) (hu.1 v hvY).1 (hu.1 v hvY).2)
  · rcases hu.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, h1a⟩ | h1
    · exact Or.inr (hlow (u v) h0 h1a)
    · rw [h1, hroot1]; exact Or.inl rfl

/-- `S5Shape` is monotone in its budget parameter `A` when `0 ≤ C` (`SCSparseDefs.lean:169`). -/
private lemma s5Shape_mono {V : Type*} [DecidableEq V] {Y' : Finset V} {F : (V → ℂ) → ℂ}
    {u : V → ℂ} {N : V → V → ℝ} {τ C A A' : ℝ}
    (hC : 0 ≤ C) (hA : A ≤ A') (h : SCSparse.S5Shape Y' F u N τ C A) :
    SCSparse.S5Shape Y' F u N τ C A' := by
  intro y hy
  obtain ⟨hexp, hrem⟩ := h y hy
  refine ⟨hexp, fun ρ hρ hρy => ?_⟩
  obtain ⟨h1, h2⟩ := hrem ρ hρ hρy
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) (sq_nonneg ρ)),
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) hρ)⟩

/-- Per-observation exponential moment combination of (S3) and (P3) (`interpolation.md:154`). -/
private lemma i7_moment_step {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X Y' D : Finset V) {d : ℕ} (hd : 2 ≤ d)
    {a cp_core C3_core c_p3 C_p3 c' C₃ Zc Zp : ℝ} (ha : 0 < a)
    (hC3_core : 0 ≤ C3_core) (hC_p3 : 0 ≤ C_p3) (hc' : 0 < c')
    (hc'_core : c' ≤ cp_core / 2) (hc'_p3 : c' ≤ c_p3 / (4 * (1 / a + 1) ^ 2))
    (hC₃_core : C3_core ≤ C₃) (hC₃_p3 : c' + C_p3 ≤ C₃) (hC₃_z : 2 * c' ≤ C₃)
    (hZc : 1 ≤ Zc) (hZp : 1 ≤ Zp)
    (hY' : Y' ⊆ X) (hFar : SCSparse.FarFromD H D Y')
    {u : V → ℝ} (hu : SCArms.LabelsAdm a X Y' Y' u)
    {B_sp : Finset V → ℝ}
    (hB_lb : ∀ ω, Zc + ((X \ Y').card : ℝ) ≤ B_sp ω)
    (hB_mom : SCClock.hcE H (SCArms.extAct d X u) univ
        (fun I => Real.exp (cp_core * B_sp (I ∩ D))) ≤
      Real.exp (C3_core * (Zc + ((X \ Y').card : ℝ))))
    (hP3 : SCClock.hcE H (SCArms.extAct d X u) univ
        (fun I => Real.exp (c_p3 * ∑ i ∈ X,
          (condOcc H (SCArms.extAct d X u) D (I ∩ D) i -
            SCClock.hcE H (SCArms.extAct d X u) univ (SCClock.occ i)) ^ 2)) ≤
      Real.exp (C_p3 * Zp)) :
    SCClock.hcE H (SCArms.extAct d X u) univ
        (fun I => Real.exp (c' * (B_sp (I ∩ D) + Zp +
          ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2))) ≤
      Real.exp (C₃ * (Zc + Zp + ((X \ Y').card : ℝ) +
        ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2)) := by
  set act := SCArms.extAct d X u
  set Ka : ℝ := 1 / a + 1
  have hKa : 0 < Ka := by positivity
  have hact0 : ∀ v, 0 ≤ act v := fun v => (SCArms.extAct_mem hd ha hu v).1
  have huY' : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 := fun i hi =>
    ⟨(hu.1 i hi).1, by linarith [(hu.1 i hi).2]⟩
  set Zsq : ℝ := ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2
  set SP3 : Finset V → ℝ := fun I =>
    ∑ i ∈ X, (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2
  set K0 : ℝ := c' * Zp + 2 * c' * Zsq
  have hpt : ∀ I ∈ indepSets H univ, 0 < ∏ v ∈ I, act v →
      Real.exp (c' * (B_sp (I ∩ D) + Zp +
        ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2)) ≤
        Real.exp K0 * ((Real.exp (cp_core * B_sp (I ∩ D)) + Real.exp (c_p3 * SP3 I)) / 2) := by
    intro I hI hpos
    have hμ_le : ∑ i ∈ Y',
        ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2 ≤
          2 * Ka ^ 2 * SP3 I + 2 * Zsq := by
      have hterm : ∀ i ∈ Y',
          ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2 ≤
            2 * Ka ^ 2 *
              (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 +
            2 * ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2 := by
        intro i hi
        have hμ_eq := gradLog_Fw_cl_u H X hd u Y' D (I ∩ D) hact0 huY' hi
        have hz_eq := gradLog_Fw_cl_u H X hd u Y' ∅ ∅ hact0 huY' hi
        have hiJ : i ∈ SCArms.jSet H act D I := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro hiD; exact (hFar i hi i hiD).1 rfl
          · have hiX : i ∈ X := hY' hi
            have hact_i : act i = SCArms.rootAct d (u i) := by
              dsimp only [act]; unfold SCArms.extAct; rw [if_pos hiX]
            have h1u : (0 : ℝ) < 1 - u i := by linarith [(huY' i hi).2]
            have hden : (0 : ℝ) < 1 + u i / ((d : ℝ) - 1) := by
              have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
                have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                linarith
              have : 0 ≤ u i / ((d : ℝ) - 1) := div_nonneg (huY' i hi).1 hd1.le
              linarith
            have hpos_r : 0 < SCArms.rootAct d (u i) :=
              div_pos (mul_pos (lamc_pos hd) h1u) hden
            rw [hact_i]
            exact hpos_r.ne'
          · intro z hzD _; exact (hFar i hi z hzD).2
        have hocc_cond : SCClock.hcOcc H act (SCArms.jSet H act D (I ∩ D)) i =
            condOcc H act D (I ∩ D) i := by
          rw [SCArms.jSet_inter, ← SCArms.pin_J_proof V H act hact0 D I hI hpos i hiJ,
            condOcc_eq_obs_local H hact0 D I i]
        have hocc_uncond : SCClock.hcOcc H act (SCArms.jSet H act ∅ ∅) i =
            SCClock.hcE H act univ (SCClock.occ i) := hcOcc_jSet_empty H act i
        set κi : ℝ := -(1 / (1 - u i)) - 1 / (((d : ℝ) - 1) + u i)
        have hdiff_eq :
            SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u) -
              SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u) =
            ((κi * (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) : ℝ) : ℂ) := by
          rw [hμ_eq, hz_eq, hocc_cond, hocc_uncond]
          push_cast
          ring
        have hκ_bound : |κi| ≤ Ka := by
          have h1a : a ≤ 1 - u i := by linarith [(hu.1 i hi).2]
          have h1du : (1 : ℝ) ≤ ((d : ℝ) - 1) + u i := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd
            linarith [(hu.1 i hi).1]
          have hterm1 : 1 / (1 - u i) ≤ 1 / a := one_div_le_one_div_of_le ha h1a
          have hterm2 : 1 / (((d : ℝ) - 1) + u i) ≤ 1 := by
            rw [div_le_one (by linarith)]; exact h1du
          have hneg : κi ≤ 0 := by
            have : 0 < 1 / (1 - u i) := one_div_pos.2 (by linarith)
            have : 0 < 1 / (((d : ℝ) - 1) + u i) := one_div_pos.2 (by linarith)
            dsimp only [κi]; linarith
          rw [abs_of_nonpos hneg]
          dsimp only [κi, Ka]
          linarith
        have hdiff_norm :
            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u) -
              SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ≤
            Ka * |condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)| := by
          rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hκ_bound (abs_nonneg _)
        have htri :
            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ≤
              ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u) -
                SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ +
              ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le
              (SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u) -
                SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u))
              (SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u))
        set d1 := ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖
        set d2 := ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖
        set d3 := |condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)|
        have hd1_le : d1 ≤ Ka * d3 + d2 := by linarith [htri, hdiff_norm]
        have hsq1 : d1 ^ 2 ≤ (Ka * d3 + d2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd1_le 2
        have hsq2 : (Ka * d3 + d2) ^ 2 ≤ 2 * (Ka * d3) ^ 2 + 2 * d2 ^ 2 := by
          nlinarith [sq_nonneg (Ka * d3 - d2)]
        have hd3_sq : d3 ^ 2 =
            (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 :=
          sq_abs _
        calc d1 ^ 2 ≤ 2 * (Ka * d3) ^ 2 + 2 * d2 ^ 2 := hsq1.trans hsq2
          _ = 2 * Ka ^ 2 * d3 ^ 2 + 2 * d2 ^ 2 := by ring
          _ = 2 * Ka ^ 2 *
                (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 +
              2 * d2 ^ 2 := by rw [hd3_sq]
      have hsum_sub :
          ∑ i ∈ Y', (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 ≤
            SP3 I :=
        Finset.sum_le_sum_of_subset_of_nonneg hY' (fun _ _ _ => sq_nonneg _)
      calc ∑ i ∈ Y',
            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2
          ≤ ∑ i ∈ Y', (2 * Ka ^ 2 *
              (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 +
              2 * ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2) :=
            Finset.sum_le_sum hterm
        _ = 2 * Ka ^ 2 * ∑ i ∈ Y',
              (condOcc H act D (I ∩ D) i - SCClock.hcE H act univ (SCClock.occ i)) ^ 2 +
            2 * Zsq := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * Ka ^ 2 * SP3 I + 2 * Zsq := by
          have : 0 ≤ 2 * Ka ^ 2 := by positivity
          nlinarith
    set u1 : ℝ := c' * B_sp (I ∩ D)
    set u2 : ℝ := 2 * c' * Ka ^ 2 * SP3 I
    have hexp_le : c' * (B_sp (I ∩ D) + Zp +
        ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2) ≤
        K0 + (u1 + u2) := by
      dsimp only [K0, u1, u2]
      nlinarith [hc']
    have hBsp_nn : 0 ≤ B_sp (I ∩ D) := by
      have := hB_lb (I ∩ D)
      have : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
      linarith
    have hSP3_nn : 0 ≤ SP3 I := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu1_le : 2 * u1 ≤ cp_core * B_sp (I ∩ D) := by
      dsimp only [u1]; nlinarith
    have hu2_le : 2 * u2 ≤ c_p3 * SP3 I := by
      have h4 : 0 < 4 * Ka ^ 2 := by positivity
      have h2' : 4 * Ka ^ 2 * c' ≤ c_p3 := by
        have := (le_div_iff₀ h4).1 hc'_p3
        linarith
      dsimp only [u2]; nlinarith
    have hamgm : Real.exp (u1 + u2) ≤ (Real.exp (2 * u1) + Real.exp (2 * u2)) / 2 := by
      rw [Real.exp_add]
      have e1 : Real.exp u1 ^ 2 = Real.exp (2 * u1) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have e2 : Real.exp u2 ^ 2 = Real.exp (2 * u2) := by
        rw [sq, ← Real.exp_add]; ring_nf
      nlinarith [sq_nonneg (Real.exp u1 - Real.exp u2)]
    calc Real.exp (c' * (B_sp (I ∩ D) + Zp +
            ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2))
        ≤ Real.exp (K0 + (u1 + u2)) := Real.exp_le_exp.2 hexp_le
      _ = Real.exp K0 * Real.exp (u1 + u2) := Real.exp_add _ _
      _ ≤ Real.exp K0 * ((Real.exp (2 * u1) + Real.exp (2 * u2)) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
      _ ≤ Real.exp K0 * ((Real.exp (cp_core * B_sp (I ∩ D)) + Real.exp (c_p3 * SP3 I)) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith [Real.exp_le_exp.2 hu1_le, Real.exp_le_exp.2 hu2_le]
  have hmono := SCArms.hcE_mono_pos hact0 hpt
  rw [hcE_mul_avg] at hmono
  set A1 : ℝ := C3_core * (Zc + ((X \ Y').card : ℝ))
  set A2 : ℝ := C_p3 * Zp
  have hA1_nn : 0 ≤ A1 := mul_nonneg hC3_core (by linarith [Nat.cast_nonneg (α := ℝ) (X \ Y').card])
  have hA2_nn : 0 ≤ A2 := mul_nonneg hC_p3 (by linarith)
  have hZsq_nn : 0 ≤ Zsq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have havg_le : (Real.exp A1 + Real.exp A2) / 2 ≤ Real.exp (A1 + A2) := by
    have e1 : Real.exp A1 ≤ Real.exp (A1 + A2) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp A2 ≤ Real.exp (A1 + A2) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hlin : K0 + (A1 + A2) ≤ C₃ * (Zc + Zp + ((X \ Y').card : ℝ) + Zsq) := by
    have hcard_nn : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    dsimp only [K0, A1, A2]
    nlinarith
  calc SCClock.hcE H act univ
          (fun I => Real.exp (c' * (B_sp (I ∩ D) + Zp +
            ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D (I ∩ D)) i (SCSparse.cl u)‖ ^ 2)))
      ≤ Real.exp K0 * ((SCClock.hcE H act univ (fun I => Real.exp (cp_core * B_sp (I ∩ D))) +
          SCClock.hcE H act univ (fun I => Real.exp (c_p3 * SP3 I))) / 2) := hmono
    _ ≤ Real.exp K0 * ((Real.exp A1 + Real.exp A2) / 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (add_le_add hB_mom hP3) zero_le_two) (Real.exp_pos _).le
    _ ≤ Real.exp K0 * Real.exp (A1 + A2) :=
        mul_le_mul_of_nonneg_left havg_le (Real.exp_pos _).le
    _ = Real.exp (K0 + (A1 + A2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C₃ * (Zc + Zp + ((X \ Y').card : ℝ) + Zsq)) :=
        Real.exp_le_exp.2 hlin

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[I7] proved** (`interpolation.md:149–155`; frozen statement `SCInterpNodes.lean:105`). -/
theorem i7_glue_proof (H_core : SCSparse.SparseCoreStmt d) (H_P3 : P3Stmt d) : I7Stmt d := by
  intro a ha
  set lm : ℝ := lamc d * a / 2
  have hlm : 0 < lm := by have := lamc_pos hd; positivity
  obtain ⟨L_core, hL_core⟩ := H_core a ha
  obtain ⟨L_p3, hL_p3⟩ := H_P3 lm hlm
  refine ⟨max L_core L_p3, fun L hL => ?_⟩
  obtain ⟨τ, c_core, C1_core, cp_core, C3_core, C_core, _, _, hτ, hc_core, hcp_core, hC3_core,
    hC_core, _, _, Hc⟩ := hL_core L (le_trans (le_max_left _ _) hL)
  obtain ⟨c_p3, C_p3, c1_p3, C1_p3, hc_p3, hC_p3, hc1_p3, Hp3⟩ :=
    hL_p3 L (le_trans (le_max_right _ _) hL)
  set Ka : ℝ := 1 / a + 1
  have hKa : 0 < Ka := by positivity
  set c' : ℝ := min (cp_core / 2) (c_p3 / (4 * Ka ^ 2))
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  set C₃ : ℝ := max C3_core (max (c' + C_p3) (2 * c'))
  have hC₃ : 0 ≤ C₃ := le_trans hC3_core (le_max_left _ _)
  refine ⟨τ, min c_core c1_p3 / 2, max C1_core C1_p3, c', C₃, C_core,
    hτ, by positivity, hc', hC₃, hC_core, ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Z_core, hZ_core, HZ_core⟩ := Hc V P n hn N
  obtain ⟨Z_p3, hZ_p3, HZ_p3⟩ := Hp3 V P n hn N
  refine ⟨fun w => Z_core w + Z_p3 w,
    SCForest.isCharge_add hc_core hc1_p3 hZ_core hZ_p3, ?_⟩
  intro w t ht hlive par hpar Y' hY' hFar u hu
  obtain ⟨B_sp, hB_lb, hB_mom, hCore⟩ :=
    HZ_core w t ht hlive par hpar Y' Y' subset_rfl hY' hFar u hu
  obtain ⟨hactX, hactnX⟩ := extAct_p3_hyp hd ha hu
  have hP3 := HZ_p3 w t ht hlive par hpar _ hactX hactnX
  have hZcore_ge : 1 ≤ Z_core w := hZ_core.1 w
  have hZp3_ge : 1 ≤ Z_p3 w := hZ_p3.1 w
  refine ⟨fun ω => B_sp ω + Z_p3 w +
      ∑ i ∈ Y', ‖SCSparse.gradLog
        (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
          (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) d u Y'
          (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
            (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L) ω)
        i (SCSparse.cl u)‖ ^ 2,
    fun ω => ?_, ?_, fun ω => ?_⟩
  · linarith [hB_lb ω]
  · exact i7_moment_step
      (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
      (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht)))
      Y'
      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P (SCGreen.wpre w t ht)))
        (SCForest.exX P (SCGreen.barePath P (SCGreen.wpre w t ht))) par L)
      hd ha hC3_core hC_p3 hc' (min_le_left _ _) (min_le_right _ _)
      (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
      hZcore_ge hZp3_ge hY' hFar hu hB_lb hB_mom hP3
  · refine s5Shape_mono hC_core ?_ (hCore ω).1.2.2.2.2.1
    linarith

end N
end SCInterp
end CritFPTAS
