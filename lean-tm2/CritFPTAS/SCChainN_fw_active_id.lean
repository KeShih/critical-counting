import CritFPTAS.SCChainDefs
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_pin_J
import CritFPTAS.SCSparseN_fw_aff

/-! Node `fw_active_id` (`proof/chain.md:133–139`): slice proportionality of `Fw`, score formula, [PIN-J] occupancy. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH Finset

lemma chainY_eq_zero_of_mem_activeY {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (u : V → ℝ) (Y : Finset V) (kFun : V → ℕ) {t : ℕ}
    (I : Fin t → Bool) {i : V} (hi : i ∈ activeY Y kFun I) :
    chainY d u Y kFun (fun _ => 1) I i = 0 := by
  obtain ⟨hiY, hbit⟩ := mem_filter.1 hi
  simp [chainY, hiY, hbit]

lemma chainY_eq_one_of_mem_diff_activeY {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (u : V → ℝ) (Y : Finset V) (kFun : V → ℕ) {t : ℕ}
    (I : Fin t → Bool) {i : V} (hi : i ∈ Y \ activeY Y kFun I) :
    chainY d u Y kFun (fun _ => 1) I i = 1 := by
  obtain ⟨hiY, hni⟩ := mem_sdiff.1 hi
  have hne : boolSeq I (kFun i) ≠ 0 := by
    intro hzero
    exact hni (mem_filter.2 ⟨hiY, hzero⟩)
  have hbool : boolSeq I (kFun i) = 0 ∨ boolSeq I (kFun i) = 1 := by
    unfold boolSeq
    split_ifs <;> simp
  have hbit : boolSeq I (kFun i) = 1 := hbool.resolve_left hne
  simp [chainY, hiY, hbit]

lemma chainY_labelsAdm {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 2 ≤ d) (X Y : Finset V) (a : ℝ) (u : V → ℝ)
    (kFun : V → ℕ) {t : ℕ} (I : Fin t → Bool)
    (_ha : 0 < a) (hu : ChainLabels d a X Y u) :
    SCArms.LabelsAdm (min a (1 - p0 d)) X (activeY Y kFun I) Y
      (chainY d u Y kFun (fun _ => 1) I) := by
  have hp0_pos : 0 < p0 d := p0_pos d
  have hp0_lt : p0 d < 1 := p0_lt_one (by omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [chainY_eq_zero_of_mem_activeY d u Y kFun I hi]
    have hm : min a (1 - p0 d) ≤ 1 - p0 d := min_le_right _ _
    exact ⟨le_refl 0, by linarith⟩
  · exact chainY_eq_one_of_mem_diff_activeY d u Y kFun I hi
  · have hui := hu.2 i hi
    left
    have hy : chainY d u Y kFun (fun _ => 1) I i = u i := by
      simp [chainY, (mem_sdiff.1 hi).2]
    rw [hy]
    exact ⟨hui.1, hui.2.trans (by linarith [min_le_left a (1 - p0 d)])⟩

/-- `gradLog` is unchanged when `F = c G` (`c ≠ 0`) on the slice `{z = 1 on S}`, `i ∉ S`. -/
lemma gradLog_eq_of_slice {V : Type*} [DecidableEq V] (F G : (V → ℂ) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (S : Finset V) (hFG : ∀ z : V → ℂ, (∀ k ∈ S, z k = 1) → F z = c * G z)
    {i : V} (hi : i ∉ S) {y : V → ℂ} (hy : ∀ k ∈ S, y k = 1) :
    SCSparse.gradLog F i y = SCSparse.gradLog G i y := by
  have hup : ∀ x : ℂ, ∀ k ∈ S, Function.update y i x k = 1 := fun x k hk => by
    rw [Function.update_of_ne (by rintro rfl; exact hi hk)]; exact hy k hk
  unfold SCSparse.gradLog SCSparse.dPart
  rw [hFG _ (hup 1), hFG _ (hup 0), hFG y hy, ← mul_sub, mul_div_mul_left _ _ hc]

/-- `hessLog` is unchanged when `F = c G` (`c ≠ 0`) on the slice `{z = 1 on S}`, `i, j ∉ S`. -/
lemma hessLog_eq_of_slice {V : Type*} [DecidableEq V] (F G : (V → ℂ) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (S : Finset V) (hFG : ∀ z : V → ℂ, (∀ k ∈ S, z k = 1) → F z = c * G z)
    {i j : V} (hi : i ∉ S) (hj : j ∉ S) {y : V → ℂ} (hy : ∀ k ∈ S, y k = 1) :
    SCSparse.hessLog F i j y = SCSparse.hessLog G i j y := by
  have hup : ∀ {l : V}, l ∉ S → ∀ z : V → ℂ, (∀ k ∈ S, z k = 1) → ∀ x : ℂ,
      ∀ k ∈ S, Function.update z l x k = 1 := fun hl z hz x k hk => by
    rw [Function.update_of_ne (by rintro rfl; exact hl hk)]; exact hz k hk
  have hd1 : ∀ l, l ∉ S → ∀ z : V → ℂ, (∀ k ∈ S, z k = 1) →
      SCSparse.dPart F l z = c * SCSparse.dPart G l z := by
    intro l hl z hz
    unfold SCSparse.dPart
    rw [hFG _ (hup hl z hz 1), hFG _ (hup hl z hz 0), mul_sub]
  have hd2 : SCSparse.d2Part F i j y = c * SCSparse.d2Part G i j y := by
    unfold SCSparse.d2Part
    rw [hd1 j hj _ (hup hi y hy 1), hd1 j hj _ (hup hi y hy 0), mul_sub]
  by_cases hij : i = j
  · subst j
    unfold SCSparse.hessLog
    rw [if_pos rfl, if_pos rfl, gradLog_eq_of_slice F G c hc S hFG hi hy]
  · simp only [SCSparse.hessLog, if_neg hij, hFG y hy, hd1 i hi y hy, hd1 j hj y hy, hd2]
    calc
      (c * G y * (c * SCSparse.d2Part G i j y) -
          c * SCSparse.dPart G i y * (c * SCSparse.dPart G j y)) / (c * G y) ^ 2 =
          c ^ 2 * (G y * SCSparse.d2Part G i j y -
            SCSparse.dPart G i y * SCSparse.dPart G j y) / (c ^ 2 * G y ^ 2) := by ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- `rootAct d x > 0` for `0 ≤ x < 1` (`SCArmsDefs.lean:87`). -/
lemma rootAct_pos_of {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    0 < SCArms.rootAct d x := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : 0 ≤ x / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
  unfold SCArms.rootAct
  exact div_pos (mul_pos (lamc_pos hd) (by linarith)) (by linarith)

/-- `extAct d X w v > 0` when `w v ∈ [0, 1)` on `X` (`SCArmsDefs.lean:102`). -/
lemma extAct_pos_of {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) (X : Finset V)
    (w : V → ℝ) {v : V} (h : v ∈ X → 0 ≤ w v ∧ w v < 1) : 0 < SCArms.extAct d X w v := by
  unfold SCArms.extAct
  split_ifs with hv
  · exact rootAct_pos_of hd (h hv).1 (h hv).2
  · exact lamc_pos hd

/-- `ellC d 0 σ = 1` (`SCSparseDefs.lean:91`). -/
lemma ellC_zero (d : ℕ) (b : Bool) : SCSparse.ellC d 0 b = 1 := by
  simp [SCSparse.ellC]

section fw

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- Score `(p − occ_i)/q` at labels vanishing on `Y'` (`chain.md:136`; adapted from `SCInterpN_i7_glue.lean:60`). -/
lemma gradLog_Fw_of_zero {d : ℕ} (hd : 2 ≤ d) (w : V → ℝ) (Y' D ω : Finset V)
    (hw0 : ∀ j ∈ Y', w j = 0) (hact : ∀ v, 0 ≤ SCArms.extAct d X w v) {i : V} (hi : i ∈ Y') :
    SCSparse.gradLog (SCSparse.Fw H X d w Y' D ω) i (SCSparse.cl w) =
      (((pd d - SCClock.hcOcc H (SCArms.extAct d X w)
        (SCArms.jSet H (SCArms.extAct d X w) D ω) i) / qd d : ℝ) : ℂ) := by
  set b := SCArms.extAct d X w with hb_def
  set J := SCArms.jSet H b D ω with hJ_def
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hG : ∀ x : ℂ, SCSparse.fNum H X d w Y' D ω (Function.update (SCSparse.cl w) i x) =
      ∑ I ∈ indepSets H J, ((∏ v ∈ I, b v : ℝ) : ℂ) * SCSparse.ellC d x (decide (i ∈ I)) := by
    intro x
    unfold SCSparse.fNum
    refine sum_congr rfl fun I _ => ?_
    congr 1
    rw [prod_eq_single i]
    · simp only [Function.update_self, hw0 i hi, Complex.ofReal_zero, ellC_zero, div_one]
    · intro j hj hji
      simp only [Function.update_of_ne hji, SCSparse.cl, hw0 j hj, Complex.ofReal_zero,
        ellC_zero, div_one]
    · intro h; exact absurd hi h
  have hcl : Function.update (SCSparse.cl w) i 0 = SCSparse.cl w :=
    Function.update_eq_self_iff.2 (by simp [SCSparse.cl, hw0 i hi])
  have hZpos : 0 < SCClock.Zw H b J := SCClock.Zw_pos hact J
  have hG0 : SCSparse.fNum H X d w Y' D ω (SCSparse.cl w) = ((SCClock.Zw H b J : ℝ) : ℂ) := by
    rw [← hcl, hG 0]
    unfold SCClock.Zw
    push_cast
    simp only [ellC_zero, mul_one]
  have hG10 : SCSparse.fNum H X d w Y' D ω (Function.update (SCSparse.cl w) i 1) -
      SCSparse.fNum H X d w Y' D ω (Function.update (SCSparse.cl w) i 0) =
      ((∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * SCSparse.xSpin d (decide (i ∈ I)) : ℝ) : ℂ) := by
    rw [hG 1, hG 0, ← sum_sub_distrib]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    unfold SCSparse.ellC
    ring
  have hFw1 : SCSparse.Fw H X d w Y' D ω (SCSparse.cl w) = 1 :=
    SCSparse.fw_cl_one H X d w Y' D ω hd hact (fun j hj => by rw [hw0 j hj]; norm_num)
  unfold SCSparse.gradLog
  rw [hFw1, div_one]
  unfold SCSparse.dPart SCSparse.Fw
  rw [← sub_div, hG10, hG0, ← Complex.ofReal_div]
  congr 1
  have hx : ∀ I : Finset V, SCSparse.xSpin d (decide (i ∈ I)) =
      1 / ((d : ℝ) - 1) - (d : ℝ) / ((d : ℝ) - 1) * SCClock.occ i I := by
    intro I
    unfold SCSparse.xSpin SCClock.occ
    by_cases hiI : i ∈ I
    · simp only [hiI, decide_true, ↓reduceIte]
      field_simp
      ring
    · simp [hiI]
  have hsum : ∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * SCSparse.xSpin d (decide (i ∈ I)) =
      1 / ((d : ℝ) - 1) * SCClock.Zw H b J - (d : ℝ) / ((d : ℝ) - 1) *
        ∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * SCClock.occ i I := by
    unfold SCClock.Zw
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [hx I]
    ring
  have hocc : SCClock.hcOcc H b J i =
      (∑ I ∈ indepSets H J, (∏ v ∈ I, b v) * SCClock.occ i I) / SCClock.Zw H b J := rfl
  rw [hsum, hocc]
  unfold pd qd
  field_simp

/-- `fNum(u, Y) = K · fNum(y^I, Y_I)`, `K ≠ 0`, on the slice `y = 1` on `Y ∖ Y_I` (`chain.md:138`). -/
lemma fNum_slice_prop {d : ℕ} (hd : 2 ≤ d) (Y D ω : Finset V) (u yI : V → ℝ) (YI : Finset V)
    (hYIY : YI ⊆ Y) (hYX : Y ⊆ X)
    (huY : ∀ v ∈ Y, u v = p0 d) (hyYI : ∀ v ∈ YI, yI v = 0) (hyY : ∀ v ∈ Y \ YI, yI v = 1)
    (hyoff : ∀ v, v ∉ Y → yI v = u v) (hupos : ∀ v, SCArms.extAct d X u v ≠ 0) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ z : V → ℂ, (∀ k ∈ Y \ YI, z k = 1) →
      SCSparse.fNum H X d u Y D ω z = K * SCSparse.fNum H X d yI YI D ω z := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp0 : 0 < p0 d := p0_pos d
  have hp1 : p0 d < 1 := p0_lt_one (by omega)
  set bu := SCArms.extAct d X u with hbu_def
  set b := SCArms.extAct d X yI with hb_def
  set r0 : ℝ := 1 + p0 d * (1 / ((d : ℝ) - 1)) with hr0_def
  have hr0 : 0 < r0 := by
    have : 0 ≤ p0 d * (1 / ((d : ℝ) - 1)) := mul_nonneg hp0.le (by positivity)
    linarith
  have hr1 : 0 < 1 - p0 d := by linarith
  have he0 : SCSparse.ellC d ((p0 d : ℝ) : ℂ) false = ((r0 : ℝ) : ℂ) := by
    simp only [SCSparse.ellC, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte, hr0_def]
    push_cast; ring
  have he1 : SCSparse.ellC d ((p0 d : ℝ) : ℂ) true = ((1 - p0 d : ℝ) : ℂ) := by
    simp only [SCSparse.ellC, SCSparse.xSpin, ↓reduceIte]
    push_cast; ring
  have hone1 : SCSparse.ellC d 1 true = 0 := by
    simp [SCSparse.ellC, SCSparse.xSpin]
  have hroot : SCArms.rootAct d (p0 d) = lamc d * (1 - p0 d) / r0 := by
    unfold SCArms.rootAct
    rw [hr0_def, mul_one_div]
  have hroot0 : SCArms.rootAct d 0 = lamc d := by
    unfold SCArms.rootAct; simp
  have hroot1 : SCArms.rootAct d 1 = 0 := by
    unfold SCArms.rootAct; simp
  have hr0C : ((r0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hr1C : ((1 - p0 d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr1.ne'
  have hone0 : SCSparse.ellC d 1 false ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + 1 / ((d : ℝ) - 1) := by
      have : 0 < 1 / ((d : ℝ) - 1) := by positivity
      linarith
    have hcast : SCSparse.ellC d 1 false = ((1 + 1 / ((d : ℝ) - 1) : ℝ) : ℂ) := by
      simp only [SCSparse.ellC, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  -- per-site constants
  let c0 : ℂ := 1 / ((r0 : ℝ) : ℂ)
  let c1 : ℂ := SCSparse.ellC d 1 false / ((r0 : ℝ) : ℂ)
  let κ : V → ℂ := fun v => if v ∈ YI then c0 else if v ∈ Y then c1 else 1
  have hc0 : c0 ≠ 0 := one_div_ne_zero hr0C
  have hc1 : c1 ≠ 0 := div_ne_zero hone0 hr0C
  have hκ : ∀ v, κ v ≠ 0 := by
    intro v
    simp only [κ]
    split_ifs
    · exact hc0
    · exact hc1
    · exact one_ne_zero
  refine ⟨∏ v, κ v, prod_ne_zero_iff.2 fun v _ => hκ v, fun z hz => ?_⟩
  -- pointwise proportionality of the summands
  have hsite : ∀ (I : Finset V) (v : V),
      (if v ∈ I then ((bu v : ℝ) : ℂ) else 1) *
          (if v ∈ Y then SCSparse.ellC d (z v) (decide (v ∈ I)) /
            SCSparse.ellC d ((u v : ℝ) : ℂ) (decide (v ∈ I)) else 1) =
        κ v * ((if v ∈ I then ((b v : ℝ) : ℂ) else 1) *
          (if v ∈ YI then SCSparse.ellC d (z v) (decide (v ∈ I)) /
            SCSparse.ellC d ((yI v : ℝ) : ℂ) (decide (v ∈ I)) else 1)) := by
    intro I v
    by_cases hvYI : v ∈ YI
    · have hvY : v ∈ Y := hYIY hvYI
      have hbu : bu v = lamc d * (1 - p0 d) / r0 := by
        simp only [hbu_def, SCArms.extAct, if_pos (hYX hvY), huY v hvY, hroot]
      have hb : b v = lamc d := by
        simp only [hb_def, SCArms.extAct, if_pos (hYX hvY), hyYI v hvYI, hroot0]
      have hκv : κ v = c0 := by simp only [κ, if_pos hvYI]
      rw [hκv, if_pos hvY, if_pos hvYI, huY v hvY, hyYI v hvYI, hbu, hb, Complex.ofReal_zero,
        ellC_zero, div_one]
      by_cases hvI : v ∈ I
      · rw [if_pos hvI, if_pos hvI, decide_eq_true hvI, he1, Complex.ofReal_div,
          Complex.ofReal_mul]
        simp only [c0]
        field_simp
      · rw [if_neg hvI, if_neg hvI, decide_eq_false hvI, he0]
        simp only [c0]
        ring
    · by_cases hvY : v ∈ Y
      · have hvd : v ∈ Y \ YI := mem_sdiff.2 ⟨hvY, hvYI⟩
        have hb : b v = 0 := by
          simp only [hb_def, SCArms.extAct, if_pos (hYX hvY), hyY v hvd, hroot1]
        have hκv : κ v = c1 := by simp only [κ, if_neg hvYI, if_pos hvY]
        rw [hκv, if_pos hvY, if_neg hvYI, hz v hvd, huY v hvY, hb]
        by_cases hvI : v ∈ I
        · rw [if_pos hvI, if_pos hvI, decide_eq_true hvI, hone1]
          simp
        · rw [if_neg hvI, if_neg hvI, decide_eq_false hvI, he0]
          simp only [c1]
          ring
      · have hb : b v = bu v := by
          simp only [hb_def, hbu_def, SCArms.extAct, hyoff v hvY]
        have hκv : κ v = 1 := by simp only [κ, if_neg hvYI, if_neg hvY]
        rw [hκv, if_neg hvY, if_neg hvYI, hb, one_mul]
  have hterm : ∀ I : Finset V,
      ((∏ v ∈ I, bu v : ℝ) : ℂ) * ∏ j ∈ Y, SCSparse.ellC d (z j) (decide (j ∈ I)) /
          SCSparse.ellC d ((u j : ℝ) : ℂ) (decide (j ∈ I)) =
        (∏ v, κ v) * (((∏ v ∈ I, b v : ℝ) : ℂ) * ∏ j ∈ YI, SCSparse.ellC d (z j) (decide (j ∈ I)) /
          SCSparse.ellC d ((yI j : ℝ) : ℂ) (decide (j ∈ I))) := by
    intro I
    have hcI : ∀ g : V → ℝ, ((∏ v ∈ I, g v : ℝ) : ℂ) =
        ∏ v, (if v ∈ I then ((g v : ℝ) : ℂ) else 1) := fun g => by
      rw [Complex.ofReal_prod, Fintype.prod_ite_mem]
    have hcS : ∀ (S : Finset V) (g : V → ℂ), ∏ j ∈ S, g j = ∏ v, (if v ∈ S then g v else 1) :=
      fun S g => (Fintype.prod_ite_mem S g).symm
    rw [hcI bu, hcI b, hcS Y, hcS YI, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun v _ => hsite I v
  -- the index sets: `J(y^I) ⊆ J(u)`, and the extra configurations have weight zero
  have hJsub : SCArms.jSet H b D ω ⊆ SCArms.jSet H bu D ω := by
    intro v hv
    obtain ⟨-, h1, -, h3⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, h1, hupos v, h3⟩
  have hIsub : indepSets H (SCArms.jSet H b D ω) ⊆ indepSets H (SCArms.jSet H bu D ω) := by
    intro I hI
    obtain ⟨hIJ, hIi⟩ := SCClock.mem_indepSets.1 hI
    exact SCClock.mem_indepSets.2 ⟨hIJ.trans hJsub, hIi⟩
  unfold SCSparse.fNum
  simp only [← hbu_def, ← hb_def]
  rw [mul_sum, sum_subset hIsub]
  · exact sum_congr rfl fun I _ => hterm I
  · intro I hI hIn
    obtain ⟨hIJ, hIi⟩ := SCClock.mem_indepSets.1 hI
    have hnot : ¬ I ⊆ SCArms.jSet H b D ω := fun h => hIn (SCClock.mem_indepSets.2 ⟨h, hIi⟩)
    obtain ⟨v, hvI, hvJ⟩ := not_subset.1 hnot
    obtain ⟨-, h1, -, h3⟩ := mem_filter.1 (hIJ hvI)
    have hbv : b v = 0 := by
      by_contra hne
      exact hvJ (mem_filter.2 ⟨mem_univ _, h1, hne, h3⟩)
    rw [prod_eq_zero hvI hbv, Complex.ofReal_zero, zero_mul, mul_zero]

end fw

/-- `SCInterp.condOcc = SCObs.condOcc` at nonnegative activities (restated from non-root `SCInterpBridge.lean:24`). -/
lemma condOcc_eq_obs' {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (S I : Finset V) (i : V) :
    SCInterp.condOcc H b S (I ∩ S) i = SCObs.condOcc H b S i I := by
  have hZ : SCClock.Zw H b univ ≠ 0 := (SCClock.Zw_pos hb univ).ne'
  unfold SCInterp.condOcc SCObs.condOcc SCClock.hcE
  rw [div_div_div_cancel_right₀ hZ]
  congr 1
  · rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases h : J ∩ S = I ∩ S <;> simp [h]
  · rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases h : J ∩ S = I ∩ S <;> simp [h]

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 17 (`proof/chain.md:133–139`): active-set algebraic identities for `Fw`. -/
theorem fw_active_id_proof : FwActiveIdStmt d := by
  intro V _ _ H _ X Y D ω a u kFun t I ha hYX hFD hu
  dsimp only
  set yI := chainY d u Y kFun (fun _ => 1) I with hyI_def
  set YI := activeY Y kFun I with hYI_def
  have hp0 : 0 < p0 d := p0_pos d
  have hp1 : p0 d < 1 := p0_lt_one (by omega)
  have hYIY : YI ⊆ Y := filter_subset _ _
  have hyYI : ∀ v ∈ YI, yI v = 0 := fun v hv => chainY_eq_zero_of_mem_activeY d u Y kFun I hv
  have hyY : ∀ v ∈ Y \ YI, yI v = 1 := fun v hv =>
    chainY_eq_one_of_mem_diff_activeY d u Y kFun I hv
  have hyoff : ∀ v, v ∉ Y → yI v = u v := fun v hv => by simp [hyI_def, chainY, hv]
  have hlab := chainY_labelsAdm hd X Y a u kFun I ha hu
  have hamin : 0 < min a (1 - p0 d) := lt_min ha (by linarith)
  -- activities
  have hb0 : ∀ v, 0 ≤ SCArms.extAct d X yI v := fun v => (SCArms.extAct_mem hd hamin hlab v).1
  have hbpos : ∀ v, v ∉ Y \ YI → 0 < SCArms.extAct d X yI v := by
    intro v hv
    refine extAct_pos_of hd X yI fun hvX => ?_
    by_cases hvY : v ∈ Y
    · have hvYI : v ∈ YI := by
        by_contra h; exact hv (mem_sdiff.2 ⟨hvY, h⟩)
      rw [hyYI v hvYI]; exact ⟨le_rfl, one_pos⟩
    · rw [hyoff v hvY]
      have := hu.2 v (mem_sdiff.2 ⟨hvX, hvY⟩)
      exact ⟨this.1, by linarith [this.2]⟩
  have hupos : ∀ v, 0 < SCArms.extAct d X u v := by
    intro v
    refine extAct_pos_of hd X u fun hvX => ?_
    by_cases hvY : v ∈ Y
    · rw [hu.1 v hvY]; exact ⟨hp0.le, hp1⟩
    · have := hu.2 v (mem_sdiff.2 ⟨hvX, hvY⟩)
      exact ⟨this.1, by linarith [this.2]⟩
  -- normalizations are nonzero
  have hNu : SCSparse.fNum H X d u Y D ω (SCSparse.cl u) ≠ 0 := by
    intro h
    have h1 := SCSparse.fw_cl_one H X d u Y D ω hd (fun v => (hupos v).le)
      (fun j hj => by rw [hu.1 j hj]; exact ⟨hp0.le, hp1⟩)
    unfold SCSparse.Fw at h1
    rw [h, div_zero] at h1
    exact zero_ne_one h1
  have hNy : SCSparse.fNum H X d yI YI D ω (SCSparse.cl yI) ≠ 0 := by
    intro h
    have h1 := SCSparse.fw_cl_one H X d yI YI D ω hd hb0
      (fun j hj => by rw [hyYI j hj]; norm_num)
    unfold SCSparse.Fw at h1
    rw [h, div_zero] at h1
    exact zero_ne_one h1
  -- slice proportionality of `Fw`
  obtain ⟨K, hK, hKprop⟩ := fNum_slice_prop H X hd Y D ω u yI YI hYIY hYX hu.1 hyYI hyY hyoff
    (fun v => (hupos v).ne')
  set c : ℂ := K * SCSparse.fNum H X d yI YI D ω (SCSparse.cl yI) /
    SCSparse.fNum H X d u Y D ω (SCSparse.cl u) with hc_def
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hK hNy) hNu
  have hFw : ∀ z : V → ℂ, (∀ k ∈ Y \ YI, z k = 1) →
      SCSparse.Fw H X d u Y D ω z = c * SCSparse.Fw H X d yI YI D ω z := by
    intro z hz
    unfold SCSparse.Fw
    rw [hKprop z hz, hc_def]
    field_simp
  have hycl : ∀ k ∈ Y \ YI, SCSparse.cl yI k = 1 := fun k hk => by
    simp [SCSparse.cl, hyY k hk]
  have hnotS : ∀ i ∈ YI, i ∉ Y \ YI := fun i hi h => (mem_sdiff.1 h).2 hi
  refine ⟨hlab, fun i hi => ?_, fun hωD hωi i hi => ?_, fun i hi j hj => ?_⟩
  · -- (ii) gradient formula
    rw [gradLog_eq_of_slice _ _ c hc (Y \ YI) hFw (hnotS i hi) hycl]
    exact gradLog_Fw_of_zero H X hd yI YI D ω hyYI hb0 hi
  · -- (iii) occupancy on `J` is the conditional occupancy (SC-ARMS [PIN-J])
    have hiY : i ∈ Y := hYIY hi
    have hωI : ω ∈ indepSets H univ := SCClock.mem_indepSets.2 ⟨subset_univ _, hωi⟩
    have hpos : 0 < ∏ v ∈ ω, SCArms.extAct d X yI v := by
      refine prod_pos fun v hv => hbpos v fun hvS => ?_
      exact (hFD v (mem_sdiff.1 hvS).1 v (hωD hv)).1 rfl
    have hiJ : i ∈ SCArms.jSet H (SCArms.extAct d X yI) D ω := by
      refine mem_filter.2 ⟨mem_univ _, fun hiD => (hFD i hiY i hiD).1 rfl,
        (hbpos i (hnotS i hi)).ne', fun z hz _ => (hFD i hiY z hz).2⟩
    rw [← SCArms.pin_J_proof V H _ hb0 D ω hωI hpos i hiJ, ← condOcc_eq_obs' H hb0 D ω i,
      inter_eq_left.2 hωD]
  · -- (iv) Hessian invariance
    exact hessLog_eq_of_slice _ _ c hc (Y \ YI) hFw (hnotS i hi) (hnotS j hj) hycl

end N
end SCChain
end CritFPTAS
