import CritFPTAS.SCChainDefs
import CritFPTAS.SCForestCharge
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.SCN10Defs

/-!
# SC-CHAIN node 18 `r8_active_M` (`proof/chain.md:130–142`)

Proves `CritFPTAS.SCChain.N.r8_active_M_proof : R8ActiveMStmt d` (frozen statement
`SCChainNodes.lean:119`) from the frozen node hypotheses `RetainBasicStmt`, `OwnerPropsStmt`,
`FwActiveIdStmt`, `R7ActiveBiasStmt` and the frozen interfaces `SCSparse.SparseCoreStmt`,
`SCSparse.FwCondStmt`, `SCInterp.P3Stmt`.

Proof: conditional Jensen on `Mbar`; the tilt identity `ν(ω) F_ω(y^I) ∝ π_{y^I}(σ_D = ω)` (from
`FwCondStmt`); for each `I` the gradient part via `FwActiveIdStmt` and `(P3)`, the Hessian part via
`FwActiveIdStmt` and PE(c) of `SparseCoreStmt` at reference `y^I` on `Y_I`; the bias part via `(R7)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-! ## §1. Finite-sum and hard-core helpers -/

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collapse of a sum over observations `ω ⊆ D` (pattern of `CompT4Lemmas.lean:85`). -/
private lemma r8_collapse (S D : Finset (Finset V)) (D0 : Finset V) (hD : D = D0.powerset)
    (wt : Finset V → ℝ) (g : Finset V → ℝ) :
    ∑ ω ∈ D, (∑ J ∈ S, if J ∩ D0 = ω then wt J else 0) * g ω =
      ∑ J ∈ S, wt J * g (J ∩ D0) := by
  subst hD
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_eq_single (J ∩ D0)]
  · simp
  · intro ω _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (mem_powerset.2 inter_subset_right) hnot

/-- Isolated-vertex factorization of `exH P l` over `extV P l` (real form of `SCInterpN_seg_bound.lean:908`). -/
private lemma r8_exH_factor {d : ℕ} (P : DirectedProblem V d) (l : List V) (b : V → ℝ)
    (f : Finset V → ℝ) (hf : ∀ I : Finset V, f I = f (I ∩ SCClkRows.extV P l)) :
    ∑ I ∈ indepSets (SCForest.exH P l) univ, (∏ v ∈ I, b v) * f I =
      (∑ K ∈ (univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v) *
        ∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ v ∈ J, b v) * f J := by
  set E := SCClkRows.extV P l
  set O := univ \ E
  have hEO : Disjoint E O := disjoint_sdiff_self_right
  have hU : E ∪ O = univ := union_sdiff_of_subset (subset_univ E)
  have hps : (∑ K ∈ O.powerset, ∏ v ∈ K, b v) * ∑ J ∈ indepSets P.GS E, (∏ v ∈ J, b v) * f J =
      ∑ p ∈ indepSets P.GS E ×ˢ O.powerset, (∏ v ∈ p.1, b v) * (∏ v ∈ p.2, b v) * f p.1 := by
    rw [sum_mul, sum_product_right]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  rw [hps]
  refine sum_bij' (fun I _ => (I ∩ E, I ∩ O)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have hInd := (SCClock.mem_indepSets.1 hI).2
    refine mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨inter_subset_right, ?_⟩,
      mem_powerset.2 inter_subset_right⟩
    intro x hx y hy hadj
    have hxl : x ∉ l.toFinset := (mem_sdiff.1 (mem_inter.1 hx).2).2
    have hyl : y ∉ l.toFinset := (mem_sdiff.1 (mem_inter.1 hy).2).2
    exact hInd x (mem_inter.1 hx).1 y (mem_inter.1 hy).1 ⟨hadj, hxl, hyl⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨hJ, hK⟩
    have hJind := (SCClock.mem_indepSets.1 hJ).2
    have hKO := mem_powerset.1 hK
    refine SCClock.mem_indepSets.2 ⟨subset_univ _, fun x hx y hy hadj => ?_⟩
    have hxE : x ∈ E := mem_sdiff.2 ⟨hadj.1.2.1, hadj.2.1⟩
    have hyE : y ∈ E := mem_sdiff.2 ⟨hadj.1.2.2, hadj.2.2⟩
    have hxJ : x ∈ p.1 := by
      rcases mem_union.1 hx with h | h
      · exact h
      · exact absurd hxE (disjoint_left.1 hEO.symm (hKO h))
    have hyJ : y ∈ p.1 := by
      rcases mem_union.1 hy with h | h
      · exact h
      · exact absurd hyE (disjoint_left.1 hEO.symm (hKO h))
    exact hJind x hxJ y hyJ hadj.1
  · intro I _
    rw [← inter_union_distrib_left, hU, inter_univ]
  · intro p hp
    rcases mem_product.1 hp with ⟨hJ, hK⟩
    have hJE := (SCClock.mem_indepSets.1 hJ).1
    have hKO := mem_powerset.1 hK
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxE⟩
        · exact hx
        · exact absurd hxE (disjoint_left.1 hEO.symm (hKO hx))
      · intro hx; exact ⟨Or.inl hx, hJE hx⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxO⟩
        · exact absurd (hJE hx) (disjoint_left.1 hEO.symm hxO)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hKO hx⟩
  · intro I _
    have hdisj : Disjoint (I ∩ E) (I ∩ O) := hEO.mono inter_subset_right inter_subset_right
    have hunion : I = (I ∩ E) ∪ (I ∩ O) := by
      rw [← inter_union_distrib_left, hU, inter_univ]
    conv_lhs => rw [hunion, prod_union hdisj]
    rw [← hunion, hf I]

/-- The occupancy of a root under `hcE (exH P l) b univ` equals `hcOcc P.GS b (extV P l)`. -/
private lemma r8_hcE_exH_occ {d : ℕ} (P : DirectedProblem V d) (l : List V) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) {i : V} (hi : i ∈ SCForest.exX P l) :
    SCClock.hcE (SCForest.exH P l) b univ (SCClock.occ i) =
      SCClock.hcOcc P.GS b (SCClkRows.extV P l) i := by
  have hiE : i ∈ SCClkRows.extV P l := by
    have h : i ∉ l.toFinset ∧ ∃ v ∈ l.toFinset, P.GS.Adj v i := by
      simpa [SCForest.exX, SCForest.extRoots] using hi
    obtain ⟨hil, v, -, hvi⟩ := h
    have hvi' : P.G.Adj v i ∧ v ∈ P.S ∧ i ∈ P.S := hvi
    exact mem_sdiff.2 ⟨hvi'.2.2, hil⟩
  have hocc : ∀ I : Finset V, SCClock.occ i I = SCClock.occ i (I ∩ SCClkRows.extV P l) := by
    intro I; unfold SCClock.occ; simp [hiE]
  have h1 := r8_exH_factor P l b (SCClock.occ i) hocc
  have h0 := r8_exH_factor P l b (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at h0
  have hKpos : 0 < ∑ K ∈ (univ \ SCClkRows.extV P l).powerset, ∏ v ∈ K, b v := by
    have := single_le_sum (f := fun K : Finset V => ∏ v ∈ K, b v)
      (fun K _ => prod_nonneg fun v _ => hb v) (empty_mem_powerset (univ \ SCClkRows.extV P l))
    simp only [prod_empty] at this
    linarith
  unfold SCClock.hcOcc SCClock.hcE SCClock.Zw
  rw [h1, h0, mul_div_mul_left _ _ hKpos.ne']

end helpers

/-! ## §2. Real positivity of `Fw` and the tilt identity -/

section fw

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- `0 ≤ rootAct d y` for `y ∈ [0, 1]` (`SCArmsDefs.lean:87`). -/
private lemma r8_rootAct_nonneg {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ SCArms.rootAct d y := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold SCArms.rootAct
  have : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
  exact div_nonneg (mul_nonneg (lamc_pos hd).le (by linarith)) (by linarith)

/-- `0 ≤ extAct d X x` for labels in `[0, 1]` on `X` (`SCArmsDefs.lean:102`). -/
private lemma r8_extAct_nonneg {d : ℕ} (hd : 2 ≤ d) {x : V → ℝ}
    (hx : ∀ v ∈ X, 0 ≤ x v ∧ x v ≤ 1) (v : V) : 0 ≤ SCArms.extAct d X x v := by
  unfold SCArms.extAct
  split_ifs with hv
  · exact r8_rootAct_nonneg hd (hx v hv).1 (hx v hv).2
  · exact (lamc_pos hd).le

/-- `0 < ellR d y b` for `y ∈ [0, 1)`. -/
private lemma r8_ellR_pos {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (b : Bool) :
    0 < ellR d y b := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold ellR SCSparse.xSpin
  cases b
  · have : 0 ≤ y * (1 / ((d : ℝ) - 1)) := mul_nonneg h0 (by positivity)
    simp only [Bool.false_eq_true, if_false]; linarith
  · simp only [if_true]; linarith

/-- `0 ≤ ellR d y b` for `y ∈ [0, 1]`, and `0 < ellR d y false`. -/
private lemma r8_ellR_nonneg {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (∀ b : Bool, 0 ≤ ellR d y b) ∧ 0 < ellR d y false := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hf : 0 < ellR d y false := by
    unfold ellR SCSparse.xSpin
    have : 0 ≤ y * (1 / ((d : ℝ) - 1)) := mul_nonneg h0 (by positivity)
    simp only [Bool.false_eq_true, if_false]; linarith
  refine ⟨fun b => ?_, hf⟩
  cases b
  · exact hf.le
  · unfold ellR SCSparse.xSpin; simp only [if_true]; linarith

private lemma r8_ellC_eq (d : ℕ) (y : ℝ) (b : Bool) :
    SCSparse.ellC d (y : ℂ) b = ((ellR d y b : ℝ) : ℂ) := by
  simp [SCSparse.ellC, ellR]

/-- `fNum (cl x)` is a positive real on `[0, 1]^Y` (adapted from `SCInterpN_seg_bound.lean:341`). -/
private lemma r8_fNum_real {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ SCSparse.fNum H X d u Y D ω (SCSparse.cl x) = (r : ℂ) := by
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, SCArms.extAct d X u v) *
      ∏ i ∈ Y, ellR d (x i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J := SCClock.empty_mem_indepSets J
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR d (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [prod_empty, one_mul]
      refine prod_pos fun i hi => ?_
      simp only [notMem_empty, decide_false]
      exact div_pos (r8_ellR_nonneg hd (hx i hi).1 (hx i hi).2).2
        (r8_ellR_pos hd (hu i hi).1 (hu i hi).2 false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (x i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (prod_nonneg fun v _ => hact v)
        (prod_nonneg fun i hi => div_nonneg ((r8_ellR_nonneg hd (hx i hi).1 (hx i hi).2).1 _)
          (r8_ellR_pos hd (hu i hi).1 (hu i hi).2 _).le)
    exact lt_of_lt_of_le hterm_pos (single_le_sum hterm_nn h0)
  · unfold SCSparse.fNum
    rw [hr_def]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [SCSparse.cl, r8_ellC_eq]

/-- `Fw (cl x)` is a nonnegative real for real labels `x ∈ [0, 1]^Y`. -/
private lemma r8_Fw_re_nonneg {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ (SCSparse.Fw H X d u Y D ω (SCSparse.cl x)).re := by
  obtain ⟨ru, hru, hfu⟩ := r8_fNum_real H X hd u Y D ω hact hu u
    (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩)
  obtain ⟨rx, hrx, hfx⟩ := r8_fNum_real H X hd u Y D ω hact hu x hx
  unfold SCSparse.Fw
  rw [hfx, hfu, ← Complex.ofReal_div, Complex.ofReal_re]
  exact (div_pos hrx hru).le

/-- Per-configuration tilt `∏_I act_u · ∏_Y ℓ_x/ℓ_u = (∏_Y ℓ_x(0)/ℓ_u(0)) · ∏_I act_x`. -/
private lemma r8_perJ_tilt {d : ℕ} (hd : 2 ≤ d) {Y : Finset V} (hYX : Y ⊆ X) {u x : V → ℝ}
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (hx : ∀ i ∈ Y, 0 ≤ x i)
    (hxu : ∀ v, v ∉ Y → x v = u v) (I : Finset V) :
    (∏ v ∈ I, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (x i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) =
      (∏ i ∈ Y, ellR d (x i) false / ellR d (u i) false) * ∏ v ∈ I, SCArms.extAct d X x v := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [← Fintype.prod_ite_mem I, ← Fintype.prod_ite_mem Y, ← Fintype.prod_ite_mem Y,
    ← Fintype.prod_ite_mem I, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hvY : v ∈ Y
  · have hvX := hYX hvY
    have hu0 := (hu v hvY).1
    have hu1 := (hu v hvY).2
    have hx0 := hx v hvY
    simp only [hvY, if_true]
    by_cases hvI : v ∈ I
    · simp only [hvI, if_true, decide_true]
      unfold SCArms.extAct SCArms.rootAct ellR SCSparse.xSpin
      simp only [hvX, if_true, Bool.false_eq_true, if_false]
      have h1 : (1 : ℝ) - u v ≠ 0 := by linarith
      have h2 : (1 : ℝ) + u v / ((d : ℝ) - 1) ≠ 0 := by
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg hu0 hd1.le; linarith
      have h3 : (1 : ℝ) + x v / ((d : ℝ) - 1) ≠ 0 := by
        have : 0 ≤ x v / ((d : ℝ) - 1) := div_nonneg hx0 hd1.le; linarith
      have e1 : ∀ y : ℝ, (1 : ℝ) + y * (-1) = 1 - y := fun y => by ring
      have e2 : ∀ y : ℝ, (1 : ℝ) + y * (1 / ((d : ℝ) - 1)) = 1 + y / ((d : ℝ) - 1) :=
        fun y => by ring
      simp only [e1, e2]
      field_simp
    · simp only [hvI, if_false, decide_false, one_mul, mul_one]
  · simp only [hvY, if_false, mul_one, one_mul]
    by_cases hvI : v ∈ I
    · simp only [hvI, if_true]
      unfold SCArms.extAct
      rw [hxu v hvY]
    · simp only [hvI, if_false]

/-- Tilt identity `E_ν[F_ω(x) g(ω)] = κ E_{π_x}[g(σ ∩ D)]`, `κ ≥ 0` (`chain.md:107`, `FwCondStmt`). -/
private lemma r8_nuExp_tilt {d : ℕ} (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) {Y D : Finset V} (hYX : Y ⊆ X) (hFar : SCSparse.FarFromD H D Y)
    {u x : V → ℝ} (hu : ∀ v ∈ X, 0 ≤ u v ∧ u v < 1) (hx : ∀ v ∈ X, 0 ≤ x v ∧ x v ≤ 1)
    (hxu : ∀ v, v ∉ Y → x v = u v) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ g : Finset V → ℝ,
      nuExp H X d u D (fun ω => (SCSparse.Fw H X d u Y D ω (SCSparse.cl x)).re * g ω) =
        κ * SCClock.hcE H (SCArms.extAct d X x) univ (fun J => g (J ∩ D)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hactu : ∀ v, 0 ≤ SCArms.extAct d X u v :=
    r8_extAct_nonneg X hd (fun v hv => ⟨(hu v hv).1, (hu v hv).2.le⟩)
  have hactx : ∀ v, 0 ≤ SCArms.extAct d X x v := r8_extAct_nonneg X hd hx
  have huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := fun i hi => hu i (hYX hi)
  have hposY : ∀ i ∈ Y, 0 < SCArms.extAct d X u i := by
    intro i hi
    unfold SCArms.extAct SCArms.rootAct
    rw [if_pos (hYX hi)]
    have h0 := (huY i hi).1
    have h1 := (huY i hi).2
    have : 0 ≤ u i / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    exact div_pos (mul_pos (lamc_pos hd) (by linarith)) (by linarith)
  set K : ℝ := ∏ i ∈ Y, ellR d (x i) false / ellR d (u i) false with hK_def
  have hK : 0 ≤ K := prod_nonneg fun i hi =>
    div_nonneg (r8_ellR_nonneg hd (hx i (hYX hi)).1 (hx i (hYX hi)).2).2.le
      (r8_ellR_pos hd (huY i hi).1 (huY i hi).2 false).le
  set Zu := SCClock.Zw H (SCArms.extAct d X u) univ
  set Zx := SCClock.Zw H (SCArms.extAct d X x) univ
  have hZu : 0 < Zu := SCClock.Zw_pos hactu univ
  have hZx : 0 < Zx := SCClock.Zw_pos hactx univ
  set Sx : Finset V → ℝ := fun ω => ∑ J ∈ indepSets H univ,
    if J ∩ D = ω then ∏ v ∈ J, SCArms.extAct d X x v else 0
  have hkey : ∀ ω ∈ D.powerset, nuLaw H X d u D ω * (SCSparse.Fw H X d u Y D ω (SCSparse.cl x)).re =
      K * Sx ω / Zu := by
    intro ω hω
    have hωD : ω ⊆ D := mem_powerset.1 hω
    have hc := H_fwc V H X u Y D hactu hposY huY hFar ω hωD (SCSparse.cl x)
    have hc' := congrArg Complex.re hc
    rw [Complex.re_mul_ofReal] at hc'
    have hL : ∑ I ∈ indepSets H univ, (if I ∩ D = ω then
          ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ) *
            ∏ i ∈ Y, SCSparse.ellC d (SCSparse.cl x i) (decide (i ∈ I)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) else 0) =
        ((K * Sx ω : ℝ) : ℂ) := by
      rw [show K * Sx ω = ∑ J ∈ indepSets H univ,
          (if J ∩ D = ω then K * ∏ v ∈ J, SCArms.extAct d X x v else 0) by
        simp only [Sx, mul_sum, mul_ite, mul_zero]]
      push_cast
      refine sum_congr rfl fun I _ => ?_
      split_ifs with hI
      · have ht := r8_perJ_tilt X hd hYX huY (fun i hi => (hx i (hYX hi)).1) hxu I
        rw [← ht]
        push_cast
        congr 1
        refine prod_congr rfl fun i _ => ?_
        simp only [SCSparse.cl, r8_ellC_eq]
      · rfl
    rw [hL, Complex.ofReal_re] at hc'
    have hnu : nuLaw H X d u D ω =
        (∑ I ∈ indepSets H univ, if I ∩ D = ω then ∏ v ∈ I, SCArms.extAct d X u v else 0) / Zu := by
      unfold nuLaw SCClock.hcE
      congr 1
      refine sum_congr rfl fun I _ => ?_
      by_cases hI : I ∩ D = ω <;> simp [hI]
    rw [hnu, hc']
    field_simp
  refine ⟨K * Zx / Zu, by positivity, fun g => ?_⟩
  have hsum : ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
        ((SCSparse.Fw H X d u Y D ω (SCSparse.cl x)).re * g ω) =
      ∑ ω ∈ D.powerset, (K / Zu) * (Sx ω * g ω) := by
    refine sum_congr rfl fun ω hω => ?_
    rw [← mul_assoc, hkey ω hω]
    ring
  unfold nuExp
  rw [hsum, ← mul_sum, r8_collapse (indepSets H univ) D.powerset D rfl _ g]
  have hE : ∑ J ∈ indepSets H univ, (∏ v ∈ J, SCArms.extAct d X x v) * g (J ∩ D) =
      Zx * SCClock.hcE H (SCArms.extAct d X x) univ (fun J => g (J ∩ D)) := by
    unfold SCClock.hcE
    change _ = Zx * (_ / Zx)
    field_simp
  rw [hE]
  ring

end fw

/-! ## §3. Conditional Jensen, tower identity, and elementary bounds -/

section jensen

/-- Conditional Jensen and tower for `Mbar` under the active law (`chain.md:142`). -/
private lemma r8_jensen_tower {ι β : Type*} [Fintype ι] (Ω : Finset β) (ν : β → ℝ) (s : ι → ℝ)
    (F M : ι → β → ℝ) (G : ι → ℝ) (c : ℝ)
    (hν : ∀ ω ∈ Ω, 0 ≤ ν ω) (hs : ∀ I, 0 ≤ s I) (hF : ∀ I, ∀ ω ∈ Ω, 0 ≤ F I ω)
    (hG : ∀ I, ∑ ω ∈ Ω, ν ω * (F I ω * Real.exp (c * M I ω)) ≤ G I * ∑ ω ∈ Ω, ν ω * F I ω) :
    ∑ ω ∈ Ω, ν ω * ((∑ I, s I * F I ω) *
        Real.exp (c * ∑ I, (s I * F I ω / ∑ I', s I' * F I' ω) * M I ω)) ≤
      ∑ I, s I * G I * ∑ ω ∈ Ω, ν ω * F I ω := by
  have hpt : ∀ ω ∈ Ω, (∑ I, s I * F I ω) *
        Real.exp (c * ∑ I, (s I * F I ω / ∑ I', s I' * F I' ω) * M I ω) ≤
      ∑ I, s I * (F I ω * Real.exp (c * M I ω)) := by
    intro ω hω
    set J := ∑ I, s I * F I ω
    have hJ : 0 ≤ J := sum_nonneg fun I _ => mul_nonneg (hs I) (hF I ω hω)
    rcases hJ.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact sum_nonneg fun I _ => mul_nonneg (hs I) (mul_nonneg (hF I ω hω) (Real.exp_pos _).le)
    · have hw0 : ∀ I ∈ (univ : Finset ι), 0 ≤ s I * F I ω / J := fun I _ =>
        div_nonneg (mul_nonneg (hs I) (hF I ω hω)) hpos.le
      have hw1 : ∑ I, s I * F I ω / J = 1 := by rw [← sum_div, div_self hpos.ne']
      have hj := convexOn_exp.map_sum_le hw0 hw1 (p := fun I => c * M I ω)
        (fun I _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hj
      have e : c * ∑ I, s I * F I ω / J * M I ω = ∑ I, s I * F I ω / J * (c * M I ω) := by
        rw [mul_sum]; exact sum_congr rfl fun I _ => by ring
      rw [e]
      calc J * Real.exp (∑ I, s I * F I ω / J * (c * M I ω))
          ≤ J * ∑ I, s I * F I ω / J * Real.exp (c * M I ω) :=
            mul_le_mul_of_nonneg_left hj hpos.le
        _ = ∑ I, s I * (F I ω * Real.exp (c * M I ω)) := by
            rw [mul_sum]; refine sum_congr rfl fun I _ => ?_; field_simp
  calc ∑ ω ∈ Ω, ν ω * ((∑ I, s I * F I ω) *
        Real.exp (c * ∑ I, (s I * F I ω / ∑ I', s I' * F I' ω) * M I ω))
      ≤ ∑ ω ∈ Ω, ν ω * ∑ I, s I * (F I ω * Real.exp (c * M I ω)) :=
        sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpt ω hω) (hν ω hω)
    _ = ∑ I, s I * ∑ ω ∈ Ω, ν ω * (F I ω * Real.exp (c * M I ω)) := by
        simp_rw [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun I _ => sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ I, s I * (G I * ∑ ω ∈ Ω, ν ω * F I ω) :=
        sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hG I) (hs I)
    _ = _ := sum_congr rfl fun I _ => by ring

/-- `e^{x+y} ≤ (e^{2x} + e^{2y})/2`. -/
private lemma r8_exp_add_le (x y : ℝ) :
    Real.exp (x + y) ≤ (Real.exp (2 * x) + Real.exp (2 * y)) / 2 := by
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add, h1, h2]
  nlinarith [sq_nonneg (Real.exp x - Real.exp y)]

/-- Additivity of the hard-core expectation. -/
private lemma r8_hcE_add {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (f g : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => f J + g J) = SCClock.hcE G b T f + SCClock.hcE G b T g := by
  unfold SCClock.hcE
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun J _ => by ring

/-- `(p - c)² ≤ 2 (m - p)² + 2 (c - m)²`. -/
private lemma r8_sq_split (p c m : ℝ) : (p - c) ^ 2 ≤ 2 * (m - p) ^ 2 + 2 * (c - m) ^ 2 := by
  nlinarith [sq_nonneg (m - p - (c - m))]

/-- Root activities in the `P3` window: `rootAct d y ∈ [λ_c a / 2, λ_c]` for `y ∈ [0, 1 - a]`. -/
private lemma r8_rootAct_window {d : ℕ} (hd : 2 ≤ d) {a y : ℝ} (ha : 0 < a) (h0 : 0 ≤ y)
    (h1 : y ≤ 1 - a) : lamc d * a / 2 ≤ SCArms.rootAct d y ∧ SCArms.rootAct d y ≤ lamc d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hl := lamc_pos hd
  have hq0 : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 (by linarith)
  have hq1 : y / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hden : 0 < 1 + y / ((d : ℝ) - 1) := by linarith
  unfold SCArms.rootAct
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hq1 hl.le]
  · rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hl.le hq0]

/-- Pointwise bound of `M(I, ω)` from `g_i = (p − c_i)/q` and a Hessian bound (`chain.md:140`). -/
private lemma r8_Mact_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y D : Finset V)
    (kFun : V → ℕ) {t : ℕ} (I : Fin t → Bool) (ω : Finset V) (Xs : Finset V) (c m : V → ℝ)
    (B C4 : ℝ) (hYI : activeY Y kFun I ⊆ Xs)
    (hgrad : ∀ i ∈ activeY Y kFun I,
      SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
          (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I)) = (((pd d - c i) / qd d : ℝ) : ℂ))
    (hhess : ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i,
        pd d ^ idxDist (kFun i) (kFun j) *
          ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j
            (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ ≤ C4 * B) :
    Mact H X d u Y D kFun I ω ≤
      2 / qd d ^ 2 * ∑ i ∈ activeY Y kFun I, (m i - pd d) ^ 2 +
        2 / qd d ^ 2 * ∑ i ∈ Xs, (c i - m i) ^ 2 + C4 * B := by
  have hq := qd_pos hd
  have hg : ∑ i ∈ activeY Y kFun I, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
        (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ ^ 2 ≤
      2 / qd d ^ 2 * ∑ i ∈ activeY Y kFun I, (m i - pd d) ^ 2 +
        2 / qd d ^ 2 * ∑ i ∈ Xs, (c i - m i) ^ 2 := by
    calc ∑ i ∈ activeY Y kFun I, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
          (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ ^ 2
        = ∑ i ∈ activeY Y kFun I, (pd d - c i) ^ 2 / qd d ^ 2 :=
          sum_congr rfl fun i hi => by
            rw [hgrad i hi, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      _ ≤ ∑ i ∈ activeY Y kFun I,
            (2 / qd d ^ 2 * (m i - pd d) ^ 2 + 2 / qd d ^ 2 * (c i - m i) ^ 2) :=
          sum_le_sum fun i _ => by
            have e : 2 / qd d ^ 2 * (m i - pd d) ^ 2 + 2 / qd d ^ 2 * (c i - m i) ^ 2 =
                (2 * (m i - pd d) ^ 2 + 2 * (c i - m i) ^ 2) / qd d ^ 2 := by ring
            rw [e]
            exact div_le_div_of_nonneg_right (r8_sq_split _ _ _) (by positivity)
      _ = 2 / qd d ^ 2 * ∑ i ∈ activeY Y kFun I, (m i - pd d) ^ 2 +
            2 / qd d ^ 2 * ∑ i ∈ activeY Y kFun I, (c i - m i) ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 / qd d ^ 2 * ∑ i ∈ activeY Y kFun I, (m i - pd d) ^ 2 +
            2 / qd d ^ 2 * ∑ i ∈ Xs, (c i - m i) ^ 2 := by
          have := sum_le_sum_of_subset_of_nonneg hYI (fun i _ _ => sq_nonneg (c i - m i))
          have h2 : 0 ≤ 2 / qd d ^ 2 := by positivity
          nlinarith
  have e : Mact H X d u Y D kFun I ω =
      (∑ i ∈ activeY Y kFun I, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
        (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ ^ 2) +
      ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i,
        pd d ^ idxDist (kFun i) (kFun j) *
          ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j
            (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ := rfl
  rw [e]
  linarith

end jensen

/-! ## §4. Omission count and bias charge (restated from `CompT4Lemmas.lean:295, 343`) -/

section counts

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `|X ∖ retainRoots| ≤ b_*`, since `nExc ≥ |X ∖ ordRoots|` (`SCInterpDefs.lean:146`). -/
private lemma r8_card_sdiff_le_bStar {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      bStar P w par m := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
        (SCInterp.ordRoots P w \ retainRoots P w par m) := by
    intro x hx
    rw [mem_sdiff] at hx
    by_cases hxO : x ∈ SCInterp.ordRoots P w
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxO, hx.2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx.1, hxO⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
      SCInterp.nExc P w := Nat.le_add_left _ _
  have h3 : (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card ≤
      SCInterp.nExc P w + (SCInterp.ordRoots P w \ retainRoots P w par m).card := by
    omega
  have h4 : ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) := by
    exact_mod_cast h3
  unfold bStar
  linarith

/-- `0 ≤ biasCharge` (`AHBias.lean:103`). -/
private lemma r8_biasCharge_nonneg {t : ℕ} (w : Word d t) : 0 ≤ AH.biasCharge P t w := by
  unfold AH.biasCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  split
  · exact AH.vertexCost_nonneg P _
  · exact le_rfl

end counts

/-! ## §5. The node -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 18 (`proof/chain.md:130–142`): `(R8)` active exponential moment `log E_{ν_a} e^{c Mbar} ≤ C Z_0`. -/
theorem r8_active_M_proof (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_fid : FwActiveIdStmt d) (H_r7 : R7ActiveBiasStmt d) (H_core : SCSparse.SparseCoreStmt d)
    (H_fwc : SCSparse.FwCondStmt d) (H_P3 : SCInterp.P3Stmt d) : R8ActiveMStmt d := by
  intro a ha
  have hp0 : p0 d < 1 := p0_lt_one (by omega)
  set a' := min a (1 - p0 d) with ha'_def
  have ha' : 0 < a' := lt_min ha (by linarith)
  have hl := lamc_pos hd
  obtain ⟨Lc, hLc⟩ := H_core a' ha'
  obtain ⟨Lp, hLp⟩ := H_P3 (lamc d * a' / 2) (by positivity)
  obtain ⟨c7, C7, cZ7, CZ7, hc7, hC7, hcZ7, h7⟩ := H_r7 a ha
  refine ⟨max Lc Lp, fun L hL => ?_⟩
  obtain ⟨τ, cc, C1c, c', C3, Cc, C4, κ, hτ, hcc, hc', hC3, hCc, hC4, hκ, hcore⟩ :=
    hLc L (le_of_max_le_left hL)
  obtain ⟨cP, CP, cP1, CP1, hcP, hCP, hcP1, hP3⟩ := hLp L (le_of_max_le_right hL)
  have hq := qd_pos hd
  set A : ℝ := 2 / qd d ^ 2 with hA_def
  have hA : 0 < A := by positivity
  set c8 : ℝ := min (c7 / A) (min (cP / (2 * A)) (c' / (2 * (C4 + 1)))) with hc8_def
  have hc8 : 0 < c8 := lt_min (div_pos hc7 hA) (lt_min (by positivity) (by positivity))
  have hc8a : c8 * A ≤ c7 := by
    have : c8 ≤ c7 / A := min_le_left _ _
    rwa [le_div_iff₀ hA] at this
  have hc8b : 2 * (c8 * A) ≤ cP := by
    have : c8 ≤ cP / (2 * A) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hc8c : 2 * (c8 * C4) ≤ c' := by
    have : c8 ≤ c' / (2 * (C4 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨c8, CP + C3 + C7, min (min cc cP1 / 2) cZ7 / 2, max (max C1c CP1) CZ7, hc8,
    by positivity, half_pos (lt_min (half_pos (lt_min hcc hcP1)) hcZ7), ?_⟩
  intro V _ _ P n hn hcard t
  obtain ⟨Zc, hZc, hZcW⟩ := hcore V P n hn t
  obtain ⟨ZP, hZP, hZPW⟩ := hP3 V P n hn t
  obtain ⟨Z7, hZ7, hZ7W⟩ := h7 V P n hn hcard t
  refine ⟨fun w => Zc w + ZP w + Z7 w,
    SCForest.isCharge_add (half_pos (lt_min hcc hcP1)) hcZ7
      (SCForest.isCharge_add hcc hcP1 hZc hZP) hZ7, ?_⟩
  intro w hw par m hpar l H X D Y u hu
  have hbl : P.bareLiveP t w := P.sdl_bareLive_of_live w hw
  have hpre : SCGreen.wpre w t le_rfl = w := SCInterp.wpre_self w
  have hwpre : P.bareLiveP t (SCGreen.wpre w t le_rfl) := by rwa [hpre]
  have hret := H_ret V P w par m L a u
  have hYX : Y ⊆ X := hret.2.1
  have hYord : Y ⊆ SCInterp.ordRoots P w := hret.1
  have hFar : SCSparse.FarFromD H D Y := hret.2.2.2.1
  have hown := H_own V P w hbl
  have hAsg : SCForest.IsAssignment P.GS (SCGreen.barePath P w).toFinset
      (SCForest.exX P (SCGreen.barePath P w)) (ownerAsg P w) := hown.2.2.2.2.1
  have hLag : ∀ i ∈ SCInterp.ordRoots P w, ∀ j ∈ SCInterp.ordRoots P w,
      SCSparse.lagD (SCGreen.barePath P w) (ownerAsg P w) i j =
        idxDist (ownerIdxNat P w i) (ownerIdxNat P w j) := hown.2.2.2.2.2.2.2.1
  have huX : ∀ v ∈ X, 0 ≤ u v ∧ u v < 1 := by
    intro v hv
    by_cases hvY : v ∈ Y
    · rw [hu.1 v hvY]; exact ⟨(p0_pos d).le, hp0⟩
    · have h := hu.2 v (mem_sdiff.2 ⟨hv, hvY⟩); exact ⟨h.1, by linarith⟩
  have huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := fun i hi => huX i (hYX hi)
  have hactu : ∀ v, 0 ≤ SCArms.extAct d X u v :=
    r8_extAct_nonneg X hd (fun v hv => ⟨(huX v hv).1, (huX v hv).2.le⟩)
  have hLabI : ∀ I : Fin t → Bool, SCArms.LabelsAdm a' X (activeY Y (ownerIdxNat P w) I) Y
      (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) := fun I =>
    (H_fid V H X Y D ∅ a u (ownerIdxNat P w) I ha hYX hFar hu).1
  have hwin : ∀ I : Fin t → Bool, ∀ v ∈ X,
      (0 ≤ chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v ∧
        chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v ≤ 1 - a') ∨
      chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v = 1 := by
    intro I v hv
    obtain ⟨hL1, hL2, hL3⟩ := hLabI I
    by_cases hvI : v ∈ activeY Y (ownerIdxNat P w) I
    · exact Or.inl (hL1 v hvI)
    · by_cases hvY : v ∈ Y
      · exact Or.inr (hL2 v (mem_sdiff.2 ⟨hvY, hvI⟩))
      · exact hL3 v (mem_sdiff.2 ⟨hv, hvY⟩)
  have hyX : ∀ I : Fin t → Bool, ∀ v ∈ X,
      0 ≤ chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v ∧
        chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v ≤ 1 := by
    intro I v hv
    rcases hwin I v hv with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · rw [h]; exact ⟨zero_le_one, le_rfl⟩
  have hyu : ∀ I : Fin t → Bool, ∀ v, v ∉ Y →
      chainY d u Y (ownerIdxNat P w) (fun _ => 1) I v = u v := by
    intro I v hv; unfold chainY; simp [hv]
  choose κI hκI htI using fun I : Fin t → Bool =>
    r8_nuExp_tilt hd H_fwc H X hYX hFar huX (hyX I) (hyu I)
  have hcard0 : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
  have hZc1 : 1 ≤ Zc w := hZc.1 w
  have hZP1 : 1 ≤ ZP w := hZP.1 w
  have hZ71 : 1 ≤ Z7 w := hZ7.1 w
  set Kc : ℝ := CP * ZP w + C3 * (Zc w + ((X \ Y).card : ℝ)) with hKc_def
  have hperI : ∀ I : Fin t → Bool,
      SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
          (fun J => Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D))) ≤
        Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) := by
    intro I
    have hb : ∀ v, 0 ≤ SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v :=
      r8_extAct_nonneg X hd (hyX I)
    have hYIY : activeY Y (ownerIdxNat P w) I ⊆ Y := filter_subset _ _
    obtain ⟨B, hB1, hB3, hBω⟩ := hZcW w t le_rfl hwpre par (by rw [hpre]; exact hpar)
      (activeY Y (ownerIdxNat P w) I) Y hYIY (by rw [hpre]; exact hYX)
      (by rw [hpre]; exact fun i hi => hFar i (hYIY hi))
      (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) (by rw [hpre]; exact hLabI I)
    rw [hpre] at hB1 hB3 hBω
    have hbX : ∀ v ∈ X,
        SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v = 0 ∨
          (lamc d * a' / 2 ≤ SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v ∧
            SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v ≤ lamc d) := by
      intro v hv
      unfold SCArms.extAct
      rw [if_pos hv]
      rcases hwin I v hv with h | h
      · exact Or.inr (r8_rootAct_window hd ha' h.1 h.2)
      · left; rw [h]; unfold SCArms.rootAct; simp
    have hbnX : ∀ v ∉ X,
        SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v = lamc d := by
      intro v hv; unfold SCArms.extAct; rw [if_neg hv]
    have hP := hZPW w t le_rfl hwpre par (by rw [hpre]; exact hpar)
      (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))
      (by rw [hpre]; exact hbX) (by rw [hpre]; exact hbnX)
    rw [hpre] at hP
    have pd_eq : pd d = ((d : ℝ))⁻¹ := by unfold pd; exact one_div _
    have hpt : ∀ J ∈ indepSets H univ,
        Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D)) ≤
          Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
            (Real.exp (cP * ∑ i ∈ X, (SCInterp.condOcc H
                (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i -
              SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
                (SCClock.occ i)) ^ 2) +
              Real.exp (c' * B (J ∩ D))) := by
      intro J hJ
      have hωD : J ∩ D ⊆ D := inter_subset_right
      have hωind : IsIndep H (J ∩ D) := fun x hx y hy =>
        (SCClock.mem_indepSets.1 hJ).2 x (inter_subset_left hx) y (inter_subset_left hy)
      have hfid := H_fid V H X Y D (J ∩ D) a u (ownerIdxNat P w) I ha hYX hFar hu
      have hgrad : ∀ i ∈ activeY Y (ownerIdxNat P w) I,
          SCSparse.gradLog (SCSparse.Fw H X d u Y D (J ∩ D)) i
              (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) =
            (((pd d - SCInterp.condOcc H
                (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i) /
              qd d : ℝ) : ℂ) := by
        intro i hi
        rw [hfid.2.1 i hi, hfid.2.2.1 hωD hωind i hi]
      have hPE := (hBω (J ∩ D)).2.1 (ownerAsg P w) hAsg
      have hhess : ∑ i ∈ activeY Y (ownerIdxNat P w) I,
          ∑ j ∈ (activeY Y (ownerIdxNat P w) I).erase i,
            pd d ^ idxDist (ownerIdxNat P w i) (ownerIdxNat P w j) *
              ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D (J ∩ D)) i j
                (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))‖ ≤
            C4 * B (J ∩ D) := by
        refine (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_).trans_le hPE
        have hj' := mem_of_mem_erase hj
        rw [hfid.2.2.2 i hi j hj', ← hLag i (hYord (hYIY hi)) j (hYord (hYIY hj')), pd_eq]
      have hM := r8_Mact_le H X hd u Y D (ownerIdxNat P w) I (J ∩ D) X
        (fun i => SCInterp.condOcc H
          (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i)
        (fun i => SCClock.hcE H
          (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ (SCClock.occ i))
        (B (J ∩ D)) C4 (hYIY.trans hYX) hgrad hhess
      have hbias_eq : ∑ i ∈ activeY Y (ownerIdxNat P w) I, (SCClock.hcE H
          (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
            (SCClock.occ i) - pd d) ^ 2 = activeBiasSum P w u Y I := by
        unfold activeBiasSum
        refine sum_congr rfl fun i hi => ?_
        rw [r8_hcE_exH_occ P (SCGreen.barePath P w) hb (hYX (hYIY hi))]
      rw [hbias_eq, ← hA_def] at hM
      set S := ∑ i ∈ X, (SCInterp.condOcc H
          (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i -
        SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
          (SCClock.occ i)) ^ 2 with hS_def
      have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
      have hB0 : 0 ≤ B (J ∩ D) := by
        have h1 := hB1 (J ∩ D)
        have h2 : (0 : ℝ) ≤ ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) :=
          Nat.cast_nonneg _
        linarith
      have hM' : c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D) ≤
          c8 * A * activeBiasSum P w u Y I + (c8 * A * S + c8 * C4 * B (J ∩ D)) := by
        calc c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D)
            ≤ c8 * (A * activeBiasSum P w u Y I + A * S + C4 * B (J ∩ D)) :=
              mul_le_mul_of_nonneg_left hM hc8.le
          _ = _ := by ring
      calc Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D))
          ≤ Real.exp (c8 * A * activeBiasSum P w u Y I + (c8 * A * S + c8 * C4 * B (J ∩ D))) :=
            Real.exp_le_exp.2 hM'
        _ = Real.exp (c8 * A * activeBiasSum P w u Y I) *
              Real.exp (c8 * A * S + c8 * C4 * B (J ∩ D)) := Real.exp_add _ _
        _ ≤ Real.exp (c8 * A * activeBiasSum P w u Y I) *
              ((Real.exp (2 * (c8 * A * S)) + Real.exp (2 * (c8 * C4 * B (J ∩ D)))) / 2) :=
            mul_le_mul_of_nonneg_left (r8_exp_add_le _ _) (Real.exp_pos _).le
        _ ≤ Real.exp (c8 * A * activeBiasSum P w u Y I) *
              ((Real.exp (cP * S) + Real.exp (c' * B (J ∩ D))) / 2) := by
            have e1 : Real.exp (2 * (c8 * A * S)) ≤ Real.exp (cP * S) := by
              refine Real.exp_le_exp.2 ?_
              calc 2 * (c8 * A * S) = (2 * (c8 * A)) * S := by ring
                _ ≤ cP * S := mul_le_mul_of_nonneg_right hc8b hS0
            have e2 : Real.exp (2 * (c8 * C4 * B (J ∩ D))) ≤ Real.exp (c' * B (J ∩ D)) := by
              refine Real.exp_le_exp.2 ?_
              calc 2 * (c8 * C4 * B (J ∩ D)) = (2 * (c8 * C4)) * B (J ∩ D) := by ring
                _ ≤ c' * B (J ∩ D) := mul_le_mul_of_nonneg_right hc8c hB0
            have h0 := (Real.exp_pos (c8 * A * activeBiasSum P w u Y I)).le
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (add_le_add e1 e2) zero_le_two) h0
        _ = _ := by ring
    have hE0 : 0 ≤ Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 := by positivity
    calc SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
          (fun J => Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D)))
        ≤ SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
          (fun J => Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
            (Real.exp (cP * ∑ i ∈ X, (SCInterp.condOcc H
                (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i -
              SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
                (SCClock.occ i)) ^ 2) +
              Real.exp (c' * B (J ∩ D)))) := SCN10.hcE_mono hb hpt
      _ = Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
            (SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
              (fun J => Real.exp (cP * ∑ i ∈ X, (SCInterp.condOcc H
                (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i -
              SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
                (SCClock.occ i)) ^ 2)) +
            SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
              (fun J => Real.exp (c' * B (J ∩ D)))) := by
          rw [SCN10.hcE_const_mul, r8_hcE_add]
      _ ≤ Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
            (Real.exp (CP * ZP w) + Real.exp (C3 * (Zc w + ((X \ Y).card : ℝ)))) := by
          have h1 : SCClock.hcE H
              (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
              (fun J => Real.exp (cP * ∑ i ∈ X, (SCInterp.condOcc H
                (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) D (J ∩ D) i -
              SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
                (SCClock.occ i)) ^ 2)) ≤ Real.exp (CP * ZP w) := hP
          have h2 : SCClock.hcE H
              (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I)) univ
              (fun J => Real.exp (c' * B (J ∩ D))) ≤
                Real.exp (C3 * (Zc w + ((X \ Y).card : ℝ))) := hB3
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hE0
      _ ≤ Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) := by
          rw [Real.exp_add]
          have hk1 : CP * ZP w ≤ Kc := by
            have := mul_nonneg hC3 (add_nonneg (by linarith : (0:ℝ) ≤ Zc w) hcard0)
            rw [hKc_def]; linarith
          have hk2 : C3 * (Zc w + ((X \ Y).card : ℝ)) ≤ Kc := by
            have := mul_nonneg hCP (by linarith : (0:ℝ) ≤ ZP w)
            rw [hKc_def]; linarith
          have e1 := Real.exp_le_exp.2 hk1
          have e2 := Real.exp_le_exp.2 hk2
          calc Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
                (Real.exp (CP * ZP w) + Real.exp (C3 * (Zc w + ((X \ Y).card : ℝ))))
              ≤ Real.exp (c8 * A * activeBiasSum P w u Y I) / 2 *
                (Real.exp Kc + Real.exp Kc) := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hE0
            _ = Real.exp (c8 * A * activeBiasSum P w u Y I) * Real.exp Kc := by ring
  have hs : ∀ I, 0 ≤ statLaw d t I := statLaw_nonneg hd t
  have hν : ∀ ω ∈ D.powerset, 0 ≤ nuLaw H X d u D ω := fun ω _ => by
    unfold nuLaw
    exact SCN10.hcE_nonneg hactu (fun J _ => by split_ifs <;> norm_num)
  have hF : ∀ I : Fin t → Bool, ∀ ω ∈ D.powerset,
      0 ≤ (SCSparse.Fw H X d u Y D ω
        (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re :=
    fun I ω _ => r8_Fw_re_nonneg H X hd u Y D ω hactu huY _ (fun i hi => hyX I i (hYX hi))
  have hG : ∀ I : Fin t → Bool,
      ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
          ((SCSparse.Fw H X d u Y D ω
              (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re *
            Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I ω)) ≤
        Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) *
          ∑ ω ∈ D.powerset, nuLaw H X d u D ω *
            (SCSparse.Fw H X d u Y D ω
              (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re := by
    intro I
    have h1 := htI I (fun ω => Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I ω))
    have h2 := htI I (fun _ => 1)
    have hb : ∀ v, 0 ≤ SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I) v :=
      r8_extAct_nonneg X hd (hyX I)
    rw [SCClock.hcE_const hb] at h2
    unfold nuExp at h1 h2
    simp only [mul_one] at h2
    rw [h1, h2]
    calc κI I * SCClock.hcE H (SCArms.extAct d X (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))
          univ (fun J => Real.exp (c8 * Mact H X d u Y D (ownerIdxNat P w) I (J ∩ D)))
        ≤ κI I * Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) :=
          mul_le_mul_of_nonneg_left (hperI I) (hκI I)
      _ = _ := by ring
  have hJT := r8_jensen_tower D.powerset (nuLaw H X d u D) (statLaw d t)
    (fun I ω => (SCSparse.Fw H X d u Y D ω
      (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re)
    (fun I ω => Mact H X d u Y D (ownerIdxNat P w) I ω)
    (fun I => Real.exp (c8 * A * activeBiasSum P w u Y I + Kc)) c8 hν hs hF hG
  have hN : 0 ≤ auxN H X d u Y D (ownerIdxNat P w) t := by
    unfold auxN nuExp Jval statExp
    exact sum_nonneg fun ω hω => mul_nonneg (hν ω hω)
      (sum_nonneg fun I _ => mul_nonneg (hs I) (hF I ω hω))
  have hLawI : ∀ I, 0 ≤ activeLawI H X d u Y D (ownerIdxNat P w) t I := by
    intro I
    unfold activeLawI nuExp
    exact div_nonneg (mul_nonneg (hs I) (sum_nonneg fun ω hω => mul_nonneg (hν ω hω) (hF I ω hω)))
      hN
  have hDI : ∀ I, 0 ≤ activeBiasSum P w u Y I := fun I => by
    unfold activeBiasSum
    exact sum_nonneg fun _ _ => sq_nonneg _
  set X0 := nuActExp H X d u Y D (ownerIdxNat P w) t
    (fun ω => Real.exp (c8 * Mbar H X d u Y D (ownerIdxNat P w) t ω)) with hX0_def
  set A7 := activeExpI H X d u Y D (ownerIdxNat P w) t
    (fun I => Real.exp (c7 * activeBiasSum P w u Y I)) with hA7_def
  have hX0_le : X0 ≤ Real.exp Kc * A7 := by
    have step1 : X0 ≤ (∑ I, statLaw d t I * Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) *
        ∑ ω ∈ D.powerset, nuLaw H X d u D ω * (SCSparse.Fw H X d u Y D ω
          (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re) /
        auxN H X d u Y D (ownerIdxNat P w) t :=
      div_le_div_of_nonneg_right hJT hN
    have step2 : (∑ I, statLaw d t I * Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) *
        ∑ ω ∈ D.powerset, nuLaw H X d u D ω * (SCSparse.Fw H X d u Y D ω
          (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re) /
        auxN H X d u Y D (ownerIdxNat P w) t =
        ∑ I, activeLawI H X d u Y D (ownerIdxNat P w) t I *
          Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) := by
      unfold activeLawI nuExp
      rw [sum_div]
      exact sum_congr rfl fun I _ => by ring
    have step3 : ∑ I, activeLawI H X d u Y D (ownerIdxNat P w) t I *
          Real.exp (c8 * A * activeBiasSum P w u Y I + Kc) ≤ Real.exp Kc * A7 := by
      rw [hA7_def]
      unfold activeExpI
      rw [mul_sum]
      refine sum_le_sum fun I _ => ?_
      rw [Real.exp_add]
      have : Real.exp (c8 * A * activeBiasSum P w u Y I) ≤
          Real.exp (c7 * activeBiasSum P w u Y I) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc8a (hDI I))
      have hl0 := hLawI I
      have hk0 := (Real.exp_pos Kc).le
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hl0 hk0)]
    linarith
  have h7b : Real.log A7 ≤ C7 * (Z7 w + bStar P w par m + biasCharge P t w) :=
    hZ7W w hw par L m hpar u hu
  have hX0_nn : 0 ≤ X0 := by
    rw [hX0_def]
    unfold nuActExp
    refine div_nonneg ?_ hN
    unfold nuExp Jval statExp
    exact sum_nonneg fun ω hω => mul_nonneg (hν ω hω) (mul_nonneg
      (sum_nonneg fun I _ => mul_nonneg (hs I) (hF I ω hω)) (Real.exp_pos _).le)
  have hbS : 0 ≤ bStar P w par m := by unfold bStar; positivity
  have hbias := r8_biasCharge_nonneg P w
  have hcardb : ((X \ Y).card : ℝ) ≤ bStar P w par m := r8_card_sdiff_le_bStar P w par m
  have hfinal : Kc + C7 * (Z7 w + bStar P w par m + biasCharge P t w) ≤
      (CP + C3 + C7) * (Zc w + ZP w + Z7 w + bStar P w par m + biasCharge P t w) := by
    have k1 := mul_nonneg hCP
      (by linarith : (0 : ℝ) ≤ Zc w + Z7 w + bStar P w par m + biasCharge P t w)
    have k2 := mul_nonneg hC3 (by linarith : (0 : ℝ) ≤
      ZP w + Z7 w + (bStar P w par m - ((X \ Y).card : ℝ)) + biasCharge P t w)
    have k3 := mul_nonneg hC7 (by linarith : (0 : ℝ) ≤ Zc w + ZP w)
    rw [hKc_def]
    linarith
  show Real.log X0 ≤ (CP + C3 + C7) * (Zc w + ZP w + Z7 w + bStar P w par m + biasCharge P t w)
  rcases hX0_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · have hA7 : 0 < A7 := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos Kc).le (not_lt.1 hcon)
      linarith
    have hlog := Real.log_le_log hpos hX0_le
    rw [Real.log_mul (Real.exp_pos Kc).ne' hA7.ne', Real.log_exp] at hlog
    linarith

end N
end SCChain
end CritFPTAS
