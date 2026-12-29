import CritFPTAS.SCSparseDefsPlan

/-!
# SPARSE-CORE node [TAYLOR] `taylor`

Proves `TaylorStmt` (`SCSparseDefsNodes.lean:57`; `proof/sparse.md:60-66`): (S4) implies (S5) by
integration along straight segments in the tube domain.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse

open Finset MeasureTheory

section helpers

variable {V : Type*} [DecidableEq V]

private lemma taylor_dPart_update_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) (s : ℂ) :
    dPart F i (Function.update y i s) = dPart F i y := by
  simp [dPart, Function.update_idem]

private lemma taylor_dPart_dPart_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) :
    dPart (dPart F i) i y = 0 := by
  simp [dPart, Function.update_idem]

private lemma taylor_dPart_dPart_comm (F : (V → ℂ) → ℂ) {i j : V} (hij : i ≠ j) (y : V → ℂ) :
    dPart (dPart F i) j y = d2Part F i j y := by
  unfold d2Part
  unfold dPart
  simp only [Function.update_comm hij.symm]
  ring

private lemma taylor_dPart_comm (F : (V → ℂ) → ℂ) {i j : V} (hij : i ≠ j) (y : V → ℂ) :
    dPart (dPart F i) j y = dPart (dPart F j) i y := by
  rw [taylor_dPart_dPart_comm F hij, taylor_dPart_dPart_comm F hij.symm]
  unfold d2Part dPart
  simp only [Function.update_comm hij]
  ring

private lemma taylor_isMultiAffine_dPart {Y' : Finset V} {F : (V → ℂ) → ℂ}
    (hF : IsMultiAffine Y' F) {i : V} (hi : i ∈ Y') :
    IsMultiAffine Y' (dPart F i) := by
  refine ⟨?_, ?_⟩
  · intro y y' hy
    unfold dPart
    congr 1 <;> apply hF.1 <;> intro k hk <;> by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki, hy k hk]
    · subst hki; simp
    · simp [Function.update_of_ne hki, hy k hk]
  · intro k hk y
    by_cases hki : k = i
    · subst hki
      rw [taylor_dPart_dPart_self, taylor_dPart_update_self]
      ring
    · have h1 := hF.2 k hk (Function.update y i 1)
      have h0 := hF.2 k hk (Function.update y i 0)
      simp only [Function.update_of_ne hki] at h1 h0
      unfold dPart at h1 h0 ⊢
      simp only [Function.update_comm (Ne.symm hki)] at h1 h0
      linear_combination h1 - h0

private lemma taylor_isMultiAffine_restrict_zero {k : V} {s : Finset V} (hks : k ∉ s)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert k s) F) :
    IsMultiAffine s (fun y => F (Function.update y k 0)) := by
  refine ⟨?_, ?_⟩
  · intro y y' hy
    apply hF.1
    intro j hj
    rcases mem_insert.1 hj with rfl | hjs
    · simp
    · have hjk : j ≠ k := fun h => hks (h ▸ hjs)
      simp [Function.update_of_ne hjk, hy j hjs]
  · intro j hj y
    have hjk : j ≠ k := fun h => hks (h ▸ hj)
    have h := hF.2 j (mem_insert_of_mem hj) (Function.update y k 0)
    rw [Function.update_of_ne hjk] at h
    unfold dPart at h ⊢
    simp only [Function.update_comm hjk.symm] at h
    exact h

private lemma taylor_isMultiAffine_restrict_dPart {k : V} {s : Finset V} (hks : k ∉ s)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert k s) F) :
    IsMultiAffine s (dPart F k) := by
  refine ⟨?_, ?_⟩
  · intro y y' hy
    unfold dPart
    congr 1 <;> apply hF.1 <;> intro j hj <;> rcases mem_insert.1 hj with rfl | hjs
    · simp
    · have hjk : j ≠ k := fun h => hks (h ▸ hjs)
      simp [Function.update_of_ne hjk, hy j hjs]
    · simp
    · have hjk : j ≠ k := fun h => hks (h ▸ hjs)
      simp [Function.update_of_ne hjk, hy j hjs]
  · intro j hj y
    exact (taylor_isMultiAffine_dPart hF (mem_insert_self k s)).2 j (mem_insert_of_mem hj) y

/-- Private proof of `MADerivStmt` (`SCSparseDefsPlan.lean:61`). -/
private theorem taylor_ma_deriv : MADerivStmt := by
  intro V _ Y' F hF
  refine ⟨fun i hi => taylor_isMultiAffine_dPart hF hi, ?_⟩
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    intro a h θ
    have hc : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) = fun _ => F a :=
      funext fun t => hF.1 _ _ (fun i hi => (notMem_empty i hi).elim)
    rw [hc, sum_empty]
    exact hasDerivAt_const θ (F a)
  | @insert k s hks ih =>
    intro a h θ
    set G₀ : (V → ℂ) → ℂ := fun y => F (Function.update y k 0)
    set G₁ : (V → ℂ) → ℂ := dPart F k
    have h0 := ih G₀ (taylor_isMultiAffine_restrict_zero hks hF) a h θ
    have h1 := ih G₁ (taylor_isMultiAffine_restrict_dPart hks hF) a h θ
    have hk : HasDerivAt (fun t : ℝ => a k + (t : ℂ) * h k) (h k) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const (h k)).const_add (a k)
    have hcomb := h0.add (hk.mul h1)
    have hfun : ((fun t : ℝ => G₀ (fun v => a v + (t : ℂ) * h v)) +
        (fun t : ℝ => a k + (t : ℂ) * h k) * fun t : ℝ => G₁ (fun v => a v + (t : ℂ) * h v)) =
        fun t : ℝ => F (fun v => a v + (t : ℂ) * h v) :=
      funext fun t => (hF.2 k (mem_insert_self k s) (fun v => a v + (t : ℂ) * h v)).symm
    rw [hfun] at hcomb
    set w : V → ℂ := fun v => a v + (θ : ℂ) * h v
    have hder : ∑ j ∈ s, dPart G₀ j w * h j +
        (h k * G₁ w + w k * ∑ j ∈ s, dPart G₁ j w * h j) =
        ∑ i ∈ insert k s, dPart F i w * h i := by
      rw [sum_insert hks, mul_sum]
      have hsum : ∑ j ∈ s, dPart F j w * h j =
          ∑ j ∈ s, dPart G₀ j w * h j + ∑ j ∈ s, w k * (dPart G₁ j w * h j) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := fun h => hks (h ▸ hj)
        have hj_aff :=
          (taylor_isMultiAffine_dPart hF (mem_insert_of_mem hj)).2 k (mem_insert_self k s) w
        have hG0j : dPart G₀ j w = dPart F j (Function.update w k 0) := by
          unfold dPart G₀
          simp only [Function.update_comm hjk.symm]
        have hG1j : dPart G₁ j w = dPart (dPart F j) k w :=
          taylor_dPart_comm F hjk.symm w
        rw [hj_aff, ← hG0j, ← hG1j]
        ring
      rw [hsum]
      change _ = G₁ w * h k + _
      ring
    rw [← hder]
    exact hcomb

private lemma taylor_seg_mem_inDom {Y' : Finset V} {u : V → ℝ} {y : V → ℂ} {τ : ℝ}
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) (hy : InDom τ Y' y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InDom τ Y' (fun v => cl u v + (t : ℂ) * (y v - cl u v)) := by
  intro i hi
  obtain ⟨x, hx0, hx1, hxy⟩ := hy i hi
  obtain ⟨hu0, hu1⟩ := hu i hi
  refine ⟨(1 - t) * u i + t * x, by nlinarith, by nlinarith, ?_⟩
  have hsub : cl u i + (t : ℂ) * (y i - cl u i) - (((1 - t) * u i + t * x : ℝ) : ℂ) =
      (t : ℂ) * (y i - (x : ℂ)) := by
    simp only [cl]
    push_cast
    ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc t * ‖y i - (x : ℂ)‖ ≤ 1 * ‖y i - (x : ℂ)‖ :=
        mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖y i - (x : ℂ)‖ := one_mul _
    _ ≤ τ := hxy

private lemma taylor_continuous_ma_seg (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} (hF : IsMultiAffine Y' F) (a h : V → ℂ) :
    Continuous (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) :=
  continuous_iff_continuousAt.2 fun t => ((H_ma_deriv Y' F hF).2 a h t).continuousAt

private lemma taylor_continuousOn_gradLog_seg (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {y : V → ℂ} {τ : ℝ}
    (hF : IsMultiAffine Y' F) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hFne : ∀ z, InDom τ Y' z → F z ≠ 0) (hy : InDom τ Y' y) {i : V} (hi : i ∈ Y') :
    ContinuousOn (fun t : ℝ => gradLog F i (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
      (Set.Icc 0 1) := by
  unfold gradLog
  refine ContinuousOn.div
    (taylor_continuous_ma_seg H_ma_deriv ((H_ma_deriv Y' F hF).1 i hi) (cl u) _).continuousOn
    (taylor_continuous_ma_seg H_ma_deriv hF (cl u) _).continuousOn ?_
  intro t ht
  exact hFne _ (taylor_seg_mem_inDom hu hy ht.1 ht.2)

private lemma taylor_continuousOn_hessLog_seg (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {y : V → ℂ} {τ : ℝ}
    (hF : IsMultiAffine Y' F) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hFne : ∀ z, InDom τ Y' z → F z ≠ 0) (hy : InDom τ Y' y) {i j : V} (hi : i ∈ Y')
    (hj : j ∈ Y') :
    ContinuousOn (fun t : ℝ => hessLog F i j (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
      (Set.Icc 0 1) := by
  unfold hessLog
  by_cases hij : i = j
  · simp only [hij, if_true]
    exact ((taylor_continuousOn_gradLog_seg H_ma_deriv hF hu hFne hy hj).pow 2).neg
  · simp only [hij, if_false]
    have hd2 : ∀ z : V → ℂ, d2Part F i j z = dPart (dPart F i) j z :=
      fun z => (taylor_dPart_dPart_comm F hij z).symm
    simp_rw [hd2]
    have hF_cont : ContinuousOn (fun t : ℝ => F (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
        (Set.Icc 0 1) :=
      (taylor_continuous_ma_seg H_ma_deriv hF (cl u) (fun v => y v - cl u v)).continuousOn
    have hdi_aff := (H_ma_deriv Y' F hF).1 i hi
    have hdj_aff := (H_ma_deriv Y' F hF).1 j hj
    have hdij_aff := (H_ma_deriv Y' (dPart F i) hdi_aff).1 j hj
    have hdi_cont : ContinuousOn (fun t : ℝ => dPart F i (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
        (Set.Icc 0 1) :=
      (taylor_continuous_ma_seg H_ma_deriv hdi_aff (cl u) (fun v => y v - cl u v)).continuousOn
    have hdj_cont : ContinuousOn (fun t : ℝ => dPart F j (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
        (Set.Icc 0 1) :=
      (taylor_continuous_ma_seg H_ma_deriv hdj_aff (cl u) (fun v => y v - cl u v)).continuousOn
    have hdij_cont : ContinuousOn
        (fun t : ℝ => dPart (dPart F i) j (fun v => cl u v + (t : ℂ) * (y v - cl u v)))
        (Set.Icc 0 1) :=
      (taylor_continuous_ma_seg H_ma_deriv hdij_aff (cl u) (fun v => y v - cl u v)).continuousOn
    have hd := ContinuousOn.div ((hF_cont.mul hdij_cont).sub (hdi_cont.mul hdj_cont))
      (hF_cont.pow 2) (fun t ht => pow_ne_zero 2 (hFne _ (taylor_seg_mem_inDom hu hy ht.1 ht.2)))
    exact hd

/-- Private proof of `LogSegStmt` (`SCSparseDefsNodes.lean:48`). -/
private theorem taylor_log_seg (H_ma_deriv : MADerivStmt) : LogSegStmt := by
  intro V _ Y' F u τ hF hFu hu hFne y hy
  set h : V → ℂ := fun v => y v - cl u v
  set z : ℝ → V → ℂ := fun t v => cl u v + (t : ℂ) * h v
  set φ : ℝ → ℂ := fun t => ∑ i ∈ Y', gradLog F i (z t) * h i
  set g : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, φ s
  set Φ : ℝ → ℂ := fun t => Complex.exp (-g t) * F (z t)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    continuousOn_finsetSum Y' fun i hi =>
      (taylor_continuousOn_gradLog_seg H_ma_deriv hF hu hFne hy hi).mul continuousOn_const
  have hφ_int : IntegrableOn φ (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hφ_cont.integrableOn_Icc
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval hφ_int
    rwa [Set.uIcc_of_le zero_le_one] at this
  have hF_cont : ContinuousOn (fun t : ℝ => F (z t)) (Set.Icc 0 1) :=
    (taylor_continuous_ma_seg H_ma_deriv hF (cl u) h).continuousOn
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    (Complex.continuous_exp.comp_continuousOn hg_cont.neg).mul hF_cont
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ 0 t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hφ_int_t : IntervalIntegrable φ volume 0 t := by
      refine (hφ_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1.le]
      exact Set.Icc_subset_Icc_right ht.2.le
    have hφ_meas : StronglyMeasurableAtFilter φ (nhds t) volume :=
      (hφ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hφ_ca : ContinuousAt φ t := hφ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hg_d : HasDerivAt g (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right hφ_int_t hφ_meas hφ_ca
    have hexp_d : HasDerivAt (fun s => Complex.exp (-g s)) (Complex.exp (-g t) * -φ t) t := by
      simpa [mul_comm] using hg_d.neg.cexp
    have hF_d : HasDerivAt (fun s => F (z s)) (∑ i ∈ Y', dPart F i (z t) * h i) t :=
      (H_ma_deriv Y' F hF).2 (cl u) h t
    have hmul := hexp_d.mul hF_d
    have hFt_ne : F (z t) ≠ 0 := hFne _ (taylor_seg_mem_inDom hu hy ht_icc.1 ht_icc.2)
    have hφF : φ t * F (z t) = ∑ i ∈ Y', dPart F i (z t) * h i := by
      simp only [φ, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold gradLog
      field_simp [hFt_ne]
    have hzero : Complex.exp (-g t) * -φ t * F (z t) +
        Complex.exp (-g t) * ∑ i ∈ Y', dPart F i (z t) * h i = 0 := by
      rw [← hφF]
      ring
    rw [← hzero]
    exact hmul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hΦ0 : Φ 0 = 1 := by
    have hz0 : z 0 = cl u := by funext v; simp [z]
    simp [Φ, g, hz0, hFu]
  have hΦ1 : Φ 1 = Complex.exp (-logSeg F Y' (cl u) y) * F y := by
    simp [Φ, g, φ, logSeg, z, h]
  have h1 : Complex.exp (-logSeg F Y' (cl u) y) * F y = 1 := by
    rw [← hΦ1, ← hΦ0]
    exact (sub_eq_zero.1 hftc.symm)
  calc Complex.exp (logSeg F Y' (cl u) y)
      = Complex.exp (logSeg F Y' (cl u) y) * (Complex.exp (-logSeg F Y' (cl u) y) * F y) := by
          rw [h1, mul_one]
    _ = (Complex.exp (logSeg F Y' (cl u) y) * Complex.exp (-logSeg F Y' (cl u) y)) * F y := by
          ring
    _ = F y := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma taylor_hasDerivAt_gradLog_seg (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} (hF : IsMultiAffine Y' F)
    (a h : V → ℂ) {i : V} (hi : i ∈ Y') {t : ℝ}
    (hFt : F (fun v => a v + (t : ℂ) * h v) ≠ 0) :
    HasDerivAt (fun s : ℝ => gradLog F i (fun v => a v + (s : ℂ) * h v))
      (∑ j ∈ Y', hessLog F i j (fun v => a v + (t : ℂ) * h v) * h j) t := by
  have h1 := (H_ma_deriv Y' (dPart F i) ((H_ma_deriv Y' F hF).1 i hi)).2 a h t
  have h2 := (H_ma_deriv Y' F hF).2 a h t
  have hdiv := h1.div h2 hFt
  set w : V → ℂ := fun v => a v + (t : ℂ) * h v
  have hder : ((∑ j ∈ Y', dPart (dPart F i) j w * h j) * F w -
      dPart F i w * ∑ j ∈ Y', dPart F j w * h j) / F w ^ 2 =
      ∑ j ∈ Y', hessLog F i j w * h j := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [hessLog, if_true, gradLog, taylor_dPart_dPart_self]
      field_simp [hFt]
      ring
    · simp only [hessLog, hij, if_false, taylor_dPart_dPart_comm F hij]
      ring
  rw [← hder]
  exact hdiv

private lemma taylor_gradRemQ_eq_integral (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {y : V → ℂ} {N : V → V → ℝ} {τ : ℝ}
    (hF : IsMultiAffine Y' F) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hFne : ∀ z, InDom τ Y' z → F z ≠ 0) (hy : InDom τ Y' y) {i : V} (hi : i ∈ Y')
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    gradRemQ F Y' (cl u) N i (fun v => cl u v + (θ : ℂ) * (y v - cl u v)) =
      ∫ t in (0 : ℝ)..θ, ∑ j ∈ Y',
        (hessLog F i j (fun v => cl u v + (t : ℂ) * (y v - cl u v)) - (N i j : ℂ)) *
          (y j - cl u j) := by
  set h : V → ℂ := fun v => y v - cl u v
  set z : ℝ → V → ℂ := fun t v => cl u v + (t : ℂ) * h v
  have hsub : Set.uIcc (0 : ℝ) θ ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le hθ0]
    exact Set.Icc_subset_Icc_right hθ1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ => gradLog F i (z s)) (∑ j ∈ Y', hessLog F i j (z t) * h j) t := by
    intro t ht
    have ht' := hsub ht
    exact taylor_hasDerivAt_gradLog_seg H_ma_deriv hF (cl u) h hi
      (hFne _ (taylor_seg_mem_inDom hu hy ht'.1 ht'.2))
  have hint_H : IntervalIntegrable (fun t : ℝ => ∑ j ∈ Y', hessLog F i j (z t) * h j) volume 0 θ := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_finsetSum Y' fun j hj =>
      (taylor_continuousOn_hessLog_seg H_ma_deriv hF hu hFne hy hi hj).mul continuousOn_const).mono hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_H
  have hz0 : z 0 = cl u := by funext v; simp [z]
  rw [hz0] at hftc
  have hconst : ∫ _t in (0 : ℝ)..θ, (∑ j ∈ Y', (N i j : ℂ) * h j) =
      ∑ j ∈ Y', (N i j : ℂ) * (z θ j - cl u j) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [z]
    ring
  have hsplit : (fun t : ℝ => ∑ j ∈ Y', (hessLog F i j (z t) - (N i j : ℂ)) * h j) =
      fun t : ℝ => (∑ j ∈ Y', hessLog F i j (z t) * h j) - ∑ j ∈ Y', (N i j : ℂ) * h j := by
    funext t
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit, intervalIntegral.integral_sub hint_H intervalIntegrable_const, hftc, hconst]
  rfl

private lemma taylor_integral_coe_id : ∫ θ in (0 : ℝ)..1, (θ : ℂ) = (1 / 2 : ℂ) := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * (t : ℂ) / 2) (θ : ℂ) θ := by
    intro θ _
    have h1 := (((hasDerivAt_id θ).ofReal_comp).mul ((hasDerivAt_id θ).ofReal_comp)).div_const (2 : ℂ)
    have hder : ((1 : ℂ) * (θ : ℂ) + (θ : ℂ) * 1) / 2 = (θ : ℂ) := by ring
    rw [← hder]
    exact h1
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ)) volume 0 1 :=
    Complex.continuous_ofReal.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma taylor_remQ_eq_integral (H_ma_deriv : MADerivStmt) {V : Type} [DecidableEq V]
    {Y' : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {y : V → ℂ} {N : V → V → ℝ} {τ : ℝ}
    (hF : IsMultiAffine Y' F) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hFne : ∀ z, InDom τ Y' z → F z ≠ 0) (hy : InDom τ Y' y) :
    remQ F Y' (cl u) N y =
      ∫ θ in (0 : ℝ)..1, ∑ i ∈ Y',
        gradRemQ F Y' (cl u) N i (fun v => cl u v + (θ : ℂ) * (y v - cl u v)) * (y i - cl u i) := by
  set h : V → ℂ := fun v => y v - cl u v
  set z : ℝ → V → ℂ := fun t v => cl u v + (t : ℂ) * h v
  set c₁ : ℂ := ∑ i ∈ Y', gradLog F i (cl u) * h i
  set c₂ : ℂ := ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * h i * h j
  have hintegrand : (fun θ : ℝ => ∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z θ) * h i) =
      fun θ : ℝ => (∑ i ∈ Y', gradLog F i (z θ) * h i) - (c₁ + (θ : ℂ) * c₂) := by
    funext θ
    simp only [gradRemQ, sub_mul, sum_sub_distrib, c₁, c₂, mul_sum]
    have hquad : ∑ i ∈ Y', (∑ j ∈ Y', (N i j : ℂ) * (z θ j - cl u j)) * h i =
        ∑ i ∈ Y', ∑ j ∈ Y', (θ : ℂ) * ((N i j : ℂ) * h i * h j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [z]
      ring
    rw [hquad]
    ring
  have hint1 : IntervalIntegrable (fun θ : ℝ => ∑ i ∈ Y', gradLog F i (z θ) * h i) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum Y' fun i hi =>
      (taylor_continuousOn_gradLog_seg H_ma_deriv hF hu hFne hy hi).mul continuousOn_const
  have hint_lin : IntervalIntegrable (fun θ : ℝ => (θ : ℂ) * c₂) volume 0 1 :=
    (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun θ : ℝ => c₁ + (θ : ℂ) * c₂) volume 0 1 :=
    intervalIntegrable_const.add hint_lin
  rw [hintegrand, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_add intervalIntegrable_const hint_lin,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    taylor_integral_coe_id]
  simp only [remQ, logSeg, sub_zero, one_smul, c₁, c₂, h, z]

end helpers

namespace N

/-- **[TAYLOR]** (`SCSparseNodes.lean:133`, `PlanSigs.lean:62`; `proof/sparse.md:60-66`). -/
theorem taylor
    (H_log_seg : LogSegStmt)
    (H_ma_deriv : MADerivStmt) :
    TaylorStmt := by
  intro τ C₀ _hτ hC₀
  refine ⟨C₀, hC₀, ?_⟩
  intro V _ Y' F u N K Bω E s hF hFu hu hFne hS4
  rcases hS4 with ⟨hE_nn, _hE_sym, _hE_row, hE_sum, hE_hess, _h_grad, _h_bs, _h_bs2⟩
  set A : ℝ := Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2
  intro y hy
  refine ⟨H_log_seg Y' F u τ hF hFu hu hFne y hy, ?_⟩
  intro ρ hρ hyρ
  set h : V → ℂ := fun v => y v - cl u v
  set z : ℝ → V → ℂ := fun t v => cl u v + (t : ℂ) * h v
  have hgrad_bound : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ i ∈ Y',
      ‖gradRemQ F Y' (cl u) N i (z θ)‖ ≤ (∑ j ∈ Y', E i j) * ρ * θ := by
    intro θ hθ0 hθ1 i hi
    rw [taylor_gradRemQ_eq_integral H_ma_deriv hF hu hFne hy hi hθ0 hθ1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      (C := (∑ j ∈ Y', E i j) * ρ)
      (f := fun t : ℝ => ∑ j ∈ Y', (hessLog F i j (z t) - (N i j : ℂ)) * h j)
      (by
        intro t ht
        rw [Set.uIoc_of_le hθ0] at ht
        have ht_dom : InDom τ Y' (z t) :=
          taylor_seg_mem_inDom hu hy ht.1.le (ht.2.trans hθ1)
        calc ‖∑ j ∈ Y', (hessLog F i j (z t) - (N i j : ℂ)) * h j‖
            ≤ ∑ j ∈ Y', ‖(hessLog F i j (z t) - (N i j : ℂ)) * h j‖ := norm_sum_le _ _
          _ = ∑ j ∈ Y', ‖hessLog F i j (z t) - (N i j : ℂ)‖ * ‖h j‖ := by
              refine sum_congr rfl fun j _ => norm_mul _ _
          _ ≤ ∑ j ∈ Y', E i j * ρ := by
              refine sum_le_sum fun j hj =>
                mul_le_mul (hE_hess (z t) ht_dom i hi j hj) (hyρ j hj) (norm_nonneg _) (hE_nn i j)
          _ = (∑ j ∈ Y', E i j) * ρ := (sum_mul Y' _ ρ).symm)
    simpa [sub_zero, abs_of_nonneg hθ0] using hnorm
  constructor
  · -- Remainder bound `‖remQ‖ ≤ C₀ * A * ρ ^ 2`
    rw [taylor_remQ_eq_integral H_ma_deriv hF hu hFne hy]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C₀ * A * ρ ^ 2)
      (f := fun θ : ℝ => ∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z θ) * h i)
      (by
        intro θ hθ
        rw [Set.uIoc_of_le zero_le_one] at hθ
        calc ‖∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z θ) * h i‖
            ≤ ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z θ) * h i‖ := norm_sum_le _ _
          _ = ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z θ)‖ * ‖h i‖ := by
              refine sum_congr rfl fun i _ => norm_mul _ _
          _ ≤ ∑ i ∈ Y', ((∑ j ∈ Y', E i j) * ρ * 1) * ρ := by
              refine sum_le_sum fun i hi => ?_
              have hEi : 0 ≤ ∑ j ∈ Y', E i j := sum_nonneg fun j _ => hE_nn i j
              have h1 : ‖gradRemQ F Y' (cl u) N i (z θ)‖ ≤ (∑ j ∈ Y', E i j) * ρ * 1 :=
                (hgrad_bound θ hθ.1.le hθ.2 i hi).trans
                  (mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg hEi hρ))
              exact mul_le_mul h1 (hyρ i hi) (norm_nonneg _) (by positivity)
          _ = (∑ i ∈ Y', ∑ j ∈ Y', E i j) * ρ ^ 2 := by
              simp_rw [mul_one, mul_assoc, ← sq, ← sum_mul]
          _ ≤ (C₀ * A) * ρ ^ 2 := mul_le_mul_of_nonneg_right hE_sum (sq_nonneg ρ)
          _ = C₀ * A * ρ ^ 2 := rfl)
    simpa using hnorm
  · -- Gradient remainder bound `∑ i ∈ Y', ‖gradRemQ i y‖ ≤ C₀ * A * ρ`
    have hz1 : z 1 = y := by funext v; simp [z, h]
    calc ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i y‖
        = ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z 1)‖ := by rw [hz1]
      _ ≤ ∑ i ∈ Y', (∑ j ∈ Y', E i j) * ρ * 1 :=
          sum_le_sum fun i hi => hgrad_bound 1 zero_le_one le_rfl i hi
      _ = (∑ i ∈ Y', ∑ j ∈ Y', E i j) * ρ := by
          simp_rw [mul_one, ← sum_mul]
      _ ≤ (C₀ * A) * ρ := mul_le_mul_of_nonneg_right hE_sum hρ
      _ = C₀ * A * ρ := rfl

end N

/-- **[TAYLOR]** (`SCSparseNodes.lean:133`; `proof/sparse.md:60-66`). -/
theorem taylor_proof : TaylorStmt :=
  N.taylor (taylor_log_seg taylor_ma_deriv) taylor_ma_deriv

end SCSparse
end CritFPTAS
