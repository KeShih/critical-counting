import CritFPTAS.SCSparseDefsPlan

/-!
# SPARSE-CORE node [LOG-SEG] `log_seg`

Proves `LogSegStmt` (`SCSparseDefsNodes.lean:48`; G4 L7, `proof/sparse.md:96`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset MeasureTheory
open scoped Topology

section

variable {V : Type} [DecidableEq V]

/-- `dPart F i` stays multiaffine on `Y'` (`SCSparseDefsPlan.lean:61`). -/
private lemma log_seg_isMultiAffine_dPart (Y' : Finset V) (F : (V → ℂ) → ℂ)
    (hF : IsMultiAffine Y' F) (i : V) : IsMultiAffine Y' (dPart F i) := by
  refine ⟨?_, ?_⟩
  · intro y y' hyy'
    have hupd : ∀ c : ℂ, F (Function.update y i c) = F (Function.update y' i c) := fun c =>
      hF.1 _ _ fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki, hyy' k hk]
    simp only [dPart, hupd 1, hupd 0]
  · intro k hk y
    by_cases hki : k = i
    · subst hki
      have hconst : ∀ c : ℂ, dPart F k (Function.update y k c) = dPart F k y := fun c => by
        simp only [dPart, Function.update_idem]
      change dPart F k y =
        dPart F k (Function.update y k 0) +
          y k * (dPart F k (Function.update y k 1) - dPart F k (Function.update y k 0))
      rw [hconst 0, hconst 1]
      ring
    · have h1 := hF.2 k hk (Function.update y i 1)
      have h0 := hF.2 k hk (Function.update y i 0)
      rw [Function.update_of_ne hki] at h1 h0
      have hc : ∀ a b : ℂ,
          Function.update (Function.update y i a) k b =
            Function.update (Function.update y k b) i a := fun a b =>
        Function.update_comm (Ne.symm hki) a b y
      simp only [dPart] at h1 h0 ⊢
      rw [hc 1 0, hc 1 1] at h1
      rw [hc 0 0, hc 0 1] at h0
      rw [h1, h0]
      ring

/-- Multiaffine directional derivative along a line (`SCSparseDefsPlan.lean:61`). -/
private lemma log_seg_hasDerivAt_line (Y' : Finset V) (F : (V → ℂ) → ℂ)
    (hF : IsMultiAffine Y' F) (a h : V → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v))
      (∑ i ∈ Y', dPart F i (fun v => a v + (θ : ℂ) * h v) * h i) θ := by
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    have hconst : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) = fun _ => F a := by
      funext t
      exact hF.1 _ _ fun _ hi => absurd hi (notMem_empty _)
    rw [hconst, sum_empty]
    exact hasDerivAt_const θ (F a)
  | @insert j S hj ih =>
    let G₀ : (V → ℂ) → ℂ := fun y => F (Function.update y j 0)
    let G₁ : (V → ℂ) → ℂ := dPart F j
    have hG₀ : IsMultiAffine S G₀ := by
      refine ⟨?_, ?_⟩
      · intro y y' hyy'
        exact hF.1 _ _ fun k hk => by
          rcases mem_insert.1 hk with rfl | hkS
          · simp
          · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
            simp [Function.update_of_ne hkj, hyy' k hkS]
      · intro k hkS y
        have hkj : k ≠ j := fun h => hj (h ▸ hkS)
        have hstep := hF.2 k (mem_insert_of_mem hkS) (Function.update y j 0)
        rw [Function.update_of_ne hkj] at hstep
        have hc : ∀ b : ℂ,
            Function.update (Function.update y j 0) k b =
              Function.update (Function.update y k b) j 0 := fun b =>
          Function.update_comm (Ne.symm hkj) 0 b y
        simp only [G₀, dPart] at hstep ⊢
        rw [hc 0, hc 1] at hstep
        exact hstep
    have hG₁ : IsMultiAffine S G₁ := by
      have hG₁_ins := log_seg_isMultiAffine_dPart (insert j S) F hF j
      refine ⟨?_, fun k hkS => hG₁_ins.2 k (mem_insert_of_mem hkS)⟩
      intro y y' hyy'
      have hupd : ∀ c : ℂ, F (Function.update y j c) = F (Function.update y' j c) := fun c =>
        hF.1 _ _ fun k hk => by
          rcases mem_insert.1 hk with rfl | hkS
          · simp
          · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
            simp [Function.update_of_ne hkj, hyy' k hkS]
      simp only [G₁, dPart, hupd 1, hupd 0]
    have hsplit : ∀ y : V → ℂ, F y = G₀ y + y j * G₁ y := hF.2 j (mem_insert_self j S)
    have hd_off : ∀ k ∈ S, ∀ y : V → ℂ, dPart F k y = dPart G₀ k y + y j * dPart G₁ k y := by
      intro k hkS y
      have hjk : j ≠ k := fun h => hj (h ▸ hkS)
      simp only [dPart]
      rw [hsplit (Function.update y k 1), hsplit (Function.update y k 0),
        Function.update_of_ne hjk, Function.update_of_ne hjk]
      ring
    have hz : HasDerivAt (fun t : ℝ => a j + (t : ℂ) * h j) (h j) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const (h j)).const_add (a j)
    have hcomb := (ih G₀ hG₀).add (hz.mul (ih G₁ hG₁))
    have hfun : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) =
        fun t : ℝ => G₀ (fun v => a v + (t : ℂ) * h v) +
          (a j + (t : ℂ) * h j) * G₁ (fun v => a v + (t : ℂ) * h v) :=
      funext fun t => hsplit (fun v => a v + (t : ℂ) * h v)
    rw [hfun]
    refine hcomb.congr_deriv ?_
    rw [sum_insert hj]
    set zθ : V → ℂ := fun v => a v + (θ : ℂ) * h v
    have hsum_eq :
        ∑ k ∈ S, dPart F k zθ * h k =
          (∑ k ∈ S, dPart G₀ k zθ * h k) + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hkS => ?_
      rw [hd_off k hkS zθ]
      ring
    rw [hsum_eq]
    change (∑ k ∈ S, dPart G₀ k zθ * h k) +
        (h j * G₁ zθ + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k) =
      G₁ zθ * h j + ((∑ k ∈ S, dPart G₀ k zθ * h k) + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k)
    ring

/-- Internal proof of `MADerivStmt` (`SCSparseDefsPlan.lean:61`). -/
private theorem log_seg_ma_deriv : MADerivStmt := by
  intro V _ Y' F hF
  exact ⟨fun i _ => log_seg_isMultiAffine_dPart Y' F hF i, log_seg_hasDerivAt_line Y' F hF⟩

/-- Convexity of the tube domain along segments from real labels in `[0, 1]`. -/
private lemma log_seg_segment_inDom (Y' : Finset V) (u : V → ℝ) (τ : ℝ) (y : V → ℂ)
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) (hy : InDom τ Y' y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InDom τ Y' (fun v => cl u v + (t : ℂ) * (y v - cl u v)) := by
  intro i hi
  obtain ⟨hu0, hu1⟩ := hu i hi
  obtain ⟨x, hx0, hx1, hxy⟩ := hy i hi
  refine ⟨(1 - t) * u i + t * x, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], ?_⟩
  have hdiff :
      cl u i + (t : ℂ) * (y i - cl u i) - (((1 - t) * u i + t * x : ℝ) : ℂ) =
        (t : ℂ) * (y i - (x : ℂ)) := by
    simp only [cl]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  calc t * ‖y i - (x : ℂ)‖ ≤ 1 * ‖y i - (x : ℂ)‖ :=
        mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = ‖y i - (x : ℂ)‖ := one_mul _
    _ ≤ τ := hxy

/-- `LogSegStmt` from `MADerivStmt` (`SCSparseDefsNodes.lean:48`, `proof/sparse.md:96`). -/
private theorem log_seg_of_ma_deriv (H_ma_deriv : MADerivStmt) : LogSegStmt := by
  intro V _ Y' F u τ hF hFu hu hne y hy
  let h : V → ℂ := fun v => y v - cl u v
  let z : ℝ → V → ℂ := fun t v => cl u v + (t : ℂ) * h v
  let φ : ℝ → ℂ := fun t => ∑ i ∈ Y', gradLog F i (z t) * h i
  let g : ℝ → ℂ := fun t => ∫ θ in (0 : ℝ)..t, φ θ
  let G : ℝ → ℂ := fun t => Complex.exp (-g t) * F (z t)
  let U : Set ℝ := {t : ℝ | F (z t) ≠ 0}
  have hIccU : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht =>
    hne (z t) (log_seg_segment_inDom Y' u τ y hu hy ht)
  obtain ⟨hd_ma, hF_line⟩ := H_ma_deriv Y' F hF
  have hFd : ∀ t : ℝ, HasDerivAt (fun s => F (z s)) (∑ i ∈ Y', dPart F i (z t) * h i) t :=
    fun t => hF_line (cl u) h t
  have hFc : Continuous (fun s => F (z s)) :=
    continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  have hdi_c : ∀ i ∈ Y', Continuous (fun s => dPart F i (z s)) := fun i hi =>
    continuous_iff_continuousAt.2 fun t =>
      ((H_ma_deriv Y' (dPart F i) (hd_ma i hi)).2 (cl u) h t).continuousAt
  have hUo : IsOpen U := isOpen_ne.preimage hFc
  have hφ_cont : ContinuousOn φ U :=
    continuousOn_finsetSum Y' fun i hi =>
      ((hdi_c i hi).continuousOn.div hFc.continuousOn fun _ ht => ht).mul continuousOn_const
  have hφ_Icc : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := hφ_cont.mono hIccU
  have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have hφ_int : IntervalIntegrable φ volume 0 t := by
      refine (hφ_Icc.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      hφ_cont.stronglyMeasurableAtFilter hUo t (hIccU ht)
    have hφ_at : ContinuousAt φ t := hφ_cont.continuousAt (hUo.mem_nhds (hIccU ht))
    have hgd : HasDerivAt g (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right hφ_int hφ_meas hφ_at
    have hFt : F (z t) ≠ 0 := hIccU ht
    have hsum : ∑ i ∈ Y', dPart F i (z t) * h i = F (z t) * φ t := by
      simp only [φ, gradLog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hFt]
    refine (hgd.neg.cexp.mul (hFd t)).congr_deriv ?_
    rw [hsum]
    ring
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hGd t ht).continuousAt.continuousWithinAt
  have hG_eq : G 1 = G 0 :=
    constant_of_has_deriv_right_zero hG_cont
      (fun t ht => (hGd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      1 (Set.right_mem_Icc.2 zero_le_one)
  have hz0 : z 0 = cl u := funext fun v => by simp [z]
  have hz1 : z 1 = y := funext fun v => by simp [z, h]
  have hG0 : G 0 = 1 := by
    simp [G, g, hz0, hFu]
  have hG1 : Complex.exp (-logSeg F Y' (cl u) y) * F y = 1 := by
    simpa [G, g, logSeg, z, h, hz1, hG0] using hG_eq
  calc Complex.exp (logSeg F Y' (cl u) y)
      = Complex.exp (logSeg F Y' (cl u) y) *
          (Complex.exp (-logSeg F Y' (cl u) y) * F y) := by rw [hG1, mul_one]
    _ = (Complex.exp (logSeg F Y' (cl u) y) *
          Complex.exp (-logSeg F Y' (cl u) y)) * F y := by ring
    _ = F y := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **[LOG-SEG]** (`SCSparseDefsNodes.lean:48`, `proof/sparse.md:96`). -/
theorem log_seg_proof : LogSegStmt :=
  log_seg_of_ma_deriv log_seg_ma_deriv

end

namespace N

/-- **[LOG-SEG]** `N.log_seg` (`SCSparseDefsNodes.lean:48`, `PlanSigs.lean:64`). -/
theorem log_seg (H_ma_deriv : MADerivStmt) :
    LogSegStmt :=
  log_seg_of_ma_deriv H_ma_deriv

end N

end SCSparse
end CritFPTAS
