import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [LOGSEG-REM-DIFF] `logseg_rem_diff`

Proves `LogSegRemDiffStmt` (`SCSparseEmitDefs.lean:562`, `proof/sparse.md:60–66,262`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset MeasureTheory SCSparse
open scoped Topology

section helpers

variable {V : Type*} [DecidableEq V]

/-- `dPart F i` stays multiaffine on `Y'` (`proof/sparse.md:60–66`). -/
private lemma isMultiAffine_dPart (Y' : Finset V) (F : (V → ℂ) → ℂ)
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

/-- Pinning `j ∉ S` to `0` preserves multiaffinity on `S` (`proof/sparse.md:60–66`). -/
private lemma isMultiAffine_pinZero {j : V} {S : Finset V} (hj : j ∉ S)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert j S) F) :
    IsMultiAffine S (fun y => F (Function.update y j 0)) := by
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
    simp only [dPart] at hstep ⊢
    rw [hc 0, hc 1] at hstep
    exact hstep

/-- `dPart F j` for `j ∉ S` depends only on `S` and is multiaffine on `S` (`proof/sparse.md:60–66`). -/
private lemma isMultiAffine_dPart_drop {j : V} {S : Finset V} (hj : j ∉ S)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert j S) F) :
    IsMultiAffine S (dPart F j) := by
  refine ⟨?_, fun k hkS => (isMultiAffine_dPart (insert j S) F hF j).2 k (mem_insert_of_mem hkS)⟩
  intro y y' hyy'
  have hupd : ∀ c : ℂ, F (Function.update y j c) = F (Function.update y' j c) := fun c =>
    hF.1 _ _ fun k hk => by
      rcases mem_insert.1 hk with rfl | hkS
      · simp
      · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
        simp [Function.update_of_ne hkj, hyy' k hkS]
  simp only [dPart, hupd 1, hupd 0]

/-- Continuity of a multiaffine function composed with coordinatewise continuous maps (`proof/sparse.md:60–66`). -/
private lemma continuous_of_isMultiAffine {X : Type*} [TopologicalSpace X]
    (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F) (g : X → V → ℂ)
    (hg : ∀ i ∈ Y', Continuous (fun x => g x i)) :
    Continuous (fun x => F (g x)) := by
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    have hconst : (fun x => F (g x)) = fun _ => F (fun _ => 0) :=
      funext fun x => hF.1 _ _ fun _ hi => absurd hi (notMem_empty _)
    rw [hconst]
    exact continuous_const
  | @insert j S hj ih =>
    have hfun : (fun x => F (g x)) = fun x =>
        F (Function.update (g x) j 0) + g x j * dPart F j (g x) :=
      funext fun x => hF.2 j (mem_insert_self j S) (g x)
    rw [hfun]
    refine (ih (fun y => F (Function.update y j 0)) (isMultiAffine_pinZero hj hF)
        (fun i hi => hg i (mem_insert_of_mem hi))).add ?_
    exact (hg j (mem_insert_self j S)).mul
      (ih (dPart F j) (isMultiAffine_dPart_drop hj hF)
        (fun i hi => hg i (mem_insert_of_mem hi)))

/-- Directional derivative of a multiaffine function along a real line (`proof/sparse.md:60–66`). -/
private lemma hasDerivAt_line (Y' : Finset V) (F : (V → ℂ) → ℂ)
    (hF : IsMultiAffine Y' F) (a h : V → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v))
      (∑ i ∈ Y', dPart F i (fun v => a v + (θ : ℂ) * h v) * h i) θ := by
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    have hconst : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) = fun _ => F a :=
      funext fun t => hF.1 _ _ fun _ hi => absurd hi (notMem_empty _)
    rw [hconst, sum_empty]
    exact hasDerivAt_const θ (F a)
  | @insert j S hj ih =>
    let G₀ : (V → ℂ) → ℂ := fun y => F (Function.update y j 0)
    let G₁ : (V → ℂ) → ℂ := dPart F j
    have hG₀ : IsMultiAffine S G₀ := isMultiAffine_pinZero hj hF
    have hG₁ : IsMultiAffine S G₁ := isMultiAffine_dPart_drop hj hF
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

/-- A continuous map on `[0, 1]` with `exp(D t) = 1` and `D 0 = 0` vanishes at `1` (`proof/sparse.md:262`). -/
private lemma eq_zero_of_exp_eq_one_Icc {D : ℝ → ℂ}
    (hcont : ContinuousOn D (Set.Icc (0 : ℝ) 1)) (h0 : D 0 = 0)
    (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (D t) = 1) : D 1 = 0 := by
  let g : ℝ → ℝ := fun t => (D t).im / (2 * Real.pi)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_im.comp_continuousOn hcont).div_const (2 * Real.pi)
  have hg_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ n : ℤ, g t = (n : ℝ) ∧ D t = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp t ht)
    refine ⟨n, ?_, hn⟩
    have him : (D t).im = (n : ℝ) * (2 * Real.pi) := by
      rw [hn]
      simp [Complex.mul_im, Complex.mul_re]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp only [g, him]
    field_simp [hpi]
  have hg0 : g 0 = 0 := by simp [g, h0]
  obtain ⟨n1, hgn1, hDn1⟩ := hg_int 1 (Set.right_mem_Icc.2 zero_le_one)
  have hn1 : n1 = 0 := by
    by_contra hne
    have hnot_half : ∀ r : ℝ, (∃ m : ℤ, r = (m : ℝ)) → r ≠ 1 / 2 ∧ r ≠ -(1 / 2) := by
      rintro r ⟨m, rfl⟩
      constructor <;> intro hm
      · have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        have h2z : (2 * m : ℤ) = 1 := Int.cast_injective h2
        omega
      · have h2 : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        have h2z : (2 * m : ℤ) = -1 := Int.cast_injective h2
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : (n1 : ℝ) ≤ -1 := by
        have : n1 ≤ (-1 : ℤ) := by omega
        exact_mod_cast this
      have hmem : (-(1 / 2 : ℝ)) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont hmem
      obtain ⟨m, hgm, _⟩ := hg_int s hs
      exact (hnot_half (g s) ⟨m, hgm⟩).2 hgs
    · have hge1 : (1 : ℝ) ≤ (n1 : ℝ) := by
        have : (1 : ℤ) ≤ n1 := by omega
        exact_mod_cast this
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
      obtain ⟨m, hgm, _⟩ := hg_int s hs
      exact (hnot_half (g s) ⟨m, hgm⟩).1 hgs
  simp [hDn1, hn1]

/-- Integral of `(θ : ℂ)` on `[0, 1]` equals `1 / 2` (`proof/sparse.md:60–66`). -/
private lemma integral_coe_id : ∫ θ in (0 : ℝ)..1, (θ : ℂ) = (1 / 2 : ℂ) := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * (t : ℂ) / 2) (θ : ℂ) θ := fun θ _ => by
    have h1 := (((hasDerivAt_id θ).ofReal_comp).mul ((hasDerivAt_id θ).ofReal_comp)).div_const (2 : ℂ)
    exact h1.congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Complex.continuous_ofReal.intervalIntegrable 0 1)]
  norm_num

end helpers

/-- FTC difference bound for `remQ` along a segment from `[0,1]^{Y'}` (`proof/sparse.md:60–66,262`). -/
theorem logseg_rem_diff_proof : LogSegRemDiffStmt := by
  intro V _ Y' F u N τ C A hτ hC hA hF hNsymm hu hFne hS5 x hx y δ hδ0 hδτ hyx
  let h : V → ℂ := fun v => y v - cl x v
  let z : ℝ → V → ℂ := fun t v => cl x v + (t : ℂ) * h v
  have hz0 : z 0 = cl x := funext fun v => by simp [z]
  have hz1 : z 1 = y := funext fun v => by simp [z, h]
  have hz_inDom : ∀ t ∈ Set.Icc (0 : ℝ) 1, InDom τ Y' (z t) := by
    intro t ht i hi
    refine ⟨x i, (hx i hi).1, (hx i hi).2, ?_⟩
    have hd : z t i - (x i : ℂ) = (t : ℂ) * h i := by simp [z, cl]
    rw [hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖h i‖ ≤ 1 * δ := mul_le_mul ht.2 (hyx i hi) (norm_nonneg _) zero_le_one
      _ = δ := one_mul _
      _ ≤ τ := hδτ
  have hw_inDom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      InDom τ Y' (fun v => cl u v + (θ : ℂ) * (z t v - cl u v)) := by
    intro t ht θ hθ i hi
    obtain ⟨hu0, hu1⟩ := hu i hi
    obtain ⟨hx0, hx1⟩ := hx i hi
    refine ⟨(1 - θ) * u i + θ * x i, by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2], ?_⟩
    have hd : cl u i + (θ : ℂ) * (z t i - cl u i) - (((1 - θ) * u i + θ * x i : ℝ) : ℂ) =
        (θ : ℂ) * ((t : ℂ) * h i) := by
      simp only [z, cl]
      push_cast
      ring
    rw [hd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg ht.1]
    have ht_bd : t * ‖h i‖ ≤ δ := by
      calc t * ‖h i‖ ≤ 1 * δ := mul_le_mul ht.2 (hyx i hi) (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
    calc θ * (t * ‖h i‖) ≤ 1 * δ := mul_le_mul hθ.2 ht_bd (mul_nonneg ht.1 (norm_nonneg _)) zero_le_one
      _ = δ := one_mul _
      _ ≤ τ := hδτ
  have hz_dist_u : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ Y', ‖z t i - cl u i‖ ≤ 1 + τ := by
    intro t ht i hi
    have hsplit : z t i - cl u i = ((x i - u i : ℝ) : ℂ) + (t : ℂ) * h i := by
      simp only [z, cl]; push_cast; ring
    rw [hsplit]
    have hxu : ‖((x i - u i : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hx i hi).1, (hu i hi).2], by linarith [(hx i hi).2, (hu i hi).1]⟩
    have hth : ‖(t : ℂ) * h i‖ ≤ τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖h i‖ ≤ 1 * δ := mul_le_mul ht.2 (hyx i hi) (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
        _ ≤ τ := hδτ
    exact (norm_add_le _ _).trans (add_le_add hxu hth)
  -- Continuity of `t ↦ logSeg F Y' (cl u) (z t)` on `[0, 1]` via clamping to `[0, 1] × [0, 1]`.
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let wc : ℝ → ℝ → V → ℂ := fun t θ v => cl u v + (clamp θ : ℂ) * (z (clamp t) v - cl u v)
  have hwc_coord : ∀ v : V, Continuous (fun p : ℝ × ℝ => wc p.1 p.2 v) := fun v => by
    have ht_c : Continuous (fun p : ℝ × ℝ => (clamp p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_fst)
    have hθ_c : Continuous (fun p : ℝ × ℝ => (clamp p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)
    have hz_c : Continuous (fun p : ℝ × ℝ => z (clamp p.1) v) :=
      continuous_const.add (ht_c.mul continuous_const)
    exact continuous_const.add (hθ_c.mul (hz_c.sub continuous_const))
  have hF_wc_cont : Continuous (fun p : ℝ × ℝ => F (wc p.1 p.2)) :=
    continuous_of_isMultiAffine Y' F hF (fun p : ℝ × ℝ => wc p.1 p.2) (fun i _ => hwc_coord i)
  have hF_wc_ne : ∀ p : ℝ × ℝ, F (wc p.1 p.2) ≠ 0 := fun p =>
    hFne _ (hw_inDom _ (hclamp_mem p.1) _ (hclamp_mem p.2))
  let ψ : ℝ → ℝ → ℂ := fun t θ => ∑ i ∈ Y', gradLog F i (wc t θ) * (z (clamp t) i - cl u i)
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    change Continuous (fun p : ℝ × ℝ =>
      ∑ i ∈ Y', (dPart F i (wc p.1 p.2) / F (wc p.1 p.2)) * (z (clamp p.1) i - cl u i))
    refine continuous_finsetSum Y' fun i _ => ?_
    have hd_c : Continuous (fun p : ℝ × ℝ => dPart F i (wc p.1 p.2)) :=
      continuous_of_isMultiAffine Y' (dPart F i) (isMultiAffine_dPart Y' F hF i)
        (fun p : ℝ × ℝ => wc p.1 p.2) (fun j _ => hwc_coord j)
    have hdiff_c : Continuous (fun p : ℝ × ℝ => z (clamp p.1) i - cl u i) :=
      (continuous_const.add
        ((Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_fst)).mul continuous_const)).sub
        continuous_const
    exact (hd_c.div hF_wc_cont hF_wc_ne).mul hdiff_c
  have hH_cont : ContinuousOn (fun t : ℝ => logSeg F Y' (cl u) (z t)) (Set.Icc (0 : ℝ) 1) := by
    have hcont_c : Continuous (fun t : ℝ => ∫ θ in (0 : ℝ)..1, ψ t θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hψ_cont 0 1
    refine hcont_c.continuousOn.congr fun t ht => ?_
    symm
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have hct : clamp t = t := hclamp_eq t ht
    have hcθ : clamp θ = θ := hclamp_eq θ hθ
    simp only [ψ, wc, hct, hcθ]
  -- Path-independence along `z`: `logSeg y - logSeg (cl x) = ∫₀¹ ∑_i gradLog F i (z s) * h i ds`.
  let φ : ℝ → ℂ := fun s => ∑ i ∈ Y', gradLog F i (z s) * h i
  let k : ℝ → ℂ := fun t => logSeg F Y' (cl u) (cl x) + ∫ s in (0 : ℝ)..t, φ s
  let G : ℝ → ℂ := fun t => Complex.exp (-k t) * F (z t)
  have hz_coord : ∀ v : V, Continuous (fun s : ℝ => z s v) := fun v =>
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hFc : Continuous (fun s : ℝ => F (z s)) :=
    continuous_of_isMultiAffine Y' F hF z (fun i _ => hz_coord i)
  have hdi_c : ∀ i ∈ Y', Continuous (fun s : ℝ => dPart F i (z s)) := fun i _ =>
    continuous_of_isMultiAffine Y' (dPart F i) (isMultiAffine_dPart Y' F hF i) z
      (fun j _ => hz_coord j)
  let U : Set ℝ := {s : ℝ | F (z s) ≠ 0}
  have hUo : IsOpen U := isOpen_ne.preimage hFc
  have hIccU : Set.Icc (0 : ℝ) 1 ⊆ U := fun s hs => hFne _ (hz_inDom s hs)
  have hφ_cont : ContinuousOn φ U :=
    continuousOn_finsetSum Y' fun i hi =>
      ((hdi_c i hi).continuousOn.div hFc.continuousOn fun _ hs => hs).mul continuousOn_const
  have hφ_Icc : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := hφ_cont.mono hIccU
  have hφ_int_01 : IntegrableOn φ (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hφ_Icc.integrableOn_Icc
  have hk_cont : ContinuousOn k (Set.Icc (0 : ℝ) 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval hφ_int_01
    rw [Set.uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.add hprim
  have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have hφ_int : IntervalIntegrable φ volume 0 t := by
      refine (hφ_Icc.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      hφ_cont.stronglyMeasurableAtFilter hUo t (hIccU ht)
    have hφ_at : ContinuousAt φ t := hφ_cont.continuousAt (hUo.mem_nhds (hIccU ht))
    have hkd : HasDerivAt k (φ t) t :=
      (intervalIntegral.integral_hasDerivAt_right hφ_int hφ_meas hφ_at).const_add _
    have hFd : HasDerivAt (fun s : ℝ => F (z s)) (∑ i ∈ Y', dPart F i (z t) * h i) t :=
      hasDerivAt_line Y' F hF (cl x) h t
    have hFt : F (z t) ≠ 0 := hIccU ht
    have hsum : ∑ i ∈ Y', dPart F i (z t) * h i = F (z t) * φ t := by
      simp only [φ, gradLog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hFt]
    refine (hkd.neg.cexp.mul hFd).congr_deriv ?_
    rw [hsum]
    ring
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hGd t ht).continuousAt.continuousWithinAt
  have hG_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 := fun t ht =>
    constant_of_has_deriv_right_zero hG_cont
      (fun s hs => (hGd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  have hG0 : G 0 = 1 := by
    have hclx_dom : InDom τ Y' (cl x) := by
      simpa [hz0] using hz_inDom 0 (Set.left_mem_Icc.2 zero_le_one)
    have hexp0 : Complex.exp (logSeg F Y' (cl u) (cl x)) = F (cl x) := (hS5 (cl x) hclx_dom).1
    simp only [G, k, hz0, intervalIntegral.integral_same, add_zero, ← hexp0,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hD_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (logSeg F Y' (cl u) (z t) - k t) = 1 := fun t ht => by
    rw [sub_eq_add_neg, Complex.exp_add, (hS5 (z t) (hz_inDom t ht)).1, mul_comm]
    exact (hG_eq t ht).trans hG0
  have hD1 : logSeg F Y' (cl u) (z 1) - k 1 = 0 :=
    eq_zero_of_exp_eq_one_Icc (hH_cont.sub hk_cont)
      (by simp [k, hz0]) hD_exp
  have hlogSeg_diff : logSeg F Y' (cl u) y - logSeg F Y' (cl u) (cl x) =
      ∫ s in (0 : ℝ)..1, φ s := by
    rw [hz1] at hD1
    dsimp only [k] at hD1
    linear_combination hD1
  -- Rewrite `remQ y - remQ (cl x)` as the integral of `∑_i gradRemQ i (z s) * h i`.
  let c₁ : ℂ := ∑ i ∈ Y', gradLog F i (cl u) * h i
  let c₂ : ℂ := ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x j - cl u j) * h i
  let c₃ : ℂ := ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * h j * h i
  have hrem_int : remQ F Y' (cl u) N y - remQ F Y' (cl u) N (cl x) =
      ∫ s in (0 : ℝ)..1, ∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z s) * h i := by
    have hintegrand : (fun s : ℝ => ∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z s) * h i) =
        fun s : ℝ => φ s - ((c₁ + c₂) + (s : ℂ) * c₃) := by
      funext s
      simp only [φ, gradRemQ, sub_mul, sum_sub_distrib, c₁, c₂, c₃, mul_sum]
      have hquad : ∑ i ∈ Y', (∑ j ∈ Y', (N i j : ℂ) * (z s j - cl u j)) * h i =
          (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x j - cl u j) * h i) +
            ∑ i ∈ Y', ∑ j ∈ Y', (s : ℂ) * ((N i j : ℂ) * h j * h i) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [z]
        ring
      rw [hquad]
      ring
    have hint_φ : IntervalIntegrable φ volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one])
    have hint_s : IntervalIntegrable (fun s : ℝ => (s : ℂ) * c₃) volume 0 1 :=
      (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable 0 1
    have hint_poly : IntervalIntegrable (fun s : ℝ => (c₁ + c₂) + (s : ℂ) * c₃) volume 0 1 :=
      intervalIntegrable_const.add hint_s
    rw [hintegrand, intervalIntegral.integral_sub hint_φ hint_poly,
      intervalIntegral.integral_add intervalIntegrable_const hint_s,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_coe_id]
    simp only [sub_zero, one_smul]
    rw [← hlogSeg_diff]
    have hlin_diff :
        (∑ i ∈ Y', gradLog F i (cl u) * (y i - cl u i)) -
          (∑ i ∈ Y', gradLog F i (cl u) * (cl x i - cl u i)) = c₁ := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [h]
      ring
    have hsym_cross :
        ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x i - cl u i) * h j = c₂ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hNsymm j i]
    have hsym_sq :
        ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * h i * h j = c₃ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hquad_diff :
        (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (y i - cl u i) * (y j - cl u j)) -
          (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x i - cl u i) * (cl x j - cl u j)) =
          2 * c₂ + c₃ := by
      have hexp_ij : ∀ i j : V,
          (N i j : ℂ) * (y i - cl u i) * (y j - cl u j) -
            (N i j : ℂ) * (cl x i - cl u i) * (cl x j - cl u j) =
          (N i j : ℂ) * (cl x i - cl u i) * h j +
            (N i j : ℂ) * (cl x j - cl u j) * h i +
            (N i j : ℂ) * h i * h j := fun i j => by
        have hi' : y i - cl u i = (cl x i - cl u i) + h i := by simp only [h]; ring
        have hj' : y j - cl u j = (cl x j - cl u j) + h j := by simp only [h]; ring
        rw [hi', hj']; ring
      rw [← sum_sub_distrib]
      have hrewrite :
          ∑ i ∈ Y', ((∑ j ∈ Y', (N i j : ℂ) * (y i - cl u i) * (y j - cl u j)) -
            ∑ j ∈ Y', (N i j : ℂ) * (cl x i - cl u i) * (cl x j - cl u j)) =
          (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x i - cl u i) * h j) +
            (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (cl x j - cl u j) * h i) +
            (∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * h i * h j) := by
        simp only [← sum_sub_distrib, hexp_ij, sum_add_distrib]
      rw [hrewrite, hsym_cross, hsym_sq]
      change c₂ + c₂ + c₃ = 2 * c₂ + c₃
      ring
    unfold remQ
    linear_combination -hlin_diff - (1 / 2 : ℂ) * hquad_diff
  -- Bound the integral norm using `S5Shape.2` at radius `ρ = 1 + τ`.
  rw [hrem_int]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C * A * (1 + τ) * δ)
    (f := fun s : ℝ => ∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z s) * h i)
    (by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hgrad_bd : ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z s)‖ ≤ C * A * (1 + τ) :=
        ((hS5 (z s) (hz_inDom s hs_icc)).2 (1 + τ) (by linarith) (hz_dist_u s hs_icc)).2
      calc ‖∑ i ∈ Y', gradRemQ F Y' (cl u) N i (z s) * h i‖
          ≤ ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z s) * h i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z s)‖ * ‖h i‖ :=
            sum_congr rfl fun i _ => norm_mul _ _
        _ ≤ ∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z s)‖ * δ :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hyx i hi) (norm_nonneg _)
        _ = (∑ i ∈ Y', ‖gradRemQ F Y' (cl u) N i (z s)‖) * δ := (sum_mul Y' _ δ).symm
        _ ≤ (C * A * (1 + τ)) * δ := mul_le_mul_of_nonneg_right hgrad_bd hδ0
        _ = C * A * (1 + τ) * δ := rfl)
  simpa using hnorm

end N
end SCSparseEmit
end CritFPTAS
