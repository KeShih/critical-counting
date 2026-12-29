import CritFPTAS.SCChainDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SC-CHAIN node `r2_quad` (`proof/chain.md:41–44`), proved sorry-free

Graph-free uniform quadratic Taylor expansion of `log F` on the real cube `[0, 1]^Y` via 1D mean
value theorem along the segment `t ↦ u + t (y - u)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset

section helpers

variable {V : Type*} [DecidableEq V]

private lemma isMultiAffine_dPart {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hF : SCSparse.IsMultiAffine Y F) {i : V} (hi : i ∈ Y) :
    SCSparse.IsMultiAffine (Y.erase i) (SCSparse.dPart F i) := by
  constructor
  · intro y y' hy
    unfold SCSparse.dPart
    have h1 : F (Function.update y i 1) = F (Function.update y' i 1) := by
      refine hF.1 _ _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hy j (mem_erase.2 ⟨hji, hj⟩)]
    have h0 : F (Function.update y i 0) = F (Function.update y' i 0) := by
      refine hF.1 _ _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hy j (mem_erase.2 ⟨hji, hj⟩)]
    rw [h1, h0]
  · intro j hj y
    have hji : j ≠ i := (mem_erase.1 hj).1
    have hjY : j ∈ Y := (mem_erase.1 hj).2
    have h1 := hF.2 j hjY (Function.update y i 1)
    have h0 := hF.2 j hjY (Function.update y i 0)
    have hu1 : Function.update y i 1 j = y j := Function.update_of_ne hji 1 y
    have hu0 : Function.update y i 0 j = y j := Function.update_of_ne hji 0 y
    have hc0 : ∀ v : ℂ, Function.update (Function.update y i v) j 0 =
        Function.update (Function.update y j 0) i v := fun v => Function.update_comm hji.symm _ _ _
    have hc1 : ∀ v : ℂ, Function.update (Function.update y i v) j 1 =
        Function.update (Function.update y j 1) i v := fun v => Function.update_comm hji.symm _ _ _
    unfold SCSparse.dPart at h1 h0 ⊢
    rw [hu1, hc0, hc1] at h1
    rw [hu0, hc0, hc1] at h0
    rw [h1, h0]
    ring

private lemma dPart_affine_other {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hF : SCSparse.IsMultiAffine Y F) {i j : V} (hi : i ∈ Y) (hj : j ∈ Y) (hji : j ≠ i)
    (y : V → ℂ) :
    SCSparse.dPart F j y =
      SCSparse.dPart F j (Function.update y i 0) +
        y i * (SCSparse.dPart F j (Function.update y i 1) -
          SCSparse.dPart F j (Function.update y i 0)) :=
  (isMultiAffine_dPart hF hj).2 i (mem_erase.2 ⟨hji.symm, hi⟩) y

private lemma hasDerivAt_seg_sub {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hF : SCSparse.IsMultiAffine Y F) (a b : V → ℂ) :
    ∀ (S : Finset V), S ⊆ Y → ∀ (c : V → ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ => F (fun v => if v ∈ S then a v + (s : ℂ) * b v else c v))
        (∑ i ∈ S, SCSparse.dPart F i (fun v => if v ∈ S then a v + (t : ℂ) * b v else c v) * b i) t := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ c t
    simp only [notMem_empty, if_false, sum_empty]
    exact hasDerivAt_const t (F c)
  | @insert i S hiS ih =>
    intro hSY c t
    have hiY : i ∈ Y := hSY (mem_insert_self i S)
    have hSY' : S ⊆ Y := (subset_insert i S).trans hSY
    let z : ℝ → V → ℂ := fun s v => if v ∈ insert i S then a v + (s : ℂ) * b v else c v
    let z0 : ℝ → V → ℂ := fun s v => if v ∈ S then a v + (s : ℂ) * b v else Function.update c i 0 v
    let z1 : ℝ → V → ℂ := fun s v => if v ∈ S then a v + (s : ℂ) * b v else Function.update c i 1 v
    have hz0 : ∀ s, Function.update (z s) i 0 = z0 s := fun s => by
      funext v
      by_cases hvi : v = i
      · subst hvi; simp [z0, hiS]
      · simp [z, z0, hvi]
    have hz1 : ∀ s, Function.update (z s) i 1 = z1 s := fun s => by
      funext v
      by_cases hvi : v = i
      · subst hvi; simp [z1, hiS]
      · simp [z, z1, hvi]
    have hEq : ∀ s : ℝ, F (z s) = F (z0 s) + (a i + (s : ℂ) * b i) * (F (z1 s) - F (z0 s)) := by
      intro s
      have h := hF.2 i hiY (z s)
      unfold SCSparse.dPart at h
      rw [hz0 s, hz1 s] at h
      simpa [z, mem_insert_self] using h
    have hd0 : HasDerivAt (fun s : ℝ => F (z0 s))
        (∑ j ∈ S, SCSparse.dPart F j (z0 t) * b j) t := ih hSY' (Function.update c i 0) t
    have hd1 : HasDerivAt (fun s : ℝ => F (z1 s))
        (∑ j ∈ S, SCSparse.dPart F j (z1 t) * b j) t := ih hSY' (Function.update c i 1) t
    have hlin : HasDerivAt (fun s : ℝ => a i + (s : ℂ) * b i) (b i) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (b i)).const_add (a i)
    have htot := hd0.add (hlin.mul (hd1.sub hd0))
    have hfun : (fun s : ℝ => F (z s)) =
        fun s => F (z0 s) + (a i + (s : ℂ) * b i) * (F (z1 s) - F (z0 s)) := funext hEq
    change HasDerivAt (fun s : ℝ => F (z s)) (∑ j ∈ insert i S, SCSparse.dPart F j (z t) * b j) t
    rw [hfun]
    refine htot.congr_deriv ?_
    rw [sum_insert hiS]
    have hdi : SCSparse.dPart F i (z t) = F (z1 t) - F (z0 t) := by
      unfold SCSparse.dPart; rw [hz0 t, hz1 t]
    dsimp only [Pi.sub_apply]
    rw [hdi, mul_comm (F (z1 t) - F (z0 t)) (b i)]
    have hsum : ∑ j ∈ S, SCSparse.dPart F j (z t) * b j =
        (∑ j ∈ S, SCSparse.dPart F j (z0 t) * b j) +
          (a i + (t : ℂ) * b i) *
            ((∑ j ∈ S, SCSparse.dPart F j (z1 t) * b j) -
              (∑ j ∈ S, SCSparse.dPart F j (z0 t) * b j)) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      have hjY : j ∈ Y := hSY' hj
      have haff := dPart_affine_other hF hiY hjY hji (z t)
      rw [hz0 t, hz1 t] at haff
      have hzi : z t i = a i + (t : ℂ) * b i := by simp [z]
      rw [haff, hzi]
      ring
    rw [hsum]
    ring

private lemma hasDerivAt_seg {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hF : SCSparse.IsMultiAffine Y F) (u y : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (SCSparse.cl (fun v => u v + s * (y v - u v))))
      (∑ i ∈ Y, SCSparse.dPart F i (SCSparse.cl (fun v => u v + t * (y v - u v))) *
        ((y i - u i : ℝ) : ℂ)) t := by
  have h := hasDerivAt_seg_sub hF (SCSparse.cl u) (fun v => ((y v - u v : ℝ) : ℂ)) Y subset_rfl
    (SCSparse.cl u) t
  have hfun : (fun s : ℝ => F (SCSparse.cl (fun v => u v + s * (y v - u v)))) =
      fun s : ℝ => F (fun v => if v ∈ Y then SCSparse.cl u v + (s : ℂ) * ((y v - u v : ℝ) : ℂ)
        else SCSparse.cl u v) := by
    funext s
    refine hF.1 _ _ fun i hi => ?_
    simp [SCSparse.cl, hi]
  have hder : (∑ i ∈ Y, SCSparse.dPart F i (SCSparse.cl (fun v => u v + t * (y v - u v))) *
        ((y i - u i : ℝ) : ℂ)) =
      ∑ i ∈ Y, SCSparse.dPart F i
        (fun v => if v ∈ Y then SCSparse.cl u v + (t : ℂ) * ((y v - u v : ℝ) : ℂ)
          else SCSparse.cl u v) * ((y i - u i : ℝ) : ℂ) := by
    refine sum_congr rfl fun i hi => ?_
    congr 1
    unfold SCSparse.dPart
    congr 1 <;> refine hF.1 _ _ fun j hj => ?_ <;> by_cases hji : j = i <;>
      simp [Function.update_of_ne, hji, SCSparse.cl, hj]
  rw [hfun, hder]
  exact h

private lemma hasDerivAt_real_of_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma cl_update (z : V → ℝ) (i : V) (r : ℝ) :
    Function.update (SCSparse.cl z) i (r : ℂ) = SCSparse.cl (Function.update z i r) := by
  funext v
  by_cases h : v = i
  · subst h; simp [SCSparse.cl]
  · simp [SCSparse.cl, Function.update_of_ne h]

private lemma dPart_im_zero {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hpos : ∀ z : V → ℝ, (∀ i ∈ Y, 0 ≤ z i ∧ z i ≤ 1) →
      (F (SCSparse.cl z)).im = 0 ∧ 0 < (F (SCSparse.cl z)).re)
    {z : V → ℝ} (hz : ∀ v ∈ Y, 0 ≤ z v ∧ z v ≤ 1) (i : V) :
    (SCSparse.dPart F i (SCSparse.cl z)).im = 0 := by
  unfold SCSparse.dPart
  have h1 : Function.update (SCSparse.cl z) i 1 = SCSparse.cl (Function.update z i 1) := by
    simpa using cl_update z i 1
  have h0 : Function.update (SCSparse.cl z) i 0 = SCSparse.cl (Function.update z i 0) := by
    simpa using cl_update z i 0
  rw [h1, h0, Complex.sub_im]
  have hz1 : ∀ v ∈ Y, 0 ≤ Function.update z i 1 v ∧ Function.update z i 1 v ≤ 1 := fun v hv => by
    by_cases h : v = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hz v hv
  have hz0 : ∀ v ∈ Y, 0 ≤ Function.update z i 0 v ∧ Function.update z i 0 v ≤ 1 := fun v hv => by
    by_cases h : v = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hz v hv
  rw [(hpos _ hz1).1, (hpos _ hz0).1, sub_self]

private lemma re_div_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a / b).re = a.re / b.re := by
  have ea : a = (a.re : ℂ) := Complex.ext rfl (by simp [ha])
  have eb : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  conv_lhs => rw [ea, eb]
  rw [← Complex.ofReal_div, Complex.ofReal_re]

private lemma d2Part_symm (F : (V → ℂ) → ℂ) {i j : V} (hij : i ≠ j) (z : V → ℂ) :
    SCSparse.d2Part F i j z = SCSparse.d2Part F j i z := by
  unfold SCSparse.d2Part SCSparse.dPart
  rw [Function.update_comm hij 1 1, Function.update_comm hij 1 0,
    Function.update_comm hij 0 1, Function.update_comm hij 0 0]
  ring

private lemma abs_le_of_deriv_le {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (f' t) t)
    {G G' : ℝ → ℝ} (hG0 : G 0 = 0)
    (hGderiv : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt G (G' t) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) b, |f' t| ≤ G' t) :
    |f b| ≤ G b := by
  rcases hb.eq_or_lt with rfl | hbpos
  · simp [hf0, hG0]
  · have hcont : ∀ (h h' : ℝ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt h (h' t) t) →
        ContinuousOn h (Set.Icc 0 b) := fun h h' hh t ht => (hh t ht).continuousAt.continuousWithinAt
    have hup : f b ≤ G b := by
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt (fun s => G s - f s) (G' t - f' t) t :=
        fun t ht => (hGderiv t ht).sub (hderiv t ht)
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => G s - f s)
        (fun s => G' s - f' s) hbpos (hcont _ _ hd) (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
      have h1 : 0 ≤ G' c - f' c := by
        have := (abs_le.1 (hle c ⟨hc.1.le, hc.2.le⟩)).2
        linarith
      rw [hce, hf0, hG0, sub_self, sub_zero, sub_zero, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hdn : -f b ≤ G b := by
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt (fun s => G s + f s) (G' t + f' t) t :=
        fun t ht => (hGderiv t ht).add (hderiv t ht)
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => G s + f s)
        (fun s => G' s + f' s) hbpos (hcont _ _ hd) (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
      have h1 : 0 ≤ G' c + f' c := by
        have := (abs_le.1 (hle c ⟨hc.1.le, hc.2.le⟩)).1
        linarith
      rw [hce, hf0, hG0, add_zero, sub_zero, sub_zero, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    exact abs_le.2 ⟨by linarith, hup⟩

end helpers

/-- Node 6 (`proof/chain.md:41–44`): `(R2)` graph-free quadratic Taylor expansion of `log F` on `[0, 1]^Y`. -/
theorem r2_quad_proof : R2QuadStmt := by
  intro V _ _ Y F u M E_tot hF hu hFu hpos hM0 hM hEtot y hy
  set z : ℝ → V → ℝ := fun s v => u v + s * (y v - u v)
  have hz_cube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Y, 0 ≤ z s v ∧ z s v ≤ 1 := by
    intro s hs v hv
    have hu0 := (hu v hv).1
    have hu1 := (hu v hv).2
    have hy0 := (hy v hv).1
    have hy1 := (hy v hv).2
    have hs0 := hs.1
    have hs1 := hs.2
    constructor <;> dsimp only [z] <;> nlinarith
  have hz0 : z 0 = u := by funext v; simp [z]
  have hz1 : z 1 = y := by funext v; simp [z]
  set φ : ℝ → ℝ := fun s => (F (SCSparse.cl (z s))).re
  set g : ℝ → ℝ := fun s => Real.log (φ s)
  set g1 : ℝ → ℝ := fun s => ∑ i ∈ Y, (SCSparse.gradLog F i (SCSparse.cl (z s))).re * (y i - u i)
  set g2 : ℝ → ℝ := fun s =>
    ∑ i ∈ Y, ∑ j ∈ Y, (SCSparse.hessLog F i j (SCSparse.cl (z s))).re * (y i - u i) * (y j - u j)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      (∑ i ∈ Y, (SCSparse.dPart F i (SCSparse.cl (z s))).re * (y i - u i)) s := by
    intro s
    have h := hasDerivAt_real_of_complex (hasDerivAt_seg hF u y s)
    refine h.congr_deriv ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, z]
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g1 s) s := by
    intro s hs
    have hφpos : 0 < φ s := (hpos (z s) (hz_cube s hs)).2
    have hlog := (hφ_deriv s).log hφpos.ne'
    refine hlog.congr_deriv ?_
    simp only [g1, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have himF := (hpos (z s) (hz_cube s hs)).1
    have himD := dPart_im_zero hpos (hz_cube s hs) i
    unfold SCSparse.gradLog
    rw [re_div_of_im_zero himD himF]
    ring
  have hg1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (g2 s) s := by
    intro s hs
    have hFne : F (SCSparse.cl (z s)) ≠ 0 := by
      intro h0
      have hre := (hpos (z s) (hz_cube s hs)).2
      rw [h0] at hre
      simp at hre
    have hF_c : HasDerivAt (fun t : ℝ => F (SCSparse.cl (z t)))
        (∑ i ∈ Y, SCSparse.dPart F i (SCSparse.cl (z s)) * ((y i - u i : ℝ) : ℂ)) s :=
      hasDerivAt_seg hF u y s
    have hterm : ∀ i ∈ Y, HasDerivAt
        (fun t => (SCSparse.gradLog F i (SCSparse.cl (z t))).re * (y i - u i))
        ((∑ j ∈ Y, (SCSparse.hessLog F i j (SCSparse.cl (z s))).re * (y j - u j)) * (y i - u i))
        s := by
      intro i hi
      have hDi_c : HasDerivAt (fun t : ℝ => SCSparse.dPart F i (SCSparse.cl (z t)))
          (∑ j ∈ Y.erase i, SCSparse.d2Part F i j (SCSparse.cl (z s)) * ((y j - u j : ℝ) : ℂ)) s := by
        have h : HasDerivAt (fun t : ℝ => SCSparse.dPart F i (SCSparse.cl (z t)))
            (∑ j ∈ Y.erase i, SCSparse.dPart (SCSparse.dPart F i) j (SCSparse.cl (z s)) *
              ((y j - u j : ℝ) : ℂ)) s :=
          hasDerivAt_seg (isMultiAffine_dPart hF hi) u y s
        refine h.congr_deriv ?_
        refine sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (mem_erase.1 hj).1
        have hsym : SCSparse.dPart (SCSparse.dPart F i) j (SCSparse.cl (z s)) =
            SCSparse.d2Part F i j (SCSparse.cl (z s)) := by
          change SCSparse.d2Part F j i (SCSparse.cl (z s)) = _
          exact d2Part_symm F hji (SCSparse.cl (z s))
        rw [hsym]
      have hdiv_c : HasDerivAt (fun t : ℝ => SCSparse.gradLog F i (SCSparse.cl (z t)))
          (∑ j ∈ Y, SCSparse.hessLog F i j (SCSparse.cl (z s)) * ((y j - u j : ℝ) : ℂ)) s := by
        have hq : HasDerivAt (fun t : ℝ => SCSparse.gradLog F i (SCSparse.cl (z t))) _ s :=
          hDi_c.div hF_c hFne
        refine hq.congr_deriv ?_
        symm
        rw [← add_sum_erase _ _ hi, ← add_sum_erase Y (fun j => SCSparse.dPart F j (SCSparse.cl (z s)) *
          ((y j - u j : ℝ) : ℂ)) hi]
        have hdiag : SCSparse.hessLog F i i (SCSparse.cl (z s)) * ((y i - u i : ℝ) : ℂ) =
            -(SCSparse.dPart F i (SCSparse.cl (z s)) *
              (SCSparse.dPart F i (SCSparse.cl (z s)) * ((y i - u i : ℝ) : ℂ))) /
              F (SCSparse.cl (z s)) ^ 2 := by
          unfold SCSparse.hessLog SCSparse.gradLog
          rw [if_pos rfl]
          field_simp [hFne]
        rw [hdiag, sum_mul, mul_add, mul_sum, sub_add_eq_sub_sub, sub_div, sub_div, sum_div, sum_div]
        have hoff : ∑ j ∈ Y.erase i, SCSparse.hessLog F i j (SCSparse.cl (z s)) * ((y j - u j : ℝ) : ℂ) =
            (∑ j ∈ Y.erase i,
              SCSparse.d2Part F i j (SCSparse.cl (z s)) * ((y j - u j : ℝ) : ℂ) *
                F (SCSparse.cl (z s)) / F (SCSparse.cl (z s)) ^ 2) -
            ∑ j ∈ Y.erase i,
              SCSparse.dPart F i (SCSparse.cl (z s)) *
                (SCSparse.dPart F j (SCSparse.cl (z s)) * ((y j - u j : ℝ) : ℂ)) /
                F (SCSparse.cl (z s)) ^ 2 := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (mem_erase.1 hj).1.symm
          unfold SCSparse.hessLog
          rw [if_neg hij]
          field_simp [hFne]
        rw [hoff]
        ring
      have hre := (hasDerivAt_real_of_complex hdiv_c).mul_const (y i - u i)
      refine hre.congr_deriv ?_
      rw [Complex.re_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      simp [Complex.mul_re]
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    simp only [g2]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => by ring
  set h : ℝ → ℝ := fun s => g s - g 0 - g1 0 * s - (1 / 2 : ℝ) * g2 0 * s ^ 2
  set h1 : ℝ → ℝ := fun s => g1 s - g1 0 - g2 0 * s
  set h2 : ℝ → ℝ := fun s => g2 s - g2 0
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h1 s) s := by
    intro s hs
    have h1' : HasDerivAt (fun t => g t - g 0) (g1 s) s := (hg_deriv s hs).sub_const (g 0)
    have h2' : HasDerivAt (fun t => g1 0 * t) (g1 0) s := by
      simpa using (hasDerivAt_id s).const_mul (g1 0)
    have h3' : HasDerivAt (fun t => (1 / 2 : ℝ) * g2 0 * t ^ 2) (g2 0 * s) s := by
      have hp := (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * g2 0)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    exact (h1'.sub h2').sub h3'
  have hh1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h1 (h2 s) s := by
    intro s hs
    have h1' : HasDerivAt (fun t => g1 t - g1 0) (g2 s) s := (hg1_deriv s hs).sub_const (g1 0)
    have h2' : HasDerivAt (fun t => g2 0 * t) (g2 0) s := by
      simpa using (hasDerivAt_id s).const_mul (g2 0)
    exact h1'.sub h2'
  have hh2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h2 s| ≤ E_tot := by
    intro s hs
    have hsub : h2 s = ∑ i ∈ Y, ∑ j ∈ Y,
        ((SCSparse.hessLog F i j (SCSparse.cl (z s)) -
          SCSparse.hessLog F i j (SCSparse.cl u)).re) * (y i - u i) * (y j - u j) := by
      simp only [h2, g2, hz0, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Complex.sub_re]
      ring
    rw [hsub]
    calc |∑ i ∈ Y, ∑ j ∈ Y,
            (SCSparse.hessLog F i j (SCSparse.cl (z s)) -
              SCSparse.hessLog F i j (SCSparse.cl u)).re * (y i - u i) * (y j - u j)|
        ≤ ∑ i ∈ Y, |∑ j ∈ Y,
            (SCSparse.hessLog F i j (SCSparse.cl (z s)) -
              SCSparse.hessLog F i j (SCSparse.cl u)).re * (y i - u i) * (y j - u j)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Y, ∑ j ∈ Y,
            |(SCSparse.hessLog F i j (SCSparse.cl (z s)) -
              SCSparse.hessLog F i j (SCSparse.cl u)).re * (y i - u i) * (y j - u j)| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Y, ∑ j ∈ Y, M i j := by
          refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_mul]
          have hdi : |y i - u i| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hu i hi).1, (hu i hi).2, (hy i hi).1, (hy i hi).2]
          have hdj : |y j - u j| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hu j hj).1, (hu j hj).2, (hy j hj).1, (hy j hj).2]
          have hre : |(SCSparse.hessLog F i j (SCSparse.cl (z s)) -
              SCSparse.hessLog F i j (SCSparse.cl u)).re| ≤ M i j :=
            (Complex.abs_re_le_norm _).trans (hM (z s) (hz_cube s hs) i hi j hj)
          calc |(SCSparse.hessLog F i j (SCSparse.cl (z s)) -
                  SCSparse.hessLog F i j (SCSparse.cl u)).re| * |y i - u i| * |y j - u j|
              ≤ M i j * 1 * 1 := by
                refine mul_le_mul (mul_le_mul hre hdi (abs_nonneg _) (hM0 i j)) hdj
                  (abs_nonneg _) (by linarith [hM0 i j])
            _ = M i j := by ring
      _ ≤ E_tot := hEtot
  have hh1_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h1 t| ≤ E_tot * t := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
    exact abs_le_of_deriv_le (G := fun s => E_tot * s) (G' := fun _ => E_tot)
      ht.1 (by dsimp only [h1]; ring) (fun s hs => hh1_deriv s (hsub hs))
      (by ring) (fun s _ => by simpa using (hasDerivAt_id s).const_mul E_tot)
      (fun s hs => hh2_le s (hsub hs))
  have hh_bound : |h 1| ≤ (1 / 2 : ℝ) * E_tot * 1 ^ 2 :=
    abs_le_of_deriv_le (G := fun s => (1 / 2 : ℝ) * E_tot * s ^ 2) (G' := fun s => E_tot * s)
      zero_le_one (by dsimp only [h]; ring) hh_deriv (by ring)
      (fun s _ => by
        have hp := (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * E_tot)
        refine hp.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring)
      hh1_le
  have hg0 : g 0 = 0 := by
    simp [g, φ, hz0, hFu]
  have h1eq : h 1 = Real.log (F (SCSparse.cl y)).re -
      (∑ i ∈ Y, (SCSparse.gradLog F i (SCSparse.cl u)).re * (y i - u i) +
        (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y,
          (SCSparse.hessLog F i j (SCSparse.cl u)).re * (y i - u i) * (y j - u j)) := by
    simp only [h, g, φ, g1, g2, hz0, hz1, hg0]
    ring
  rw [← h1eq]
  simpa using hh_bound

end N
end SCChain
end CritFPTAS
