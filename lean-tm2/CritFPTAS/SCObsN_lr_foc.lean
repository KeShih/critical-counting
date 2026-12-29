import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCClockEst
import CritFPTAS.SCAnDanskin

/-!
# SC-OBS (obligation `scobs`): node `lr_foc` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.lr_foc).
Frozen statement: `SCObsSubNodes.lean:39` (`CritFPTAS.SCObs.lr_foc : LrFocStmt`; proposition
`LrFocStmt`, `SCObsDefsPlan.lean:147`, sha256 `7e78f42d…f9e0`). May assume: `lr_conj` (explicit
hypothesis `H_lr_conj : LrConjStmt`, frozen proposition of `SCObsDefsPlan.lean`).

**Source** (observations.md §3): "The derivatives at the right and left endpoints are strictly
above one and below minus one respectively. By (O4) the maximizing field is unique and interior. It
satisfies `h_i=θw_i(x_i³+B_ix_i)`, `x_i=𝔼_{t,h}X_i`." Uniqueness is not claimed (nor needed).

**Proof.**
1. The box `{h | |h_i| ≤ h₀w_i}` is `Set.pi univ (Icc)`, compact (`isCompact_univ_pi`) and
   contains `0`. `φ^*` is continuous: every `h` is `φ'(y)` (`lr_conj` (1)) and `φ^*` has a
   derivative there (`lr_conj` (4)). `tiltMom` is a finite sum of exponentials. So `LO` is
   continuous and attains `VO = sup` (reuse `SCAn.Danskin.exists_valFn_eq`, `valFn_ge`).
2. Fix `i` with `w_i > 0`, `s₀ = h_i`, `y` with `φ'(y) = h_i`. The slice `g(s) = LO(update h i s)`
   is `exp(−φ^*(s) − c₁) · Σ_I π_I e^{sX_i(I) + c₂(I)}` (`lr_foc_sum_update`), with derivative at
   `s₀` equal to `e^{…} · (N − yT) = e^{…} T (x_i − y)` (`T = tiltMom > 0` by `sum_postLaw`,
   `N = x_i T`).
3. `g` is maximal on `[−h₀w_i, h₀w_i]` at `s₀`; one-sided Fermat (`lr_foc_endpoint`, via
   `IsLocalMaxOn.hasFDerivWithinAt_nonpos` and `sub_mem_posTangentConeAt_of_segment_subset`, the
   pattern of Mathlib's Darboux theorem): `g' ≤ 0` if `s₀` is not the right endpoint, `g' ≥ 0` if it
   is not the left endpoint.
4. `|x_i| ≤ 1` (`p = pOcc ∈ [0,1]`, `X_i ∈ [−1,1]`). If `x_i < y` then `g' < 0`, so `s₀` is the left
   endpoint `−h₀w_i`, whence `y < −1` (`θ(1+B) < h₀`), contradicting `x_i ≥ −1`; symmetrically for
   `x_i > y`. Hence `x_i = y` and `h_i = θw_i(x_i³ + B x_i)`.

Main theorem `CritFPTAS.SCObs.N.lr_foc` (§11.2 convention); `N.lr_foc_proof` is the same theorem
under the name requested by the prover task.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- A sum over `T ∋ i` after updating coordinate `i` of `h` to `s`. -/
theorem lr_foc_sum_update {ι : Type*} [DecidableEq ι] (T : Finset ι) {i : ι} (hi : i ∈ T)
    (h : ι → ℝ) (s : ℝ) (g : ι → ℝ → ℝ) :
    ∑ j ∈ T, g j (Function.update h i s j) = g i s + ∑ j ∈ T.erase i, g j (h j) := by
  rw [← add_sum_erase T _ hi, Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- One-sided Fermat on an interval: at a maximum `c ∈ [a,b]` of `g` with derivative `g'`,
`g' ≤ 0` if `c < b` and `g' ≥ 0` if `a < c`. -/
theorem lr_foc_endpoint {g : ℝ → ℝ} {a b c g' : ℝ} (hmax : IsMaxOn g (Set.Icc a b) c)
    (hc : c ∈ Set.Icc a b) (hg : HasDerivAt g g' c) :
    (c < b → g' ≤ 0) ∧ (a < c → 0 ≤ g') := by
  constructor
  · intro hcb
    have hT : b - c ∈ posTangentConeAt (Set.Icc a b) c :=
      sub_mem_posTangentConeAt_of_segment_subset (by
        rw [segment_eq_Icc hcb.le]; exact Set.Icc_subset_Icc hc.1 le_rfl)
    have := hmax.localize.hasFDerivWithinAt_nonpos
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hg.hasDerivWithinAt) hT
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
    nlinarith
  · intro hac
    have hT : a - c ∈ posTangentConeAt (Set.Icc a b) c :=
      sub_mem_posTangentConeAt_of_segment_subset (by
        rw [segment_symm, segment_eq_Icc hac.le]; exact Set.Icc_subset_Icc le_rfl hc.2)
    have := hmax.localize.hasFDerivWithinAt_nonpos
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hg.hasDerivWithinAt) hT
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
    nlinarith

/-- `p_i = π σ_i ∈ [0,1]`. -/
theorem lr_foc_pOcc_mem {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (i : V) :
    0 ≤ pOcc H lam i ∧ pOcc H lam i ≤ 1 := by
  unfold pOcc hcOcc hcE
  have hZ := Zw_pos (G := H) hlam univ
  have hocc : ∀ J : Finset V, 0 ≤ SCClock.occ i J ∧ SCClock.occ i J ≤ 1 := fun J => by
    unfold SCClock.occ; split_ifs <;> norm_num
  have hnum0 : 0 ≤ ∑ J ∈ indepSets H univ, (∏ v ∈ J, lam v) * SCClock.occ i J :=
    sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hlam v) (hocc J).1
  have hnum1 : ∑ J ∈ indepSets H univ, (∏ v ∈ J, lam v) * SCClock.occ i J ≤ Zw H lam univ := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    calc (∏ v ∈ J, lam v) * SCClock.occ i J ≤ (∏ v ∈ J, lam v) * 1 :=
          mul_le_mul_of_nonneg_left (hocc J).2 (prod_nonneg fun v _ => hlam v)
      _ = _ := mul_one _
  exact ⟨div_nonneg hnum0 hZ.le, (div_le_one hZ).2 hnum1⟩

set_option maxHeartbeats 500000 in
/-- **LR-FOC** (observations.md §3): "The derivatives at the right and left endpoints are strictly
above one and below minus one respectively. By (O4) the maximizing field is unique and interior. It
satisfies `h_i=θw_i(x_i³+B_ix_i)`, `x_i=𝔼_{t,h}X_i`." (Uniqueness is not claimed.) -/
theorem lr_foc (H_lr_conj : LrConjStmt) : LrFocStmt := by
  intro V _ _ H _ lam D w q θ A h₀ ε K k S hθ hh₀ hlam hw hε0 hε1 hS hB
  set M := clockOf H lam D ε with hMdef
  set p := pOcc H lam with hpdef
  have hM : M.Valid := ⟨hlam, hε0, hε1.le⟩
  have hMε : M.ε = ε := rfl
  -- continuity of the conjugates (`lr_conj` (1), (4))
  have hφc : ∀ j ∈ suppW w, Continuous (phiStarO θ (w j) (penB A ε q K k j)) := by
    intro j hj
    have hwj : 0 < w j := (mem_filter.mp hj).2
    have hC := H_lr_conj θ (w j) (penB A ε q K k j) hθ hwj (hB j).1
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨y, hy⟩ := hC.1 x
    have hd := hC.2.2.2.1 y
    rw [hy] at hd
    exact hd.continuousAt
  -- continuity of `LO`
  have hLOc : Continuous (fun h => LO M p w θ A q K S k h) := by
    unfold LO tiltMom ClockData.postE
    rw [hMε]
    refine Continuous.mul ?_ ?_
    · exact (Continuous.neg (continuous_finsetSum _ fun j hj =>
        (hφc j hj).comp (continuous_apply j))).rexp
    · exact continuous_finsetSum _ fun I _ => continuous_const.mul
        ((continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).rexp)
  -- the box
  have hbox : {h : V → ℝ | inBox h₀ w h} =
      Set.univ.pi (fun i => Set.Icc (-(h₀ * w i)) (h₀ * w i)) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, inBox, abs_le]
  have hcpt : IsCompact {h : V → ℝ | inBox h₀ w h} := by
    rw [hbox]; exact isCompact_univ_pi fun i => isCompact_Icc
  have hne : ({h : V → ℝ | inBox h₀ w h}).Nonempty :=
    ⟨0, fun i => by simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hh₀.le (hw i)⟩
  -- a maximizer (reuse `SCAn.Danskin`)
  obtain ⟨h, hhbox, hhval⟩ := SCAn.Danskin.exists_valFn_eq (g := fun _ => LO M p w θ A q K S k)
    (t := 0) hcpt hne hLOc.continuousOn
  have hmax : ∀ h' ∈ {h : V → ℝ | inBox h₀ w h}, LO M p w θ A q K S k h' ≤
      LO M p w θ A q K S k h := fun h' hh' => by
    rw [hhval]; exact SCAn.Danskin.valFn_ge (g := fun _ => LO M p w θ A q K S k) (t := 0)
      hcpt hLOc.continuousOn hh'
  refine ⟨h, hhbox, hhval, ?_⟩
  -- the first-order condition
  intro i hi
  have hwi : 0 < w i := (mem_filter.mp hi).2
  set B := penB A ε q K k i with hBdef
  have hB0 : 0 ≤ B := (hB i).1
  have hBlt : θ * (1 + B) < h₀ := (hB i).2
  have hC := H_lr_conj θ (w i) B hθ hwi hB0
  obtain ⟨y, hy⟩ := hC.1 (h i)
  have hφd : HasDerivAt (phiStarO θ (w i) B) y (h i) := by
    have := hC.2.2.2.1 y; rwa [hy] at this
  set c₁ := ∑ j ∈ (suppW w).erase i, phiStarO θ (w j) (penB A ε q K k j) (h j) with hc₁
  set c₂ : Finset V → ℝ := fun I => ∑ j ∈ univ.erase i, h j * (occ j I - p j) with hc₂
  -- the slice
  have hupd : ∀ s, LO M p w θ A q K S k (Function.update h i s) =
      Real.exp (-(phiStarO θ (w i) B s + c₁)) *
        ∑ I ∈ indepSets H univ, M.postLaw S k I * Real.exp (s * (occ i I - p i) + c₂ I) := by
    intro s
    have e1 := lr_foc_sum_update (suppW w) hi h s
      (fun j x => phiStarO θ (w j) (penB A ε q K k j) x)
    have e2 := fun I : Finset V => lr_foc_sum_update univ (mem_univ i) h s
      (fun j x => x * (occ j I - p j))
    unfold LO tiltMom ClockData.postE
    rw [hMε, e1]
    congr 1
    refine sum_congr rfl fun I _ => ?_
    beta_reduce
    rw [e2 I]
  have hsplit : ∀ I : Finset V, ∑ j, h j * (occ j I - p j) = h i * (occ i I - p i) + c₂ I := by
    intro I
    have := lr_foc_sum_update univ (mem_univ i) h (h i) (fun j x => x * (occ j I - p j))
    simp only [Function.update_eq_self] at this
    exact this
  set T := ∑ I ∈ indepSets H univ, M.postLaw S k I * Real.exp (h i * (occ i I - p i) + c₂ I)
    with hTdef
  set N := ∑ I ∈ indepSets H univ, M.postLaw S k I *
    (Real.exp (h i * (occ i I - p i) + c₂ I) * (occ i I - p i)) with hNdef
  set E := Real.exp (-(phiStarO θ (w i) B (h i) + c₁)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hderiv : HasDerivAt (fun s => LO M p w θ A q K S k (Function.update h i s))
      (E * (-y) * T + E * N) (h i) := by
    have hfun : (fun s => LO M p w θ A q K S k (Function.update h i s)) = fun s =>
        Real.exp (-(phiStarO θ (w i) B s + c₁)) *
          ∑ I ∈ indepSets H univ, M.postLaw S k I * Real.exp (s * (occ i I - p i) + c₂ I) :=
      funext hupd
    rw [hfun]
    have h2 := ((hφd.add_const c₁).neg).exp
    have h4 : HasDerivAt (fun s => ∑ I ∈ indepSets H univ,
        M.postLaw S k I * Real.exp (s * (occ i I - p i) + c₂ I)) N (h i) :=
      HasDerivAt.fun_sum fun I _ =>
        (((hasDerivAt_mul_const (occ i I - p i)).add_const (c₂ I)).exp).const_mul
          (M.postLaw S k I)
    exact h2.mul h4
  -- `T = tiltMom > 0` and `x_i T = N`
  have hTm : tiltMom M p h S k = T := by
    unfold tiltMom ClockData.postE
    refine sum_congr rfl fun I _ => ?_
    beta_reduce
    rw [hsplit I]
  have hπ0 : ∀ I, 0 ≤ M.postLaw S k I := fun I => ClockData.postLaw_nonneg hM S k I
  have hsum1 : ∑ I ∈ indepSets H univ, M.postLaw S k I = 1 := ClockData.sum_postLaw hM hS k
  have hTpos : 0 < T := by
    obtain ⟨I, hI, hpos⟩ : ∃ I ∈ indepSets H univ, 0 < M.postLaw S k I := by
      by_contra hne'
      push Not at hne'
      have := sum_nonpos hne'
      linarith
    exact sum_pos' (fun J _ => mul_nonneg (hπ0 J) (Real.exp_pos _).le)
      ⟨I, hI, mul_pos hpos (Real.exp_pos _)⟩
  have hNm : tiltMean M p h S k i * T = N := by
    unfold tiltMean
    rw [hTm, div_mul_cancel₀ _ hTpos.ne']
    unfold ClockData.postE
    refine sum_congr rfl fun I _ => ?_
    beta_reduce
    rw [hsplit I]; ring
  set x := tiltMean M p h S k i with hxdef
  have hX : ∀ I : Finset V, -1 ≤ occ i I - p i ∧ occ i I - p i ≤ 1 := by
    intro I
    have hp := lr_foc_pOcc_mem H hlam i
    have : 0 ≤ SCClock.occ i I ∧ SCClock.occ i I ≤ 1 := by
      unfold SCClock.occ; split_ifs <;> norm_num
    constructor <;> linarith [this.1, this.2, hp.1, hp.2]
  have hNT : N ≤ T := by
    refine sum_le_sum fun I _ => ?_
    have he := Real.exp_pos (h i * (occ i I - p i) + c₂ I)
    have : Real.exp (h i * (occ i I - p i) + c₂ I) * (occ i I - p i) ≤
        Real.exp (h i * (occ i I - p i) + c₂ I) := mul_le_of_le_one_right he.le (hX I).2
    exact mul_le_mul_of_nonneg_left this (hπ0 I)
  have hTN : -T ≤ N := by
    rw [neg_le_iff_add_nonneg, hTdef, hNdef, ← sum_add_distrib]
    refine sum_nonneg fun I _ => ?_
    have he := Real.exp_pos (h i * (occ i I - p i) + c₂ I)
    have h1 : 0 ≤ Real.exp (h i * (occ i I - p i) + c₂ I) * (occ i I - p i) +
        Real.exp (h i * (occ i I - p i) + c₂ I) := by
          simpa only [mul_neg_one, neg_le_iff_add_nonneg] using
            mul_le_mul_of_nonneg_left (hX I).1 he.le
    rw [← mul_add]
    exact mul_nonneg (hπ0 I) h1
  have hx1 : x ≤ 1 := (mul_le_mul_iff_left₀ hTpos).mp (by rw [one_mul, hNm]; exact hNT)
  have hx1' : -1 ≤ x := (mul_le_mul_iff_left₀ hTpos).mp (by rw [neg_one_mul, hNm]; exact hTN)
  have hg' : E * (-y) * T + E * N = E * T * (x - y) := by rw [← hNm]; ring
  -- maximality of the slice
  have hgmax : IsMaxOn (fun s => LO M p w θ A q K S k (Function.update h i s))
      (Set.Icc (-(h₀ * w i)) (h₀ * w i)) (h i) := by
    rw [isMaxOn_iff]
    intro s hs
    simp only [Function.update_eq_self]
    refine hmax _ fun j => ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, abs_le]; exact hs
    · rw [Function.update_of_ne hj]; exact hhbox j
  have hmem : h i ∈ Set.Icc (-(h₀ * w i)) (h₀ * w i) := abs_le.mp (hhbox i)
  obtain ⟨hR, hL⟩ := lr_foc_endpoint hgmax hmem hderiv
  have hET : 0 < E * T := mul_pos hE hTpos
  have hwB : 0 < w i * (h₀ - θ * (1 + B)) := mul_pos hwi (sub_pos.2 hBlt)
  have hθw : 0 < θ * w i := mul_pos hθ hwi
  have hxy : x = y := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso
      have hneg : E * (-y) * T + E * N < 0 := by
        rw [hg']; exact mul_neg_of_pos_of_neg hET (sub_neg.2 hlt)
      have hci : h i ≤ -(h₀ * w i) := by
        by_contra hc; push Not at hc; exact absurd (hL hc) (not_le.2 hneg)
      have hy1 : y < -1 := by
        by_contra hy1
        push Not at hy1
        have hq : 0 ≤ (y + 1) * (y ^ 2 - y + 1) :=
          mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 1 / 2)])
        have h3 : -1 ≤ y ^ 3 := by linarith [hq]
        have hBy : B * (-1) ≤ B * y := mul_le_mul_of_nonneg_left hy1 hB0
        have : θ * w i * (-(1 + B)) ≤ θ * w i * (y ^ 3 + B * y) :=
          mul_le_mul_of_nonneg_left (by linarith) hθw.le
        linarith
      linarith
    · exact heq
    · exfalso
      have hpos : 0 < E * (-y) * T + E * N := by
        rw [hg']; exact mul_pos hET (sub_pos.2 hgt)
      have hci : h₀ * w i ≤ h i := by
        by_contra hc; push Not at hc; exact absurd (hR hc) (not_le.2 hpos)
      have hy1 : 1 < y := by
        by_contra hy1
        push Not at hy1
        have hq : 0 ≤ (1 - y) * (y ^ 2 + y + 1) :=
          mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y + 1 / 2)])
        have h3 : y ^ 3 ≤ 1 := by linarith [hq]
        have hBy : B * y ≤ B * 1 := mul_le_mul_of_nonneg_left hy1 hB0
        have : θ * w i * (y ^ 3 + B * y) ≤ θ * w i * (1 + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hθw.le
        linarith
      linarith
  rw [← hy, hxy]

/-- The same theorem under the name requested by the prover task. -/
theorem lr_foc_proof (H_lr_conj : LrConjStmt) : LrFocStmt := lr_foc H_lr_conj

end CritFPTAS.SCObs.N
