import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[I6M]` (`i6_marks`): (I6) at the hard-label marks

Proves `CritFPTAS.SCInterp.N.i6_marks_proof : I6MStmt d Qd` (`interpolation.md:116–125`, R-14, G5 S1),
matching the frozen statement `SCInterpNodes.lean:99` verbatim.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-! ## §1. Analytic, Bernoulli, and Lemma S1 helpers -/

private theorem quad_nonempty {d m : ℕ} (Qd : Quadrature d m) : Nonempty (Fin m) := by
  by_contra h
  have : IsEmpty (Fin m) := not_nonempty_iff.1 h
  have h0 := Qd.exact 0 (Nat.zero_le _)
  simp at h0

private theorem quad_margin {d m : ℕ} (Qd : Quadrature d m) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ l : Fin m, τ ≤ Qd.node l ∧ Qd.node l + τ ≤ 1 := by
  have : Nonempty (Fin m) := quad_nonempty Qd
  set τ : ℝ := univ.inf' univ_nonempty (fun l : Fin m => min (Qd.node l) (1 - Qd.node l))
  have hτ : 0 < τ := by
    rw [Finset.lt_inf'_iff]
    intro l _
    have hl := Qd.node_mem l
    exact lt_min hl.1 (by linarith)
  refine ⟨τ, hτ, fun l => ?_⟩
  have hle : τ ≤ min (Qd.node l) (1 - Qd.node l) := Finset.inf'_le _ (mem_univ l)
  exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩

private theorem weighted_holder {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, w i * (a i * b i) ≤
      (∑ i ∈ s, w i * a i ^ p) ^ (1 / p) * (∑ i ∈ s, w i * b i ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  set f : ι → ℝ := fun i => w i ^ (1 / p) * a i
  set g : ι → ℝ := fun i => w i ^ (1 / q) * b i
  have h1 : ∑ i ∈ s, w i * (a i * b i) = ∑ i ∈ s, f i * g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [f, g]
    by_cases hwi : w i = 0
    · rw [hwi, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]; ring
    · have hwpos : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hwi)
      calc w i * (a i * b i) = w i ^ (1 / p + 1 / q) * (a i * b i) := by rw [hinv, Real.rpow_one]
        _ = (w i ^ (1 / p) * w i ^ (1 / q)) * (a i * b i) := by rw [Real.rpow_add hwpos]
        _ = (w i ^ (1 / p) * a i) * (w i ^ (1 / q) * b i) := by ring
  have h2 : ∑ i ∈ s, |f i| ^ p = ∑ i ∈ s, w i * a i ^ p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [f]
    have hnn : 0 ≤ w i ^ (1 / p) * a i := mul_nonneg (Real.rpow_nonneg (hw i hi) _) (ha i hi)
    rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (ha i hi),
      ← Real.rpow_mul (hw i hi), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h3 : ∑ i ∈ s, |g i| ^ q = ∑ i ∈ s, w i * b i ^ q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [g]
    have hnn : 0 ≤ w i ^ (1 / q) * b i := mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hb i hi)
    rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (hb i hi),
      ← Real.rpow_mul (hw i hi), one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [h1, ← h2, ← h3]
  exact Real.inner_le_Lp_mul_Lq s f g hpq

private theorem bernW_nonneg_of_mem {ι : Type*} [DecidableEq ι] (Y : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) {S : Finset ι} (hS : S ⊆ Y) :
    0 ≤ SCScores.bernW Y u S := by
  unfold SCScores.bernW
  refine mul_nonneg (Finset.prod_nonneg fun i hi => (hu i (hS hi)).1)
    (Finset.prod_nonneg fun i hi => by linarith [(hu i (mem_sdiff.1 hi).1).2])

private theorem sum_bernW_eq_one {ι : Type*} [DecidableEq ι] (Y : Finset ι) (u : ι → ℝ) :
    ∑ S ∈ Y.powerset, SCScores.bernW Y u S = 1 := by
  have h := Finset.prod_add (f := u) (g := fun i => 1 - u i) Y
  have h1 : ∏ i ∈ Y, (u i + (1 - u i)) = 1 := by
    rw [Finset.prod_congr rfl (fun i _ => by ring : ∀ i ∈ Y, u i + (1 - u i) = 1), Finset.prod_const_one]
  rw [h1] at h
  exact h.symm

private theorem pinGlue_indL_eq {V : Type*} [DecidableEq V] {X Y U S : Finset V}
    (hU : U ⊆ X \ Y) (hS : S ⊆ Y) :
    pinGlue Y (SCScores.indL S) U = SCScores.indL (S ∪ U) := by
  funext i
  unfold pinGlue SCScores.indL
  by_cases hiY : i ∈ Y
  · have hiU : i ∉ U := fun h => (mem_sdiff.1 (hU h)).2 hiY
    simp [hiY, hiU]
  · have hiS : i ∉ S := fun h => hiY (hS h)
    simp [hiY, hiS]

private theorem bernExp_pinGlue {V : Type*} [DecidableEq V] {X Y U : Finset V}
    (hY : Y ⊆ X) (hU : U ⊆ X \ Y) (ρ_Y : V → ℝ) (g : Finset V → ℝ) :
    SCScores.bernExp Y ρ_Y (fun S => g (S ∪ U)) =
      SCScores.bernExp X (pinGlue Y ρ_Y U) g := by
  unfold SCScores.bernExp
  symm
  have hdisj : Disjoint Y U := disjoint_left.2 fun i hiY hiU => (mem_sdiff.1 (hU hiU)).2 hiY
  have hsubX : ∀ S ∈ Y.powerset, S ∪ U ∈ X.powerset := fun S hS =>
    mem_powerset.2 (union_subset ((mem_powerset.1 hS).trans hY) (hU.trans sdiff_subset))
  have hzero : ∀ W ∈ X.powerset, (¬ (U ⊆ W ∧ W ⊆ Y ∪ U)) →
      SCScores.bernW X (pinGlue Y ρ_Y U) W * g W = 0 := by
    intro W hW hnot
    have hWX : W ⊆ X := mem_powerset.1 hW
    have hbw : SCScores.bernW X (pinGlue Y ρ_Y U) W = 0 := by
      unfold SCScores.bernW
      by_cases hUW : U ⊆ W
      · have hnot2 : ¬ W ⊆ Y ∪ U := fun h => hnot ⟨hUW, h⟩
        rw [Finset.not_subset] at hnot2
        obtain ⟨i, hiW, hiYU⟩ := hnot2
        have hiY : i ∉ Y := fun h => hiYU (mem_union_left _ h)
        have hiU : i ∉ U := fun h => hiYU (mem_union_right _ h)
        have hpi : pinGlue Y ρ_Y U i = 0 := by simp [pinGlue, hiY, hiU]
        rw [Finset.prod_eq_zero hiW hpi, zero_mul]
      · rw [Finset.not_subset] at hUW
        obtain ⟨i, hiU, hiW⟩ := hUW
        have hiX : i ∈ X := (mem_sdiff.1 (hU hiU)).1
        have hiY : i ∉ Y := (mem_sdiff.1 (hU hiU)).2
        have hiXW : i ∈ X \ W := mem_sdiff.2 ⟨hiX, hiW⟩
        have hpi : 1 - pinGlue Y ρ_Y U i = 0 := by simp [pinGlue, hiY, hiU]
        rw [Finset.prod_eq_zero hiXW hpi, mul_zero]
    rw [hbw, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun W => U ⊆ W ∧ W ⊆ Y ∪ U) (fun W hW hne => by
    by_contra hnot; exact hne (hzero W hW hnot))]
  refine Finset.sum_bij (fun W _ => W ∩ Y) ?_ ?_ ?_ ?_
  · intro W _
    exact mem_powerset.2 inter_subset_right
  · intro W₁ hW₁ W₂ hW₂ heq
    obtain ⟨_, hU₁, hYU₁⟩ := mem_filter.1 hW₁
    obtain ⟨_, hU₂, hYU₂⟩ := mem_filter.1 hW₂
    have hrec : ∀ W, U ⊆ W → W ⊆ Y ∪ U → W = (W ∩ Y) ∪ U := fun W h1 h2 => by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.1 (h2 hx) with hxY | hxU
        · exact Or.inl ⟨hx, hxY⟩
        · exact Or.inr hxU
      · rintro (⟨hx, _⟩ | hxU)
        · exact hx
        · exact h1 hxU
    rw [hrec W₁ hU₁ hYU₁, hrec W₂ hU₂ hYU₂, heq]
  · intro S hS
    have hSY : S ⊆ Y := mem_powerset.1 hS
    refine ⟨S ∪ U, mem_filter.2 ⟨hsubX S hS, subset_union_right,
      union_subset_union_left hSY⟩, ?_⟩
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxS | hxU, hxY⟩
      · exact hxS
      · exact absurd hxU (disjoint_left.1 hdisj hxY)
    · intro hxS; exact ⟨Or.inl hxS, hSY hxS⟩
  · intro W hW
    obtain ⟨hWX, hUW, hWYU⟩ := mem_filter.1 hW
    have hWX' : W ⊆ X := mem_powerset.1 hWX
    have hWeq : (W ∩ Y) ∪ U = W := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | hxU); exact hx; exact hUW hxU
      · intro hx; rcases mem_union.1 (hWYU hx) with hxY | hxU
        · exact Or.inl ⟨hx, hxY⟩
        · exact Or.inr hxU
    dsimp only
    rw [hWeq]
    congr 1
    unfold SCScores.bernW
    have hWsplit : W = (W ∩ Y) ∪ U := hWeq.symm
    have hWdisj : Disjoint (W ∩ Y) U := disjoint_left.2 fun x hx =>
      disjoint_left.1 hdisj (mem_inter.1 hx).2
    have h1 : ∏ i ∈ W, pinGlue Y ρ_Y U i = ∏ i ∈ W ∩ Y, ρ_Y i := by
      conv_lhs => rw [hWsplit]
      rw [Finset.prod_union hWdisj]
      have hU1 : ∏ i ∈ U, pinGlue Y ρ_Y U i = 1 := Finset.prod_eq_one fun i hi => by
        have hiY : i ∉ Y := disjoint_right.1 hdisj hi
        simp [pinGlue, hiY, hi]
      rw [hU1, mul_one]
      exact Finset.prod_congr rfl fun i hi => by simp [pinGlue, (mem_inter.1 hi).2]
    have hSdiff : X \ W = (Y \ (W ∩ Y)) ∪ ((X \ Y) \ U) := by
      ext x; simp only [mem_sdiff, mem_union, mem_inter]
      constructor
      · rintro ⟨hxX, hxW⟩
        by_cases hxY : x ∈ Y
        · exact Or.inl ⟨hxY, fun h => hxW h.1⟩
        · exact Or.inr ⟨⟨hxX, hxY⟩, fun hxU => hxW (hUW hxU)⟩
      · rintro (⟨hxY, hnot⟩ | ⟨⟨hxX, hxY⟩, hxU⟩)
        · exact ⟨hY hxY, fun hxW => hnot ⟨hxW, hxY⟩⟩
        · refine ⟨hxX, fun hxW => ?_⟩
          rcases mem_union.1 (hWYU hxW) with h | h
          · exact hxY h
          · exact hxU h
    have hSdisj : Disjoint (Y \ (W ∩ Y)) ((X \ Y) \ U) := disjoint_left.2 fun x hx hx' =>
      (mem_sdiff.1 (mem_sdiff.1 hx').1).2 (mem_sdiff.1 hx).1
    have h2 : ∏ i ∈ X \ W, (1 - pinGlue Y ρ_Y U i) = ∏ i ∈ Y \ (W ∩ Y), (1 - ρ_Y i) := by
      rw [hSdiff, Finset.prod_union hSdisj]
      have hR1 : ∏ i ∈ (X \ Y) \ U, (1 - pinGlue Y ρ_Y U i) = 1 := Finset.prod_eq_one fun i hi => by
        have hiY : i ∉ Y := (mem_sdiff.1 (mem_sdiff.1 hi).1).2
        have hiU : i ∉ U := (mem_sdiff.1 hi).2
        simp [pinGlue, hiY, hiU]
      rw [hR1, mul_one]
      exact Finset.prod_congr rfl fun i hi => by simp [pinGlue, (mem_sdiff.1 hi).1]
    rw [h1, h2]

private theorem labF_pos {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) : 0 < SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hlam := lamc_pos hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < qd d := by unfold qd; exact div_pos (by linarith) (by linarith)
  have hq1 : qd d ≤ 1 := by unfold qd; rw [div_le_one (by linarith)]; linarith
  have hinv : 1 ≤ 1 / qd d := by rw [le_div_iff₀ hq0]; linarith
  have hX : ∀ (J : Finset V) (i : V), -1 ≤ AH.Xsp (d := d) J (some i) := fun J i => by
    have e : AH.Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
    rw [e]; split_ifs
    · simp
    · have : (0 : ℝ) ≤ (1 - 0) / qd d := by rw [sub_zero]; positivity
      linarith
  have hterm : ∀ J ∈ indepSets P.GS (SCClkRows.extV P l),
      0 ≤ (∏ v ∈ J, (fun _ => lamc d) v) *
        ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) J (some i)) := fun J _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => hlam.le)
      (Finset.prod_nonneg fun i hi => by
        obtain ⟨hu0, hu1⟩ := hu i hi
        have := mul_le_mul_of_nonneg_left (hX J i) hu0
        nlinarith)
  have hempty : 0 < (∏ v ∈ (∅ : Finset V), (fun _ => lamc d) v) *
      ∏ i ∈ SCForest.exX P l, (1 + u i * AH.Xsp (d := d) ∅ (some i)) := by
    rw [Finset.prod_empty, one_mul]
    refine Finset.prod_pos fun i hi => ?_
    obtain ⟨hu0, -⟩ := hu i hi
    have h0 : AH.Xsp (d := d) (∅ : Finset V) (some i) = 1 / qd d - 1 := by
      have e : AH.Xsp (d := d) (∅ : Finset V) (some i) =
          (1 - (if i ∈ (∅ : Finset V) then (1 : ℝ) else 0)) / qd d - 1 := rfl
      rw [e]; simp
    rw [h0]
    have : 0 ≤ u i * (1 / qd d - 1) := mul_nonneg hu0 (by linarith)
    linarith
  refine div_pos ?_ (SCClock.Zw_pos (fun _ => hlam.le) _)
  exact lt_of_lt_of_le hempty (Finset.single_le_sum hterm (SCClock.empty_mem_indepSets _))

private theorem maEval_update_sub {ι : Type*} [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ)
    (u : ι → ℝ) (i : ι) :
    SCScores.maEval X c (Function.update u i 1) - SCScores.maEval X c (Function.update u i 0) =
      SCScores.maDer X c {i} u := by
  unfold SCScores.maEval SCScores.maDer
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not X.powerset (fun D => i ∈ D)]
  have hnot : ∑ D ∈ X.powerset.filter (fun D => i ∉ D),
      (c D * ∏ j ∈ D, Function.update u i 1 j - c D * ∏ j ∈ D, Function.update u i 0 j) = 0 := by
    refine Finset.sum_eq_zero fun D hD => ?_
    have hiD : i ∉ D := (mem_filter.1 hD).2
    have h1 : ∏ j ∈ D, Function.update u i 1 j = ∏ j ∈ D, u j :=
      Finset.prod_congr rfl fun j hj => Function.update_of_ne (fun (h : j = i) => hiD (h ▸ hj)) _ _
    have h0 : ∏ j ∈ D, Function.update u i 0 j = ∏ j ∈ D, u j :=
      Finset.prod_congr rfl fun j hj => Function.update_of_ne (fun (h : j = i) => hiD (h ▸ hj)) _ _
    rw [h1, h0, sub_self]
  rw [hnot, add_zero]
  have hfilt : X.powerset.filter (fun D => i ∈ D) = X.powerset.filter (fun D => {i} ⊆ D) :=
    Finset.filter_congr fun D _ => by simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hiD : i ∈ D := singleton_subset_iff.1 (mem_filter.1 hD).2
  rw [← Finset.mul_prod_erase D _ hiD, ← Finset.mul_prod_erase D _ hiD,
    Function.update_self, Function.update_self]
  have h1 : ∏ j ∈ D.erase i, Function.update u i 1 j = ∏ j ∈ D \ {i}, u j := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  rw [h1]; ring

/-- Multiaffinity mean and Lemma S1 (`SCGen.lemmaS1`) for `SCScores.labF` on `Y ⊆ exX P l`. -/
private theorem labF_mean_and_s1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {Y U : Finset V}
    (hY : Y ⊆ SCForest.exX P l) (hU : U ⊆ SCForest.exX P l \ Y)
    (ρ_Y : V → ℝ) {τ h : ℝ} (hτ : 0 < τ)
    (hlo : ∀ i ∈ Y, τ ≤ ρ_Y i) (hhi : ∀ i ∈ Y, ρ_Y i + τ ≤ 1) (hh : 1 ≤ h) :
    SCScores.bernExp Y ρ_Y (fun S => SCScores.labF P l (SCScores.indL (S ∪ U))) =
        SCScores.labF P l (pinGlue Y ρ_Y U) ∧
      SCScores.labF P l (pinGlue Y ρ_Y U) ^ h *
        Real.exp ((h - 1) * τ ^ 2 *
          (∑ i ∈ Y, SCScores.maZ (SCForest.exX P l) (SCScores.labCoef P l)
            (pinGlue Y ρ_Y U) i ^ 2) / 2) ≤
        SCScores.bernExp Y ρ_Y (fun S => SCScores.labF P l (SCScores.indL (S ∪ U)) ^ h) := by
  classical
  set X := SCForest.exX P l with hXdef
  set k := Y.card
  let e : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let toSet : (Fin k → Bool) → Finset V := fun x =>
    Y.filter (fun i => if hi : i ∈ Y then x (e.symm ⟨i, hi⟩) = true else false)
  let extV' : (Fin k → ℝ) → V → ℝ := fun v =>
    pinGlue Y (fun i => if hi : i ∈ Y then v (e.symm ⟨i, hi⟩) else 0) U
  let g : (Fin k → Bool) → ℝ := fun x => SCScores.labF P l (SCScores.indL (toSet x ∪ U))
  set u : Fin k → ℝ := fun j => ρ_Y (e j).1 with hu_def
  have htoSet_sub : ∀ x, toSet x ⊆ Y := fun _ => filter_subset _ _
  have hext_bool : ∀ x : Fin k → Bool,
      extV' (fun j => if x j then 1 else 0) = SCScores.indL (toSet x ∪ U) := by
    intro x
    rw [← pinGlue_indL_eq hU (htoSet_sub x)]
    funext i
    unfold extV' pinGlue SCScores.indL
    by_cases hiY : i ∈ Y
    · simp [hiY, toSet]
    · simp [hiY]
  have hext_u : extV' u = pinGlue Y ρ_Y U := by
    funext i
    unfold extV' pinGlue
    by_cases hiY : i ∈ Y
    · simp [hiY, hu_def]
    · simp [hiY]
  have hmlExt : ∀ v : Fin k → ℝ, SCGen.mlExt g v = SCScores.labF P l (extV' v) := by
    intro v
    have hZw0 := (SCClock.Zw_pos (G := P.GS) (b := fun _ => lamc d)
      (fun _ => (lamc_pos hd).le) (SCClkRows.extV P l)).ne'
    let wt : indepSets P.GS (SCClkRows.extV P l) → ℝ := fun J =>
      ((∏ x ∈ J.1, lamc d) *
        ∏ i ∈ X \ Y, (1 + (if i ∈ U then (1 : ℝ) else 0) * AH.Xsp (d := d) J.1 (some i))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l)
    let α : Fin k → indepSets P.GS (SCClkRows.extV P l) → ℝ := fun _ _ => 1
    let β : Fin k → indepSets P.GS (SCClkRows.extV P l) → ℝ := fun j J =>
      AH.Xsp (d := d) J.1 (some (e j).1)
    have hlab : ∀ w : Fin k → ℝ,
        SCScores.labF P l (extV' w) = ∑ J : indepSets P.GS (SCClkRows.extV P l),
          wt J * ∏ j : Fin k, (α j J + w j * β j J) := by
      intro w
      unfold SCScores.labF SCClock.hcE
      rw [Finset.sum_div, ← Finset.sum_coe_sort (indepSets P.GS (SCClkRows.extV P l))]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hXsplit : ∏ i ∈ X, (1 + extV' w i * AH.Xsp (d := d) J.1 (some i)) =
          (∏ i ∈ X \ Y, (1 + (if i ∈ U then (1 : ℝ) else 0) * AH.Xsp (d := d) J.1 (some i))) *
            ∏ j : Fin k, (α j J + w j * β j J) := by
        rw [← Finset.prod_sdiff hY]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hiY : i ∉ Y := (mem_sdiff.1 hi).2
          simp [extV', pinGlue, hiY]
        · rw [← Finset.prod_coe_sort Y]
          refine (Fintype.prod_equiv e (fun j => α j J + w j * β j J)
            (fun y : Y => 1 + extV' w y.1 * AH.Xsp (d := d) J.1 (some y.1)) fun j => ?_).symm
          simp [α, β, extV', pinGlue, (e j).2]
      dsimp only
      rw [← hXdef, hXsplit]
      simp only [wt]; ring
    have hprod := SCGen.mlExt_eq_of_prodAffine wt α β v
    rw [← hlab v] at hprod
    rw [hprod]
    congr 1
    funext x
    rw [← hlab (fun j => if x j then 1 else 0), hext_bool x]
  have hbern_eq : ∀ φ : Finset V → ℝ,
      ∑ x : Fin k → Bool, SCGen.bernW u x * φ (toSet x) = SCScores.bernExp Y ρ_Y φ := by
    intro φ
    unfold SCScores.bernExp
    refine Finset.sum_bij (fun x _ => toSet x) ?_ ?_ ?_ ?_
    · intro x _; exact mem_powerset.2 (htoSet_sub x)
    · intro x₁ _ x₂ _ heq
      funext j
      have hmem : (e j).1 ∈ toSet x₁ ↔ (e j).1 ∈ toSet x₂ := by rw [heq]
      have hej : (⟨(e j).1, (e j).2⟩ : Y) = e j := Subtype.eta _ _
      simp only [toSet, mem_filter, (e j).2, ↓reduceDIte, hej, Equiv.symm_apply_apply, true_and] at hmem
      exact Bool.eq_iff_iff.2 hmem
    · intro S hS
      refine ⟨fun j => decide ((e j).1 ∈ S), mem_univ _, ?_⟩
      ext i
      simp only [toSet, mem_filter]
      constructor
      · rintro ⟨hiY, h⟩
        simp only [hiY, ↓reduceDIte, Equiv.apply_symm_apply, decide_eq_true_eq] at h
        exact h
      · intro hiS
        have hiY : i ∈ Y := mem_powerset.1 hS hiS
        exact ⟨hiY, by simp [hiY, hiS]⟩
    · intro x _
      congr 1
      unfold SCGen.bernW SCScores.bernW
      have hYsplit : ∏ j : Fin k, (if x j then u j else 1 - u j) =
          ∏ i ∈ Y, (if i ∈ toSet x then ρ_Y i else 1 - ρ_Y i) := by
        rw [← Finset.prod_coe_sort Y]
        refine Fintype.prod_equiv e (fun j => if x j then u j else 1 - u j)
          (fun y : Y => if y.1 ∈ toSet x then ρ_Y y.1 else 1 - ρ_Y y.1) fun j => ?_
        have hmem : (e j).1 ∈ toSet x ↔ x j = true := by
          simp [toSet, (e j).2]
        by_cases hx : x j = true
        · rw [if_pos hx, if_pos (hmem.2 hx), hu_def]
        · rw [if_neg hx, if_neg (fun h => hx (hmem.1 h)), hu_def]
      rw [hYsplit, ← Finset.prod_filter_mul_prod_filter_not Y (fun i => i ∈ toSet x)]
      congr 1
      · rw [show Y.filter (fun i => i ∈ toSet x) = toSet x from by
          ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨htoSet_sub x h, h⟩⟩]
        exact Finset.prod_congr rfl fun i hi => if_pos hi
      · rw [show Y.filter (fun i => i ∉ toSet x) = Y \ toSet x from by
          ext i; simp [mem_sdiff]]
        exact Finset.prod_congr rfl fun i hi => if_neg (mem_sdiff.1 hi).2
  constructor
  · have hmean : SCGen.mlExt g u = SCScores.bernExp Y ρ_Y
        (fun S => SCScores.labF P l (SCScores.indL (S ∪ U))) := by
      rw [← hbern_eq (fun S => SCScores.labF P l (SCScores.indL (S ∪ U)))]
      unfold SCGen.mlExt
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [← hmean, hmlExt u, hext_u]
  · have hg0 : ∀ x, 0 ≤ g x := fun x =>
      (labF_pos hd P l (pinGlue_mem_cube X Y (SCScores.indL (toSet x)) U
        (fun i _ => by unfold SCScores.indL; split_ifs <;> norm_num) |> fun hc => by
        rwa [pinGlue_indL_eq hU (htoSet_sub x)] at hc)).le
    have hlo' : ∀ j : Fin k, 0 ≤ u j - τ := fun j => by linarith [hlo (e j).1 (e j).2]
    have hhi' : ∀ j : Fin k, u j + τ ≤ 1 := fun j => by linarith [hhi (e j).1 (e j).2]
    have hpos : ∀ ε : Fin k → Bool, 0 < SCGen.mlExt g (SCGen.sgnShift u τ ε) := fun ε => by
      rw [hmlExt]
      refine labF_pos hd P l ?_
      refine pinGlue_mem_cube X Y _ U fun i hi => ?_
      simp only [hi, ↓reduceDIte]
      have h1 := hlo' (e.symm ⟨i, hi⟩)
      have h2 := hhi' (e.symm ⟨i, hi⟩)
      unfold SCGen.sgnShift SCProb.sgn
      split_ifs <;> constructor <;> linarith
    have hS1 := SCGen.lemmaS1 g hg0 u hτ hlo' hhi' hpos hh
    have hscore_eq : ∑ j : Fin k, SCGen.mlScore g u j ^ 2 =
        ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) (pinGlue Y ρ_Y U) i ^ 2 := by
      rw [← Finset.sum_coe_sort Y]
      refine Fintype.sum_equiv e (fun j => SCGen.mlScore g u j ^ 2)
        (fun y : Y => SCScores.maZ X (SCScores.labCoef P l) (pinGlue Y ρ_Y U) y.1 ^ 2) fun j => ?_
      congr 1
      unfold SCGen.mlScore SCScores.maZ SCScores.maT
      rw [hmlExt, hmlExt, hmlExt, hext_u, ← SCScores.labF_eq_maEval]
      have hupd : ∀ s : ℝ, extV' (Function.update u j s) = Function.update (pinGlue Y ρ_Y U) (e j).1 s := by
        intro s; funext i
        by_cases hi : i = (e j).1
        · subst hi; simp [extV', pinGlue, (e j).2]
        · rw [Function.update_of_ne hi]
          unfold extV' pinGlue
          by_cases hiY : i ∈ Y
          · have hne : e.symm ⟨i, hiY⟩ ≠ j := fun h => hi (by
              have := congrArg e h
              rw [Equiv.apply_symm_apply] at this
              exact congrArg Subtype.val this)
            simp [hiY, Function.update_of_ne hne, hu_def]
          · simp [hiY]
      rw [hupd 1, hupd 0, SCScores.labF_eq_maEval, SCScores.labF_eq_maEval, maEval_update_sub]
    have hS1_chain := hS1.1.trans hS1.2
    rw [hmlExt u, hext_u, hscore_eq] at hS1_chain
    exact hS1_chain.trans_eq (hbern_eq (fun S => SCScores.labF P l (SCScores.indL (S ∪ U)) ^ h))

/-! ## §2. Damping arithmetic, bare-walk congruence, and `nExc` bound -/

section damp

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

private theorem dampStep_add (Dp : V → ℝ) (rb b₁ b₂ : ℕ) (s : ℕ) (w : Word d s) (ℓ : Letter d) :
    P.dampStep Dp rb (b₁ + b₂) s w ℓ =
      P.dampStep Dp rb b₁ s w ℓ * P.dampStep Dp rb b₂ s w ℓ := by
  unfold DirectedProblem.dampStep
  cases P.run w with
  | none => simp
  | some st =>
    split_ifs
    · simp only [pow_add]; ring
    · simp only [pow_add, mul_one]

private theorem dampU_add (Dp : V → ℝ) (rb b₁ b₂ : ℕ) : ∀ (t : ℕ) (w : Word d t),
    P.dampU Dp rb (b₁ + b₂) t w = P.dampU Dp rb b₁ t w * P.dampU Dp rb b₂ t w
  | 0, _ => by simp [DirectedProblem.dampU, Dw]
  | t + 1, w => by
    show P.dampU Dp rb (b₁ + b₂) t (Fin.tail w) * P.dampStep Dp rb (b₁ + b₂) t (Fin.tail w) (w 0) = _
    rw [dampU_add Dp rb b₁ b₂ t (Fin.tail w), dampStep_add]
    show _ = (P.dampU Dp rb b₁ t (Fin.tail w) * P.dampStep Dp rb b₁ t (Fin.tail w) (w 0)) *
      (P.dampU Dp rb b₂ t (Fin.tail w) * P.dampStep Dp rb b₂ t (Fin.tail w) (w 0))
    ring

private theorem dampU_nonneg (Dp : V → ℝ) (hDp : ∀ v, Dp v ≤ 1) (rb bexp : ℕ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ P.dampU Dp rb bexp t w
  | 0, _ => by simp [DirectedProblem.dampU, Dw]
  | t + 1, w => by
    show 0 ≤ P.dampU Dp rb bexp t (Fin.tail w) * P.dampStep Dp rb bexp t (Fin.tail w) (w 0)
    refine mul_nonneg (dampU_nonneg Dp hDp rb bexp t (Fin.tail w)) ?_
    unfold DirectedProblem.dampStep
    cases P.run (Fin.tail w) with
    | none => norm_num
    | some st =>
      refine mul_nonneg (pow_nonneg (by linarith [hDp st.cur]) _) ?_
      split_ifs <;> positivity

private theorem dampCharge_nonneg (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ P.dampCharge Dp rb t w := by
  intro t w
  unfold DirectedProblem.dampCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  have h1 : 0 ≤ P.chargeD Dp s u := by
    unfold DirectedProblem.chargeD
    cases P.run u with
    | none => exact le_rfl
    | some st => exact hDp st.cur
  have h2 : 0 ≤ P.bareCloseInd (rb + 1) s u := by
    unfold DirectedProblem.bareCloseInd
    split_ifs <;> norm_num
  linarith

private theorem Kext_nonneg [Fintype V] (hd : 2 ≤ d) (Dp : V → ℝ) (hDp : ∀ v, Dp v ≤ 1)
    (rb bexp : ℕ) {t : ℕ} (w : Word d t) : 0 ≤ Kext P Dp rb bexp w := by
  unfold Kext
  have hq : 0 < qd d := qd_pos hd
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  refine mul_nonneg (mul_nonneg (dampU_nonneg P Dp hDp rb bexp t w) (by positivity)) ?_
  exact div_nonneg (Z_pos (G := P.G) hlam _).le (Z_pos (G := P.G) hlam _).le

private theorem Kext_add [Fintype V] (Dp : V → ℝ) (rb b₁ b₂ : ℕ) {t : ℕ} (w : Word d t) :
    Kext P Dp rb (b₁ + b₂) w = P.dampU Dp rb b₂ t w * Kext P Dp rb b₁ w := by
  unfold Kext
  rw [dampU_add]
  ring

private theorem allLive_bare_congr : ∀ (r t : ℕ) {w w' : Word d t},
    P.bareRun w = P.bareRun w' → (AllLive P.bareLiveP r t w ↔ AllLive P.bareLiveP r t w')
  | 0, _, _, _, _ => Iff.rfl
  | r + 1, t, w, w', h => by
    simp only [AllLive]
    refine forall_congr' fun ℓ => ?_
    have hext : P.bareRun (ext w ℓ) = P.bareRun (ext w' ℓ) := by
      rw [P.bareRun_ext, P.bareRun_ext, h]
    exact and_congr (by unfold DirectedProblem.bareLiveP; rw [hext])
      (allLive_bare_congr r (t + 1) hext)

private theorem bareClose_congr (r : ℕ) {t : ℕ} {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') : P.bareClose r w ↔ P.bareClose r w' := by
  unfold DirectedProblem.bareClose
  exact not_congr (allLive_bare_congr P r t (bareRun_congr P h))

private theorem live_tail_word {t : ℕ} {w : Word d (t + 1)} (hw : P.live w) :
    P.live (Fin.tail w) := by
  have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
  exact P.live_of_ext (Fin.tail w) (w 0) (by rw [hext]; exact hw)

private theorem dampU_congr_live (Dp : V → ℝ) (rb bexp : ℕ) : ∀ {t : ℕ} {w w' : Word d t},
    chosenSeq w = chosenSeq w' → P.live w → P.live w' →
    P.dampU Dp rb bexp t w = P.dampU Dp rb bexp t w'
  | 0, _, _, _, _, _ => rfl
  | t + 1, w, w', hc, hw, hw' => by
    classical
    have hct := chosenSeq_tail hc
    have hwt := live_tail_word P hw
    have hwt' := live_tail_word P hw'
    show P.dampU Dp rb bexp t (Fin.tail w) * P.dampStep Dp rb bexp t (Fin.tail w) (w 0) =
      P.dampU Dp rb bexp t (Fin.tail w') * P.dampStep Dp rb bexp t (Fin.tail w') (w' 0)
    rw [dampU_congr_live Dp rb bexp hct hwt hwt']
    congr 1
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hwt
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 hwt'
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    obtain ⟨bs', hbs', hcur', -, -⟩ := P.live_bare (Fin.tail w') st' hst'
    have hbs_eq : bs = bs' := Option.some.inj (hbs.symm.trans ((bareRun_congr P hct).trans hbs'))
    have hcur_eq : st.cur = st'.cur := hcur.symm.trans (by rw [hbs_eq, hcur'])
    unfold DirectedProblem.dampStep
    rw [hst, hst']
    dsimp only
    rw [hcur_eq]
    congr 1
    exact if_congr (bareClose_congr P (rb + 1) hct) rfl rfl

private theorem dampCharge_congr_live (Dp : V → ℝ) (rb : ℕ) : ∀ {t : ℕ} {w w' : Word d t},
    chosenSeq w = chosenSeq w' → P.live w → P.live w' →
    P.dampCharge Dp rb t w = P.dampCharge Dp rb t w'
  | 0, _, _, _, _, _ => rfl
  | t + 1, w, w', hc, hw, hw' => by
    classical
    have hct := chosenSeq_tail hc
    have hwt := live_tail_word P hw
    have hwt' := live_tail_word P hw'
    show P.dampCharge Dp rb t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then P.chargeD Dp t (Fin.tail w) +
          P.bareCloseInd (rb + 1) t (Fin.tail w) else 0) =
      P.dampCharge Dp rb t (Fin.tail w') +
        (if P.liveP t (Fin.tail w') then P.chargeD Dp t (Fin.tail w') +
          P.bareCloseInd (rb + 1) t (Fin.tail w') else 0)
    rw [dampCharge_congr_live Dp rb hct hwt hwt',
      if_pos (show P.liveP t (Fin.tail w) from hwt),
      if_pos (show P.liveP t (Fin.tail w') from hwt')]
    congr 1
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hwt
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 hwt'
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    obtain ⟨bs', hbs', hcur', -, -⟩ := P.live_bare (Fin.tail w') st' hst'
    have hbs_eq : bs = bs' := Option.some.inj (hbs.symm.trans ((bareRun_congr P hct).trans hbs'))
    have hcur_eq : st.cur = st'.cur := hcur.symm.trans (by rw [hbs_eq, hcur'])
    congr 1
    · unfold DirectedProblem.chargeD; rw [hst, hst']; dsimp only; rw [hcur_eq]
    · unfold DirectedProblem.bareCloseInd; exact if_congr (bareClose_congr P (rb + 1) hct) rfl rfl

private theorem Kext_congr_live [Fintype V] (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} {w w' : Word d t}
    (hc : chosenSeq w = chosenSeq w') (hw : P.live w) (hw' : P.live w') :
    Kext P Dp rb bexp w = Kext P Dp rb bexp w' := by
  unfold Kext
  rw [dampU_congr_live P Dp rb bexp hc hw hw', barePath_congr P hc]

private theorem nExc_congr [Fintype V] {t : ℕ} {w w' : Word d t}
    (hc : chosenSeq w = chosenSeq w') : nExc P w = nExc P w' := by
  unfold nExc
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold excSlots
    rw [sideSlots_congr hc k, ordRoots_congr P hc]
    exact Finset.filter_congr fun s _ => by simp only [slotAt_congr P hc k s]
  · rw [barePath_congr P hc, ordRoots_congr P hc]

private theorem Hlab_one_one_norm (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (Dp : V → ℝ)
    (hDp : ∀ v, Dp v ≤ 1) (rb bexp : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m) :
    ‖Hlab P Dp rb bexp w (fun k s => (markOf (letterAt w k) s : ℂ))‖ =
      P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w := by
  have hsl : (fun k s => (markOf (letterAt w k) s : ℂ)) = slotLab Qd w ρ 1 1 := by
    funext k s; unfold slotLab dirDs dirEs; push_cast; ring
  rw [hsl, ← evalC2_Hpoly]
  have hev : evalC2 (1 : ℂ) 1 (Hpoly P Qd Dp rb bexp t w ρ) =
      ((MvPolynomial.eval (fun _ => (1 : ℝ)) (Hpoly P Qd Dp rb bexp t w ρ) : ℝ) : ℂ) := by
    unfold evalC2
    have hmap : (MvPolynomial.aeval ![((1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)]).toRingHom =
        (algebraMap ℝ ℂ).comp (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ))) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp)
    simpa [Complex.coe_algebraMap] using
      congrArg (fun f : MvPolynomial (Fin 2) ℝ →+* ℂ => f (Hpoly P Qd Dp rb bexp t w ρ)) hmap
  rw [hev, Complex.norm_real, Hpoly_eval_one_one P hd Qd Dp rb bexp w hw ρ]
  show |P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w| = _
  exact abs_of_nonneg (mul_nonneg (dampU_nonneg P Dp hDp rb bexp t w)
    ((P.toTree hd).sdl_Aw_nonneg hd t w hw))

/-! ### `nExc ≤ C * (1 + dampCharge)` on live words for `rb ≥ 1` -/

private theorem stepHist_wpre : ∀ {t : ℕ} (w : Word d t) (q : Fin t),
    ∃ hq : (stepHist t w q).1 ≤ t, (stepHist t w q).1 = t - 1 - (q : ℕ) ∧
      (stepHist t w q).2 = SCGreen.wpre w (stepHist t w q).1 hq
  | 0, _, q => q.elim0
  | t + 1, w, q => by
    refine Fin.cases ?_ (fun q' => ?_) q
    · simp only [stepHist_zero]
      refine ⟨Nat.le_succ t, by simp, ?_⟩
      funext z; dsimp only [SCGreen.wpre, Fin.tail]
      congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    · obtain ⟨hq, hlen, heq⟩ := stepHist_wpre (Fin.tail w) q'
      simp only [stepHist_succ]
      refine ⟨Nat.le_succ_of_le hq, by simp [hlen]; omega, ?_⟩
      rw [heq]
      funext z; dsimp only [SCGreen.wpre, Fin.tail]
      congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

private theorem bareAt_eq_wpre {t : ℕ} (w : Word d t) (k : Fin t) :
    bareAt P w k = P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2)) := by
  obtain ⟨hq, hlen, heq⟩ := stepHist_wpre w (Fin.rev k)
  have hlenk : (stepHist t w (Fin.rev k)).1 = k.1 := by rw [hlen, Fin.val_rev]; omega
  unfold bareAt
  generalize hs : stepHist t w (Fin.rev k) = p at hq hlenk heq ⊢
  rcases p with ⟨len, wd⟩
  dsimp only at hlenk heq; subst hlenk; rw [heq]

private theorem wpre_succ_tail {t : ℕ} (w : Word d t) (j : ℕ) (hj : j + 1 ≤ t) :
    Fin.tail (SCGreen.wpre w (j + 1) hj) = SCGreen.wpre w j (Nat.le_of_succ_le hj) := by
  funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp; omega

private theorem wpre_succ_head {t : ℕ} (w : Word d t) (j : ℕ) (hj : j + 1 ≤ t) :
    (SCGreen.wpre w (j + 1) hj) 0 = letterAt w ⟨j, hj⟩ := by
  dsimp only [SCGreen.wpre, letterAt]; congr 1; apply Fin.ext; simp

private theorem bareRun_wpre_isSome {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome) :
    ∀ (j : ℕ) (hj : j ≤ t), (P.bareRun (SCGreen.wpre w j hj)).isSome := by
  induction t with
  | zero =>
    intro j hj; obtain rfl : j = 0 := by omega
    simp [DirectedProblem.bareRun]
  | succ t ih =>
    intro j hj
    by_cases hjt : j = t + 1
    · subst hjt; rwa [wpre_self]
    · have hle : j ≤ t := by omega
      have htail : (P.bareRun (Fin.tail w)).isSome := by
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hb
        have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := hbs
        obtain ⟨bs0, hbs0, _⟩ := Option.bind_eq_some_iff.1 h'
        simp [hbs0]
      have hw : SCGreen.wpre w j hj = SCGreen.wpre (Fin.tail w) j hle := by
        funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp; omega
      rw [hw]
      exact ih (Fin.tail w) htail j hle

private theorem bareRun_wpre_visited_mono {t : ℕ} (w : Word d t) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) {bsa bsb : BareState V},
      P.bareRun (SCGreen.wpre w a (hab.trans hb)) = some bsa →
      P.bareRun (SCGreen.wpre w b hb) = some bsb → bsa.visited ⊆ bsb.visited := by
  intro a b hab
  induction b with
  | zero =>
    intro hb bsa bsb ha hbr
    obtain rfl : a = 0 := by omega
    rw [ha, Option.some.injEq] at hbr; rw [hbr]
  | succ b ih =>
    intro hb bsa bsb ha hbr
    by_cases heq : a = b + 1
    · subst heq; rw [ha, Option.some.injEq] at hbr; rw [hbr]
    · have h' : (P.bareRun (Fin.tail (SCGreen.wpre w (b + 1) hb))).bind
          (fun bs => P.bareStep bs ((SCGreen.wpre w (b + 1) hb) 0)) = some bsb := hbr
      rw [wpre_succ_tail] at h'
      obtain ⟨bs', hbs', hstep⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨_, -, -, -, rfl⟩ := P.bdc_step hstep
      exact (ih (by omega) (by omega) ha hbs').trans (subset_insert _ _)

private theorem barePath_toFinset_eq {t : ℕ} (w : Word d t) (bsEnd : BareState V)
    (hb : P.bareRun w = some bsEnd) :
    (SCGreen.barePath P w).toFinset = bsEnd.visited ∧
      bsEnd.visited = insert (termV P w) (univ.image (pivAt P w)) := by
  induction t generalizing bsEnd with
  | zero =>
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0, Option.some.injEq] at hb; subst hb
    constructor
    · simp [SCGreen.barePath]
    · simp [termV, DirectedProblem.bareRun]
  | succ t ih =>
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bsEnd := hb
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, hu, huS, hunv, rfl⟩ := P.bdc_step hstep
    obtain ⟨ih1, ih2⟩ := ih (Fin.tail w) bs0 hbs0
    have hpath : SCGreen.barePath P w = u :: SCGreen.barePath P (Fin.tail w) := by
      simp [SCGreen.barePath, hb]
    have hterm : termV P w = u := by simp [termV, hb]
    have hterm0 : termV P (Fin.tail w) = bs0.cur := by simp [termV, hbs0]
    have himg : univ.image (pivAt P w) = insert bs0.cur (univ.image (pivAt P (Fin.tail w))) := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · left; unfold pivAt; rw [bareAt_last, hbs0]
        · right; exact ⟨k', by unfold pivAt; rw [bareAt_castSucc]⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, by unfold pivAt; rw [bareAt_last, hbs0]⟩
        · exact ⟨k'.castSucc, by unfold pivAt; rw [bareAt_castSucc]⟩
    constructor
    · rw [hpath, List.toFinset_cons, ih1]
    · rw [hterm, himg, ih2, hterm0]

private theorem bareRun_wpre_eq {t a b : ℕ} (w : Word d t) (ha : a ≤ t) (hb : b ≤ t) (hab : a = b) :
    P.bareRun (SCGreen.wpre w a ha) = P.bareRun (SCGreen.wpre w b hb) := by
  subst hab; rfl

private theorem pivAt_injective {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome) :
    Function.Injective (pivAt P w) := by
  have aux : ∀ k₁ k₂ : Fin t, k₁ < k₂ → pivAt P w k₁ ≠ pivAt P w k₂ := by
    intro k₁ k₂ hlt heq
    obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.1 (bareRun_wpre_isSome P w hb k₁.1 (le_of_lt k₁.2))
    obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.1 (bareRun_wpre_isSome P w hb k₂.1 (le_of_lt k₂.2))
    have h1 : pivAt P w k₁ = bs1.cur := by unfold pivAt; rw [bareAt_eq_wpre, hbs1]
    have h2 : pivAt P w k₂ = bs2.cur := by unfold pivAt; rw [bareAt_eq_wpre, hbs2]
    have hpred_eq : Fin.tail (SCGreen.wpre w ((k₂.1 - 1) + 1) (by omega)) =
        SCGreen.wpre w (k₂.1 - 1) (by omega) := wpre_succ_tail w (k₂.1 - 1) (by omega)
    have hsub : P.bareRun (SCGreen.wpre w ((k₂.1 - 1) + 1) (by omega)) = some bs2 :=
      (bareRun_wpre_eq P w (by omega) (le_of_lt k₂.2) (by omega)).trans hbs2
    have hbind : (P.bareRun (SCGreen.wpre w (k₂.1 - 1) (by omega))).bind
        (fun bs => P.bareStep bs ((SCGreen.wpre w ((k₂.1 - 1) + 1) (by omega)) 0)) = some bs2 := by
      rw [← hpred_eq]; exact hsub
    obtain ⟨bsp, hbsp, hstep⟩ := Option.bind_eq_some_iff.1 hbind
    obtain ⟨u, -, -, hunv, rfl⟩ := P.bdc_step hstep
    have hmem : bs1.cur ∈ bsp.visited :=
      bareRun_wpre_visited_mono P w (show k₁.1 ≤ k₂.1 - 1 by omega) (by omega) hbs1 hbsp
        (P.bdc_inv _ bs1 hbs1).1
    rw [h1, h2] at heq
    dsimp only at heq
    exact hunv (heq ▸ hmem)
  intro k₁ k₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux k₁ k₂ hlt heq
  · exact aux k₂ k₁ hlt heq.symm

open Classical in
private theorem dampCharge_ge_bareClose_card (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ) :
    ∀ {t : ℕ} (w : Word d t), P.live w →
      (((univ : Finset (Fin t)).filter (fun k : Fin t =>
          P.bareClose (rb + 1) (SCGreen.wpre w k.1 (le_of_lt k.2)))).card : ℝ) ≤
        P.dampCharge Dp rb t w
  | 0, _, _ => by simp [DirectedProblem.dampCharge, cumSum]
  | t + 1, w, hw => by
    have hwt := live_tail_word P hw
    have ih := dampCharge_ge_bareClose_card Dp hDp rb (Fin.tail w) hwt
    have hsplit : (univ : Finset (Fin (t + 1))).filter (fun k : Fin (t + 1) =>
        P.bareClose (rb + 1) (SCGreen.wpre w k.1 (le_of_lt k.2))) =
        ((univ : Finset (Fin t)).filter (fun k : Fin t =>
          P.bareClose (rb + 1) (SCGreen.wpre (Fin.tail w) k.1 (le_of_lt k.2)))).map
            ⟨Fin.castSucc, Fin.castSucc_injective t⟩ ∪
        if P.bareClose (rb + 1) (Fin.tail w) then {Fin.last t} else ∅ := by
      ext k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hwlast : SCGreen.wpre w (Fin.last t).1 (le_of_lt (Fin.last t).2) = Fin.tail w := by
          funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, Function.Embedding.coeFn_mk,
          Fin.castSucc_ne_last, and_false, exists_false, false_or, hwlast]
        split_ifs with h <;> simp [h]
      · have hwcast : SCGreen.wpre w k'.castSucc.1 (le_of_lt k'.castSucc.2) =
            SCGreen.wpre (Fin.tail w) k'.1 (le_of_lt k'.2) := by
          funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp; omega
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, Function.Embedding.coeFn_mk,
          Fin.castSucc_inj, exists_eq_right, hwcast]
        have hne : k'.castSucc ≠ Fin.last t := Fin.castSucc_ne_last k'
        split_ifs <;> simp [hne]
    have hcard : (((univ : Finset (Fin (t + 1))).filter (fun k =>
        P.bareClose (rb + 1) (SCGreen.wpre w k.1 (le_of_lt k.2)))).card : ℝ) ≤
        (((univ : Finset (Fin t)).filter (fun k =>
          P.bareClose (rb + 1) (SCGreen.wpre (Fin.tail w) k.1 (le_of_lt k.2)))).card : ℝ) +
        P.bareCloseInd (rb + 1) t (Fin.tail w) := by
      rw [hsplit]
      have hcu := Finset.card_union_le
        (((univ : Finset (Fin t)).filter (fun k =>
          P.bareClose (rb + 1) (SCGreen.wpre (Fin.tail w) k.1 (le_of_lt k.2)))).map
            ⟨Fin.castSucc, Fin.castSucc_injective t⟩)
        (if P.bareClose (rb + 1) (Fin.tail w) then {Fin.last t} else ∅)
      rw [Finset.card_map] at hcu
      refine (Nat.cast_le.2 hcu).trans_eq ?_
      rw [Nat.cast_add]; unfold DirectedProblem.bareCloseInd
      split_ifs <;> simp
    have hR : P.dampCharge Dp rb (t + 1) w = P.dampCharge Dp rb t (Fin.tail w) +
        (P.chargeD Dp t (Fin.tail w) + P.bareCloseInd (rb + 1) t (Fin.tail w)) := by
      show P.dampCharge Dp rb t (Fin.tail w) + (if P.liveP t (Fin.tail w) then _ else 0) = _
      rw [if_pos (show P.liveP t (Fin.tail w) from hwt)]
    have hcD : 0 ≤ P.chargeD Dp t (Fin.tail w) := by
      unfold DirectedProblem.chargeD
      cases P.run (Fin.tail w) with
      | none => exact le_rfl
      | some st => exact hDp st.cur
    linarith

private def slotLetter {d : ℕ} (hd : 2 ≤ d) (s : Fin d) : Letter d :=
  (Equiv.swap ⟨0, by omega⟩ s, ⟨0, by omega⟩)

private theorem slotLetter_chosen {d : ℕ} (hd : 2 ≤ d) (s : Fin d) :
    (slotLetter hd s).1 (slotLetter hd s).2 = s := by
  simp [slotLetter]

/-- Self-contained `nExc ≤ C * (1 + R)` bound on live words for `rb ≥ 1`. -/
private theorem nExc_le_dampCharge [Fintype V] (hd : 2 ≤ d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v)
    {rb : ℕ} (hrb : 1 ≤ rb) {t : ℕ} (w : Word d t) (hw : P.live w) :
    (nExc P w : ℝ) ≤ (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) *
      (1 + P.dampCharge Dp rb t w) := by
  classical
  obtain ⟨stEnd, hstEnd⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bsEnd, hbsEnd, -, -, -⟩ := P.live_bare w stEnd hstEnd
  have hb : (P.bareRun w).isSome := by simp [hbsEnd]
  obtain ⟨hpathVis, hvisEq⟩ := barePath_toFinset_eq P w bsEnd hbsEnd
  have hinj : Function.Injective (pivAt P w) := pivAt_injective P w hb
  set Sbc : Finset (Fin t) := univ.filter (fun k =>
    P.bareClose (rb + 1) (SCGreen.wpre w k.1 (le_of_lt k.2))) with hSbc
  have hSbc_le : (Sbc.card : ℝ) ≤ P.dampCharge Dp rb t w :=
    dampCharge_ge_bareClose_card P Dp hDp rb w hw
  have hbc1 : ∀ (k : Fin t) (s : Fin d), ¬ P.bareLiveP (k.1 + 1)
      (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s)) → k ∈ Sbc := by
    intro k s hfail
    refine mem_filter.2 ⟨mem_univ _, fun hall => ?_⟩
    have h1 := DirectedProblem.allLive_mono P.bareLiveP 1 rb k.1
      (SCGreen.wpre w k.1 (le_of_lt k.2)) (by rwa [show 1 + rb = rb + 1 by omega])
    exact hfail (h1 (slotLetter hd s)).1
  have hbc2 : ∀ (k : Fin t) (s₁ s₂ : Fin d), ¬ P.bareLiveP (k.1 + 2)
      (ext (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s₁)) (slotLetter hd s₂)) →
      k ∈ Sbc := by
    intro k s₁ s₂ hfail
    refine mem_filter.2 ⟨mem_univ _, fun hall => ?_⟩
    have h2 := DirectedProblem.allLive_mono P.bareLiveP 2 (rb - 1) k.1
      (SCGreen.wpre w k.1 (le_of_lt k.2)) (by rwa [show 2 + (rb - 1) = rb + 1 by omega])
    exact hfail ((h2 (slotLetter hd s₁)).2 (slotLetter hd s₂)).1
  have hlive_wpre : ∀ k : Fin t, P.live (SCGreen.wpre w k.1 (le_of_lt k.2)) := by
    intro k
    have aux : ∀ {m : ℕ} (u : Word d m), P.live u → ∀ j (hj : j ≤ m), P.live (SCGreen.wpre u j hj) := by
      intro m; induction m with
      | zero =>
        intro u hu j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        exact (Subsingleton.elim (SCGreen.wpre u 0 hj) u).symm ▸ hu
      | succ m ih =>
        intro u hu j hj
        by_cases hjm : j = m + 1
        · subst hjm; rwa [wpre_self]
        · have heq : SCGreen.wpre u j hj = SCGreen.wpre (Fin.tail u) j (by omega) := by
            funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp; omega
          rw [heq]; exact ih (Fin.tail u) (live_tail_word P hu) j (by omega)
    exact aux w hw k.1 (le_of_lt k.2)
  have hcard_adj : ∀ x : V, (univ.filter (fun k : Fin t => P.GS.Adj x (pivAt P w k))).card ≤ d + 1 := by
    intro x
    calc (univ.filter (fun k : Fin t => P.GS.Adj x (pivAt P w k))).card
        = ((univ.filter (fun k : Fin t => P.GS.Adj x (pivAt P w k))).image (pivAt P w)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (P.GS.neighborFinset x).card := Finset.card_le_card fun v hv => by
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
          exact (SimpleGraph.mem_neighborFinset P.GS x _).2 (mem_filter.1 hk).2
      _ = P.GS.degree x := rfl
      _ ≤ d + 1 := P.GS_degree_le x
  have hcard_adj2 : ∀ x : V, ((P.GS.neighborFinset x).biUnion (fun r =>
      univ.filter (fun k : Fin t => P.GS.Adj r (pivAt P w k)))).card ≤ (d + 1) ^ 2 := by
    intro x
    calc _ ≤ ∑ r ∈ P.GS.neighborFinset x, (univ.filter (fun k : Fin t => P.GS.Adj r (pivAt P w k))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ P.GS.neighborFinset x, (d + 1) := Finset.sum_le_sum fun r _ => hcard_adj r
      _ = (P.GS.neighborFinset x).card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right _ (P.GS_degree_le x)
      _ = (d + 1) ^ 2 := by ring
  set A1 : Finset (Fin t) := univ.filter (fun k => P.GS.Adj (termV P w) (pivAt P w k))
  set A2 : Finset (Fin t) := (P.GS.neighborFinset (termV P w)).biUnion (fun r =>
    univ.filter (fun k => P.GS.Adj r (pivAt P w k)))
  set N1 : Finset (Fin t) := Sbc.biUnion (fun m => univ.filter (fun k => P.GS.Adj (pivAt P w m) (pivAt P w k)))
  set N2 : Finset (Fin t) := Sbc.biUnion (fun m => (P.GS.neighborFinset (pivAt P w m)).biUnion
    (fun r => univ.filter (fun k => P.GS.Adj r (pivAt P w k))))
  set excDep : Finset (Fin t) := univ.filter (fun k => (excSlots P w k).Nonempty)
  have hcov_dep : excDep ⊆ Sbc ∪ A1 ∪ A2 ∪ N1 ∪ N2 := by
    intro k hk
    obtain ⟨s, hs⟩ := (mem_filter.1 hk).2
    have hs_side : s ∈ sideSlots (letterAt w k) := (mem_filter.1 hs).1
    have hs_nord : ∀ i ∈ ordRoots P w, slotAt P w k s ≠ some i := (mem_filter.1 hs).2
    obtain ⟨stk, hstk⟩ := Option.isSome_iff_exists.1 (hlive_wpre k)
    obtain ⟨bsk, hbsk, hcurk, hpredk, -⟩ := P.live_bare _ stk hstk
    have hbarek : bareAt P w k = some bsk := (bareAt_eq_wpre P w k).trans hbsk
    have hpk : pivAt P w k = bsk.cur := by unfold pivAt; rw [hbarek]
    have hpkS : pivAt P w k ∈ P.S := hpk ▸ (P.bdc_inv _ bsk hbsk).2 (P.bdc_inv _ bsk hbsk).1
    cases hslot : P.slots bsk.cur bsk.pred s with
    | none =>
      have hfail : ¬ P.bareLiveP (k.1 + 1) (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s)) := by
        unfold DirectedProblem.bareLiveP
        rw [P.bareRun_ext, hbsk]
        simp [DirectedProblem.bareStep, slotLetter_chosen, hslot]
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hbc1 k s hfail))))
    | some r =>
      have hslot_eq : slotAt P w k s = some r := by unfold slotAt; rw [hbarek]; exact hslot
      have hkr_adj : P.G.Adj bsk.cur r := (P.slot_adj bsk.cur bsk.pred s r hslot).1
      by_cases hrS : r ∈ P.S
      · have hrGS : P.GS.Adj (pivAt P w k) r := ⟨hpk ▸ hkr_adj, hpkS, hrS⟩
        by_cases hrvis : r ∈ bsEnd.visited
        · rw [hvisEq] at hrvis
          rcases mem_insert.1 hrvis with rfl | hrpiv
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_filter.2 ⟨mem_univ _, hrGS.symm⟩))))
          · obtain ⟨m, -, rfl⟩ := mem_image.1 hrpiv
            rcases le_or_gt m k with hmk | hkm
            · obtain ⟨bsm, hbsm⟩ := Option.isSome_iff_exists.1
                (bareRun_wpre_isSome P w hb m.1 (le_of_lt m.2))
              have hpm : pivAt P w m = bsm.cur := by unfold pivAt; rw [bareAt_eq_wpre, hbsm]
              have hmem : pivAt P w m ∈ bsk.visited := hpm ▸
                bareRun_wpre_visited_mono P w hmk (le_of_lt k.2) hbsm hbsk (P.bdc_inv _ bsm hbsm).1
              have hfail : ¬ P.bareLiveP (k.1 + 1)
                  (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s)) := by
                unfold DirectedProblem.bareLiveP
                rw [P.bareRun_ext, hbsk]
                simp [DirectedProblem.bareStep, slotLetter_chosen, hslot, hmem]
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hbc1 k s hfail))))
            · obtain ⟨stm, hstm⟩ := Option.isSome_iff_exists.1 (hlive_wpre m)
              obtain ⟨bsm, hbsm, hcurm, hpredm, -⟩ := P.live_bare _ stm hstm
              have hpm : pivAt P w m = bsm.cur := by unfold pivAt; rw [bareAt_eq_wpre, hbsm]
              have hIm := P.run_inv _ stm hstm
              have hm_pos : 0 < m.1 := lt_of_le_of_lt (Nat.zero_le _) hkm
              have hmpred_step : (P.bareRun (SCGreen.wpre w (m.1 - 1) (by omega))).bind
                  (fun bs => P.bareStep bs ((SCGreen.wpre w ((m.1 - 1) + 1) (by omega)) 0)) = some bsm := by
                rw [← wpre_succ_tail w (m.1 - 1) (by omega)]
                exact (bareRun_wpre_eq P w (a := (m.1 - 1) + 1) (b := m.1) (by omega) (le_of_lt m.2) (by omega)).trans hbsm
              obtain ⟨bsp, hbsp, hstepp⟩ := Option.bind_eq_some_iff.1 hmpred_step
              obtain ⟨um, hum, -, -, hbsm_eq⟩ := P.bdc_step hstepp
              have hbsm_pred : bsm.pred = some bsp.cur := by rw [hbsm_eq]
              have hbsp_cur : bsp.cur = pivAt P w ⟨m.1 - 1, by omega⟩ := by
                unfold pivAt; rw [bareAt_eq_wpre, hbsp]
              have hkm_ne : k ≠ ⟨m.1 - 1, by omega⟩ := by
                intro heqk
                have hchos : P.slots bsk.cur bsk.pred ((letterAt w k).1 (letterAt w k).2) = some bsm.cur := by
                  have hhead : (SCGreen.wpre w ((m.1 - 1) + 1) (by omega)) 0 = letterAt w ⟨m.1 - 1, by omega⟩ :=
                    wpre_succ_head w (m.1 - 1) (by omega)
                  rw [hhead, ← heqk] at hum
                  have hbsp_eq : bsp = bsk := Option.some.inj (hbsp.symm.trans
                    ((bareRun_wpre_eq P w (by omega) (le_of_lt k.2) (congrArg Fin.val heqk).symm).trans hbsk))
                  rw [hbsp_eq] at hum
                  rw [hbsm_eq]; exact hum
                have hs_ne : s ≠ (letterAt w k).1 (letterAt w k).2 := (mem_filter.1 hs_side).2
                exact hs_ne (P.slot_inj bsk.cur bsk.pred s _ bsm.cur (hpm ▸ hslot) hchos)
              have hpred_ne : bsm.pred ≠ some (pivAt P w k) := by
                rw [hbsm_pred, hbsp_cur]
                intro h; exact hkm_ne (hinj (Option.some.inj h).symm)
              obtain ⟨sm, hsm⟩ := P.slot_cover bsm.cur bsm.pred (pivAt P w k) hpkS
                (hpm ▸ hrGS.1.symm) hpred_ne (by rw [hbsm_pred]; simp)
                (fun x hx => hcurm ▸ hIm.adj x (hpredm ▸ hx))
              have hk_mem : pivAt P w k ∈ bsm.visited := hpk ▸
                bareRun_wpre_visited_mono P w (le_of_lt hkm) (le_of_lt m.2) hbsk hbsm (P.bdc_inv _ bsk hbsk).1
              have hfail : ¬ P.bareLiveP (m.1 + 1)
                  (ext (SCGreen.wpre w m.1 (le_of_lt m.2)) (slotLetter hd sm)) := by
                unfold DirectedProblem.bareLiveP
                rw [P.bareRun_ext, hbsm]
                simp [DirectedProblem.bareStep, slotLetter_chosen, hsm, hk_mem]
              exact mem_union_left _ (mem_union_right _
                (mem_biUnion.2 ⟨m, hbc1 m sm hfail, mem_filter.2 ⟨mem_univ _, hrGS.symm⟩⟩))
        · have hr_exX : r ∈ SCForest.exX P (SCGreen.barePath P w) := by
            unfold SCForest.exX SCForest.extRoots
            rw [mem_filter]
            refine ⟨mem_univ _, by rwa [hpathVis], pivAt P w k, ?_, hrGS⟩
            rw [hpathVis, hvisEq]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))
          have hr_nord : r ∉ ordRoots P w := fun h => hs_nord r h hslot_eq
          unfold ordRoots at hr_nord
          rw [mem_filter] at hr_nord
          push Not at hr_nord
          have hnot := hr_nord hr_exX
          by_cases hterm_adj : P.GS.Adj (termV P w) r
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_biUnion.2 ⟨r, (SimpleGraph.mem_neighborFinset P.GS (termV P w) r).2 hterm_adj,
                mem_filter.2 ⟨mem_univ _, hrGS.symm⟩⟩)))
          · have haddr_ne : addrCount P w r ≠ 1 := fun h1 => hterm_adj (hnot h1)
            have hs_to : s ∈ slotsTo P w k r := mem_filter.2 ⟨hs_side, hslot_eq⟩
            have hcard_k : (slotsTo P w k r).card = 1 := by
              refine Finset.card_eq_one.2 ⟨s, ?_⟩
              ext s'; simp only [slotsTo, mem_filter, mem_singleton]
              constructor
              · rintro ⟨_, hs'⟩
                unfold slotAt at hs'; rw [hbarek] at hs'
                exact P.slot_inj bsk.cur bsk.pred s' s r hs' hslot
              · rintro rfl; exact ⟨hs_side, hslot_eq⟩
            have hex_other : ∃ j : Fin t, j ≠ k ∧ (slotsTo P w j r).Nonempty := by
              by_contra hall
              push Not at hall
              apply haddr_ne
              unfold addrCount
              rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hall j hjk])
                (fun h => absurd (mem_univ k) h), hcard_k]
            obtain ⟨j, hjk, s', hs'⟩ := hex_other
            obtain ⟨bsj, hbsj⟩ := Option.isSome_iff_exists.1
              (bareRun_wpre_isSome P w hb j.1 (le_of_lt j.2))
            have hbarej : bareAt P w j = some bsj := (bareAt_eq_wpre P w j).trans hbsj
            have hpj : pivAt P w j = bsj.cur := by unfold pivAt; rw [hbarej]
            have hpjS : pivAt P w j ∈ P.S := hpj ▸ (P.bdc_inv _ bsj hbsj).2 (P.bdc_inv _ bsj hbsj).1
            have hsj_slot : P.slots bsj.cur bsj.pred s' = some r := by
              have h := (mem_filter.1 hs').2; unfold slotAt at h; rw [hbarej] at h; exact h
            have hjr_adj : P.G.Adj bsj.cur r := (P.slot_adj bsj.cur bsj.pred s' r hsj_slot).1
            have hjrGS : P.GS.Adj (pivAt P w j) r := ⟨hpj ▸ hjr_adj, hpjS, hrS⟩
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · -- `j < k`: 2-step failure at `k` (`v_k → r → v_j`)
              have hr_nv : r ∉ bsk.visited := fun h => hrvis
                (bareRun_wpre_visited_mono P w (le_of_lt k.2) le_rfl hbsk (by rwa [wpre_self]) h)
              have hne_kj : bsk.cur ≠ pivAt P w j := fun h => hjk (hinj (hpk.trans h)).symm
              obtain ⟨sr, hsr⟩ := P.slot_cover r (some bsk.cur) (pivAt P w j) hpjS
                (hpj ▸ hjr_adj.symm) (fun h => hne_kj (Option.some.inj h)) (by simp)
                (fun x hx => by cases hx; exact hkr_adj.symm)
              have hj_vis : pivAt P w j ∈ bsk.visited := hpj ▸
                bareRun_wpre_visited_mono P w (le_of_lt hlt) (le_of_lt k.2) hbsj hbsk (P.bdc_inv _ bsj hbsj).1
              have hfail : ¬ P.bareLiveP (k.1 + 2)
                  (ext (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s)) (slotLetter hd sr)) := by
                unfold DirectedProblem.bareLiveP
                rw [P.bareRun_ext, P.bareRun_ext, hbsk]
                simp [DirectedProblem.bareStep, slotLetter_chosen, hslot, hrS, hr_nv, hsr, hj_vis]
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (hbc2 k s sr hfail))))
            · -- `k < j`: 2-step failure at `j` (`v_j → r → v_k`)
              have hr_nv : r ∉ bsj.visited := fun h => hrvis
                (bareRun_wpre_visited_mono P w (le_of_lt j.2) le_rfl hbsj (by rwa [wpre_self]) h)
              have hne_jk : bsj.cur ≠ pivAt P w k := fun h => hjk (hinj (hpj.trans h))
              obtain ⟨sr, hsr⟩ := P.slot_cover r (some bsj.cur) (pivAt P w k) hpkS
                (hpk ▸ hkr_adj.symm) (fun h => hne_jk (Option.some.inj h)) (by simp)
                (fun x hx => by cases hx; exact hjr_adj.symm)
              have hk_vis : pivAt P w k ∈ bsj.visited := hpk ▸
                bareRun_wpre_visited_mono P w (le_of_lt hgt) (le_of_lt j.2) hbsk hbsj (P.bdc_inv _ bsk hbsk).1
              have hfail : ¬ P.bareLiveP (j.1 + 2)
                  (ext (ext (SCGreen.wpre w j.1 (le_of_lt j.2)) (slotLetter hd s')) (slotLetter hd sr)) := by
                unfold DirectedProblem.bareLiveP
                rw [P.bareRun_ext, P.bareRun_ext, hbsj]
                simp [DirectedProblem.bareStep, slotLetter_chosen, hsj_slot, hrS, hr_nv, hsr, hk_vis]
              exact mem_union_right _ (mem_biUnion.2 ⟨j, hbc2 j s' sr hfail,
                mem_biUnion.2 ⟨r, (SimpleGraph.mem_neighborFinset P.GS (pivAt P w j) r).2 hjrGS,
                  mem_filter.2 ⟨mem_univ _, hrGS.symm⟩⟩⟩)
      · have hfail : ¬ P.bareLiveP (k.1 + 1) (ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (slotLetter hd s)) := by
          unfold DirectedProblem.bareLiveP
          rw [P.bareRun_ext, hbsk]
          simp [DirectedProblem.bareStep, slotLetter_chosen, hslot, hrS]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hbc1 k s hfail))))
  have hexcDep_card : excDep.card ≤ ((d + 1) ^ 2 + d + 2) * (1 + Sbc.card) := by
    have hN1 : N1.card ≤ (d + 1) * Sbc.card := by
      calc N1.card ≤ ∑ m ∈ Sbc, (univ.filter (fun k : Fin t => P.GS.Adj (pivAt P w m) (pivAt P w k))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Sbc, (d + 1) := Finset.sum_le_sum fun m _ => hcard_adj _
        _ = Sbc.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (d + 1) * Sbc.card := mul_comm _ _
    have hN2 : N2.card ≤ (d + 1) ^ 2 * Sbc.card := by
      calc N2.card ≤ ∑ m ∈ Sbc, ((P.GS.neighborFinset (pivAt P w m)).biUnion
              (fun r => univ.filter (fun k : Fin t => P.GS.Adj r (pivAt P w k)))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Sbc, (d + 1) ^ 2 := Finset.sum_le_sum fun m _ => hcard_adj2 _
        _ = Sbc.card * (d + 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = (d + 1) ^ 2 * Sbc.card := mul_comm _ _
    have h1 := Finset.card_le_card hcov_dep
    have h2 := Finset.card_union_le (Sbc ∪ A1 ∪ A2 ∪ N1) N2
    have h3 := Finset.card_union_le (Sbc ∪ A1 ∪ A2) N1
    have h4 := Finset.card_union_le (Sbc ∪ A1) A2
    have h5 := Finset.card_union_le Sbc A1
    have hA1 : A1.card ≤ d + 1 := hcard_adj (termV P w)
    have hA2 : A2.card ≤ (d + 1) ^ 2 := hcard_adj2 (termV P w)
    nlinarith
  have hslots_card : ∑ k : Fin t, (excSlots P w k).card ≤ d * excDep.card := by
    calc ∑ k : Fin t, (excSlots P w k).card
        = ∑ k ∈ excDep, (excSlots P w k).card := by
          symm
          refine Finset.sum_subset (subset_univ _) fun k _ hk => ?_
          have hne : ¬ (excSlots P w k).Nonempty := fun h => hk (mem_filter.2 ⟨mem_univ _, h⟩)
          exact Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
      _ ≤ ∑ _k ∈ excDep, d := Finset.sum_le_sum fun k _ =>
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
      _ = excDep.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = d * excDep.card := mul_comm _ _
  have hroots_card : (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤
      (d + 1) + ∑ k : Fin t, (excSlots P w k).card := by
    set R1 : Finset V := P.GS.neighborFinset (termV P w)
    set R2 : Finset V := univ.biUnion (fun k : Fin t =>
      (excSlots P w k).biUnion (fun s => (slotAt P w k s).toFinset))
    have hsub : SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w ⊆ R1 ∪ R2 := by
      intro v hv
      obtain ⟨hvX, hvNord⟩ := mem_sdiff.1 hv
      unfold SCForest.exX SCForest.extRoots at hvX
      obtain ⟨_, hvNotPath, x, hxPath, hxv⟩ := mem_filter.1 hvX
      have hvS : v ∈ P.S := hxv.2.2
      rw [hpathVis, hvisEq] at hxPath
      rcases mem_insert.1 hxPath with rfl | hxpiv
      · exact mem_union_left _ ((SimpleGraph.mem_neighborFinset P.GS (termV P w) v).2 hxv)
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hxpiv
        obtain ⟨stk, hstk⟩ := Option.isSome_iff_exists.1 (hlive_wpre k)
        obtain ⟨bsk, hbsk, hcurk, hpredk, -⟩ := P.live_bare _ stk hstk
        have hbarek : bareAt P w k = some bsk := (bareAt_eq_wpre P w k).trans hbsk
        have hpk : pivAt P w k = bsk.cur := by unfold pivAt; rw [hbarek]
        have hIk := P.run_inv _ stk hstk
        have hpred_ne : bsk.pred ≠ some v := by
          intro hp
          have hsub_vis : bsk.visited ⊆ bsEnd.visited :=
            bareRun_wpre_visited_mono P w (le_of_lt k.2) le_rfl hbsk (by rwa [wpre_self])
          have hv_vis : v ∈ bsEnd.visited := by
            cases hk0 : k.1 with
            | zero =>
              have h0 : P.bareRun (SCGreen.wpre w 0 (Nat.zero_le t)) = some ⟨{P.root}, P.root, none⟩ := rfl
              have hbsk0 : some bsk = some ⟨{P.root}, P.root, none⟩ :=
                hbsk.symm.trans ((bareRun_wpre_eq P w (le_of_lt k.2) (Nat.zero_le t) hk0).trans h0)
              have hbsk_eq := Option.some.inj hbsk0
              rw [hbsk_eq] at hp; simp at hp
            | succ j =>
              have hbind : (P.bareRun (SCGreen.wpre w j (by omega))).bind
                  (fun bs => P.bareStep bs ((SCGreen.wpre w (j + 1) (by omega)) 0)) = some bsk := by
                rw [← wpre_succ_tail w j (by omega)]
                exact (bareRun_wpre_eq P w (by omega) (le_of_lt k.2) hk0.symm).trans hbsk
              obtain ⟨bsp, hbsp, hstepp⟩ := Option.bind_eq_some_iff.1 hbind
              obtain ⟨_, -, -, -, hbsk_eq⟩ := P.bdc_step hstepp
              rw [hbsk_eq] at hp
              have hveq : bsp.cur = v := Option.some.inj hp
              exact hsub_vis (hbsk_eq ▸ mem_insert_of_mem (hveq ▸ (P.bdc_inv _ bsp hbsp).1))
          exact hvNotPath (hpathVis.symm ▸ hv_vis)
        obtain ⟨s, hs⟩ := P.slot_cover bsk.cur bsk.pred v hvS (hpk ▸ hxv.1) hpred_ne
          (fun hp => hcurk ▸ hIk.root (hpredk ▸ hp))
          (fun z hz => hcurk ▸ hIk.adj z (hpredk ▸ hz))
        have hs_side : s ∈ sideSlots (letterAt w k) := by
          refine mem_filter.2 ⟨mem_univ _, fun hch => ?_⟩
          have hstep_k : (P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2))).bind
              (fun bs => P.bareStep bs (letterAt w k)) =
              P.bareRun (SCGreen.wpre w (k.1 + 1) k.2) := by
            rw [← wpre_succ_tail w k.1 k.2, ← wpre_succ_head w k.1 k.2]; rfl
          obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.1 (bareRun_wpre_isSome P w hb (k.1 + 1) k.2)
          rw [hbs1, hbsk, Option.bind_some] at hstep_k
          obtain ⟨u, hu, -, -, rfl⟩ := P.bdc_step hstep_k
          rw [← hch, hs, Option.some.injEq] at hu
          have hv_vis : v ∈ bsEnd.visited :=
            bareRun_wpre_visited_mono P w k.2 le_rfl hbs1 (by rwa [wpre_self])
              (hu ▸ mem_insert_self u bsk.visited)
          exact hvNotPath (hpathVis.symm ▸ hv_vis)
        have hslot_eq : slotAt P w k s = some v := by unfold slotAt; rw [hbarek]; exact hs
        have hs_exc : s ∈ excSlots P w k :=
          mem_filter.2 ⟨hs_side, fun i hi hsi => hvNord (Option.some.inj (hslot_eq.symm.trans hsi) ▸ hi)⟩
        exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _,
          mem_biUnion.2 ⟨s, hs_exc, by simp [hslot_eq]⟩⟩)
    have hR2 : R2.card ≤ ∑ k : Fin t, (excSlots P w k).card := by
      calc R2.card ≤ ∑ k : Fin t, ((excSlots P w k).biUnion (fun s => (slotAt P w k s).toFinset)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ k : Fin t, ∑ s ∈ excSlots P w k, ((slotAt P w k s).toFinset).card :=
            Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
        _ ≤ ∑ k : Fin t, ∑ _s ∈ excSlots P w k, 1 := Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun s _ => by cases slotAt P w k s <;> simp
        _ = ∑ k : Fin t, (excSlots P w k).card := by simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le R1 R2).trans
      (Nat.add_le_add (P.GS_degree_le _) hR2))
  have htot : nExc P w ≤ (2 * d + 1) * ((d + 1) ^ 2 + d + 2) * (1 + Sbc.card) := by
    unfold nExc
    have h1 : (∑ k : Fin t, (excSlots P w k).card) +
        (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤
        (d + 1) + 2 * (d * excDep.card) := by omega
    have h2 : 2 * (d * excDep.card) ≤ 2 * d * (((d + 1) ^ 2 + d + 2) * (1 + Sbc.card)) := by
      have := Nat.mul_le_mul_left (2 * d) hexcDep_card; linarith
    have h3 : d + 1 ≤ ((d + 1) ^ 2 + d + 2) * (1 + Sbc.card) := by nlinarith
    nlinarith
  have hcast : (nExc P w : ℝ) ≤ (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) * (1 + (Sbc.card : ℝ)) := by
    exact_mod_cast htot
  exact hcast.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

end damp

/-! ## §3. `P.live` / `Aw` invariance and generative factorization on `Y` -/

section genfactor

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

private theorem run_eq_of_chosen_mark : ∀ {t : ℕ} {w w' : Word d t},
    chosenSeq w = chosenSeq w' → markSeq w = markSeq w' → P.run w = P.run w'
  | 0, _, _, _, _ => rfl
  | t + 1, w, w', hc, hm => by
    have hct := chosenSeq_tail hc
    have hmt : markSeq (Fin.tail w) = markSeq (Fin.tail w') := by
      funext j s; exact congrFun (congrFun hm j.succ) s
    have h0c : (w 0).1 (w 0).2 = (w' 0).1 (w' 0).2 := congrFun hc 0
    have h0m : ∀ s : Fin d, ((w 0).1.symm s < (w 0).2) ↔ ((w' 0).1.symm s < (w' 0).2) := fun s => by
      have := congrFun (congrFun hm 0) s
      unfold markSeq at this
      exact decide_eq_decide.1 this
    show (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) =
      (P.run (Fin.tail w')).bind (fun st => P.step st (w' 0))
    rw [run_eq_of_chosen_mark hct hmt]
    congr 1; funext st
    unfold DirectedProblem.step
    rw [h0c]
    cases P.slots st.cur st.pred ((w' 0).1 (w' 0).2) with
    | none => rfl
    | some u =>
      dsimp only
      split_ifs with hu
      · congr 3
        ext v
        simp only [P.mem_earlier]
        constructor
        · rintro ⟨j, hj, hslot⟩
          refine ⟨(w' 0).1.symm ((w 0).1 j), (h0m ((w 0).1 j)).1 (by simpa using hj), ?_⟩
          rw [Equiv.apply_symm_apply]; exact hslot
        · rintro ⟨j, hj, hslot⟩
          refine ⟨(w 0).1.symm ((w' 0).1 j), (h0m ((w' 0).1 j)).2 (by simpa using hj), ?_⟩
          rw [Equiv.apply_symm_apply]; exact hslot
      · rfl

private theorem earlierCount_congr : ∀ {t : ℕ} {w w' : Word d t},
    markSeq w = markSeq w' → earlierCount w = earlierCount w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', hm => by
    have hmt : markSeq (Fin.tail w) = markSeq (Fin.tail w') := by
      funext j s; exact congrFun (congrFun hm j.succ) s
    show earlierCount (Fin.tail w) + ((w 0).2 : ℕ) = earlierCount (Fin.tail w') + ((w' 0).2 : ℕ)
    rw [earlierCount_congr hmt]
    congr 1
    have hcard : ∀ ℓ : Letter d, (ℓ.2 : ℕ) = (univ.filter (fun s : Fin d => ℓ.1.symm s < ℓ.2)).card := by
      intro ℓ
      rw [← Fin.card_Iio ℓ.2]
      refine Finset.card_bij (fun j _ => ℓ.1 j) ?_ ?_ ?_
      · intro j hj; exact mem_filter.2 ⟨mem_univ _, by simpa [Finset.mem_Iio] using hj⟩
      · intro _ _ _ _ h; exact ℓ.1.injective h
      · intro s hs; exact ⟨ℓ.1.symm s, Finset.mem_Iio.2 (mem_filter.1 hs).2, ℓ.1.apply_symm_apply s⟩
    rw [hcard (w 0), hcard (w' 0)]
    congr 1; ext s
    have := congrFun (congrFun hm 0) s
    unfold markSeq at this
    simpa only [mem_filter, mem_univ, true_and] using decide_eq_decide.1 this

private theorem Aw_congr_of_chosen_mark (hd : 2 ≤ d) {t : ℕ} {w w' : Word d t}
    (hc : chosenSeq w = chosenSeq w') (hm : markSeq w = markSeq w') (hw : P.live w) :
    (P.toTree hd).Aw t w = (P.toTree hd).Aw t w' := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  have hst' : P.run w' = some st := (run_eq_of_chosen_mark P hc hm).symm.trans hst
  rw [Aw_eq_gibbs P hd w hst, Aw_eq_gibbs P hd w' hst', earlierCount_congr hm]

/-- Changing marks ONLY on slots addressing `Y ⊆ ordRoots P w` does not affect `P.live w`. -/
private theorem live_iff_of_agree_off_Y {t : ℕ} {w w' : Word d t}
    (hc : chosenSeq w = chosenSeq w') (hb : (P.bareRun w).isSome)
    {Y : Finset V} (hY : Y ⊆ ordRoots P w)
    (hagree : ∀ k : Fin t, ∀ s : Fin d, (∀ i ∈ Y, slotAt P w k s ≠ some i) →
      markSeq w (Fin.rev k) s = markSeq w' (Fin.rev k) s) :
    P.live w ↔ P.live w' := by
  obtain ⟨bsEnd, hbsEnd⟩ := Option.isSome_iff_exists.1 hb
  obtain ⟨hpathVis, -⟩ := barePath_toFinset_eq P w bsEnd hbsEnd
  have hY_npath : ∀ i ∈ Y, i ∉ bsEnd.visited := fun i hi => by
    have hiX := ordRoots_subset P w (hY hi)
    unfold SCForest.exX SCForest.extRoots at hiX
    rw [← hpathVis]; exact (mem_filter.1 hiX).2.1
  have key : ∀ (j : ℕ) (hj : j ≤ t),
      (P.live (SCGreen.wpre w j hj) ↔ P.live (SCGreen.wpre w' j hj)) ∧
        ∀ st st', P.run (SCGreen.wpre w j hj) = some st → P.run (SCGreen.wpre w' j hj) = some st' →
          st.cur = st'.cur ∧ st.pred = st'.pred ∧ ∀ v ∈ bsEnd.visited, v ∈ st.R ↔ v ∈ st'.R := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨Iff.rfl, fun st st' h1 h2 => ?_⟩
      have e1 : P.run (SCGreen.wpre w 0 hj) = some ⟨P.S, P.root, none⟩ := rfl
      have e2 : P.run (SCGreen.wpre w' 0 hj) = some ⟨P.S, P.root, none⟩ := rfl
      rw [e1, Option.some.injEq] at h1; rw [e2, Option.some.injEq] at h2
      subst h1; subst h2; exact ⟨rfl, rfl, fun _ _ => Iff.rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨ihlive, ihst⟩ := ih (Nat.le_of_succ_le hj)
      set k : Fin t := ⟨j, hj⟩
      have hbare_k : P.bareRun (SCGreen.wpre w j (Nat.le_of_succ_le hj)) = bareAt P w k :=
        (bareAt_eq_wpre P w k).symm
      obtain ⟨bsk, hbsk⟩ := Option.isSome_iff_exists.1
        (bareRun_wpre_isSome P w hb j (Nat.le_of_succ_le hj))
      obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.1 (bareRun_wpre_isSome P w hb (j + 1) hj)
      have hstepb : P.bareStep bsk (letterAt w k) = some bs1 := by
        have h' : (P.bareRun (Fin.tail (SCGreen.wpre w (j + 1) hj))).bind
            (fun bs => P.bareStep bs ((SCGreen.wpre w (j + 1) hj) 0)) = some bs1 := hbs1
        rw [wpre_succ_tail, wpre_succ_head, hbsk] at h'; exact h'
      obtain ⟨u, hu, -, -, hbs1_eq⟩ := P.bdc_step hstepb
      have hu_vis : u ∈ bsEnd.visited :=
        bareRun_wpre_visited_mono P w hj le_rfl hbs1 (by rwa [wpre_self])
          (hbs1_eq ▸ mem_insert_self u bsk.visited)
      have hch_eq : (letterAt w k).1 (letterAt w k).2 = (letterAt w' k).1 (letterAt w' k).2 :=
        congrFun hc (Fin.rev k)
      have hrun_eq : ∀ (u0 : Word d t),
          P.run (SCGreen.wpre u0 (j + 1) hj) =
            (P.run (SCGreen.wpre u0 j (Nat.le_of_succ_le hj))).bind
              (fun st => P.step st (letterAt u0 k)) := fun u0 => by
        show (P.run (Fin.tail (SCGreen.wpre u0 (j + 1) hj))).bind
          (fun st => P.step st ((SCGreen.wpre u0 (j + 1) hj) 0)) = _
        rw [wpre_succ_tail, wpre_succ_head]
      cases hr : P.run (SCGreen.wpre w j (Nat.le_of_succ_le hj)) with
      | none =>
        have hr' : P.run (SCGreen.wpre w' j (Nat.le_of_succ_le hj)) = none := by
          cases h : P.run (SCGreen.wpre w' j (Nat.le_of_succ_le hj)) with
          | none => rfl
          | some _ =>
            have : P.live (SCGreen.wpre w j (Nat.le_of_succ_le hj)) := ihlive.2 (by simp [DirectedProblem.live, h])
            simp [DirectedProblem.live, hr] at this
        constructor
        · simp [DirectedProblem.live, hrun_eq, hr, hr']
        · intro st _ h1; rw [hrun_eq, hr] at h1; simp at h1
      | some st =>
        have hlive' : P.live (SCGreen.wpre w' j (Nat.le_of_succ_le hj)) :=
          ihlive.1 (by simp [DirectedProblem.live, hr])
        obtain ⟨st', hr'⟩ := Option.isSome_iff_exists.1 hlive'
        obtain ⟨hcur_eq, hpred_eq, hR_iff⟩ := ihst st st' hr hr'
        obtain ⟨bsk', hbsk', hcur_b, hpred_b, -⟩ := P.live_bare _ st hr
        have hbsk_eq : bsk' = bsk := Option.some.inj (hbsk'.symm.trans hbsk)
        have hsc : st.cur = bsk.cur := hcur_b.symm.trans (by rw [hbsk_eq])
        have hsp : st.pred = bsk.pred := hpred_b.symm.trans (by rw [hbsk_eq])
        have hstep1 : P.run (SCGreen.wpre w (j + 1) hj) =
            if u ∈ st.R then some ⟨(st.R.erase st.cur) \ P.earlier st (letterAt w k).1 (letterAt w k).2,
              u, some st.cur⟩ else none := by
          rw [hrun_eq, hr]; simp [DirectedProblem.step, hsc, hsp, hu]
        have hstep2 : P.run (SCGreen.wpre w' (j + 1) hj) =
            if u ∈ st'.R then some ⟨(st'.R.erase st'.cur) \ P.earlier st' (letterAt w' k).1 (letterAt w' k).2,
              u, some st'.cur⟩ else none := by
          rw [hrun_eq, hr']; simp [DirectedProblem.step, ← hcur_eq, ← hpred_eq, hsc, hsp, ← hch_eq, hu]
        have huR_iff : u ∈ st.R ↔ u ∈ st'.R := hR_iff u hu_vis
        constructor
        · simp only [DirectedProblem.live, hstep1, hstep2]
          by_cases huR : u ∈ st.R
          · simp [huR, huR_iff.1 huR]
          · have huR' : u ∉ st'.R := fun h => huR (huR_iff.2 h)
            simp [huR, huR']
        · intro st1 st1' h1 h2
          rw [hstep1] at h1; rw [hstep2] at h2
          by_cases huR : u ∈ st.R
          · rw [if_pos huR, Option.some.injEq] at h1
            rw [if_pos (huR_iff.1 huR), Option.some.injEq] at h2
            subst h1; subst h2
            refine ⟨rfl, by rw [hcur_eq], fun v hv => ?_⟩
            simp only [mem_sdiff, mem_erase, hcur_eq, hR_iff v hv]
            have hearl : v ∈ P.earlier st (letterAt w k).1 (letterAt w k).2 ↔
                v ∈ P.earlier st' (letterAt w' k).1 (letterAt w' k).2 := by
              simp only [P.mem_earlier, ← hcur_eq, ← hpred_eq, hsc, hsp]
              have hv_to : ∀ (u0 : Word d t),
                  (∃ p < (letterAt u0 k).2, P.slots bsk.cur bsk.pred ((letterAt u0 k).1 p) = some v) ↔
                  (∃ s : Fin d, markSeq u0 (Fin.rev k) s = true ∧ P.slots bsk.cur bsk.pred s = some v) := by
                intro u0; constructor
                · rintro ⟨p, hp, hsp'⟩
                  exact ⟨(letterAt u0 k).1 p, by
                    unfold markSeq; simp only [letterAt, Equiv.symm_apply_apply, decide_eq_true_eq] at hp ⊢
                    exact hp, hsp'⟩
                · rintro ⟨s, hms, hsp'⟩
                  unfold markSeq at hms
                  exact ⟨(letterAt u0 k).1.symm s, of_decide_eq_true hms, by simpa [letterAt] using hsp'⟩
              rw [hv_to w, hv_to w']
              refine exists_congr fun s => and_congr_left fun hs_slot => ?_
              have hnoY : ∀ i ∈ Y, slotAt P w k s ≠ some i := fun i hi hsi => by
                unfold slotAt at hsi; rw [← hbare_k, hbsk] at hsi; dsimp only at hsi
                rw [hs_slot, Option.some.injEq] at hsi
                exact hY_npath i hi (hsi ▸ hv)
              rw [hagree k s hnoY]
            rw [hearl]
          · rw [if_neg huR] at h1; simp at h1
  simpa [wpre_self] using (key t le_rfl).1

private theorem exists_word_of_cm {d m t : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m)
    (H_gen : GenStmt d Qd) (c : Fin t → Fin d) (M : Fin t → Fin d → Bool)
    (hMc : ∀ j : Fin t, M j (c j) = false) :
    ∃ w : Word d t, chosenSeq w = c ∧ markSeq w = M := by
  by_contra hno
  have hgen := H_gen t (fun c' _ M' => if c' = c ∧ M' = M then (1 : ℝ) else 0)
  have hlhs : ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
      (if chosenSeq w = c ∧ markSeq w = M then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    have hneq : ¬ (chosenSeq w = c ∧ markSeq w = M) := fun h => hno ⟨w, h⟩
    simp [hneq]
  have hrhs : ∑ c' : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M' : Fin t → Fin d → Bool,
      (∏ j, genW Qd (c' j) (ρ j) (M' j)) * (if c' = c ∧ M' = M then (1 : ℝ) else 0) =
      ∑ ρ : Fin t → Fin m, ∏ j : Fin t, genW Qd (c j) (ρ j) (M j) := by
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single M]
      · simp
      · intro M' _ hM'; simp [hM']
      · intro h; exact absurd (mem_univ M) h
    · intro c' _ hc'; refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun M' _ => by simp [hc']
    · intro h; exact absurd (mem_univ c) h
  have : Nonempty (Fin m) := quad_nonempty Qd
  have hpos : 0 < ∑ ρ : Fin t → Fin m, ∏ j : Fin t, genW Qd (c j) (ρ j) (M j) := by
    refine Finset.sum_pos (fun ρ _ => Finset.prod_pos fun j _ => ?_) univ_nonempty
    unfold genW
    rw [if_neg (by simp [hMc j]), mul_one]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    refine mul_pos (mul_pos (inv_pos.2 hd0) (Qd.mass_pos (ρ j)))
      (Finset.prod_pos fun s _ => ?_)
    have hmem := Qd.node_mem (ρ j)
    split_ifs <;> linarith
  linarith

private theorem wordOfChosen_exists {d t : ℕ} (hd : 2 ≤ d) (c : Fin t → Fin d) :
    ∃ w : Word d t, chosenSeq w = c :=
  ⟨fun j => slotLetter hd (c j), funext fun j => slotLetter_chosen hd (c j)⟩

private theorem ordRoot_unique_slot {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) :
    ∃! p : Fin t × Fin d, p.2 ∈ sideSlots (letterAt w p.1) ∧ slotAt P w p.1 p.2 = some i := by
  have h1 : addrCount P w i = 1 := (mem_filter.1 hi).2.1
  unfold addrCount at h1
  have hex : ∃ k : Fin t, 0 < (slotsTo P w k i).card := by
    by_contra hall
    push Not at hall
    have hz : ∑ k : Fin t, (slotsTo P w k i).card = 0 :=
      Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
    omega
  obtain ⟨k, hkpos⟩ := hex
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin t)) (fun k' => (slotsTo P w k' i).card) (mem_univ k)
  rw [h1] at hsplit
  have hk1 : (slotsTo P w k i).card = 1 := by omega
  have hrest0 : ∑ k' ∈ univ.erase k, (slotsTo P w k' i).card = 0 := by omega
  have hkz : ∀ k' : Fin t, k' ≠ k → (slotsTo P w k' i).card = 0 := fun k' hne =>
    (Finset.sum_eq_zero_iff.1 hrest0) k' (mem_erase.2 ⟨hne, mem_univ _⟩)
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hk1
  have hsmem : s ∈ slotsTo P w k i := hs.symm ▸ mem_singleton_self s
  refine ⟨(k, s), ⟨(mem_filter.1 hsmem).1, (mem_filter.1 hsmem).2⟩, ?_⟩
  rintro ⟨k', s'⟩ ⟨hss', hslot'⟩
  have hm' : s' ∈ slotsTo P w k' i := mem_filter.2 ⟨hss', hslot'⟩
  have hkk : k' = k := by
    by_contra hne
    have h0 := hkz k' hne
    have hpos : 0 < (slotsTo P w k' i).card := Finset.card_pos.2 ⟨s', hm'⟩
    omega
  rcases hkk with rfl
  have hss : s' = s := mem_singleton.1 (hs ▸ hm')
  rcases hss with rfl; rfl

private theorem rootLabR_of_ordRoot {m t : ℕ} (Qd : Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w) {k : Fin t} {s : Fin d}
    (hs : s ∈ sideSlots (letterAt w k)) (hslot : slotAt P w k s = some i) :
    rootLabR P Qd w ρ 1 0 i = Qd.node (ρ (Fin.rev k)) ∧
      rootLabR P Qd w ρ 1 1 i = markOf (letterAt w k) s := by
  obtain ⟨p, hp, huniq⟩ := ordRoot_unique_slot P w hi
  have hp_eq : (k, s) = p := huniq (k, s) ⟨hs, hslot⟩
  have hslots_eq : ∀ k' : Fin t, slotsTo P w k' i = if k' = k then {s} else ∅ := by
    intro k'; ext s'
    by_cases hkk : k' = k
    · rcases hkk.symm with rfl; simp only [↓reduceIte, mem_singleton, slotsTo, mem_filter]
      exact ⟨fun h => congrArg Prod.snd ((huniq (k, s') h).trans hp_eq.symm),
        fun h => h ▸ ⟨hs, hslot⟩⟩
    · simp only [if_neg hkk, notMem_empty, iff_false, slotsTo, mem_filter]
      intro h; exact hkk (congrArg Prod.fst ((huniq (k', s') h).trans hp_eq.symm))
  have hD : dirD P Qd w ρ i = dirDs Qd ρ k := by
    unfold dirD
    rw [Finset.sum_eq_single k (fun k' _ hne => by rw [hslots_eq k', if_neg hne]; simp)
      (fun h => absurd (mem_univ k) h), hslots_eq k, if_pos rfl]
    simp
  have hE : dirE P Qd w ρ i = dirEs Qd w ρ k s := by
    unfold dirE
    rw [Finset.sum_eq_single k (fun k' _ hne => by rw [hslots_eq k', if_neg hne]; simp)
      (fun h => absurd (mem_univ k) h), hslots_eq k, if_pos rfl]
    simp
  unfold rootLabR
  rw [hD, hE]; unfold dirDs dirEs
  constructor <;> ring

private def slotRoot {t : ℕ} (w0 : Word d t) (Y : Finset V) (j : Fin t) (s : Fin d) : Option V :=
  if s ∈ sideSlots (letterAt w0 (Fin.rev j)) then
    match slotAt P w0 (Fin.rev j) s with
    | some i => if i ∈ Y then some i else none
    | none => none
  else none

private def combineM {t : ℕ} (w0 : Word d t) (Y : Finset V) (M0 : Fin t → Fin d → Bool)
    (S : Finset V) : Fin t → Fin d → Bool :=
  fun j s =>
    match slotRoot P w0 Y j s with
    | some i => decide (i ∈ S)
    | none => M0 j s

private def offW {m t : ℕ} (Qd : Quadrature d m) (w0 : Word d t) (Y : Finset V)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) (M0 : Fin t → Fin d → Bool) : ℝ :=
  ∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M0 j (c j) then 0 else 1) *
    ∏ s ∈ (univ.erase (c j)).filter (fun s => (slotRoot P w0 Y j s).isNone),
      (if M0 j s then Qd.node (ρ j) else 1 - Qd.node (ρ j))

private theorem offW_nonneg {m t : ℕ} (Qd : Quadrature d m) (w0 : Word d t) (Y : Finset V)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) (M0 : Fin t → Fin d → Bool) :
    0 ≤ offW P Qd w0 Y c ρ M0 := by
  unfold offW
  refine Finset.prod_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Qd.mass_pos _).le) (by split_ifs <;> norm_num)) (Finset.prod_nonneg fun s _ => ?_)
  have hm := Qd.node_mem (ρ j)
  split_ifs <;> linarith

private theorem slotRoot_chosen_none {t : ℕ} (w0 : Word d t) (Y : Finset V) (j : Fin t) :
    slotRoot P w0 Y j (chosenSeq w0 j) = none := by
  unfold slotRoot
  have hnot : chosenSeq w0 j ∉ sideSlots (letterAt w0 (Fin.rev j)) := by
    simp [sideSlots, letterAt, chosenSeq]
  rw [if_neg hnot]

/-- Factoring the generative sum over `M` into off-`Y` marks `M0` and independent Bernoulli `Y`-marks. -/
private theorem gen_factor_Y {m t : ℕ} (Qd : Quadrature d m) (c : Fin t → Fin d) (w0 : Word d t)
    (hc : chosenSeq w0 = c) (Y : Finset V) (hY : Y ⊆ ordRoots P w0) (ρ : Fin t → Fin m)
    (f : (Fin t → Fin d → Bool) → ℝ) :
    ∑ M : Fin t → Fin d → Bool, (∏ j, genW Qd (c j) (ρ j) (M j)) * f M =
      ∑ M0 ∈ (univ : Finset (Fin t → Fin d → Bool)).filter
          (fun M0 => ∀ j s, (slotRoot P w0 Y j s).isSome → M0 j s = false),
        offW P Qd w0 Y c ρ M0 *
          SCScores.bernExp Y (rootLabR P Qd w0 ρ 1 0) (fun S => f (combineM P w0 Y M0 S)) := by
  classical
  set OffSet := (univ : Finset (Fin t → Fin d → Bool)).filter
    (fun M0 => ∀ j s, (slotRoot P w0 Y j s).isSome → M0 j s = false)
  have hsr_iff : ∀ j s i, slotRoot P w0 Y j s = some i ↔
      i ∈ Y ∧ s ∈ sideSlots (letterAt w0 (Fin.rev j)) ∧ slotAt P w0 (Fin.rev j) s = some i := by
    intro j s i
    unfold slotRoot
    constructor
    · intro h
      by_cases hs : s ∈ sideSlots (letterAt w0 (Fin.rev j))
      · rw [if_pos hs] at h
        cases hst : slotAt P w0 (Fin.rev j) s with
        | none => rw [hst] at h; simp at h
        | some v =>
          rw [hst] at h; dsimp only at h
          by_cases hv : v ∈ Y
          · rw [if_pos hv] at h
            rcases Option.some.inj h with rfl
            exact ⟨hv, hs, rfl⟩
          · rw [if_neg hv] at h; simp at h
      · rw [if_neg hs] at h; simp at h
    · rintro ⟨hiY, hs, hst⟩
      rw [if_pos hs, hst]; simp [hiY]
  have hsr_inj : ∀ j₁ s₁ j₂ s₂ i, slotRoot P w0 Y j₁ s₁ = some i →
      slotRoot P w0 Y j₂ s₂ = some i → j₁ = j₂ ∧ s₁ = s₂ := by
    intro j₁ s₁ j₂ s₂ i h1 h2
    obtain ⟨hiY, hs1, hst1⟩ := (hsr_iff j₁ s₁ i).1 h1
    obtain ⟨_, hs2, hst2⟩ := (hsr_iff j₂ s₂ i).1 h2
    obtain ⟨p, _, huniq⟩ := ordRoot_unique_slot P w0 (hY hiY)
    have e := (huniq (Fin.rev j₁, s₁) ⟨hs1, hst1⟩).trans (huniq (Fin.rev j₂, s₂) ⟨hs2, hst2⟩).symm
    exact ⟨Fin.rev_injective (congrArg Prod.fst e), congrArg Prod.snd e⟩
  have hsr_surj : ∀ i ∈ Y, ∃ j s, slotRoot P w0 Y j s = some i := fun i hi => by
    obtain ⟨⟨k, s⟩, ⟨hs, hst⟩, _⟩ := ordRoot_unique_slot P w0 (hY hi)
    exact ⟨Fin.rev k, s, (hsr_iff (Fin.rev k) s i).2 ⟨hi, by simpa using hs, by simpa using hst⟩⟩
  have hprod_eq : ∀ M0 ∈ OffSet, ∀ S ∈ Y.powerset,
      (∏ j : Fin t, genW Qd (c j) (ρ j) (combineM P w0 Y M0 S j)) =
        offW P Qd w0 Y c ρ M0 * SCScores.bernW Y (rootLabR P Qd w0 ρ 1 0) S := by
    intro M0 _ S hS
    have hSY : S ⊆ Y := mem_powerset.1 hS
    have hsplit_j : ∀ j : Fin t,
        genW Qd (c j) (ρ j) (combineM P w0 Y M0 S j) =
          ((d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M0 j (c j) then 0 else 1) *
            ∏ s ∈ (univ.erase (c j)).filter (fun s => (slotRoot P w0 Y j s).isNone),
              (if M0 j s then Qd.node (ρ j) else 1 - Qd.node (ρ j))) *
          ∏ s ∈ (univ.erase (c j)).filter (fun s => (slotRoot P w0 Y j s).isSome),
            (if combineM P w0 Y M0 S j s then Qd.node (ρ j) else 1 - Qd.node (ρ j)) := by
      intro j
      unfold genW
      have hc0 : slotRoot P w0 Y j (c j) = none := by rw [← hc]; exact slotRoot_chosen_none P w0 Y j
      have hcomb_c : combineM P w0 Y M0 S j (c j) = M0 j (c j) := by unfold combineM; rw [hc0]
      rw [hcomb_c]
      rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase (c j)) (fun s => (slotRoot P w0 Y j s).isNone)]
      rw [← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun s hs => ?_
        have hnone : slotRoot P w0 Y j s = none := Option.isNone_iff_eq_none.1 (mem_filter.1 hs).2
        simp [combineM, hnone]
      · refine Finset.prod_congr (by ext s; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]) fun _ _ => rfl
    rw [Finset.prod_congr rfl fun j _ => hsplit_j j, Finset.prod_mul_distrib]
    congr 1
    have hlhs_eq : ∏ j : Fin t, ∏ s ∈ (univ.erase (c j)).filter (fun s => (slotRoot P w0 Y j s).isSome),
        (if combineM P w0 Y M0 S j s then Qd.node (ρ j) else 1 - Qd.node (ρ j)) =
        ∏ i ∈ Y, (if i ∈ S then rootLabR P Qd w0 ρ 1 0 i else 1 - rootLabR P Qd w0 ρ 1 0 i) := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun p hp => (slotRoot P w0 Y p.1 p.2).get (mem_filter.1 (mem_sigma.1 hp).2).2)
        ?_ ?_ ?_ ?_
      · intro p hp
        have hs : (slotRoot P w0 Y p.1 p.2).isSome := (mem_filter.1 (mem_sigma.1 hp).2).2
        have heq := Option.some_get hs
        exact ((hsr_iff p.1 p.2 _).1 heq.symm).1
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : slotRoot P w0 Y p₁.1 p₁.2 = some ((slotRoot P w0 Y p₁.1 p₁.2).get (mem_filter.1 (mem_sigma.1 hp₁).2).2) :=
          (Option.some_get _).symm
        have h2 : slotRoot P w0 Y p₂.1 p₂.2 = some ((slotRoot P w0 Y p₁.1 p₁.2).get (mem_filter.1 (mem_sigma.1 hp₁).2).2) := by
          rw [heq]; exact (Option.some_get _).symm
        obtain ⟨hj, hs⟩ := hsr_inj p₁.1 p₁.2 p₂.1 p₂.2 _ h1 h2
        exact Sigma.ext hj (heq_of_eq hs)
      · intro i hi
        obtain ⟨j, s, hjs⟩ := hsr_surj i hi
        have hs_side := ((hsr_iff j s i).1 hjs).2.1
        have hsc : s ≠ c j := by
          rw [← hc]; simpa [sideSlots, letterAt, chosenSeq] using (mem_filter.1 hs_side).2
        refine ⟨⟨j, s⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_erase.2 ⟨hsc, mem_univ _⟩, by simp [hjs]⟩⟩, ?_⟩
        simp [hjs]
      · intro p hp
        have hsome : (slotRoot P w0 Y p.1 p.2).isSome := (mem_filter.1 (mem_sigma.1 hp).2).2
        set i := (slotRoot P w0 Y p.1 p.2).get hsome
        have hsr_eq : slotRoot P w0 Y p.1 p.2 = some i := (Option.some_get hsome).symm
        obtain ⟨hiY, hss, hst⟩ := (hsr_iff p.1 p.2 i).1 hsr_eq
        have hlab := (rootLabR_of_ordRoot P Qd w0 ρ (hY hiY) hss hst).1
        rw [Fin.rev_rev] at hlab
        rw [hlab]
        unfold combineM; rw [hsr_eq]
        by_cases hiS : i ∈ S <;> simp [hiS]
    rw [hlhs_eq]
    unfold SCScores.bernW
    rw [← Finset.prod_filter_mul_prod_filter_not Y (fun i => i ∈ S)]
    congr 1
    · rw [show Y.filter (fun i => i ∈ S) = S from by
        ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSY h, h⟩⟩]
      exact Finset.prod_congr rfl fun i hi => if_pos hi
    · rw [show Y.filter (fun i => i ∉ S) = Y \ S from by ext i; simp [mem_sdiff]]
      exact Finset.prod_congr rfl fun i hi => if_neg (mem_sdiff.1 hi).2
  unfold SCScores.bernExp
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => combineM P w0 Y p.1 p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro ⟨M₁, S₁⟩ hp₁ ⟨M₂, S₂⟩ hp₂ heq
    have hM₁ := (mem_filter.1 (mem_product.1 hp₁).1).2
    have hM₂ := (mem_filter.1 (mem_product.1 hp₂).1).2
    have hS₁ : S₁ ⊆ Y := mem_powerset.1 (mem_product.1 hp₁).2
    have hS₂ : S₂ ⊆ Y := mem_powerset.1 (mem_product.1 hp₂).2
    dsimp only at hM₁ hM₂ heq
    have hMeq : M₁ = M₂ := by
      funext j s
      cases hsr : slotRoot P w0 Y j s with
      | none =>
        have h := congrFun (congrFun heq j) s
        unfold combineM at h; rw [hsr] at h; exact h
      | some i =>
        rw [hM₁ j s (by simp [hsr]), hM₂ j s (by simp [hsr])]
    have hSeq : S₁ = S₂ := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, s, hjs⟩ := hsr_surj i (hS₁ hi)
        have h := congrFun (congrFun heq j) s
        unfold combineM at h; rw [hjs] at h
        exact of_decide_eq_true (h.symm.trans (decide_eq_true hi))
      · intro hi
        obtain ⟨j, s, hjs⟩ := hsr_surj i (hS₂ hi)
        have h := congrFun (congrFun heq j) s
        unfold combineM at h; rw [hjs] at h
        exact of_decide_eq_true (h.trans (decide_eq_true hi))
    exact Prod.ext hMeq hSeq
  · intro M _
    let M0 : Fin t → Fin d → Bool := fun j s => if (slotRoot P w0 Y j s).isSome then false else M j s
    let S : Finset V := Y.filter (fun i => ∃ j s, slotRoot P w0 Y j s = some i ∧ M j s = true)
    refine ⟨(M0, S), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun j s hs => by
      dsimp only [M0]; rw [if_pos hs]⟩,
      mem_powerset.2 (filter_subset _ _)⟩, ?_⟩
    funext j s
    unfold combineM
    cases hsr : slotRoot P w0 Y j s with
    | none => simp [M0, hsr]
    | some i =>
      dsimp only
      have hiY : i ∈ Y := ((hsr_iff j s i).1 hsr).1
      by_cases hM : M j s = true
      · rw [hM, decide_eq_true_eq]; exact mem_filter.2 ⟨hiY, j, s, hsr, hM⟩
      · have hMf : M j s = false := Bool.eq_false_iff.2 hM
        rw [hMf, decide_eq_false_iff_not]
        intro hmem
        obtain ⟨_, j', s', hjs', hM'⟩ := mem_filter.1 hmem
        obtain ⟨rfl, rfl⟩ := hsr_inj j s j' s' i hsr hjs'
        exact hM hM'
  · intro ⟨M0, S⟩ hp
    rw [← mul_assoc, ← hprod_eq M0 (mem_product.1 hp).1 S (mem_product.1 hp).2]

end genfactor

/-! ## §4. Core conditional inequality and assembly of `i6_marks_proof` -/

/-- Core pointwise-in-`(c, ρ, M0, U)` bound: combines the (B9) tail split with multiaffinity + Lemma S1. -/
private theorem cond_bound_single_U {V : Type*} [DecidableEq V] (Y : Finset V) (ρ_Y : V → ℝ)
    (hρ : ∀ i ∈ Y, 0 ≤ ρ_Y i ∧ ρ_Y i ≤ 1)
    (fU zM : Finset V → ℝ) (hfU : ∀ S ∈ Y.powerset, 0 ≤ fU S)
    (K fρ zρ zρ_ord zρ_exc Z : ℝ)
    (hK : 0 ≤ K) (hfρ : 0 ≤ fρ) (hZ : 1 ≤ Z) (hzρ_nn : 0 ≤ zρ)
    (hzρ_split : zρ ≤ zρ_ord + zρ_exc) (hzρ_ord_nn : 0 ≤ zρ_ord) (hzρ_exc_nn : 0 ≤ zρ_exc)
    {s h' α c c_sc C_sc C_tail τ : ℝ}
    (hs : 1 < s) (hsh : s < h') (hα : α = (h' - s) / (h' - 1))
    (hc : 0 < c) (hc_sc : 0 < c_sc) (_hC_sc : 0 ≤ C_sc) (hC_tail1 : 1 ≤ C_tail)
    (hC_tail : C_sc ≤ c_sc * C_tail / 2)
    (hc1 : c * (h' / (h' - s)) ≤ c_sc / 2)
    (hc2 : c * C_tail ≤ α * (h' - 1) * τ ^ 2 / (2 * h'))
    (hB9 : SCScores.bernExp Y ρ_Y (fun S => Real.exp (c_sc * zM S)) ≤ Real.exp (C_sc * (Z + zρ)))
    (hMean : SCScores.bernExp Y ρ_Y fU = fρ)
    (hS1 : fρ ^ h' * Real.exp ((h' - 1) * τ ^ 2 * zρ_ord / 2) ≤
      SCScores.bernExp Y ρ_Y (fun S => fU S ^ h')) :
    SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s * Real.exp (c * zM S)) ≤
      2 * Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) *
        (SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ h')) ^ (s / h') := by
  classical
  set T : ℝ := Z + zρ
  have hT_pos : 0 < T := by linarith
  have hw : ∀ S ∈ Y.powerset, 0 ≤ SCScores.bernW Y ρ_Y S := fun S hS =>
    bernW_nonneg_of_mem Y ρ_Y hρ (mem_powerset.1 hS)
  have hh'_pos : 0 < h' := by linarith
  have hh'1 : 0 < h' - 1 := by linarith
  have hhs : 0 < h' - s := by linarith
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one hh'1]; linarith
  have h1α0 : 0 < 1 - α := by linarith
  have hα_id : α + (1 - α) * h' = s := by rw [hα]; field_simp; ring
  have hα_div : α / h' + (1 - α) = s / h' := by
    have : α + (1 - α) * h' = s := hα_id
    field_simp; linarith
  set E_h' : ℝ := SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ h')
  have hE_nn : 0 ≤ E_h' := Finset.sum_nonneg fun S hS =>
    mul_nonneg (hw S hS) (Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
  -- Split into tail (`C_tail * T < zM S`) and complement (`zM S ≤ C_tail * T`)
  set indT : Finset V → ℝ := fun S => if C_tail * T < zM S then 1 else 0
  set indC : Finset V → ℝ := fun S => if C_tail * T < zM S then 0 else 1
  have hsplit : SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s * Real.exp (c * zM S)) =
      SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s * (indT S * Real.exp (c * zM S))) +
      SCScores.bernExp Y ρ_Y (fun S => indC S * ((K * fU S) ^ s * Real.exp (c * zM S))) := by
    unfold SCScores.bernExp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [indT, indC]; split_ifs <;> ring
  -- Part 1: Tail bound via weighted Hölder with `(h'/s, h'/(h'-s))`
  have hpq1 : (h' / s).HolderConjugate (h' / (h' - s)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div (by linarith)]; exact hsh, ?_⟩
    field_simp; ring
  have htail_exp : SCScores.bernExp Y ρ_Y (fun S => (indT S * Real.exp (c * zM S)) ^ (h' / (h' - s))) ≤ 1 := by
    have hstep : ∀ S ∈ Y.powerset,
        (indT S * Real.exp (c * zM S)) ^ (h' / (h' - s)) ≤
          Real.exp (-C_sc * T) * Real.exp (c_sc * zM S) := by
      intro S _
      simp only [indT]
      split_ifs with hgt
      · rw [one_mul, ← Real.exp_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : c * zM S * (h' / (h' - s)) ≤ (c_sc / 2) * zM S := by
          have hzpos : 0 < zM S := lt_trans (mul_pos (by linarith) hT_pos) hgt
          calc c * zM S * (h' / (h' - s)) = (c * (h' / (h' - s))) * zM S := by ring
            _ ≤ (c_sc / 2) * zM S := mul_le_mul_of_nonneg_right hc1 hzpos.le
        have h2 : C_sc * T ≤ (c_sc / 2) * zM S := by
          calc C_sc * T ≤ (c_sc * C_tail / 2) * T := mul_le_mul_of_nonneg_right hC_tail hT_pos.le
            _ = (c_sc / 2) * (C_tail * T) := by ring
            _ ≤ (c_sc / 2) * zM S := mul_le_mul_of_nonneg_left hgt.le (by positivity)
        linarith
      · rw [zero_mul, Real.zero_rpow (by positivity)]
        positivity
    calc SCScores.bernExp Y ρ_Y (fun S => (indT S * Real.exp (c * zM S)) ^ (h' / (h' - s)))
        ≤ SCScores.bernExp Y ρ_Y (fun S => Real.exp (-C_sc * T) * Real.exp (c_sc * zM S)) :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hstep S hS) (hw S hS)
      _ = Real.exp (-C_sc * T) * SCScores.bernExp Y ρ_Y (fun S => Real.exp (c_sc * zM S)) := by
          unfold SCScores.bernExp; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ ≤ Real.exp (-C_sc * T) * Real.exp (C_sc * T) :=
          mul_le_mul_of_nonneg_left hB9 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hpart1 : SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s * (indT S * Real.exp (c * zM S))) ≤
      E_h' ^ (s / h') := by
    have hH := weighted_holder Y.powerset (SCScores.bernW Y ρ_Y)
      (fun S => (K * fU S) ^ s) (fun S => indT S * Real.exp (c * zM S)) hpq1 hw
      (fun S hS => Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
      (fun S _ => mul_nonneg (by simp only [indT]; split_ifs <;> norm_num) (Real.exp_pos _).le)
    have hpow : ∀ S ∈ Y.powerset, ((K * fU S) ^ s) ^ (h' / s) = (K * fU S) ^ h' := fun S hS => by
      rw [← Real.rpow_mul (mul_nonneg hK (hfU S hS)), mul_div_cancel₀ _ (by linarith)]
    have hEeq : (∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S * ((K * fU S) ^ s) ^ (h' / s)) = E_h' :=
      Finset.sum_congr rfl fun S hS => by rw [hpow S hS]
    rw [hEeq, one_div_div] at hH
    have h1 : (∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S *
        (indT S * Real.exp (c * zM S)) ^ (h' / (h' - s))) ^ (1 / (h' / (h' - s))) ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ (1 / (h' / (h' - s))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun S hS => mul_nonneg (hw S hS)
              (Real.rpow_nonneg (mul_nonneg (by simp only [indT]; split_ifs <;> norm_num)
                (Real.exp_pos _).le) _)) htail_exp (by positivity)
        _ = 1 := Real.one_rpow _
    exact hH.trans (by nlinarith [Real.rpow_nonneg hE_nn (s / h')])
  -- Part 2: Complement bound via Hölder `(1/α, 1/(1-α))` + multiaffinity + Lemma S1
  have hpq2 : (1 / α).HolderConjugate (1 / (1 - α)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hα0]; exact hα1, by simp⟩
  have hS_pow : SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s) ≤
      (K * fρ) ^ α * E_h' ^ (1 - α) := by
    have hfac : ∀ S ∈ Y.powerset,
        (K * fU S) ^ s = (K * fU S) ^ α * (K * fU S) ^ ((1 - α) * h') := fun S hS => by
      rw [← Real.rpow_add' (mul_nonneg hK (hfU S hS)) (by linarith [hα_id]), hα_id]
    have hH := weighted_holder Y.powerset (SCScores.bernW Y ρ_Y)
      (fun S => (K * fU S) ^ α) (fun S => (K * fU S) ^ ((1 - α) * h')) hpq2 hw
      (fun S hS => Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
      (fun S hS => Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
    have heq0 : SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s) =
        ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S *
          ((K * fU S) ^ α * (K * fU S) ^ ((1 - α) * h')) :=
      Finset.sum_congr rfl fun S hS => by dsimp only; rw [hfac S hS]
    have heq1 : ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S * ((K * fU S) ^ α) ^ (1 / α) = K * fρ := by
      calc _ = ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S * (K * fU S) :=
            Finset.sum_congr rfl fun S hS => by
              rw [← Real.rpow_mul (mul_nonneg hK (hfU S hS)), mul_one_div_cancel hα0.ne', Real.rpow_one]
        _ = K * SCScores.bernExp Y ρ_Y fU := by
            unfold SCScores.bernExp; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by ring
        _ = K * fρ := by rw [hMean]
    have heq2 : ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S *
        ((K * fU S) ^ ((1 - α) * h')) ^ (1 / (1 - α)) = E_h' :=
      Finset.sum_congr rfl fun S hS => by
        rw [← Real.rpow_mul (mul_nonneg hK (hfU S hS)),
          show (1 - α) * h' * (1 / (1 - α)) = h' by field_simp]
    rw [heq0]; refine hH.trans_eq ?_
    rw [heq1, heq2, one_div_one_div, one_div_one_div]
  have hS1_K : (K * fρ) ^ α * Real.exp (c * C_tail * zρ_ord) ≤ E_h' ^ (α / h') := by
    have hK_S1 : (K * fρ) ^ h' * Real.exp ((h' - 1) * τ ^ 2 * zρ_ord / 2) ≤ E_h' := by
      calc (K * fρ) ^ h' * Real.exp ((h' - 1) * τ ^ 2 * zρ_ord / 2)
          = K ^ h' * (fρ ^ h' * Real.exp ((h' - 1) * τ ^ 2 * zρ_ord / 2)) := by
            rw [Real.mul_rpow hK hfρ]; ring
        _ ≤ K ^ h' * SCScores.bernExp Y ρ_Y (fun S => fU S ^ h') :=
            mul_le_mul_of_nonneg_left hS1 (Real.rpow_nonneg hK _)
        _ = E_h' := by
            unfold E_h' SCScores.bernExp; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            dsimp only; rw [Real.mul_rpow hK (hfU S hS)]; ring
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hK hfρ) _) (Real.exp_pos _).le)
      hK_S1 (div_nonneg hα0.le hh'_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hK hfρ) _) (Real.exp_pos _).le,
      ← Real.rpow_mul (mul_nonneg hK hfρ), mul_div_cancel₀ _ hh'_pos.ne',
      ← Real.exp_mul] at hpow
    have hexp_le : Real.exp (c * C_tail * zρ_ord) ≤
        Real.exp ((h' - 1) * τ ^ 2 * zρ_ord / 2 * (α / h')) := by
      apply Real.exp_le_exp.2
      have h1 : (h' - 1) * τ ^ 2 * zρ_ord / 2 * (α / h') =
          (α * (h' - 1) * τ ^ 2 / (2 * h')) * zρ_ord := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hc2 hzρ_ord_nn
    exact (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (mul_nonneg hK hfρ) _)).trans hpow
  have hpart2 : SCScores.bernExp Y ρ_Y (fun S => indC S * ((K * fU S) ^ s * Real.exp (c * zM S))) ≤
      Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) * E_h' ^ (s / h') := by
    have hpt : ∀ S ∈ Y.powerset,
        indC S * ((K * fU S) ^ s * Real.exp (c * zM S)) ≤
          Real.exp (c * C_tail * T) * (K * fU S) ^ s := by
      intro S hS
      simp only [indC]
      split_ifs with hgt
      · rw [zero_mul]
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
      · rw [one_mul, mul_comm (Real.exp (c * C_tail * T))]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Real.rpow_nonneg (mul_nonneg hK (hfU S hS)) _)
        have hle : zM S ≤ C_tail * T := not_lt.1 hgt
        calc c * zM S ≤ c * (C_tail * T) := mul_le_mul_of_nonneg_left hle hc.le
          _ = c * C_tail * T := by ring
    have h1 : SCScores.bernExp Y ρ_Y (fun S => indC S * ((K * fU S) ^ s * Real.exp (c * zM S))) ≤
        Real.exp (c * C_tail * T) * SCScores.bernExp Y ρ_Y (fun S => (K * fU S) ^ s) := by
      calc _ ≤ SCScores.bernExp Y ρ_Y (fun S => Real.exp (c * C_tail * T) * (K * fU S) ^ s) :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hpt S hS) (hw S hS)
        _ = _ := by
            unfold SCScores.bernExp; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by ring
    have hT_exp : Real.exp (c * C_tail * T) ≤
        Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) * Real.exp (c * C_tail * zρ_ord) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hcc : 0 ≤ c * C_tail := mul_nonneg hc.le (by linarith)
      have := mul_le_mul_of_nonneg_left hzρ_split hcc
      dsimp only [T]; linarith
    have hE_split : E_h' ^ (α / h') * E_h' ^ (1 - α) = E_h' ^ (s / h') := by
      rw [← Real.rpow_add' hE_nn (by rw [hα_div]; positivity), hα_div]
    calc SCScores.bernExp Y ρ_Y (fun S => indC S * ((K * fU S) ^ s * Real.exp (c * zM S)))
        ≤ Real.exp (c * C_tail * T) * ((K * fρ) ^ α * E_h' ^ (1 - α)) :=
          h1.trans (mul_le_mul_of_nonneg_left hS_pow (Real.exp_pos _).le)
      _ ≤ (Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) *
            Real.exp (c * C_tail * zρ_ord)) * ((K * fρ) ^ α * E_h' ^ (1 - α)) :=
          mul_le_mul_of_nonneg_right hT_exp
            (mul_nonneg (Real.rpow_nonneg (mul_nonneg hK hfρ) _) (Real.rpow_nonneg hE_nn _))
      _ = Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) *
            (((K * fρ) ^ α * Real.exp (c * C_tail * zρ_ord)) * E_h' ^ (1 - α)) := by ring
      _ ≤ Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) *
            (E_h' ^ (α / h') * E_h' ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS1_K (Real.rpow_nonneg hE_nn _))
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) * E_h' ^ (s / h') := by
          rw [hE_split]
  have h1_le_exp : 1 ≤ Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) := by
    have h1 : 1 ≤ Real.exp (c * C_tail * Z) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ Real.exp (c * C_tail * zρ_exc) := Real.one_le_exp (by positivity)
    nlinarith
  have hpart1' : E_h' ^ (s / h') ≤
      Real.exp (c * C_tail * Z) * Real.exp (c * C_tail * zρ_exc) * E_h' ^ (s / h') := by
    have hnn := Real.rpow_nonneg hE_nn (s / h')
    nlinarith
  rw [hsplit]
  linarith

private def isLiveCM {V : Type*} [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
    (c0 : Fin t → Fin d) (M : Fin t → Fin d → Bool) : Prop :=
  ∃ w : Word d t, chosenSeq w = c0 ∧ markSeq w = M ∧ P.live w

private def i6mGLhs {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp : ℕ)
    (Ysel : Word d t → Finset V) (s c : ℝ)
    (c0 : Fin t → Fin d) (ρ : Fin t → Fin m) (M : Fin t → Fin d → Bool) : ℝ :=
  open Classical in
  if h : isLiveCM P c0 M then
    let w := Classical.choose h
    ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
      (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
        Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
          (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))
  else 0

private def i6mGRhs {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp_h : ℕ)
    (Zmin : (Fin t → Fin d) → ℝ) (h' cZ K_exc : ℝ)
    (c0 : Fin t → Fin d) (_ : Fin t → Fin m) (M : Fin t → Fin d → Bool) : ℝ :=
  open Classical in
  if h : isLiveCM P c0 M then
    let w := Classical.choose h
    2 * Real.exp K_exc *
      ((P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' + Real.exp (cZ * Zmin c0))
  else 0

/-- Live-fiber conditional bound on `bernExp Y ρ_Y` for fixed `(c0, ρ, w0, M0)`. -/
private theorem i6m_M0_live_bound {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (Dp : V → ℝ)
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rb bexp bexp_h b₂ : ℕ} (hrb_1 : 1 ≤ rb)
    (hbexp_eq : bexp = bexp_h + b₂) {CY : ℝ} (Ysel : Word d t → Finset V)
    (hYsel : YselOK P Dp rb CY Ysel)
    (Zmin : (Fin t → Fin d) → ℝ) (hZmin_ge1 : ∀ c0, 1 ≤ Zmin c0)
    {s h' α c c_sc C_sc cZ C_tail CE CS τ K_exc : ℝ}
    (hs1 : 1 < s) (hsh' : s < h') (hα : α = (h' - s) / (h' - 1))
    (hc_pos : 0 < c) (hc_sc : 0 < c_sc) (hC_sc : 0 ≤ C_sc) (hC_tail1 : 1 ≤ C_tail)
    (hC_tail : C_sc ≤ c_sc * C_tail / 2)
    (hc1 : c * (h' / (h' - s)) ≤ c_sc / 2)
    (hc2 : c * C_tail ≤ α * (h' - 1) * τ ^ 2 / (2 * h'))
    (hc3 : c * C_tail * (h' / (h' - s)) ≤ cZ)
    (hτ : 0 < τ) (hτ_node : ∀ l : Fin m, τ ≤ Qd.node l ∧ Qd.node l + τ ≤ 1)
    (hCE : 0 ≤ CE) (_hCS : 0 ≤ CS)
    (hK_exc_def : K_exc = (Real.log 2 + c * C_tail * CS ^ 2 + s * CE) *
      (1 + (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) + CY))
    (hb₂ : K_exc ≤ s * (b₂ : ℝ) / 2)
    (hExc : ∀ (w : Word d t), P.live w → ∀ Y : Finset V, Y ⊆ ordRoots P w →
      ∀ (lab : Fin t → Fin d → ℝ) (u : V → ℝ), (∀ k sl, 0 ≤ lab k sl ∧ lab k sl ≤ 1) →
        (∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) →
        (∀ k, ∀ sl ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k sl = some i → lab k sl = u i) →
        ∀ U : Finset V, U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y →
          Kext P Dp rb bexp_h w * SCScores.labF P (SCGreen.barePath P w) (pinGlue Y u U) ≤
            Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
              ‖Hlab P Dp rb bexp_h w (fun k sl => (lab k sl : ℂ))‖)
    (hLabScore : ∀ (l : List V) (u : V → ℝ), u ∈ SCScores.cube (SCForest.exX P l) →
      ∀ i ∈ SCForest.exX P l, |SCScores.maZ (SCForest.exX P l) (SCScores.labCoef P l) u i| ≤ CS)
    (c0 : Fin t → Fin d) (ρ : Fin t → Fin m) (w0 : Word d t) (hw0c : chosenSeq w0 = c0)
    (hw0live : P.live w0)
    (hZmin_B9_w0 : ∀ ub ∈ SCScores.cube (SCForest.exX P (SCGreen.barePath P w0)),
      SCScores.bernExp (SCForest.exX P (SCGreen.barePath P w0)) ub
          (fun W => Real.exp (c_sc * SCScores.hcZsq P (SCGreen.barePath P w0) (SCScores.indL W))) ≤
        Real.exp (C_sc * (Zmin c0 + SCScores.hcZsq P (SCGreen.barePath P w0) ub)))
    (M0 : Fin t → Fin d → Bool)
    (hliveS_all : ∀ S : Finset V, isLiveCM P c0 (combineM P w0 (Ysel w0) M0 S)) :
    SCScores.bernExp (Ysel w0) (rootLabR P Qd w0 ρ 1 0)
        (fun S => i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 (Ysel w0) M0 S)) ≤
      SCScores.bernExp (Ysel w0) (rootLabR P Qd w0 ρ 1 0)
        (fun S => i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 (Ysel w0) M0 S)) := by
  classical
  set l := SCGreen.barePath P w0
  set X := SCForest.exX P l
  set Y := Ysel w0
  have hY_ord : Y ⊆ ordRoots P w0 := (hYsel.2 w0 hw0live).1
  have hY_X : Y ⊆ X := hY_ord.trans (ordRoots_subset P w0)
  set ρ_Y : V → ℝ := rootLabR P Qd w0 ρ 1 0
  have hρ_margin : ∀ i ∈ Y, τ ≤ ρ_Y i ∧ ρ_Y i + τ ≤ 1 := fun i hi => by
    obtain ⟨⟨k, sl⟩, ⟨hss, hst⟩, _⟩ := ordRoot_unique_slot P w0 (hY_ord hi)
    have := (rootLabR_of_ordRoot P Qd w0 ρ (hY_ord hi) hss hst).1
    dsimp only [ρ_Y]; rw [this]; exact hτ_node _
  have hρ_01 : ∀ i ∈ Y, 0 ≤ ρ_Y i ∧ ρ_Y i ≤ 1 := fun i hi =>
    ⟨by linarith [(hρ_margin i hi).1], by linarith [(hρ_margin i hi).2]⟩
  have hw_bern : ∀ S ∈ Y.powerset, 0 ≤ SCScores.bernW Y ρ_Y S := fun S hS =>
    bernW_nonneg_of_mem Y ρ_Y hρ_01 (mem_powerset.1 hS)
  have hh'_pos : 0 < h' := by linarith
  have hhs : 0 < h' - s := by linarith
  set K := Kext P Dp rb bexp w0
  set K0 := Kext P Dp rb bexp_h w0
  set R := P.dampCharge Dp rb t w0
  have hK_nn : 0 ≤ K := Kext_nonneg P hd Dp (fun v => (hDp v).2) rb bexp w0
  have hK0_nn : 0 ≤ K0 := Kext_nonneg P hd Dp (fun v => (hDp v).2) rb bexp_h w0
  have hR_nn : 0 ≤ R := dampCharge_nonneg P Dp (fun v => (hDp v).1) rb t w0
  have hK_le : K ≤ Real.exp (-(b₂ : ℝ) * R / 2) * K0 := by
    dsimp only [K, K0]
    rw [hbexp_eq, Kext_add]
    exact mul_le_mul_of_nonneg_right (P.dampU_bounds Dp hDp rb b₂ w0 hw0live).2 hK0_nn
  let UA_S : Finset V → ℝ := fun S =>
    let wS := Classical.choose (hliveS_all S)
    P.dampU Dp rb bexp_h t wS * (P.toTree hd).Aw t wS
  have hUA_nn : ∀ S : Finset V, 0 ≤ UA_S S := fun S =>
    mul_nonneg (dampU_nonneg P Dp (fun v => (hDp v).2) rb bexp_h t _)
      ((P.toTree hd).sdl_Aw_nonneg hd t _ (Classical.choose_spec (hliveS_all S)).2.2)
  have hGlhs_S : ∀ S ∈ Y.powerset,
      i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 Y M0 S) =
        ∑ U ∈ (X \ Y).powerset,
          (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ s *
            Real.exp (c * SCScores.hcZsq P l (SCScores.indL (S ∪ U))) := by
    intro S hS
    have hSY : S ⊆ Y := mem_powerset.1 hS
    have hliveS := hliveS_all S
    simp only [i6mGLhs, dif_pos hliveS]
    set wS := Classical.choose hliveS
    obtain ⟨hwSc, hwSm, hwSlive⟩ := Classical.choose_spec hliveS
    have hcc : chosenSeq wS = chosenSeq w0 := hwSc.trans hw0c.symm
    have hpath : SCGreen.barePath P wS = l := barePath_congr P hcc
    have hYeq : Ysel wS = Y := hYsel.1 wS w0 hcc
    have hKeq : Kext P Dp rb bexp wS = K := Kext_congr_live P Dp rb bexp hcc hwSlive hw0live
    rw [hpath, hYeq, hKeq]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hU' : U ⊆ X \ Y := mem_powerset.1 hU
    have hpin_eq : pinGlue Y (rootLabR P Qd wS ρ 1 1) U = SCScores.indL (S ∪ U) := by
      rw [← pinGlue_indL_eq hU' hSY]
      funext i; unfold pinGlue
      by_cases hi : i ∈ Y
      · rw [if_pos hi, if_pos hi]
        obtain ⟨⟨k, sl⟩, ⟨hss, hst⟩, _⟩ := ordRoot_unique_slot P w0 (hY_ord hi)
        have hssS : sl ∈ sideSlots (letterAt wS k) := (sideSlots_congr hcc k).symm ▸ hss
        have hstS : slotAt P wS k sl = some i := (slotAt_congr P hcc k sl).symm ▸ hst
        have hi_ordS : i ∈ ordRoots P wS := (ordRoots_congr P hcc).symm ▸ hY_ord hi
        rw [(rootLabR_of_ordRoot P Qd wS ρ hi_ordS hssS hstS).2]
        have hsr : slotRoot P w0 Y (Fin.rev k) sl = some i := by
          unfold slotRoot
          rw [Fin.rev_rev, if_pos hss, hst]; simp [hi]
        have hmS : markSeq wS (Fin.rev k) sl = decide (i ∈ S) := by
          rw [hwSm]; unfold combineM; rw [hsr]
        unfold markOf letterAt SCScores.indL
        unfold markSeq at hmS
        exact if_congr (decide_eq_decide.1 hmS) rfl rfl
      · rw [if_neg hi, if_neg hi]
    rw [hpin_eq]
  set E_exc : ℝ := 1 + (nExc P w0 : ℝ) + ((ordRoots P w0 \ Y).card : ℝ)
  have hE_exc_bound : E_exc ≤ (1 + (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) + CY) * (1 + R) := by
    have h1 := nExc_le_dampCharge P hd Dp (fun v => (hDp v).1) hrb_1 w0 hw0live
    have h2 := (hYsel.2 w0 hw0live).2
    dsimp only [E_exc, R] at h1 ⊢
    linarith
  have hXY_le : ((X \ Y).card : ℝ) ≤ E_exc := by
    have hsub : X \ Y ⊆ (X \ ordRoots P w0) ∪ (ordRoots P w0 \ Y) := fun x hx => by
      obtain ⟨hxX, hxY⟩ := mem_sdiff.1 hx
      by_cases h : x ∈ ordRoots P w0
      · exact mem_union_right _ (mem_sdiff.2 ⟨h, hxY⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hxX, h⟩)
    have hc1 : (X \ Y).card ≤ (X \ ordRoots P w0).card + (ordRoots P w0 \ Y).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 : (X \ ordRoots P w0).card ≤ nExc P w0 := Nat.le_add_left _ _
    have hcast : ((X \ Y).card : ℝ) ≤ (nExc P w0 : ℝ) + ((ordRoots P w0 \ Y).card : ℝ) := by
      exact_mod_cast (hc1.trans (Nat.add_le_add_right hc2 _))
    dsimp only [E_exc]; linarith
  have hExc_S : ∀ U ∈ (X \ Y).powerset, ∀ S ∈ Y.powerset,
      K0 * SCScores.labF P l (SCScores.indL (S ∪ U)) ≤ Real.exp (CE * E_exc) * UA_S S := by
    intro U hU S hS
    have hU' : U ⊆ X \ Y := mem_powerset.1 hU
    have hSY : S ⊆ Y := mem_powerset.1 hS
    have hliveS := hliveS_all S
    set wS := Classical.choose hliveS
    obtain ⟨hwSc, hwSm, hwSlive⟩ := Classical.choose_spec hliveS
    have hcc : chosenSeq wS = chosenSeq w0 := hwSc.trans hw0c.symm
    have hpath : SCGreen.barePath P wS = l := barePath_congr P hcc
    have hY_S : Y ⊆ ordRoots P wS := (ordRoots_congr P hcc).symm ▸ hY_ord
    have hK0eq : Kext P Dp rb bexp_h wS = K0 := Kext_congr_live P Dp rb bexp_h hcc hwSlive hw0live
    have hlab01 : ∀ k sl, 0 ≤ markOf (letterAt wS k) sl ∧ markOf (letterAt wS k) sl ≤ 1 := fun k sl => by
      unfold markOf; split_ifs <;> norm_num
    have hu01 : ∀ i ∈ Y, 0 ≤ SCScores.indL S i ∧ SCScores.indL S i ≤ 1 := fun i _ => by
      unfold SCScores.indL; split_ifs <;> norm_num
    have hmatch : ∀ k, ∀ sl ∈ sideSlots (letterAt wS k), ∀ i ∈ Y,
        slotAt P wS k sl = some i → markOf (letterAt wS k) sl = SCScores.indL S i := by
      intro k sl hss i hi hst
      have hss0 : sl ∈ sideSlots (letterAt w0 k) := (sideSlots_congr hcc k) ▸ hss
      have hst0 : slotAt P w0 k sl = some i := (slotAt_congr P hcc k sl) ▸ hst
      have hsr : slotRoot P w0 Y (Fin.rev k) sl = some i := by
        unfold slotRoot; rw [Fin.rev_rev, if_pos hss0, hst0]; simp [hi]
      have hmS : markSeq wS (Fin.rev k) sl = decide (i ∈ S) := by
        rw [hwSm]; unfold combineM; rw [hsr]
      unfold markOf letterAt SCScores.indL
      unfold markSeq at hmS
      exact if_congr (decide_eq_decide.1 hmS) rfl rfl
    have hE := hExc wS hwSlive Y hY_S
      (fun k sl => markOf (letterAt wS k) sl) (SCScores.indL S) hlab01 hu01 hmatch U
      (by rw [hpath]; exact hU')
    rw [hK0eq, hpath, pinGlue_indL_eq hU' hSY, nExc_congr P hcc, ordRoots_congr P hcc,
      Hlab_one_one_norm P hd Qd Dp (fun v => (hDp v).2) rb bexp_h wS hwSlive ρ] at hE
    exact hE
  set E_UA : ℝ := SCScores.bernExp Y ρ_Y (fun S => UA_S S ^ h')
  have hE_UA_nn : 0 ≤ E_UA := Finset.sum_nonneg fun S hS =>
    mul_nonneg (hw_bern S hS) (Real.rpow_nonneg (hUA_nn S) _)
  have hU_bound : ∀ U ∈ (X \ Y).powerset,
      SCScores.bernExp Y ρ_Y (fun S =>
        (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ s *
          Real.exp (c * SCScores.hcZsq P l (SCScores.indL (S ∪ U)))) ≤
        2 * Real.exp (c * C_tail * Zmin c0) * Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) *
          Real.exp (-s * (b₂ : ℝ) * R / 2) * Real.exp (s * CE * E_exc) * E_UA ^ (s / h') := by
    intro U hU
    have hU' : U ⊆ X \ Y := mem_powerset.1 hU
    set ub := pinGlue Y ρ_Y U
    have hub_cube : ub ∈ SCScores.cube X := pinGlue_mem_cube X Y ρ_Y U hρ_01
    have hS1_pair := labF_mean_and_s1 hd P l hY_X hU' ρ_Y hτ (h := h')
      (fun i hi => (hρ_margin i hi).1) (fun i hi => (hρ_margin i hi).2) (by linarith)
    have hB9_U : SCScores.bernExp Y ρ_Y
        (fun S => Real.exp (c_sc * SCScores.hcZsq P l (SCScores.indL (S ∪ U)))) ≤
        Real.exp (C_sc * (Zmin c0 + SCScores.hcZsq P l ub)) := by
      rw [bernExp_pinGlue hY_X hU' ρ_Y (fun W => Real.exp (c_sc * SCScores.hcZsq P l (SCScores.indL W)))]
      exact hZmin_B9_w0 ub hub_cube
    have hzρ_split : SCScores.hcZsq P l ub ≤
        (∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) ub i ^ 2) +
        CS ^ 2 * ((X \ Y).card : ℝ) := by
      unfold SCScores.hcZsq SCScores.maZsq
      rw [← Finset.sum_sdiff hY_X, add_comm]
      refine add_le_add le_rfl ?_
      calc ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) ub i ^ 2
          ≤ ∑ _i ∈ X \ Y, CS ^ 2 := Finset.sum_le_sum fun i hi => by
            have h1 := hLabScore l ub hub_cube i (mem_sdiff.1 hi).1
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ((X \ Y).card : ℝ) * CS ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = CS ^ 2 * ((X \ Y).card : ℝ) := mul_comm _ _
    have hcond := cond_bound_single_U Y ρ_Y hρ_01
      (fun S => SCScores.labF P l (SCScores.indL (S ∪ U)))
      (fun S => SCScores.hcZsq P l (SCScores.indL (S ∪ U)))
      (fun S hS => (labF_pos hd P l (by
        rw [← pinGlue_indL_eq hU' (mem_powerset.1 hS)]
        exact pinGlue_mem_cube X Y _ U (fun i _ => by unfold SCScores.indL; split_ifs <;> norm_num))).le)
      K (SCScores.labF P l ub) (SCScores.hcZsq P l ub)
      (∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) ub i ^ 2)
      (CS ^ 2 * ((X \ Y).card : ℝ)) (Zmin c0)
      hK_nn (labF_pos hd P l hub_cube).le (hZmin_ge1 c0)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hzρ_split (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      hs1 hsh' hα hc_pos hc_sc hC_sc hC_tail1 hC_tail hc1 hc2 hB9_U hS1_pair.1 hS1_pair.2
    have hEh'_le : SCScores.bernExp Y ρ_Y (fun S => (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ h') ≤
        Real.exp (-h' * (b₂ : ℝ) * R / 2) * Real.exp (h' * CE * E_exc) * E_UA := by
      have hpt : ∀ S ∈ Y.powerset,
          (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ h' ≤
            Real.exp (-h' * (b₂ : ℝ) * R / 2) * Real.exp (h' * CE * E_exc) * UA_S S ^ h' := by
        intro S hS
        have hfnn : 0 ≤ SCScores.labF P l (SCScores.indL (S ∪ U)) :=
          (labF_pos hd P l (by
            rw [← pinGlue_indL_eq hU' (mem_powerset.1 hS)]
            exact pinGlue_mem_cube X Y _ U (fun i _ => by unfold SCScores.indL; split_ifs <;> norm_num))).le
        have h1 : K * SCScores.labF P l (SCScores.indL (S ∪ U)) ≤
            (Real.exp (-(b₂ : ℝ) * R / 2) * Real.exp (CE * E_exc)) * UA_S S := by
          calc K * SCScores.labF P l (SCScores.indL (S ∪ U))
              ≤ (Real.exp (-(b₂ : ℝ) * R / 2) * K0) * SCScores.labF P l (SCScores.indL (S ∪ U)) :=
                mul_le_mul_of_nonneg_right hK_le hfnn
            _ = Real.exp (-(b₂ : ℝ) * R / 2) * (K0 * SCScores.labF P l (SCScores.indL (S ∪ U))) := by ring
            _ ≤ Real.exp (-(b₂ : ℝ) * R / 2) * (Real.exp (CE * E_exc) * UA_S S) :=
                mul_le_mul_of_nonneg_left (hExc_S U hU S hS) (Real.exp_pos _).le
            _ = _ := by ring
        have h2 := Real.rpow_le_rpow (mul_nonneg hK_nn hfnn) h1 hh'_pos.le
        rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hUA_nn S),
          Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul] at h2
        refine h2.trans_eq ?_
        congr 2 <;> congr 1 <;> ring
      calc _ ≤ SCScores.bernExp Y ρ_Y (fun S =>
            Real.exp (-h' * (b₂ : ℝ) * R / 2) * Real.exp (h' * CE * E_exc) * UA_S S ^ h') :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hpt S hS) (hw_bern S hS)
        _ = Real.exp (-h' * (b₂ : ℝ) * R / 2) * Real.exp (h' * CE * E_exc) * E_UA := by
          unfold E_UA SCScores.bernExp; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
    have hEh'_pow : (SCScores.bernExp Y ρ_Y
        (fun S => (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ h')) ^ (s / h') ≤
        Real.exp (-s * (b₂ : ℝ) * R / 2) * Real.exp (s * CE * E_exc) * E_UA ^ (s / h') := by
      have hnn : 0 ≤ SCScores.bernExp Y ρ_Y
          (fun S => (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ h') :=
        Finset.sum_nonneg fun S hS => mul_nonneg (hw_bern S hS)
          (Real.rpow_nonneg (mul_nonneg hK_nn (labF_pos hd P l (by
            rw [← pinGlue_indL_eq hU' (mem_powerset.1 hS)]
            exact pinGlue_mem_cube X Y _ U (fun i _ => by unfold SCScores.indL; split_ifs <;> norm_num))).le) _)
      have hpow := Real.rpow_le_rpow hnn hEh'_le (show 0 ≤ s / h' by positivity)
      rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hE_UA_nn,
        Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul] at hpow
      have he1 : -h' * (b₂ : ℝ) * R / 2 * (s / h') = -s * (b₂ : ℝ) * R / 2 := by field_simp
      have he2 : h' * CE * E_exc * (s / h') = s * CE * E_exc := by field_simp
      rw [he1, he2] at hpow
      exact hpow
    refine hcond.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hEh'_pow
      (show (0 : ℝ) ≤ 2 * Real.exp (c * C_tail * Zmin c0) *
          Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) by positivity)
    exact hmul.trans_eq (by ring)
  have hswap : SCScores.bernExp Y ρ_Y
      (fun S => i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 Y M0 S)) =
      ∑ U ∈ (X \ Y).powerset, SCScores.bernExp Y ρ_Y (fun S =>
        (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ s *
          Real.exp (c * SCScores.hcZsq P l (SCScores.indL (S ∪ U)))) := by
    unfold SCScores.bernExp
    calc ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S *
          i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 Y M0 S)
        = ∑ S ∈ Y.powerset, ∑ U ∈ (X \ Y).powerset, SCScores.bernW Y ρ_Y S *
            ((K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ s *
              Real.exp (c * SCScores.hcZsq P l (SCScores.indL (S ∪ U)))) :=
          Finset.sum_congr rfl fun S hS => by rw [hGlhs_S S hS, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  have hcard_pow : (((X \ Y).powerset.card : ℕ) : ℝ) = Real.exp (Real.log 2 * ((X \ Y).card : ℝ)) := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habsorb : Real.exp (Real.log 2 * ((X \ Y).card : ℝ)) *
      Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) *
      Real.exp (s * CE * E_exc) * Real.exp (-s * (b₂ : ℝ) * R / 2) ≤ Real.exp K_exc := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 2 * ((X \ Y).card : ℝ) ≤ Real.log 2 * E_exc :=
      mul_le_mul_of_nonneg_left hXY_le hlog2
    have h2 : c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ)) ≤ c * C_tail * CS ^ 2 * E_exc := by
      have := mul_le_mul_of_nonneg_left hXY_le (show 0 ≤ c * C_tail * CS ^ 2 by positivity)
      linarith
    have h3 : (Real.log 2 + c * C_tail * CS ^ 2 + s * CE) * E_exc ≤ K_exc * (1 + R) := by
      rw [hK_exc_def]
      have := mul_le_mul_of_nonneg_left hE_exc_bound
        (show 0 ≤ Real.log 2 + c * C_tail * CS ^ 2 + s * CE by positivity)
      linarith
    have h4 : K_exc * R ≤ s * (b₂ : ℝ) / 2 * R := mul_le_mul_of_nonneg_right hb₂ hR_nn
    linarith
  have hyoung : Real.exp (c * C_tail * Zmin c0) * E_UA ^ (s / h') ≤
      E_UA + Real.exp (cZ * Zmin c0) := by
    have hpq : (h' / s).HolderConjugate (h' / (h' - s)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div (by linarith)]; exact hsh', by field_simp; ring⟩
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hE_UA_nn (s / h'))
      (Real.exp_pos (c * C_tail * Zmin c0)).le hpq
    rw [← Real.rpow_mul hE_UA_nn, div_mul_div_cancel₀ hh'_pos.ne', div_self (by linarith),
      Real.rpow_one, ← Real.exp_mul] at hy
    have hp1 : 1 ≤ h' / s := (one_le_div (by linarith)).2 hsh'.le
    have hq1 : 1 ≤ h' / (h' - s) := (one_le_div hhs).2 (by linarith)
    have h1 : E_UA / (h' / s) ≤ E_UA := div_le_self hE_UA_nn hp1
    have h2 : Real.exp (c * C_tail * Zmin c0 * (h' / (h' - s))) / (h' / (h' - s)) ≤
        Real.exp (cZ * Zmin c0) := by
      refine (div_le_self (Real.exp_pos _).le hq1).trans (Real.exp_le_exp.2 ?_)
      have hZ0 : 0 ≤ Zmin c0 := by linarith [hZmin_ge1 c0]
      calc c * C_tail * Zmin c0 * (h' / (h' - s))
          = (c * C_tail * (h' / (h' - s))) * Zmin c0 := by ring
        _ ≤ cZ * Zmin c0 := mul_le_mul_of_nonneg_right hc3 hZ0
    linarith [mul_comm (Real.exp (c * C_tail * Zmin c0)) (E_UA ^ (s / h'))]
  have hGrhs_eq : SCScores.bernExp Y ρ_Y
      (fun S => i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 Y M0 S)) =
      2 * Real.exp K_exc * (E_UA + Real.exp (cZ * Zmin c0)) := by
    have hpt : ∀ S ∈ Y.powerset,
        i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 Y M0 S) =
          2 * Real.exp K_exc * (UA_S S ^ h' + Real.exp (cZ * Zmin c0)) := fun S _ => by
      simp only [i6mGRhs, dif_pos (hliveS_all S), UA_S]
    unfold SCScores.bernExp E_UA
    calc ∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S *
          i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 Y M0 S)
        = ∑ S ∈ Y.powerset, 2 * Real.exp K_exc *
            (SCScores.bernW Y ρ_Y S * UA_S S ^ h' + SCScores.bernW Y ρ_Y S * Real.exp (cZ * Zmin c0)) :=
          Finset.sum_congr rfl fun S hS => by rw [hpt S hS]; ring
      _ = 2 * Real.exp K_exc * ((∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S * UA_S S ^ h') +
            (∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S) * Real.exp (cZ * Zmin c0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 2 * Real.exp K_exc * ((∑ S ∈ Y.powerset, SCScores.bernW Y ρ_Y S * UA_S S ^ h') +
            Real.exp (cZ * Zmin c0)) := by rw [sum_bernW_eq_one, one_mul]
  rw [hswap, hGrhs_eq]
  calc ∑ U ∈ (X \ Y).powerset, SCScores.bernExp Y ρ_Y (fun S =>
          (K * SCScores.labF P l (SCScores.indL (S ∪ U))) ^ s *
            Real.exp (c * SCScores.hcZsq P l (SCScores.indL (S ∪ U))))
      ≤ ∑ _U ∈ (X \ Y).powerset,
          (2 * Real.exp (c * C_tail * Zmin c0) *
            Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) *
            Real.exp (-s * (b₂ : ℝ) * R / 2) * Real.exp (s * CE * E_exc) * E_UA ^ (s / h')) :=
        Finset.sum_le_sum hU_bound
    _ = (((X \ Y).powerset.card : ℕ) : ℝ) *
          (2 * Real.exp (c * C_tail * Zmin c0) *
            Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) *
            Real.exp (-s * (b₂ : ℝ) * R / 2) * Real.exp (s * CE * E_exc) * E_UA ^ (s / h')) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (Real.exp (Real.log 2 * ((X \ Y).card : ℝ)) *
            Real.exp (c * C_tail * (CS ^ 2 * ((X \ Y).card : ℝ))) *
            Real.exp (s * CE * E_exc) * Real.exp (-s * (b₂ : ℝ) * R / 2)) *
          (Real.exp (c * C_tail * Zmin c0) * E_UA ^ (s / h')) := by
        rw [hcard_pow]; ring
    _ ≤ 2 * Real.exp K_exc * (Real.exp (c * C_tail * Zmin c0) * E_UA ^ (s / h')) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habsorb (by norm_num))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hE_UA_nn _))
    _ ≤ 2 * Real.exp K_exc * (E_UA + Real.exp (cZ * Zmin c0)) :=
        mul_le_mul_of_nonneg_left hyoung (by positivity)

/-- Generative-law comparison between `i6mGLhs` and `i6mGRhs`. -/
private theorem i6m_gen_bound {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (H_gen : GenStmt d Qd)
    (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rb bexp bexp_h b₂ : ℕ} (hrb_1 : 1 ≤ rb)
    (hbexp_eq : bexp = bexp_h + b₂) {CY : ℝ} (Ysel : Word d t → Finset V)
    (hYsel : YselOK P Dp rb CY Ysel)
    (Zmin : (Fin t → Fin d) → ℝ) (hZmin_ge1 : ∀ c0, 1 ≤ Zmin c0)
    {s h' α c c_sc C_sc cZ C_tail CE CS τ K_exc : ℝ}
    (hs1 : 1 < s) (hsh' : s < h') (hα : α = (h' - s) / (h' - 1))
    (hc_pos : 0 < c) (hc_sc : 0 < c_sc) (hC_sc : 0 ≤ C_sc) (hC_tail1 : 1 ≤ C_tail)
    (hC_tail : C_sc ≤ c_sc * C_tail / 2)
    (hc1 : c * (h' / (h' - s)) ≤ c_sc / 2)
    (hc2 : c * C_tail ≤ α * (h' - 1) * τ ^ 2 / (2 * h'))
    (hc3 : c * C_tail * (h' / (h' - s)) ≤ cZ)
    (hτ : 0 < τ) (hτ_node : ∀ l : Fin m, τ ≤ Qd.node l ∧ Qd.node l + τ ≤ 1)
    (hCE : 0 ≤ CE) (hCS : 0 ≤ CS)
    (hK_exc_def : K_exc = (Real.log 2 + c * C_tail * CS ^ 2 + s * CE) *
      (1 + (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) + CY))
    (hb₂ : K_exc ≤ s * (b₂ : ℝ) / 2)
    (hExc : ∀ (w : Word d t), P.live w → ∀ Y : Finset V, Y ⊆ ordRoots P w →
      ∀ (lab : Fin t → Fin d → ℝ) (u : V → ℝ), (∀ k sl, 0 ≤ lab k sl ∧ lab k sl ≤ 1) →
        (∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) →
        (∀ k, ∀ sl ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k sl = some i → lab k sl = u i) →
        ∀ U : Finset V, U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y →
          Kext P Dp rb bexp_h w * SCScores.labF P (SCGreen.barePath P w) (pinGlue Y u U) ≤
            Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
              ‖Hlab P Dp rb bexp_h w (fun k sl => (lab k sl : ℂ))‖)
    (hLabScore : ∀ (l : List V) (u : V → ℝ), u ∈ SCScores.cube (SCForest.exX P l) →
      ∀ i ∈ SCForest.exX P l, |SCScores.maZ (SCForest.exX P l) (SCScores.labCoef P l) u i| ≤ CS)
    (hZmin_B9 : ∀ (c0 : Fin t → Fin d) (w : Word d t), chosenSeq w = c0 →
      P.bareLiveP t w → ∀ ub ∈ SCScores.cube (SCForest.exX P (SCGreen.barePath P w)),
      SCScores.bernExp (SCForest.exX P (SCGreen.barePath P w)) ub
          (fun W => Real.exp (c_sc * SCScores.hcZsq P (SCGreen.barePath P w) (SCScores.indL W))) ≤
        Real.exp (C_sc * (Zmin c0 + SCScores.hcZsq P (SCGreen.barePath P w) ub))) :
    ∑ c0 : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
      (∏ j, genW Qd (c0 j) (ρ j) (M j)) * i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ M ≤
    ∑ c0 : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
      (∏ j, genW Qd (c0 j) (ρ j) (M j)) * i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ M := by
  classical
  refine Finset.sum_le_sum fun c0 _ => Finset.sum_le_sum fun ρ _ => ?_
  by_cases hexLive : ∃ w : Word d t, chosenSeq w = c0 ∧ P.live w
  · obtain ⟨w0, hw0c, hw0live⟩ := hexLive
    obtain ⟨st0, hst0⟩ := Option.isSome_iff_exists.1 hw0live
    obtain ⟨bs0, hbs0, -, -, -⟩ := P.live_bare w0 st0 hst0
    have hw0bare : (P.bareRun w0).isSome := by simp [hbs0]
    set Y := Ysel w0
    have hY_ord : Y ⊆ ordRoots P w0 := (hYsel.2 w0 hw0live).1
    rw [gen_factor_Y P Qd c0 w0 hw0c Y hY_ord ρ (i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ),
      gen_factor_Y P Qd c0 w0 hw0c Y hY_ord ρ (i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ)]
    refine Finset.sum_le_sum fun M0 _ => ?_
    have hoff_nn : 0 ≤ offW P Qd w0 Y c0 ρ M0 := offW_nonneg P Qd w0 Y c0 ρ M0
    by_cases hM0c : ∀ j : Fin t, M0 j (c0 j) = false
    · have hcomb_c : ∀ S : Finset V, ∀ j : Fin t, combineM P w0 Y M0 S j (c0 j) = false := fun S j => by
        unfold combineM; rw [← hw0c, slotRoot_chosen_none]; dsimp only; rw [hw0c]; exact hM0c j
      have hword : ∀ S : Finset V, ∃ w : Word d t, chosenSeq w = c0 ∧ markSeq w = combineM P w0 Y M0 S :=
        fun S => exists_word_of_cm hd Qd H_gen c0 (combineM P w0 Y M0 S) (hcomb_c S)
      have hlive_indep : ∀ S : Finset V, isLiveCM P c0 (combineM P w0 Y M0 S) ↔
          isLiveCM P c0 (combineM P w0 Y M0 ∅) := by
        intro S
        obtain ⟨wS, hwSc, hwSm⟩ := hword S
        obtain ⟨wE, hwEc, hwEm⟩ := hword ∅
        have hcc : chosenSeq wS = chosenSeq wE := hwSc.trans hwEc.symm
        have hbareS : (P.bareRun wS).isSome := by rw [bareRun_congr P (hwSc.trans hw0c.symm)]; exact hw0bare
        have hY_S : Y ⊆ ordRoots P wS := (ordRoots_congr P (hwSc.trans hw0c.symm)).symm ▸ hY_ord
        have hagree : ∀ k : Fin t, ∀ sl : Fin d, (∀ i ∈ Y, slotAt P wS k sl ≠ some i) →
            markSeq wS (Fin.rev k) sl = markSeq wE (Fin.rev k) sl := by
          intro k sl hno
          rw [hwSm, hwEm]; unfold combineM
          have hsr_none : slotRoot P w0 Y (Fin.rev k) sl = none := by
            unfold slotRoot
            by_cases hss : sl ∈ sideSlots (letterAt w0 (Fin.rev (Fin.rev k)))
            · rw [if_pos hss]
              cases hst : slotAt P w0 (Fin.rev (Fin.rev k)) sl with
              | none => rfl
              | some v =>
                dsimp only; rw [if_neg]
                intro hvY
                rw [Fin.rev_rev] at hst
                have hstS : slotAt P wS k sl = some v := (slotAt_congr P (hwSc.trans hw0c.symm) k sl).trans hst
                exact hno v hvY hstS
            · rw [if_neg hss]
          rw [hsr_none]
        have hiff := live_iff_of_agree_off_Y P hcc hbareS hY_S hagree
        constructor
        · rintro ⟨w', hw'c, hw'm, hw'live⟩
          have hwSlive : P.live wS := by
            unfold DirectedProblem.live at hw'live ⊢
            rwa [run_eq_of_chosen_mark P (hwSc.trans hw'c.symm) (hwSm.trans hw'm.symm)]
          exact ⟨wE, hwEc, hwEm, hiff.1 hwSlive⟩
        · rintro ⟨w', hw'c, hw'm, hw'live⟩
          have hwElive : P.live wE := by
            unfold DirectedProblem.live at hw'live ⊢
            rwa [run_eq_of_chosen_mark P (hwEc.trans hw'c.symm) (hwEm.trans hw'm.symm)]
          exact ⟨wS, hwSc, hwSm, hiff.2 hwElive⟩
      by_cases hM0live : isLiveCM P c0 (combineM P w0 Y M0 ∅)
      · refine mul_le_mul_of_nonneg_left ?_ hoff_nn
        exact i6m_M0_live_bound hd P Qd Dp hDp hrb_1 hbexp_eq Ysel hYsel Zmin hZmin_ge1
          hs1 hsh' hα hc_pos hc_sc hC_sc hC_tail1 hC_tail hc1 hc2 hc3 hτ hτ_node hCE hCS
          hK_exc_def hb₂ hExc hLabScore c0 ρ w0 hw0c hw0live
          (hZmin_B9 c0 w0 hw0c (show P.bareLiveP t w0 from hw0bare)) M0
          (fun S => (hlive_indep S).2 hM0live)
      · have h0 : ∀ S : Finset V, i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 Y M0 S) = 0 ∧
            i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 Y M0 S) = 0 := fun S => by
          have hn : ¬ isLiveCM P c0 (combineM P w0 Y M0 S) := fun h => hM0live ((hlive_indep S).1 h)
          simp [i6mGLhs, i6mGRhs, hn]
        have e1 : SCScores.bernExp Y (rootLabR P Qd w0 ρ 1 0)
            (fun S => i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ (combineM P w0 Y M0 S)) = 0 :=
          Finset.sum_eq_zero fun S _ => by dsimp only; rw [(h0 S).1, mul_zero]
        have e2 : SCScores.bernExp Y (rootLabR P Qd w0 ρ 1 0)
            (fun S => i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ (combineM P w0 Y M0 S)) = 0 :=
          Finset.sum_eq_zero fun S _ => by dsimp only; rw [(h0 S).2, mul_zero]
        rw [e1, e2]
    · push Not at hM0c
      obtain ⟨j0, hj0⟩ := hM0c
      have hj0t : M0 j0 (c0 j0) = true := Bool.eq_true_of_not_eq_false hj0
      have hoff0 : offW P Qd w0 Y c0 ρ M0 = 0 := by
        unfold offW
        refine Finset.prod_eq_zero (mem_univ j0) ?_
        simp [hj0t]
      rw [hoff0, zero_mul, zero_mul]
  · have h0 : ∀ M, i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ M = 0 ∧
        i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ M = 0 := fun M => by
      have hn : ¬ isLiveCM P c0 M := fun ⟨w, hwc, _, hwl⟩ => hexLive ⟨w, hwc, hwl⟩
      simp [i6mGLhs, i6mGRhs, hn]
    refine Finset.sum_le_sum fun M _ => ?_
    rw [(h0 M).1, (h0 M).2]

/-- Transport `i6m_gen_bound` back to `augLiveAt` and finish with HYP-M and the `Z_raw` charge. -/
private theorem i6m_finish {V : Type} [Fintype V] [DecidableEq V] {d m t n : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (H_gen : GenStmt d Qd)
    (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rb bexp bexp_h : ℕ} {CY : ℝ}
    (Ysel : Word d t → Finset V) (hYsel : YselOK P Dp rb CY Ysel)
    (Z_raw : Word d t → ℝ) (Zmin : (Fin t → Fin d) → ℝ)
    (hZmin_le : ∀ w : Word d t, Zmin (chosenSeq w) ≤ Z_raw w)
    {s h' p₀ c cZ C₁_sc C_h' K_exc : ℝ}
    (hh'_pos : 0 < h') (hh'p₀ : h' < p₀) (hcZ : 0 < cZ)
    (hgen_le :
      ∑ c0 : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
        (∏ j, genW Qd (c0 j) (ρ j) (M j)) * i6mGLhs P Qd Dp rb bexp Ysel s c c0 ρ M ≤
      ∑ c0 : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
        (∏ j, genW Qd (c0 j) (ρ j) (M j)) * i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc c0 ρ M)
    (hDM_P : nomE (liveMax P.liveP (fun u w =>
        (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
        (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀)) t ≤ C_h')
    (hZ_exp : ∑ w : Word d t, mass d t * Real.exp (cZ * Z_raw w) ≤ (2 * (n : ℝ) + 2) ^ C₁_sc) :
    augLiveAt P Qd t (fun w ρ =>
      ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
        (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
            (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
          Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
            (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))) ≤
      (2 * (n : ℝ) + 2) ^ (max 0 C₁_sc + (Nat.ceil (2 * Real.exp K_exc * (2 + max 0 C_h')) : ℝ)) := by
  classical
  have hG_lhs_eq : ∀ (w : Word d t) (ρ : Fin t → Fin m),
      (if P.live w then
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
            Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))
      else 0) = i6mGLhs P Qd Dp rb bexp Ysel s c (chosenSeq w) ρ (markSeq w) := by
    intro w ρ
    by_cases hw : P.live w
    · have hlcm : isLiveCM P (chosenSeq w) (markSeq w) := ⟨w, rfl, rfl, hw⟩
      rw [if_pos hw]; simp only [i6mGLhs, dif_pos hlcm]
      set w' := Classical.choose hlcm
      obtain ⟨hw'c, hw'm, hw'live⟩ := Classical.choose_spec hlcm
      have hpath : SCGreen.barePath P w' = SCGreen.barePath P w := barePath_congr P hw'c
      have hYeq : Ysel w' = Ysel w := hYsel.1 w' w hw'c
      have hKeq : Kext P Dp rb bexp w' = Kext P Dp rb bexp w :=
        Kext_congr_live P Dp rb bexp hw'c hw'live hw
      have hpin : ∀ U, pinGlue (Ysel w') (rootLabR P Qd w' ρ 1 1) U =
          pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U := fun U => by
        funext i; unfold pinGlue; rw [hYeq]
        by_cases hi : i ∈ Ysel w
        · rw [if_pos hi, if_pos hi]
          have hi_ord : i ∈ ordRoots P w := (hYsel.2 w hw).1 hi
          have hi_ord' : i ∈ ordRoots P w' := (ordRoots_congr P hw'c).symm ▸ hi_ord
          obtain ⟨⟨k, sl⟩, ⟨hss, hst⟩, _⟩ := ordRoot_unique_slot P w hi_ord
          have hss' : sl ∈ sideSlots (letterAt w' k) := (sideSlots_congr hw'c k).symm ▸ hss
          have hst' : slotAt P w' k sl = some i := (slotAt_congr P hw'c k sl).symm ▸ hst
          rw [(rootLabR_of_ordRoot P Qd w ρ hi_ord hss hst).2,
            (rootLabR_of_ordRoot P Qd w' ρ hi_ord' hss' hst').2]
          unfold markOf letterAt
          have hm0 := congrFun (congrFun hw'm (Fin.rev k)) sl
          unfold markSeq at hm0
          exact if_congr (decide_eq_decide.1 hm0) rfl rfl
        · rw [if_neg hi, if_neg hi]
      rw [hpath, hKeq]
      refine Finset.sum_congr (by rw [hYeq]) fun U _ => ?_
      rw [hpin U]
    · have hnlcm : ¬ isLiveCM P (chosenSeq w) (markSeq w) := by
        rintro ⟨w', hw'c, hw'm, hw'live⟩
        have hreq := run_eq_of_chosen_mark P hw'c hw'm
        unfold DirectedProblem.live at hw hw'live
        rw [hreq] at hw'live; exact hw hw'live
      rw [if_neg hw]; simp only [i6mGLhs, dif_neg hnlcm]
  have hG_rhs_eq : ∀ (w : Word d t) (ρ : Fin t → Fin m),
      (if P.live w then
        2 * Real.exp K_exc *
          ((P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' + Real.exp (cZ * Zmin (chosenSeq w)))
      else 0) = i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc (chosenSeq w) ρ (markSeq w) := by
    intro w ρ
    by_cases hw : P.live w
    · have hlcm : isLiveCM P (chosenSeq w) (markSeq w) := ⟨w, rfl, rfl, hw⟩
      rw [if_pos hw]; simp only [i6mGRhs, dif_pos hlcm]
      set w' := Classical.choose hlcm
      obtain ⟨hw'c, hw'm, hw'live⟩ := Classical.choose_spec hlcm
      rw [dampU_congr_live P Dp rb bexp_h hw'c hw'live hw,
        Aw_congr_of_chosen_mark P hd hw'c hw'm hw'live]
    · have hnlcm : ¬ isLiveCM P (chosenSeq w) (markSeq w) := by
        rintro ⟨w', hw'c, hw'm, hw'live⟩
        have hreq := run_eq_of_chosen_mark P hw'c hw'm
        unfold DirectedProblem.live at hw hw'live
        rw [hreq] at hw'live; exact hw hw'live
      rw [if_neg hw]; simp only [i6mGRhs, dif_neg hnlcm]
  have haug_le :
      augLiveAt P Qd t (fun w ρ =>
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
            Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))) ≤
      augLiveAt P Qd t (fun w _ =>
        2 * Real.exp K_exc *
          ((P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' + Real.exp (cZ * Zmin (chosenSeq w)))) := by
    have h1 : augLiveAt P Qd t (fun w ρ =>
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
            Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U))) =
        ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          i6mGLhs P Qd Dp rb bexp Ysel s c (chosenSeq w) ρ (markSeq w) := by
      unfold augLiveAt
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : P.live w
      · rw [if_pos hw]; congr 1
        exact Finset.sum_congr rfl fun ρ _ => by rw [← hG_lhs_eq w ρ, if_pos hw]
      · rw [if_neg hw]; symm
        have hsum0 : ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            i6mGLhs P Qd Dp rb bexp Ysel s c (chosenSeq w) ρ (markSeq w) = 0 :=
          Finset.sum_eq_zero fun ρ _ => by rw [← hG_lhs_eq w ρ, if_neg hw, mul_zero]
        rw [hsum0, mul_zero]
    have h2 : augLiveAt P Qd t (fun w _ =>
        2 * Real.exp K_exc *
          ((P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' + Real.exp (cZ * Zmin (chosenSeq w)))) =
        ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc (chosenSeq w) ρ (markSeq w) := by
      unfold augLiveAt
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : P.live w
      · rw [if_pos hw]; congr 1
        exact Finset.sum_congr rfl fun ρ _ => by rw [← hG_rhs_eq w ρ, if_pos hw]
      · rw [if_neg hw]; symm
        have hsum0 : ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc (chosenSeq w) ρ (markSeq w) = 0 :=
          Finset.sum_eq_zero fun ρ _ => by rw [← hG_rhs_eq w ρ, if_neg hw, mul_zero]
        rw [hsum0, mul_zero]
    rw [h1, h2, H_gen t (i6mGLhs P Qd Dp rb bexp Ysel s c),
      H_gen t (i6mGRhs hd P Dp rb bexp_h Zmin h' cZ K_exc)]
    exact hgen_le
  have hdrop_ρ :
      augLiveAt P Qd t (fun w _ =>
        2 * Real.exp K_exc *
          ((P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' + Real.exp (cZ * Zmin (chosenSeq w)))) =
      2 * Real.exp K_exc *
        ((∑ w : Word d t, if P.live w then mass d t * (P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' else 0) +
         (∑ w : Word d t, if P.live w then mass d t * Real.exp (cZ * Zmin (chosenSeq w)) else 0)) := by
    unfold augLiveAt
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P.live w
    · rw [if_pos hw, if_pos hw, if_pos hw, ← Finset.sum_mul, postW_sum Qd hd w, one_mul]
      ring
    · rw [if_neg hw, if_neg hw, if_neg hw]; ring
  have hmass_nn : ∀ w : Word d t, 0 ≤ mass d t := fun _ => by unfold mass; positivity
  have hsum1 :
      (∑ w : Word d t, if P.live w then mass d t * (P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' else 0) ≤
        1 + C_h' := by
    have hpt : ∀ w : Word d t,
        (if P.live w then mass d t * (P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w) ^ h' else 0) ≤
          mass d t + mass d t * liveMax P.liveP (fun u w =>
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀) t w := by
      intro w
      by_cases hw : P.live w
      · rw [if_pos hw]
        set x := P.dampU Dp rb bexp_h t w * (P.toTree hd).Aw t w
        have hx : 0 ≤ x := mul_nonneg (dampU_nonneg P Dp (fun v => (hDp v).2) rb bexp_h t w)
          ((P.toTree hd).sdl_Aw_nonneg hd t w hw)
        have hxh' : x ^ h' ≤ 1 + x ^ p₀ := by
          rcases le_or_gt x 1 with h1 | h1
          · have : x ^ h' ≤ 1 := by
              calc x ^ h' ≤ (1 : ℝ) ^ h' := Real.rpow_le_rpow hx h1 hh'_pos.le
                _ = 1 := Real.one_rpow _
            linarith [Real.rpow_nonneg hx p₀]
          · have : x ^ h' ≤ x ^ p₀ := Real.rpow_le_rpow_of_exponent_le h1.le hh'p₀.le
            linarith
        have hAvee : 0 ≤ (P.dampU Dp rb bexp_h t w * (P.toTree hd).Avee t w) ^ p₀ :=
          Real.rpow_nonneg (mul_nonneg (dampU_nonneg P Dp (fun v => (hDp v).2) rb bexp_h t w)
            ((P.toTree hd).sdl_Avee_nonneg hd t w)) p₀
        have hle_max : x ^ p₀ ≤ liveMax P.liveP (fun u w =>
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀) t w :=
          (le_add_of_nonneg_right hAvee).trans
            (le_liveMax P.liveP (fun u w =>
              (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
              (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀) t w hw)
        have hmul := mul_le_mul_of_nonneg_left (hxh'.trans (add_le_add le_rfl hle_max)) (hmass_nn w)
        linarith
      · rw [if_neg hw]
        exact add_nonneg (hmass_nn w) (mul_nonneg (hmass_nn w) (liveMaxFrom_nonneg P.liveP 0 _ t w))
    have hsum_mass : ∑ _w : Word d t, mass d t = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mass]
      have hc : Fintype.card (Word d t) = (d.factorial * d) ^ t := by
        simp [Word, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
      rw [hc]
      have hpos : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
        have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
        exact_mod_cast this.ne'
      push_cast
      rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hpos), one_pow]
    calc _ ≤ ∑ w : Word d t, (mass d t + mass d t * liveMax P.liveP (fun u w =>
              (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
              (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀) t w) :=
            Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ _w : Word d t, mass d t) + nomE (liveMax P.liveP (fun u w =>
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Aw u w) ^ p₀ +
            (P.dampU Dp rb bexp_h u w * (P.toTree hd).Avee u w) ^ p₀)) t := by
            rw [Finset.sum_add_distrib]; rfl
      _ ≤ 1 + C_h' := by rw [hsum_mass]; linarith
  have hsum2 :
      (∑ w : Word d t, if P.live w then mass d t * Real.exp (cZ * Zmin (chosenSeq w)) else 0) ≤
        (2 * (n : ℝ) + 2) ^ C₁_sc := by
    calc _ ≤ ∑ w : Word d t, mass d t * Real.exp (cZ * Z_raw w) := Finset.sum_le_sum fun w _ => by
            by_cases hw : P.live w
            · rw [if_pos hw]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hZmin_le w) hcZ.le)) (hmass_nn w)
            · rw [if_neg hw]; exact mul_nonneg (hmass_nn w) (Real.exp_pos _).le
      _ ≤ (2 * (n : ℝ) + 2) ^ C₁_sc := hZ_exp
  set M_const : ℝ := 2 * Real.exp K_exc * (2 + max 0 C_h')
  set k_const : ℕ := Nat.ceil M_const
  have h2n2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpow_ge1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ max 0 C₁_sc :=
    Real.one_le_rpow (by linarith) (le_max_left _ _)
  have hpow_C₁ : (2 * (n : ℝ) + 2) ^ C₁_sc ≤ (2 * (n : ℝ) + 2) ^ max 0 C₁_sc :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hM_le : M_const ≤ (2 * (n : ℝ) + 2) ^ (k_const : ℝ) := by
    have h1 : M_const ≤ (k_const : ℝ) := Nat.le_ceil M_const
    have h2 : (k_const : ℝ) ≤ (2 : ℝ) ^ k_const := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k_const)).le
    have h3 : (2 : ℝ) ^ k_const ≤ (2 * (n : ℝ) + 2) ^ (k_const : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) h2n2 k_const
    exact h1.trans (h2.trans h3)
  calc augLiveAt P Qd t (fun w ρ =>
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
            Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ 1 1) U)))
      ≤ 2 * Real.exp K_exc * ((1 + C_h') + (2 * (n : ℝ) + 2) ^ C₁_sc) := by
        refine haug_le.trans ?_
        rw [hdrop_ρ]
        exact mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
    _ ≤ M_const * (2 * (n : ℝ) + 2) ^ max 0 C₁_sc := by
        dsimp only [M_const]
        have hCh : C_h' ≤ max 0 C_h' := le_max_right _ _
        have hinner : (1 + C_h') + (2 * (n : ℝ) + 2) ^ C₁_sc ≤
            (2 + max 0 C_h') * (2 * (n : ℝ) + 2) ^ max 0 C₁_sc := by
          have h1 : 1 + C_h' ≤ (1 + max 0 C_h') * (2 * (n : ℝ) + 2) ^ max 0 C₁_sc := by
            have hnn : 0 ≤ 1 + max 0 C_h' := by linarith [le_max_left (0 : ℝ) C_h']
            nlinarith
          nlinarith
        have := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * Real.exp K_exc by positivity)
        linarith
    _ ≤ (2 * (n : ℝ) + 2) ^ (k_const : ℝ) * (2 * (n : ℝ) + 2) ^ max 0 C₁_sc :=
        mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (by linarith) _)
    _ = (2 * (n : ℝ) + 2) ^ (max 0 C₁_sc + (k_const : ℝ)) := by
        rw [mul_comm, ← Real.rpow_add (by linarith)]

private theorem i6m_pick_params {p₀ c_sc C_sc cZ τ : ℝ}
    (hp₀ : 2 < p₀) (hc_sc : 0 < c_sc) (hcZ : 0 < cZ) (hτ : 0 < τ) :
    ∃ s h' α C_tail c : ℝ,
      2 < s ∧ 1 < s ∧ s < h' ∧ h' < p₀ ∧ 0 < h' ∧ α = (h' - s) / (h' - 1) ∧
      1 ≤ C_tail ∧ C_sc ≤ c_sc * C_tail / 2 ∧
      0 < c ∧ c * (h' / (h' - s)) ≤ c_sc / 2 ∧
      c * C_tail ≤ α * (h' - 1) * τ ^ 2 / (2 * h') ∧
      c * C_tail * (h' / (h' - s)) ≤ cZ := by
  let s : ℝ := 2 + (p₀ - 2) / 4
  let h' : ℝ := 2 + (p₀ - 2) / 2
  have hs2 : 2 < s := by dsimp only [s]; linarith
  have hsh' : s < h' := by dsimp only [s, h']; linarith
  have hh'p₀ : h' < p₀ := by dsimp only [h']; linarith
  have hs1 : 1 < s := by linarith
  have hh'_pos : 0 < h' := by linarith
  have hh'1 : 0 < h' - 1 := by linarith
  have hhs : 0 < h' - s := by linarith
  let α : ℝ := (h' - s) / (h' - 1)
  have hα0 : 0 < α := div_pos hhs hh'1
  let C_tail : ℝ := max 1 (2 * C_sc / c_sc)
  have hC_tail1 : 1 ≤ C_tail := le_max_left _ _
  have hC_tail : C_sc ≤ c_sc * C_tail / 2 := by
    have h1 : 2 * C_sc / c_sc ≤ C_tail := le_max_right _ _
    have h2 : 2 * C_sc ≤ C_tail * c_sc := (div_le_iff₀ hc_sc).1 h1
    linarith
  let c : ℝ := min (c_sc * (h' - s) / (2 * h'))
    (min (α * (h' - 1) * τ ^ 2 / (2 * h' * C_tail)) (cZ * (h' - s) / (h' * C_tail)))
  have hc_pos : 0 < c := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact div_pos (by positivity) (by positivity)
    · exact div_pos (by positivity) (by positivity)
  have hc1 : c * (h' / (h' - s)) ≤ c_sc / 2 := by
    have h1 : c ≤ c_sc * (h' - s) / (2 * h') := min_le_left _ _
    calc c * (h' / (h' - s)) ≤ (c_sc * (h' - s) / (2 * h')) * (h' / (h' - s)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c_sc / 2 := by field_simp
  have hc2 : c * C_tail ≤ α * (h' - 1) * τ ^ 2 / (2 * h') := by
    have h1 : c ≤ α * (h' - 1) * τ ^ 2 / (2 * h' * C_tail) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc c * C_tail ≤ (α * (h' - 1) * τ ^ 2 / (2 * h' * C_tail)) * C_tail :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = α * (h' - 1) * τ ^ 2 / (2 * h') := by field_simp
  have hc3 : c * C_tail * (h' / (h' - s)) ≤ cZ := by
    have h1 : c ≤ cZ * (h' - s) / (h' * C_tail) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc c * C_tail * (h' / (h' - s))
        ≤ (cZ * (h' - s) / (h' * C_tail)) * C_tail * (h' / (h' - s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) (by positivity)
      _ = cZ := by field_simp
  exact ⟨s, h', α, C_tail, c, hs2, hs1, hsh', hh'p₀, hh'_pos, rfl, hC_tail1, hC_tail,
    hc_pos, hc1, hc2, hc3⟩

private theorem exists_Zmin {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) {c_sc C_sc : ℝ} (Z_raw : Word d t → ℝ)
    (hZ_ge1 : ∀ w : Word d t, 1 ≤ Z_raw w)
    (hB9_raw : ∀ (w : Word d t) (k : ℕ) (hk : k ≤ t), P.bareLiveP k (SCGreen.wpre w k hk) →
      ∀ ub : V → ℝ, ub ∈ SCScores.cube (SCForest.exX P (SCClkRows.preP P w k hk)) →
        SCScores.bernExp (SCForest.exX P (SCClkRows.preP P w k hk)) ub
            (fun U => Real.exp (c_sc * SCScores.hcZsq P (SCClkRows.preP P w k hk) (SCScores.indL U))) ≤
          Real.exp (C_sc * (Z_raw w + SCScores.hcZsq P (SCClkRows.preP P w k hk) ub))) :
    ∃ Zmin : (Fin t → Fin d) → ℝ,
      (∀ w : Word d t, Zmin (chosenSeq w) ≤ Z_raw w) ∧
      (∀ c0 : Fin t → Fin d, 1 ≤ Zmin c0) ∧
      (∀ (c0 : Fin t → Fin d) (w : Word d t), chosenSeq w = c0 →
        P.bareLiveP t w → ∀ ub ∈ SCScores.cube (SCForest.exX P (SCGreen.barePath P w)),
        SCScores.bernExp (SCForest.exX P (SCGreen.barePath P w)) ub
            (fun W => Real.exp (c_sc * SCScores.hcZsq P (SCGreen.barePath P w) (SCScores.indL W))) ≤
          Real.exp (C_sc * (Zmin c0 + SCScores.hcZsq P (SCGreen.barePath P w) ub))) := by
  have hex_min : ∀ c0 : Fin t → Fin d,
      ∃ w₀ : Word d t, chosenSeq w₀ = c0 ∧ ∀ w : Word d t, chosenSeq w = c0 → Z_raw w₀ ≤ Z_raw w := by
    intro c0
    let : DecidablePred (fun w : Word d t => chosenSeq w = c0) := Classical.decPred _
    let S : Finset (Word d t) := Finset.univ.filter (fun w : Word d t => chosenSeq w = c0)
    have hS : ∀ w : Word d t, w ∈ S ↔ chosenSeq w = c0 := fun w => by simp [S]
    have hne : S.Nonempty := by
      obtain ⟨w, hw⟩ := wordOfChosen_exists hd c0
      exact ⟨w, (hS w).2 hw⟩
    obtain ⟨w₀, hw₀, hmin⟩ := S.exists_min_image Z_raw hne
    exact ⟨w₀, (hS w₀).1 hw₀, fun w hw => hmin w ((hS w).2 hw)⟩
  choose wmin hwmin_c hwmin_le using hex_min
  refine ⟨fun c0 => Z_raw (wmin c0),
    fun w => hwmin_le (chosenSeq w) w rfl,
    fun c0 => hZ_ge1 (wmin c0),
    fun c0 w hwc hbl ub hub => ?_⟩
  have hcc : chosenSeq (wmin c0) = chosenSeq w := (hwmin_c c0).trans hwc.symm
  have hpath : SCGreen.barePath P (wmin c0) = SCGreen.barePath P w := barePath_congr P hcc
  have hbl' : P.bareLiveP t (SCGreen.wpre (wmin c0) t le_rfl) := by
    rw [wpre_self]; unfold DirectedProblem.bareLiveP at hbl ⊢
    rwa [bareRun_congr P hcc]
  have hpre : SCClkRows.preP P (wmin c0) t le_rfl = SCGreen.barePath P w := by
    unfold SCClkRows.preP; rw [wpre_self, hpath]
  have hB9' := hB9_raw (wmin c0) t le_rfl hbl' ub (by rwa [hpre])
  rwa [hpre] at hB9'

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[I6M]** (`interpolation.md:116–125`, R-14, G5 S1): `(I6)` at the hard-label marks. -/
theorem i6_marks_proof {m : ℕ} (Qd : Quadrature d m) (H_scores : SCScores.ScoresStmt d)
    (H_hypm : HYPM d hd) (H_exc : ExcStmt d) (H_gen : GenStmt d Qd)
    (H_score : SCScores.LabScoreStmt d) : I6MStmt d Qd := by
  obtain ⟨τ, hτ, hτ_node⟩ := quad_margin Qd
  obtain ⟨c_sc, C_sc, cZ, C₁_sc, hc_sc, hC_sc, hcZ, hScores⟩ := H_scores
  obtain ⟨r_h, Nf, tab, Cb, p₀, C_h, -, -, hp₀, -, -, hDamp⟩ := H_hypm
  obtain ⟨CE, hCE, hExc⟩ := H_exc
  obtain ⟨CS, hCS, hLabScore⟩ := H_score
  obtain ⟨s, h', α, C_tail, c, hs2, hs1, hsh', hh'p₀, hh'_pos, hα, hC_tail1, hC_tail,
    hc_pos, hc1, hc2, hc3⟩ := i6m_pick_params hp₀ hc_sc hcZ hτ
  have hs_pos : 0 < s := by linarith only [hs2]
  refine ⟨s, c, hs2, hc_pos, fun CY hCY => ?_⟩
  refine ⟨max Nf 1, fun rb hrb => ?_⟩
  have hrb_Nf : Nf ≤ rb := le_trans (le_max_left _ _) hrb
  have hrb_1 : 1 ≤ rb := le_trans (le_max_right _ _) hrb
  obtain ⟨bexp_h, hbexp_h⟩ := hDamp rb hrb_Nf
  obtain ⟨a_h, C_h', ha_h, hDM⟩ := hbexp_h bexp_h le_rfl
  obtain ⟨K_exc, hK_exc_def⟩ : ∃ K_exc : ℝ, K_exc =
      (Real.log 2 + c * C_tail * CS ^ 2 + s * CE) *
        (1 + (((2 * d + 1) * ((d + 1) ^ 2 + d + 2) : ℕ) : ℝ) + CY) := ⟨_, rfl⟩
  let Δb : ℕ := Nat.ceil (2 * K_exc / s)
  have hΔb : K_exc ≤ s * (Δb : ℝ) / 2 := by
    have hceil : 2 * K_exc / s ≤ (Δb : ℝ) := Nat.le_ceil _
    have h2 : 2 * K_exc ≤ (Δb : ℝ) * s := (div_le_iff₀ hs_pos).1 hceil
    linarith only [h2]
  refine ⟨bexp_h + Δb, fun bexp hbexp => ?_⟩
  let b₂ : ℕ := bexp - bexp_h
  have hbexp_eq : bexp = bexp_h + b₂ := by omega
  have hb₂ : K_exc ≤ s * (b₂ : ℝ) / 2 :=
    hΔb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show Δb ≤ b₂ by omega)) hs_pos.le)
      (by norm_num))
  refine ⟨max 0 C₁_sc + (Nat.ceil (2 * Real.exp K_exc * (2 + max 0 C_h')) : ℝ),
    fun V _ _ P Dp n hn hD t Ysel hYsel => ?_⟩
  have hDp : ∀ v : V, 0 ≤ Dp v ∧ Dp v ≤ 1 := fun v => by
    have hv := hD v
    have hcyc : 0 ≤ cycleSum P.GS d v := bdc_cycleSum_nonneg P.GS d v
    exact ⟨hcyc.trans hv.1, hv.2.trans (min_le_left _ _)⟩
  obtain ⟨Z_raw, ⟨hZ_ge1, hZ_exp⟩, hB9_raw⟩ := hScores V P n hn t
  obtain ⟨Zmin, hZmin_le, hZmin_ge1, hZmin_B9⟩ := exists_Zmin hd P Z_raw hZ_ge1 hB9_raw
  have hgen_le := i6m_gen_bound hd P Qd H_gen Dp hDp hrb_1 hbexp_eq Ysel hYsel Zmin hZmin_ge1
    hs1 hsh' hα hc_pos hc_sc hC_sc hC_tail1 hC_tail hc1 hc2 hc3 hτ hτ_node hCE hCS hK_exc_def hb₂
    (fun w hw Y' hY' => (hExc V P Dp rb bexp_h hDp t w hw Y' hY').2) (hLabScore V P) hZmin_B9
  exact i6m_finish hd P Qd H_gen Dp hDp Ysel hYsel Z_raw Zmin hZmin_le hh'_pos hh'p₀ hcZ
    hgen_le ((hDM V P n Dp hn hD).1 t) hZ_exp

end N
end SCInterp
end CritFPTAS
