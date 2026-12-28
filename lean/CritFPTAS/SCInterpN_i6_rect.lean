import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `i6_rect`: proof (`proof/interpolation.md:104–114`)

Proves `CritFPTAS.SCInterp.N.i6_rect_proof` with the verbatim frozen type of `SCInterpNodes.lean:86`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp

namespace I6R

open Finset AH

/-! ## §1. Damping additivity, `Hlab` scaling, `Kext` and `labF` positivity -/

section basic

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `dampStep` is multiplicative in the damping exponent (`ScaleLocal.lean:1642`). -/
lemma dampStep_add (Dp : V → ℝ) (rb a b s : ℕ) (u : Word d s) (ℓ : Letter d) :
    P.dampStep Dp rb (a + b) s u ℓ =
      P.dampStep Dp rb a s u ℓ * P.dampStep Dp rb b s u ℓ := by
  unfold DirectedProblem.dampStep
  cases P.run u with
  | none => simp
  | some st =>
    simp only [pow_add]
    split_ifs <;> ring

/-- `dampU` is multiplicative in the damping exponent (`ScaleLocal.lean:1649`). -/
lemma dampU_add (Dp : V → ℝ) (rb a b : ℕ) : ∀ (t : ℕ) (w : Word d t),
    P.dampU Dp rb (a + b) t w = P.dampU Dp rb a t w * P.dampU Dp rb b t w
  | 0, _ => by simp [DirectedProblem.dampU, Dw]
  | t + 1, w => by
    have ih := dampU_add Dp rb a b t (Fin.tail w)
    simp only [DirectedProblem.dampU, Dw] at ih ⊢
    rw [ih, dampStep_add]
    ring

/-- Splitting the damping exponent out of `Hlab` (`SCInterpDefs.lean:88`). -/
lemma Hlab_bexp_add (Dp : V → ℝ) (rb a b : ℕ) {t : ℕ} (w : Word d t) (lab : Fin t → Fin d → ℂ) :
    Hlab P Dp rb (a + b) w lab =
      ((P.dampU Dp rb b t w : ℝ) : ℂ) * Hlab P Dp rb a w lab := by
  unfold Hlab
  split_ifs
  · rw [dampU_add]
    push_cast
    ring
  · simp

/-- Norm-power form of `Hlab_bexp_add` (`SCInterpDefs.lean:88`). -/
lemma norm_Hlab_bexp_add_rpow {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb a b : ℕ)
    {t : ℕ} (w : Word d t) (lab : Fin t → Fin d → ℂ) (h : ℝ) :
    ‖Hlab P Dp rb (a + b) w lab‖ ^ h =
      P.dampU Dp rb b t w ^ h * ‖Hlab P Dp rb a w lab‖ ^ h := by
  have hU0 : 0 ≤ P.dampU Dp rb b t w :=
    (dampU_antitone P (fun v => ⟨(hDp v).1, by linarith [(hDp v).2]⟩) le_rfl le_rfl t w).1
  rw [Hlab_bexp_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU0,
    Real.mul_rpow hU0 (norm_nonneg _)]

end basic

section pos

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `Kext` is nonnegative (`SCInterpDefs.lean:183`). -/
lemma Kext_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) {t : ℕ} (w : Word d t) :
    0 ≤ Kext P Dp rb bexp w := by
  unfold Kext
  have hU0 : 0 ≤ P.dampU Dp rb bexp t w :=
    (dampU_antitone P (fun v => ⟨(hDp v).1, by linarith [(hDp v).2]⟩) le_rfl le_rfl t w).1
  have hq : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
  have hZ1 : 0 ≤ Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) :=
    (Z_pos (lamc_pos hd).le _).le
  have hZ2 : 0 ≤ Z P.G (lamc d) P.S := (Z_pos (lamc_pos hd).le _).le
  exact mul_nonneg (mul_nonneg hU0 hq) (div_nonneg hZ1 hZ2)

/-- `qd d < 1` for `2 ≤ d` (`Basic.lean:28`). -/
lemma qd_lt_one (hd : 2 ≤ d) : qd d < 1 := by
  unfold qd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [div_lt_one hd0]
  linarith

/-- Each label factor `1 + u X_i(J)` is nonnegative on `[0,1]` and `≥ 1` when `i ∉ J` (`SCScoresDefs.lean:162`). -/
lemma factor_bounds (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (J : Finset V) (i : V) :
    0 ≤ 1 + a * Xsp (d := d) J (some i) ∧
      (i ∉ J → 1 ≤ 1 + a * Xsp (d := d) J (some i)) := by
  unfold Xsp spinO spinV
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte]
    have e : (1 - (1 : ℝ)) / qd d - 1 = -1 := by ring
    rw [e]
    exact ⟨by linarith, fun h => False.elim (h trivial)⟩
  · simp only [hi, ↓reduceIte]
    have hge : 1 ≤ (1 - (0 : ℝ)) / qd d := by
      rw [sub_zero, one_le_div hq0]
      exact hq1.le
    have hmul : 0 ≤ a * ((1 - (0 : ℝ)) / qd d - 1) := mul_nonneg ha0 (by linarith)
    exact ⟨by linarith, fun _ => by linarith⟩

/-- `SCScores.labF P l u > 0` on the real cube (`SCScoresDefs.lean:162`). -/
lemma labF_pos (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) : 0 < SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hZw : 0 < SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) :=
    SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _
  refine div_pos ?_ hZw
  have hterm_nn : ∀ J ∈ indepSets P.GS (SCClkRows.extV P l),
      0 ≤ (∏ _v ∈ J, lamc d) * ∏ i ∈ SCForest.exX P l, (1 + u i * Xsp (d := d) J (some i)) := by
    intro J _
    refine mul_nonneg (prod_nonneg fun _ _ => (lamc_pos hd).le) (prod_nonneg fun i hi => ?_)
    exact (factor_bounds hd (hu i hi).1 (hu i hi).2 J i).1
  have hempty : (1 : ℝ) ≤ (∏ _v ∈ (∅ : Finset V), lamc d) *
      ∏ i ∈ SCForest.exX P l, (1 + u i * Xsp (d := d) (∅ : Finset V) (some i)) := by
    rw [prod_empty, one_mul]
    have hone : ∀ s : Finset V, (∀ i ∈ s, (1 : ℝ) ≤ 1 + u i * Xsp (d := d) (∅ : Finset V) (some i)) →
        (1 : ℝ) ≤ ∏ i ∈ s, (1 + u i * Xsp (d := d) (∅ : Finset V) (some i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [prod_insert ha]
        have ha1 := hs a (mem_insert_self a s)
        have hs1 := ih fun i hi => hs i (mem_insert_of_mem hi)
        nlinarith
    exact hone _ fun i hi => (factor_bounds hd (hu i hi).1 (hu i hi).2 ∅ i).2 (notMem_empty i)
  exact lt_of_lt_of_le one_pos (hempty.trans (single_le_sum hterm_nn
    (SCClock.empty_mem_indepSets (G := P.GS) (SCClkRows.extV P l))))

end pos

/-- Difference of `maEval` at `1` and `0` in coordinate `i` equals `maDer {i}` (`SCScoresDefs.lean:62`). -/
lemma maEval_update_sub {ι : Type*} [DecidableEq ι] (X : Finset ι) (c : Finset ι → ℝ)
    (u : ι → ℝ) (i : ι) :
    SCScores.maEval X c (Function.update u i 1) - SCScores.maEval X c (Function.update u i 0) =
      SCScores.maDer X c {i} u := by
  unfold SCScores.maEval SCScores.maDer
  rw [← sum_filter_add_sum_filter_not X.powerset (fun D => i ∉ D),
    ← sum_filter_add_sum_filter_not X.powerset (fun D => i ∉ D)]
  have hnot : ∀ s : ℝ, ∑ D ∈ X.powerset.filter (fun D => i ∉ D),
      c D * ∏ j ∈ D, Function.update u i s j =
      ∑ D ∈ X.powerset.filter (fun D => i ∉ D), c D * ∏ j ∈ D, u j := fun s =>
    sum_congr rfl fun D hD => by
      congr 1
      refine prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => (mem_filter.1 hD).2 (h ▸ hj)
      rw [Function.update_of_ne hji]
  rw [hnot 1, hnot 0]
  have hfilt : X.powerset.filter (fun D => ¬ i ∉ D) =
      X.powerset.filter (fun D => ({i} : Finset ι) ⊆ D) := by
    ext D
    simp only [mem_filter, mem_powerset, not_not, singleton_subset_iff]
  rw [hfilt]
  have hzero : ∑ D ∈ X.powerset.filter (fun D => ({i} : Finset ι) ⊆ D),
      c D * ∏ j ∈ D, Function.update u i 0 j = 0 := by
    refine sum_eq_zero fun D hD => ?_
    have hiD : i ∈ D := singleton_subset_iff.1 (mem_filter.1 hD).2
    rw [← mul_prod_erase D _ hiD, Function.update_self, zero_mul, mul_zero]
  have hone : ∑ D ∈ X.powerset.filter (fun D => ({i} : Finset ι) ⊆ D),
      c D * ∏ j ∈ D, Function.update u i 1 j =
      ∑ D ∈ X.powerset.filter (fun D => ({i} : Finset ι) ⊆ D), c D * ∏ j ∈ D \ {i}, u j := by
    refine sum_congr rfl fun D hD => ?_
    have hiD : i ∈ D := singleton_subset_iff.1 (mem_filter.1 hD).2
    rw [← mul_prod_erase D _ hiD, Function.update_self, one_mul, Finset.sdiff_singleton_eq_erase]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hzero, hone]
  ring

/-! ## §2. Real slot labels and margin inside `(0,1)` -/

section labels

variable {d m : ℕ}

/-- Real slot label `p₀ + x D + y E` (`SCInterpDefs.lean:80`). -/
def slotLabR (Qd : Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (x y : ℝ)
    (k : Fin t) (s : Fin d) : ℝ :=
  p0 d + x * dirDs Qd ρ k + y * dirEs Qd w ρ k s

/-- Complex cast of `slotLabR` is `slotLab` (`SCInterpDefs.lean:80`). -/
lemma slotLabR_coe (Qd : Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (x y : ℝ)
    (k : Fin t) (s : Fin d) :
    ((slotLabR Qd w ρ x y k s : ℝ) : ℂ) = slotLab Qd w ρ (x : ℂ) (y : ℂ) k s := by
  unfold slotLabR slotLab
  push_cast
  rfl

/-- Positive interior margin for `p₀` and all quadrature nodes (`AHHidden.lean:221`). -/
lemma exists_label_margin (hd : 2 ≤ d) (Qd : Quadrature d m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ p0 d ∧ p0 d ≤ 1 - δ ∧
      ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := Qd.exact 0 (Nat.zero_le _)
    rw [hempty, sum_empty] at h0
    norm_num at h0
  set δQ : ℝ := Finset.univ.inf' hne (fun l : Fin m => min (Qd.node l) (1 - Qd.node l))
  have hδQ : 0 < δQ := by
    rw [Finset.lt_inf'_iff]
    intro l _
    have hl := Qd.node_mem l
    exact lt_min hl.1 (by linarith)
  have hp0 : 0 < p0 d := p0_pos d
  have hp1 : p0 d < 1 := p0_lt_one (by omega)
  refine ⟨min (min (p0 d) (1 - p0 d)) δQ, lt_min (lt_min hp0 (by linarith)) hδQ,
    (min_le_left _ _).trans (min_le_left _ _), ?_, fun l => ?_⟩
  · have : min (min (p0 d) (1 - p0 d)) δQ ≤ 1 - p0 d := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · have hle : min (min (p0 d) (1 - p0 d)) δQ ≤ min (Qd.node l) (1 - Qd.node l) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (mem_univ l))
    exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩

/-- On the soft rectangle with small sign shift, `slotLabR` and its shifts stay in `[0,1]` (`interpolation.md:89`). -/
lemma slotLabR_mem_Icc (Qd : Quadrature d m) {δ c₀ τ x y : ℝ}
    (hδ0 : 0 < δ) (hp0 : δ ≤ p0 d) (hp1 : p0 d ≤ 1 - δ)
    (hnode : ∀ l : Fin m, δ ≤ Qd.node l ∧ Qd.node l ≤ 1 - δ)
    (hc₀ : c₀ ≤ δ / 8) (hτ0 : 0 ≤ τ) (hτ : τ ≤ δ / 4)
    (hx0 : -c₀ ≤ x) (hx1 : x ≤ 1 + c₀) (hy : |y| ≤ c₀)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (k : Fin t) (s : Fin d) (b : Bool) :
    (0 ≤ slotLabR Qd w ρ x y k s ∧ slotLabR Qd w ρ x y k s ≤ 1) ∧
      (0 ≤ slotLabR Qd w ρ x y k s + τ * SCProb.sgn b ∧
        slotLabR Qd w ρ x y k s + τ * SCProb.sgn b ≤ 1) := by
  set x' : ℝ := max 0 (min 1 x)
  have hx'0 : 0 ≤ x' := le_max_left _ _
  have hx'1 : x' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hxx' : |x - x'| ≤ c₀ := by
    rw [abs_le]
    rcases le_total x 0 with h0 | h0
    · have : x' = 0 := max_eq_left (min_le_of_right_le h0)
      rw [this]; constructor <;> linarith
    · rcases le_total x 1 with h1 | h1
      · have : x' = x := by simp only [x', min_eq_right h1, max_eq_right h0]
        rw [this]; constructor <;> linarith [abs_nonneg y]
      · have : x' = 1 := by simp only [x', min_eq_left h1, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
        rw [this]; constructor <;> linarith
  set r : ℝ := Qd.node (ρ (Fin.rev k))
  have hr0 : δ ≤ r := (hnode _).1
  have hr1 : r ≤ 1 - δ := (hnode _).2
  set M : ℝ := markOf (letterAt w k) s
  have hM0 : 0 ≤ M := by unfold M markOf; split_ifs <;> norm_num
  have hM1 : M ≤ 1 := by unfold M markOf; split_ifs <;> norm_num
  have hconv0 : δ ≤ (1 - x') * p0 d + x' * r := by nlinarith
  have hconv1 : (1 - x') * p0 d + x' * r ≤ 1 - δ := by nlinarith
  have hD : |r - p0 d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hE : |M - r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdiff : |slotLabR Qd w ρ x y k s - ((1 - x') * p0 d + x' * r)| ≤ 2 * c₀ := by
    have heq : slotLabR Qd w ρ x y k s - ((1 - x') * p0 d + x' * r) =
        (x - x') * (r - p0 d) + y * (M - r) := by
      unfold slotLabR dirDs dirEs; simp only [r, M]; ring
    rw [heq]
    calc |(x - x') * (r - p0 d) + y * (M - r)|
        ≤ |(x - x') * (r - p0 d)| + |y * (M - r)| := abs_add_le _ _
      _ = |x - x'| * |r - p0 d| + |y| * |M - r| := by rw [abs_mul, abs_mul]
      _ ≤ c₀ * 1 + c₀ * 1 := add_le_add
          (mul_le_mul hxx' hD (abs_nonneg _) (by linarith [abs_nonneg y]))
          (mul_le_mul hy hE (abs_nonneg _) (by linarith [abs_nonneg y]))
      _ = 2 * c₀ := by ring
  rw [abs_le] at hdiff
  have hsgn : |τ * SCProb.sgn b| ≤ τ := by
    unfold SCProb.sgn
    split_ifs <;> simp [abs_of_nonneg hτ0]
  rw [abs_le] at hsgn
  constructor <;> constructor <;> linarith

end labels

/-! ## §3. Ordinary root addressing, `avgSgnT` projection, and Lemma S1 on `Y` -/

section ordaddr

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Every ordinary root is addressed by a unique chronological departure and side slot (`SCInterpDefs.lean:123`). -/
lemma exists_unique_addr {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) :
    ∃! p : Fin t × Fin d, p.2 ∈ sideSlots (letterAt w p.1) ∧ slotAt P w p.1 p.2 = some i := by
  have h1 : ∑ k : Fin t, (slotsTo P w k i).card = 1 := (mem_filter.1 hi).2.1
  have hne : ∃ k₀ : Fin t, (slotsTo P w k₀ i).card ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ k : Fin t, (slotsTo P w k i).card = 0 := sum_eq_zero fun k _ => hall k
    omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hsplit := Finset.add_sum_erase univ (fun k : Fin t => (slotsTo P w k i).card) (mem_univ k₀)
  have hk₀_eq : (slotsTo P w k₀ i).card = 1 := by omega
  have hrest : ∑ k ∈ univ.erase k₀, (slotsTo P w k i).card = 0 := by omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hk₀_eq
  have hmem₀ : s₀ ∈ slotsTo P w k₀ i := by rw [hs₀]; exact mem_singleton_self s₀
  refine ⟨(k₀, s₀), mem_filter.1 hmem₀, ?_⟩
  rintro ⟨k, s⟩ ⟨hs, hslot⟩
  have hmem : s ∈ slotsTo P w k i := mem_filter.2 ⟨hs, hslot⟩
  have hpos : 0 < (slotsTo P w k i).card := Finset.card_pos.2 ⟨s, hmem⟩
  have hkk : k = k₀ := by
    by_contra hne'
    have h0 : (slotsTo P w k i).card = 0 :=
      (Finset.sum_eq_zero_iff.1 hrest) k (mem_erase.2 ⟨hne', mem_univ k⟩)
    omega
  subst hkk
  rw [hs₀, mem_singleton] at hmem
  exact Prod.ext rfl hmem

/-- The unique addressing `(k, s)` of an ordinary root (`SCInterpDefs.lean:123`). -/
def ordAddr {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) : Fin t × Fin d :=
  Classical.choose (exists_unique_addr P w hi)

lemma ordAddr_spec {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) :
    (ordAddr P w hi).2 ∈ sideSlots (letterAt w (ordAddr P w hi).1) ∧
      slotAt P w (ordAddr P w hi).1 (ordAddr P w hi).2 = some i :=
  (Classical.choose_spec (exists_unique_addr P w hi)).1

lemma ordAddr_unique {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w)
    {k : Fin t} {s : Fin d} (hs : s ∈ sideSlots (letterAt w k)) (hslot : slotAt P w k s = some i) :
    (k, s) = ordAddr P w hi :=
  (Classical.choose_spec (exists_unique_addr P w hi)).2 (k, s) ⟨hs, hslot⟩

lemma ordAddr_inj {t : ℕ} (w : Word d t) {i j : V} (hi : i ∈ ordRoots P w) (hj : j ∈ ordRoots P w)
    (heq : ordAddr P w hi = ordAddr P w hj) : i = j := by
  have h1 := (ordAddr_spec P w hi).2
  have h2 := (ordAddr_spec P w hj).2
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

lemma slotsTo_eq_of_ordRoots {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) (k : Fin t) :
    slotsTo P w k i = if k = (ordAddr P w hi).1 then {(ordAddr P w hi).2} else ∅ := by
  ext s
  split_ifs with hk
  · subst hk
    simp only [slotsTo, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hs, hslot⟩
      exact congrArg Prod.snd (ordAddr_unique P w hi hs hslot)
    · rintro rfl
      exact ordAddr_spec P w hi
  · simp only [slotsTo, mem_filter, notMem_empty, iff_false, not_and]
    intro hs hslot
    exact hk (congrArg Prod.fst (ordAddr_unique P w hi hs hslot))

/-- On an ordinary root, `rootLabR` equals `slotLabR` at its unique slot (`SCInterpDefs.lean:151`). -/
lemma rootLabR_eq_slotLabR {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (x y : ℝ) {i : V} (hi : i ∈ ordRoots P w) :
    rootLabR P Qd w ρ x y i = slotLabR Qd w ρ x y (ordAddr P w hi).1 (ordAddr P w hi).2 := by
  unfold rootLabR slotLabR dirD dirE
  have hD : ∑ k : Fin t, ((slotsTo P w k i).card : ℝ) * dirDs Qd ρ k =
      dirDs Qd ρ (ordAddr P w hi).1 := by
    rw [Finset.sum_eq_single (ordAddr P w hi).1]
    · rw [slotsTo_eq_of_ordRoots P w hi, if_pos rfl, card_singleton, Nat.cast_one, one_mul]
    · intro k _ hk
      rw [slotsTo_eq_of_ordRoots P w hi, if_neg hk, card_empty, Nat.cast_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hE : ∑ k : Fin t, ∑ s ∈ slotsTo P w k i, dirEs Qd w ρ k s =
      dirEs Qd w ρ (ordAddr P w hi).1 (ordAddr P w hi).2 := by
    rw [Finset.sum_eq_single (ordAddr P w hi).1]
    · rw [slotsTo_eq_of_ordRoots P w hi, if_pos rfl, sum_singleton]
    · intro k _ hk
      rw [slotsTo_eq_of_ordRoots P w hi, if_neg hk, sum_empty]
    · intro h; exact absurd (mem_univ _) h
  rw [hD, hE]

end ordaddr

/-- Marginals of `avgSgnT` along an injection `Fin k ↪ Fin t × Fin d` equal `SCGen.avgSgn` (`SCInterpDefs.lean:206`). -/
lemma avgSgnT_comp_inj {d t k : ℕ} (ι : Fin k ↪ Fin t × Fin d) (φ : (Fin k → Bool) → ℝ) :
    avgSgnT (d := d) (fun ε => φ (fun j => ε (ι j).1 (ι j).2)) = SCGen.avgSgn φ := by
  classical
  set S : Finset (Fin t × Fin d) := univ.image ι
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ ι.injective, card_univ, Fintype.card_fin]
  have hk_le : k ≤ t * d := by
    calc k = S.card := hScard.symm
      _ ≤ (univ : Finset (Fin t × Fin d)).card := card_le_univ S
      _ = t * d := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let Φ : (Fin t × Fin d → Bool) ≃ (Fin k → Bool) × ({ p : Fin t × Fin d // p ∉ S } → Bool) :=
    { toFun := fun f => (fun j => f (ι j), fun q => f q.1)
      invFun := fun ab p =>
        if h : p ∈ S then ab.1 (Classical.choose (mem_image.1 h)) else ab.2 ⟨p, h⟩
      left_inv := fun f => by
        funext p
        by_cases h : p ∈ S
        · simp only [dif_pos h]
          exact congrArg f (Classical.choose_spec (mem_image.1 h)).2
        · simp only [dif_neg h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun q => ?_)
        · have hj : ι j ∈ S := mem_image_of_mem ι (mem_univ j)
          simp only [dif_pos hj]
          have heq := (Classical.choose_spec (mem_image.1 hj)).2
          exact congrArg a (ι.injective heq)
        · simp only [dif_neg q.2] }
  let eAll : (Fin t → Fin d → Bool) ≃ (Fin k → Bool) × ({ p : Fin t × Fin d // p ∉ S } → Bool) :=
    (Equiv.curry (Fin t) (Fin d) Bool).symm.trans Φ
  unfold avgSgnT SCGen.avgSgn
  dsimp only
  rw [Fintype.sum_equiv eAll
    (fun ε => ((2 : ℝ)⁻¹) ^ (t * d) * φ (fun j => ε (ι j).1 (ι j).2))
    (fun ab => ((2 : ℝ)⁻¹) ^ (t * d) * φ ab.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hcomp_card : Fintype.card { p : Fin t × Fin d // p ∉ S } = t * d - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, hScard]
  have hpow : ((Fintype.card ({ p : Fin t × Fin d // p ∉ S } → Bool) : ℕ) : ℝ) *
      ((2 : ℝ)⁻¹) ^ (t * d) = ((2 : ℝ)⁻¹) ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, hcomp_card, Nat.cast_pow, Nat.cast_ofNat]
    set r : ℕ := t * d - k
    have heq : t * d = k + r := by omega
    rw [heq, pow_add, inv_pow, inv_pow]
    have h2 : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    field_simp
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, hpow]

/-- Lemma S1 applied to `SCScores.labF` on an ordinary root selection `Y ⊆ X` (`SCGenS1.lean:221`). -/
lemma labF_s1_left {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {Y U : Finset V} (hYX : Y ⊆ SCForest.exX P l)
    (u : V → ℝ) {k : ℕ} (e : Fin k ≃ Y) {τ h : ℝ} (hh : 1 ≤ h)
    (hshift : ∀ ε : Fin k → Bool, ∀ j : Fin k,
      0 ≤ u (e j).1 + τ * SCProb.sgn (ε j) ∧ u (e j).1 + τ * SCProb.sgn (ε j) ≤ 1) :
    SCScores.labF P l (pinGlue Y u U) ^ h *
        Real.exp ((h - 1) * τ ^ 2 *
          (∑ i ∈ Y, SCScores.maZ (SCForest.exX P l) (SCScores.labCoef P l) (pinGlue Y u U) i ^ 2) / 2) ≤
      SCGen.avgSgn (fun ε =>
        SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
          u i + τ * SCProb.sgn (ε (e.symm ⟨i, hi⟩)) else 0) U) ^ h) := by
  classical
  set X : Finset V := SCForest.exX P l
  let glueV : (Fin k → ℝ) → V → ℝ := fun v =>
    pinGlue Y (fun i => if hi : i ∈ Y then v (e.symm ⟨i, hi⟩) else 0) U
  let v₀ : Fin k → ℝ := fun j => u (e j).1
  have hglue_v₀ : glueV v₀ = pinGlue Y u U := by
    funext i
    simp only [glueV, pinGlue, v₀]
    split_ifs with hi hU
    · simp
    · rfl
    · rfl
  have hglue_shift : ∀ ε : Fin k → Bool, glueV (SCGen.sgnShift v₀ τ ε) =
      pinGlue Y (fun i => if hi : i ∈ Y then
        u i + τ * SCProb.sgn (ε (e.symm ⟨i, hi⟩)) else 0) U := by
    intro ε
    funext i
    simp only [glueV, pinGlue, SCGen.sgnShift, v₀]
    split_ifs with hi hU
    · simp
    · rfl
    · rfl
  have hglue_update : ∀ (v : Fin k → ℝ) (j : Fin k) (s : ℝ),
      glueV (Function.update v j s) = Function.update (glueV v) (e j).1 s := by
    intro v j s
    funext i
    by_cases hij : i = (e j).1
    · subst hij
      simp only [Function.update_self, glueV, pinGlue, (e j).2, ↓reduceDIte, ↓reduceIte]
      simp
    · simp only [Function.update_of_ne hij, glueV, pinGlue]
      split_ifs with hiY hU
      · rw [Function.update_of_ne]
        intro heq
        apply hij
        have := congrArg (fun x => (e x).1) heq
        simpa using this
      · rfl
      · rfl
  let wJ : Finset V → ℝ := fun J =>
    if J ∈ indepSets P.GS (SCClkRows.extV P l) then
      ((∏ _v ∈ J, lamc d) / SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l)) *
        ∏ i ∈ X \ Y, (1 + (if i ∈ U then (1 : ℝ) else 0) * Xsp (d := d) J (some i))
    else 0
  let g : (Fin k → Bool) → ℝ := fun x =>
    ∑ J : Finset V, wJ J * ∏ j : Fin k, (1 + (if x j then 1 else 0) * Xsp (d := d) J (some (e j).1))
  have hml : ∀ v : Fin k → ℝ, SCScores.labF P l (glueV v) = SCGen.mlExt g v := by
    intro v
    rw [← SCGen.mlExt_eq_of_prodAffine wJ (fun _ _ => 1) (fun j J => Xsp (d := d) J (some (e j).1)) v]
    unfold SCScores.labF SCClock.hcE
    rw [Finset.sum_div]
    have hfilt : (univ : Finset (Finset V)).filter (fun J => J ∈ indepSets P.GS (SCClkRows.extV P l)) =
        indepSets P.GS (SCClkRows.extV P l) := by ext J; simp
    rw [← hfilt, Finset.sum_filter]
    refine sum_congr rfl fun J _ => ?_
    simp only [wJ]
    split_ifs with hJ
    · have hprod : ∏ i ∈ X, (1 + glueV v i * Xsp (d := d) J (some i)) =
          (∏ i ∈ X \ Y, (1 + (if i ∈ U then (1 : ℝ) else 0) * Xsp (d := d) J (some i))) *
            ∏ j : Fin k, (1 + v j * Xsp (d := d) J (some (e j).1)) := by
        rw [← Finset.prod_sdiff hYX]
        congr 1
        · refine prod_congr rfl fun i hi => ?_
          have hiY : i ∉ Y := (mem_sdiff.1 hi).2
          simp only [glueV, pinGlue, hiY, ↓reduceIte]
        · rw [← Finset.prod_coe_sort Y]
          refine (Fintype.prod_equiv e _ _ (fun j => ?_)).symm
          simp only [glueV, pinGlue, (e j).2, ↓reduceIte, ↓reduceDIte, Subtype.coe_eta,
            Equiv.symm_apply_apply]
      rw [hprod]
      ring
    · simp
  have hpos : ∀ ε : Fin k → Bool, 0 < SCGen.mlExt g (SCGen.sgnShift v₀ τ ε) := by
    intro ε
    rw [← hml]
    refine labF_pos hd P l (pinGlue_mem_cube X Y _ U fun i hi => ?_)
    have h1 := hshift ε (e.symm ⟨i, hi⟩)
    simp only [hi, ↓reduceDIte, SCGen.sgnShift, v₀]
    simpa [Equiv.apply_symm_apply] using h1
  have hscore : ∀ j : Fin k, SCGen.mlScore g v₀ j =
      SCScores.maZ X (SCScores.labCoef P l) (pinGlue Y u U) (e j).1 := by
    intro j
    unfold SCGen.mlScore SCScores.maZ SCScores.maT
    rw [← hml, ← hml, ← hml, hglue_update, hglue_update, hglue_v₀,
      SCScores.labF_eq_maEval, SCScores.labF_eq_maEval, SCScores.labF_eq_maEval,
      maEval_update_sub]
  have hsum_sq : ∑ j : Fin k, SCGen.mlScore g v₀ j ^ 2 =
      ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) (pinGlue Y u U) i ^ 2 := by
    simp_rw [hscore]
    rw [← Finset.sum_coe_sort Y]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs1 := SCGen.s1_left g v₀ hpos hh
  rw [← hml, hglue_v₀, hsum_sq] at hs1
  calc _ ≤ SCGen.avgSgn (fun ε => SCGen.mlExt g (SCGen.sgnShift v₀ τ ε) ^ h) := hs1
    _ = _ := by
      unfold SCGen.avgSgn
      refine sum_congr rfl fun ε _ => ?_
      dsimp only
      rw [← hml, hglue_shift]

/-! ## §4. Deterministic exceptional-site count bound (`nExc ≤ C(1 + R_t)`) -/

section exccount

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

lemma wpre_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) :
    SCGreen.wpre w k.1 (by omega) = SCGreen.wpre (Fin.tail w) k.1 (le_of_lt k.2) := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1; ext; simp only [Fin.val_succ]; omega

lemma wpre_last {t : ℕ} (w : Word d (t + 1)) :
    SCGreen.wpre w t (Nat.le_succ t) = Fin.tail w := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1; ext; simp only [Fin.val_succ]; omega

lemma wpre_succ {t : ℕ} (w : Word d t) (k : Fin t) :
    SCGreen.wpre w (k.1 + 1) k.2 =
      ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (letterAt w k) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [SCGreen.wpre, ext, Fin.cons_zero, letterAt, Fin.rev]
    congr 1; ext; simp only [Fin.val_zero]; omega
  | succ j =>
    simp only [SCGreen.wpre, ext, Fin.cons_succ]
    congr 1; ext; simp only [Fin.val_succ]; omega

lemma bareRun_wpre_congr {t m₁ m₂ : ℕ} (w : Word d t) (h : m₁ = m₂) (h1 : m₁ ≤ t) (h2 : m₂ ≤ t) :
    P.bareRun (SCGreen.wpre w m₁ h1) = P.bareRun (SCGreen.wpre w m₂ h2) := by
  subst h; rfl

lemma bareAt_eq_wpre : ∀ {t : ℕ} (w : Word d t) (k : Fin t),
    bareAt P w k = P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2))
  | 0, _, k => k.elim0
  | t + 1, w, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [bareAt_last, bareRun_wpre_congr P w (Fin.val_last t) _ (Nat.le_succ t), wpre_last]
    · rw [bareAt_castSucc, bareRun_wpre_congr P w (Fin.val_castSucc k') _ (by omega),
        wpre_castSucc, bareAt_eq_wpre]

lemma live_to_bareLive {t : ℕ} (w : Word d t) (hl : P.live w) : P.bareLiveP t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  simp [DirectedProblem.bareLiveP, hbs]

lemma bareRun_wpre_isSome : ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w →
    ∀ (j : ℕ) (hj : j ≤ t), P.bareLiveP j (SCGreen.wpre w j hj)
  | 0, w, hw, j, hj => by
    have : j = 0 := by omega
    subst this; rwa [wpre_self]
  | t + 1, w, hw, j, hj => by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rwa [wpre_self]
    · have htail : P.bareLiveP t (Fin.tail w) := by
        have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
        rw [hw'] at hw
        exact P.bareLive_closed t (Fin.tail w) (w 0) hw
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
      · rwa [wpre_last]
      · rw [wpre_castSucc w ⟨j, hlt'⟩]
        exact bareRun_wpre_isSome (Fin.tail w) htail j (le_of_lt hlt')

lemma cumSum_live_eq_sum_fin (a : Fn d) : ∀ {t : ℕ} (w : Word d t), P.live w →
    cumSum P.liveP a t w = ∑ k : Fin t, a k.1 (SCGreen.wpre w k.1 (le_of_lt k.2))
  | 0, _, _ => by simp [cumSum]
  | t + 1, w, hw => by
    have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have htail : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (hw' ▸ hw)
    rw [Fin.sum_univ_castSucc]
    simp only [cumSum, if_pos (show P.liveP t (Fin.tail w) from htail),
      Fin.val_castSucc, Fin.val_last, wpre_castSucc, wpre_last]
    rw [cumSum_live_eq_sum_fin a (Fin.tail w) htail]

lemma bareRun_wpre_visited_mono : ∀ {t : ℕ} (w : Word d t) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ ≤ t) {bs₁ bs₂ : BareState V},
    P.bareRun (SCGreen.wpre w j₁ (h12.trans h2)) = some bs₁ →
    P.bareRun (SCGreen.wpre w j₂ h2) = some bs₂ →
    bs₁.visited ⊆ bs₂.visited := by
  intro t w j₁ j₂ h12
  induction j₂ with
  | zero =>
    intro h2 bs₁ bs₂ hb₁ hb₂
    have hj : j₁ = 0 := by omega
    subst hj
    rw [hb₁, Option.some.injEq] at hb₂
    subst hb₂; exact subset_rfl
  | succ j₂ ih =>
    intro h2 bs₁ bs₂ hb₁ hb₂
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rw [hb₁, Option.some.injEq] at hb₂; subst hb₂; exact subset_rfl
    · have h2' : j₂ < t := by omega
      have hsucc := wpre_succ w ⟨j₂, h2'⟩
      rw [hsucc, P.bareRun_ext] at hb₂
      obtain ⟨bs', hbs', hstep⟩ := Option.bind_eq_some_iff.1 hb₂
      obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
      exact (ih (Nat.lt_succ_iff.1 hlt) (le_of_lt h2') hb₁ hbs').trans (subset_insert _ _)

lemma bareAt_some_of_bareLive {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    ∃ bs, bareAt P w k = some bs ∧ bs.cur = pivAt P w k ∧
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S := by
  have hk := bareRun_wpre_isSome P w hw k.1 (le_of_lt k.2)
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hk
  have hba : bareAt P w k = some bs := by rw [bareAt_eq_wpre, hbs]
  obtain ⟨hcv, hvS⟩ := P.bdc_inv _ bs hbs
  refine ⟨bs, hba, ?_, hcv, hvS⟩
  unfold pivAt; rw [hba]

lemma pivAt_mem_S {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    pivAt P w k ∈ P.S := by
  obtain ⟨bs, -, hcur, hcv, hvS⟩ := bareAt_some_of_bareLive P w hw k
  rw [← hcur]; exact hvS hcv

lemma pivAt_notMem_earlier_visited {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {j k : Fin t} (hjk : j < k) {bsj : BareState V}
    (hbj : bareAt P w j = some bsj) : pivAt P w k ∉ bsj.visited := by
  have hjk' : j.1 < k.1 := hjk
  have hk := bareRun_wpre_isSome P w hw k.1 (le_of_lt k.2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = m + 1 := ⟨k.1 - 1, by omega⟩
  have hmt : m < t := by omega
  have hsucc := wpre_succ w ⟨m, hmt⟩
  obtain ⟨bsk, hbsk⟩ := Option.isSome_iff_exists.1 hk
  have hbsk' : P.bareRun (SCGreen.wpre w (m + 1) hmt) = some bsk := by
    rw [bareRun_wpre_congr P w hm.symm hmt (le_of_lt k.2), hbsk]
  rw [hsucc, P.bareRun_ext] at hbsk'
  obtain ⟨bsm, hbsm, hstep⟩ := Option.bind_eq_some_iff.1 hbsk'
  obtain ⟨u, -, -, hnu, rfl⟩ := P.bdc_step hstep
  have hcur : pivAt P w k = u := by unfold pivAt; rw [bareAt_eq_wpre, hbsk]
  rw [hcur]
  rw [bareAt_eq_wpre] at hbj
  have hsub := bareRun_wpre_visited_mono P w (show j.1 ≤ m by omega) (le_of_lt hmt) hbj hbsm
  exact fun h => hnu (hsub h)

lemma pivAt_inj {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) :
    Function.Injective (pivAt P w) := by
  intro j k hjk
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exfalso
    obtain ⟨bsj, hbj, hcur, hcv, -⟩ := bareAt_some_of_bareLive P w hw j
    exact pivAt_notMem_earlier_visited P w hw hlt hbj (by rw [← hjk, ← hcur]; exact hcv)
  · exact heq
  · exfalso
    obtain ⟨bsk, hbk, hcur, hcv, -⟩ := bareAt_some_of_bareLive P w hw k
    exact pivAt_notMem_earlier_visited P w hw hgt hbk (by rw [hjk, ← hcur]; exact hcv)

lemma visited_eq_insert_pivSet : ∀ {t : ℕ} (w : Word d t) {bs : BareState V},
    P.bareRun w = some bs → bs.visited = insert bs.cur (univ.image (pivAt P w))
  | 0, w, bs, hbs => by
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0, Option.some.injEq] at hbs; subst hbs
    simp
  | t + 1, w, bs, hbs => by
    have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hbs' := hbs
    rw [hw', P.bareRun_ext] at hbs'
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hbs'
    obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
    have htail := visited_eq_insert_pivSet (Fin.tail w) hbs0
    have hpiv : univ.image (pivAt P w) = insert bs0.cur (univ.image (pivAt P (Fin.tail w))) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · left; unfold pivAt; rw [bareAt_last, hbs0]
        · right; exact ⟨k', by rw [pivAt_castSucc]⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, by unfold pivAt; rw [bareAt_last, hbs0]⟩
        · exact ⟨k'.castSucc, by rw [pivAt_castSucc]⟩
    dsimp only at htail ⊢
    rw [htail, hpiv]

lemma chosen_slot_eq_next {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t)
    {bs : BareState V} (hba : bareAt P w k = some bs) :
    ∃ (u : V) (bs' : BareState V),
      P.bareRun (SCGreen.wpre w (k.1 + 1) k.2) = some bs' ∧
      P.slots bs.cur bs.pred ((letterAt w k).1 (letterAt w k).2) = some u ∧
      bs' = ⟨insert u bs.visited, u, some bs.cur⟩ := by
  have hk1 := bareRun_wpre_isSome P w hw (k.1 + 1) k.2
  obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hk1
  have hbs'' := hbs'
  rw [wpre_succ w k, P.bareRun_ext] at hbs''
  rw [bareAt_eq_wpre] at hba
  rw [hba, Option.bind_some] at hbs''
  obtain ⟨u, hu, -, -, rfl⟩ := P.bdc_step hbs''
  exact ⟨u, _, hbs', hu, rfl⟩

lemma sideSlot_ne_next {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t)
    {s : Fin d} (hs : s ∈ sideSlots (letterAt w k)) {r : V}
    (hr : slotAt P w k s = some r) {bs' : BareState V}
    (hbs' : P.bareRun (SCGreen.wpre w (k.1 + 1) k.2) = some bs') : r ≠ bs'.cur := by
  obtain ⟨bs, hba, -, -, -⟩ := bareAt_some_of_bareLive P w hw k
  obtain ⟨u, bs'', hbs'', hu, rfl⟩ := chosen_slot_eq_next P w hw k hba
  rw [hbs'', Option.some.injEq] at hbs'
  subst hbs'
  intro hru
  unfold slotAt at hr; rw [hba] at hr
  have hsne : s ≠ (letterAt w k).1 (letterAt w k).2 := (mem_filter.1 hs).2
  dsimp only at hr hru
  exact hsne (P.slot_inj bs.cur bs.pred s _ u (hru ▸ hr) hu)

lemma bareClose_one_of_slot {t : ℕ} (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s : Fin d}
    (hbad : match P.slots bs.cur bs.pred s with
      | none => True
      | some u => u ∉ P.S ∨ u ∈ bs.visited) : P.bareClose 1 w := by
  intro hall
  let ℓ : Letter d := (Equiv.refl (Fin d), s)
  have h1 := (hall ℓ).1
  have hr : P.bareRun (ext w ℓ) = none := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    unfold DirectedProblem.bareStep
    change (match P.slots bs.cur bs.pred s with | none => none | some u => _) = none
    cases hs : P.slots bs.cur bs.pred s with
    | none => rfl
    | some u =>
      rw [hs] at hbad
      have hcond : ¬ (u ∈ P.S ∧ u ∉ bs.visited) := by tauto
      simp [hcond]
  have : (P.bareRun (ext w ℓ)).isSome = true := h1
  rw [hr] at this; simp at this

lemma bareClose_two_of_slots {t : ℕ} (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s₁ s₂ : Fin d} {r u : V}
    (hs₁ : P.slots bs.cur bs.pred s₁ = some r) (hrS : r ∈ P.S) (hrV : r ∉ bs.visited)
    (hs₂ : P.slots r (some bs.cur) s₂ = some u) (huV : u ∈ bs.visited) :
    P.bareClose 2 w := by
  intro hall
  let ℓ₁ : Letter d := (Equiv.refl (Fin d), s₁)
  let ℓ₂ : Letter d := (Equiv.refl (Fin d), s₂)
  have h1 := ((hall ℓ₁).2 ℓ₂).1
  have hr1 : P.bareRun (ext w ℓ₁) = some ⟨insert r bs.visited, r, some bs.cur⟩ := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    unfold DirectedProblem.bareStep
    change (match P.slots bs.cur bs.pred s₁ with | none => none | some u => _) = _
    rw [hs₁]
    dsimp only
    rw [if_pos ⟨hrS, hrV⟩]
  have hr2 : P.bareRun (ext (ext w ℓ₁) ℓ₂) = none := by
    rw [P.bareRun_ext, hr1, Option.bind_some]
    unfold DirectedProblem.bareStep
    change (match P.slots r (some bs.cur) s₂ with | none => none | some u => _) = _
    rw [hs₂]
    dsimp only
    have hcond : ¬ (u ∈ P.S ∧ u ∉ insert r bs.visited) := fun h => h.2 (mem_insert_of_mem huV)
    rw [if_neg hcond]
  have : (P.bareRun (ext (ext w ℓ₁) ℓ₂)).isSome = true := h1
  rw [hr2] at this; simp at this

lemma bareState_pred_ne_of_sideSlot {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {k j : Fin t} (hgt : k < j) {s : Fin d} (hs : s ∈ sideSlots (letterAt w k))
    (hr : slotAt P w k s = some (pivAt P w j)) {bsj : BareState V}
    (hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj)
    (hcurj : bsj.cur = pivAt P w j) : bsj.pred ≠ some (pivAt P w k) := by
  intro hpeq
  have hinj := pivAt_inj P w hw
  have hgt' : k.1 < j.1 := hgt
  let jm : Fin t := ⟨j.1 - 1, by omega⟩
  obtain ⟨bsjm, hbajm, hcurjm, -, -⟩ := bareAt_some_of_bareLive P w hw jm
  obtain ⟨u, bsj', hbsj', -, rfl⟩ := chosen_slot_eq_next P w hw jm hbajm
  have hjeq : jm.1 + 1 = j.1 := by dsimp [jm]; omega
  have hsame : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) =
      some ⟨insert u bsjm.visited, u, some bsjm.cur⟩ := by
    rw [bareRun_wpre_congr P w hjeq.symm (le_of_lt j.2) jm.2, hbsj']
  rw [hsame, Option.some.injEq] at hwj
  have hpred_eq : bsj.pred = some bsjm.cur := by rw [← hwj]
  rw [hpred_eq, Option.some.injEq] at hpeq
  have hkj : k = jm := hinj (by rw [← hpeq, hcurjm])
  rw [hkj] at hs hr
  exact sideSlot_ne_next P w hw jm hs hr hbsj' (by rw [← hcurj, ← hwj])

lemma slotsTo_card_le_one {t : ℕ} (w : Word d t) (k : Fin t) (x : V) :
    (slotsTo P w k x).card ≤ 1 := by
  refine card_le_one.2 fun s₁ h₁ s₂ h₂ => ?_
  have hr₁ : slotAt P w k s₁ = some x := (mem_filter.1 h₁).2
  have hr₂ : slotAt P w k s₂ = some x := (mem_filter.1 h₂).2
  unfold slotAt at hr₁ hr₂
  cases hba : bareAt P w k with
  | none => rw [hba] at hr₁; simp at hr₁
  | some bs =>
    rw [hba] at hr₁ hr₂
    exact P.slot_inj bs.cur bs.pred s₁ s₂ x hr₁ hr₂

/-- If an exterior root `r` is hit by side slots at `j < k`, then `k` satisfies `bareClose 2` (`interpolation.md:91`). -/
lemma bareClose_two_of_shared {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) {bsT : BareState V}
    (hbsT : P.bareRun w = some bsT) {j k : Fin t} (hjk : j < k) {s₁ s₂ : Fin d} {r : V}
    (hrS : r ∈ P.S) (hrV : r ∉ bsT.visited)
    (h1 : slotAt P w j s₁ = some r) (h2 : slotAt P w k s₂ = some r) :
    P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)) := by
  obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
  obtain ⟨bsk, hbak, hcurk, -, -⟩ := bareAt_some_of_bareLive P w hw k
  have hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj := by
    rwa [bareAt_eq_wpre] at hbaj
  have hwk : P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2)) = some bsk := by
    rwa [bareAt_eq_wpre] at hbak
  have hslotj : P.slots bsj.cur bsj.pred s₁ = some r := by unfold slotAt at h1; rwa [hbaj] at h1
  have hslotk : P.slots bsk.cur bsk.pred s₂ = some r := by unfold slotAt at h2; rwa [hbak] at h2
  have hadj_jr : P.G.Adj bsj.cur r := (P.slot_adj _ _ _ _ hslotj).1
  have hadj_kr : P.G.Adj bsk.cur r := (P.slot_adj _ _ _ _ hslotk).1
  have hr_not_bsk : r ∉ bsk.visited := fun h =>
    hrV (bareRun_wpre_visited_mono P w (le_of_lt k.2) le_rfl hwk (by rwa [wpre_self]) h)
  have hkj_ne : bsk.cur ≠ bsj.cur := fun h =>
    ne_of_lt hjk (pivAt_inj P w hw (by rw [← hcurj, ← hcurk, h])).symm
  obtain ⟨s_back, hs_back⟩ := P.slot_cover r (some bsk.cur) bsj.cur (hcurj ▸ pivAt_mem_S P w hw j)
    hadj_jr.symm (fun h => hkj_ne (Option.some.inj h)) (fun h => by cases h)
    (fun x hx => by cases hx; exact hadj_kr.symm)
  have hsub := bareRun_wpre_visited_mono P w (le_of_lt hjk) (le_of_lt k.2) hwj hwk
  exact bareClose_two_of_slots P _ hwk hslotk hrS hr_not_bsk hs_back (hsub hcvj)

/-- Constant for the `nExc ≤ C(1 + R_t)` bound (`interpolation.md:91`). -/
def cExc (d : ℕ) : ℝ :=
  (((d + 1) * (d + 1) + d * (d + 1) + (d + 1) +
    d * (d + 2) + (d * (d * (d + 1) + 1) + d) : ℕ) : ℝ)

lemma cExc_nonneg (d : ℕ) : 0 ≤ cExc d := Nat.cast_nonneg _

/-- Deterministic bound `nExc P w ≤ cExc d * (1 + R_t)` for `rb ≥ 1` (`interpolation.md:91`). -/
lemma nExc_le_dampCharge (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) {rb : ℕ} (hrb : 1 ≤ rb)
    {t : ℕ} (w : Word d t) (hlive : P.live w) :
    (nExc P w : ℝ) ≤ cExc d * (1 + P.dampCharge Dp rb t w) := by
  classical
  have hw : P.bareLiveP t w := live_to_bareLive P w hlive
  obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
  have hterm : termV P w = bsT.cur := by unfold termV; rw [hbsT]
  have hpath_fin : (SCGreen.barePath P w).toFinset = bsT.visited := by
    ext x
    rw [List.mem_toFinset]
    exact ((SCGreen.bare_path_mass_spec P w bsT hbsT).2.2.2.1 x).symm
  have hinj := pivAt_inj P w hw
  set Ac1 : Finset (Fin t) :=
    univ.filter (fun k => P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)))
  set Ac2 : Finset (Fin t) :=
    univ.filter (fun k => P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)))
  set Aterm : Finset (Fin t) := univ.filter (fun k => P.GS.Adj bsT.cur (pivAt P w k))
  set A1fwd : Finset (Fin t) :=
    univ.filter (fun k => ∃ j ∈ Ac1, P.GS.Adj (pivAt P w j) (pivAt P w k))
  set A2fwd : Finset (Fin t) :=
    univ.filter (fun k => ∃ j ∈ Ac2, ∃ s : Fin d, ∃ r : V,
      slotAt P w j s = some r ∧ P.GS.Adj r (pivAt P w k))
  -- Part A: `(exX \ ordRoots).card ≤ (d + 1) + d * Ac2.card`
  have hpartA : (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤
      (d + 1) + d * Ac2.card := by
    set B2 : Finset V := Ac2.biUnion (fun j =>
      (univ : Finset (Fin d)).biUnion (fun s => (slotAt P w j s).toFinset))
    have hcovA : SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w ⊆
        P.GS.neighborFinset bsT.cur ∪ B2 := by
      intro x hx
      have hxX : x ∈ SCForest.exX P (SCGreen.barePath P w) := (mem_sdiff.1 hx).1
      have hxnot : x ∉ ordRoots P w := (mem_sdiff.1 hx).2
      have hxX' := (mem_filter.1 hxX).2
      rw [hpath_fin] at hxX'
      obtain ⟨hxV, v, hvV, hvx⟩ := hxX'
      have hxS : x ∈ P.S := hvx.2.2
      by_cases hadjT : P.GS.Adj bsT.cur x
      · exact mem_union_left _ ((P.GS.mem_neighborFinset _ _).2 hadjT)
      · have haddr_ne1 : addrCount P w x ≠ 1 := by
          intro h1
          apply hxnot
          exact mem_filter.2 ⟨hxX, h1, hterm ▸ hadjT⟩
        -- Show `addrCount P w x ≥ 1`
        have hv_ne : v ≠ bsT.cur := fun h => hadjT (h ▸ hvx)
        rw [visited_eq_insert_pivSet P w hbsT, mem_insert] at hvV
        rcases hvV with rfl | hvp
        · exact absurd rfl hv_ne
        · obtain ⟨k₀, -, rfl⟩ := mem_image.1 hvp
          obtain ⟨bsk, hbak, hcurk, -, -⟩ := bareAt_some_of_bareLive P w hw k₀
          have hwk : P.bareRun (SCGreen.wpre w k₀.1 (le_of_lt k₀.2)) = some bsk := by
            rwa [bareAt_eq_wpre] at hbak
          obtain ⟨-, -, -, -, hpred0, hpred1⟩ := SCGreen.bare_path_mass_spec P _ bsk hwk
          have hne_pred : bsk.pred ≠ some x := by
            intro hp
            have hx_bsk : x ∈ bsk.visited := (hpred1 x hp).2
            exact hxV (bareRun_wpre_visited_mono P w (le_of_lt k₀.2) le_rfl hwk (by rwa [wpre_self]) hx_bsk)
          obtain ⟨s₀, hs₀⟩ := P.slot_cover bsk.cur bsk.pred x hxS (hcurk ▸ hvx.1)
            hne_pred hpred0 (fun y hy => (hpred1 y hy).1)
          have hslot₀ : slotAt P w k₀ s₀ = some x := by unfold slotAt; rw [hbak]; exact hs₀
          have hside₀ : s₀ ∈ sideSlots (letterAt w k₀) := by
            refine mem_filter.2 ⟨mem_univ _, fun hch => ?_⟩
            obtain ⟨u, bs', hbs', hcu, rfl⟩ := chosen_slot_eq_next P w hw k₀ hbak
            have hxu : x = u := Option.some.inj (hs₀.symm.trans (hch ▸ hcu))
            subst hxu
            have hsub := bareRun_wpre_visited_mono P w k₀.2 le_rfl hbs' (by rwa [wpre_self])
            exact hxV (hsub (mem_insert_self x _))
          have hmem₀ : s₀ ∈ slotsTo P w k₀ x := mem_filter.2 ⟨hside₀, hslot₀⟩
          have hge1 : 1 ≤ addrCount P w x := by
            unfold addrCount
            exact (Finset.card_pos.2 ⟨s₀, hmem₀⟩).trans_le
              (Finset.single_le_sum (f := fun k => (slotsTo P w k x).card)
                (fun k _ => Nat.zero_le _) (mem_univ k₀))
          have hge2 : 2 ≤ addrCount P w x := by omega
          -- Hence there is a second departure `k₁ ≠ k₀` hitting `x`
          have hex : ∃ k₁ : Fin t, k₁ ≠ k₀ ∧ (slotsTo P w k₁ x).Nonempty := by
            by_contra hno
            push Not at hno
            have hsum_eq : addrCount P w x = (slotsTo P w k₀ x).card := by
              unfold addrCount
              rw [Finset.sum_eq_single k₀]
              · intro k _ hk; rw [hno k hk, card_empty]
              · intro h; exact absurd (mem_univ _) h
            have hle1 := slotsTo_card_le_one P w k₀ x
            omega
          obtain ⟨k₁, hk₁ne, s₁, hs₁⟩ := hex
          have hslot₁ : slotAt P w k₁ s₁ = some x := (mem_filter.1 hs₁).2
          rcases lt_or_gt_of_ne hk₁ne with hlt | hgt
          · have hc2 : k₀ ∈ Ac2 := mem_filter.2 ⟨mem_univ _,
              bareClose_two_of_shared P w hw hbsT hlt hxS hxV hslot₁ hslot₀⟩
            exact mem_union_right _ (mem_biUnion.2 ⟨k₀, hc2, mem_biUnion.2 ⟨s₀, mem_univ _,
              Option.mem_toFinset.2 hslot₀⟩⟩)
          · have hc2 : k₁ ∈ Ac2 := mem_filter.2 ⟨mem_univ _,
              bareClose_two_of_shared P w hw hbsT hgt hxS hxV hslot₀ hslot₁⟩
            exact mem_union_right _ (mem_biUnion.2 ⟨k₁, hc2, mem_biUnion.2 ⟨s₁, mem_univ _,
              Option.mem_toFinset.2 hslot₁⟩⟩)
    have hnb : (P.GS.neighborFinset bsT.cur).card ≤ d + 1 := by
      rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _
    have hB2 : B2.card ≤ d * Ac2.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ j ∈ Ac2, ((univ : Finset (Fin d)).biUnion (fun s => (slotAt P w j s).toFinset)).card
          ≤ ∑ _j ∈ Ac2, d := sum_le_sum fun j _ => card_biUnion_le.trans (by
            calc ∑ s : Fin d, (slotAt P w j s).toFinset.card
                ≤ ∑ _s : Fin d, 1 := sum_le_sum fun s _ => by cases slotAt P w j s <;> simp
              _ = d := by simp)
        _ = Ac2.card * d := by simp
        _ = d * Ac2.card := by ring
    exact (card_le_card hcovA).trans ((card_union_le _ _).trans (add_le_add hnb hB2))
  -- Part B: `∑ k, (excSlots P w k).card`
  set Eterm : Fin t → Finset (Fin d) := fun k =>
    (excSlots P w k).filter (fun s => ∃ r, slotAt P w k s = some r ∧ P.GS.Adj bsT.cur r)
  set Eother : Fin t → Finset (Fin d) := fun k =>
    (excSlots P w k).filter (fun s => ¬ ∃ r, slotAt P w k s = some r ∧ P.GS.Adj bsT.cur r)
  have hsplitE : ∀ k, (excSlots P w k).card = (Eterm k).card + (Eother k).card := fun k => by
    rw [← card_filter_add_card_filter_not (s := excSlots P w k)
      (p := fun s => ∃ r, slotAt P w k s = some r ∧ P.GS.Adj bsT.cur r)]
  have hEterm_sum : ∑ k : Fin t, (Eterm k).card ≤ (d + 1) * (d + 1) := by
    have hle1 : ∀ k : Fin t, (Eterm k).card ≤ ∑ r ∈ P.GS.neighborFinset bsT.cur,
        (univ.filter (fun s : Fin d => slotAt P w k s = some r)).card := fun k => by
      have hsub : Eterm k ⊆ (P.GS.neighborFinset bsT.cur).biUnion
          (fun r => univ.filter (fun s : Fin d => slotAt P w k s = some r)) := by
        intro s hs
        obtain ⟨r, hr, hadj⟩ := (mem_filter.1 hs).2
        exact mem_biUnion.2 ⟨r, (P.GS.mem_neighborFinset _ _).2 hadj, mem_filter.2 ⟨mem_univ _, hr⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    calc ∑ k : Fin t, (Eterm k).card
        ≤ ∑ k : Fin t, ∑ r ∈ P.GS.neighborFinset bsT.cur,
            (univ.filter (fun s : Fin d => slotAt P w k s = some r)).card :=
          sum_le_sum fun k _ => hle1 k
      _ = ∑ r ∈ P.GS.neighborFinset bsT.cur, ∑ k : Fin t,
            (univ.filter (fun s : Fin d => slotAt P w k s = some r)).card := sum_comm
      _ ≤ ∑ _r ∈ P.GS.neighborFinset bsT.cur, (d + 1) := sum_le_sum fun r hr => by
          have hrS : r ∈ P.S := ((P.GS.mem_neighborFinset _ _).1 hr).2.2
          have hterm_le : ∀ k : Fin t,
              (univ.filter (fun s : Fin d => slotAt P w k s = some r)).card ≤
                if P.GS.Adj r (pivAt P w k) then 1 else 0 := fun k => by
            by_cases hne : (univ.filter (fun s : Fin d => slotAt P w k s = some r)).Nonempty
            · obtain ⟨s, hs⟩ := hne
              have hsr : slotAt P w k s = some r := (mem_filter.1 hs).2
              obtain ⟨bsk, hbak, hcurk, -, -⟩ := bareAt_some_of_bareLive P w hw k
              have hslot : P.slots bsk.cur bsk.pred s = some r := by
                unfold slotAt at hsr; rwa [hbak] at hsr
              have hadj : P.GS.Adj r (pivAt P w k) :=
                ⟨(hcurk ▸ (P.slot_adj _ _ _ _ hslot).1).symm, hrS, pivAt_mem_S P w hw k⟩
              rw [if_pos hadj]
              refine card_le_one.2 fun s₁ h₁ s₂ h₂ => ?_
              have e₁ : P.slots bsk.cur bsk.pred s₁ = some r := by
                have := (mem_filter.1 h₁).2; unfold slotAt at this; rwa [hbak] at this
              have e₂ : P.slots bsk.cur bsk.pred s₂ = some r := by
                have := (mem_filter.1 h₂).2; unfold slotAt at this; rwa [hbak] at this
              exact P.slot_inj bsk.cur bsk.pred s₁ s₂ r e₁ e₂
            · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]
              exact Nat.zero_le _
          calc ∑ k : Fin t, (univ.filter (fun s : Fin d => slotAt P w k s = some r)).card
              ≤ ∑ k : Fin t, (if P.GS.Adj r (pivAt P w k) then 1 else 0) :=
                sum_le_sum fun k _ => hterm_le k
            _ = (univ.filter (fun k : Fin t => P.GS.Adj r (pivAt P w k))).card := by simp
            _ = ((univ.filter (fun k : Fin t => P.GS.Adj r (pivAt P w k))).image (pivAt P w)).card :=
                (card_image_of_injective _ hinj).symm
            _ ≤ (P.GS.neighborFinset r).card := card_le_card fun x hx => by
                obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
                exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
            _ ≤ d + 1 := by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le r
      _ = (P.GS.neighborFinset bsT.cur).card * (d + 1) := by simp
      _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right _ (by
          rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
  -- Cover every `k` with `(Eother k).Nonempty` by `Aterm ∪ Ac1 ∪ A1fwd ∪ Ac2 ∪ A2fwd`
  set Kexc : Finset (Fin t) := Aterm ∪ Ac1 ∪ A1fwd ∪ Ac2 ∪ A2fwd
  have hcovB : ∀ k : Fin t, (Eother k).Nonempty → k ∈ Kexc := by
    intro k ⟨s, hs⟩
    have hs_exc : s ∈ excSlots P w k := (mem_filter.1 hs).1
    have hno_adjT : ¬ ∃ r, slotAt P w k s = some r ∧ P.GS.Adj bsT.cur r := (mem_filter.1 hs).2
    have hside : s ∈ sideSlots (letterAt w k) := (mem_filter.1 hs_exc).1
    have hno_ord : ∀ i ∈ ordRoots P w, slotAt P w k s ≠ some i := (mem_filter.1 hs_exc).2
    obtain ⟨bsk, hbak, hcurk, hcvk, -⟩ := bareAt_some_of_bareLive P w hw k
    have hwk : P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2)) = some bsk := by
      rwa [bareAt_eq_wpre] at hbak
    cases hr : slotAt P w k s with
    | none =>
      have hslot : P.slots bsk.cur bsk.pred s = none := by unfold slotAt at hr; rwa [hbak] at hr
      have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ _,
        bareClose_one_of_slot P _ hwk (by rw [hslot]; trivial)⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
    | some r =>
      have hslot : P.slots bsk.cur bsk.pred s = some r := by unfold slotAt at hr; rwa [hbak] at hr
      by_cases hrS : r ∉ P.S
      · have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ _,
          bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inl hrS)⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
      push Not at hrS
      have hadj_kr : P.GS.Adj (pivAt P w k) r :=
        ⟨hcurk ▸ (P.slot_adj _ _ _ _ hslot).1, pivAt_mem_S P w hw k, hrS⟩
      by_cases hrV : r ∈ bsT.visited
      · rw [visited_eq_insert_pivSet P w hbsT, mem_insert] at hrV
        rcases hrV with rfl | hrp
        · have htm : k ∈ Aterm := mem_filter.2 ⟨mem_univ _, hadj_kr.symm⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ htm)))
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hrp
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
            rw [bareAt_eq_wpre] at hbaj
            have hsub := bareRun_wpre_visited_mono P w (le_of_lt hlt) (le_of_lt k.2) hbaj hwk
            have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ _,
              bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inr (hsub (hcurj ▸ hcvj)))⟩
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
          · exfalso; exact P.GS.loopless.irrefl _ hadj_kr
          · obtain ⟨bsj, hbaj, hcurj, -, -⟩ := bareAt_some_of_bareLive P w hw j
            have hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj := by
              rwa [bareAt_eq_wpre] at hbaj
            obtain ⟨-, -, -, -, hpred0, hpred1⟩ := SCGreen.bare_path_mass_spec P _ bsj hwj
            have hsub := bareRun_wpre_visited_mono P w (le_of_lt hgt) (le_of_lt j.2) hwk hwj
            have hvk_vis : pivAt P w k ∈ bsj.visited := hsub (hcurk ▸ hcvk)
            have hne_pred : bsj.pred ≠ some (pivAt P w k) :=
              bareState_pred_ne_of_sideSlot P w hw hgt hside hr hwj hcurj
            obtain ⟨s_j, hs_j⟩ := P.slot_cover bsj.cur bsj.pred (pivAt P w k)
              (pivAt_mem_S P w hw k) (hcurj ▸ hadj_kr.symm.1) hne_pred hpred0
              (fun x hx => (hpred1 x hx).1)
            have hjc1 : j ∈ Ac1 := mem_filter.2 ⟨mem_univ _,
              bareClose_one_of_slot P _ hwj (by rw [hs_j]; exact Or.inr hvk_vis)⟩
            have hkfwd : k ∈ A1fwd := mem_filter.2 ⟨mem_univ _, ⟨j, hjc1, hadj_kr.symm⟩⟩
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ hkfwd))
      · -- `r ∈ P.S \ bsT.visited`, so `r ∈ exX`
        have hrX : r ∈ SCForest.exX P (SCGreen.barePath P w) := by
          refine mem_filter.2 ⟨mem_univ _, ?_, pivAt P w k, ?_, hadj_kr⟩
          · rwa [hpath_fin]
          · rw [hpath_fin, visited_eq_insert_pivSet P w hbsT]
            exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))
        have hr_not_adjT : ¬ P.GS.Adj bsT.cur r := fun h => hno_adjT ⟨r, hr, h⟩
        have hr_not_ord : r ∉ ordRoots P w := fun h => hno_ord r h hr
        have haddr_ne1 : addrCount P w r ≠ 1 := fun h1 =>
          hr_not_ord (mem_filter.2 ⟨hrX, h1, hterm ▸ hr_not_adjT⟩)
        have hmem_k : s ∈ slotsTo P w k r := mem_filter.2 ⟨hside, hr⟩
        have hge1 : 1 ≤ addrCount P w r := by
          unfold addrCount
          exact (Finset.card_pos.2 ⟨s, hmem_k⟩).trans_le
            (Finset.single_le_sum (f := fun j => (slotsTo P w j r).card)
              (fun j _ => Nat.zero_le _) (mem_univ k))
        have hge2 : 2 ≤ addrCount P w r := by omega
        have hex : ∃ j : Fin t, j ≠ k ∧ (slotsTo P w j r).Nonempty := by
          by_contra hno
          push Not at hno
          have hsum_eq : addrCount P w r = (slotsTo P w k r).card := by
            unfold addrCount
            rw [Finset.sum_eq_single k]
            · intro j _ hj; rw [hno j hj, card_empty]
            · intro h; exact absurd (mem_univ _) h
          have hle1 := slotsTo_card_le_one P w k r
          omega
        obtain ⟨j, hjk, s', hs'⟩ := hex
        have hslot' : slotAt P w j s' = some r := (mem_filter.1 hs').2
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hc2 : k ∈ Ac2 := mem_filter.2 ⟨mem_univ _,
            bareClose_two_of_shared P w hw hbsT hlt hrS hrV hslot' hr⟩
          exact mem_union_left _ (mem_union_right _ hc2)
        · have hjc2 : j ∈ Ac2 := mem_filter.2 ⟨mem_univ _,
            bareClose_two_of_shared P w hw hbsT hgt hrS hrV hr hslot'⟩
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨j, hjc2, s', r, hslot', hadj_kr.symm⟩⟩)
  -- Cardinality bounds on `Aterm`, `A1fwd`, `A2fwd`
  have hAterm : Aterm.card ≤ d + 1 := by
    rw [← card_image_of_injective _ hinj]
    have hsub : Aterm.image (pivAt P w) ⊆ P.GS.neighborFinset bsT.cur := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
    exact (card_le_card hsub).trans (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
  have hA1fwd : A1fwd.card ≤ (d + 1) * Ac1.card := by
    have hsub : A1fwd ⊆ Ac1.biUnion (fun j => univ.filter (fun k : Fin t =>
        P.GS.Adj (pivAt P w j) (pivAt P w k))) := fun k hk => by
      obtain ⟨j, hj, hadj⟩ := (mem_filter.1 hk).2
      exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, hadj⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ j ∈ Ac1, (univ.filter (fun k : Fin t => P.GS.Adj (pivAt P w j) (pivAt P w k))).card
        ≤ ∑ _j ∈ Ac1, (d + 1) := sum_le_sum fun j _ => by
          rw [← card_image_of_injective _ hinj]
          have hnb : (univ.filter (fun k : Fin t => P.GS.Adj (pivAt P w j) (pivAt P w k))).image
              (pivAt P w) ⊆ P.GS.neighborFinset (pivAt P w j) := fun x hx => by
            obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
            exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
          exact (card_le_card hnb).trans (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
      _ = Ac1.card * (d + 1) := by simp
      _ = (d + 1) * Ac1.card := by ring
  have hA2fwd : A2fwd.card ≤ d * (d + 1) * Ac2.card := by
    have hsub : A2fwd ⊆ Ac2.biUnion (fun j => (univ : Finset (Fin d)).biUnion (fun s =>
        univ.filter (fun k : Fin t => ∃ r, slotAt P w j s = some r ∧ P.GS.Adj r (pivAt P w k)))) :=
      fun k hk => by
        obtain ⟨j, hj, s, r, hr, hadj⟩ := (mem_filter.1 hk).2
        exact mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨s, mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨r, hr, hadj⟩⟩⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ j ∈ Ac2, ((univ : Finset (Fin d)).biUnion (fun s =>
            univ.filter (fun k : Fin t => ∃ r, slotAt P w j s = some r ∧ P.GS.Adj r (pivAt P w k)))).card
        ≤ ∑ _j ∈ Ac2, d * (d + 1) := sum_le_sum fun j _ => card_biUnion_le.trans (by
          calc ∑ s : Fin d, (univ.filter (fun k : Fin t => ∃ r, slotAt P w j s = some r ∧
                P.GS.Adj r (pivAt P w k))).card
              ≤ ∑ _s : Fin d, (d + 1) := sum_le_sum fun s _ => by
                cases hsr : slotAt P w j s with
                | none => simp
                | some r =>
                  rw [← card_image_of_injective _ hinj]
                  have hnb : (univ.filter (fun k : Fin t => ∃ r', some r = some r' ∧
                      P.GS.Adj r' (pivAt P w k))).image (pivAt P w) ⊆ P.GS.neighborFinset r :=
                    fun x hx => by
                      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
                      obtain ⟨r', hr', hadj⟩ := (mem_filter.1 hk).2
                      cases Option.some.inj hr'
                      exact (P.GS.mem_neighborFinset _ _).2 hadj
                  exact (card_le_card hnb).trans
                    (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
            _ = d * (d + 1) := by simp)
      _ = Ac2.card * (d * (d + 1)) := by simp
      _ = d * (d + 1) * Ac2.card := by ring
  have hKexc : Kexc.card ≤ (d + 1) + (d + 2) * Ac1.card + (d * (d + 1) + 1) * Ac2.card := by
    have u1 := card_union_le (Aterm ∪ Ac1 ∪ A1fwd ∪ Ac2) A2fwd
    have u2 := card_union_le (Aterm ∪ Ac1 ∪ A1fwd) Ac2
    have u3 := card_union_le (Aterm ∪ Ac1) A1fwd
    have u4 := card_union_le Aterm Ac1
    have e1 : (d + 2) * Ac1.card = Ac1.card + (d + 1) * Ac1.card := by ring
    have e2 : (d * (d + 1) + 1) * Ac2.card = Ac2.card + d * (d + 1) * Ac2.card := by ring
    dsimp only [Kexc]
    omega
  have hEother_sum : ∑ k : Fin t, (Eother k).card ≤ d * Kexc.card := by
    calc ∑ k : Fin t, (Eother k).card
        ≤ ∑ k : Fin t, (if k ∈ Kexc then d else 0) := sum_le_sum fun k _ => by
          by_cases hne : (Eother k).Nonempty
          · rw [if_pos (hcovB k hne)]
            exact (card_le_univ _).trans_eq (Fintype.card_fin d)
          · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]
            exact Nat.zero_le _
      _ = Kexc.card * d := by simp [Finset.sum_ite_mem]
      _ = d * Kexc.card := by ring
  have hnExc_nat : nExc P w ≤
      ((d + 1) * (d + 1) + d * (d + 1) + (d + 1)) +
        d * (d + 2) * Ac1.card + (d * (d * (d + 1) + 1) + d) * Ac2.card := by
    unfold nExc
    have hsumE : ∑ k : Fin t, (excSlots P w k).card ≤
        (d + 1) * (d + 1) + d * ((d + 1) + (d + 2) * Ac1.card + (d * (d + 1) + 1) * Ac2.card) := by
      simp_rw [hsplitE, Finset.sum_add_distrib]
      exact add_le_add hEterm_sum (hEother_sum.trans (Nat.mul_le_mul_left d hKexc))
    have e1 : d * ((d + 1) + (d + 2) * Ac1.card + (d * (d + 1) + 1) * Ac2.card) =
        d * (d + 1) + d * (d + 2) * Ac1.card + d * (d * (d + 1) + 1) * Ac2.card := by ring
    have e2 : (d * (d * (d + 1) + 1) + d) * Ac2.card =
        d * (d * (d + 1) + 1) * Ac2.card + d * Ac2.card := by ring
    omega
  -- Relate `Ac1.card` and `Ac2.card` to `P.dampCharge Dp rb t w`
  have hR_eq : P.dampCharge Dp rb t w = ∑ k : Fin t,
      (P.chargeD Dp k.1 (SCGreen.wpre w k.1 (le_of_lt k.2)) +
        P.bareCloseInd (rb + 1) k.1 (SCGreen.wpre w k.1 (le_of_lt k.2))) :=
    cumSum_live_eq_sum_fin P _ w hlive
  have hAc_le : ∀ r : ℕ, r ≤ rb + 1 →
      ((univ.filter (fun k : Fin t => P.bareClose r (SCGreen.wpre w k.1 (le_of_lt k.2)))).card : ℝ) ≤
        P.dampCharge Dp rb t w := by
    intro r hr
    rw [hR_eq, Finset.card_filter, Nat.cast_sum]
    refine sum_le_sum fun k _ => ?_
    have hch : 0 ≤ P.chargeD Dp k.1 (SCGreen.wpre w k.1 (le_of_lt k.2)) := by
      unfold DirectedProblem.chargeD
      cases P.run (SCGreen.wpre w k.1 (le_of_lt k.2)) with
      | none => exact le_rfl
      | some st => exact hDp st.cur
    unfold DirectedProblem.bareCloseInd
    split_ifs with h1 h2
    · norm_num; linarith
    · exact absurd (bareClose_mono P hr h1) h2
    · norm_num; linarith
    · norm_num; linarith
  have hAc1_le : (Ac1.card : ℝ) ≤ P.dampCharge Dp rb t w := hAc_le 1 (by omega)
  have hAc2_le : (Ac2.card : ℝ) ≤ P.dampCharge Dp rb t w := hAc_le 2 (by omega)
  have hR_nn : 0 ≤ P.dampCharge Dp rb t w := (Nat.cast_nonneg _).trans hAc1_le
  have hnExc_real : (nExc P w : ℝ) ≤
      (((d + 1) * (d + 1) + d * (d + 1) + (d + 1) : ℕ) : ℝ) +
        ((d * (d + 2) : ℕ) : ℝ) * (Ac1.card : ℝ) +
        ((d * (d * (d + 1) + 1) + d : ℕ) : ℝ) * (Ac2.card : ℝ) := by
    exact_mod_cast hnExc_nat
  unfold cExc
  set A0 : ℝ := (((d + 1) * (d + 1) + d * (d + 1) + (d + 1) : ℕ) : ℝ)
  set A1 : ℝ := ((d * (d + 2) : ℕ) : ℝ)
  set A2 : ℝ := ((d * (d * (d + 1) + 1) + d : ℕ) : ℝ)
  have hA0_nn : 0 ≤ A0 := Nat.cast_nonneg _
  have hA1_nn : 0 ≤ A1 := Nat.cast_nonneg _
  have hA2_nn : 0 ≤ A2 := Nat.cast_nonneg _
  have hcE : ((((d + 1) * (d + 1) + d * (d + 1) + (d + 1) +
      d * (d + 2) + (d * (d * (d + 1) + 1) + d) : ℕ) : ℝ)) = A0 + A1 + A2 := by
    simp only [A0, A1, A2]
    push_cast
    ring
  rw [hcE]
  calc (nExc P w : ℝ) ≤ A0 + A1 * (Ac1.card : ℝ) + A2 * (Ac2.card : ℝ) := hnExc_real
    _ ≤ A0 + A1 * P.dampCharge Dp rb t w + A2 * P.dampCharge Dp rb t w := by
        nlinarith
    _ ≤ (A0 + A1 + A2) * (1 + P.dampCharge Dp rb t w) := by
        nlinarith

end exccount

/-! ## §5. Main proof of `i6_rect` -/

lemma i6_rect_main {d m : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m) (H_i4 : I4Stmt d Qd)
    (H_exc : ExcStmt d) (H_score : SCScores.LabScoreStmt d) : I6RStmt d Qd := by
  classical
  obtain ⟨h, c₄, τ₄, hh2, _hh11, hc₄, hτ₄, rb₄, hI4⟩ := H_i4
  obtain ⟨CE, hCE, hExc⟩ := H_exc
  obtain ⟨CS, hCS, hScore⟩ := H_score
  obtain ⟨δ, hδ0, hp0, hp1, hnode⟩ := exists_label_margin hd Qd
  set c₀ : ℝ := min c₄ (δ / 8)
  set τ : ℝ := min τ₄ (δ / 4)
  set c : ℝ := (h - 1) * τ ^ 2 / 2
  have hc₀_pos : 0 < c₀ := lt_min hc₄ (by positivity)
  have hτ_pos : 0 < τ := lt_min hτ₄ (by positivity)
  have hc_pos : 0 < c := by
    have : 0 < h - 1 := by linarith
    positivity
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 ≤ h := by linarith
  refine ⟨h, c, c₀, hh2, hc_pos, hc₀_pos, fun CY hCY => ?_⟩
  refine ⟨max rb₄ 1, fun rb hrb => ?_⟩
  obtain ⟨bexp₄, hI4b⟩ := hI4 rb ((le_max_left _ _).trans hrb)
  set M : ℝ := Real.log 2 + c * CS ^ 2 + h * CE
  have hM_nn : 0 ≤ M := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set KM : ℝ := M * (1 + cExc d + CY)
  have hKM_nn : 0 ≤ KM := mul_nonneg hM_nn (by linarith [cExc_nonneg d])
  set Δb : ℕ := Nat.ceil KM
  have hKM_le_Δb : KM ≤ (Δb : ℝ) := Nat.le_ceil KM
  have hKM_le_hΔb : KM ≤ h * (Δb : ℝ) / 2 := by
    have hΔb_nn : (0 : ℝ) ≤ (Δb : ℝ) := Nat.cast_nonneg Δb
    nlinarith
  refine ⟨bexp₄ + Δb, fun bexp hbexp => ?_⟩
  set bexp' : ℕ := bexp - Δb
  have hbexp_eq : bexp = bexp' + Δb := by omega
  obtain ⟨C₄, hI4C⟩ := hI4b bexp' (by omega)
  refine ⟨KM / Real.log 2 + C₄, fun V _ _ P Dp n hn hD t Ysel hYsel x y hx0 hx1 hy => ?_⟩
  have hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hD
  have hx0' : -c₄ ≤ x := by linarith [min_le_left c₄ (δ / 8)]
  have hx1' : x ≤ 1 + c₄ := by linarith [min_le_left c₄ (δ / 8)]
  have hy' : |y| ≤ c₄ := hy.trans (min_le_left c₄ (δ / 8))
  -- Pointwise bound on every live word `w` and priority `ρ`
  have hpt : ∀ (w : Word d t), P.live w → ∀ ρ : Fin t → Fin m,
      ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
        (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
            (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U)) ^ h *
          Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
            (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U)) ≤
      Real.exp KM * avgSgnT (d := d) (fun ε =>
        ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
    intro w hlive ρ
    set l : List V := SCGreen.barePath P w
    set X : Finset V := SCForest.exX P l
    set Y : Finset V := Ysel w
    obtain ⟨hYsub_ord, hYcard⟩ := hYsel.2 w hlive
    have hYX : Y ⊆ X := hYsub_ord.trans (ordRoots_subset P w)
    have hK0 : 0 ≤ Kext P Dp rb bexp w := Kext_nonneg hd P hDp rb bexp w
    set kY : ℕ := Y.card
    let eY : Fin kY ≃ Y := (Finset.equivFin Y).symm
    let ι : Fin kY ↪ Fin t × Fin d :=
      ⟨fun j => ordAddr P w (hYsub_ord (eY j).2), fun j₁ j₂ heq => by
        apply eY.injective
        exact Subtype.ext (ordAddr_inj P w (hYsub_ord (eY j₁).2) (hYsub_ord (eY j₂).2) heq)⟩
    have hslot_bd : ∀ (k : Fin t) (s : Fin d) (b : Bool),
        (0 ≤ slotLabR Qd w ρ x y k s ∧ slotLabR Qd w ρ x y k s ≤ 1) ∧
        (0 ≤ slotLabR Qd w ρ x y k s + τ * SCProb.sgn b ∧
          slotLabR Qd w ρ x y k s + τ * SCProb.sgn b ≤ 1) :=
      fun k s b => slotLabR_mem_Icc Qd hδ0 hp0 hp1 hnode (min_le_right _ _) hτ_pos.le
        (min_le_right _ _) hx0 hx1 hy w ρ k s b
    have hroot_bd : ∀ i ∈ Y, 0 ≤ rootLabR P Qd w ρ x y i ∧ rootLabR P Qd w ρ x y i ≤ 1 := by
      intro i hi
      rw [rootLabR_eq_slotLabR P Qd w ρ x y (hYsub_ord hi)]
      exact (hslot_bd _ _ true).1
    have hExc_w := (hExc V P Dp rb bexp hDp t w hlive Y hYsub_ord).2
    -- Per-`U` bound
    have hperU : ∀ U ∈ (X \ Y).powerset,
        (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y (rootLabR P Qd w ρ x y) U)) ^ h *
          Real.exp (c * SCScores.hcZsq P l (pinGlue Y (rootLabR P Qd w ρ x y) U)) ≤
        Real.exp ((c * CS ^ 2 + h * CE) *
            (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
          avgSgnT (d := d) (fun ε =>
            ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
              ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
      intro U hU
      have hUsub : U ⊆ X \ Y := mem_powerset.1 hU
      set uU : V → ℝ := pinGlue Y (rootLabR P Qd w ρ x y) U
      have huU_cube : uU ∈ SCScores.cube X := pinGlue_mem_cube X Y _ U hroot_bd
      have hF0_pos : 0 < SCScores.labF P l uU := labF_pos hd P l huU_cube
      -- Step A: split `hcZsq` into `Y` and `X \ Y`
      have hZ_split : SCScores.hcZsq P l uU =
          (∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) +
            ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2 := by
        unfold SCScores.hcZsq SCScores.maZsq
        rw [add_comm, Finset.sum_sdiff hYX]
      have hZ_exc : ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2 ≤
          CS ^ 2 * ((X \ Y).card : ℝ) := by
        calc ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2
            ≤ ∑ _i ∈ X \ Y, CS ^ 2 := sum_le_sum fun i hi => by
              have hab : |SCScores.maZ X (SCScores.labCoef P l) uU i| ≤ CS :=
                hScore V P l uU huU_cube i (mem_sdiff.1 hi).1
              calc SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2
                  = |SCScores.maZ X (SCScores.labCoef P l) uU i| ^ 2 := (sq_abs _).symm
                _ ≤ CS ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = ((X \ Y).card : ℝ) * CS ^ 2 := by simp
          _ = CS ^ 2 * ((X \ Y).card : ℝ) := by ring
      have hcard_XY : ((X \ Y).card : ℝ) ≤ (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) := by
        have hsub : X \ Y ⊆ (X \ ordRoots P w) ∪ (ordRoots P w \ Y) := fun i hi => by
          by_cases hord : i ∈ ordRoots P w
          · exact mem_union_right _ (mem_sdiff.2 ⟨hord, (mem_sdiff.1 hi).2⟩)
          · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, hord⟩)
        have hnat : (X \ Y).card ≤ nExc P w + (ordRoots P w \ Y).card := by
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          have hn : nExc P w = (∑ k : Fin t, (excSlots P w k).card) + (X \ ordRoots P w).card := rfl
          omega
        exact_mod_cast hnat
      -- Step B: apply Lemma S1 on `Y`
      have hs1 := labF_s1_left hd P l hYX (rootLabR P Qd w ρ x y) eY hh1 (τ := τ) (U := U)
        (fun ε j => by
          rw [rootLabR_eq_slotLabR P Qd w ρ x y (hYsub_ord (eY j).2)]
          exact (hslot_bd _ _ (ε j)).2)
      -- Step C: transport `SCGen.avgSgn` to `avgSgnT` and apply `H_exc` (b)
      let φ : (Fin kY → Bool) → ℝ := fun εY =>
        SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
          rootLabR P Qd w ρ x y i + τ * SCProb.sgn (εY (eY.symm ⟨i, hi⟩)) else 0) U) ^ h
      have havg_eq : SCGen.avgSgn φ = avgSgnT (d := d) (fun ε => φ (fun j => ε (ι j).1 (ι j).2)) :=
        (avgSgnT_comp_inj ι φ).symm
      have hS1_K : (Kext P Dp rb bexp w * SCScores.labF P l uU) ^ h *
          Real.exp (c * ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) ≤
          avgSgnT (d := d) (fun ε =>
            (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
              rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
                (ordAddr P w (hYsub_ord hi)).2) else 0) U)) ^ h) := by
        have hc_eq : (h - 1) * τ ^ 2 *
            (∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) / 2 =
            c * ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2 := by
          simp only [c]; ring
        rw [hc_eq] at hs1
        rw [Real.mul_rpow hK0 hF0_pos.le, mul_assoc]
        calc Kext P Dp rb bexp w ^ h * (SCScores.labF P l uU ^ h *
              Real.exp (c * ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2))
            ≤ Kext P Dp rb bexp w ^ h * SCGen.avgSgn φ :=
              mul_le_mul_of_nonneg_left hs1 (Real.rpow_nonneg hK0 h)
          _ = Kext P Dp rb bexp w ^ h * avgSgnT (d := d) (fun ε => φ (fun j => ε (ι j).1 (ι j).2)) := by
              rw [havg_eq]
          _ = avgSgnT (d := d) (fun ε =>
                (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
                  rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
                    (ordAddr P w (hYsub_ord hi)).2) else 0) U)) ^ h) := by
              unfold avgSgnT
              rw [Finset.mul_sum]
              refine sum_congr rfl fun ε _ => ?_
              have hpin_eq : pinGlue Y (fun i => if hi : i ∈ Y then
                    rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ι (eY.symm ⟨i, hi⟩)).1
                      (ι (eY.symm ⟨i, hi⟩)).2) else 0) U =
                  pinGlue Y (fun i => if hi : i ∈ Y then
                    rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
                      (ordAddr P w (hYsub_ord hi)).2) else 0) U := by
                funext i
                unfold pinGlue
                split_ifs with hi hU'
                · simp only [hi, ↓reduceDIte]
                  have hι_eq : ι (eY.symm ⟨i, hi⟩) = ordAddr P w (hYsub_ord hi) := by
                    have hspec := ordAddr_spec P w (hYsub_ord (eY (eY.symm ⟨i, hi⟩)).2)
                    have heq : (eY (eY.symm ⟨i, hi⟩)).1 = i :=
                      congrArg Subtype.val (eY.apply_symm_apply ⟨i, hi⟩)
                    exact ordAddr_unique P w (hYsub_ord hi) hspec.1
                      (hspec.2.trans (congrArg some heq))
                  rw [hι_eq]
                · rfl
                · rfl
              have hFε_nn : 0 ≤ SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
                  rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
                    (ordAddr P w (hYsub_ord hi)).2) else 0) U) := by
                refine (labF_pos hd P l (pinGlue_mem_cube X Y _ U fun i hi => ?_)).le
                simp only [hi, ↓reduceDIte]
                rw [rootLabR_eq_slotLabR P Qd w ρ x y (hYsub_ord hi)]
                exact (hslot_bd _ _ _).2
              simp only [φ, hpin_eq, Real.mul_rpow hK0 hFε_nn]
              ring
      have hExc_avg : avgSgnT (d := d) (fun ε =>
            (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y (fun i => if hi : i ∈ Y then
              rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
                (ordAddr P w (hYsub_ord hi)).2) else 0) U)) ^ h) ≤
          Real.exp (h * CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
            avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
        unfold avgSgnT
        rw [Finset.mul_sum]
        refine sum_le_sum fun ε _ => ?_
        let labε : Fin t → Fin d → ℝ := fun k s => slotLabR Qd w ρ x y k s + τ * SCProb.sgn (ε k s)
        let uε : V → ℝ := fun i => if hi : i ∈ Y then
          rootLabR P Qd w ρ x y i + τ * SCProb.sgn (ε (ordAddr P w (hYsub_ord hi)).1
            (ordAddr P w (hYsub_ord hi)).2) else 0
        have hlab_bd : ∀ k s, 0 ≤ labε k s ∧ labε k s ≤ 1 := fun k s => (hslot_bd k s (ε k s)).2
        have hu_bd : ∀ i ∈ Y, 0 ≤ uε i ∧ uε i ≤ 1 := fun i hi => by
          simp only [uε, hi, ↓reduceDIte]
          rw [rootLabR_eq_slotLabR P Qd w ρ x y (hYsub_ord hi)]
          exact (hslot_bd _ _ _).2
        have hagree : ∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y,
            slotAt P w k s = some i → labε k s = uε i := by
          intro k s hs i hi hslot
          have hp := ordAddr_unique P w (hYsub_ord hi) hs hslot
          have hk_eq : k = (ordAddr P w (hYsub_ord hi)).1 := congrArg Prod.fst hp
          have hs_eq : s = (ordAddr P w (hYsub_ord hi)).2 := congrArg Prod.snd hp
          simp only [labε, uε, hi, ↓reduceDIte]
          rw [rootLabR_eq_slotLabR P Qd w ρ x y (hYsub_ord hi), hk_eq, hs_eq]
        have hbase := hExc_w labε uε hlab_bd hu_bd hagree U hUsub
        have hcoe_lab : (fun k s => (labε k s : ℂ)) =
            fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s + ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ) := by
          funext k s
          simp only [labε]
          rw [Complex.ofReal_add, slotLabR_coe]
        rw [hcoe_lab] at hbase
        have hFε_nn : 0 ≤ Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y uε U) :=
          mul_nonneg hK0 (labF_pos hd P l (pinGlue_mem_cube X Y uε U hu_bd)).le
        have hpow := Real.rpow_le_rpow hFε_nn hbase hh0
        rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul] at hpow
        have hexp_eq : CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) * h =
            h * CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) := by ring
        rw [hexp_eq] at hpow
        calc ((2 : ℝ)⁻¹) ^ (t * d) * (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y uε U)) ^ h
            ≤ ((2 : ℝ)⁻¹) ^ (t * d) *
                (Real.exp (h * CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                  ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                    ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      -- Combine Steps A, B, C
      have hexp_exc : Real.exp (c * ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) ≤
          Real.exp (c * CS ^ 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) := by
        refine Real.exp_le_exp.2 ?_
        calc c * ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2
            ≤ c * (CS ^ 2 * ((X \ Y).card : ℝ)) := mul_le_mul_of_nonneg_left hZ_exc hc_pos.le
          _ ≤ c * (CS ^ 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg CS)) hc_pos.le
          _ = c * CS ^ 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) := by ring
      rw [hZ_split, mul_add, Real.exp_add]
      have hKF_nn : 0 ≤ (Kext P Dp rb bexp w * SCScores.labF P l uU) ^ h :=
        Real.rpow_nonneg (mul_nonneg hK0 hF0_pos.le) h
      calc (Kext P Dp rb bexp w * SCScores.labF P l uU) ^ h *
            (Real.exp (c * ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) *
              Real.exp (c * ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2))
          = ((Kext P Dp rb bexp w * SCScores.labF P l uU) ^ h *
              Real.exp (c * ∑ i ∈ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2)) *
            Real.exp (c * ∑ i ∈ X \ Y, SCScores.maZ X (SCScores.labCoef P l) uU i ^ 2) := by ring
        _ ≤ (Real.exp (h * CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
              avgSgnT (d := d) (fun ε =>
                ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                  ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) *
            Real.exp (c * CS ^ 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) :=
            mul_le_mul (hS1_K.trans hExc_avg) hexp_exc (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun ε _ =>
                mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) h)))
        _ = Real.exp ((c * CS ^ 2 + h * CE) *
              (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
            avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
            have hexp_mul :
                Real.exp (h * CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                  Real.exp (c * CS ^ 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) =
                Real.exp ((c * CS ^ 2 + h * CE) *
                  (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp_mul]
            ring
    -- Sum over `U ∈ (X \ Y).powerset` and absorb the `2^{#(X\Y)}` and `exp(M * #exc)` via damping
    have hcard_XY : ((X \ Y).card : ℝ) ≤ 1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) := by
      have hsub : X \ Y ⊆ (X \ ordRoots P w) ∪ (ordRoots P w \ Y) := fun i hi => by
        by_cases hord : i ∈ ordRoots P w
        · exact mem_union_right _ (mem_sdiff.2 ⟨hord, (mem_sdiff.1 hi).2⟩)
        · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, hord⟩)
      have hnat : (X \ Y).card ≤ nExc P w + (ordRoots P w \ Y).card := by
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have hn : nExc P w = (∑ k : Fin t, (excSlots P w k).card) + (X \ ordRoots P w).card := rfl
        omega
      have : ((X \ Y).card : ℝ) ≤ (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hpow2 : (((X \ Y).powerset.card : ℕ) : ℝ) ≤
        Real.exp (Real.log 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) := by
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      have h2eq : (2 : ℝ) ^ (X \ Y).card = Real.exp (Real.log 2 * ((X \ Y).card : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2eq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcard_XY (Real.log_nonneg (by norm_num)))
    have hsumU : ∑ U ∈ (X \ Y).powerset,
        (Kext P Dp rb bexp w * SCScores.labF P l (pinGlue Y (rootLabR P Qd w ρ x y) U)) ^ h *
          Real.exp (c * SCScores.hcZsq P l (pinGlue Y (rootLabR P Qd w ρ x y) U)) ≤
        Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
          avgSgnT (d := d) (fun ε =>
            ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
              ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
      calc ∑ U ∈ (X \ Y).powerset, _
          ≤ ∑ _U ∈ (X \ Y).powerset,
              Real.exp ((c * CS ^ 2 + h * CE) *
                  (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                avgSgnT (d := d) (fun ε =>
                  ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                    ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) :=
            sum_le_sum fun U hU => hperU U hU
        _ = (((X \ Y).powerset.card : ℕ) : ℝ) *
              (Real.exp ((c * CS ^ 2 + h * CE) *
                  (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                avgSgnT (d := d) (fun ε =>
                  ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                    ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (Real.log 2 * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
              (Real.exp ((c * CS ^ 2 + h * CE) *
                  (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
                avgSgnT (d := d) (fun ε =>
                  ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                    ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) :=
            mul_le_mul_of_nonneg_right hpow2 (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun ε _ =>
              mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) h)))
        _ = Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
              avgSgnT (d := d) (fun ε =>
                ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                  ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; simp only [M]; ring
    -- Split `bexp = bexp' + Δb` and cancel `exp(KM * R_t)` against `dampU Δb ^ h`
    have hnExc_bd := nExc_le_dampCharge P Dp (fun v => (hDp v).1) ((le_max_right _ _).trans hrb) w hlive
    have hR_nn : 0 ≤ P.dampCharge Dp rb t w := by
      unfold DirectedProblem.dampCharge
      refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
      have h1 : 0 ≤ P.chargeD Dp s u := by
        unfold DirectedProblem.chargeD
        cases P.run u with | none => exact le_rfl | some st => exact (hDp st.cur).1
      have h2 : 0 ≤ P.bareCloseInd (rb + 1) s u := by
        unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
      linarith
    have hM_le : M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) ≤
        KM + KM * P.dampCharge Dp rb t w := by
      have h1 : 1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ) ≤
          (1 + cExc d + CY) * (1 + P.dampCharge Dp rb t w) := by
        have : 0 ≤ 1 + P.dampCharge Dp rb t w := by linarith
        nlinarith [hnExc_bd, hYcard]
      calc M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))
          ≤ M * ((1 + cExc d + CY) * (1 + P.dampCharge Dp rb t w)) :=
            mul_le_mul_of_nonneg_left h1 hM_nn
        _ = KM + KM * P.dampCharge Dp rb t w := by simp only [KM]; ring
    have hU_bd : P.dampU Dp rb Δb t w ^ h ≤
        Real.exp (-(h * (Δb : ℝ) / 2) * P.dampCharge Dp rb t w) := by
      have hU0 : 0 ≤ P.dampU Dp rb Δb t w :=
        (dampU_antitone P (fun v => ⟨(hDp v).1, by linarith [(hDp v).2]⟩) le_rfl le_rfl t w).1
      have hUle := (P.dampU_bounds Dp hDp rb Δb w hlive).2
      calc P.dampU Dp rb Δb t w ^ h
          ≤ Real.exp (-(Δb : ℝ) * P.dampCharge Dp rb t w / 2) ^ h :=
            Real.rpow_le_rpow hU0 hUle hh0
        _ = Real.exp (-(h * (Δb : ℝ) / 2) * P.dampCharge Dp rb t w) := by
            rw [← Real.exp_mul]; congr 1; ring
    have havg_split : avgSgnT (d := d) (fun ε =>
          ‖Hlab P Dp rb bexp w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
            ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) =
        P.dampU Dp rb Δb t w ^ h * avgSgnT (d := d) (fun ε =>
          ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
            ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by
      unfold avgSgnT
      rw [Finset.mul_sum]
      refine sum_congr rfl fun ε _ => ?_
      dsimp only
      rw [hbexp_eq, norm_Hlab_bexp_add_rpow P hDp rb bexp' Δb w _ h]
      ring
    have hcancel : Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
        P.dampU Dp rb Δb t w ^ h ≤ Real.exp KM := by
      calc Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
            P.dampU Dp rb Δb t w ^ h
          ≤ Real.exp (KM + KM * P.dampCharge Dp rb t w) *
              Real.exp (-(h * (Δb : ℝ) / 2) * P.dampCharge Dp rb t w) :=
            mul_le_mul (Real.exp_le_exp.2 hM_le) hU_bd
              (Real.rpow_nonneg (dampU_antitone P (fun v => ⟨(hDp v).1, by linarith [(hDp v).2]⟩)
                le_rfl le_rfl t w).1 h) (Real.exp_pos _).le
        _ = Real.exp (KM + (KM - h * (Δb : ℝ) / 2) * P.dampCharge Dp rb t w) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp KM := Real.exp_le_exp.2 (by nlinarith)
    have havg_nn : 0 ≤ avgSgnT (d := d) (fun ε =>
        ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) :=
      sum_nonneg fun ε _ => mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) h)
    calc ∑ U ∈ (X \ Y).powerset, _
        ≤ Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
            (P.dampU Dp rb Δb t w ^ h * avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) := by
          rw [← havg_split]; exact hsumU
      _ = (Real.exp (M * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) *
            P.dampU Dp rb Δb t w ^ h) * avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h) := by ring
      _ ≤ Real.exp KM * _ := mul_le_mul_of_nonneg_right hcancel havg_nn
  -- Average over live words and priorities, apply `H_i4`, and absorb `exp KM` into `(2n+2)^C`
  have hsum_live : augLiveAt P Qd t (fun w ρ =>
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Ysel w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U)) ^ h *
            Real.exp (c * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (Ysel w) (rootLabR P Qd w ρ x y) U))) ≤
      Real.exp KM * augLiveAt P Qd t (fun w ρ => avgSgnT (d := d) (fun ε =>
        ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
          ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) := by
    unfold augLiveAt
    rw [Finset.mul_sum]
    refine sum_le_sum fun w _ => ?_
    split_ifs with hlive
    · have hm0 : 0 ≤ mass d t := by unfold mass; positivity
      calc mass d t * ∑ ρ, postW Qd w ρ * _
          ≤ mass d t * ∑ ρ, postW Qd w ρ * (Real.exp KM * avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ =>
              mul_le_mul_of_nonneg_left (hpt w hlive ρ) (postW_nonneg Qd w ρ)) hm0
        _ = Real.exp KM * (mass d t * ∑ ρ, postW Qd w ρ * avgSgnT (d := d) (fun ε =>
              ‖Hlab P Dp rb bexp' w (fun k s => slotLab Qd w ρ (x : ℂ) (y : ℂ) k s +
                ((τ * SCProb.sgn (ε k s) : ℝ) : ℂ))‖ ^ h)) := by
            rw [← mul_assoc (Real.exp KM), Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun ρ _ => by ring
    · simp
  have hI4_bd := hI4C V P Dp n hn hD t x y τ hx0' hx1' hy' hτ_pos.le (min_le_left _ _)
  have hbase_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hbase_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_le : Real.exp KM ≤ (2 * (n : ℝ) + 2) ^ (KM / Real.log 2) := by
    have h2eq : Real.exp KM = (2 : ℝ) ^ (KM / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      field_simp
    rw [h2eq]
    exact Real.rpow_le_rpow (by norm_num) hbase_ge2 (div_nonneg hKM_nn hlog2_pos.le)
  calc augLiveAt P Qd t _
      ≤ Real.exp KM * (2 * (n : ℝ) + 2) ^ C₄ :=
        hsum_live.trans (mul_le_mul_of_nonneg_left hI4_bd (Real.exp_pos _).le)
    _ ≤ (2 * (n : ℝ) + 2) ^ (KM / Real.log 2) * (2 * (n : ℝ) + 2) ^ C₄ :=
        mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hbase_pos.le C₄)
    _ = (2 * (n : ℝ) + 2) ^ (KM / Real.log 2 + C₄) := by
        rw [← Real.rpow_add hbase_pos]

end I6R

namespace N

open Finset AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[I6R]** (`SCInterpNodes.lean:86`, verbatim frozen type; `proof/interpolation.md:104–114`). -/
theorem i6_rect_proof {m : ℕ} (Qd : Quadrature d m) (H_i4 : I4Stmt d Qd) (H_exc : ExcStmt d)
    (H_gen : GenStmt d Qd) (H_score : SCScores.LabScoreStmt d) : I6RStmt d Qd := by
  have _ := H_gen
  exact I6R.i6_rect_main hd Qd H_i4 H_exc H_score

end N
end SCInterp
end CritFPTAS
