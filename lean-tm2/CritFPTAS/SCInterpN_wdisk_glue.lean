import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[WDISK]` (`wdisk_glue`): endpoint disk half of (I2)

Proves `CritFPTAS.SCInterp.N.wdisk_glue_proof` (`SCInterpNodes.lean:119`, `interpolation.md:134`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

section helpers

private lemma dampStep_add {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (Dp : V → ℝ) (rb b₁ b₂ t : ℕ) (w : Word d t) (ℓ : Letter d) :
    P.dampStep Dp rb (b₁ + b₂) t w ℓ =
      P.dampStep Dp rb b₁ t w ℓ * P.dampStep Dp rb b₂ t w ℓ := by
  unfold DirectedProblem.dampStep
  cases P.run w with
  | none => simp
  | some st =>
    simp only
    split_ifs <;> simp only [pow_add] <;> ring

private lemma dampU_add {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (Dp : V → ℝ) (rb b₁ b₂ : ℕ) : ∀ (t : ℕ) (w : Word d t),
    P.dampU Dp rb (b₁ + b₂) t w = P.dampU Dp rb b₁ t w * P.dampU Dp rb b₂ t w
  | 0, _ => by simp [DirectedProblem.dampU, Dw]
  | t + 1, w => by
    have ih := dampU_add P Dp rb b₁ b₂ t (Fin.tail w)
    simp only [DirectedProblem.dampU, Dw] at ih ⊢
    rw [ih, dampStep_add]
    ring

private lemma Kext_add {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (Dp : V → ℝ) (rb b₁ b₂ : ℕ) {t : ℕ} (w : Word d t) :
    Kext P Dp rb (b₁ + b₂) w = P.dampU Dp rb b₂ t w * Kext P Dp rb b₁ w := by
  unfold Kext
  rw [dampU_add]
  ring

private lemma dampCharge_nonneg {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb t : ℕ) (w : Word d t) :
    0 ≤ P.dampCharge Dp rb t w := by
  unfold DirectedProblem.dampCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  have h1 : 0 ≤ P.chargeD Dp s u := by
    unfold DirectedProblem.chargeD
    split
    · exact hDp _
    · exact le_rfl
  have h2 : 0 ≤ P.bareCloseInd (rb + 1) s u := by
    unfold DirectedProblem.bareCloseInd
    split_ifs <;> norm_num
  linarith

private lemma Kext_nonneg_of_live {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    0 ≤ Kext P Dp rb bexp w := by
  unfold Kext
  have hU : 0 ≤ P.dampU Dp rb bexp t w :=
    le_trans (Real.rpow_nonneg (by norm_num) _) (P.dampU_bounds Dp hDp rb bexp w hw).1
  have hq : 0 < qd d := qd_pos hd
  have hZ1 : 0 ≤ Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) :=
    (Z_pos (lamc_pos hd).le _).le
  have hZ2 : 0 ≤ Z P.G (lamc d) P.S := (Z_pos (lamc_pos hd).le _).le
  exact mul_nonneg (mul_nonneg hU (pow_nonneg (inv_nonneg.2 hq.le) t)) (div_nonneg hZ1 hZ2)

private lemma rootLabR_one_one_mem {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {i : V} (hi : i ∈ ordRoots P w) :
    0 ≤ rootLabR P Qd w ρ 1 1 i ∧ rootLabR P Qd w ρ 1 1 i ≤ 1 := by
  have hac : addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
  have hsum : dirD P Qd w ρ i + dirE P Qd w ρ i =
      (∑ k : Fin t, ∑ s ∈ slotsTo P w k i, markOf (letterAt w k) s) -
        (addrCount P w i : ℝ) * p0 d := by
    unfold dirD dirE addrCount dirDs dirEs
    rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ((slotsTo P w k i).card : ℝ) * (Qd.node (ρ (Fin.rev k)) - p0 d) =
        ∑ _s ∈ slotsTo P w k i, (Qd.node (ρ (Fin.rev k)) - p0 d) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hconst2 : ((slotsTo P w k i).card : ℝ) * p0 d =
        ∑ _s ∈ slotsTo P w k i, p0 d := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hconst2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hval : rootLabR P Qd w ρ 1 1 i =
      ∑ k : Fin t, ∑ s ∈ slotsTo P w k i, markOf (letterAt w k) s := by
    unfold rootLabR
    rw [one_mul, one_mul, add_assoc, hsum, hac, Nat.cast_one, one_mul]
    ring
  rw [hval]
  constructor
  · refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun s _ => ?_
    unfold markOf; split_ifs <;> norm_num
  · calc ∑ k : Fin t, ∑ s ∈ slotsTo P w k i, markOf (letterAt w k) s
        ≤ ∑ k : Fin t, ∑ _s ∈ slotsTo P w k i, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => by
            unfold markOf; split_ifs <;> norm_num
      _ = (addrCount P w i : ℝ) := by
          unfold addrCount
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp
      _ = 1 := by rw [hac, Nat.cast_one]

private lemma labF_nonneg_of_cube {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) :
    0 ≤ SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hlam : 0 < lamc d := lamc_pos hd
  have hq0 : 0 < qd d := qd_pos hd
  have hX : ∀ (J : Finset V) (i : V), -1 ≤ Xsp (d := d) J (some i) := by
    intro J i
    have e : Xsp (d := d) J (some i) = (1 - (if i ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl
    rw [e]
    split_ifs
    · simp
    · have : (0 : ℝ) ≤ (1 - 0) / qd d := by rw [sub_zero]; positivity
      linarith
  refine div_nonneg (Finset.sum_nonneg fun J _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => hlam.le)
    (Finset.prod_nonneg fun i hi => ?_))
    (SCClock.Zw_pos (fun _ => hlam.le) _).le
  obtain ⟨hu0, hu1⟩ := hu i hi
  have := mul_le_mul_of_nonneg_left (hX J i) hu0
  nlinarith

private lemma hcZsq_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) :
    0 ≤ SCScores.hcZsq P l u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma ordSep_congr {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    ordSep P w = ordSep P w' := by
  unfold ordSep
  rw [ordRoots_congr P h, barePath_congr P h]

private lemma card_sdiff_ordSep_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    ((SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card : ℝ) ≤
      (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ) := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ ordSep P w ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w) ∪ (ordRoots P w \ ordSep P w) := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    by_cases h : v ∈ ordRoots P w
    · exact Or.inr ⟨h, hv.2⟩
    · exact Or.inl ⟨hv.1, h⟩
  have h1 : (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card ≤
      (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card +
        (ordRoots P w \ ordSep P w).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤ nExc P w :=
    Nat.le_add_left _ _
  have h3 : (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card ≤
      nExc P w + (ordRoots P w \ ordSep P w).card :=
    h1.trans (Nat.add_le_add_right h2 _)
  exact_mod_cast h3

private lemma holderConjugate_half {s : ℝ} (hs2 : 2 < s) :
    (s / 2).HolderConjugate (s / (s - 2)) := by
  rw [Real.holderConjugate_iff]
  have hs0 : s ≠ 0 := by linarith
  have hsm : s - 2 ≠ 0 := by linarith
  refine ⟨by linarith, ?_⟩
  field_simp
  ring

private lemma inner_holder {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {s c_i6 η : ℝ} (hs2 : 2 < s) (hη : (s / 2) * η ≤ c_i6)
    (a b : ι → ℝ) (ha : ∀ u ∈ S, 0 ≤ a u) (hb : ∀ u ∈ S, 0 ≤ b u) :
    ∑ u ∈ S, a u ^ 2 * Real.exp (η * b u) ≤
      (S.card : ℝ) * (∑ u ∈ S, a u ^ s * Real.exp (c_i6 * b u)) ^ (2 / s) := by
  have hpq := holderConjugate_half hs2
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 2 := by linarith
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S)
    (f := fun u => a u ^ 2 * Real.exp (η * b u)) (g := fun _ => (1 : ℝ)) hpq
    (fun u _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hH
  have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.2 hS
  have hq_inv : 1 / (s / (s - 2)) = (s - 2) / s := by field_simp
  have hp_inv : 1 / (s / 2) = 2 / s := by field_simp
  have hq_le : (S.card : ℝ) ^ (1 / (s / (s - 2))) ≤ (S.card : ℝ) := by
    rw [hq_inv]
    calc (S.card : ℝ) ^ ((s - 2) / s) ≤ (S.card : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hcard1 (by rw [div_le_one hs0]; linarith)
      _ = (S.card : ℝ) := Real.rpow_one _
  have hsum_le : ∑ u ∈ S, (a u ^ 2 * Real.exp (η * b u)) ^ (s / 2) ≤
      ∑ u ∈ S, a u ^ s * Real.exp (c_i6 * b u) := by
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le,
      ← Real.rpow_natCast (a u) 2, ← Real.rpow_mul (ha u hu), ← Real.exp_mul]
    have h2s : ((2 : ℕ) : ℝ) * (s / 2) = s := by push_cast; ring
    rw [h2s]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (ha u hu) s)
    have hmul : η * b u * (s / 2) = ((s / 2) * η) * b u := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hη (hb u hu)
  have hsum_nn : 0 ≤ ∑ u ∈ S, (a u ^ 2 * Real.exp (η * b u)) ^ (s / 2) :=
    Finset.sum_nonneg fun u _ => Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) _
  have hp_le : (∑ u ∈ S, (a u ^ 2 * Real.exp (η * b u)) ^ (s / 2)) ^ (1 / (s / 2)) ≤
      (∑ u ∈ S, a u ^ s * Real.exp (c_i6 * b u)) ^ (2 / s) := by
    rw [hp_inv]
    exact Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
  calc ∑ u ∈ S, a u ^ 2 * Real.exp (η * b u)
      ≤ (∑ u ∈ S, (a u ^ 2 * Real.exp (η * b u)) ^ (s / 2)) ^ (1 / (s / 2)) *
          (S.card : ℝ) ^ (1 / (s / (s - 2))) := hH
    _ ≤ (∑ u ∈ S, a u ^ s * Real.exp (c_i6 * b u)) ^ (2 / s) * (S.card : ℝ) :=
        mul_le_mul hp_le hq_le (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (hsum_nn.trans hsum_le) _)
    _ = (S.card : ℝ) * (∑ u ∈ S, a u ^ s * Real.exp (c_i6 * b u)) ^ (2 / s) := mul_comm _ _

private lemma weighted_holder {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑ x, μ x * (f x * g x) ≤
      (∑ x, μ x * f x ^ p) ^ (1 / p) * (∑ x, μ x * g x ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun x => μ x ^ (1 / p) * f x) (g := fun x => μ x ^ (1 / q) * g x) hpq
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hμ x) _) (hf x))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hμ x) _) (hg x))
  have e1 : ∀ x, (μ x ^ (1 / p) * f x) * (μ x ^ (1 / q) * g x) = μ x * (f x * g x) := fun x => by
    have hm : μ x ^ (1 / p) * μ x ^ (1 / q) = μ x := by
      rw [← Real.rpow_add' (hμ x) (by rw [hinv]; norm_num), hinv, Real.rpow_one]
    calc (μ x ^ (1 / p) * f x) * (μ x ^ (1 / q) * g x)
        = (μ x ^ (1 / p) * μ x ^ (1 / q)) * (f x * g x) := by ring
      _ = μ x * (f x * g x) := by rw [hm]
  have e2 : ∀ x, (μ x ^ (1 / p) * f x) ^ p = μ x * f x ^ p := fun x => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ x) _) (hf x), ← Real.rpow_mul (hμ x),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have e3 : ∀ x, (μ x ^ (1 / q) * g x) ^ q = μ x * g x ^ q := fun x => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ x) _) (hg x), ← Real.rpow_mul (hμ x),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  simp only [e1, e2, e3] at hH
  exact hH

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  have h0 : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
  nlinarith

private lemma two_mul_exp_le_rpow {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (n : ℕ) :
    2 * Real.exp K₀ ≤ (2 * (n : ℝ) + 2) ^ (1 + 2 * K₀) := by
  have hexp : Real.exp K₀ ≤ (2 : ℝ) ^ (2 * K₀) := by
    have h1 : Real.exp K₀ = (Real.exp 1) ^ K₀ := by
      rw [← Real.exp_mul, one_mul]
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1]
    calc (Real.exp 1) ^ K₀ ≤ (4 : ℝ) ^ K₀ := Real.rpow_le_rpow (Real.exp_pos _).le exp_one_le_four hK₀
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ K₀ := by rw [h2]
      _ = (2 : ℝ) ^ (2 * K₀) := by rw [← Real.rpow_mul (by norm_num)]
  have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc 2 * Real.exp K₀ ≤ (2 : ℝ) * (2 : ℝ) ^ (2 * K₀) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * K₀) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ (1 + 2 * K₀) := by rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 * (n : ℝ) + 2) ^ (1 + 2 * K₀) := Real.rpow_le_rpow (by norm_num) h2n (by linarith)

end helpers

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[WDISK-GLUE]** (`interpolation.md:134`). -/
theorem wdisk_glue_proof {m : ℕ} (Qd : Quadrature d m) (H_disk : DiskStmt d Qd)
    (H_i6m : I6MStmt d Qd) (H_cnt : ExcCountStmt d) : WDiskStmt d Qd := by
  obtain ⟨cZ, C₁, CE, rr, hcZ, hrr, hDisk⟩ := H_disk
  obtain ⟨s, c_i6, hs2, hc_i6, hI6m⟩ := H_i6m
  obtain ⟨r₀, Ccnt, hCcnt, hCnt⟩ := H_cnt
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 2 := by linarith
  set η : ℝ := min (2 * c_i6 / s) ((s - 2) * cZ / s) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_i6 : (s / 2) * η ≤ c_i6 := by
    have h1 : η ≤ 2 * c_i6 / s := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s / 2)
    have h3 : s / 2 * (2 * c_i6 / s) = c_i6 := by field_simp
    linarith
  have hη_Z : (s / (s - 2)) * η ≤ cZ := by
    have h1 : η ≤ (s - 2) * cZ / s := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s / (s - 2))
    have h3 : s / (s - 2) * ((s - 2) * cZ / s) = cZ := by field_simp
    linarith
  set r : ℝ := rr η with hr_def
  have hr : 0 < r := hrr η hη
  set c : ℝ := min (r / 3) 1 with hc_def
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  obtain ⟨rb₁, hrb₁⟩ := hI6m Ccnt hCcnt
  set CE' : ℝ := max CE 0 with hCE'_def
  have hCE'0 : 0 ≤ CE' := le_max_right _ _
  set K₀ : ℝ := CE' * (1 + 2 * Ccnt) + 2 * Ccnt with hK₀_def
  have hK₀ : 0 ≤ K₀ := by positivity
  set Δ : ℕ := Nat.ceil K₀ with hΔ_def
  have hK₀Δ : K₀ ≤ (Δ : ℝ) := Nat.le_ceil K₀
  refine ⟨c, hc, max r₀ rb₁, fun rb hrb => ?_⟩
  have hrb_r₀ : r₀ ≤ rb := le_trans (le_max_left _ _) hrb
  have hrb_rb₁ : rb₁ ≤ rb := le_trans (le_max_right _ _) hrb
  obtain ⟨bexp₁, hbexp₁⟩ := hrb₁ rb hrb_rb₁
  obtain ⟨C_i6, hC_i6⟩ := hbexp₁ bexp₁ le_rfl
  refine ⟨bexp₁ + Δ, fun bexp hbexp => ?_⟩
  set C : ℝ := ((1 + 2 * K₀) + C_i6 * (2 / s) + C₁ * ((s - 2) / s)) / 2 with hC_def
  refine ⟨C, fun V _ _ P Dp n hn hD t y hy => ?_⟩
  have hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := fun v => P.sdl_sandwich_bounds hD v
  have hy2 : ‖y‖ ^ 2 ≤ 1 + r := by
    have hc1 : c ≤ 1 := min_le_right _ _
    have hcr : c ≤ r / 3 := min_le_left _ _
    have hny : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  obtain ⟨Z, hZ, hDisk_t⟩ := hDisk V P n hn t
  have hYsel : YselOK P Dp rb Ccnt (fun w : Word d t => ordSep P w) :=
    ⟨fun w w' h => ordSep_congr P h, fun w hw =>
      ⟨ordSep_subset P w, (hCnt V P Dp (fun v => (hDp v).1) rb hrb_r₀ t w hw).2⟩⟩
  have hI6m_t := hC_i6 V P Dp n hn hD t (fun w => ordSep P w) hYsel
  -- Step 1: rewrite LHS via `evalC2_Hpoly` and apply `H_disk`.
  have hlhs : augLiveSum P Qd (fun t w ρ => ‖evalC2 1 y (Hpoly P Qd Dp rb bexp t w ρ)‖ ^ 2) t =
      augLiveAt P Qd t (fun w ρ => ‖Hlab P Dp rb bexp w (slotLab Qd w ρ 1 y)‖ ^ 2) := by
    rw [augLiveSum_eq]
    unfold augLiveAt
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      dsimp only
      rw [evalC2_Hpoly]
    · rfl
  rw [hlhs]
  have hstep1 := hDisk_t Dp rb bexp hDp η hη y hy2
  -- Step 2: split `bexp = bexp₁ + b₂` with `Δ ≤ b₂`, bound each live `(w, ρ)` term via inner Hölder + damping.
  set b₂ : ℕ := bexp - bexp₁ with hb₂_def
  have hbexp_eq : bexp = bexp₁ + b₂ := by omega
  have hΔb₂ : Δ ≤ b₂ := by omega
  set M : Word d t → (Fin t → Fin m) → ℝ := fun w ρ =>
    ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
      (Kext P Dp rb bexp₁ w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ s *
        Real.exp (c_i6 * SCScores.hcZsq P (SCGreen.barePath P w)
          (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) with hM_def
  have hM_nn : ∀ w ρ, P.live w → 0 ≤ M w ρ := fun w ρ hw => by
    refine Finset.sum_nonneg fun U _ => mul_nonneg (Real.rpow_nonneg ?_ s) (Real.exp_pos _).le
    refine mul_nonneg (Kext_nonneg_of_live hd P Dp hDp rb bexp₁ w hw) ?_
    refine labF_nonneg_of_cube hd P (SCGreen.barePath P w) ?_
    exact pinGlue_mem_cube _ _ _ _ fun i hi =>
      rootLabR_one_one_mem P Qd w ρ (ordSep_subset P w hi)
  have hpt : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
      Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
            (2 * Real.exp (η * (Z w + SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)))) ≤
      (2 * Real.exp K₀) * (M w ρ ^ (2 / s) * Real.exp (η * Z w)) := by
    intro w ρ hw
    set Sw := (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset with hSw_def
    have hSw_ne : Sw.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
    set R := P.dampCharge Dp rb t w with hR_def
    have hR0 : 0 ≤ R := dampCharge_nonneg P Dp (fun v => (hDp v).1) rb t w
    have hcnt := hCnt V P Dp (fun v => (hDp v).1) rb hrb_r₀ t w hw
    -- Pull `2`, `dampU b₂ ^ 2`, and `exp (η * Z w)` out of the `U`-sum.
    have hpull : ∑ U ∈ Sw,
          (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
            (2 * Real.exp (η * (Z w + SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)))) =
        2 * P.dampU Dp rb b₂ t w ^ 2 * Real.exp (η * Z w) *
          ∑ U ∈ Sw,
            (Kext P Dp rb bexp₁ w * SCScores.labF P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
              Real.exp (η * SCScores.hcZsq P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [hbexp_eq, Kext_add, mul_add, Real.exp_add]
      ring
    -- Apply inner Hölder on `U ∈ Sw`.
    have hIn : ∑ U ∈ Sw,
          (Kext P Dp rb bexp₁ w * SCScores.labF P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
            Real.exp (η * SCScores.hcZsq P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ≤
        (Sw.card : ℝ) * M w ρ ^ (2 / s) :=
      inner_holder Sw hSw_ne hs2 hη_i6
        (fun U => Kext P Dp rb bexp₁ w * SCScores.labF P (SCGreen.barePath P w)
          (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U))
        (fun U => SCScores.hcZsq P (SCGreen.barePath P w)
          (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U))
        (fun U _ => mul_nonneg (Kext_nonneg_of_live hd P Dp hDp rb bexp₁ w hw)
          (labF_nonneg_of_cube hd P _ (pinGlue_mem_cube _ _ _ _ fun i hi =>
            rootLabR_one_one_mem P Qd w ρ (ordSep_subset P w hi))))
        (fun U _ => hcZsq_nonneg P _ _)
    -- Absorb `exp (CE * E)` and `Sw.card` into `dampU b₂ ^ 2`.
    have hE_le : CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ)) ≤
        CE' * (1 + 2 * Ccnt) * (1 + R) := by
      have hEnn : 0 ≤ 1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ) :=
        add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hE1 : 1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ) ≤
          (1 + 2 * Ccnt) * (1 + R) := by nlinarith [hcnt.1, hcnt.2]
      calc CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))
          ≤ CE' * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hEnn
        _ ≤ CE' * ((1 + 2 * Ccnt) * (1 + R)) := mul_le_mul_of_nonneg_left hE1 hCE'0
        _ = CE' * (1 + 2 * Ccnt) * (1 + R) := by ring
    have hSw_le : (Sw.card : ℝ) ≤ Real.exp (2 * Ccnt * (1 + R)) := by
      rw [hSw_def, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hk : ((SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card : ℝ) ≤
          2 * Ccnt * (1 + R) := by
        linarith [card_sdiff_ordSep_le P w, hcnt.1, hcnt.2]
      calc (2 : ℝ) ^ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card
          ≤ (Real.exp 1) ^ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card :=
            pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card : ℝ) := by
            rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (2 * Ccnt * (1 + R)) := Real.exp_le_exp.2 hk
    have hU2_le : P.dampU Dp rb b₂ t w ^ 2 ≤ Real.exp (-K₀ * R) := by
      obtain ⟨hUl, hUu⟩ := P.dampU_bounds Dp hDp rb b₂ w hw
      have hU0 : 0 ≤ P.dampU Dp rb b₂ t w :=
        le_trans (Real.rpow_nonneg (by norm_num) _) hUl
      have hK₀b₂ : K₀ ≤ (b₂ : ℝ) := hK₀Δ.trans (by exact_mod_cast hΔb₂)
      calc P.dampU Dp rb b₂ t w ^ 2
          ≤ Real.exp (-(b₂ : ℝ) * R / 2) ^ 2 := pow_le_pow_left₀ hU0 hUu 2
        _ = Real.exp (-(b₂ : ℝ) * R) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-K₀ * R) := Real.exp_le_exp.2 (by nlinarith)
    have habsorb : Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
          (Sw.card : ℝ) * P.dampU Dp rb b₂ t w ^ 2 ≤ Real.exp K₀ := by
      have h1 := mul_le_mul (Real.exp_le_exp.2 hE_le) hSw_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      have h2 := mul_le_mul h1 hU2_le (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      refine h2.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hK₀_def]
      ring
    rw [hpull]
    calc Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
            (2 * P.dampU Dp rb b₂ t w ^ 2 * Real.exp (η * Z w) *
              ∑ U ∈ Sw, (Kext P Dp rb bexp₁ w * SCScores.labF P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
                Real.exp (η * SCScores.hcZsq P (SCGreen.barePath P w)
                  (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)))
        ≤ Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
            (2 * P.dampU Dp rb b₂ t w ^ 2 * Real.exp (η * Z w) * ((Sw.card : ℝ) * M w ρ ^ (2 / s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hIn (by positivity)) (Real.exp_pos _).le
      _ = (Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
            (Sw.card : ℝ) * P.dampU Dp rb b₂ t w ^ 2) *
            (2 * (M w ρ ^ (2 / s) * Real.exp (η * Z w))) := by ring
      _ ≤ Real.exp K₀ * (2 * (M w ρ ^ (2 / s) * Real.exp (η * Z w))) :=
          mul_le_mul_of_nonneg_right habsorb
            (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (hM_nn w ρ hw) _) (Real.exp_pos _).le))
      _ = (2 * Real.exp K₀) * (M w ρ ^ (2 / s) * Real.exp (η * Z w)) := by ring
  -- Step 3: apply `hpt` inside `augLiveAt`, then outer weighted Hölder on `(w, ρ)`.
  have hstep2 : augLiveAt P Qd t (fun w ρ =>
        Real.exp (CE * (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
          ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
            (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
              (2 * Real.exp (η * (Z w + SCScores.hcZsq P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U))))) ≤
      (2 * Real.exp K₀) * augLiveAt P Qd t (fun w ρ => M w ρ ^ (2 / s) * Real.exp (η * Z w)) := by
    unfold augLiveAt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · have hm0 : 0 ≤ mass d t := by unfold mass; positivity
      rw [← mul_assoc, mul_comm (2 * Real.exp K₀) (mass d t), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ => ?_
      dsimp only
      exact (mul_le_mul_of_nonneg_left (hpt w ρ hw) (postW_nonneg Qd w ρ)).trans_eq (by ring)
    · rw [mul_zero]
  -- Outer weighted Hölder on `Word d t × (Fin t → Fin m)`.
  classical
  set μ : Word d t × (Fin t → Fin m) → ℝ := fun x =>
    if P.live x.1 then mass d t * postW Qd x.1 x.2 else 0 with hμ_def
  have hμ_nn : ∀ x, 0 ≤ μ x := fun x => by
    unfold μ
    split_ifs
    · exact mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd x.1 x.2)
    · exact le_rfl
  have haug_eq : ∀ g : Word d t → (Fin t → Fin m) → ℝ,
      augLiveAt P Qd t g = ∑ x : Word d t × (Fin t → Fin m), μ x * g x.1 x.2 := by
    intro g
    rw [Fintype.sum_prod_type]
    unfold augLiveAt
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold μ
    by_cases hw : P.live w
    · simp only [hw, if_true, Finset.mul_sum, mul_assoc]
    · simp only [hw, if_false, zero_mul, Finset.sum_const_zero]
  set fH : Word d t × (Fin t → Fin m) → ℝ := fun x =>
    if P.live x.1 then M x.1 x.2 ^ (2 / s) else 0 with hfH_def
  set gH : Word d t × (Fin t → Fin m) → ℝ := fun x => Real.exp (η * Z x.1) with hgH_def
  have hfH_nn : ∀ x, 0 ≤ fH x := fun x => by
    unfold fH; split_ifs with hw
    · exact Real.rpow_nonneg (hM_nn x.1 x.2 hw) _
    · exact le_rfl
  have hgH_nn : ∀ x, 0 ≤ gH x := fun x => (Real.exp_pos _).le
  have hOuter := weighted_holder μ fH gH hμ_nn hfH_nn hgH_nn (holderConjugate_half hs2)
  have hOuter_lhs : augLiveAt P Qd t (fun w ρ => M w ρ ^ (2 / s) * Real.exp (η * Z w)) =
      ∑ x, μ x * (fH x * gH x) := by
    rw [haug_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold μ fH gH
    split_ifs <;> simp
  have hOuter_f : ∑ x, μ x * fH x ^ (s / 2) = augLiveAt P Qd t M := by
    rw [haug_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold μ fH
    split_ifs with hw
    · congr 1
      rw [← Real.rpow_mul (hM_nn x.1 x.2 hw)]
      have : 2 / s * (s / 2) = 1 := by field_simp
      rw [this, Real.rpow_one]
    · simp
  have hOuter_g : ∑ x, μ x * gH x ^ (s / (s - 2)) ≤ (2 * (n : ℝ) + 2) ^ C₁ := by
    rw [Fintype.sum_prod_type]
    calc ∑ w : Word d t, ∑ ρ : Fin t → Fin m, μ (w, ρ) * gH (w, ρ) ^ (s / (s - 2))
        ≤ ∑ w : Word d t, ∑ ρ : Fin t → Fin m, μ (w, ρ) * Real.exp (cZ * Z w) := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left ?_ (hμ_nn (w, ρ))
          unfold gH
          rw [← Real.exp_mul]
          refine Real.exp_le_exp.2 ?_
          have hZ0 : 0 ≤ Z w := by linarith [hZ.1 w]
          have hmul : η * Z w * (s / (s - 2)) = (s / (s - 2) * η) * Z w := by ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hη_Z hZ0
      _ = ∑ w : Word d t, if P.live w then mass d t * Real.exp (cZ * Z w) else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold μ
          split_ifs with hw
          · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, postW_sum Qd hd w, one_mul]
          · simp
      _ ≤ ∑ w : Word d t, mass d t * Real.exp (cZ * Z w) := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by unfold mass; positivity) (Real.exp_pos _).le
      _ ≤ (2 * (n : ℝ) + 2) ^ C₁ := hZ.2
  have hBpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hp_inv : 1 / (s / 2) = 2 / s := by field_simp
  have hq_inv : 1 / (s / (s - 2)) = (s - 2) / s := by field_simp
  have hF_bd : (∑ x, μ x * fH x ^ (s / 2)) ^ (1 / (s / 2)) ≤
      (2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) := by
    have hMsum_nn : 0 ≤ augLiveAt P Qd t M := by
      rw [← hOuter_f]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ_nn x) (Real.rpow_nonneg (hfH_nn x) _)
    rw [hOuter_f, hp_inv]
    calc (augLiveAt P Qd t M) ^ (2 / s)
        ≤ ((2 * (n : ℝ) + 2) ^ C_i6) ^ (2 / s) :=
          Real.rpow_le_rpow hMsum_nn hI6m_t (by positivity)
      _ = (2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) := by rw [← Real.rpow_mul hBpos.le]
  have hG_bd : (∑ x, μ x * gH x ^ (s / (s - 2))) ^ (1 / (s / (s - 2))) ≤
      (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s)) := by
    rw [hq_inv]
    calc (∑ x, μ x * gH x ^ (s / (s - 2))) ^ ((s - 2) / s)
        ≤ ((2 * (n : ℝ) + 2) ^ C₁) ^ ((s - 2) / s) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
            mul_nonneg (hμ_nn x) (Real.rpow_nonneg (hgH_nn x) _)) hOuter_g (by positivity)
      _ = (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s)) := by rw [← Real.rpow_mul hBpos.le]
  have hstep3 : augLiveAt P Qd t (fun w ρ => M w ρ ^ (2 / s) * Real.exp (η * Z w)) ≤
      (2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) * (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s)) := by
    rw [hOuter_lhs]
    exact hOuter.trans (mul_le_mul hF_bd hG_bd
      (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hμ_nn x) (Real.rpow_nonneg (hgH_nn x) _)) _)
      (Real.rpow_nonneg hBpos.le _))
  -- Step 4: combine all bounds into `((2n+2)^C)^2`.
  have hfinal : (2 * Real.exp K₀) *
        ((2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) * (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s))) ≤
      ((2 * (n : ℝ) + 2) ^ C) ^ 2 := by
    calc (2 * Real.exp K₀) *
            ((2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) * (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s)))
        ≤ (2 * (n : ℝ) + 2) ^ (1 + 2 * K₀) *
            ((2 * (n : ℝ) + 2) ^ (C_i6 * (2 / s)) * (2 * (n : ℝ) + 2) ^ (C₁ * ((s - 2) / s))) :=
          mul_le_mul_of_nonneg_right (two_mul_exp_le_rpow hK₀ n)
            (mul_nonneg (Real.rpow_nonneg hBpos.le _) (Real.rpow_nonneg hBpos.le _))
      _ = (2 * (n : ℝ) + 2) ^ (1 + 2 * K₀ + C_i6 * (2 / s) + C₁ * ((s - 2) / s)) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          congr 1; ring
      _ = (2 * (n : ℝ) + 2) ^ (C * 2) := by
          congr 1; rw [hC_def]; ring
      _ = ((2 * (n : ℝ) + 2) ^ C) ^ 2 := by
          rw [Real.rpow_mul hBpos.le, ← Real.rpow_natCast]; norm_num
  exact hstep1.trans (hstep2.trans
    ((mul_le_mul_of_nonneg_left hstep3 (by positivity)).trans hfinal))

end N
end SCInterp
end CritFPTAS
