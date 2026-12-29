import CritFPTAS.SCClkHardLib
import CritFPTAS.SCClockEst
import CritFPTAS.SCClkRowsRd
import CritFPTAS.scclkrowsFinal

/-!
# CLOCKS-HARD node `c38_row` (proof; obligation `scclkhard`)

Proves `SCClkHard.C38RowStmt d` (`SCClkHardDefs.lean:358`, `SCClkHardNodes.lean:109`,
`paper/parts/hard.tex:66`), providing `N.c38_row` (`PlanSig.c38_row`) and `c38_row_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-! ## Elementary hard-core expectation and covariance helpers -/

section hc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `hcE` depends only on values on `indepSets G T` (`SCClockHC.lean:39`). -/
theorem c38_row_hcE_congr_fun {b : V → ℝ} {T : Finset V} {f₁ f₂ : Finset V → ℝ}
    (h : ∀ J ∈ indepSets G T, f₁ J = f₂ J) :
    SCClock.hcE G b T f₁ = SCClock.hcE G b T f₂ := by
  unfold SCClock.hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [h J hJ]

/-- `hcCov` depends only on values of its first argument on `indepSets G T` (`SCClockHC.lean:49`). -/
theorem c38_row_hcCov_congr_left {b : V → ℝ} {T : Finset V} {f₁ f₂ g : Finset V → ℝ}
    (h : ∀ J ∈ indepSets G T, f₁ J = f₂ J) :
    SCClock.hcCov G b T f₁ g = SCClock.hcCov G b T f₂ g := by
  unfold SCClock.hcCov
  rw [c38_row_hcE_congr_fun (fun J hJ => by rw [h J hJ]), c38_row_hcE_congr_fun h]

/-- `hcCov` with zero in the first argument vanishes (`SCClockHC.lean:49`). -/
theorem c38_row_hcCov_zero_left (b : V → ℝ) (T : Finset V) (g : Finset V → ℝ) :
    SCClock.hcCov G b T (fun _ => 0) g = 0 := by
  unfold SCClock.hcCov SCClock.hcE
  simp

/-- Finite-sum linearity of `hcE` (`SCClockHC.lean:39`). -/
theorem c38_row_hcE_sum {ι : Type*} (s : Finset ι) (b : V → ℝ) (T : Finset V)
    (F : ι → Finset V → ℝ) :
    SCClock.hcE G b T (fun J => ∑ a ∈ s, F a J) = ∑ a ∈ s, SCClock.hcE G b T (F a) := by
  unfold SCClock.hcE
  rw [← sum_div]
  congr 1
  calc ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ∑ a ∈ s, F a J
      = ∑ J ∈ indepSets G T, ∑ a ∈ s, (∏ v ∈ J, b v) * F a J :=
          sum_congr rfl fun J _ => mul_sum _ _ _
    _ = ∑ a ∈ s, ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * F a J := sum_comm

/-- Scalar linearity of `hcE` (`SCClockHC.lean:39`). -/
theorem c38_row_hcE_const_mul (b : V → ℝ) (T : Finset V) (c : ℝ) (f : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => c * f J) = c * SCClock.hcE G b T f := by
  unfold SCClock.hcE
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun J _ => by ring

/-- Subtraction linearity of `hcE` (`SCClockHC.lean:39`). -/
theorem c38_row_hcE_sub (b : V → ℝ) (T : Finset V) (f₁ f₂ : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => f₁ J - f₂ J) = SCClock.hcE G b T f₁ - SCClock.hcE G b T f₂ := by
  unfold SCClock.hcE
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun J _ => by ring

/-- Linearity of `hcCov` in a finite linear combination in the first argument (`SCClockHC.lean:49`). -/
theorem c38_row_hcCov_sum_left {ι : Type*} (s : Finset ι) (b : V → ℝ) (T : Finset V)
    (c : ι → ℝ) (F : ι → Finset V → ℝ) (g : Finset V → ℝ) :
    SCClock.hcCov G b T (fun J => ∑ a ∈ s, c a * F a J) g =
      ∑ a ∈ s, c a * SCClock.hcCov G b T (F a) g := by
  unfold SCClock.hcCov
  have h1 : (fun J => (∑ a ∈ s, c a * F a J) * g J) =
      fun J => ∑ a ∈ s, c a * (F a J * g J) := by
    funext J
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, c38_row_hcE_sum, c38_row_hcE_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [c38_row_hcE_const_mul, c38_row_hcE_const_mul]
  ring

/-- Independent sets of `T` disjoint from `U` are the independent sets of `T \ U` (`SCClockHC.lean:58`). -/
theorem c38_row_indepSets_filter_disjoint (T U : Finset V) :
    (indepSets G T).filter (fun J => J ∩ U = ∅) = indepSets G (T \ U) := by
  ext J
  simp only [mem_filter, SCClock.mem_indepSets, subset_sdiff, disjoint_iff_inter_eq_empty]
  tauto

/-- Covariance of a vacancy event `1[J ∩ U = ∅]` with `σ_y` (`paper/parts/hard.tex:66`). -/
theorem c38_row_hcCov_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T U : Finset V) (y : V) :
    SCClock.hcCov G b T (fun J => if J ∩ U = ∅ then 1 else 0) (SCClock.occ y) =
      (SCClock.Zw G b (T \ U) / SCClock.Zw G b T) *
        (SCClock.hcOcc G b (T \ U) y - SCClock.hcOcc G b T y) := by
  have hZ0 : SCClock.Zw G b (T \ U) ≠ 0 := (SCClock.Zw_pos (G := G) hb (T \ U)).ne'
  have h1 : SCClock.hcE G b T (fun J => if J ∩ U = ∅ then 1 else 0) =
      SCClock.Zw G b (T \ U) / SCClock.Zw G b T := by
    unfold SCClock.hcE SCClock.Zw
    congr 1
    calc ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (if J ∩ U = ∅ then 1 else 0)
        = ∑ J ∈ indepSets G T, if J ∩ U = ∅ then ∏ v ∈ J, b v else 0 :=
            sum_congr rfl fun J _ => by split_ifs <;> simp
      _ = ∑ J ∈ (indepSets G T).filter (fun J => J ∩ U = ∅), ∏ v ∈ J, b v :=
            (sum_filter _ _).symm
      _ = ∑ J ∈ indepSets G (T \ U), ∏ v ∈ J, b v := by
            rw [c38_row_indepSets_filter_disjoint]
  have h2 : SCClock.hcE G b T (fun J => (if J ∩ U = ∅ then 1 else 0) * SCClock.occ y J) =
      (SCClock.Zw G b (T \ U) / SCClock.Zw G b T) * SCClock.hcOcc G b (T \ U) y := by
    unfold SCClock.hcOcc SCClock.hcE
    have hnum : ∑ J ∈ indepSets G T,
          (∏ v ∈ J, b v) * ((if J ∩ U = ∅ then 1 else 0) * SCClock.occ y J) =
        ∑ J ∈ indepSets G (T \ U), (∏ v ∈ J, b v) * SCClock.occ y J := by
      calc ∑ J ∈ indepSets G T,
              (∏ v ∈ J, b v) * ((if J ∩ U = ∅ then 1 else 0) * SCClock.occ y J)
          = ∑ J ∈ indepSets G T,
              if J ∩ U = ∅ then (∏ v ∈ J, b v) * SCClock.occ y J else 0 :=
              sum_congr rfl fun J _ => by split_ifs <;> simp
        _ = ∑ J ∈ (indepSets G T).filter (fun J => J ∩ U = ∅),
              (∏ v ∈ J, b v) * SCClock.occ y J := (sum_filter _ _).symm
        _ = ∑ J ∈ indepSets G (T \ U), (∏ v ∈ J, b v) * SCClock.occ y J := by
              rw [c38_row_indepSets_filter_disjoint]
    rw [hnum]
    field_simp [hZ0]
  unfold SCClock.hcCov
  rw [h1, h2]
  unfold SCClock.hcOcc
  ring

/-- Dropping the vacancy probability factor `≤ 1` (`paper/parts/hard.tex:66`). -/
theorem c38_row_abs_hcCov_vac_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T U : Finset V) (y : V) :
    |SCClock.hcCov G b T (fun J => if J ∩ U = ∅ then 1 else 0) (SCClock.occ y)| ≤
      |SCClock.hcOcc G b (T \ U) y - SCClock.hcOcc G b T y| := by
  rw [c38_row_hcCov_vac hb, abs_mul]
  have hZT : 0 < SCClock.Zw G b T := SCClock.Zw_pos hb T
  have hZTU : 0 < SCClock.Zw G b (T \ U) := SCClock.Zw_pos hb (T \ U)
  have hmono : SCClock.Zw G b (T \ U) ≤ SCClock.Zw G b T :=
    SCClkRows.NP.rd_Zw_mono G hb sdiff_subset
  have hratio0 : 0 ≤ SCClock.Zw G b (T \ U) / SCClock.Zw G b T := div_nonneg hZTU.le hZT.le
  have hratio1 : SCClock.Zw G b (T \ U) / SCClock.Zw G b T ≤ 1 := (div_le_one hZT).mpr hmono
  rw [abs_of_nonneg hratio0]
  exact mul_le_of_le_one_left (abs_nonneg _) hratio1

/-- One-site vacancy pin change of occupancy is bounded by `(1+λ)λ²|N(x,y)|` (`paper/parts/hard.tex:67`). -/
theorem c38_row_abs_hcOcc_erase_sub_le {b : V → ℝ} {lam : ℝ} (hb : ∀ v, 0 ≤ b v)
    (hbl : ∀ v, b v ≤ lam) {R : Finset V} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y| ≤
      (1 + lam) * lam ^ 2 * |SCClkRows.ncov G b R x y| := by
  have hlam : 0 ≤ lam := (hb x).trans (hbl x)
  have hvac := c38_row_hcCov_vac (G := G) hb R {x} y
  rw [sdiff_singleton_eq_erase] at hvac
  have hind : (fun J : Finset V => if J ∩ {x} = ∅ then (1 : ℝ) else 0) =
      fun J => 1 - SCClock.occ x J := by
    funext J
    unfold SCClock.occ
    by_cases hxJ : x ∈ J
    · simp [hxJ]
    · have heq : J ∩ {x} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u hu
        exact hxJ ((mem_singleton.mp (mem_inter.mp hu).2) ▸ (mem_inter.mp hu).1)
      simp [hxJ, heq]
  rw [hind] at hvac
  have hneg : SCClock.hcCov G b R (fun J => 1 - SCClock.occ x J) (SCClock.occ y) =
      -SCClock.hcCov G b R (SCClock.occ x) (SCClock.occ y) := by
    unfold SCClock.hcCov
    have hmul : (fun J => (1 - SCClock.occ x J) * SCClock.occ y J) =
        fun J => SCClock.occ y J - SCClock.occ x J * SCClock.occ y J := by
      funext J; ring
    rw [hmul, c38_row_hcE_sub, c38_row_hcE_sub, SCClock.hcE_const hb]
    ring
  rw [hneg, ← SCClkRows.N.ncov_mul_eq_hcCov G hb hx hy hxy] at hvac
  have hZR : 0 < SCClock.Zw G b R := SCClock.Zw_pos hb R
  have hZRx : 0 < SCClock.Zw G b (R.erase x) := SCClock.Zw_pos hb (R.erase x)
  have heq : SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y =
      -(SCClock.Zw G b R / SCClock.Zw G b (R.erase x) *
        (b x * b y * SCClkRows.ncov G b R x y)) := by
    have hne1 : SCClock.Zw G b R ≠ 0 := hZR.ne'
    have hne2 : SCClock.Zw G b (R.erase x) ≠ 0 := hZRx.ne'
    have hvac' := congrArg (fun z => (SCClock.Zw G b R / SCClock.Zw G b (R.erase x)) * z) hvac
    have hL : SCClock.Zw G b R / SCClock.Zw G b (R.erase x) *
        (SCClock.Zw G b (R.erase x) / SCClock.Zw G b R *
          (SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y)) =
        SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y := by
      field_simp [hne1, hne2]
    rw [hL] at hvac'
    linarith
  rw [heq, abs_neg, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos hZR hZRx), abs_of_nonneg (hb x), abs_of_nonneg (hb y)]
  have hZratio : SCClock.Zw G b R / SCClock.Zw G b (R.erase x) ≤ 1 + lam := by
    rw [div_le_iff₀ hZRx, SCClock.Zw_delete b hx]
    have hdel : SCClock.Zw G b (delN G R x) ≤ SCClock.Zw G b (R.erase x) :=
      SCClkRows.NP.rd_Zw_mono G hb (filter_subset _ _)
    have hdel0 : 0 ≤ SCClock.Zw G b (delN G R x) := (SCClock.Zw_pos hb _).le
    have hmul : b x * SCClock.Zw G b (delN G R x) ≤ lam * SCClock.Zw G b (R.erase x) :=
      mul_le_mul (hbl x) hdel hdel0 hlam
    linarith
  have hbb : b x * b y ≤ lam ^ 2 := by
    rw [sq]
    exact mul_le_mul (hbl x) (hbl y) (hb y) hlam
  have hprod : SCClock.Zw G b R / SCClock.Zw G b (R.erase x) * (b x * b y) ≤
      (1 + lam) * lam ^ 2 :=
    mul_le_mul hZratio hbb (mul_nonneg (hb x) (hb y)) (by linarith)
  calc SCClock.Zw G b R / SCClock.Zw G b (R.erase x) * (b x * b y * |SCClkRows.ncov G b R x y|)
      = (SCClock.Zw G b R / SCClock.Zw G b (R.erase x) * (b x * b y)) *
          |SCClkRows.ncov G b R x y| := by ring
    _ ≤ (1 + lam) * lam ^ 2 * |SCClkRows.ncov G b R x y| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

end hc

/-! ## Inclusion-exclusion for pattern indicators -/

section ie

variable {V : Type*} [DecidableEq V]

/-- Inclusion-exclusion writing `1[ρ₁ ⊆ J ∧ J ∩ ρ₀ = ∅]` as signed vacancy events (`paper/parts/hard.tex:70`). -/
theorem c38_row_pat_ie (ρ₁ ρ₀ J : Finset V) :
    (if ρ₁ ⊆ J ∧ J ∩ ρ₀ = ∅ then (1 : ℝ) else 0) =
      ∑ S ∈ ρ₁.powerset, (-1 : ℝ) ^ S.card * (if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0) := by
  by_cases h0 : J ∩ ρ₀ = ∅
  · have hsub : ∑ S ∈ ρ₁.powerset, (-1 : ℝ) ^ S.card * (if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0) =
        ∑ S ∈ (ρ₁ \ J).powerset, (-1 : ℝ) ^ S.card := by
      rw [← sum_subset (powerset_mono.mpr sdiff_subset)]
      · refine sum_congr rfl fun S hS => ?_
        have hSJ : J ∩ S = ∅ := by
          rw [← disjoint_iff_inter_eq_empty, disjoint_comm]
          exact (subset_sdiff.mp (mem_powerset.mp hS)).2
        rw [inter_union_distrib_left, h0, empty_union, if_pos hSJ, mul_one]
      · intro S hS hnot
        have hne : J ∩ S ≠ ∅ := by
          intro hempty
          apply hnot
          rw [mem_powerset, subset_sdiff]
          exact ⟨mem_powerset.mp hS, disjoint_comm.mp (disjoint_iff_inter_eq_empty.mpr hempty)⟩
        rw [inter_union_distrib_left, h0, empty_union, if_neg hne, mul_zero]
    rw [hsub]
    have hpow : ∑ S ∈ (ρ₁ \ J).powerset, (-1 : ℝ) ^ S.card =
        if ρ₁ ⊆ J then 1 else 0 := by
      have h1 : ∑ S ∈ (ρ₁ \ J).powerset, (-1 : ℝ) ^ S.card =
          ∑ S ∈ (ρ₁ \ J).powerset, (-1 : ℝ) ^ S.card * (1 : ℝ) ^ ((ρ₁ \ J).card - S.card) :=
        sum_congr rfl fun S _ => by simp
      rw [h1, sum_pow_mul_eq_add_pow]
      by_cases hsub' : ρ₁ ⊆ J
      · have he : ρ₁ \ J = ∅ := sdiff_eq_empty_iff_subset.mpr hsub'
        simp [hsub', he]
      · have hne : ρ₁ \ J ≠ ∅ := fun h => hsub' (sdiff_eq_empty_iff_subset.mp h)
        rw [if_neg hsub', show (-1 + 1 : ℝ) = 0 by ring,
          zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne))]
    rw [hpow]
    simp [h0]
  · rw [if_neg (fun h => h0 h.2)]
    symm
    refine sum_eq_zero fun S _ => ?_
    have hne : J ∩ (ρ₀ ∪ S) ≠ ∅ := by
      rw [inter_union_distrib_left]
      intro hempty
      exact h0 (union_eq_empty.mp hempty).1
    rw [if_neg hne, mul_zero]

/-- Infeasible patterns vanish identically on `J ⊆ T₀` (`paper/parts/hard.tex:66`). -/
theorem c38_row_patInd_infeas {A Bi ρ T₀ J : Finset V}
    (hnot : ¬ (A ∩ Bi ⊆ ρ ∧ ρ \ (A ∩ Bi) ⊆ T₀ ∩ Bi)) (hJT : J ⊆ T₀) :
    patInd Bi ρ (A ∪ J) = 0 := by
  unfold patInd
  rw [if_neg]
  intro heq
  apply hnot
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [← heq]
    exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
  · intro v hv
    obtain ⟨hvρ, hvnot⟩ := mem_sdiff.mp hv
    rw [← heq] at hvρ
    obtain ⟨hvAJ, hvBi⟩ := mem_inter.mp hvρ
    rcases mem_union.mp hvAJ with hvA | hvJ
    · exact absurd (mem_inter.mpr ⟨hvA, hvBi⟩) hvnot
    · exact mem_inter.mpr ⟨hJT hvJ, hvBi⟩

/-- Feasible patterns rewrite to `1[ρ₁ ⊆ J ∧ J ∩ ρ₀ = ∅]` on `J ⊆ T₀` (`paper/parts/hard.tex:70`). -/
theorem c38_row_patInd_feas {A Bi ρ T₀ J : Finset V} (hdisj : Disjoint A T₀)
    (h1 : A ∩ Bi ⊆ ρ) (h2 : ρ \ (A ∩ Bi) ⊆ T₀ ∩ Bi) (hJT : J ⊆ T₀) :
    patInd Bi ρ (A ∪ J) =
      if ρ \ (A ∩ Bi) ⊆ J ∧ J ∩ ((T₀ ∩ Bi) \ (ρ \ (A ∩ Bi))) = ∅ then 1 else 0 := by
  unfold patInd
  refine if_congr ?_ rfl rfl
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨hvρ, hvnot⟩ := mem_sdiff.mp hv
      rw [← heq] at hvρ
      obtain ⟨hvAJ, hvBi⟩ := mem_inter.mp hvρ
      rcases mem_union.mp hvAJ with hvA | hvJ
      · exact absurd (mem_inter.mpr ⟨hvA, hvBi⟩) hvnot
      · exact hvJ
    · rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvJ, hvρ₀⟩ := mem_inter.mp hv
      obtain ⟨hvTBi, hvnot⟩ := mem_sdiff.mp hvρ₀
      have hvBi : v ∈ Bi := (mem_inter.mp hvTBi).2
      have hvρ : v ∈ ρ := by
        rw [← heq]
        exact mem_inter.mpr ⟨mem_union_right _ hvJ, hvBi⟩
      have hvnotA : v ∉ A := disjoint_right.mp hdisj (hJT hvJ)
      exact hvnot (mem_sdiff.mpr ⟨hvρ, fun h => hvnotA (mem_inter.mp h).1⟩)
  · rintro ⟨hsub, hempty⟩
    ext v
    constructor
    · intro hv
      obtain ⟨hvAJ, hvBi⟩ := mem_inter.mp hv
      rcases mem_union.mp hvAJ with hvA | hvJ
      · exact h1 (mem_inter.mpr ⟨hvA, hvBi⟩)
      · by_contra hvnotρ
        have hvnot : v ∉ ρ \ (A ∩ Bi) := fun h => hvnotρ (mem_sdiff.mp h).1
        have hvmem : v ∈ J ∩ ((T₀ ∩ Bi) \ (ρ \ (A ∩ Bi))) :=
          mem_inter.mpr ⟨hvJ, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hJT hvJ, hvBi⟩, hvnot⟩⟩
        rw [hempty] at hvmem
        exact notMem_empty v hvmem
    · intro hvρ
      by_cases hvABi : v ∈ A ∩ Bi
      · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hvABi).1, (mem_inter.mp hvABi).2⟩
      · have hv1 : v ∈ ρ \ (A ∩ Bi) := mem_sdiff.mpr ⟨hvρ, hvABi⟩
        exact mem_inter.mpr ⟨mem_union_right _ (hsub hv1), (mem_inter.mp (h2 hv1)).2⟩

end ie

/-! ## Clock geometry, telescoping sum, and jump identities -/

section row

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Every site of `B = ⋃_{i∈X_g} B_i` lies in `𝓑_1` (`SCClkRowsDefs.lean:109`). -/
theorem c38_row_hardB_subset_ballX1 (P : DirectedProblem V d) (l : List V) :
    hardB P l ⊆ SCClkRows.ballX P l 1 := by
  intro y hy
  obtain ⟨j, hj, hyj⟩ := L.mem_hardB.mp hy
  obtain ⟨p, hp⟩ := L.walk_of_mem_nbH hyj
  classical
  simp only [SCClkRows.ballX, mem_filter, mem_univ, true_and]
  exact ⟨j, sepRoots_subset P l hj, p.reverse, by simpa using hp⟩

/-- `M.actK k` stays in `[0, λ_c]` for `u ∈ cube` and `ε ∈ [0, 1]` (`SCClock.lean:73`). -/
theorem c38_row_actK_bounds (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (v : V) :
    0 ≤ (hardExp P l u ε).actK k v ∧ (hardExp P l u ε).actK k v ≤ lamc d := by
  have ha := L.labAct_nonneg_le hd hu v
  have hM := L.hardExp_valid hd P l hu hε0 hε1
  refine ⟨SCClock.ClockData.actK_nonneg hM k v, ?_⟩
  unfold SCClock.ClockData.actK
  split_ifs
  · have hpow : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc labAct P l u v * (1 - ε) ^ k ≤ labAct P l u v * 1 :=
          mul_le_mul_of_nonneg_left hpow ha.1
      _ = labAct P l u v := mul_one _
      _ ≤ lamc d := ha.2
  · exact ha.2

/-- Telescoping the vacancy pins `U ⊆ T₀` summed over `Y ⊆ 𝓑_1 ∩ T₀` disjoint from `U` (`paper/parts/hard.tex:67`). -/
theorem c38_row_telescope_sum (P : DirectedProblem V d) (l : List V) {T₀ : Finset V}
    (hT₀sub : T₀ ⊆ SCClkRows.extV P l) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    {C₁ : ℝ} (hC₁ : ∀ R ⊆ SCClkRows.extV P l, ∀ x : V,
      ∑ y ∈ (SCClkRows.ballX P l 1).erase x, |SCClkRows.ncov P.GS b R x y| ≤ C₁)
    {Y : Finset V} (hYball : Y ⊆ SCClkRows.ballX P l 1) (hYT₀ : Y ⊆ T₀) :
    ∀ U : Finset V, U ⊆ T₀ → Disjoint U Y →
      ∑ y ∈ Y, |SCClock.hcOcc P.GS b (T₀ \ U) y - SCClock.hcOcc P.GS b T₀ y| ≤
        (U.card : ℝ) * ((1 + lamc d) * lamc d ^ 2 * C₁) := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert x U' hxU' ih =>
    intro hins hdisj
    have hxT₀ : x ∈ T₀ := hins (mem_insert_self x U')
    have hU'T₀ : U' ⊆ T₀ := (subset_insert x U').trans hins
    have hdisj' : Disjoint U' Y := hdisj.mono_left (subset_insert x U')
    have hxY : x ∉ Y := disjoint_left.mp hdisj (mem_insert_self x U')
    set R := T₀ \ U'
    have hsdiff : T₀ \ insert x U' = R.erase x := by
      ext v
      simp only [R, mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    have hxR : x ∈ R := mem_sdiff.mpr ⟨hxT₀, hxU'⟩
    have hRsub : R ⊆ SCClkRows.extV P l := sdiff_subset.trans hT₀sub
    have hlam : 0 ≤ lamc d := (hb x).1.trans (hb x).2
    have hconst0 : 0 ≤ (1 + lamc d) * lamc d ^ 2 := by positivity
    have hstep : ∑ y ∈ Y, |SCClock.hcOcc P.GS b (R.erase x) y - SCClock.hcOcc P.GS b R y| ≤
        (1 + lamc d) * lamc d ^ 2 * C₁ := by
      calc ∑ y ∈ Y, |SCClock.hcOcc P.GS b (R.erase x) y - SCClock.hcOcc P.GS b R y|
          ≤ ∑ y ∈ Y, (1 + lamc d) * lamc d ^ 2 * |SCClkRows.ncov P.GS b R x y| := by
              refine sum_le_sum fun y hy => ?_
              have hyR : y ∈ R := mem_sdiff.mpr ⟨hYT₀ hy, disjoint_right.mp hdisj' hy⟩
              have hxy : x ≠ y := fun h => hxY (h ▸ hy)
              exact c38_row_abs_hcOcc_erase_sub_le (fun v => (hb v).1) (fun v => (hb v).2)
                hxR hyR hxy
        _ = (1 + lamc d) * lamc d ^ 2 * ∑ y ∈ Y, |SCClkRows.ncov P.GS b R x y| :=
              (mul_sum _ _ _).symm
        _ ≤ (1 + lamc d) * lamc d ^ 2 *
              ∑ y ∈ (SCClkRows.ballX P l 1).erase x, |SCClkRows.ncov P.GS b R x y| := by
              refine mul_le_mul_of_nonneg_left ?_ hconst0
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
              intro y hy
              exact mem_erase.mpr ⟨fun h => hxY (h ▸ hy), hYball hy⟩
        _ ≤ (1 + lamc d) * lamc d ^ 2 * C₁ := mul_le_mul_of_nonneg_left (hC₁ R hRsub x) hconst0
    have htri : ∑ y ∈ Y, |SCClock.hcOcc P.GS b (T₀ \ insert x U') y - SCClock.hcOcc P.GS b T₀ y| ≤
        (∑ y ∈ Y, |SCClock.hcOcc P.GS b (R.erase x) y - SCClock.hcOcc P.GS b R y|) +
          ∑ y ∈ Y, |SCClock.hcOcc P.GS b R y - SCClock.hcOcc P.GS b T₀ y| := by
      rw [hsdiff, ← sum_add_distrib]
      exact sum_le_sum fun y _ => abs_sub_le _ _ _
    have hih := ih hU'T₀ hdisj'
    rw [card_insert_of_notMem hxU', Nat.cast_add, Nat.cast_one]
    linarith

/-- Every `patM` value lies in `[0, 1]` at an independent announced set (`SCClkHardDefs.lean:133`). -/
theorem c38_row_patM_mem_Icc {M : SCClock.ClockData V} (hM : M.Valid) {ι : Type*}
    (Bs : ι → Finset V) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : ι)
    (ρ : Finset V) :
    0 ≤ patM M Bs A k i ρ ∧ patM M Bs A k i ρ ≤ 1 := by
  unfold patM SCClock.ClockData.postE
  have h1 := SCClock.ClockData.sum_postLaw hM hA k
  constructor
  · exact sum_nonneg fun I _ => mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A k I)
      (by unfold patInd; split_ifs <;> norm_num)
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * patInd (Bs i) ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A k I := sum_le_sum fun I _ => by
          have := SCClock.ClockData.postLaw_nonneg hM A k I
          unfold patInd; split_ifs <;> nlinarith
      _ = 1 := h1

/-- Every entry of `J` has modulus at most `1` (`SCClkHardDefs.lean:156`). -/
theorem c38_row_abs_jumpJ_le_one {M : SCClock.ClockData V} (hM : M.Valid) {ι : Type*}
    (Bs : ι → Finset V) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : ι)
    (ρ : Finset V) (y : V) :
    |jumpJ M Bs A k i ρ y| ≤ 1 := by
  unfold jumpJ
  split_ifs with hpos
  · have hyA : y ∉ A := by
      intro h
      unfold rateJ at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl 0 hpos
    have hmean : 0 < M.postMean A k y := by
      unfold rateJ at hpos
      rwa [if_neg hyA] at hpos
    have hyav : y ∈ M.avail A := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hmean
    have hA' : insert y A ∈ indepSets M.G M.S := SCClock.ClockData.insert_mem_indep hA hyav
    have h1 := c38_row_patM_mem_Icc hM Bs hA k i ρ
    have h2 := c38_row_patM_mem_Icc hM Bs hA' k i ρ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

/-- At a positive rate, `J_{(i,ρ),y} = hcCov(patInd(A ∪ ·), σ_y) / rateJ` (`SCClock.lean:796`). -/
theorem c38_row_jumpJ_eq_hcCov_div {M : SCClock.ClockData V} (hM : M.Valid) {ι : Type*}
    (Bs : ι → Finset V) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : ι)
    (ρ : Finset V) {y : V} (hpos : 0 < rateJ M A k y) :
    jumpJ M Bs A k i ρ y =
      SCClock.hcCov M.G (M.actK k) (M.avail A) (fun J => patInd (Bs i) ρ (A ∪ J))
        (SCClock.occ y) / rateJ M A k y := by
  have hyA : y ∉ A := by
    intro h
    unfold rateJ at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl 0 hpos
  have hrate : rateJ M A k y = M.postMean A k y := by
    unfold rateJ; rw [if_neg hyA]
  have hmean : 0 < M.postMean A k y := hrate ▸ hpos
  have hpin := SCClock.ClockData.postE_pin hM hA k hyA (patInd (Bs i) ρ)
  have hocc : ∀ J, SCClock.occ y (A ∪ J) = SCClock.occ y J := by
    intro J; unfold SCClock.occ; simp [hyA]
  have hmul_eq : M.postMean A k y * (patM M Bs (insert y A) k i ρ - patM M Bs A k i ρ) =
      SCClock.hcCov M.G (M.actK k) (M.avail A) (fun J => patInd (Bs i) ρ (A ∪ J))
        (SCClock.occ y) := by
    unfold patM SCClock.hcCov
    rw [mul_sub, ← hpin]
    have hE1 : M.postE A k (fun I => SCClock.occ y I * patInd (Bs i) ρ I) =
        SCClock.hcE M.G (M.actK k) (M.avail A)
          (fun J => patInd (Bs i) ρ (A ∪ J) * SCClock.occ y J) := by
      rw [SCClock.ClockData.postE_eq_hcE hM hA k]
      congr 1; funext J; rw [hocc, mul_comm]
    have hE2 : M.postE A k (patInd (Bs i) ρ) =
        SCClock.hcE M.G (M.actK k) (M.avail A) (fun J => patInd (Bs i) ρ (A ∪ J)) :=
      SCClock.ClockData.postE_eq_hcE hM hA k _
    have hE3 : M.postMean A k y =
        SCClock.hcE M.G (M.actK k) (M.avail A) (SCClock.occ y) := by
      unfold SCClock.ClockData.postMean
      rw [SCClock.ClockData.postE_eq_hcE hM hA k]
      congr 1; funext J; exact hocc J
    rw [hE1, hE2, hE3]
    ring
  unfold jumpJ
  rw [if_pos hpos, hrate, eq_div_iff hmean.ne', mul_comm]
  exact hmul_eq

/-- Uniform lower bound on positive announcement rates `rateJ` (`proof/clocks.md:491`). -/
theorem c38_row_rateJ_lb (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
        IsHardLabel P l u → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P l A → ∀ y ∈ hardB P l,
            0 < rateJ (hardExp P l u ε) A k y → c₁ ≤ rateJ (hardExp P l u ε) A k y := by
  refine ⟨lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d), ?_, ?_⟩
  · have hlam := lamc_pos hd
    positivity
  · intro V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB hpos
    set M := hardExp P l u ε
    have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
    have hyA : y ∉ A := by
      intro h; unfold rateJ at hpos; rw [if_pos h] at hpos; exact lt_irrefl 0 hpos
    have hrate : rateJ M A k y = M.postMean A k y := by unfold rateJ; rw [if_neg hyA]
    have hmean_pos : 0 < M.postMean A k y := hrate ▸ hpos
    have hyav : y ∈ M.avail A := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hmean_pos
    have hmean_eq : M.postMean A k y = SCClock.hcOcc P.GS (M.actK k) (M.avail A) y := by
      unfold SCClock.ClockData.postMean SCClock.hcOcc
      rw [SCClock.ClockData.postE_eq_hcE hM hA.1 k]
      congr 1; funext J; unfold SCClock.occ; simp [hyA]
    have hact_val : M.actK k y = labAct P l u y * (1 - ε) ^ k := by
      unfold SCClock.ClockData.actK; simp [M, hyB]
    have hact_pos : 0 < M.actK k y := by
      rw [hmean_eq, SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav] at hmean_pos
      refine lt_of_le_of_ne (SCClock.ClockData.actK_nonneg hM k y) ?_
      intro h0
      rw [← h0, zero_mul, zero_div] at hmean_pos
      exact lt_irrefl 0 hmean_pos
    have hlab : labAct P l u y = lamc d := by
      rcases L.labAct_hard hu y with h | h
      · exact h
      · rw [hact_val, h, zero_mul] at hact_pos
        exact absurd hact_pos (lt_irrefl 0)
    have hact_lb : lamc d * Real.exp (-1) ≤ M.actK k y := by
      rw [hact_val, hlab]
      exact mul_le_mul_of_nonneg_left hk (lamc_pos hd).le
    have hKpos : (0 : ℝ) < (1 + lamc d) ^ (d + 1) + lamc d := by
      have := lamc_pos hd; positivity
    have hM_le : ∀ v, M.actK k v ≤ lamc d :=
      fun v => (c38_row_actK_bounds hd P l hu_cube hε0 hε1.le k v).2
    rw [hrate, hmean_eq]
    refine le_trans (div_le_div_of_nonneg_right hact_lb hKpos.le) ?_
    exact SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
      (SCClock.ClockData.actK_nonneg hM k) hM_le hyav

/-- Core proof of `C38RowStmt d` from `CovSumStmt d` and any uniform lower bound on `rateJ` (`paper/parts/hard.tex:66`). -/
theorem c38_row_of_rateJ_lb (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hlb : ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
        IsHardLabel P l u → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P l A → ∀ y ∈ hardB P l,
            0 < rateJ (hardExp P l u ε) A k y → c₁ ≤ rateJ (hardExp P l u ε) A k y) :
    C38RowStmt d := by
  obtain ⟨c₁, hc₁, hrlb⟩ := hlb
  obtain ⟨C₁, hC₁, Hsum⟩ := hsum 1
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  set K := (1 + lamc d) * lamc d ^ 2 * C₁
  have hK0 : 0 ≤ K := by positivity
  refine ⟨((d : ℝ) + 2) + (2 : ℝ) ^ (d + 2) * ((d : ℝ) + 2) * K / c₁, by positivity, ?_⟩
  intro V _ _ P t w hw u hu ε hε0 hε1 k hk A hA i hi ρ _
  set l := SCGreen.barePath P w
  set M := hardExp P l u ε
  set Bi := SCClkRows.nbH P l i
  set T₀ := M.avail A
  set b := M.actK k
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
  have hb_bds : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d :=
    c38_row_actK_bounds hd P l hu_cube hε0 hε1.le k
  have hBi_card : (Bi.card : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast L.card_nbH_le P l i
  have hsplit : ∑ y ∈ hardB P l, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| =
      (∑ y ∈ hardB P l \ Bi, |jumpJ M (SCClkRows.nbH P l) A k i ρ y|) +
        ∑ y ∈ Bi, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| :=
    (sum_sdiff (L.nbH_subset_hardB hi)).symm
  rw [hsplit]
  have hown : ∑ y ∈ Bi, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤ (d : ℝ) + 2 := by
    calc ∑ y ∈ Bi, |jumpJ M (SCClkRows.nbH P l) A k i ρ y|
        ≤ ∑ _y ∈ Bi, (1 : ℝ) :=
            sum_le_sum fun y _ => c38_row_abs_jumpJ_le_one hM _ hA.1 k i ρ y
      _ = (Bi.card : ℝ) := by simp
      _ ≤ (d : ℝ) + 2 := hBi_card
  set Y := (hardB P l \ Bi).filter (fun y => 0 < rateJ M A k y)
  have hoff_eq : ∑ y ∈ hardB P l \ Bi, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| =
      ∑ y ∈ Y, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| := by
    symm
    refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
    have hnpos : ¬ 0 < rateJ M A k y := fun h => hnot (mem_filter.mpr ⟨hy, h⟩)
    unfold jumpJ
    rw [if_neg hnpos, abs_zero]
  have hdisjAT₀ : Disjoint A T₀ := by
    rw [disjoint_left]
    intro v hvA hvT
    exact (SCClock.ClockData.mem_avail.mp hvT).2.1 hvA
  have hoff : ∑ y ∈ Y, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
      (2 : ℝ) ^ (d + 2) * ((d : ℝ) + 2) * K / c₁ := by
    by_cases hfeas : A ∩ Bi ⊆ ρ ∧ ρ \ (A ∩ Bi) ⊆ T₀ ∩ Bi
    · set ρ₁ := ρ \ (A ∩ Bi)
      set ρ₀ := (T₀ ∩ Bi) \ ρ₁
      have hρ₁Bi : ρ₁ ⊆ Bi := hfeas.2.trans inter_subset_right
      have hterm : ∀ y ∈ Y, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
          (∑ S ∈ ρ₁.powerset,
            |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
              (SCClock.occ y)|) / c₁ := by
        intro y hy
        obtain ⟨hyBdiff, hypos⟩ := mem_filter.mp hy
        have hyB : y ∈ hardB P l := (mem_sdiff.mp hyBdiff).1
        have hpy : c₁ ≤ rateJ M A k y := hrlb V P l u hu ε hε0 hε1 k hk A hA y hyB hypos
        rw [c38_row_jumpJ_eq_hcCov_div hM _ hA.1 k i ρ hypos, abs_div, abs_of_pos hypos]
        have hcov_eq : SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) =
            ∑ S ∈ ρ₁.powerset, (-1 : ℝ) ^ S.card *
              SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y) := by
          rw [← c38_row_hcCov_sum_left]
          refine c38_row_hcCov_congr_left fun J hJ => ?_
          have hJT : J ⊆ T₀ := (SCClock.mem_indepSets.mp hJ).1
          rw [c38_row_patInd_feas hdisjAT₀ hfeas.1 hfeas.2 hJT, c38_row_pat_ie]
        have hnum : |SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y)| ≤
            ∑ S ∈ ρ₁.powerset,
              |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y)| := by
          rw [hcov_eq]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact div_le_div₀ (sum_nonneg fun _ _ => abs_nonneg _) hnum hc₁ hpy
      have hT₀sub : T₀ ⊆ SCClkRows.extV P l :=
        fun _ hv => (SCClock.ClockData.mem_avail.mp hv).1
      have hYball : Y ⊆ SCClkRows.ballX P l 1 := fun y hy =>
        c38_row_hardB_subset_ballX1 P l (mem_sdiff.mp (mem_filter.mp hy).1).1
      have hYT₀ : Y ⊆ T₀ := by
        intro y hy
        have hypos : 0 < rateJ M A k y := (mem_filter.mp hy).2
        have hyA : y ∉ A := by
          intro h; unfold rateJ at hypos; rw [if_pos h] at hypos; exact lt_irrefl 0 hypos
        have hmean : 0 < M.postMean A k y := by unfold rateJ at hypos; rwa [if_neg hyA] at hypos
        exact SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hmean
      have hsum_R : ∀ R ⊆ SCClkRows.extV P l, ∀ x : V,
          ∑ y ∈ (SCClkRows.ballX P l 1).erase x, |SCClkRows.ncov P.GS b R x y| ≤ C₁ :=
        fun R hR x => (Hsum V P t w hw R b ⟨hR, hb_bds⟩).1 x
      have hperS : ∀ S ∈ ρ₁.powerset,
          ∑ y ∈ Y, |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
              (SCClock.occ y)| ≤ ((d : ℝ) + 2) * K := by
        intro S hS
        have hSsub : S ⊆ T₀ ∩ Bi := (mem_powerset.mp hS).trans hfeas.2
        have hUsub : ρ₀ ∪ S ⊆ T₀ ∩ Bi := union_subset sdiff_subset hSsub
        have hUT₀ : ρ₀ ∪ S ⊆ T₀ := hUsub.trans inter_subset_left
        have hUBi : ρ₀ ∪ S ⊆ Bi := hUsub.trans inter_subset_right
        have hUdisj : Disjoint (ρ₀ ∪ S) Y := by
          rw [disjoint_left]
          intro v hvU hvY
          exact (mem_sdiff.mp (mem_filter.mp hvY).1).2 (hUBi hvU)
        have hUcard : ((ρ₀ ∪ S).card : ℝ) ≤ (d : ℝ) + 2 :=
          le_trans (by exact_mod_cast card_le_card hUBi) hBi_card
        calc ∑ y ∈ Y, |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y)|
            ≤ ∑ y ∈ Y, |SCClock.hcOcc P.GS b (T₀ \ (ρ₀ ∪ S)) y - SCClock.hcOcc P.GS b T₀ y| :=
                sum_le_sum fun y _ => c38_row_abs_hcCov_vac_le (fun v => (hb_bds v).1) T₀ (ρ₀ ∪ S) y
          _ ≤ ((ρ₀ ∪ S).card : ℝ) * K :=
                c38_row_telescope_sum P l hT₀sub hb_bds hsum_R hYball hYT₀ (ρ₀ ∪ S) hUT₀ hUdisj
          _ ≤ ((d : ℝ) + 2) * K := mul_le_mul_of_nonneg_right hUcard hK0
      have hpow_card : (ρ₁.powerset.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
        rw [card_powerset]
        have hle : ρ₁.card ≤ d + 2 := (card_le_card hρ₁Bi).trans (L.card_nbH_le P l i)
        have : (2 : ℕ) ^ ρ₁.card ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by norm_num) hle
        exact_mod_cast this
      calc ∑ y ∈ Y, |jumpJ M (SCClkRows.nbH P l) A k i ρ y|
          ≤ ∑ y ∈ Y, (∑ S ∈ ρ₁.powerset,
              |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y)|) / c₁ := sum_le_sum hterm
        _ = (∑ y ∈ Y, ∑ S ∈ ρ₁.powerset,
              |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y)|) / c₁ := (sum_div _ _ _).symm
        _ = (∑ S ∈ ρ₁.powerset, ∑ y ∈ Y,
              |SCClock.hcCov P.GS b T₀ (fun J => if J ∩ (ρ₀ ∪ S) = ∅ then 1 else 0)
                (SCClock.occ y)|) / c₁ := by rw [sum_comm]
        _ ≤ (∑ _S ∈ ρ₁.powerset, ((d : ℝ) + 2) * K) / c₁ :=
              div_le_div_of_nonneg_right (sum_le_sum hperS) hc₁.le
        _ = (ρ₁.powerset.card : ℝ) * (((d : ℝ) + 2) * K) / c₁ := by simp
        _ ≤ (2 : ℝ) ^ (d + 2) * ((d : ℝ) + 2) * K / c₁ := by
              rw [mul_assoc ((2 : ℝ) ^ (d + 2))]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow_card (by positivity)) hc₁.le
    · have hzero : ∑ y ∈ Y, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| = 0 := by
        refine sum_eq_zero fun y hy => ?_
        have hypos : 0 < rateJ M A k y := (mem_filter.mp hy).2
        rw [c38_row_jumpJ_eq_hcCov_div hM _ hA.1 k i ρ hypos]
        have hcov0 : SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) = 0 := by
          rw [c38_row_hcCov_congr_left (f₂ := fun _ => 0) (fun J hJ =>
            c38_row_patInd_infeas hfeas (SCClock.mem_indepSets.mp hJ).1)]
          exact c38_row_hcCov_zero_left _ _ _
        change |SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) /
          rateJ M A k y| = 0
        rw [hcov0, zero_div, abs_zero]
      rw [hzero]
      positivity
  rw [hoff_eq]
  linarith

/-- Frozen node `c38_row` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:520`). -/
theorem c38_row {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d) : C38RowStmt d := by
  obtain ⟨c₁, hc₁, hrlb⟩ := H_rate_lb
  exact c38_row_of_rateJ_lb hd hsum
    ⟨c₁, hc₁, fun V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB hpos =>
      ((hrlb V P l u hu ε hε0 hε1 k hk A hA y hyB).2 hpos).1⟩

end row

end N

/-- **c38_row** in the skeleton namespace (`SCClkHardNodes.lean:109`, `paper/parts/hard.tex:66`). -/
theorem c38_row_proof {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d) : C38RowStmt d :=
  N.c38_row_of_rateJ_lb hd hsum (N.c38_row_rateJ_lb hd)

end SCClkHard
end CritFPTAS
