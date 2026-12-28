import CritFPTAS.SCClkHardSubDefs
import CritFPTAS.SCClockEst
import CritFPTAS.SCClkRowsRd

/-!
# CLOCKS-HARD sub-node `c38_hs_off` (proof; obligation `scclkhard`, round 1)

Proves `SCClkHard.C38HSOffStmt d` (`SCClkHardSubDefs.lean:177`, `SCClkHardSubNodes.lean:62`,
`proof/clocks.md:500–505`), providing `N.c38_hs_off` (`PlanSig.c38_hs_off`) and `c38_hs_off_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Discounted activities stay bounded by the initial activity bound (`SCClock.lean:73`). -/
theorem c38_hs_off_actK_le {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} {lam : ℝ}
    (ha : ∀ v, 0 ≤ M.a v ∧ M.a v ≤ lam) (hε0 : 0 ≤ M.ε) (hε1 : M.ε ≤ 1) (k : ℕ) (v : V) :
    M.actK k v ≤ lam := by
  unfold SCClock.ClockData.actK
  split_ifs
  · have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (ha v).1
      _ = M.a v := mul_one _
      _ ≤ lam := (ha v).2
  · exact (ha v).2

/-- Vacancy indicator on a finite set `U`: `1` if `I ∩ U = ∅`, else `0` (`proof/clocks.md:501`). -/
def c38_hs_off_vacInd {V : Type*} [DecidableEq V] (U I : Finset V) : ℝ :=
  if I ∩ U = ∅ then 1 else 0

/-- Inclusion-exclusion: pattern indicator on `S_i` as signed sum of vacancy indicators (`proof/clocks.md:504`). -/
theorem c38_hs_off_patInd_eq_sum_vacInd {V : Type*} [DecidableEq V] {S_i ρ₁ : Finset V}
    (hρ₁ : ρ₁ ⊆ S_i) (J : Finset V) :
    (if J ∩ S_i = ρ₁ then (1 : ℝ) else 0) =
      ∑ W ∈ ρ₁.powerset, (-1 : ℝ) ^ W.card * c38_hs_off_vacInd (W ∪ (S_i \ ρ₁)) J := by
  by_cases h0 : J ∩ (S_i \ ρ₁) = ∅
  · have hterm : ∀ W ∈ ρ₁.powerset,
        (-1 : ℝ) ^ W.card * c38_hs_off_vacInd (W ∪ (S_i \ ρ₁)) J =
          if W ⊆ ρ₁ \ J then (-1 : ℝ) ^ W.card else 0 := by
      intro W hW
      unfold c38_hs_off_vacInd
      have hiff : J ∩ (W ∪ (S_i \ ρ₁)) = ∅ ↔ W ⊆ ρ₁ \ J := by
        rw [inter_union_distrib_left, h0, union_empty, Finset.ext_iff]
        constructor
        · intro hemp x hxW
          refine mem_sdiff.mpr ⟨mem_powerset.mp hW hxW, fun hxJ => ?_⟩
          have := (hemp x).mp (mem_inter.mpr ⟨hxJ, hxW⟩)
          exact notMem_empty x this
        · intro hsub x
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hxJ hxW
          exact (mem_sdiff.mp (hsub hxW)).2 hxJ
      by_cases hWsub : W ⊆ ρ₁ \ J
      · rw [if_pos (hiff.mpr hWsub), if_pos hWsub, mul_one]
      · rw [if_neg (fun h => hWsub (hiff.mp h)), if_neg hWsub, mul_zero]
    rw [sum_congr rfl hterm, ← sum_filter]
    have hfilt : ρ₁.powerset.filter (fun W => W ⊆ ρ₁ \ J) = (ρ₁ \ J).powerset := by
      ext W
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans sdiff_subset, h⟩⟩
    rw [hfilt]
    have hprod : ∑ W ∈ (ρ₁ \ J).powerset, (-1 : ℝ) ^ W.card = ∏ _v ∈ (ρ₁ \ J), (1 + (-1 : ℝ)) := by
      rw [Finset.prod_one_add]
      refine sum_congr rfl fun W _ => by rw [prod_const]
    rw [hprod]
    have hzero : ∏ _v ∈ (ρ₁ \ J), (1 + (-1 : ℝ)) = if ρ₁ \ J = ∅ then (1 : ℝ) else 0 := by
      rw [show (1 + (-1 : ℝ)) = (0 : ℝ) by ring, prod_const]
      by_cases hemp : ρ₁ \ J = ∅
      · simp [hemp]
      · have hpos : (ρ₁ \ J).card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hemp)
        simp [hemp, zero_pow hpos]
    rw [hzero]
    have heq_iff : J ∩ S_i = ρ₁ ↔ ρ₁ \ J = ∅ := by
      constructor
      · intro h
        rw [sdiff_eq_empty_iff_subset, ← h]
        exact inter_subset_left
      · intro h
        have hsub : ρ₁ ⊆ J := sdiff_eq_empty_iff_subset.mp h
        ext x
        simp only [mem_inter]
        constructor
        · rintro ⟨hxJ, hxS⟩
          by_contra hxρ
          have : x ∈ J ∩ (S_i \ ρ₁) := mem_inter.mpr ⟨hxJ, mem_sdiff.mpr ⟨hxS, hxρ⟩⟩
          rw [h0] at this
          exact notMem_empty x this
        · intro hxρ
          exact ⟨hsub hxρ, hρ₁ hxρ⟩
    by_cases hcase : ρ₁ \ J = ∅
    · rw [if_pos (heq_iff.mpr hcase), if_pos hcase]
    · rw [if_neg (fun h => hcase (heq_iff.mp h)), if_neg hcase]
  · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr h0
    obtain ⟨hvJ, hvs⟩ := mem_inter.mp hv
    obtain ⟨hvS, hvρ⟩ := mem_sdiff.mp hvs
    have hlhs : J ∩ S_i ≠ ρ₁ := by
      intro heq
      exact hvρ (heq ▸ mem_inter.mpr ⟨hvJ, hvS⟩)
    rw [if_neg hlhs]
    symm
    refine sum_eq_zero fun W _ => ?_
    unfold c38_hs_off_vacInd
    have hne : J ∩ (W ∪ (S_i \ ρ₁)) ≠ ∅ := by
      intro hemp
      have hmem : v ∈ J ∩ (W ∪ (S_i \ ρ₁)) :=
        mem_inter.mpr ⟨hvJ, mem_union_right W (mem_sdiff.mpr ⟨hvS, hvρ⟩)⟩
      rw [hemp] at hmem
      exact notMem_empty v hmem
    rw [if_neg hne, mul_zero]

/-- Linearity of `hcCov` in its first argument over a finite weighted sum. -/
theorem c38_hs_off_hcCov_sum_left {V ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V) (s : Finset ι) (c : ι → ℝ)
    (f : ι → Finset V → ℝ) (g : Finset V → ℝ) :
    SCClock.hcCov G b T (fun J => ∑ w ∈ s, c w * f w J) g =
      ∑ w ∈ s, c w * SCClock.hcCov G b T (f w) g := by
  have hE : ∀ h : ι → Finset V → ℝ,
      SCClock.hcE G b T (fun J => ∑ w ∈ s, c w * h w J) =
        ∑ w ∈ s, c w * SCClock.hcE G b T (h w) := by
    intro h
    unfold SCClock.hcE
    calc (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ∑ w ∈ s, c w * h w J) / SCClock.Zw G b T
        = (∑ J ∈ indepSets G T, ∑ w ∈ s, c w * ((∏ v ∈ J, b v) * h w J)) / SCClock.Zw G b T := by
          congr 1
          refine sum_congr rfl fun J _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun w _ => by ring
      _ = (∑ w ∈ s, ∑ J ∈ indepSets G T, c w * ((∏ v ∈ J, b v) * h w J)) / SCClock.Zw G b T := by
          rw [sum_comm]
      _ = ∑ w ∈ s, (c w * ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * h w J) / SCClock.Zw G b T := by
          rw [sum_div]
          refine sum_congr rfl fun w _ => by rw [← mul_sum]
      _ = ∑ w ∈ s, c w * ((∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * h w J) / SCClock.Zw G b T) := by
          refine sum_congr rfl fun w _ => by ring
  unfold SCClock.hcCov
  have h1 : (fun J => (∑ w ∈ s, c w * f w J) * g J) =
      (fun J => ∑ w ∈ s, c w * (f w J * g J)) := by
    funext J
    rw [sum_mul]
    refine sum_congr rfl fun w _ => by ring
  rw [h1, hE (fun w J => f w J * g J), hE f, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => by ring

/-- Exact covariance of a vacancy indicator `1_{J ∩ U = ∅}` with `σ_y` (`proof/clocks.md:501`). -/
theorem c38_hs_off_hcCov_vacInd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T U : Finset V) (y : V) :
    SCClock.hcCov G b T (c38_hs_off_vacInd U) (SCClock.occ y) =
      (SCClock.Zw G b (T \ U) / SCClock.Zw G b T) *
        (SCClock.hcOcc G b (T \ U) y - SCClock.hcOcc G b T y) := by
  have hfilt : (indepSets G T).filter (fun J => J ∩ U = ∅) = indepSets G (T \ U) := by
    ext J
    rw [mem_filter, SCClock.mem_indepSets, SCClock.mem_indepSets]
    constructor
    · rintro ⟨⟨hJT, hJ⟩, hJU⟩
      refine ⟨fun x hx => mem_sdiff.mpr ⟨hJT hx, fun hxU => ?_⟩, hJ⟩
      have : x ∈ J ∩ U := mem_inter.mpr ⟨hx, hxU⟩
      rw [hJU] at this
      exact notMem_empty x this
    · rintro ⟨hJTU, hJ⟩
      refine ⟨⟨hJTU.trans sdiff_subset, hJ⟩, ?_⟩
      ext x
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxJ hxU
      exact (mem_sdiff.mp (hJTU hxJ)).2 hxU
  have hsum : ∀ g : Finset V → ℝ,
      SCClock.hcE G b T (fun J => c38_hs_off_vacInd U J * g J) =
        (SCClock.Zw G b (T \ U) / SCClock.Zw G b T) * SCClock.hcE G b (T \ U) g := by
    intro g
    have hZ : SCClock.Zw G b (T \ U) ≠ 0 := (SCClock.Zw_pos hb (T \ U)).ne'
    unfold SCClock.hcE
    have hnum : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (c38_hs_off_vacInd U J * g J) =
        ∑ J ∈ indepSets G (T \ U), (∏ v ∈ J, b v) * g J := by
      rw [← hfilt, sum_filter]
      refine sum_congr rfl fun J _ => ?_
      unfold c38_hs_off_vacInd
      split_ifs <;> ring
    rw [hnum]
    field_simp
  have h1 : SCClock.hcE G b T (c38_hs_off_vacInd U) =
      SCClock.Zw G b (T \ U) / SCClock.Zw G b T := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this, SCClock.hcE_const hb, mul_one]
  unfold SCClock.hcCov SCClock.hcOcc
  rw [hsum (SCClock.occ y), h1]
  ring

/-- Bounding `|Cov(1_{σ_U = 0}, σ_y)| ≤ |P_{T\U}(σ_y=1) - P_T(σ_y=1)|` (`proof/clocks.md:501`). -/
theorem c38_hs_off_abs_hcCov_vacInd_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T U : Finset V) (y : V) :
    |SCClock.hcCov G b T (c38_hs_off_vacInd U) (SCClock.occ y)| ≤
      |SCClock.hcOcc G b (T \ U) y - SCClock.hcOcc G b T y| := by
  rw [c38_hs_off_hcCov_vacInd hb T U y, abs_mul]
  have hZ1 := SCClock.Zw_pos (G := G) hb (T \ U)
  have hZ2 := SCClock.Zw_pos (G := G) hb T
  have hle : SCClock.Zw G b (T \ U) / SCClock.Zw G b T ≤ 1 :=
    (div_le_one hZ2).mpr (SCClkRows.NP.rd_Zw_mono G hb sdiff_subset)
  have h0 : 0 ≤ SCClock.Zw G b (T \ U) / SCClock.Zw G b T := div_nonneg hZ1.le hZ2.le
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- One-site vacancy deletion step: `|p_{R-x}(y) - p_R(y)| ≤ (1+λ)λ² |N_R(x,y)|` (`proof/clocks.md:502`). -/
theorem c38_hs_off_hcOcc_erase_sub_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    {R : Finset V} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y| ≤
      (1 + lam) * lam ^ 2 * |SCClkRows.ncov G b R x y| := by
  have hlam : 0 ≤ lam := (hb x).trans (hbl x)
  have hcov_sing : SCClock.hcCov G b R (c38_hs_off_vacInd {x}) (SCClock.occ y) =
      -SCClock.hcCov G b R (SCClock.occ x) (SCClock.occ y) := by
    have hfun : c38_hs_off_vacInd ({x} : Finset V) = fun J => 1 - SCClock.occ x J := by
      funext J
      unfold c38_hs_off_vacInd SCClock.occ
      by_cases hxJ : x ∈ J
      · simp [hxJ]
      · have hemp : J ∩ {x} = ∅ := by
          ext v; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
          intro hvJ hvx; exact hxJ (hvx ▸ hvJ)
        simp [hxJ, hemp]
    rw [hfun]
    unfold SCClock.hcCov
    have h1 : SCClock.hcE G b R (fun J => (1 - SCClock.occ x J) * SCClock.occ y J) =
        SCClock.hcE G b R (SCClock.occ y) -
          SCClock.hcE G b R (fun J => SCClock.occ x J * SCClock.occ y J) := by
      unfold SCClock.hcE
      rw [← sub_div, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun J _ => by ring
    have h2 : SCClock.hcE G b R (fun J => 1 - SCClock.occ x J) =
        1 - SCClock.hcE G b R (SCClock.occ x) := by
      have hsub : SCClock.hcE G b R (fun J => 1 - SCClock.occ x J) =
          SCClock.hcE G b R (fun _ => 1) - SCClock.hcE G b R (SCClock.occ x) := by
        unfold SCClock.hcE
        rw [← sub_div, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun J _ => by ring
      rw [hsub, SCClock.hcE_const (G := G) hb R 1]
    rw [h1, h2]
    ring
  have hvac := c38_hs_off_hcCov_vacInd (G := G) hb R {x} y
  rw [sdiff_singleton_eq_erase, hcov_sing] at hvac
  have hZ1 := SCClock.Zw_pos (G := G) hb (R.erase x)
  have hZ2 := SCClock.Zw_pos (G := G) hb R
  have hratio_lb : 1 / (1 + lam) ≤ SCClock.Zw G b (R.erase x) / SCClock.Zw G b R := by
    rw [div_le_div_iff₀ (by linarith) hZ2, one_mul]
    have := SCClkRows.NP.rd_Zw_erase_le G hb hbl R x
    linarith
  have habs_eq : (SCClock.Zw G b (R.erase x) / SCClock.Zw G b R) *
      |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y| =
      |SCClock.hcCov G b R (SCClock.occ x) (SCClock.occ y)| := by
    have := congrArg abs hvac
    rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg hZ1.le hZ2.le)] at this
    exact this.symm
  have hbridge := SCClkRows.NP.rd_bridge (G := G) (T := R) hb hx hy hxy
  have hcov_le : |SCClock.hcCov G b R (SCClock.occ x) (SCClock.occ y)| ≤
      lam ^ 2 * |SCClkRows.ncov G b R x y| := by
    rw [← hbridge, abs_mul, abs_mul, abs_of_nonneg (hb x), abs_of_nonneg (hb y)]
    have hbxby : b x * b y ≤ lam ^ 2 := by
      rw [sq]
      exact mul_le_mul (hbl x) (hbl y) (hb y) hlam
    exact mul_le_mul_of_nonneg_right hbxby (abs_nonneg _)
  have hmul : (1 / (1 + lam)) * |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y| ≤
      lam ^ 2 * |SCClkRows.ncov G b R x y| := by
    calc (1 / (1 + lam)) * |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y|
        ≤ (SCClock.Zw G b (R.erase x) / SCClock.Zw G b R) *
            |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y| :=
          mul_le_mul_of_nonneg_right hratio_lb (abs_nonneg _)
      _ = |SCClock.hcCov G b R (SCClock.occ x) (SCClock.occ y)| := habs_eq
      _ ≤ lam ^ 2 * |SCClkRows.ncov G b R x y| := hcov_le
  have hpos1 : 0 < 1 + lam := by linarith
  calc |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y|
      = (1 + lam) * ((1 / (1 + lam)) *
          |SCClock.hcOcc G b (R.erase x) y - SCClock.hcOcc G b R y|) := by
        field_simp
    _ ≤ (1 + lam) * (lam ^ 2 * |SCClkRows.ncov G b R x y|) :=
        mul_le_mul_of_nonneg_left hmul hpos1.le
    _ = (1 + lam) * lam ^ 2 * |SCClkRows.ncov G b R x y| := by ring

/-- Prefix of `U` strictly preceding `x` in the fixed order `ord` (`proof/clocks.md:502`). -/
def c38_hs_off_before {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) (U : Finset V) (x : V) : Finset V :=
  U.filter (fun z => (ord z).1 < (ord x).1)

/-- Telescoping deletion along the fixed order `ord` (`proof/clocks.md:502`). -/
theorem c38_hs_off_telescope {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) (f : Finset V → ℝ) (T₀ U : Finset V) :
    f (T₀ \ U) - f T₀ =
      ∑ x ∈ U, (f ((T₀ \ c38_hs_off_before ord U x).erase x) -
        f (T₀ \ c38_hs_off_before ord U x)) := by
  induction hn : U.card generalizing U with
  | zero =>
    have hU : U = ∅ := card_eq_zero.mp hn
    subst hU
    simp
  | succ n ih =>
    have hne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨xm, hxmU, hmax⟩ := exists_max_image U (fun x => (ord x).1) hne
    set U' := U.erase xm
    have hcard' : U'.card = n := by
      rw [show U' = U.erase xm from rfl, card_erase_of_mem hxmU, hn]
      omega
    have hbef_m : c38_hs_off_before ord U xm = U' := by
      ext z
      unfold c38_hs_off_before
      simp only [mem_filter, U', mem_erase]
      constructor
      · rintro ⟨hzU, hlt⟩
        exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hzU⟩
      · rintro ⟨hneq, hzU⟩
        refine ⟨hzU, lt_of_le_of_ne (hmax z hzU) ?_⟩
        intro heq
        exact hneq (ord.injective (Fin.ext heq))
    have hbef_other : ∀ x ∈ U', c38_hs_off_before ord U x = c38_hs_off_before ord U' x := by
      intro x hxU'
      have hxm_ne : x ≠ xm := (mem_erase.mp hxU').1
      have hxU : x ∈ U := (mem_erase.mp hxU').2
      have hxlt : (ord x).1 < (ord xm).1 := lt_of_le_of_ne (hmax x hxU) fun heq =>
        hxm_ne (ord.injective (Fin.ext heq))
      ext z
      unfold c38_hs_off_before
      simp only [mem_filter, U', mem_erase]
      constructor
      · rintro ⟨hzU, hlt⟩
        refine ⟨⟨fun h => by subst h; omega, hzU⟩, hlt⟩
      · rintro ⟨⟨_, hzU⟩, hlt⟩
        exact ⟨hzU, hlt⟩
    have hsdiff_eq : (T₀ \ U').erase xm = T₀ \ U := by
      ext z
      simp only [mem_erase, mem_sdiff, U']
      constructor
      · rintro ⟨hzm, hzT, hnot⟩
        exact ⟨hzT, fun hzU => hnot ⟨hzm, hzU⟩⟩
      · rintro ⟨hzT, hzU⟩
        exact ⟨fun h => hzU (h ▸ hxmU), hzT, fun h => hzU h.2⟩
    rw [← add_sum_erase U _ hxmU, hbef_m, hsdiff_eq]
    have hsum' : ∑ x ∈ U', (f ((T₀ \ c38_hs_off_before ord U x).erase x) -
          f (T₀ \ c38_hs_off_before ord U x)) =
        ∑ x ∈ U', (f ((T₀ \ c38_hs_off_before ord U' x).erase x) -
          f (T₀ \ c38_hs_off_before ord U' x)) :=
      sum_congr rfl fun x hx => by rw [hbef_other x hx]
    rw [hsum', ← ih U' hcard']
    ring

/-- Per-entry off-diagonal squared jump bound in terms of `ncov^2` (`proof/clocks.md:501–505`). -/
theorem c38_hs_off_jumpJ_sq_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) (ord : V ≃ Fin (Fintype.card V))
    {u : V → ℝ} (hu : IsHardLabel P l u)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (k : ℕ)
    {A : Finset V} (hA : IsReach P l A) {i : V}
    {ρ : Finset V} {y : V} (hy : y ∈ hardB P l \ SCClkRows.nbH P l i)
    {c₁ : ℝ} (hc1 : 0 < c₁)
    (hplb : 0 < rateJ (hardExp P l u ε) A k y → c₁ ≤ rateJ (hardExp P l u ε) A k y) :
    jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y ^ 2 ≤
      (((1 + lamc d) * lamc d ^ 2 / c₁) ^ 2 * (2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ)) *
        ∑ U ∈ (SCClkRows.nbH P l i ∩ (hardExp P l u ε).avail A).powerset,
          ∑ x ∈ U, SCClkRows.ncov P.GS ((hardExp P l u ε).actK k)
            ((hardExp P l u ε).avail A \ c38_hs_off_before ord U x) x y ^ 2 := by
  set M := hardExp P l u ε
  set Bi := SCClkRows.nbH P l i
  set T₀ := M.avail A
  set b := M.actK k
  set Si := Bi ∩ T₀
  set Kvac := (1 + lamc d) * lamc d ^ 2
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  have hKvac : 0 ≤ Kvac := by positivity
  have hrhs0 : 0 ≤ ∑ U ∈ Si.powerset, ∑ x ∈ U,
      SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases hp : 0 < rateJ M A k y
  · have hyBi : y ∉ Bi := (mem_sdiff.mp hy).2
    have hyA : y ∉ A := by
      intro hmem
      unfold rateJ at hp
      rw [if_pos hmem] at hp
      exact lt_irrefl 0 hp
    have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
    have hA_ind : A ∈ indepSets M.G M.S := hA.1
    have hp_eq : rateJ M A k y = M.postMean A k y := by unfold rateJ; rw [if_neg hyA]
    have hp_pos : 0 < M.postMean A k y := hp_eq ▸ hp
    have hp_lb : c₁ ≤ rateJ M A k y := hplb hp
    have hyT0 : y ∈ T₀ := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hp_pos
    have hb0 : ∀ v, 0 ≤ b v := SCClock.ClockData.actK_nonneg hM k
    have hbl : ∀ v, b v ≤ lamc d :=
      c38_hs_off_actK_le (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
    have hcov_eq : rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y =
        SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) := by
      unfold jumpJ patM
      rw [if_pos hp, hp_eq, mul_sub, ← SCClock.ClockData.postE_pin hM hA_ind k hyA (patInd Bi ρ)]
      unfold SCClock.hcCov SCClock.ClockData.postMean
      rw [SCClock.ClockData.postE_eq_hcE hM hA_ind k,
        SCClock.ClockData.postE_eq_hcE hM hA_ind k,
        SCClock.ClockData.postE_eq_hcE hM hA_ind k]
      have hocc : ∀ J, SCClock.occ y (A ∪ J) = SCClock.occ y J := fun J => by
        unfold SCClock.occ; simp [mem_union, hyA]
      have hfun1 : (fun J => SCClock.occ y (A ∪ J) * patInd Bi ρ (A ∪ J)) =
          (fun J => patInd Bi ρ (A ∪ J) * SCClock.occ y J) := by
        funext J; rw [hocc J, mul_comm]
      have hfun2 : (fun J => SCClock.occ y (A ∪ J)) = SCClock.occ y := funext hocc
      rw [hfun1, hfun2]
      change SCClock.hcE P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J) * SCClock.occ y J) -
        SCClock.hcE P.GS b T₀ (SCClock.occ y) *
          SCClock.hcE P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) = _
      ring
    have hdisj_ASi : Disjoint (A ∩ Bi) Si := by
      rw [disjoint_left]
      intro v hvA hvSi
      exact (SCClock.ClockData.mem_avail.mp (mem_inter.mp hvSi).2).2.1 (mem_inter.mp hvA).1
    have hinter_eq : ∀ J ∈ indepSets P.GS T₀, (A ∪ J) ∩ Bi = (A ∩ Bi) ∪ (J ∩ Si) := by
      intro J hJ
      have hJT : J ⊆ T₀ := (SCClock.mem_indepSets.mp hJ).1
      ext v
      simp only [mem_inter, mem_union, Si]
      constructor
      · rintro ⟨hvA | hvJ, hvBi⟩
        · exact Or.inl ⟨hvA, hvBi⟩
        · exact Or.inr ⟨hvJ, hvBi, hJT hvJ⟩
      · rintro (⟨hvA, hvBi⟩ | ⟨hvJ, hvBi, _⟩)
        · exact ⟨Or.inl hvA, hvBi⟩
        · exact ⟨Or.inr hvJ, hvBi⟩
    by_cases hfeas : A ∩ Bi ⊆ ρ ∧ ρ ⊆ (A ∩ Bi) ∪ Si
    · set ρ₁ := ρ ∩ Si
      have hρ₁_sub : ρ₁ ⊆ Si := inter_subset_right
      have hρ_eq : ρ = (A ∩ Bi) ∪ ρ₁ := by
        ext v
        simp only [mem_union, ρ₁]
        constructor
        · intro hvρ
          rcases mem_union.mp (hfeas.2 hvρ) with h | h
          · exact Or.inl h
          · exact Or.inr (mem_inter.mpr ⟨hvρ, h⟩)
        · rintro (h | h)
          · exact hfeas.1 h
          · exact (mem_inter.mp h).1
      have hpat_eq : ∀ J ∈ indepSets P.GS T₀,
          patInd Bi ρ (A ∪ J) =
            ∑ W ∈ ρ₁.powerset, (-1 : ℝ) ^ W.card * c38_hs_off_vacInd (W ∪ (Si \ ρ₁)) J := by
        intro J hJ
        rw [← c38_hs_off_patInd_eq_sum_vacInd hρ₁_sub J]
        unfold patInd
        rw [hinter_eq J hJ, hρ_eq]
        have hiff : (A ∩ Bi) ∪ (J ∩ Si) = (A ∩ Bi) ∪ ρ₁ ↔ J ∩ Si = ρ₁ := by
          constructor
          · intro h
            have hi' := congrArg (fun S => S ∩ Si) h
            simp only [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hdisj_ASi,
              empty_union] at hi'
            rw [inter_eq_left.mpr inter_subset_right, inter_eq_left.mpr hρ₁_sub] at hi'
            exact hi'
          · intro h; rw [h]
        by_cases hJρ : J ∩ Si = ρ₁
        · rw [if_pos (hiff.mpr hJρ), if_pos hJρ]
        · rw [if_neg (fun h => hJρ (hiff.mp h)), if_neg hJρ]
      have hcov_congr : SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) =
          SCClock.hcCov P.GS b T₀
            (fun J => ∑ W ∈ ρ₁.powerset, (-1 : ℝ) ^ W.card * c38_hs_off_vacInd (W ∪ (Si \ ρ₁)) J)
            (SCClock.occ y) := by
        unfold SCClock.hcCov SCClock.hcE
        congr 1
        · congr 1; exact sum_congr rfl fun J hJ => by dsimp only; rw [hpat_eq J hJ]
        · congr 1; congr 1; exact sum_congr rfl fun J hJ => by dsimp only; rw [hpat_eq J hJ]
      rw [hcov_congr, c38_hs_off_hcCov_sum_left] at hcov_eq
      have hvac_bd : ∀ U ∈ Si.powerset,
          |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd U) (SCClock.occ y)| ≤
            Kvac * ∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by
        intro U hU
        have hUSi : U ⊆ Si := mem_powerset.mp hU
        have hUT0 : U ⊆ T₀ := hUSi.trans inter_subset_right
        have hUBi : U ⊆ Bi := hUSi.trans inter_subset_left
        calc |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd U) (SCClock.occ y)|
            ≤ |SCClock.hcOcc P.GS b (T₀ \ U) y - SCClock.hcOcc P.GS b T₀ y| :=
              c38_hs_off_abs_hcCov_vacInd_le hb0 T₀ U y
          _ = |∑ x ∈ U, (SCClock.hcOcc P.GS b ((T₀ \ c38_hs_off_before ord U x).erase x) y -
                SCClock.hcOcc P.GS b (T₀ \ c38_hs_off_before ord U x) y)| := by
              rw [c38_hs_off_telescope ord (fun R => SCClock.hcOcc P.GS b R y) T₀ U]
          _ ≤ ∑ x ∈ U, |SCClock.hcOcc P.GS b ((T₀ \ c38_hs_off_before ord U x).erase x) y -
                SCClock.hcOcc P.GS b (T₀ \ c38_hs_off_before ord U x) y| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ U, Kvac * |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by
              refine sum_le_sum fun x hxU => ?_
              have hxR : x ∈ T₀ \ c38_hs_off_before ord U x := by
                refine mem_sdiff.mpr ⟨hUT0 hxU, fun h => ?_⟩
                unfold c38_hs_off_before at h
                exact lt_irrefl _ (mem_filter.mp h).2
              have hyR : y ∈ T₀ \ c38_hs_off_before ord U x := by
                refine mem_sdiff.mpr ⟨hyT0, fun h => ?_⟩
                unfold c38_hs_off_before at h
                exact hyBi (hUBi (mem_filter.mp h).1)
              have hxy : x ≠ y := fun h => hyBi (h ▸ hUBi hxU)
              exact c38_hs_off_hcOcc_erase_sub_le hb0 hbl hxR hyR hxy
          _ = Kvac * ∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by
              rw [mul_sum]
      have hmap_sub : ρ₁.powerset.image (fun W => W ∪ (Si \ ρ₁)) ⊆ Si.powerset := by
        intro U hU
        obtain ⟨W, hW, rfl⟩ := mem_image.mp hU
        exact mem_powerset.mpr (union_subset ((mem_powerset.mp hW).trans hρ₁_sub) sdiff_subset)
      have hmap_inj : Set.InjOn (fun W => W ∪ (Si \ ρ₁)) (ρ₁.powerset : Set (Finset V)) := by
        intro W₁ hW₁ W₂ hW₂ heq
        have h1 : W₁ ⊆ ρ₁ := mem_powerset.mp (mem_coe.mp hW₁)
        have h2 : W₂ ⊆ ρ₁ := mem_powerset.mp (mem_coe.mp hW₂)
        have hi' := congrArg (fun S => S ∩ ρ₁) heq
        simp only [union_inter_distrib_right, sdiff_inter_self, union_empty] at hi'
        rw [inter_eq_left.mpr h1, inter_eq_left.mpr h2] at hi'
        exact hi'
      have habs_cov : |rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
          Kvac * ∑ U ∈ Si.powerset, ∑ x ∈ U,
            |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by
        rw [hcov_eq]
        calc |∑ W ∈ ρ₁.powerset, (-1 : ℝ) ^ W.card *
              SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd (W ∪ (Si \ ρ₁))) (SCClock.occ y)|
            ≤ ∑ W ∈ ρ₁.powerset, |(-1 : ℝ) ^ W.card *
                SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd (W ∪ (Si \ ρ₁))) (SCClock.occ y)| :=
              abs_sum_le_sum_abs _ _
          _ = ∑ W ∈ ρ₁.powerset,
                |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd (W ∪ (Si \ ρ₁))) (SCClock.occ y)| := by
              refine sum_congr rfl fun W _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ = ∑ U ∈ ρ₁.powerset.image (fun W => W ∪ (Si \ ρ₁)),
                |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd U) (SCClock.occ y)| :=
              (sum_image (f := fun U =>
                  |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd U) (SCClock.occ y)|)
                (fun W₁ h₁ W₂ h₂ h => hmap_inj h₁ h₂ h)).symm
          _ ≤ ∑ U ∈ Si.powerset,
                |SCClock.hcCov P.GS b T₀ (c38_hs_off_vacInd U) (SCClock.occ y)| :=
              sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => abs_nonneg _
          _ ≤ ∑ U ∈ Si.powerset,
                Kvac * ∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| :=
              sum_le_sum hvac_bd
          _ = Kvac * ∑ U ∈ Si.powerset, ∑ x ∈ U,
                |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by rw [mul_sum]
      have habs_jump : |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
          (Kvac / c₁) * ∑ U ∈ Si.powerset, ∑ x ∈ U,
            |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| := by
        rw [abs_mul, abs_of_pos hp] at habs_cov
        have h1 : c₁ * |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
            Kvac * ∑ U ∈ Si.powerset, ∑ x ∈ U,
              |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y| :=
          (mul_le_mul_of_nonneg_right hp_lb (abs_nonneg _)).trans habs_cov
        rw [div_mul_eq_mul_div, le_div_iff₀ hc1]
        linarith
      have hcs_outer : (∑ U ∈ Si.powerset, ∑ x ∈ U,
            |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2 ≤
          (2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ) *
            ∑ U ∈ Si.powerset, ∑ x ∈ U,
              SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by
        have hSi_le : Si.card ≤ d + 2 :=
          (card_le_card inter_subset_left).trans (L.card_nbH_le P l i)
        have hPow_le : (Si.powerset.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
          rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) hSi_le
        have hcs1 := sq_sum_le_card_mul_sum_sq (s := Si.powerset)
          (f := fun U => ∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|)
        have hinner : ∑ U ∈ Si.powerset,
            (∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2 ≤
            ((d + 2 : ℕ) : ℝ) * ∑ U ∈ Si.powerset, ∑ x ∈ U,
              SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun U hU => ?_
          have hU_card : (U.card : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card (mem_powerset.mp hU)).trans hSi_le
          have hcs2 := sq_sum_le_card_mul_sum_sq (s := U)
            (f := fun x => |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|)
          simp_rw [sq_abs] at hcs2
          exact hcs2.trans (mul_le_mul_of_nonneg_right hU_card
            (sum_nonneg fun _ _ => sq_nonneg _))
        calc (∑ U ∈ Si.powerset, ∑ x ∈ U,
              |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2
            ≤ (Si.powerset.card : ℝ) * ∑ U ∈ Si.powerset,
                (∑ x ∈ U, |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2 := hcs1
          _ ≤ (2 : ℝ) ^ (d + 2) * (((d + 2 : ℕ) : ℝ) * ∑ U ∈ Si.powerset, ∑ x ∈ U,
                SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2) :=
              mul_le_mul hPow_le hinner (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ) * ∑ U ∈ Si.powerset, ∑ x ∈ U,
                SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by ring
      have hsq_j : jumpJ M (SCClkRows.nbH P l) A k i ρ y ^ 2 ≤
          ((Kvac / c₁) * ∑ U ∈ Si.powerset, ∑ x ∈ U,
            |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_jump 2
      rw [mul_pow] at hsq_j
      calc jumpJ M (SCClkRows.nbH P l) A k i ρ y ^ 2
          ≤ (Kvac / c₁) ^ 2 * (∑ U ∈ Si.powerset, ∑ x ∈ U,
              |SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y|) ^ 2 := hsq_j
        _ ≤ (Kvac / c₁) ^ 2 * ((2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ) *
              ∑ U ∈ Si.powerset, ∑ x ∈ U,
                SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2) :=
            mul_le_mul_of_nonneg_left hcs_outer (sq_nonneg _)
        _ = (Kvac / c₁) ^ 2 * (2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ) *
              ∑ U ∈ Si.powerset, ∑ x ∈ U,
                SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by ring
    · have hpat0 : ∀ J ∈ indepSets P.GS T₀, patInd Bi ρ (A ∪ J) = 0 := by
        intro J hJ
        unfold patInd
        rw [if_neg]
        intro heq
        apply hfeas
        rw [← heq, hinter_eq J hJ]
        exact ⟨subset_union_left, union_subset subset_union_left
          (inter_subset_right.trans subset_union_right)⟩
      have hcov0 : SCClock.hcCov P.GS b T₀ (fun J => patInd Bi ρ (A ∪ J)) (SCClock.occ y) = 0 := by
        unfold SCClock.hcCov SCClock.hcE
        have h1 : ∑ J ∈ indepSets P.GS T₀,
            (∏ v ∈ J, b v) * (patInd Bi ρ (A ∪ J) * SCClock.occ y J) = 0 :=
          sum_eq_zero fun J hJ => by rw [hpat0 J hJ, zero_mul, mul_zero]
        have h2 : ∑ J ∈ indepSets P.GS T₀, (∏ v ∈ J, b v) * patInd Bi ρ (A ∪ J) = 0 :=
          sum_eq_zero fun J hJ => by rw [hpat0 J hJ, mul_zero]
        rw [h1, h2]; simp
      rw [hcov0] at hcov_eq
      have hj0 : jumpJ M (SCClkRows.nbH P l) A k i ρ y = 0 :=
        (mul_eq_zero.mp hcov_eq).resolve_left hp.ne'
      rw [hj0, zero_pow (by norm_num)]
      positivity
  · have hj0 : jumpJ M (SCClkRows.nbH P l) A k i ρ y = 0 := by unfold jumpJ; rw [if_neg hp]
    rw [hj0, zero_pow (by norm_num)]
    positivity

/-- Reduction of the sum of squared `ncov` over `(i, U, x, y)` to `2^{d+2}` calls to `RowsLe` (`proof/clocks.md:503`). -/
theorem c38_hs_off_sum_ncov_le_rows {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) (ord : V ≃ Fin (Fintype.card V))
    {T₀ : Finset V} (hT₀ : T₀ ⊆ SCClkRows.extV P l)
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    {ZZ : ℝ} (hZZ : RowsLe P l ZZ) :
    ∑ i ∈ sepRoots P l, ∑ U ∈ (SCClkRows.nbH P l i ∩ T₀).powerset, ∑ x ∈ U,
        ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
          SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 ≤
      (2 : ℝ) ^ (d + 2) * ZZ := by
  classical
  set K := 2 ^ (d + 2)
  set Si : V → Finset V := fun i => SCClkRows.nbH P l i ∩ T₀
  set Uof : V → Fin K → Finset V := fun i s =>
    if h : s.1 < (Si i).powerset.card then (((Si i).powerset.equivFin).symm ⟨s.1, h⟩).1 else ∅
  set mdl : Fin K → V → Finset V × (V → ℝ) := fun s x =>
    if hx : ∃ i ∈ sepRoots P l, x ∈ SCClkRows.nbH P l i then
      (T₀ \ c38_hs_off_before ord (Uof (Classical.choose hx) s) x, b)
    else (∅, fun _ => 0)
  have hmdl_valid : ∀ s x, SCClkRows.IsModel P l (mdl s x).1 (mdl s x).2 := by
    intro s x
    simp only [mdl]
    split_ifs
    · exact ⟨sdiff_subset.trans hT₀, hb⟩
    · exact ⟨empty_subset _, fun _ => ⟨le_rfl, (lamc_pos hd).le⟩⟩
  have hmdl_at : ∀ s {i x : V}, i ∈ sepRoots P l → x ∈ SCClkRows.nbH P l i →
      mdl s x = (T₀ \ c38_hs_off_before ord (Uof i s) x, b) := by
    intro s i x hi hx
    have hex : ∃ i' ∈ sepRoots P l, x ∈ SCClkRows.nbH P l i' := ⟨i, hi, hx⟩
    simp only [mdl, dif_pos hex]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = i := L.block_unique hch.1 hi hch.2 hx
    rw [heq]
  have hUof_sub : ∀ i s, Uof i s ⊆ SCClkRows.nbH P l i := by
    intro i s
    simp only [Uof]
    split_ifs with h
    · exact (mem_powerset.mp (((Si i).powerset.equivFin).symm ⟨s.1, h⟩).2).trans inter_subset_left
    · exact empty_subset _
  have hsdiff_biUnion : ∀ i ∈ sepRoots P l,
      hardB P l \ SCClkRows.nbH P l i = ((sepRoots P l).erase i).biUnion (SCClkRows.nbH P l) := by
    intro i hi
    ext y
    simp only [mem_sdiff, L.mem_hardB, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨⟨j, hj, hyj⟩, hyi⟩
      exact ⟨j, ⟨fun h => hyi (h ▸ hyj), hj⟩, hyj⟩
    · rintro ⟨j, ⟨hji, hj⟩, hyj⟩
      exact ⟨⟨j, hj, hyj⟩, fun hyi => hji (L.block_unique hj hi hyj hyi)⟩
  have hslot : ∀ s : Fin K,
      ∑ i ∈ sepRoots P l, ∑ x ∈ Uof i s, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
        SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord (Uof i s) x) x y ^ 2 ≤ ZZ := by
    intro s
    refine le_trans ?_ (hZZ (mdl s) (hmdl_valid s))
    unfold SCClkRows.rowsQ
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sepRoots_subset P l) fun _ _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    refine sum_le_sum fun i hi => ?_
    calc ∑ x ∈ Uof i s, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
            SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord (Uof i s) x) x y ^ 2
        = ∑ x ∈ Uof i s, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
            SCClkRows.ncov P.GS (mdl s x).2 (mdl s x).1 x y ^ 2 :=
          sum_congr rfl fun x hx => by rw [hmdl_at s hi (hUof_sub i s hx)]
      _ ≤ ∑ x ∈ SCClkRows.nbH P l i, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
            SCClkRows.ncov P.GS (mdl s x).2 (mdl s x).1 x y ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (hUof_sub i s) fun _ _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _
      _ ≤ ∑ x ∈ SCClkRows.nbH P l i, ∑ j ∈ (SCForest.exX P l).erase i,
            ∑ y ∈ (SCClkRows.nbH P l j).erase x,
              SCClkRows.ncov P.GS (mdl s x).2 (mdl s x).1 x y ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          rw [hsdiff_biUnion i hi, sum_biUnion]
          · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
              (erase_subset_erase i (sepRoots_subset P l)) fun _ _ _ =>
                sum_nonneg fun _ _ => sq_nonneg _)
            refine sum_le_sum fun j hj => ?_
            have hji : j ≠ i := (mem_erase.mp hj).1
            have hj_sep : j ∈ sepRoots P l := (mem_erase.mp hj).2
            have hx_not : x ∉ SCClkRows.nbH P l j := fun hxj =>
              hji (L.block_unique hj_sep hi hxj hx)
            rw [erase_eq_of_notMem hx_not]
          · exact (L.pairwiseDisjoint_nbH P l).subset
              (coe_subset.mpr (erase_subset i (sepRoots P l)))
  let F : V → Finset V → ℝ := fun i U =>
    ∑ x ∈ U, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
      SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2
  have hF0 : ∀ i U, 0 ≤ F i U := fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hdom : ∀ i ∈ sepRoots P l,
      ∑ U ∈ (Si i).powerset, F i U ≤ ∑ s : Fin K, F i (Uof i s) := by
    intro i _
    have hcard : (Si i).powerset.card ≤ K := by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num)
        ((card_le_card inter_subset_left).trans (L.card_nbH_le P l i))
    calc ∑ U ∈ (Si i).powerset, F i U
        = ∑ t : Fin (Si i).powerset.card, F i (((Si i).powerset.equivFin).symm t).1 := by
          rw [← Finset.sum_coe_sort ((Si i).powerset)]
          exact (Equiv.sum_comp ((Si i).powerset.equivFin).symm
            (fun U : (Si i).powerset => F i U.1)).symm
      _ = ∑ t : Fin (Si i).powerset.card, F i (Uof i (Fin.castLE hcard t)) := by
          refine sum_congr rfl fun t _ => ?_
          simp only [Uof]
          rw [dif_pos (by simp only [Fin.val_castLE]; exact t.2)]
          rfl
      _ = ∑ s ∈ (univ : Finset (Fin (Si i).powerset.card)).map (Fin.castLEEmb hcard),
            F i (Uof i s) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ s : Fin K, F i (Uof i s) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hF0 _ _
  calc ∑ i ∈ sepRoots P l, ∑ U ∈ (Si i).powerset, F i U
      ≤ ∑ i ∈ sepRoots P l, ∑ s : Fin K, F i (Uof i s) := sum_le_sum hdom
    _ = ∑ s : Fin K, ∑ i ∈ sepRoots P l, F i (Uof i s) := sum_comm
    _ ≤ ∑ _s : Fin K, ZZ := sum_le_sum fun s _ => hslot s
    _ = (2 : ℝ) ^ (d + 2) * ZZ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, K, Nat.cast_pow,
          Nat.cast_ofNat]

/-- Core proof of `C38HSOffStmt d` from any uniform lower bound on positive `rateJ` (`proof/clocks.md:500–505`). -/
theorem c38_hs_off_of_rateJ_lb {d : ℕ} (hd : 2 ≤ d)
    (hlb : ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
        IsHardLabel P l u → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P l A → ∀ y ∈ hardB P l,
            0 < rateJ (hardExp P l u ε) A k y → c₁ ≤ rateJ (hardExp P l u ε) A k y) :
    C38HSOffStmt d := by
  obtain ⟨c₁, hc1, hrlb⟩ := hlb
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  set Kvac := (1 + lamc d) * lamc d ^ 2
  set C1 : ℝ := (Kvac / c₁) ^ 2 * (2 : ℝ) ^ (d + 2) * ((d + 2 : ℕ) : ℝ)
  set C : ℝ := C1 * (2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ (d + 2)
  refine ⟨C, by positivity, fun V _ _ P l u hu ZZ hZZ ε hε0 hε1 k hk A hA => ?_⟩
  set M := hardExp P l u ε
  set T₀ := M.avail A
  set b := M.actK k
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
  have hT₀ : T₀ ⊆ SCClkRows.extV P l := fun v hv => (SCClock.ClockData.mem_avail.mp hv).1
  have hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d := fun v =>
    ⟨SCClock.ClockData.actK_nonneg hM k v,
      c38_hs_off_actK_le (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k v⟩
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hinner : ∀ i ∈ sepRoots P l,
      ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
        jumpJ M (SCClkRows.nbH P l) A k i ρ y ^ 2 ≤
      C1 * (2 : ℝ) ^ (d + 2) *
        ∑ U ∈ (SCClkRows.nbH P l i ∩ T₀).powerset, ∑ x ∈ U,
          ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
            SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by
    intro i _
    set Bi := SCClkRows.nbH P l i
    set Si := Bi ∩ T₀
    have hPow : (Bi.powerset.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i)
    have hswap : ∑ y ∈ hardB P l \ Bi, ∑ U ∈ Si.powerset, ∑ x ∈ U,
          SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 =
        ∑ U ∈ Si.powerset, ∑ x ∈ U, ∑ y ∈ hardB P l \ Bi,
          SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun U _ => sum_comm
    have hsum0 : 0 ≤ ∑ U ∈ Si.powerset, ∑ x ∈ U, ∑ y ∈ hardB P l \ Bi,
        SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ ρ ∈ Bi.powerset, ∑ y ∈ hardB P l \ Bi, jumpJ M (SCClkRows.nbH P l) A k i ρ y ^ 2
        ≤ ∑ _ρ ∈ Bi.powerset, ∑ y ∈ hardB P l \ Bi,
            C1 * ∑ U ∈ Si.powerset, ∑ x ∈ U,
              SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 :=
          sum_le_sum fun ρ _ => sum_le_sum fun y hy =>
            c38_hs_off_jumpJ_sq_le hd P l ord hu hε0 hε1 k hA hy hc1
              (hrlb V P l u hu ε hε0 hε1 k hk A hA y (mem_sdiff.mp hy).1)
      _ = (Bi.powerset.card : ℝ) * (C1 * ∑ U ∈ Si.powerset, ∑ x ∈ U, ∑ y ∈ hardB P l \ Bi,
            SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2) := by
          rw [sum_const, nsmul_eq_mul, ← mul_sum, hswap]
      _ ≤ (2 : ℝ) ^ (d + 2) * (C1 * ∑ U ∈ Si.powerset, ∑ x ∈ U, ∑ y ∈ hardB P l \ Bi,
            SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2) :=
          mul_le_mul_of_nonneg_right hPow (by positivity)
      _ = C1 * (2 : ℝ) ^ (d + 2) * ∑ U ∈ Si.powerset, ∑ x ∈ U, ∑ y ∈ hardB P l \ Bi,
            SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by ring
  calc ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          ∑ y ∈ hardB P l \ SCClkRows.nbH P l i, jumpJ M (SCClkRows.nbH P l) A k i ρ y ^ 2
      ≤ ∑ i ∈ sepRoots P l, C1 * (2 : ℝ) ^ (d + 2) *
          ∑ U ∈ (SCClkRows.nbH P l i ∩ T₀).powerset, ∑ x ∈ U,
            ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
              SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 :=
        sum_le_sum hinner
    _ = C1 * (2 : ℝ) ^ (d + 2) *
          ∑ i ∈ sepRoots P l, ∑ U ∈ (SCClkRows.nbH P l i ∩ T₀).powerset, ∑ x ∈ U,
            ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
              SCClkRows.ncov P.GS b (T₀ \ c38_hs_off_before ord U x) x y ^ 2 := by
        rw [← mul_sum]
    _ ≤ C1 * (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ (d + 2) * ZZ) :=
        mul_le_mul_of_nonneg_left (c38_hs_off_sum_ncov_le_rows hd P l ord hT₀ hb hZZ)
          (by positivity)
    _ = C * ZZ := by simp only [C]; ring

/-- Uniform lower bound on positive announcement rates `rateJ` (`proof/clocks.md:491`). -/
theorem c38_hs_off_rateJ_lb {d : ℕ} (hd : 2 ≤ d) :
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
      c38_hs_off_actK_le (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
    rw [hrate, hmean_eq]
    refine le_trans (div_le_div_of_nonneg_right hact_lb hKpos.le) ?_
    exact SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
      (SCClock.ClockData.actK_nonneg hM k) hM_le hyav

/-- Frozen sub-node `c38_hs_off` in round-1 `PlanSig` signature (`SCClkHardSubNodes.lean:62`). -/
theorem c38_hs_off {d : ℕ} (hd : 2 ≤ d)
    (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d) : C38HSOffStmt d := by
  obtain ⟨c₁, hc1, hrlb⟩ := H_rate_lb
  exact c38_hs_off_of_rateJ_lb hd
    ⟨c₁, hc1, fun V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB hpos =>
      ((hrlb V P l u hu ε hε0 hε1 k hk A hA y hyB).2 hpos).1⟩

end N

/-- Frozen sub-node `c38_hs_off` in the skeleton namespace (`SCClkHardSubNodes.lean:62`). -/
theorem c38_hs_off_proof {d : ℕ} (hd : 2 ≤ d) : C38HSOffStmt d :=
  N.c38_hs_off_of_rateJ_lb hd (N.c38_hs_off_rateJ_lb hd)

end SCClkHard
end CritFPTAS
