import CritFPTAS.SCObsDefs
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# SC-OBS (obligation `scobs`): the five nodes proved in round 0 (node file, sorry-free)

Round-1 plan (report `formalization/reports/SCOBS-design.md` §11). The proofs of the five nodes
proved in place in the template `SCObsNodes.lean` during round 0 (report §9) are copied here
**verbatim** (statement and proof), in namespace `CritFPTAS.SCObs.N`, so that the final assembly
`SCObsFinal.lean` can use them without importing the template (which still contains `sorry`):
`N.kObs_le_split`, `N.obsF_zero`, `N.obsF_cont`, `N.obsF_eq_rec`, `N.lr_terminal`. None of them
assumes another node (`may_assume` empty). Frozen-match check: scratch
`scratch/scobs/plan/MatchDone.lean`
(`example : type_of% @SCObs.<node> = type_of% @SCObs.N.<node> := rfl`, 5/5).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- **Split of `K_v`** into the selected routes and the remaining paths (observations.md §1: "the
required contribution to (O2)" of the selected routes, and "The resulting norm for the remaining
paths"): `M_k = M_k^sel + M_k^rem`, Minkowski for `N_k` (a weighted `ℓ^{1+b}` norm) and
`(x+y)^{1+1/b} ≤ 2^{1/b}(x^{1+1/b} + y^{1+1/b})`. May assume: none. -/
theorem kObs_le_split {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) (D : Finset V) {b : ℝ} (hb : 0 < b) (v : V) :
    Kobs H d D b v ≤ 2 ^ (1 / b) * (KSel H d D b v + KRem H d D b v) := by
  -- the pointwise split `M_k = M_k^sel + M_k^rem`
  have hsplit : ∀ (k : ℕ) (z : V), Mk H d D v k z = MkSel H d D v k z + MkRem H d D v k z := by
    intro k z
    unfold Mk MkSel MkRem
    by_cases hz : z ∈ D
    · simp only [hz, true_and, if_true]
      by_cases hs : selPath H v z ∈ pl H v z ∧ k ≤ dVis D (selPath H v z) ∧
          dVis D (selPath H v z) < 2 * k
      · rw [if_pos hs]
        have hmem : selPath H v z ∈ (pl H v z).filter
            (fun l => k ≤ dVis D l ∧ dVis D l < 2 * k) := mem_filter.mpr ⟨hs.1, hs.2⟩
        rw [← add_sum_erase _ _ hmem]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext l; simp only [mem_erase, mem_filter]; tauto
      · rw [if_neg hs, zero_add]
        refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_filter]
        constructor
        · rintro ⟨hl, hk⟩
          refine ⟨hl, fun he => hs ?_, hk⟩
          subst he; exact ⟨hl, hk⟩
        · rintro ⟨hl, _, hk⟩; exact ⟨hl, hk⟩
    · simp [hz]
  have hSel0 : ∀ k z, 0 ≤ MkSel H d D v k z := by
    intro k z; unfold MkSel; split_ifs
    · exact wd_nonneg d _
    · exact le_rfl
  have hRem0 : ∀ k z, 0 ≤ MkRem H d D v k z := by
    intro k z; unfold MkRem; split_ifs
    · exact sum_nonneg fun l _ => wd_nonneg d l
    · exact le_rfl
  have hp1 : (1 : ℝ) ≤ 1 + b := by linarith
  have hq1 : (1 : ℝ) ≤ 1 + 1 / b := by
    have h1 : 0 < 1 / b := by positivity
    linarith
  -- Minkowski for `N_k`
  have hmink : ∀ k : ℕ, Nk D b k (Mk H d D v k) ≤
      Nk D b k (MkSel H d D v k) + Nk D b k (MkRem H d D v k) := by
    intro k
    unfold Nk
    have hk : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
    have e : ∀ f : V → ℝ, (∀ z, 0 ≤ f z) →
        ((k : ℝ)⁻¹ * ∑ z ∈ D, |f z| ^ (1 + b)) ^ (1 / (1 + b)) =
          ((k : ℝ)⁻¹) ^ (1 / (1 + b)) * (∑ z ∈ D, f z ^ (1 + b)) ^ (1 / (1 + b)) := by
      intro f hf
      rw [Real.mul_rpow hk (sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 2
      exact sum_congr rfl fun z _ => by rw [abs_of_nonneg (hf z)]
    have hM0 : ∀ z, 0 ≤ Mk H d D v k z := fun z => by
      rw [hsplit]; exact add_nonneg (hSel0 k z) (hRem0 k z)
    rw [e _ hM0, e _ (hSel0 k), e _ (hRem0 k), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk _)
    simp only [hsplit k]
    exact Real.Lp_add_le_of_nonneg D hp1 (fun z _ => hSel0 k z) (fun z _ => hRem0 k z)
  -- the power mean step
  have hpow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x + y) ^ (1 + 1 / b) ≤ 2 ^ (1 / b) * (x ^ (1 + 1 / b) + y ^ (1 + 1 / b)) := by
    intro x y hx hy
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hq1
    have h' := NNReal.coe_le_coe.mpr h
    push_cast at h'
    rwa [show 1 + 1 / b - 1 = 1 / b by ring] at h'
  have hN0 : ∀ (k : ℕ) (f : V → ℝ), 0 ≤ Nk D b k f := by
    intro k f; unfold Nk
    exact Real.rpow_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  unfold Kobs KSel KRem
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc Nk D b (2 ^ j) (Mk H d D v (2 ^ j)) ^ (1 + 1 / b)
      ≤ (Nk D b (2 ^ j) (MkSel H d D v (2 ^ j)) + Nk D b (2 ^ j) (MkRem H d D v (2 ^ j))) ^
          (1 + 1 / b) := Real.rpow_le_rpow (hN0 _ _) (hmink _) (by linarith)
    _ ≤ 2 ^ (1 / b) * (Nk D b (2 ^ j) (MkSel H d D v (2 ^ j)) ^ (1 + 1 / b) +
          Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ^ (1 + 1 / b)) :=
        hpow _ _ (hN0 _ _) (hN0 _ _)

/-- **Limit identification at `u = 0`** (observations.md §3, end: "In the limit the information
determines `σ_D`, and given these spins its remaining randomness is independent of the other
spins"): at `u = 0` exactly the configurations with `A = I ∩ D` survive, and the posterior with
`D ∖ A` at activity `0` is `π[· | σ_D]`. May assume: none. -/
theorem obsF_zero {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c : ℝ) : obsF H lam D w c 0 = obsMoment H lam D w c := by
  set M := clockOf H lam D 0 with hMdef
  have hav : ∀ A : Finset V, M.avail A = availU H A := by
    intro A; ext v; rw [ClockData.mem_avail]; unfold availU; rw [mem_filter]; exact Iff.rfl
  have hind : ∀ I, I ∈ indepSets H univ ↔ I ∈ indepSets M.G M.S := fun I => Iff.rfl
  -- the key identity on configurations of positive weight
  have key : ∀ I ∈ indepSets H univ, (∏ v ∈ I, lam v) ≠ 0 → ∀ i,
      pmU H lam D 0 (I ∩ D) i = condOcc H lam D i I := by
    intro I hI hP i
    have hpos : ∀ v ∈ I, 0 < lam v := fun v hv =>
      lt_of_le_of_ne (hlam v) (fun h => hP (prod_eq_zero hv h.symm))
    set A := I ∩ D with hA
    have hAI : A ⊆ I := inter_subset_left
    have hAD : A ⊆ D := inter_subset_right
    have hAind : A ∈ indepSets M.G M.S := by
      rw [mem_indepSets] at hI ⊢
      exact ⟨subset_univ _, fun x hx y hy => hI.2 x (hAI hx) y (hAI hy)⟩
    have hPA : 0 < ∏ v ∈ A, lam v := prod_pos fun v hv => hpos v (hAI hv)
    set S := (indepSets H univ).filter (fun J => J ∩ D = A) with hS
    have hIS : I ∈ S := mem_filter.mpr ⟨hI, rfl⟩
    have hAJ : ∀ J ∈ S, A ⊆ J := fun J hJ => by
      rw [← (mem_filter.mp hJ).2]; exact inter_subset_left
    have hden : 0 < ∑ J ∈ S, ∏ v ∈ J, lam v := by
      refine sum_pos' (fun J _ => prod_nonneg fun v _ => hlam v) ⟨I, hIS, ?_⟩
      exact prod_pos hpos
    have hR : condOcc H lam D i I =
        (∑ J ∈ S, (∏ v ∈ J, lam v) * SCClock.occ i J) / ∑ J ∈ S, ∏ v ∈ J, lam v := rfl
    by_cases hiA : i ∈ A
    · -- `i ∈ A`: every configuration in `S` contains `i`
      have hL : pmU H lam D 0 A i = 1 := by unfold pmU; rw [if_pos hiA]
      rw [hL, hR]
      have : ∀ J ∈ S, (∏ v ∈ J, lam v) * SCClock.occ i J = ∏ v ∈ J, lam v := fun J hJ => by
        simp [SCClock.occ, hAJ J hJ hiA]
      rw [sum_congr rfl this, div_self hden.ne']
    · -- `i ∉ A`: reindex `S` by `J ↦ J \ A` onto the `D`-free configurations of `V − N[A]`
      have hL : pmU H lam D 0 A i = hcOcc H (actU lam D 0) (availU H A) i := by
        unfold pmU; rw [if_neg hiA]
      set T := (indepSets H (availU H A)).filter (fun J => J ∩ D = ∅) with hT
      have hzero : ∀ (g : Finset V → ℝ), ∑ J ∈ indepSets H (availU H A),
          (∏ v ∈ J, actU lam D 0 v) * g J = ∑ J ∈ T, (∏ v ∈ J, lam v) * g J := by
        intro g
        rw [hT, sum_filter]
        refine sum_congr rfl fun J _ => ?_
        split_ifs with hJD
        · congr 1
          refine prod_congr rfl fun v hv => ?_
          have : v ∉ D := fun hvD => by
            have : v ∈ J ∩ D := mem_inter.mpr ⟨hv, hvD⟩
            rw [hJD] at this; exact notMem_empty v this
          simp [actU, this]
        · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hJD
          rw [mem_inter] at hv
          have : ∏ v ∈ J, actU lam D 0 v = 0 := prod_eq_zero hv.1 (by simp [actU, hv.2])
          rw [this, zero_mul]
      have hbij : ∀ (g : Finset V → ℝ), ∑ J ∈ S, (∏ v ∈ J, lam v) * g J =
          (∏ v ∈ A, lam v) * ∑ J ∈ T, (∏ v ∈ J, lam v) * g (A ∪ J) := by
        intro g
        rw [mul_sum]
        refine sum_bij' (fun J _ => J \ A) (fun J _ => A ∪ J) ?_ ?_ ?_ ?_ ?_
        · intro J hJ
          have hJ' := mem_filter.mp hJ
          have h1 := ClockData.sdiff_mem_indep_avail (M := M) (hAJ J hJ) ((hind J).mp hJ'.1)
          rw [hav] at h1
          refine mem_filter.mpr ⟨h1, ?_⟩
          rw [eq_empty_iff_forall_notMem]
          intro v hv
          rw [mem_inter, mem_sdiff] at hv
          apply hv.1.2
          rw [← hJ'.2]
          exact mem_inter.mpr ⟨hv.1.1, hv.2⟩
        · intro J hJ
          have hJ' := mem_filter.mp hJ
          have hJa : J ∈ indepSets M.G (M.avail A) := by rw [hav]; exact hJ'.1
          refine mem_filter.mpr ⟨(hind _).mpr (ClockData.union_mem_indep hAind hJa), ?_⟩
          rw [union_inter_distrib_right, hJ'.2, union_empty, inter_eq_left.mpr hAD]
        · intro J hJ; exact union_sdiff_of_subset (hAJ J hJ)
        · intro J hJ
          have hJa : J ∈ indepSets M.G (M.avail A) := by rw [hav]; exact (mem_filter.mp hJ).1
          rw [union_sdiff_left]
          exact sdiff_eq_self_of_disjoint (ClockData.disjoint_of_mem_avail hJa)
        · intro J hJ
          rw [union_sdiff_of_subset (hAJ J hJ), ← prod_sdiff (hAJ J hJ)]
          ring
      have hocc : ∀ J, SCClock.occ i (A ∪ J) = SCClock.occ i J := fun J => by simp [SCClock.occ, hiA]
      have hnum := hbij (fun J => SCClock.occ i J)
      have hdenS := hbij (fun _ => 1)
      simp only [mul_one] at hdenS
      have hZ := hzero (fun _ => 1)
      simp only [mul_one] at hZ
      have hN := hzero (fun J => SCClock.occ i J)
      rw [hL, hR]
      unfold hcOcc hcE
      rw [hN, hnum, hdenS]
      simp only [hocc]
      rw [mul_div_mul_left _ _ hPA.ne']
      unfold Zw
      rw [hZ]
  unfold obsF obsMoment hcE
  congr 1
  refine sum_congr rfl fun I hI => ?_
  have hinner : ∑ A ∈ (I ∩ D).powerset, (1 - (0 : ℝ)) ^ A.card * (0 : ℝ) ^ ((I ∩ D) \ A).card *
      Real.exp (c * ∑ i, w i * |pmU H lam D 0 A i - pOcc H lam i| ^ 4) =
      Real.exp (c * ∑ i, w i * |pmU H lam D 0 (I ∩ D) i - pOcc H lam i| ^ 4) := by
    rw [sum_eq_single (I ∩ D)]
    · simp
    · intro A hA hne
      have : ((I ∩ D) \ A).Nonempty := by
        rw [sdiff_nonempty]; intro h; exact hne (subset_antisymm (mem_powerset.mp hA) h)
      rw [zero_pow (card_ne_zero.mpr this)]; simp
    · intro h; exact absurd (mem_powerset_self _) h
  dsimp only
  rw [hinner]
  by_cases hP : ∏ v ∈ I, lam v = 0
  · rw [hP, zero_mul, zero_mul]
  · simp only [key I hI hP]

/-- **Continuity at `u = 0`** (replaces "Apply Fatou's lemma": a finite sum of rational functions of
`u` whose denominators `Zw ≥ 1` do not vanish). May assume: none. -/
theorem obsF_cont {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c : ℝ) : ContinuousWithinAt (fun u => obsF H lam D w c u) (Set.Ioo 0 1) 0 := by
  apply ContinuousAt.continuousWithinAt
  have hact : ∀ v, Continuous (fun u : ℝ => actU lam D u v) := by
    intro v; unfold actU; split_ifs
    · exact continuous_const.mul continuous_id
    · exact continuous_const
  have hprod : ∀ J : Finset V, Continuous (fun u : ℝ => ∏ v ∈ J, actU lam D u v) := fun J =>
    continuous_finsetProd J (fun v _ => hact v)
  have hZw : ∀ T, Continuous (fun u : ℝ => Zw H (actU lam D u) T) := fun T =>
    continuous_finsetSum _ (fun J _ => hprod J)
  have hnum : ∀ T i, Continuous (fun u : ℝ =>
      ∑ J ∈ indepSets H T, (∏ v ∈ J, actU lam D u v) * SCClock.occ i J) := fun T i =>
    continuous_finsetSum _ (fun J _ => (hprod J).mul continuous_const)
  have hact0 : ∀ v, 0 ≤ actU lam D 0 v := by
    intro v; unfold actU; split_ifs
    · simp
    · exact hlam v
  have hpm : ∀ A i, ContinuousAt (fun u : ℝ => pmU H lam D u A i) 0 := by
    intro A i
    by_cases hiA : i ∈ A
    · simp only [pmU, hiA, if_true]; exact continuousAt_const
    · simp only [pmU, hiA, if_false]
      unfold hcOcc hcE
      exact (hnum _ i).continuousAt.div (hZw _).continuousAt (Zw_pos (G := H) hact0 _).ne'
  unfold obsF hcE
  refine ContinuousAt.div_const ?_ _
  refine tendsto_finsetSum _ fun I _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetSum _ fun A _ => ?_
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · exact ((continuous_const.sub continuous_id).pow _).continuousAt
  · exact (continuous_id.pow _).continuousAt
  · refine Real.continuous_exp.continuousAt.comp ?_
    refine continuousAt_const.mul ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    refine continuousAt_const.mul ?_
    exact (((hpm A i).sub continuousAt_const).abs).pow 4

/-- **The record law is the static realization** at `u = (1−ε)^K` (SCCLOCK `margLaw_eq`,
`sum_recs_recW_mul`, `postE_eq_hcE`: given `σ = I`, each site of `I ∩ D` is announced by step `K`
independently with probability `1 − (1−ε)^K`, and the posterior is hard-core on `V − N[A]` at
`λ(1−ε)^K` on `D`). May assume: none. -/
theorem obsF_eq_rec {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) (w : V → ℝ)
    (c ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (K : ℕ) :
    recMoment H lam D w c ε K = obsF H lam D w c ((1 - ε) ^ K) := by
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε0, hε1⟩
  have hεM : (clockOf H lam D ε).ε = ε := rfl
  have hBM : (clockOf H lam D ε).B = D := rfl
  -- posterior means are the static ones
  have hpm : ∀ I ∈ indepSets H univ, ∀ A ∈ (I ∩ D).powerset, ∀ i,
      (clockOf H lam D ε).postMean A K i = pmU H lam D ((1 - ε) ^ K) A i := by
    intro I hI A hA i
    have hAI : A ⊆ I := (mem_powerset.mp hA).trans inter_subset_left
    have hAind : A ∈ indepSets (clockOf H lam D ε).G (clockOf H lam D ε).S := by
      rw [mem_indepSets] at hI ⊢
      exact ⟨subset_univ _, fun x hx y hy => hI.2 x (hAI hx) y (hAI hy)⟩
    unfold ClockData.postMean
    rw [ClockData.postE_eq_hcE hM hAind K]
    unfold pmU
    split_ifs with hiA
    · have : (fun J => SCClock.occ i (A ∪ J)) = fun _ => (1 : ℝ) := by
        funext J; simp [SCClock.occ, hiA]
      rw [this, hcE_const (ClockData.actK_nonneg hM K)]
    · have : (fun J => SCClock.occ i (A ∪ J)) = SCClock.occ i := by
        funext J; simp [SCClock.occ, hiA]
      have hact : (clockOf H lam D ε).actK K = actU lam D ((1 - ε) ^ K) := by
        funext v; simp only [ClockData.actK, actU, clockOf]; congr
      have hav : (clockOf H lam D ε).avail A = availU H A := by
        ext v
        rw [ClockData.mem_avail]
        unfold availU
        rw [mem_filter]
        exact Iff.rfl
      have hG : (clockOf H lam D ε).G = H := rfl
      rw [this, hact, hav]
      unfold hcOcc
      rfl
  unfold recMoment
  simp only [ClockData.recordProb, sum_mul]
  rw [sum_comm]
  unfold obsF hcE
  rw [sum_div]
  refine sum_congr rfl fun I hI => ?_
  have hrec := ClockData.sum_recs_recW_mul (M := clockOf H lam D ε) I K
    (fun A => Real.exp (c * ∑ i, w i *
      |(clockOf H lam D ε).postMean A K i - pOcc H lam i| ^ 4))
  rw [hεM, hBM] at hrec
  have hg : (clockOf H lam D ε).gibbs I = (∏ v ∈ I, lam v) / Zw H lam univ := by
    unfold ClockData.gibbs
    rw [if_pos (show I ∈ indepSets (clockOf H lam D ε).G (clockOf H lam D ε).S from hI)]
    rfl
  calc ∑ r ∈ (clockOf H lam D ε).recs K, (clockOf H lam D ε).gibbs I *
        (clockOf H lam D ε).recW I r * Real.exp (c * ∑ i, w i *
          |(clockOf H lam D ε).postMean (annSet r) K i - pOcc H lam i| ^ 4)
      = (clockOf H lam D ε).gibbs I * ∑ r ∈ (clockOf H lam D ε).recs K,
          (clockOf H lam D ε).recW I r * Real.exp (c * ∑ i, w i *
            |(clockOf H lam D ε).postMean (annSet r) K i - pOcc H lam i| ^ 4) := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    _ = (∏ v ∈ I, lam v) / Zw H lam univ * ∑ A ∈ (I ∩ D).powerset,
          (1 - (1 - ε) ^ K) ^ A.card * ((1 - ε) ^ K) ^ ((I ∩ D) \ A).card *
            Real.exp (c * ∑ i, w i * |pmU H lam D ((1 - ε) ^ K) A i - pOcc H lam i| ^ 4) := by
        rw [hrec, hg]
        refine congrArg (fun y : ℝ => (∏ v ∈ I, lam v) / Zw H lam univ * y) ?_
        refine sum_congr rfl fun A hA => ?_
        simp only [hpm I hI A hA]
    _ = _ := by ring

/-- **Terminal bound** (observations.md §3: "Finally `V_t ≥ exp(Σ_i φ_i(E_t X_i,t))` by Jensen and
conjugacy, since the field in this conjugacy formula belongs to the box"): at the horizon the
penalty vanishes, `φ_i(x,K) = θw_i x⁴/4`, and the field `h_i = θ w_i x_i³` lies in the box when
`θ ≤ h₀`. May assume: none. -/
theorem lr_terminal {θ h₀ A : ℝ} (hθ : 0 < θ) (hθh : θ ≤ h₀) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (lam : V → ℝ) (D : Finset V) (w : V → ℝ) (q : V → ℝ → ℝ),
      (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (K : ℕ) (S : Finset V), S ∈ indepSets H univ →
        Real.exp (θ / 4 * ∑ i, w i * |(clockOf H lam D ε).postMean S K i - pOcc H lam i| ^ 4) ≤
          VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K S K := by
  intro V _ _ H _ lam D w q hlam hw ε hε0 hε1 K S hS
  set M := clockOf H lam D ε with hMdef
  have hM : M.Valid := ⟨hlam, hε0, hε1⟩
  have hSv : S ∈ indepSets M.G M.S := hS
  set p := pOcc H lam with hp
  set x : V → ℝ := fun i => M.postMean S K i - p i with hx
  set hs : V → ℝ := fun i => θ * w i * x i ^ 3 with hhs
  -- occupancies lie in `[0,1]`
  have hocc01 : ∀ (b : V → ℝ), (∀ v, 0 ≤ b v) → ∀ T i, 0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
    intro b hb T i
    unfold hcOcc hcE
    have hZ := Zw_pos (G := H) hb T
    have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
      sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v) (by unfold SCClock.occ; split_ifs <;> norm_num)
    have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
      unfold Zw
      refine sum_le_sum fun J _ => ?_
      have h0 := prod_nonneg (s := J) fun v _ => hb v
      unfold SCClock.occ; split_ifs <;> nlinarith
    exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩
  have hp01 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => hocc01 lam hlam univ i
  have hm01 : ∀ i, 0 ≤ M.postMean S K i ∧ M.postMean S K i ≤ 1 := fun i =>
    ClockData.postMean_mem_Icc hM hSv K i
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => by
    rw [abs_le]; constructor <;> simp only [hx] <;> linarith [hp01 i, hm01 i]
  -- the posterior is a probability law
  have hsum1 : ∑ I ∈ indepSets M.G M.S, M.postLaw S K I = 1 := ClockData.sum_postLaw hM hSv K
  have hlaw0 : ∀ I, 0 ≤ M.postLaw S K I := fun I => ClockData.postLaw_nonneg hM S K I
  have hpen : ∀ i, penB A M.ε q K K i = 0 := fun i => by simp [penB]
  -- the conjugate is nonnegative
  have hstar0 : ∀ i h, 0 ≤ phiStarO θ (w i) (penB A M.ε q K K i) h := by
    intro i h
    unfold phiStarO
    by_cases hb : BddAbove (Set.range fun y : ℝ => h * y - phiO θ (w i) (penB A M.ε q K K i) y)
    · exact le_trans (by simp [phiO]) (le_csSup hb ⟨0, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  -- Fenchel equality at `h_i = θ w_i x_i³`
  have hstar : ∀ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K K i) (hs i) =
      hs i * x i - θ * w i * (x i ^ 4 / 4) := by
    intro i hi
    have hwi : 0 < w i := (mem_filter.mp hi).2
    unfold phiStarO
    rw [hpen i]
    refine IsGreatest.csSup_eq ⟨⟨x i, by simp [phiO]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    simp only [phiO, hhs, zero_mul, zero_div, add_zero]
    have hθw : 0 < θ * w i := mul_pos hθ hwi
    have key : 0 ≤ (y - x i) ^ 2 * ((y + x i) ^ 2 + 2 * x i ^ 2) := by positivity
    nlinarith [mul_nonneg hθw.le key]
  -- Jensen for the exponential (tangent line at the mean)
  have hjensen : Real.exp (∑ i, hs i * x i) ≤ tiltMom M p hs S K := by
    unfold tiltMom ClockData.postE
    set m := ∑ i, hs i * x i
    have hmean : ∑ I ∈ indepSets M.G M.S, M.postLaw S K I * (∑ i, hs i * (SCClock.occ i I - p i)) = m := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have : ∑ I ∈ indepSets M.G M.S, M.postLaw S K I * (hs i * (SCClock.occ i I - p i)) =
          hs i * (M.postMean S K i - p i * ∑ I ∈ indepSets M.G M.S, M.postLaw S K I) := by
        unfold ClockData.postMean ClockData.postE
        rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun I _ => by ring
      rw [this, hsum1, mul_one]
    have e1 : ∀ I, M.postLaw S K I * (Real.exp m * (1 + ((∑ i, hs i * (SCClock.occ i I - p i)) - m))) =
        Real.exp m * M.postLaw S K I +
          Real.exp m * (M.postLaw S K I * (∑ i, hs i * (SCClock.occ i I - p i))) -
            Real.exp m * m * M.postLaw S K I := fun I => by ring
    calc Real.exp m = ∑ I ∈ indepSets M.G M.S, M.postLaw S K I *
          (Real.exp m * (1 + ((∑ i, hs i * (SCClock.occ i I - p i)) - m))) := by
          rw [sum_congr rfl fun I _ => e1 I, sum_sub_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum, ← mul_sum, hsum1, hmean]
          ring
      _ ≤ _ := by
          refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (hlaw0 I)
          have := Real.add_one_le_exp ((∑ i, hs i * (SCClock.occ i I - p i)) - m)
          calc Real.exp m * (1 + ((∑ i, hs i * (SCClock.occ i I - p i)) - m))
              ≤ Real.exp m * Real.exp ((∑ i, hs i * (SCClock.occ i I - p i)) - m) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = Real.exp (∑ i, hs i * (SCClock.occ i I - p i)) := by rw [← Real.exp_add]; ring_nf
  -- the field is in the box
  have hbox : inBox h₀ w hs := by
    intro i
    have hx3 : |x i ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx1 i)
    show |θ * w i * x i ^ 3| ≤ h₀ * w i
    rw [abs_mul, abs_of_nonneg (mul_nonneg hθ.le (hw i))]
    calc θ * w i * |x i ^ 3| ≤ θ * w i * 1 :=
          mul_le_mul_of_nonneg_left hx3 (mul_nonneg hθ.le (hw i))
      _ ≤ h₀ * w i := by nlinarith [hw i]
  -- `L` at the field
  have hL : Real.exp (θ / 4 * ∑ i, w i * |x i| ^ 4) ≤ LO M p w θ A q K S K hs := by
    unfold LO
    have hz : ∀ i ∉ suppW w, w i = 0 := fun i hi =>
      le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hw i)
    have hsplit : ∑ i, hs i * x i = ∑ i ∈ suppW w, hs i * x i := by
      symm; apply sum_subset (subset_univ _)
      intro i _ hi
      show θ * w i * x i ^ 3 * x i = 0
      rw [hz i hi]; ring
    have hconj : ∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K K i) (hs i) =
        ∑ i ∈ suppW w, (hs i * x i - θ * w i * (x i ^ 4 / 4)) := sum_congr rfl hstar
    have h4 : ∑ i, w i * |x i| ^ 4 = ∑ i ∈ suppW w, w i * x i ^ 4 := by
      symm
      rw [sum_subset (subset_univ (suppW w))]
      · exact sum_congr rfl fun i _ => by rw [← abs_pow, abs_of_nonneg (by positivity)]
      · intro i _ hi; rw [hz i hi, zero_mul]
    have hfin : θ / 4 * ∑ i, w i * |x i| ^ 4 = ∑ i ∈ suppW w, θ * w i * (x i ^ 4 / 4) := by
      rw [h4, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have htm0 : 0 ≤ Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K K i) (hs i)) :=
      (Real.exp_pos _).le
    calc Real.exp (θ / 4 * ∑ i, w i * |x i| ^ 4)
        = Real.exp (-∑ i ∈ suppW w, (hs i * x i - θ * w i * (x i ^ 4 / 4)) +
            ∑ i ∈ suppW w, hs i * x i) := by
          congr 1; rw [hfin, sum_sub_distrib]; ring
      _ = Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K K i) (hs i)) *
            Real.exp (∑ i, hs i * x i) := by rw [Real.exp_add, hconj, hsplit]
      _ ≤ _ := mul_le_mul_of_nonneg_left hjensen htm0
  -- the image is bounded above
  have hbdd : BddAbove ((fun h => LO M p w θ A q K S K h) '' {h | inBox h₀ w h}) := by
    refine ⟨Real.exp (∑ i, h₀ * w i * (1 + |p i|)), ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    unfold LO
    have h1 : Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB A M.ε q K K i) (h i)) ≤ 1 := by
      have := sum_nonneg fun i (_ : i ∈ suppW w) => hstar0 i (h i)
      calc _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hpt : ∀ I, ∑ i, h i * (SCClock.occ i I - p i) ≤ ∑ i, h₀ * w i * (1 + |p i|) := by
      intro I
      refine sum_le_sum fun i _ => ?_
      have ho : |SCClock.occ i I - p i| ≤ 1 + |p i| := by
        have : |SCClock.occ i I| ≤ 1 := by unfold SCClock.occ; split_ifs <;> norm_num
        calc |SCClock.occ i I - p i| ≤ |SCClock.occ i I| + |p i| := abs_sub _ _
          _ ≤ 1 + |p i| := by linarith
      have hhi := hh i
      calc h i * (SCClock.occ i I - p i) ≤ |h i * (SCClock.occ i I - p i)| := le_abs_self _
        _ = |h i| * |SCClock.occ i I - p i| := abs_mul _ _
        _ ≤ (h₀ * w i) * (1 + |p i|) :=
          mul_le_mul hhi ho (abs_nonneg _) (le_trans (abs_nonneg _) hhi)
    have h2 : tiltMom M p h S K ≤ Real.exp (∑ i, h₀ * w i * (1 + |p i|)) := by
      unfold tiltMom ClockData.postE
      calc ∑ I ∈ indepSets M.G M.S, M.postLaw S K I * Real.exp (∑ i, h i * (SCClock.occ i I - p i))
          ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw S K I *
              Real.exp (∑ i, h₀ * w i * (1 + |p i|)) :=
            sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpt I))
              (hlaw0 I)
        _ = _ := by rw [← sum_mul, hsum1, one_mul]
    have h3 : 0 ≤ tiltMom M p h S K := by
      unfold tiltMom ClockData.postE
      exact sum_nonneg fun I _ => mul_nonneg (hlaw0 I) (Real.exp_pos _).le
    calc _ ≤ 1 * tiltMom M p h S K := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := by rw [one_mul]; exact h2
  calc Real.exp (θ / 4 * ∑ i, w i * |M.postMean S K i - pOcc H lam i| ^ 4)
      = Real.exp (θ / 4 * ∑ i, w i * |x i| ^ 4) := rfl
    _ ≤ LO M p w θ A q K S K hs := hL
    _ ≤ VO M p w θ A h₀ q K S K := le_csSup hbdd ⟨hs, hbox, rfl⟩

end CritFPTAS.SCObs.N
