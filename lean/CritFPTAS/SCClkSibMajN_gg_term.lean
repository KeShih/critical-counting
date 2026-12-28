import CritFPTAS.SCClkSibMajDefs

/-!
# SIB-MAJ node `gg_term` ([GG-T]): proof

Frozen statement: `SCClkSibMajNodes.lean:94` (`N.gg_term`), conclusion `GGTermStmt d`
(`SCClkSibMajDefs.lean:2022`), inputs `ArmGoodStmt d`, `SibSpliceStmt d`, `SibCycleStmt d`.
Sources: `paper/parts/pathpairs.tex:197-206` ("Two arms passing all tests", terminal term);
`proof/clocks.md:414-420` (C31).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Shape, exterior roots, and nonnegativity -/

private lemma gg_term_rdnLSel_pairwise (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by
    simp only [rdnLSel, mem_singleton] at h
    subst h
    simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', _⟩, rfl⟩
    · exact gg_term_rdnLSel_pairwise F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨gg_term_rdnLSel_pairwise F k σ' hσ', by simp, fun a ha b hb => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]
      exact rdnLSel_fst_lt F k σ' hσ' q hq

private lemma gg_term_rdnLSel_shapeOK (F : ℕ → Finset ℕ) {k : ℕ} {σ : List (ℕ × ℕ)}
    (hσ : σ ∈ rdnLSel F k) : ShapeOK k σ :=
  ⟨rdnLSel_fst_lt F k σ hσ, gg_term_rdnLSel_pairwise F k σ hσ⟩

private lemma gg_term_rootsOf_erase {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rootsOf G (univ.erase v) = univ.filter (G.Adj v) := by
  classical
  ext x
  simp only [rootsOf, mem_filter, mem_erase, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have hyv : y = v := by by_contra hne; exact hy hne
    subst hyv
    exact hxy.symm
  · intro hvx
    exact ⟨hvx.ne.symm, v, fun h => h rfl, hvx.symm⟩

private lemma gg_term_rootsOf_extV {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    rootsOf P.GS (extV P l) = SCForest.exX P l := by
  classical
  ext x
  simp only [rootsOf, extV, SCForest.exX, SCForest.extRoots, mem_filter, mem_sdiff, mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨_, hxl⟩, y, hy, hxy⟩
    refine ⟨hxl, y, ?_, hxy.symm⟩
    by_contra hyl
    exact hy ⟨hxy.2.2, hyl⟩
  · rintro ⟨hxl, y, hyl, hyx⟩
    exact ⟨⟨hyx.2.2, hxl⟩, y, fun h => h.2 hyl, hyx.symm⟩

private lemma gg_term_armGoodOne_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (δ : ℝ) (d j C₁ D D' : ℕ) (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ)
    (r : List (Finset V)) (i z : V) :
    0 ≤ armGoodOne G T b δ d j C₁ D D' keep σ m r i z := by
  unfold armGoodOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨ps, -, rfl⟩ := List.mem_map.mp hy
  refine armWt_nonneg G d (armChain G T b δ j σ r m) (fun q hq v => ?_) ps
  simp only [armChain, rdnLCh, List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with ⟨_, -, rfl⟩ | rfl
  · exact hb v
  · exact hb v

private lemma gg_term_sibMajTgg_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (α δ : ℝ) (hδ : 0 ≤ δ) (d j C₁ D D' : ℕ) (i i' : V) :
    0 ≤ sibMajTgg G T b α δ d j C₁ D D' i i' := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have hε : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hω : 0 ≤ max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mul_nonneg hε (rdn_term_CA_nonneg d))
  unfold sibMajTgg
  refine sum_nonneg fun r _ => mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) ?_
  refine mul_nonneg (by positivity) (sum_nonneg fun m _ => sum_nonneg fun σ₁ _ =>
    sum_nonneg fun σ₂ _ => mul_nonneg (mul_nonneg (pow_nonneg hω _) (pow_nonneg hω _))
      (sum_nonneg fun z _ => mul_nonneg
        (gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₁ m r i z)
        (gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₂ 0 r i' z)))

private lemma gg_term_armFac_nonneg {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    0 ≤ armFac C D₁ σ :=
  mul_nonneg (pow_nonneg hC _) (rdn_lls_prod_nonneg _ (fun _ => by positivity) σ)

private lemma gg_term_armGreenI_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d s L : ℕ) (i z : V) :
    0 ≤ armGreenI G T d s L i z :=
  sum_nonneg fun h _ => rdn_term_greenLen_nonneg (G := restr G T) (d := d) h i z

/-! ## §2. Dyadic scale decomposition and elementary bounds -/

private lemma gg_term_dyadic_split (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), f m =
      ∑ p ∈ range (Nat.log 2 N + 1),
        ∑ m ∈ (range (N + 1)).filter (fun m => dyScale m = 2 ^ p), f m := by
  have hmaps : ∀ m ∈ range (N + 1), Nat.log 2 m ∈ range (Nat.log 2 N + 1) := by
    intro m hm
    rw [mem_range] at hm ⊢
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.lt_succ_iff.mp hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine sum_congr rfl fun p _ => sum_congr ?_ (fun _ _ => rfl)
  ext m
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold dyScale
  constructor
  · rintro ⟨hm, h⟩; exact ⟨hm, congrArg (2 ^ ·) h⟩
  · rintro ⟨hm, h⟩; exact ⟨hm, Nat.pow_right_injective (by norm_num : 1 < 2) h⟩

private lemma gg_term_exp_le {c δ s : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hs : 0 ≤ s) :
    Real.exp (-(c * δ * s)) ≤ (min 1 (c * δ))⁻¹ / (1 + s) := by
  have hm0 : 0 < min 1 (c * δ) := lt_min one_pos (mul_pos hc hδ)
  have h1 : min 1 (c * δ) * (1 + s) ≤ 1 + c * δ * s := by
    have ha : min 1 (c * δ) ≤ 1 := min_le_left _ _
    have hb : min 1 (c * δ) ≤ c * δ := min_le_right _ _
    nlinarith
  have h2 : 1 + c * δ * s ≤ Real.exp (c * δ * s) := by
    have := Real.add_one_le_exp (c * δ * s); linarith
  have h3 : min 1 (c * δ) * (1 + s) ≤ Real.exp (c * δ * s) := h1.trans h2
  rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hm0 (by linarith)) h3

private lemma gg_term_geom_half_le : ∀ M : ℕ, ∑ q ∈ range M, (1 / 2 : ℝ) ^ q ≤ 2 := by
  have h : ∀ M : ℕ, ∑ q ∈ range M, (1 / 2 : ℝ) ^ q ≤ 2 - 2 * (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  intro M
  have h0 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ M := by positivity
  linarith [h M]

private lemma gg_term_dyadic_sum_le (M h h' L₁ L₂ : ℕ) (hh' : h' ≤ L₂ + 3) :
    ∑ p ∈ (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
        1 / (1 + ((2 ^ p : ℕ) : ℝ)) ≤
      40 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1) := by
  set F := (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)) with hFdef
  have hden : (0 : ℝ) < (h : ℝ) + h' + 1 := by positivity
  by_cases hsmall : h ≤ 2 * (L₁ + 1)
  · have hsum2 : ∑ p ∈ F, 1 / (1 + ((2 ^ p : ℕ) : ℝ)) ≤ 2 := by
      calc ∑ p ∈ F, 1 / (1 + ((2 ^ p : ℕ) : ℝ))
          ≤ ∑ p ∈ F, (1 / 2 : ℝ) ^ p := by
            refine sum_le_sum fun p _ => ?_
            have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
            rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
            exact one_div_le_one_div_of_le h2p (by linarith)
        _ ≤ ∑ p ∈ range M, (1 / 2 : ℝ) ^ p :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ 2 := gg_term_geom_half_le M
    refine hsum2.trans ?_
    rw [le_div_iff₀ hden]
    have hh_r : (h : ℝ) ≤ 2 * ((L₁ : ℝ) + 1) := by exact_mod_cast hsmall
    have hh'_r : (h' : ℝ) ≤ (L₂ : ℝ) + 3 := by exact_mod_cast hh'
    nlinarith
  · push Not at hsmall
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, sum_empty]; positivity
    · set p₀ := F.min' hFne
      have hp₀ : p₀ ∈ F := F.min'_mem hFne
      have hp₀_hi : h ≤ 2 * 2 ^ p₀ + (L₁ + 1) := (mem_filter.mp hp₀).2.2
      have h4 : h ≤ 4 * 2 ^ p₀ := by omega
      have h1 : 1 ≤ h := by omega
      have h2p0_pos : (0 : ℝ) < ((2 ^ p₀ : ℕ) : ℝ) := by positivity
      have hsum_le : ∑ p ∈ F, 1 / (1 + ((2 ^ p : ℕ) : ℝ)) ≤ 2 / ((2 ^ p₀ : ℕ) : ℝ) := by
        have hstep : ∀ p ∈ F, 1 / (1 + ((2 ^ p : ℕ) : ℝ)) ≤
            (1 / ((2 ^ p₀ : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (p - p₀) := by
          intro p hp
          have hp₀p : p₀ ≤ p := F.min'_le p hp
          have hpow : (2 ^ p : ℕ) = 2 ^ p₀ * 2 ^ (p - p₀) := by
            rw [← pow_add, Nat.add_sub_cancel' hp₀p]
          have h2p : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
          have heq : 1 / ((2 ^ p : ℕ) : ℝ) =
              (1 / ((2 ^ p₀ : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (p - p₀) := by
            rw [hpow]
            push_cast
            rw [one_div_pow, one_div_mul_one_div]
          rw [← heq]
          exact one_div_le_one_div_of_le h2p (by linarith)
        have hinj : Set.InjOn (fun p => p - p₀) (F : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha' : p₀ ≤ a := F.min'_le a (mem_coe.mp ha)
          have hb' : p₀ ≤ b := F.min'_le b (mem_coe.mp hb)
          omega
        have hsub : F.image (fun p => p - p₀) ⊆ range M := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          have hpM : p < M := mem_range.mp (mem_filter.mp hp).1
          rw [mem_range]
          omega
        calc ∑ p ∈ F, 1 / (1 + ((2 ^ p : ℕ) : ℝ))
            ≤ ∑ p ∈ F, (1 / ((2 ^ p₀ : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (p - p₀) := sum_le_sum hstep
          _ = (1 / ((2 ^ p₀ : ℕ) : ℝ)) * ∑ p ∈ F, (1 / 2 : ℝ) ^ (p - p₀) := by rw [← mul_sum]
          _ = (1 / ((2 ^ p₀ : ℕ) : ℝ)) * ∑ q ∈ F.image (fun p => p - p₀), (1 / 2 : ℝ) ^ q := by
              rw [Finset.sum_image hinj]
          _ ≤ (1 / ((2 ^ p₀ : ℕ) : ℝ)) * ∑ q ∈ range M, (1 / 2 : ℝ) ^ q := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ (1 / ((2 ^ p₀ : ℕ) : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left (gg_term_geom_half_le M) (by positivity)
          _ = 2 / ((2 ^ p₀ : ℕ) : ℝ) := by ring
      refine hsum_le.trans ?_
      rw [div_le_div_iff₀ h2p0_pos hden]
      have h4r : (h : ℝ) ≤ 4 * ((2 ^ p₀ : ℕ) : ℝ) := by exact_mod_cast h4
      have h1r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
      have hh'_r : (h' : ℝ) ≤ (L₂ : ℝ) + 3 := by exact_mod_cast hh'
      have hprod : (h : ℝ) + (L₂ : ℝ) + 4 ≤ (h : ℝ) * ((L₂ : ℝ) + 5) := by nlinarith
      have hprod2 : (h : ℝ) * ((L₂ : ℝ) + 5) ≤ 4 * ((2 ^ p₀ : ℕ) : ℝ) * ((L₂ : ℝ) + 5) := by
        nlinarith
      have hL : 8 * ((L₂ : ℝ) + 5) ≤ 40 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) := by nlinarith
      have hL2 := mul_le_mul_of_nonneg_right hL h2p0_pos.le
      linarith

private lemma gg_term_scale_pair_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d : ℕ) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (L₁ L₂ : ℕ) (i i' : V) :
    ∑ p ∈ range (Nat.log 2 (Fintype.card V) + 1),
        Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
          ∑ z, armGreenI G T d (2 ^ p) L₁ i z * armGreenI G T d 1 L₂ i' z ≤
      40 * (min 1 (c * δ))⁻¹ * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) *
        ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
          Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
            ((h : ℝ) + h' + 1) := by
  set M := Nat.log 2 (Fintype.card V) + 1
  set N := Fintype.card V
  set Kδ := (min 1 (c * δ))⁻¹
  have hKδ0 : 0 ≤ Kδ := inv_nonneg.mpr (lt_min one_pos (mul_pos hc hδ)).le
  set g := fun (h : ℕ) (x z : V) => Walks.greenLen (restr G T) d h x z
  have hg0 : ∀ h x z, 0 ≤ g h x z := fun h x z =>
    rdn_term_greenLen_nonneg (G := restr G T) (d := d) h x z
  have hrew : ∑ p ∈ range M, Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
      ∑ z, armGreenI G T d (2 ^ p) L₁ i z * armGreenI G T d 1 L₂ i' z =
      ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N, g h i z * g h' i' z *
        ((∑ p ∈ range M, if 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1) then
            Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) else 0) *
          (if 1 ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 1 + (L₂ + 1) then (1 : ℝ) else 0)) := by
    have h1 : ∀ p, Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
        ∑ z, armGreenI G T d (2 ^ p) L₁ i z * armGreenI G T d 1 L₂ i' z =
        ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N,
          g h i z * g h' i' z *
            ((if 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1) then
                Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) else 0) *
              (if 1 ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 1 + (L₂ + 1) then (1 : ℝ) else 0)) := by
      intro p
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      unfold armGreenI
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h' _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [← mul_sum, ← sum_mul]
  rw [hrew, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h' _ => ?_
  have hcoef : (∑ p ∈ range M, if 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1) then
        Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) else 0) *
      (if 1 ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 1 + (L₂ + 1) then (1 : ℝ) else 0) ≤
      40 * Kδ * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1) := by
    by_cases hh' : 1 ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 1 + (L₂ + 1)
    · rw [if_pos hh', mul_one, ← Finset.sum_filter]
      calc ∑ p ∈ (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
              Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ)))
          ≤ ∑ p ∈ (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
              Kδ / (1 + ((2 ^ p : ℕ) : ℝ)) :=
            sum_le_sum fun p _ => gg_term_exp_le hc hδ (Nat.cast_nonneg _)
        _ = Kδ * ∑ p ∈ (range M).filter
              (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
              1 / (1 + ((2 ^ p : ℕ) : ℝ)) := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => by ring
        _ ≤ Kδ * (40 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1)) :=
            mul_le_mul_of_nonneg_left (gg_term_dyadic_sum_le M h h' L₁ L₂ (by omega)) hKδ0
        _ = 40 * Kδ * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1) := by ring
    · rw [if_neg hh', mul_zero]; positivity
  calc g h i z * g h' i' z * _
      ≤ g h i z * g h' i' z *
          (40 * Kδ * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1)) :=
        mul_le_mul_of_nonneg_left hcoef (mul_nonneg (hg0 h i z) (hg0 h' i' z))
    _ = 40 * Kδ * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) *
          (g h i z * g h' i' z / ((h : ℝ) + h' + 1)) := by ring

/-! ## §3. Prefix series bound via discrete (C16) (`rdn_lls_prefix_le`) -/

private lemma gg_term_sum_add_one_le_prod :
    ∀ σ : List (ℕ × ℕ),
      (1 : ℝ) ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod ∧
      ((σ.map Prod.snd).sum : ℝ) + 1 ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod
  | [] => by simp
  | q :: σ => by
    obtain ⟨h1, h2⟩ := gg_term_sum_add_one_le_prod σ
    have hq : (0 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_nonneg _
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma gg_term_prod_pow_succ (D₁ : ℕ) :
    ∀ σ : List (ℕ × ℕ),
      (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod * (σ.map (fun q => (q.2 : ℝ) + 1)).prod =
        (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod
  | [] => by simp
  | q :: σ => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      ← gg_term_prod_pow_succ D₁ σ, pow_succ]
    ring

private lemma gg_term_prefix_sum_le {d D₁ : ℕ} {α δ Cg : ℝ}
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCg : 0 ≤ Cg)
    (hαD : α * (((D₁ + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2) (j : ℕ) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
        (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length *
          armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ≤
      Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg)) := by
  set ω := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  set K := max 1 (lamc d) * rdn_term_CA d * Cg
  have hε : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hm1 : (0 : ℝ) ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
  have hCA : 0 ≤ rdn_term_CA d := rdn_term_CA_nonneg d
  have hω : 0 ≤ ω := mul_nonneg hm1 (mul_nonneg hε hCA)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hm1 hCA) hCg
  have hterm : ∀ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
      ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ≤
        Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 1)))).prod := by
    intro σ _
    have hsum := (gg_term_sum_add_one_le_prod σ).2
    have hprod0 : 0 ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod :=
      rdn_lls_prod_nonneg _ (fun _ => by positivity) σ
    calc ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1)
        = Cg * (ω ^ σ.length * (Cg ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (((σ.map Prod.snd).sum : ℝ) + 1)))) := by
          unfold armFac; rw [pow_succ]; ring
      _ ≤ Cg * (ω ^ σ.length * (Cg ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => (q.2 : ℝ) + 1)).prod))) := by
          gcongr
      _ = Cg * (ω ^ σ.length * (Cg ^ σ.length *
            (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod)) := by
          rw [gg_term_prod_pow_succ D₁ σ]
      _ = Cg * (σ.map (fun q => ω * (Cg * ((q.2 : ℝ) + 1) ^ (D₁ + 1)))).prod := by
          rw [rdn_lls_prod_mul3]
      _ ≤ Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 1)))).prod := by
          refine mul_le_mul_of_nonneg_left (rdn_lls_prod_mono _ _
            (fun q => by positivity) (fun q => ?_) σ) hCg
          have hpow : ((q.2 : ℝ) + 1) ^ (D₁ + 1) ≤ ((q.2 : ℝ) + 2) ^ (D₁ + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          have heq : ω * (Cg * ((q.2 : ℝ) + 1) ^ (D₁ + 1)) =
              epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 1) ^ (D₁ + 1)) := by
            simp only [ω, K]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hK) hε
  calc ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1)
      ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 1)))).prod :=
        sum_le_sum hterm
    _ = Cg * ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 1)))).prod := by
        rw [← mul_sum]
    _ ≤ Cg * Real.exp (2 * 3 ^ (D₁ + 2) * K) :=
        mul_le_mul_of_nonneg_left
          (rdn_lls_prefix_le hα hδ0 hδ1 (D := D₁ + 1) hαD hK j (j + 1) le_rfl) hCg

/-! ## §4. Core bound and main theorem -/

private lemma gg_term_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d C₁ D D' D₁ : ℕ}
    {c δ α Cg Cspl : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hCg : 0 ≤ Cg) (hCspl : 0 ≤ Cspl) (hαD : α * (((D₁ + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (v i i' : V) (j : ℕ)
    (hgood_i : ∀ σ : List (ℕ × ℕ), ShapeOK (j + 1) σ → ∀ (s : ℕ) (z : V),
      ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
          (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z) ^ 2 ≤
        (armFac Cg D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) (j + 1) * s)) *
          armGreenI G T d s (σ.map Prod.snd).sum i z) ^ 2)
    (hgood_i' : ∀ σ : List (ℕ × ℕ), ShapeOK (j + 1) σ → ∀ (s : ℕ) (z : V),
      ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
          (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i' z) ^ 2 ≤
        (armFac Cg D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) (j + 1) * s)) *
          armGreenI G T d s (σ.map Prod.snd).sum i' z) ^ 2)
    (hspl : ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
        Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
          ((h : ℝ) + h' + 1) ≤ Cspl * cycleSum G d v) :
    |sibMajTgg G T b α δ d j C₁ D D' i i'| ≤
      (Real.exp (2 * δ * rdCA d) * (d : ℝ) * (40 * (min 1 (c * δ))⁻¹) * Cspl *
        (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2) *
        cycleSum G d v := by
  rw [abs_of_nonneg (gg_term_sibMajTgg_nonneg G T b hb α δ hδ0.le d j C₁ D D' i i')]
  set M := rdM G T b δ j
  set S := rdnLSel (rdnLF δ j α) (j + 1)
  set N := Fintype.card V
  set P := Nat.log 2 N + 1
  set ω := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  set B : ℕ → Finset ℕ := fun p => (range (N + 1)).filter (fun m => dyScale m = 2 ^ p)
  set X₁ : ℕ → List (ℕ × ℕ) → List (Finset V) → V → ℝ := fun p σ₁ r z =>
    ∑ m ∈ B p, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z
  set X₂ : List (ℕ × ℕ) → List (Finset V) → V → ℝ := fun σ₂ r z =>
    armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r i' z
  have hM : M.Valid := rdM_valid hb hδ0.le j
  have hP0 : ∀ r ∈ M.recs (j + 1), 0 ≤ M.recordProb r := fun r _ =>
    SCClock.ClockData.recordProb_nonneg hM r
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hgrid : SCClock.gridT (epsJ δ (j + 1)) (j + 1) = δ := (rd_eps_facts hδ0.le j).1
  have hω0 : 0 ≤ ω :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mul_nonneg hε0 (rdn_term_CA_nonneg d))
  have hrew : sibMajTgg G T b α δ d j C₁ D D' i i' =
      ((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * (d : ℝ)) *
        ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r *
            ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
    unfold sibMajTgg
    have hinner : ∀ r, ∑ m ∈ range (N + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
        ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ z, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z *
            armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r i' z =
        ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p ∈ range P, ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
      intro r
      rw [gg_term_dyadic_split N]
      calc ∑ p ∈ range P, ∑ m ∈ B p, ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
              ω ^ σ₁.length * ω ^ σ₂.length *
                ∑ z, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z * X₂ σ₂ r z
          = ∑ p ∈ range P, ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
              ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
            refine sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun σ₁ _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun σ₂ _ => ?_
            rw [← mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine sum_congr rfl fun z _ => by rw [sum_mul]
        _ = ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ p ∈ range P, ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun σ₁ _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun σ₂ _ => by rw [← mul_sum]
    have h1 : ∀ r, M.recordProb r *
        (((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * (d : ℝ)) *
          ∑ m ∈ range (N + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
            ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ z, armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z *
                armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r i' z) =
        ((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * (d : ℝ)) *
          ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p ∈ range P, M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
      intro r
      rw [hinner r]
      have hpush : M.recordProb r * (∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p ∈ range P, ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z) =
          ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p ∈ range P, M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z := by
        rw [mul_sum]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [← mul_assoc, mul_comm (M.recordProb r), mul_assoc, mul_sum]
      rw [← mul_assoc, mul_comm (M.recordProb r), mul_assoc, hpush]
    refine (sum_congr rfl fun r _ => h1 r).trans ?_
    rw [← mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₂ _ => ?_
    rw [← mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hrew]
  -- Bound the per-(σ₁, σ₂, p) expectation via Cauchy–Schwarz and `H_good`
  have hcs_pair : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, ∀ p ∈ range P,
      ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z ≤
        armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ * Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
          ∑ z, armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z *
            armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z := by
    intro σ₁ hσ₁ σ₂ hσ₂ p _
    have hok₁ : ShapeOK (j + 1) σ₁ := gg_term_rdnLSel_shapeOK _ hσ₁
    have hok₂ : ShapeOK (j + 1) σ₂ := gg_term_rdnLSel_shapeOK _ hσ₂
    refine (sib_cs_records (M.recs (j + 1)) univ M.recordProb hP0 (X₁ p σ₁) (X₂ σ₂)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h1 : √(∑ r ∈ M.recs (j + 1), M.recordProb r * X₁ p σ₁ r z ^ 2) ≤
        armFac Cg D₁ σ₁ * Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z := by
      have hg1 := hgood_i σ₁ hok₁ (2 ^ p) z
      rw [hgrid] at hg1
      have hnn : 0 ≤ armFac Cg D₁ σ₁ * Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z :=
        mul_nonneg (mul_nonneg (gg_term_armFac_nonneg hCg D₁ σ₁) (Real.exp_pos _).le)
          (gg_term_armGreenI_nonneg G T d _ _ i z)
      exact (Real.sqrt_le_sqrt hg1).trans (le_of_eq (Real.sqrt_sq hnn))
    have h2 : √(∑ r ∈ M.recs (j + 1), M.recordProb r * X₂ σ₂ r z ^ 2) ≤
        armFac Cg D₁ σ₂ * armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z := by
      have h0mem : 0 ∈ (range (N + 1)).filter (fun m => dyScale m = 1) := by
        simp [dyScale]
      have hle2 : ∑ r ∈ M.recs (j + 1), M.recordProb r * X₂ σ₂ r z ^ 2 ≤
          ∑ r ∈ M.recs (j + 1), M.recordProb r *
            (∑ m ∈ (range (N + 1)).filter (fun m => dyScale m = 1),
              armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ m r i' z) ^ 2 := by
        refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hP0 r hr)
        have hx20 : 0 ≤ X₂ σ₂ r z :=
          gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₂ 0 r i' z
        have hsing : X₂ σ₂ r z ≤ ∑ m ∈ (range (N + 1)).filter (fun m => dyScale m = 1),
            armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ m r i' z :=
          single_le_sum (fun m _ =>
            gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₂ m r i' z) h0mem
        exact pow_le_pow_left₀ hx20 hsing 2
      have hg2 := hle2.trans (hgood_i' σ₂ hok₂ 1 z)
      rw [hgrid, Nat.cast_one] at hg2
      have hnn : 0 ≤ armFac Cg D₁ σ₂ * Real.exp (-(c * δ * 1)) *
          armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z :=
        mul_nonneg (mul_nonneg (gg_term_armFac_nonneg hCg D₁ σ₂) (Real.exp_pos _).le)
          (gg_term_armGreenI_nonneg G T d _ _ i' z)
      have hexp1 : Real.exp (-(c * δ * 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc √(∑ r ∈ M.recs (j + 1), M.recordProb r * X₂ σ₂ r z ^ 2)
          ≤ armFac Cg D₁ σ₂ * Real.exp (-(c * δ * 1)) *
              armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z :=
            (Real.sqrt_le_sqrt hg2).trans (le_of_eq (Real.sqrt_sq hnn))
        _ ≤ armFac Cg D₁ σ₂ * 1 * armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z := by
            have := gg_term_armFac_nonneg hCg D₁ σ₂
            have := gg_term_armGreenI_nonneg G T d 1 (σ₂.map Prod.snd).sum i' z
            gcongr
        _ = armFac Cg D₁ σ₂ * armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z := by ring
    calc √(∑ r ∈ M.recs (j + 1), M.recordProb r * X₁ p σ₁ r z ^ 2) *
            √(∑ r ∈ M.recs (j + 1), M.recordProb r * X₂ σ₂ r z ^ 2)
        ≤ (armFac Cg D₁ σ₁ * Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
            armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z) *
          (armFac Cg D₁ σ₂ * armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (gg_term_armFac_nonneg hCg D₁ σ₁) (Real.exp_pos _).le)
              (gg_term_armGreenI_nonneg G T d _ _ i z))
      _ = _ := by ring
  -- Sum over `p`, apply `gg_term_scale_pair_le` and `hspl`
  set Kδ := (min 1 (c * δ))⁻¹
  have hKδ0 : 0 ≤ Kδ := inv_nonneg.mpr (lt_min one_pos (mul_pos hc hδ0)).le
  set W : List (ℕ × ℕ) → ℝ := fun σ =>
    ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1)
  have hW0 : ∀ σ, 0 ≤ W σ := fun σ =>
    mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (gg_term_armFac_nonneg hCg D₁ σ)) (by positivity)
  have hpair_sum : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S,
      ω ^ σ₁.length * ω ^ σ₂.length *
        ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z ≤
      (40 * Kδ * (Cspl * cycleSum G d v)) * (W σ₁ * W σ₂) := by
    intro σ₁ hσ₁ σ₂ hσ₂
    have hF1 : 0 ≤ armFac Cg D₁ σ₁ := gg_term_armFac_nonneg hCg D₁ σ₁
    have hF2 : 0 ≤ armFac Cg D₁ σ₂ := gg_term_armFac_nonneg hCg D₁ σ₂
    have hinner : ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1),
          M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z ≤
        armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
          (40 * Kδ * (((σ₁.map Prod.snd).sum : ℝ) + 1) * (((σ₂.map Prod.snd).sum : ℝ) + 1) *
            (Cspl * cycleSum G d v)) := by
      calc ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z
          ≤ ∑ p ∈ range P, armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
                ∑ z, armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z :=
            sum_le_sum fun p hp => hcs_pair σ₁ hσ₁ σ₂ hσ₂ p hp
        _ = armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              ∑ p ∈ range P, Real.exp (-(c * δ * ((2 ^ p : ℕ) : ℝ))) *
                ∑ z, armGreenI G T d (2 ^ p) (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d 1 (σ₂.map Prod.snd).sum i' z := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => by ring
        _ ≤ armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              (40 * Kδ * (((σ₁.map Prod.snd).sum : ℝ) + 1) * (((σ₂.map Prod.snd).sum : ℝ) + 1) *
                ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N,
                  Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
                    ((h : ℝ) + h' + 1)) :=
            mul_le_mul_of_nonneg_left
              (gg_term_scale_pair_le G T d hc hδ0 _ _ i i') (mul_nonneg hF1 hF2)
        _ ≤ armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              (40 * Kδ * (((σ₁.map Prod.snd).sum : ℝ) + 1) * (((σ₂.map Prod.snd).sum : ℝ) + 1) *
                (Cspl * cycleSum G d v)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hspl (by positivity)) (mul_nonneg hF1 hF2)
    calc ω ^ σ₁.length * ω ^ σ₂.length * _
        ≤ ω ^ σ₁.length * ω ^ σ₂.length *
            (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              (40 * Kδ * (((σ₁.map Prod.snd).sum : ℝ) + 1) * (((σ₂.map Prod.snd).sum : ℝ) + 1) *
                (Cspl * cycleSum G d v))) :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      _ = (40 * Kδ * (Cspl * cycleSum G d v)) * (W σ₁ * W σ₂) := by simp only [W]; ring
  -- Sum over `σ₁, σ₂` and bound the prefix series and `β^{2(j+1)}`
  have hWle : ∑ σ ∈ S, W σ ≤
      Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg)) :=
    gg_term_prefix_sum_le hα hδ0 hδ1 hCg hαD j
  have hWsum0 : 0 ≤ ∑ σ ∈ S, W σ := sum_nonneg fun σ _ => hW0 σ
  have hCyc0 : 0 ≤ cycleSum G d v := bdc_cycleSum_nonneg G d v
  have hSsum : ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
        ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z ≤
      (40 * Kδ * (Cspl * cycleSum G d v)) *
        (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2 := by
    calc ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z
        ≤ ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, (40 * Kδ * (Cspl * cycleSum G d v)) * (W σ₁ * W σ₂) :=
          sum_le_sum fun σ₁ hσ₁ => sum_le_sum fun σ₂ hσ₂ => hpair_sum σ₁ hσ₁ σ₂ hσ₂
      _ = (40 * Kδ * (Cspl * cycleSum G d v)) * ((∑ σ ∈ S, W σ) * (∑ σ ∈ S, W σ)) := by
          rw [Finset.sum_mul_sum, mul_sum]
          refine sum_congr rfl fun σ₁ _ => by rw [mul_sum]
      _ = (40 * Kδ * (Cspl * cycleSum G d v)) * (∑ σ ∈ S, W σ) ^ 2 := by rw [sq]
      _ ≤ (40 * Kδ * (Cspl * cycleSum G d v)) *
            (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWsum0 hWle 2) (by positivity)
  have hβ : (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * (d : ℝ) ≤
      Real.exp (2 * δ * rdCA d) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (rdn_term_beta_le hδ0.le j) (Nat.cast_nonneg d)
  have hS0 : 0 ≤ ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
      ∑ p ∈ range P, ∑ r ∈ M.recs (j + 1), M.recordProb r * ∑ z, X₁ p σ₁ r z * X₂ σ₂ r z :=
    sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
        (sum_nonneg fun p _ => sum_nonneg fun r hr =>
          mul_nonneg (hP0 r hr) (sum_nonneg fun z _ => mul_nonneg
            (sum_nonneg fun m _ => gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₁ m r i z)
            (gg_term_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₂ 0 r i' z)))
  calc ((1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * (d : ℝ)) * _
      ≤ (Real.exp (2 * δ * rdCA d) * (d : ℝ)) *
          ((40 * Kδ * (Cspl * cycleSum G d v)) *
            (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2) :=
        mul_le_mul hβ hSsum hS0 (by positivity)
    _ = (Real.exp (2 * δ * rdCA d) * (d : ℝ) * (40 * Kδ) * Cspl *
          (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2) *
          cycleSum G d v := by ring

/-- **[GG-T]** pathpairs.tex:197-206; clocks.md:414-420. -/
theorem gg_term_proof {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGTermStmt d := by
  obtain ⟨Cspl, hCspl, hspl_all⟩ := sib_splice_cycle H_splice H_cyc
  obtain ⟨c, D₁, hc, C₁₀, H_good⟩ := H_good
  refine ⟨C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, H_good⟩ := H_good C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, H_good⟩ := H_good D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  obtain ⟨s₀, Cg, hs₀, hCg, H_good⟩ := H_good D' hD'
  refine ⟨min s₀ 1, lt_min hs₀ one_pos, fun δ hδ0 hδle => ?_⟩
  have hδs₀ : δ ≤ s₀ := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
  have hgood_δ := H_good δ hδ0 hδs₀
  set α₀ : ℝ := 1 / (2 * (((D₁ + 1 : ℕ) : ℝ) + 1))
  have hα₀ : 0 < α₀ := by positivity
  refine ⟨α₀, hα₀, fun α hα0 hαle => ?_⟩
  have hαD : α * (((D₁ + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < ((D₁ + 1 : ℕ) : ℝ) + 1 := by positivity
    calc α * (((D₁ + 1 : ℕ) : ℝ) + 1)
        ≤ α₀ * (((D₁ + 1 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right hαle hpos.le
      _ = 1 / 2 := by simp only [α₀]; field_simp
  set C : ℝ := Real.exp (2 * δ * rdCA d) * (d : ℝ) * (40 * (min 1 (c * δ))⁻¹) * Cspl *
      (Cg * Real.exp (2 * 3 ^ (D₁ + 2) * (max 1 (lamc d) * rdn_term_CA d * Cg))) ^ 2
  have hC0 : 0 ≤ C := by
    have hKδ : 0 ≤ (min 1 (c * δ))⁻¹ := inv_nonneg.mpr (lt_min one_pos (mul_pos hc hδ0)).le
    positivity
  refine ⟨C, hC0, ?_, ?_⟩
  · intro V _ _ G _ hdeg v b hadm hpos i i' hne hvi hvi' η hη
    have hadm' : SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
      rwa [gg_term_rootsOf_erase]
    obtain ⟨j₁, hj₁⟩ := hgood_δ V G hdeg (univ.erase v) b hadm' hpos i
    obtain ⟨j₂, hj₂⟩ := hgood_δ V G hdeg (univ.erase v) b hadm' hpos i'
    refine ⟨max j₁ j₂, fun j hj => ?_⟩
    have hcore := gg_term_core G (C₁ := C₁) (D := D) (D' := D') hc hδ0 hδ1 hα0 hCg hCspl hαD
      (univ.erase v) b (fun x => (hadm.1 x).1) v i i' j
      (fun σ hσ s z => hj₁ j (le_of_max_le_left hj) (j + 1) le_rfl σ hσ s (fun _ _ => True) z)
      (fun σ hσ s z => hj₂ j (le_of_max_le_right hj) (j + 1) le_rfl σ hσ s (fun _ _ => True) z)
      (hspl_all V G hdeg v i i' hne hvi hvi' (univ.erase v) Subset.rfl)
    linarith
  · intro V _ _ P t w bs hbs b hadm hpos i _ i' _ hne hci hci' η hη
    set l := SCGreen.barePath P w
    have hdegP : ∀ x, P.GS.degree x ≤ d + 1 := fun x => P.GS_degree_le x
    have hadm' : SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
      rwa [gg_term_rootsOf_extV]
    obtain ⟨j₁, hj₁⟩ := hgood_δ V P.GS hdegP (extV P l) b hadm' hpos i
    obtain ⟨j₂, hj₂⟩ := hgood_δ V P.GS hdegP (extV P l) b hadm' hpos i'
    refine ⟨max j₁ j₂, fun j hj => ?_⟩
    have hcore := gg_term_core P.GS (C₁ := C₁) (D := D) (D' := D') hc hδ0 hδ1 hα0 hCg hCspl hαD
      (extV P l) b (fun x => (hadm.1 x).1) bs.cur i i' j
      (fun σ hσ s z => hj₁ j (le_of_max_le_left hj) (j + 1) le_rfl σ hσ s (fun _ _ => True) z)
      (fun σ hσ s z => hj₂ j (le_of_max_le_right hj) (j + 1) le_rfl σ hσ s (fun _ _ => True) z)
      (hspl_all V P.GS hdegP bs.cur i i' hne hci hci' (extV P l) (sib_extV_subset P w bs hbs))
    linarith

end N
end SM
end SCClkSib
end CritFPTAS
