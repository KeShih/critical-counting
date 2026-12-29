import CritFPTAS.SCClkSibMajDefs

/-!
# SIB-MAJ node `gg_ll` ([GG-L]): proof

Frozen statement: `SCClkSibMajNodes.lean:105` (`N.gg_ll`), conclusion `GGLLStmt d`
(`SCClkSibMajDefs.lean:2038`), inputs `ArmGoodStmt d`, `SibSpliceStmt d`, `SibCycleStmt d`.
Sources: `paper/parts/pathpairs.tex:197-206` ("Two arms passing all tests", long–long term);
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

/-! ## §1. Shapes, exterior roots, and nonnegativity -/

private lemma gg_ll_rdnLSel_pairwise (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by
    simp only [rdnLSel, mem_singleton] at h
    subst h
    simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', _⟩, rfl⟩
    · exact gg_ll_rdnLSel_pairwise F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨gg_ll_rdnLSel_pairwise F k σ' hσ', by simp, fun a ha b hb => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]
      exact rdnLSel_fst_lt F k σ' hσ' q hq

private lemma gg_ll_rdnLSel_shapeOK (F : ℕ → Finset ℕ) {k : ℕ} {σ : List (ℕ × ℕ)}
    (hσ : σ ∈ rdnLSel F k) : ShapeOK k σ :=
  ⟨rdnLSel_fst_lt F k σ hσ, gg_ll_rdnLSel_pairwise F k σ hσ⟩

private lemma gg_ll_rdnLSel_mono (F : ℕ → Finset ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rdnLSel F k₁ ⊆ rdnLSel F k₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma gg_ll_rootsOf_erase {V : Type} [Fintype V] [DecidableEq V]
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

private lemma gg_ll_rootsOf_extV {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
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

private lemma gg_ll_armGoodOne_nonneg {V : Type} [Fintype V] [DecidableEq V]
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

private lemma gg_ll_sibMajLgg_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (α δ : ℝ) (hδ : 0 ≤ δ) (d : ℕ) (A M' : ℝ) (j C₁ D D' : ℕ) (i i' : V) :
    0 ≤ sibMajLgg G T b α δ d A M' j C₁ D D' i i' := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have hε : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hω : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε hCA
  unfold sibMajLgg
  refine sum_nonneg fun k _ => sum_nonneg fun r _ =>
    mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r)
      (mul_nonneg hε (mul_nonneg (sq_nonneg _)
        (sum_nonneg fun σ₁ _ => sum_nonneg fun m₁ _ => sum_nonneg fun σ₂ _ =>
          sum_nonneg fun m₂ _ =>
            mul_nonneg (mul_nonneg (pow_nonneg hω _) (pow_nonneg hω _))
              (sum_nonneg fun z _ => mul_nonneg
                (gg_ll_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₁ m₁ r i z)
                (gg_ll_armGoodOne_nonneg G T b hb δ d j C₁ D D' _ σ₂ m₂ r i' z)))))

private lemma gg_ll_armFac_nonneg {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    0 ≤ armFac C D₁ σ :=
  mul_nonneg (pow_nonneg hC _) (rdn_lls_prod_nonneg _ (fun _ => by positivity) σ)

private lemma gg_ll_armGreenI_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d s L : ℕ) (i z : V) :
    0 ≤ armGreenI G T d s L i z :=
  sum_nonneg fun h _ => rdn_term_greenLen_nonneg (G := restr G T) (d := d) h i z

private lemma gg_ll_armGreenI_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ x, G.degree x ≤ d + 1) (s L : ℕ) (i z : V) :
    armGreenI G T d s L i z ≤ 2 * (Fintype.card V : ℝ) := by
  have hdegT : ∀ x, (restr G T).degree x ≤ d + 1 := fun x =>
    (degree_le_of_le (restr_le G T)).trans (hdeg x)
  unfold armGreenI
  calc ∑ h ∈ (range (Fintype.card V)).filter (fun h => s ≤ h + (L + 1) ∧ h ≤ 2 * s + (L + 1)),
          Walks.greenLen (restr G T) d h i z
      ≤ ∑ h ∈ range (Fintype.card V), Walks.greenLen (restr G T) d h i z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun h _ _ => rdn_term_greenLen_nonneg (G := restr G T) (d := d) h i z)
    _ ≤ ∑ _h ∈ range (Fintype.card V), (2 : ℝ) :=
        sum_le_sum fun h _ => rdn_lls_greenLen_le_two (restr G T) d hd hdegT h i z
    _ = 2 * (Fintype.card V : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## §2. Dyadic scale decomposition and double-scale sum bound -/

private lemma gg_ll_dyadic_split (N : ℕ) (f : ℕ → ℝ) :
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
  simp only [dyScale]
  constructor
  · rintro ⟨hm, h⟩; exact ⟨hm, congrArg (2 ^ ·) h⟩
  · rintro ⟨hm, h⟩; exact ⟨hm, Nat.pow_right_injective (by norm_num : 1 < 2) h⟩

private lemma gg_ll_dyadic_card_le (M h L : ℕ) :
    ((range M).filter (fun p => 2 ^ p ≤ h + (L + 1) ∧ h ≤ 2 * 2 ^ p + (L + 1))).card ≤
      3 * (L + 1) := by
  set F := (range M).filter (fun p => 2 ^ p ≤ h + (L + 1) ∧ h ≤ 2 * 2 ^ p + (L + 1))
  by_cases hsmall : h ≤ 2 * (L + 1)
  · have hsub : F ⊆ range (3 * (L + 1)) := by
      intro p hp
      have hp' : 2 ^ p ≤ h + (L + 1) := (mem_filter.mp hp).2.1
      have hlt : p < 2 ^ p := Nat.lt_two_pow_self
      rw [mem_range]
      omega
    exact (card_le_card hsub).trans (by rw [card_range])
  · push Not at hsmall
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, card_empty]; omega
    · set p₀ := F.min' hFne
      have hp₀_hi : h ≤ 2 * 2 ^ p₀ + (L + 1) := (mem_filter.mp (F.min'_mem hFne)).2.2
      have hsub : F ⊆ Finset.Ico p₀ (p₀ + 3) := by
        intro p hp
        rw [Finset.mem_Ico]
        refine ⟨F.min'_le p hp, ?_⟩
        have hp_lo : 2 ^ p ≤ h + (L + 1) := (mem_filter.mp hp).2.1
        have hpow : 2 ^ p < 2 ^ (p₀ + 3) := by
          have h8 : 2 ^ (p₀ + 3) = 8 * 2 ^ p₀ := by rw [pow_add]; ring
          omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      have hcard : F.card ≤ 3 := (card_le_card hsub).trans (by simp)
      omega

private lemma gg_ll_dyadic_pair_le (M h h' L₁ L₂ : ℕ) :
    ∑ p₁ ∈ (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
      ∑ p₂ ∈ (range M).filter (fun p => 2 ^ p ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 2 ^ p + (L₂ + 1)),
        1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) ≤
      27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + h' + 1) := by
  set F₁ := (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1))
  set F₂ := (range M).filter (fun p => 2 ^ p ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 2 ^ p + (L₂ + 1))
  have hden : (0 : ℝ) < (h : ℝ) + h' + 1 := by positivity
  have hpt : ∀ p₁ ∈ F₁, ∀ p₂ ∈ F₂,
      1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) ≤
        3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1) := by
    intro p₁ hp₁ p₂ hp₂
    have h1 : (h : ℝ) ≤ 2 * ((2 ^ p₁ : ℕ) : ℝ) + ((L₁ : ℝ) + 1) := by
      exact_mod_cast (mem_filter.mp hp₁).2.2
    have h2 : (h' : ℝ) ≤ 2 * ((2 ^ p₂ : ℕ) : ℝ) + ((L₂ : ℝ) + 1) := by
      exact_mod_cast (mem_filter.mp hp₂).2.2
    have hd1 : (0 : ℝ) < 1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hd1 hden]
    have hL1 : (0 : ℝ) ≤ (L₁ : ℝ) := Nat.cast_nonneg _
    have hL2 : (0 : ℝ) ≤ (L₂ : ℝ) := Nat.cast_nonneg _
    have h21 : (0 : ℝ) ≤ ((2 ^ p₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h22 : (0 : ℝ) ≤ ((2 ^ p₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hLprod : (1 : ℝ) + (L₁ : ℝ) + (L₂ : ℝ) ≤ ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) := by nlinarith
    have hL1p : (1 : ℝ) ≤ ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) := by nlinarith
    have hLmul : ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ) ≤
        ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hL1p (add_nonneg h21 h22)
    nlinarith
  calc ∑ p₁ ∈ F₁, ∑ p₂ ∈ F₂, 1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))
      ≤ ∑ _p₁ ∈ F₁, ∑ _p₂ ∈ F₂,
          (3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1)) :=
        sum_le_sum fun p₁ hp₁ => sum_le_sum fun p₂ hp₂ => hpt p₁ hp₁ p₂ hp₂
    _ = (F₁.card : ℝ) * (F₂.card : ℝ) *
          (3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1)) := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (3 * ((L₁ : ℝ) + 1)) * (3 * ((L₂ : ℝ) + 1)) *
          (3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + h' + 1)) := by
        have hc1 : (F₁.card : ℝ) ≤ 3 * ((L₁ : ℝ) + 1) := by
          exact_mod_cast gg_ll_dyadic_card_le M h L₁
        have hc2 : (F₂.card : ℝ) ≤ 3 * ((L₂ : ℝ) + 1) := by
          exact_mod_cast gg_ll_dyadic_card_le M h' L₂
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + h' + 1) := by ring

private lemma gg_ll_scale_pair_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d L₁ L₂ : ℕ) (i i' : V) :
    ∑ p₁ ∈ range (Nat.log 2 (Fintype.card V) + 1),
      ∑ p₂ ∈ range (Nat.log 2 (Fintype.card V) + 1),
        (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) *
          ∑ z, armGreenI G T d (2 ^ p₁) L₁ i z * armGreenI G T d (2 ^ p₂) L₂ i' z ≤
      27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 *
        ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
          Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
            ((h : ℝ) + h' + 1) := by
  set M := Nat.log 2 (Fintype.card V) + 1
  set N := Fintype.card V
  set g := fun (h : ℕ) (x z : V) => Walks.greenLen (restr G T) d h x z
  have hg0 : ∀ h x z, 0 ≤ g h x z := fun h x z =>
    rdn_term_greenLen_nonneg (G := restr G T) (d := d) h x z
  set c : ℕ → ℕ → ℕ → ℕ → ℝ := fun p₁ p₂ h h' =>
    if 2 ^ p₁ ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p₁ + (L₁ + 1) then
      if 2 ^ p₂ ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 2 ^ p₂ + (L₂ + 1) then
        1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))
      else 0
    else 0
  have h1 : ∀ p₁ p₂, (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) *
      ∑ z, armGreenI G T d (2 ^ p₁) L₁ i z * armGreenI G T d (2 ^ p₂) L₂ i' z =
      ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N, g h i z * g h' i' z * c p₁ p₂ h h' := by
    intro p₁ p₂
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold armGreenI
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h' _ => ?_
    simp only [c, g]
    split_ifs <;> ring
  have hrew : ∑ p₁ ∈ range M, ∑ p₂ ∈ range M,
      (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) *
        ∑ z, armGreenI G T d (2 ^ p₁) L₁ i z * armGreenI G T d (2 ^ p₂) L₂ i' z =
      ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N,
        g h i z * g h' i' z * (∑ p₁ ∈ range M, ∑ p₂ ∈ range M, c p₁ p₂ h h') := by
    simp_rw [h1]
    have hswap1 : ∀ p₁, ∑ p₂ ∈ range M, ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N,
        g h i z * g h' i' z * c p₁ p₂ h h' =
        ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N, ∑ p₂ ∈ range M,
          g h i z * g h' i' z * c p₁ p₂ h h' := by
      intro p₁
      rw [Finset.sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun h _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p₁ _ => by rw [mul_sum]
  rw [hrew, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h' _ => ?_
  have hcoef : ∑ p₁ ∈ range M, ∑ p₂ ∈ range M, c p₁ p₂ h h' ≤
      27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + h' + 1) := by
    have heq : ∑ p₁ ∈ range M, ∑ p₂ ∈ range M, c p₁ p₂ h h' =
        ∑ p₁ ∈ (range M).filter (fun p => 2 ^ p ≤ h + (L₁ + 1) ∧ h ≤ 2 * 2 ^ p + (L₁ + 1)),
          ∑ p₂ ∈ (range M).filter (fun p => 2 ^ p ≤ h' + (L₂ + 1) ∧ h' ≤ 2 * 2 ^ p + (L₂ + 1)),
            1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun p₁ _ => ?_
      simp only [c]
      split_ifs with hp₁
      · rw [Finset.sum_filter]
      · simp
    rw [heq]
    exact gg_ll_dyadic_pair_le M h h' L₁ L₂
  calc g h i z * g h' i' z * (∑ p₁ ∈ range M, ∑ p₂ ∈ range M, c p₁ p₂ h h')
      ≤ g h i z * g h' i' z *
          (27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + h' + 1)) :=
        mul_le_mul_of_nonneg_left hcoef (mul_nonneg (hg0 h i z) (hg0 h' i' z))
    _ = 27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 *
          (g h i z * g h' i' z / ((h : ℝ) + h' + 1)) := by ring

/-! ## §3. Prefix series bound via discrete (C16) (`rdn_lls_prefix_le`) -/

private lemma gg_ll_sum_add_one_le_prod :
    ∀ σ : List (ℕ × ℕ),
      (1 : ℝ) ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod ∧
      ((σ.map Prod.snd).sum : ℝ) + 1 ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod
  | [] => by simp
  | q :: σ => by
    obtain ⟨h1, h2⟩ := gg_ll_sum_add_one_le_prod σ
    have hq : (0 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_nonneg _
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma gg_ll_prod_pow_add_two (D₁ : ℕ) :
    ∀ σ : List (ℕ × ℕ),
      (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod * (σ.map (fun q => (q.2 : ℝ) + 1)).prod ^ 2 =
        (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 2))).prod
  | [] => by simp
  | q :: σ => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, mul_pow, ← gg_ll_prod_pow_add_two D₁ σ, pow_add]
    ring

private lemma gg_ll_prefix_sum_le {d D₁ : ℕ} {α δ Cg : ℝ}
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCg : 0 ≤ Cg)
    (hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2) (j : ℕ) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
        (epsJ δ (j + 1) * rdCA d) ^ σ.length * armFac Cg D₁ σ *
          (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
      Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdCA d * Cg)) := by
  set ω := epsJ δ (j + 1) * rdCA d
  set K := rdCA d * Cg
  have hε : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hω : 0 ≤ ω := mul_nonneg hε hCA
  have hK : 0 ≤ K := mul_nonneg hCA hCg
  have hterm : ∀ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
      ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
        Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
    intro σ _
    have hsum := (gg_ll_sum_add_one_le_prod σ).2
    have hsum_sq : (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
        (σ.map (fun q => (q.2 : ℝ) + 1)).prod ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have hprod0 : 0 ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod :=
      rdn_lls_prod_nonneg _ (fun _ => by positivity) σ
    calc ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
        = Cg * (ω ^ σ.length * (Cg ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2))) := by
          unfold armFac; rw [pow_succ]; ring
      _ ≤ Cg * (ω ^ σ.length * (Cg ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => (q.2 : ℝ) + 1)).prod ^ 2))) := by
          gcongr
      _ = Cg * (ω ^ σ.length * (Cg ^ σ.length *
            (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 2))).prod)) := by
          rw [gg_ll_prod_pow_add_two D₁ σ]
      _ = Cg * (σ.map (fun q => ω * (Cg * ((q.2 : ℝ) + 1) ^ (D₁ + 2)))).prod := by
          rw [rdn_lls_prod_mul3]
      _ ≤ Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
          refine mul_le_mul_of_nonneg_left (rdn_lls_prod_mono _ _
            (fun q => by positivity) (fun q => ?_) σ) hCg
          have hpow : ((q.2 : ℝ) + 1) ^ (D₁ + 2) ≤ ((q.2 : ℝ) + 2) ^ (D₁ + 2) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          have heq : ω * (Cg * ((q.2 : ℝ) + 1) ^ (D₁ + 2)) =
              epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 1) ^ (D₁ + 2)) := by
            simp only [ω, K]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hK) hε
  calc ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
      ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          Cg * (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod :=
        sum_le_sum hterm
    _ = Cg * ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
        rw [← mul_sum]
    _ ≤ Cg * Real.exp (2 * 3 ^ (D₁ + 3) * K) :=
        mul_le_mul_of_nonneg_left
          (rdn_lls_prefix_le hα hδ0 hδ1 (D := D₁ + 2) hαD hK j (j + 1) le_rfl) hCg

/-! ## §4. Core bound and main theorem -/

private lemma gg_ll_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d C₁ D D' D₁ : ℕ}
    {c δ α Cg Cspl : ℝ} (hd : 2 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hCg : 0 ≤ Cg) (hCspl : 0 ≤ Cspl) (hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (v i i' : V) (A M' : ℝ) (j : ℕ)
    (hgood_i : ∀ k ≤ j + 1, ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop) (z : V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i z) ^ 2 ≤
          (armFac Cg D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            armGreenI G T d s (σ.map Prod.snd).sum i z) ^ 2)
    (hgood_i' : ∀ k ≤ j + 1, ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop) (z : V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i' z) ^ 2 ≤
          (armFac Cg D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            armGreenI G T d s (σ.map Prod.snd).sum i' z) ^ 2)
    (hspl : ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
        Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
          ((h : ℝ) + h' + 1) ≤ Cspl * cycleSum G d v) :
    |sibMajLgg G T b α δ d A M' j C₁ D D' i i'| ≤
      (rdCR d ^ 2 * (2 / c) * 27 * Cspl *
        (Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdCA d * Cg))) ^ 2) * cycleSum G d v +
      epsJ δ (j + 1) *
        (rdCR d ^ 2 * (4 * ((Nat.log 2 (Fintype.card V) + 1 : ℕ) : ℝ) ^ 2 *
          ((Fintype.card V : ℕ) : ℝ) ^ 3) *
          (Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdCA d * Cg))) ^ 2) := by
  rw [abs_of_nonneg (gg_ll_sibMajLgg_nonneg G T b hb α δ hδ0.le d A M' j C₁ D D' i i')]
  set M := rdM G T b δ j
  set ε := epsJ δ (j + 1)
  set N := Fintype.card V
  set P := Nat.log 2 N + 1
  set S : ℕ → Finset (List (ℕ × ℕ)) := fun k => rdnLSel (rdnLF δ j α) k
  set Sall := S (j + 1)
  set ω := ε * rdCA d
  set B : ℕ → Finset ℕ := fun p => (range (N + 1)).filter (fun m => dyScale m = 2 ^ p)
  set keep₁ : ℕ → ℕ → V → Prop := fun k m w =>
    cutL α δ (j + 1) k < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w
  set keep₂ : ℕ → ℕ → V → Prop := fun k m _ => cutL α δ (j + 1) k < m
  set X₁ : ℕ → ℕ → List (ℕ × ℕ) → List (Finset V) → V → ℝ := fun k p σ r z =>
    ∑ m ∈ B p, armGoodOne G T b δ d j C₁ D D' (keep₁ k m) σ m r i z
  set X₂ : ℕ → ℕ → List (ℕ × ℕ) → List (Finset V) → V → ℝ := fun k p σ r z =>
    ∑ m ∈ B p, armGoodOne G T b δ d j C₁ D D' (keep₂ k m) σ m r i' z
  have hM : M.Valid := rdM_valid hb hδ0.le j
  have hε0 : 0 < ε := rd_eps_pos hδ0 j
  have hε1 : ε < 1 := (rd_eps_facts hδ0.le j).2.2.2
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hω0 : 0 ≤ ω := mul_nonneg hε0.le hCA
  -- Step 1: rewrite `sibMajLgg` by splitting `(m₁, m₂)` into dyadic scales and pulling sums out
  have hrew : sibMajLgg G T b α δ d A M' j C₁ D D' i i' =
      rdCR d ^ 2 * ∑ k ∈ range (j + 1), ε *
        ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z := by
    unfold sibMajLgg
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hinner : ∀ r, ∑ σ₁ ∈ S k, ∑ m₁ ∈ range (N + 1), ∑ σ₂ ∈ S k, ∑ m₂ ∈ range (N + 1),
        ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
            armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z =
        ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P, ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z := by
      intro r
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun σ₂ _ => ?_
      have hpull : ∑ m₁ ∈ range (N + 1), ∑ m₂ ∈ range (N + 1),
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
              armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z =
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ m₁ ∈ range (N + 1), ∑ m₂ ∈ range (N + 1),
              ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
                armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z := by
        rw [mul_sum]
        refine sum_congr rfl fun m₁ _ => by rw [mul_sum]
      rw [hpull]
      congr 1
      rw [gg_ll_dyadic_split N]
      refine sum_congr rfl fun p₁ _ => ?_
      have hm₂ : ∀ m₁, ∑ m₂ ∈ range (N + 1),
          ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
            armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z =
          ∑ p₂ ∈ range P, ∑ m₂ ∈ B p₂,
            ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
              armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z :=
        fun m₁ => gg_ll_dyadic_split N _
      simp_rw [hm₂]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]
      have hz : ∀ m₂, ∑ m₁ ∈ B p₁,
          ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
            armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z =
          ∑ z, X₁ k p₁ σ₁ r z *
            armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z := by
        intro m₂
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ => by rw [← sum_mul]
      calc ∑ m₂ ∈ B p₂, ∑ m₁ ∈ B p₁,
              ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
                armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z
          = ∑ m₂ ∈ B p₂, ∑ z, X₁ k p₁ σ₁ r z *
              armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z :=
            sum_congr rfl fun m₂ _ => hz m₂
        _ = ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun z _ => by rw [← mul_sum]
    have hpush : ∀ r, M.recordProb r * (ε * (rdCR d ^ 2 *
        ∑ σ₁ ∈ S k, ∑ m₁ ∈ range (N + 1), ∑ σ₂ ∈ S k, ∑ m₂ ∈ range (N + 1),
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
              armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z)) =
        rdCR d ^ 2 * (ε * ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z) := by
      intro r
      rw [hinner r]
      have hpr : M.recordProb r * (∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P, ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z) =
          ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z := by
        rw [mul_sum]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [← mul_assoc, mul_comm (M.recordProb r), mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun p₁ _ => by rw [mul_sum]
      rw [← hpr]
      ring
    calc ∑ r ∈ M.recs k, M.recordProb r * (ε * (rdCR d ^ 2 *
            ∑ σ₁ ∈ S k, ∑ m₁ ∈ range (N + 1), ∑ σ₂ ∈ S k, ∑ m₂ ∈ range (N + 1),
              ω ^ σ₁.length * ω ^ σ₂.length *
                ∑ z, armGoodOne G T b δ d j C₁ D D' (keep₁ k m₁) σ₁ m₁ r i z *
                  armGoodOne G T b δ d j C₁ D D' (keep₂ k m₂) σ₂ m₂ r i' z))
        = ∑ r ∈ M.recs k, rdCR d ^ 2 * (ε * ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k,
            ω ^ σ₁.length * ω ^ σ₂.length * ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z) :=
          sum_congr rfl fun r _ => hpush r
      _ = rdCR d ^ 2 * (ε * ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z) := by
          rw [← mul_sum, ← mul_sum]
          congr 2
          rw [Finset.sum_comm]
          refine sum_congr rfl fun σ₁ _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun σ₂ _ => ?_
          rw [← mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [hrew]
  -- Step 2: per-(k, σ₁, σ₂, p₁, p₂) Cauchy–Schwarz + `ArmGoodStmt`
  have hcs_pair : ∀ k ∈ range (j + 1), ∀ σ₁ ∈ S k, ∀ σ₂ ∈ S k, ∀ p₁ ∈ range P, ∀ p₂ ∈ range P,
      ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z ≤
        armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
          Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) *
          ∑ z, armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z *
            armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z := by
    intro k hk σ₁ hσ₁ σ₂ hσ₂ p₁ _ p₂ _
    have hk_le : k ≤ j + 1 := Nat.le_of_lt (mem_range.mp hk)
    have hok₁ : ShapeOK k σ₁ := gg_ll_rdnLSel_shapeOK _ hσ₁
    have hok₂ : ShapeOK k σ₂ := gg_ll_rdnLSel_shapeOK _ hσ₂
    have hP0 : ∀ r ∈ M.recs k, 0 ≤ M.recordProb r := fun r _ =>
      SCClock.ClockData.recordProb_nonneg hM r
    refine (sib_cs_records (M.recs k) univ M.recordProb hP0 (X₁ k p₁ σ₁) (X₂ k p₂ σ₂)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h1 : √(∑ r ∈ M.recs k, M.recordProb r * X₁ k p₁ σ₁ r z ^ 2) ≤
        armFac Cg D₁ σ₁ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₁ : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z := by
      have hg1 := hgood_i k hk_le σ₁ hok₁ (2 ^ p₁) (keep₁ k) z
      have hnn : 0 ≤ armFac Cg D₁ σ₁ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₁ : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z :=
        mul_nonneg (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₁) (Real.exp_pos _).le)
          (gg_ll_armGreenI_nonneg G T d _ _ i z)
      exact (Real.sqrt_le_sqrt hg1).trans (le_of_eq (Real.sqrt_sq hnn))
    have h2 : √(∑ r ∈ M.recs k, M.recordProb r * X₂ k p₂ σ₂ r z ^ 2) ≤
        armFac Cg D₁ σ₂ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₂ : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z := by
      have hg2 := hgood_i' k hk_le σ₂ hok₂ (2 ^ p₂) (keep₂ k) z
      have hnn : 0 ≤ armFac Cg D₁ σ₂ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₂ : ℕ) : ℝ))) *
          armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z :=
        mul_nonneg (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₂) (Real.exp_pos _).le)
          (gg_ll_armGreenI_nonneg G T d _ _ i' z)
      exact (Real.sqrt_le_sqrt hg2).trans (le_of_eq (Real.sqrt_sq hnn))
    have hexp : Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₁ : ℕ) : ℝ))) *
        Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₂ : ℕ) : ℝ))) =
        Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc √(∑ r ∈ M.recs k, M.recordProb r * X₁ k p₁ σ₁ r z ^ 2) *
            √(∑ r ∈ M.recs k, M.recordProb r * X₂ k p₂ σ₂ r z ^ 2)
        ≤ (armFac Cg D₁ σ₁ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₁ : ℕ) : ℝ))) *
            armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z) *
          (armFac Cg D₁ σ₂ * Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₂ : ℕ) : ℝ))) *
            armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₁) (Real.exp_pos _).le)
              (gg_ll_armGreenI_nonneg G T d _ _ i z))
      _ = armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
            (Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₁ : ℕ) : ℝ))) *
              Real.exp (-(c * SCClock.gridT ε k * ((2 ^ p₂ : ℕ) : ℝ)))) *
            (armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z *
              armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z) := by ring
      _ = _ := by rw [hexp]
  -- Step 3: enlarge `S k` to `Sall = S (j + 1)`, swap `∑ k` inside, and apply `sib_time_sum`
  set Gp : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → ℝ := fun σ₁ σ₂ p₁ p₂ =>
    ∑ z, armGreenI G T d (2 ^ p₁) (σ₁.map Prod.snd).sum i z *
      armGreenI G T d (2 ^ p₂) (σ₂.map Prod.snd).sum i' z
  have hGp0 : ∀ σ₁ σ₂ p₁ p₂, 0 ≤ Gp σ₁ σ₂ p₁ p₂ := fun σ₁ σ₂ p₁ p₂ =>
    sum_nonneg fun z _ => mul_nonneg (gg_ll_armGreenI_nonneg G T d _ _ i z)
      (gg_ll_armGreenI_nonneg G T d _ _ i' z)
  have hstep3 : ∑ k ∈ range (j + 1), ε *
        ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z ≤
      ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall,
        ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) *
              Gp σ₁ σ₂ p₁ p₂ := by
    have hper_k : ∀ k ∈ range (j + 1), ε *
        ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z ≤
        ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall,
          ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              (ε * Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) *
                SCClock.gridT ε k))) * Gp σ₁ σ₂ p₁ p₂ := by
      intro k hk
      have hsub : S k ⊆ Sall := gg_ll_rdnLSel_mono _ (Nat.le_of_lt (mem_range.mp hk))
      have hle_k : ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X₁ k p₁ σ₁ r z * X₂ k p₂ σ₂ r z ≤
          ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
                Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) *
                Gp σ₁ σ₂ p₁ p₂ :=
        sum_le_sum fun σ₁ hσ₁ => sum_le_sum fun σ₂ hσ₂ =>
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun p₁ hp₁ => sum_le_sum fun p₂ hp₂ =>
              hcs_pair k hk σ₁ hσ₁ σ₂ hσ₂ p₁ hp₁ p₂ hp₂)
            (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      have hterm0 : ∀ σ₁ σ₂, 0 ≤ ω ^ σ₁.length * ω ^ σ₂.length *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
              Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) *
              Gp σ₁ σ₂ p₁ p₂ := fun σ₁ σ₂ =>
        mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
          (sum_nonneg fun p₁ _ => sum_nonneg fun p₂ _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₁)
              (gg_ll_armFac_nonneg hCg D₁ σ₂)) (Real.exp_pos _).le) (hGp0 σ₁ σ₂ p₁ p₂))
      have henl : ∑ σ₁ ∈ S k, ∑ σ₂ ∈ S k, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
                Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) *
                Gp σ₁ σ₂ p₁ p₂ ≤
          ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
                Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k)) *
                Gp σ₁ σ₂ p₁ p₂ := by
        refine (sum_le_sum fun σ₁ _ => sum_le_sum_of_subset_of_nonneg hsub
          (fun σ₂ _ _ => hterm0 σ₁ σ₂)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hsub
          (fun σ₁ _ _ => sum_nonneg fun σ₂ _ => hterm0 σ₁ σ₂)
      refine (mul_le_mul_of_nonneg_left (hle_k.trans henl) hε0.le).trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ₂ _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun p₂ _ => by ring
    have hswap : ∑ k ∈ range (j + 1), ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall,
        ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            (ε * Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)) *
              SCClock.gridT ε k))) * Gp σ₁ σ₂ p₁ p₂ =
        ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall,
          ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
            ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
              (∑ k ∈ range (j + 1), ε * Real.exp (-(c * (((2 ^ p₁ : ℕ) : ℝ) +
                ((2 ^ p₂ : ℕ) : ℝ)) * SCClock.gridT ε k))) * Gp σ₁ σ₂ p₁ p₂ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun σ₂ _ => ?_
      rw [← mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p₂ _ => by rw [sum_mul]
    calc _ ≤ _ := sum_le_sum hper_k
      _ = _ := hswap
      _ ≤ _ := by
          refine sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ =>
            mul_le_mul_of_nonneg_left (sum_le_sum fun p₁ _ => sum_le_sum fun p₂ _ =>
              mul_le_mul_of_nonneg_right ?_ (hGp0 σ₁ σ₂ p₁ p₂))
              (mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
                (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₁) (gg_ll_armFac_nonneg hCg D₁ σ₂)))
          have h1 : (1 : ℝ) ≤ ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ) := by
            have hp1 : (1 : ℝ) ≤ ((2 ^ p₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
            linarith [Nat.cast_nonneg (α := ℝ) (2 ^ p₂)]
          exact sib_time_sum hc hε0 hε1 (j + 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1
  -- Step 4: bound each `(σ₁, σ₂)` scale sum (main part via `gg_ll_scale_pair_le` + `hspl`; `ε`-part uniformly)
  set W : List (ℕ × ℕ) → ℝ := fun σ =>
    ω ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
  have hW0 : ∀ σ, 0 ≤ W σ := fun σ =>
    mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (gg_ll_armFac_nonneg hCg D₁ σ)) (by positivity)
  set A₀ : ℝ := (2 / c) * 27 * Cspl * cycleSum G d v + ε * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3)
  have hCyc0 : 0 ≤ cycleSum G d v := bdc_cycleSum_nonneg G d v
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hpair_sum : ∀ σ₁ ∈ Sall, ∀ σ₂ ∈ Sall,
      ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
        ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
          (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) * Gp σ₁ σ₂ p₁ p₂ ≤
      A₀ * (W σ₁ * W σ₂) := by
    intro σ₁ _ σ₂ _
    set L₁ := (σ₁.map Prod.snd).sum
    set L₂ := (σ₂.map Prod.snd).sum
    have hsplit : ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
          (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) * Gp σ₁ σ₂ p₁ p₂ =
        ε * (∑ p₁ ∈ range P, ∑ p₂ ∈ range P, Gp σ₁ σ₂ p₁ p₂) +
          (2 / c) * ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) * Gp σ₁ σ₂ p₁ p₂ := by
      have hadd : ∀ p₁ p₂,
          (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) * Gp σ₁ σ₂ p₁ p₂ =
          ε * Gp σ₁ σ₂ p₁ p₂ +
            (2 / c) * ((1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) * Gp σ₁ σ₂ p₁ p₂) := by
        intro p₁ p₂
        simp only [div_eq_mul_inv, mul_inv]
        ring
      simp_rw [hadd, sum_add_distrib, ← mul_sum]
    have hε_part : ∑ p₁ ∈ range P, ∑ p₂ ∈ range P, Gp σ₁ σ₂ p₁ p₂ ≤
        4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
      have hGp_le : ∀ p₁ p₂, Gp σ₁ σ₂ p₁ p₂ ≤ 4 * (N : ℝ) ^ 3 := by
        intro p₁ p₂
        calc Gp σ₁ σ₂ p₁ p₂
            ≤ ∑ _z : V, (2 * (N : ℝ)) * (2 * (N : ℝ)) :=
              sum_le_sum fun z _ => mul_le_mul
                (gg_ll_armGreenI_le G T (by omega) hdeg (2 ^ p₁) L₁ i z)
                (gg_ll_armGreenI_le G T (by omega) hdeg (2 ^ p₂) L₂ i' z)
                (gg_ll_armGreenI_nonneg G T d _ _ i' z) (by positivity)
          _ = 4 * (N : ℝ) ^ 3 := by
              rw [sum_const, card_univ, nsmul_eq_mul]; ring
      calc ∑ p₁ ∈ range P, ∑ p₂ ∈ range P, Gp σ₁ σ₂ p₁ p₂
          ≤ ∑ _p₁ ∈ range P, ∑ _p₂ ∈ range P, (4 * (N : ℝ) ^ 3) :=
            sum_le_sum fun p₁ _ => sum_le_sum fun p₂ _ => hGp_le p₁ p₂
        _ = 4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
            simp only [sum_const, card_range, nsmul_eq_mul]; ring
    have hmain_part : ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
          (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) * Gp σ₁ σ₂ p₁ p₂ ≤
        27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 * (Cspl * cycleSum G d v) :=
      (gg_ll_scale_pair_le G T d L₁ L₂ i i').trans
        (mul_le_mul_of_nonneg_left hspl (by positivity))
    have hL12 : (1 : ℝ) ≤ ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 := by
      have a1 : (1 : ℝ) ≤ ((L₁ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L₁])
      have a2 : (1 : ℝ) ≤ ((L₂ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L₂])
      nlinarith
    have hcomb : ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
          (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) * Gp σ₁ σ₂ p₁ p₂ ≤
        A₀ * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2) := by
      rw [hsplit]
      have h1 : ε * (∑ p₁ ∈ range P, ∑ p₂ ∈ range P, Gp σ₁ σ₂ p₁ p₂) ≤
          ε * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3) * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2) := by
        calc ε * (∑ p₁ ∈ range P, ∑ p₂ ∈ range P, Gp σ₁ σ₂ p₁ p₂)
            ≤ ε * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hε_part hε0.le
          _ = ε * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3) * 1 := (mul_one _).symm
          _ ≤ ε * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3) * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hL12 (by positivity)
      have h2 : (2 / c) * ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            (1 / (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ))) * Gp σ₁ σ₂ p₁ p₂ ≤
          ((2 / c) * 27 * Cspl * cycleSum G d v) * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2) := by
        calc (2 / c) * _ ≤ (2 / c) * (27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 *
              (Cspl * cycleSum G d v)) := mul_le_mul_of_nonneg_left hmain_part (by positivity)
          _ = _ := by ring
      calc _ ≤ _ := add_le_add h1 h2
        _ = A₀ * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2) := by simp only [A₀]; ring
    calc ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) * _
        ≤ ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
            (A₀ * (((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcomb
            (mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
              (mul_nonneg (gg_ll_armFac_nonneg hCg D₁ σ₁) (gg_ll_armFac_nonneg hCg D₁ σ₂)))
      _ = A₀ * (W σ₁ * W σ₂) := by simp only [W, L₁, L₂]; ring
  -- Step 5: sum over `σ₁, σ₂ ∈ Sall` and apply `gg_ll_prefix_sum_le`
  set Wmax := Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdCA d * Cg))
  have hWle : ∑ σ ∈ Sall, W σ ≤ Wmax := gg_ll_prefix_sum_le hα hδ0 hδ1 hCg hαD j
  have hWsum0 : 0 ≤ ∑ σ ∈ Sall, W σ := sum_nonneg fun σ _ => hW0 σ
  have hSall : ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall,
        ω ^ σ₁.length * ω ^ σ₂.length * (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂) *
          ∑ p₁ ∈ range P, ∑ p₂ ∈ range P,
            (ε + 2 / (c * (1 + ((2 ^ p₁ : ℕ) : ℝ) + ((2 ^ p₂ : ℕ) : ℝ)))) * Gp σ₁ σ₂ p₁ p₂ ≤
      A₀ * Wmax ^ 2 := by
    calc _ ≤ ∑ σ₁ ∈ Sall, ∑ σ₂ ∈ Sall, A₀ * (W σ₁ * W σ₂) :=
          sum_le_sum fun σ₁ hσ₁ => sum_le_sum fun σ₂ hσ₂ => hpair_sum σ₁ hσ₁ σ₂ hσ₂
      _ = A₀ * ((∑ σ ∈ Sall, W σ) * (∑ σ ∈ Sall, W σ)) := by
          rw [Finset.sum_mul_sum, mul_sum]
          refine sum_congr rfl fun σ₁ _ => by rw [mul_sum]
      _ = A₀ * (∑ σ ∈ Sall, W σ) ^ 2 := by rw [sq]
      _ ≤ A₀ * Wmax ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWsum0 hWle 2) hA₀0
  calc rdCR d ^ 2 * _
      ≤ rdCR d ^ 2 * (A₀ * Wmax ^ 2) :=
        mul_le_mul_of_nonneg_left (hstep3.trans hSall) (sq_nonneg _)
    _ = (rdCR d ^ 2 * (2 / c) * 27 * Cspl * Wmax ^ 2) * cycleSum G d v +
          ε * (rdCR d ^ 2 * (4 * (P : ℝ) ^ 2 * (N : ℝ) ^ 3) * Wmax ^ 2) := by
        simp only [A₀]; ring

/-- **[GG-L]** pathpairs.tex:197-206; clocks.md:414-420. -/
theorem gg_ll_proof {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGLLStmt d := by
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
  set α₀ : ℝ := 1 / (2 * (((D₁ + 2 : ℕ) : ℝ) + 1))
  have hα₀ : 0 < α₀ := by positivity
  refine ⟨α₀, hα₀, fun α hα0 hαle A M' => ?_⟩
  have hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < ((D₁ + 2 : ℕ) : ℝ) + 1 := by positivity
    calc α * (((D₁ + 2 : ℕ) : ℝ) + 1)
        ≤ α₀ * (((D₁ + 2 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right hαle hpos.le
      _ = 1 / 2 := by simp only [α₀]; field_simp
  set Wmax : ℝ := Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdCA d * Cg))
  set C : ℝ := rdCR d ^ 2 * (2 / c) * 27 * Cspl * Wmax ^ 2
  have hC0 : 0 ≤ C := by positivity
  have hη_bound : ∀ (EG η : ℝ), 0 ≤ EG → 0 < η →
      ∃ j₃ : ℕ, ∀ j : ℕ, j₃ ≤ j → epsJ δ (j + 1) * EG ≤ η := by
    intro EG η hEG0 hη
    obtain ⟨j₃, hj₃⟩ := exists_nat_gt (δ * EG / η)
    refine ⟨j₃, fun j hj => ?_⟩
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj3_r : (j₃ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hlt : δ * EG / η < (j : ℝ) + 1 := by linarith
    have hmul : δ * EG ≤ η * ((j : ℝ) + 1) := by
      have := (div_lt_iff₀ hη).mp hlt
      linarith
    calc epsJ δ (j + 1) * EG ≤ (δ / ((j : ℝ) + 1)) * EG :=
          mul_le_mul_of_nonneg_right (rd_eps_facts hδ0.le j).2.2.1 hEG0
      _ = δ * EG / ((j : ℝ) + 1) := by ring
      _ ≤ η := (div_le_iff₀ hj1).mpr hmul
  refine ⟨C, hC0, ?_, ?_⟩
  · intro V _ _ G _ hdeg v b hadm hpos i i' hne hvi hvi' η hη
    have hadm' : SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
      rwa [gg_ll_rootsOf_erase]
    obtain ⟨j₁, hj₁⟩ := hgood_δ V G hdeg (univ.erase v) b hadm' hpos i
    obtain ⟨j₂, hj₂⟩ := hgood_δ V G hdeg (univ.erase v) b hadm' hpos i'
    set EG : ℝ := rdCR d ^ 2 * (4 * ((Nat.log 2 (Fintype.card V) + 1 : ℕ) : ℝ) ^ 2 *
      ((Fintype.card V : ℕ) : ℝ) ^ 3) * Wmax ^ 2
    obtain ⟨j₃, hj₃⟩ := hη_bound EG η (by positivity) hη
    refine ⟨max (max j₁ j₂) j₃, fun j hj => ?_⟩
    have hj12 : max j₁ j₂ ≤ j := le_of_max_le_left hj
    have hcore := gg_ll_core G (C₁ := C₁) (D := D) (D' := D') hd hdeg hc hδ0 hδ1 hα0 hCg hCspl hαD
      (univ.erase v) b (fun x => (hadm.1 x).1) v i i' A M' j
      (fun k hk σ hσ s keep z => hj₁ j (le_of_max_le_left hj12) k hk σ hσ s keep z)
      (fun k hk σ hσ s keep z => hj₂ j (le_of_max_le_right hj12) k hk σ hσ s keep z)
      (hspl_all V G hdeg v i i' hne hvi hvi' (univ.erase v) Subset.rfl)
    have hε_le := hj₃ j (le_of_max_le_right hj)
    linarith
  · intro V _ _ P t w bs hbs b hadm hpos i _ i' _ hne hci hci' η hη
    set l := SCGreen.barePath P w
    have hdegP : ∀ x, P.GS.degree x ≤ d + 1 := fun x => P.GS_degree_le x
    have hadm' : SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
      rwa [gg_ll_rootsOf_extV]
    obtain ⟨j₁, hj₁⟩ := hgood_δ V P.GS hdegP (extV P l) b hadm' hpos i
    obtain ⟨j₂, hj₂⟩ := hgood_δ V P.GS hdegP (extV P l) b hadm' hpos i'
    set EG : ℝ := rdCR d ^ 2 * (4 * ((Nat.log 2 (Fintype.card V) + 1 : ℕ) : ℝ) ^ 2 *
      ((Fintype.card V : ℕ) : ℝ) ^ 3) * Wmax ^ 2
    obtain ⟨j₃, hj₃⟩ := hη_bound EG η (by positivity) hη
    refine ⟨max (max j₁ j₂) j₃, fun j hj => ?_⟩
    have hj12 : max j₁ j₂ ≤ j := le_of_max_le_left hj
    have hcore := gg_ll_core P.GS (C₁ := C₁) (D := D) (D' := D') hd hdegP hc hδ0 hδ1 hα0 hCg hCspl
      hαD (extV P l) b (fun x => (hadm.1 x).1) bs.cur i i' A M' j
      (fun k hk σ hσ s keep z => hj₁ j (le_of_max_le_left hj12) k hk σ hσ s keep z)
      (fun k hk σ hσ s keep z => hj₂ j (le_of_max_le_right hj12) k hk σ hσ s keep z)
      (hspl_all V P.GS hdegP bs.cur i i' hne hci hci' (extV P l) (sib_extV_subset P w bs hbs))
    have hε_le := hj₃ j (le_of_max_le_right hj)
    linarith

end N
end SM
end SCClkSib
end CritFPTAS
