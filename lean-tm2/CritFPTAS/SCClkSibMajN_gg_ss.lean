import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCPos0

/-!
# SIB-MAJ node `gg_ss` ([GG-S]): short–short good–good bound — PROVED

Frozen statement: `SCClkSibMajNodes.lean:98` (`N.gg_ss`), conclusion `GGSSStmt d`
(`SCClkSibMajDefs.lean:2025`). Sources: `paper/parts/pathpairs.tex:197-206`;
`proof/clocks.md:414-420`.
Reused: `sib_cs_records`, `sib_time_sum`, `sib_splice_cycle`, `sib_extV_subset`, `armWt_nonneg`,
`rdnLSel_fst_lt`, `rdn_lls_opaths_len`, `rdn_lls_prefix_le`, `rdn_lls_moment`, `rdn_ss_one_le_Lam`,
`rdn_ss_CB_pos`, `rd_eps_pos`, `rd_eps_facts`, `rdM_valid`, `SCClock.ClockData.recordProb_nonneg`,
`SCPos0.greenLen_nonneg`, `DirectedProblem.GS_degree_le`, `bdc_cycleSum_nonneg`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Exterior roots and prefix-selection helpers -/

section roots

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma gg_ss_rootsOf_erase (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rootsOf G (univ.erase v) = univ.filter (G.Adj v) := by
  classical
  ext x
  simp only [rootsOf, mem_filter, mem_erase, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have hyv : y = v := by by_contra h; exact hy h
    subst hyv
    exact hxy.symm
  · intro hvx
    exact ⟨(G.ne_of_adj hvx).symm, v, not_not.mpr rfl, hvx.symm⟩

private lemma gg_ss_rootsOf_extV {d : ℕ} (P : DirectedProblem V d) (l : List V) :
    rootsOf P.GS (extV P l) = SCForest.exX P l := by
  classical
  ext x
  simp only [rootsOf, extV, SCForest.exX, SCForest.extRoots, mem_filter, mem_sdiff, mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨_, hxl⟩, y, hy, hxy⟩
    have hyS : y ∈ P.S := hxy.2.2
    have hyl : y ∈ l.toFinset := by
      by_contra h
      exact hy ⟨hyS, h⟩
    exact ⟨hxl, y, hyl, hxy.symm⟩
  · rintro ⟨hxl, y, hyl, hyx⟩
    exact ⟨⟨hyx.2.2, hxl⟩, y, fun h => h.2 hyl, hyx.symm⟩

end roots

private lemma gg_ss_rdnLSel_mono (F : ℕ → Finset ℕ) {k K : ℕ} (hk : k ≤ K) :
    rdnLSel F k ⊆ rdnLSel F K := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma gg_ss_rdnLSel_pairwise (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by
    simp only [rdnLSel, mem_singleton] at h; subst h; simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', _⟩, rfl⟩
    · exact gg_ss_rdnLSel_pairwise F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨gg_ss_rdnLSel_pairwise F k σ' hσ', by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact rdnLSel_fst_lt F k σ' hσ' q hq

private lemma gg_ss_rdnLSel_shapeOK (F : ℕ → Finset ℕ) {k : ℕ} {σ : List (ℕ × ℕ)}
    (hσ : σ ∈ rdnLSel F k) : ShapeOK k σ :=
  ⟨rdnLSel_fst_lt F k σ hσ, gg_ss_rdnLSel_pairwise F k σ hσ⟩

/-! ## §2. Arm-weight vanishing beyond `|V|` and nonnegativity -/

section armProps

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma gg_ss_armPaths_nil_of_gt (κ : DescCfg V) {m : ℕ} (hm : Fintype.card V < m) :
    ∀ (L : List (DescCfg V × ℕ)) (x z : V), armPaths (L ++ [(κ, m)]) x z = []
  | [], x, z => by
    simp only [List.nil_append, armPaths]
    split_ifs with hx
    · rw [List.flatMap_eq_nil_iff]
      intro y _
      rw [List.flatMap_eq_nil_iff]
      intro Γ hΓ
      rw [List.mem_filter] at hΓ
      have hlen := rdn_lls_opaths_len κ.ord κ.T x y Γ hΓ.1
      have heq : Γ.length = m := by simpa using hΓ.2
      omega
    · rfl
  | q :: L, x, z => by
    simp only [List.cons_append, armPaths]
    split_ifs with hx
    · rw [List.flatMap_eq_nil_iff]
      intro y _
      rw [List.flatMap_eq_nil_iff]
      intro Γ _
      rw [gg_ss_armPaths_nil_of_gt κ hm L y z]
      rfl
    · rfl

private lemma gg_ss_armGoodOne_eq_zero_of_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (δ : ℝ) (d j C₁ D D' : ℕ) (keep : V → Prop)
    (σ : List (ℕ × ℕ)) {m : ℕ} (hm : Fintype.card V < m) (r : List (Finset V)) (x z : V) :
    armGoodOne G T b δ d j C₁ D D' keep σ m r x z = 0 := by
  classical
  unfold armGoodOne armSumK armChain
  rw [gg_ss_armPaths_nil_of_gt _ hm]
  simp

private lemma gg_ss_armGoodOne_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {b : V → ℝ} (hb : ∀ u, 0 ≤ b u) (δ : ℝ) (d j C₁ D D' : ℕ)
    (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) (x z : V) :
    0 ≤ armGoodOne G T b δ d j C₁ D D' keep σ m r x z := by
  classical
  unfold armGoodOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  refine armWt_nonneg G d _ (fun q hq u => ?_) ps
  unfold armChain at hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · unfold rdnLCh at hq
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
    exact hb u
  · exact hb u

end armProps

private lemma gg_ss_sum_range_le_of_zero_gt {N M : ℕ} {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hfz : ∀ m, N < m → f m = 0) :
    ∑ m ∈ range M, f m ≤ ∑ m ∈ range (N + 1), f m := by
  have heq : ∑ m ∈ range M, f m = ∑ m ∈ (range M).filter (fun m => m ≤ N), f m := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rfl
    · exact hfz m (by omega)
  rw [heq]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => hf0 m)
  rw [mem_filter] at hm
  rw [mem_range]
  omega

/-! ## §3. Dyadic scale counting and splicing (`pathpairs.tex:197-206`) -/

private def ggScales (N : ℕ) : Finset ℕ := (range (Nat.log 2 N + 1)).image (2 ^ ·)

private lemma gg_ss_dyScale_mem_scales {N m : ℕ} (hm : m ∈ range (N + 1)) :
    dyScale m ∈ ggScales N := by
  unfold ggScales dyScale
  refine mem_image.mpr ⟨Nat.log 2 m, ?_, rfl⟩
  rw [mem_range] at hm ⊢
  exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.lt_succ_iff.mp hm))

private lemma gg_ss_scales_bounds {N s : ℕ} (hs : s ∈ ggScales N) : 1 ≤ s ∧ s ≤ N + 1 := by
  unfold ggScales at hs
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
  rw [mem_range] at hq
  refine ⟨Nat.one_le_two_pow, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hq0 : q = 0 := by simp at hq; omega
    subst hq0; norm_num
  · calc 2 ^ q ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp hq)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      _ ≤ N + 1 := Nat.le_succ N

private lemma gg_ss_card_scales_filter_le (N L h : ℕ) :
    ((ggScales N).filter (fun s => s ≤ h + (L + 1) ∧ h ≤ 2 * s + (L + 1))).card ≤
      3 * (L + 1) := by
  set Q := (range (Nat.log 2 N + 1)).filter
    (fun q => 2 ^ q ≤ h + (L + 1) ∧ h ≤ 2 * 2 ^ q + (L + 1))
  have hsub : (ggScales N).filter (fun s => s ≤ h + (L + 1) ∧ h ≤ 2 * s + (L + 1)) ⊆
      Q.image (2 ^ ·) := by
    intro s hs
    rw [mem_filter] at hs
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs.1
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hs.2⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  by_cases hh : h ≤ 2 * (L + 1)
  · have hQr : Q ⊆ range (3 * (L + 1)) := by
      intro q hq
      have h1 : 2 ^ q ≤ h + (L + 1) := (mem_filter.mp hq).2.1
      have h2 : q < 2 ^ q := Nat.lt_two_pow_self
      rw [mem_range]
      omega
    exact (card_le_card hQr).trans (by rw [card_range])
  · push Not at hh
    set q₀ := Nat.log 2 h
    have hlow : 2 ^ q₀ ≤ h := Nat.pow_log_le_self 2 (by omega)
    have hhi : h < 2 ^ (q₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) h
    have hQi : Q ⊆ Finset.Ico (q₀ - 1) (q₀ + 2) := by
      intro q hq
      obtain ⟨h1, h2⟩ := (mem_filter.mp hq).2
      have hlt1 : 2 ^ q < 2 ^ (q₀ + 2) := by
        have : 2 ^ (q₀ + 2) = 2 * 2 ^ (q₀ + 1) := by ring
        omega
      have hq_lt : q < q₀ + 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt1
      have hlt2 : 2 ^ q₀ < 2 ^ (q + 2) := by
        have : 2 ^ (q + 2) = 4 * 2 ^ q := by ring
        omega
      have hq_gt : q₀ < q + 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
      rw [Finset.mem_Ico]
      omega
    calc Q.card ≤ (Finset.Ico (q₀ - 1) (q₀ + 2)).card := card_le_card hQi
      _ = q₀ + 2 - (q₀ - 1) := Nat.card_Ico _ _
      _ ≤ 3 := by omega
      _ ≤ 3 * (L + 1) := by omega

private lemma gg_ss_inv_scales_le {s₁ s₂ L₁ L₂ h h' : ℕ}
    (hh : h ≤ 2 * s₁ + (L₁ + 1)) (hh' : h' ≤ 2 * s₂ + (L₂ + 1)) :
    1 / (1 + (s₁ : ℝ) + (s₂ : ℝ)) ≤
      3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + (h' : ℝ) + 1) := by
  have hs1 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg _
  have hs2 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ (L₁ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) L₁; linarith
  have hL2 : (1 : ℝ) ≤ (L₂ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) L₂; linarith
  have hhR : (h : ℝ) ≤ 2 * (s₁ : ℝ) + ((L₁ : ℝ) + 1) := by exact_mod_cast hh
  have hh'R : (h' : ℝ) ≤ 2 * (s₂ : ℝ) + ((L₂ : ℝ) + 1) := by exact_mod_cast hh'
  have hden1 : (0 : ℝ) < 1 + (s₁ : ℝ) + (s₂ : ℝ) := by positivity
  have hden2 : (0 : ℝ) < (h : ℝ) + (h' : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hab : ((L₁ : ℝ) + 1) + ((L₂ : ℝ) + 1) + 1 ≤ 3 * (((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1)) := by
    nlinarith
  have h1ab : (1 : ℝ) ≤ ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) := by nlinarith
  nlinarith

private lemma gg_ss_sum_scales_armGreenI_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (d L₁ L₂ : ℕ) (i i' : V) :
    ∑ s₁ ∈ ggScales (Fintype.card V), ∑ s₂ ∈ ggScales (Fintype.card V),
        (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) *
          ∑ z, armGreenI G T d s₁ L₁ i z * armGreenI G T d s₂ L₂ i' z ≤
      27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 *
        ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
          Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
            ((h : ℝ) + (h' : ℝ) + 1) := by
  set N := Fintype.card V
  set S := ggScales N
  set P₁ : ℕ → ℕ → Prop := fun s h => s ≤ h + (L₁ + 1) ∧ h ≤ 2 * s + (L₁ + 1)
  set P₂ : ℕ → ℕ → Prop := fun s h => s ≤ h + (L₂ + 1) ∧ h ≤ 2 * s + (L₂ + 1)
  set g₁ : ℕ → V → ℝ := fun h z => Walks.greenLen (restr G T) d h i z
  set g₂ : ℕ → V → ℝ := fun h z => Walks.greenLen (restr G T) d h i' z
  have hg₁0 : ∀ h z, 0 ≤ g₁ h z := fun h z => SCPos0.greenLen_nonneg (restr G T) d h i z
  have hg₂0 : ∀ h z, 0 ≤ g₂ h z := fun h z => SCPos0.greenLen_nonneg (restr G T) d h i' z
  have hexp :
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) *
          ∑ z, armGreenI G T d s₁ L₁ i z * armGreenI G T d s₂ L₂ i' z =
      ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N, g₁ h z * g₂ h' z *
        ∑ s₁ ∈ S.filter (fun s₁ => P₁ s₁ h), ∑ s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'),
          (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) := by
    have hstep1 : ∀ (s₁ s₂ : ℕ),
        (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) *
            ∑ z, armGreenI G T d s₁ L₁ i z * armGreenI G T d s₂ L₂ i' z =
        ∑ z, ∑ h ∈ range N, ∑ h' ∈ range N,
          if P₁ s₁ h ∧ P₂ s₂ h' then
            g₁ h z * g₂ h' z * (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ)))
          else 0 := by
      intro s₁ s₂
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      unfold armGreenI
      rw [Finset.sum_mul_sum, mul_sum, Finset.sum_filter]
      refine sum_congr rfl fun h _ => ?_
      by_cases h1 : P₁ s₁ h
      · rw [if_pos h1, mul_sum, Finset.sum_filter]
        refine sum_congr rfl fun h' _ => ?_
        by_cases h2 : P₂ s₂ h'
        · rw [if_pos h2, if_pos ⟨h1, h2⟩, mul_comm]
        · rw [if_neg h2, if_neg (fun hp => h2 hp.2)]
      · rw [if_neg h1]
        symm
        refine sum_eq_zero fun h' _ => if_neg (fun hp => h1 hp.1)
    simp_rw [hstep1]
    conv_lhs =>
      arg 2; ext s₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    conv_lhs =>
      arg 2; ext s₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    conv_lhs =>
      arg 2; ext s₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun s₁ _ => ?_
    by_cases h1 : P₁ s₁ h
    · rw [if_pos h1, mul_sum, Finset.sum_filter]
      refine sum_congr rfl fun s₂ _ => ?_
      by_cases h2 : P₂ s₂ h'
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, if_neg (fun hp => h2 hp.2)]
    · rw [if_neg h1]
      refine sum_eq_zero fun s₂ _ => if_neg (fun hp => h1 hp.1)
  rw [hexp, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h' _ => ?_
  have hinner :
      ∑ s₁ ∈ S.filter (fun s₁ => P₁ s₁ h), ∑ s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'),
          (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) ≤
        27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + (h' : ℝ) + 1) := by
    set B := 3 * ((L₁ : ℝ) + 1) * ((L₂ : ℝ) + 1) / ((h : ℝ) + (h' : ℝ) + 1)
    have hB0 : 0 ≤ B := by positivity
    have h1 :
        ∑ s₁ ∈ S.filter (fun s₁ => P₁ s₁ h), ∑ s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'),
            (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) ≤
          ∑ s₁ ∈ S.filter (fun s₁ => P₁ s₁ h), ∑ s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'), B :=
      sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ =>
        gg_ss_inv_scales_le (mem_filter.mp hs₁).2.2 (mem_filter.mp hs₂).2.2
    have hc1 : ((S.filter (fun s₁ => P₁ s₁ h)).card : ℝ) ≤ 3 * ((L₁ : ℝ) + 1) := by
      exact_mod_cast gg_ss_card_scales_filter_le N L₁ h
    have hc2 : ((S.filter (fun s₂ => P₂ s₂ h')).card : ℝ) ≤ 3 * ((L₂ : ℝ) + 1) := by
      exact_mod_cast gg_ss_card_scales_filter_le N L₂ h'
    calc _ ≤ ∑ _s₁ ∈ S.filter (fun s₁ => P₁ s₁ h),
              ∑ _s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'), B := h1
      _ = ((S.filter (fun s₁ => P₁ s₁ h)).card : ℝ) *
            (((S.filter (fun s₂ => P₂ s₂ h')).card : ℝ) * B) := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ (3 * ((L₁ : ℝ) + 1)) * ((3 * ((L₂ : ℝ) + 1)) * B) := by
          refine mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 hB0) (by positivity) (by positivity)
      _ = 27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + (h' : ℝ) + 1) := by
          simp only [B, ← mul_div_assoc]; congr 1; ring
  calc g₁ h z * g₂ h' z *
        ∑ s₁ ∈ S.filter (fun s₁ => P₁ s₁ h), ∑ s₂ ∈ S.filter (fun s₂ => P₂ s₂ h'),
          (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ)))
      ≤ g₁ h z * g₂ h' z *
          (27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 / ((h : ℝ) + (h' : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg (hg₁0 h z) (hg₂0 h' z))
    _ = 27 * ((L₁ : ℝ) + 1) ^ 2 * ((L₂ : ℝ) + 1) ^ 2 *
          (g₁ h z * g₂ h' z / ((h : ℝ) + (h' : ℝ) + 1)) := by
        rw [← mul_div_assoc, ← mul_div_assoc]; congr 1; ring

/-! ## §4. Prefix series bound via `rdn_lls_prefix_le` -/

private lemma gg_ss_list_sum_snd_le : ∀ σ : List (ℕ × ℕ),
    ((σ.map Prod.snd).sum : ℝ) ≤ (σ.map (fun q => (1 : ℝ) + (q.2 : ℝ))).sum
  | [] => by simp
  | q :: σ => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [gg_ss_list_sum_snd_le σ]

private lemma gg_ss_list_prod_le {α : Type*} (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) :
    ∀ l : List α, (l.map f).prod ≤ (l.map g).prod
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (hfg a) (gg_ss_list_prod_le f g hf hfg l) ?_ ?_
    · exact List.prod_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy; exact hf x
    · exact (hf a).trans (hfg a)

private lemma gg_ss_prefix_term_le {ε K₀ Cg : ℝ} (hε : 0 ≤ ε) (hK₀ : 0 ≤ K₀) (hCg : 0 ≤ Cg)
    (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    (ε * K₀) ^ σ.length * armFac Cg D₁ σ * (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
      Cg * (σ.map (fun q => ε * (K₀ * Cg * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
  have hmom : ((σ.map Prod.snd).sum : ℝ) + 1 ≤ (σ.map (fun q => (q.2 : ℝ) + 2)).prod := by
    have h1 := gg_ss_list_sum_snd_le σ
    have h2 := rdn_lls_moment σ
    linarith
  have hsq : (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
      (σ.map (fun q => ((q.2 : ℝ) + 2) ^ 2)).prod := by
    calc (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
        ≤ ((σ.map (fun q => (q.2 : ℝ) + 2)).prod) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmom 2
      _ = (σ.map (fun q => ((q.2 : ℝ) + 2) ^ 2)).prod := by
          rw [sq, ← List.prod_map_mul]
          congr 1; exact List.map_congr_left fun q _ => (sq _).symm
  have hD₁ : (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod ≤
      (σ.map (fun q => ((q.2 : ℝ) + 2) ^ D₁)).prod :=
    gg_ss_list_prod_le _ _ (fun q => by positivity)
      (fun q => pow_le_pow_left₀ (by positivity) (by linarith) D₁) σ
  have hD₁0 : 0 ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod :=
    List.prod_nonneg fun y hy => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; positivity
  have hprod_eq :
      (ε * (K₀ * Cg)) ^ σ.length * (σ.map (fun q => ((q.2 : ℝ) + 2) ^ D₁)).prod *
          (σ.map (fun q => ((q.2 : ℝ) + 2) ^ 2)).prod =
        (σ.map (fun q => ε * (K₀ * Cg * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
    have hc : (ε * (K₀ * Cg)) ^ σ.length = (σ.map (fun _ : ℕ × ℕ => ε * (K₀ * Cg))).prod := by
      simp
    rw [hc, ← List.prod_map_mul, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun q _ => by rw [pow_add]; ring
  unfold armFac
  calc (ε * K₀) ^ σ.length * (Cg ^ (σ.length + 1) * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod) *
          (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
      = Cg * ((ε * (K₀ * Cg)) ^ σ.length *
          ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
            (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2)) := by
        rw [pow_succ, mul_pow, mul_pow]; ring
    _ ≤ Cg * ((ε * (K₀ * Cg)) ^ σ.length *
          ((σ.map (fun q => ((q.2 : ℝ) + 2) ^ D₁)).prod *
            (σ.map (fun q => ((q.2 : ℝ) + 2) ^ 2)).prod)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hCg
        exact mul_le_mul hD₁ hsq (sq_nonneg _) (List.prod_nonneg fun y hy => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; positivity)
    _ = Cg * ((ε * (K₀ * Cg)) ^ σ.length * (σ.map (fun q => ((q.2 : ℝ) + 2) ^ D₁)).prod *
          (σ.map (fun q => ((q.2 : ℝ) + 2) ^ 2)).prod) := by ring
    _ = Cg * (σ.map (fun q => ε * (K₀ * Cg * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := by
        rw [hprod_eq]

private lemma gg_ss_prefix_sum_le {d D₁ : ℕ} {α δ Cg : ℝ} (hα : 0 < α) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2) (hCg : 0 ≤ Cg) (j : ℕ) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
        (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * armFac Cg D₁ σ *
          (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2 ≤
      Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdn_ss_CB d * Cg)) := by
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  calc ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * armFac Cg D₁ σ *
            (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
      ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          Cg * (σ.map (fun q => epsJ δ (j + 1) *
            (rdn_ss_CB d * Cg * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod :=
        sum_le_sum fun σ _ => gg_ss_prefix_term_le hε0 hCB0 hCg D₁ σ
    _ = Cg * ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (σ.map (fun q => epsJ δ (j + 1) *
            (rdn_ss_CB d * Cg * ((q.2 : ℝ) + 2) ^ (D₁ + 2)))).prod := (mul_sum _ _ _).symm
    _ ≤ Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdn_ss_CB d * Cg)) :=
        mul_le_mul_of_nonneg_left
          (rdn_lls_prefix_le hα hδ0 hδ1 (D := D₁ + 2) hαD (mul_nonneg hCB0 hCg) j (j + 1) le_rfl)
          hCg

/-! ## §5. Unified cycle bound and main theorem -/

private lemma gg_ss_core {d D₁ C₁ D D' : ℕ} {cg Cg Csc α δ : ℝ}
    (hcg : 0 < cg) (hCg : 0 ≤ Cg) (hCsc : 0 ≤ Csc)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : Finset V) (hT : T ⊆ univ.erase v)
    (b : V → ℝ) (hadm : SibAdm d T (rootsOf G T) b) (hpos : ∀ x ∈ T, 0 < b x)
    (i i' : V) (hne : i ≠ i') (hvi : G.Adj v i) (hvi' : G.Adj v i')
    (hgood_i : ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop) (z : V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i z) ^ 2 ≤
          (armFac Cg D₁ σ * Real.exp (-(cg * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            armGreenI G T d s (σ.map Prod.snd).sum i z) ^ 2)
    (hgood_i' : ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ k : ℕ, k ≤ j + 1 →
      ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop) (z : V),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            (∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i' z) ^ 2 ≤
          (armFac Cg D₁ σ * Real.exp (-(cg * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            armGreenI G T d s (σ.map Prod.snd).sum i' z) ^ 2)
    (hsc : ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
        Walks.greenLen (restr G T) d h i z * Walks.greenLen (restr G T) d h' i' z /
          ((h : ℝ) + (h' : ℝ) + 1) ≤ Csc * cycleSum G d v)
    (η : ℝ) (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      |sibMajSgg G T b α δ d j C₁ D D' i i'| ≤
        (2 / cg) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 27 * Csc *
          (Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdn_ss_CB d * Cg))) ^ 2) *
          cycleSum G d v + η := by
  obtain ⟨j₀i, hgi⟩ := hgood_i
  obtain ⟨j₀i', hgi'⟩ := hgood_i'
  set N := Fintype.card V
  set S := ggScales N
  set Pbd := Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdn_ss_CB d * Cg))
  set Ctot := rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 27 * Csc * Pbd ^ 2
  set Berr := (2 * (N : ℝ) + 3) * Ctot * cycleSum G d v
  have hLam0 : 0 ≤ rdn_ss_Lam d := zero_le_one.trans (rdn_ss_one_le_Lam d)
  have hCR2 : 0 ≤ rdn_ss_CR d ^ 2 := sq_nonneg _
  have hPbd0 : 0 ≤ Pbd := by positivity
  have hCtot0 : 0 ≤ Ctot := by positivity
  have hcyc0 : 0 ≤ cycleSum G d v := bdc_cycleSum_nonneg G d v
  have hBerr0 : 0 ≤ Berr := by positivity
  set j₁ : ℕ := Nat.ceil (δ * Berr / η)
  refine ⟨max (max j₀i j₀i') j₁, fun j hj => ?_⟩
  have hji : j₀i ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)
  have hji' : j₀i' ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)
  have hj1 : j₁ ≤ j := le_trans (le_max_right _ _) hj
  set M := rdM G T b δ j
  set ε := epsJ δ (j + 1)
  have hMε : M.ε = ε := rfl
  have hb0 : ∀ u, 0 ≤ b u := fun u => (hadm.1 u).1
  have hM : M.Valid := rdM_valid hb0 hδ0.le j
  have hεf := rd_eps_facts hδ0.le j
  have hε0 : 0 < ε := rd_eps_pos hδ0 j
  have hε1 : ε < 1 := hεf.2.2.2
  have hεle : ε ≤ δ / ((j : ℝ) + 1) := hεf.2.2.1
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  set g1 := fun σ m r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z
  set g2 := fun σ m r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i' z
  have hg1_nn : ∀ σ m r z, 0 ≤ g1 σ m r z := fun σ m r z =>
    gg_ss_armGoodOne_nonneg G T hb0 δ d j C₁ D D' _ σ m r i z
  have hg2_nn : ∀ σ m r z, 0 ≤ g2 σ m r z := fun σ m r z =>
    gg_ss_armGoodOne_nonneg G T hb0 δ d j C₁ D D' _ σ m r i' z
  -- Nonnegativity of `sibMajSgg`
  have hSgg_nn : 0 ≤ sibMajSgg G T b α δ d j C₁ D D' i i' := by
    unfold sibMajSgg
    refine sum_nonneg fun k _ => sum_nonneg fun r _ =>
      mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r)
        (mul_nonneg hε0.le (mul_nonneg (mul_nonneg hLam0 hCR2)
          (sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ =>
            mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _)
              (pow_nonneg (mul_nonneg hε0.le hCB0) _))
              (sum_nonneg fun m₁ _ => sum_nonneg fun m₂ _ =>
                sum_nonneg fun z _ => mul_nonneg (hg1_nn _ _ _ _) (hg2_nn _ _ _ _)))))
  rw [abs_of_nonneg hSgg_nn]
  -- Define dyadic block sums for each arm
  set B : ℕ → Finset ℕ := fun s => (range (N + 1)).filter (fun m => dyScale m = s)
  set X1 : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ s r z => ∑ m ∈ B s, g1 σ m r z
  set X2 : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ s r z => ∑ m ∈ B s, g2 σ m r z
  -- Step 1: for each `k, r, σ₁, σ₂`, enlarge `m₁, m₂` to `range (N + 1)` and group by dyadic scale
  have hstep1 : ∀ k r σ₁ σ₂,
      ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
          ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z ≤
        ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z := by
    intro k r σ₁ σ₂
    have h1 :
        ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
            ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z ≤
          ∑ m₁ ∈ range (N + 1), ∑ m₂ ∈ range (N + 1),
            ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z := by
      refine (gg_ss_sum_range_le_of_zero_gt
        (fun m₁ => sum_nonneg fun m₂ _ => sum_nonneg fun z _ =>
          mul_nonneg (hg1_nn _ _ _ _) (hg2_nn _ _ _ _))
        (fun m₁ hm₁ => sum_eq_zero fun m₂ _ => sum_eq_zero fun z _ => by
          rw [show g1 σ₁ m₁ r z = 0 from gg_ss_armGoodOne_eq_zero_of_gt G T b δ d j C₁ D D' _
            σ₁ hm₁ r i z, zero_mul])).trans ?_
      refine sum_le_sum fun m₁ _ => gg_ss_sum_range_le_of_zero_gt
        (fun m₂ => sum_nonneg fun z _ => mul_nonneg (hg1_nn _ _ _ _) (hg2_nn _ _ _ _))
        (fun m₂ hm₂ => sum_eq_zero fun z _ => by
          rw [show g2 σ₂ m₂ r z = 0 from gg_ss_armGoodOne_eq_zero_of_gt G T b δ d j C₁ D D' _
            σ₂ hm₂ r i' z, mul_zero])
    refine h1.trans (le_of_eq ?_)
    have hfib1 := (Finset.sum_fiberwise_of_maps_to (s := range (N + 1)) (t := S)
      (g := dyScale) (fun m hm => gg_ss_dyScale_mem_scales hm)
      (fun m₁ => ∑ m₂ ∈ range (N + 1), ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z)).symm
    rw [hfib1]
    refine sum_congr rfl fun s₁ _ => ?_
    have hfib2 : ∀ m₁, ∑ m₂ ∈ range (N + 1), ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z =
        ∑ s₂ ∈ S, ∑ m₂ ∈ B s₂, ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z := fun m₁ =>
      (Finset.sum_fiberwise_of_maps_to (s := range (N + 1)) (t := S) (g := dyScale)
        (fun m hm => gg_ss_dyScale_mem_scales hm) _).symm
    simp_rw [hfib2]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s₂ _ => ?_
    simp_rw [X1, X2, Finset.sum_mul_sum]
    conv_lhs =>
      arg 2; ext m₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  -- Step 2: Cauchy–Schwarz over records + `H_good` at fixed `k, σ₁, σ₂, s₁, s₂`
  have hstep2 : ∀ k ∈ range (j + 1),
      ∀ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∀ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
      ∀ s₁ ∈ S, ∀ s₂ ∈ S,
        ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z ≤
          armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
            Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k)) *
            ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
              armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
    intro k hk σ₁ hσ₁ σ₂ hσ₂ s₁ hs₁ s₂ hs₂
    have hk_le : k ≤ j + 1 := Nat.le_of_lt (mem_range.mp hk)
    have hok₁ : ShapeOK k σ₁ := gg_ss_rdnLSel_shapeOK _ hσ₁
    have hok₂ : ShapeOK k σ₂ := gg_ss_rdnLSel_shapeOK _ hσ₂
    have hcs := sib_cs_records (M.recs k) univ M.recordProb
      (fun r _ => SCClock.ClockData.recordProb_nonneg hM r) (X1 σ₁ s₁) (X2 σ₂ s₂)
    refine hcs.trans ?_
    have hfac1_nn : 0 ≤ armFac Cg D₁ σ₁ := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hCg _) (List.prod_nonneg fun y hy => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; positivity)
    have hfac2_nn : 0 ≤ armFac Cg D₁ σ₂ := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hCg _) (List.prod_nonneg fun y hy => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; positivity)
    have hgI_nn : ∀ s L x z, 0 ≤ armGreenI G T d s L x z := fun s L x z =>
      sum_nonneg fun h _ => SCPos0.greenLen_nonneg (restr G T) d h x z
    have hterm : ∀ z,
        √(∑ r ∈ M.recs k, M.recordProb r * X1 σ₁ s₁ r z ^ 2) *
          √(∑ r ∈ M.recs k, M.recordProb r * X2 σ₂ s₂ r z ^ 2) ≤
        (armFac Cg D₁ σ₁ * Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
          armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z) *
        (armFac Cg D₁ σ₂ * Real.exp (-(cg * SCClock.gridT ε k * s₂)) *
          armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z) := by
      intro z
      have ha1 := hgi j hji k hk_le σ₁ hok₁ s₁ (fun _ _ => True) z
      have ha2 := hgi' j hji' k hk_le σ₂ hok₂ s₂ (fun _ _ => True) z
      have hsq1 : √(∑ r ∈ M.recs k, M.recordProb r * X1 σ₁ s₁ r z ^ 2) ≤
          armFac Cg D₁ σ₁ * Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
            armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z := by
        calc _ ≤ √((armFac Cg D₁ σ₁ * Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
                armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z) ^ 2) := Real.sqrt_le_sqrt ha1
          _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg hfac1_nn (Real.exp_pos _).le)
                (hgI_nn _ _ _ _))
      have hsq2 : √(∑ r ∈ M.recs k, M.recordProb r * X2 σ₂ s₂ r z ^ 2) ≤
          armFac Cg D₁ σ₂ * Real.exp (-(cg * SCClock.gridT ε k * s₂)) *
            armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
        calc _ ≤ √((armFac Cg D₁ σ₂ * Real.exp (-(cg * SCClock.gridT ε k * s₂)) *
                armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z) ^ 2) := Real.sqrt_le_sqrt ha2
          _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg hfac2_nn (Real.exp_pos _).le)
                (hgI_nn _ _ _ _))
      exact mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hfac1_nn (Real.exp_pos _).le) (hgI_nn _ _ _ _))
    refine (sum_le_sum fun z _ => hterm z).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hexp_mul : Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
        Real.exp (-(cg * SCClock.gridT ε k * s₂)) =
        Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (armFac Cg D₁ σ₁ * Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
            armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z) *
          (armFac Cg D₁ σ₂ * Real.exp (-(cg * SCClock.gridT ε k * s₂)) *
            armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z)
        = armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
            (Real.exp (-(cg * SCClock.gridT ε k * s₁)) *
              Real.exp (-(cg * SCClock.gridT ε k * s₂))) *
            (armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
              armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z) := by ring
      _ = _ := by rw [hexp_mul]
  -- Step 3: Put Steps 1 & 2 into `sibMajSgg`, enlarge `rdnLSel k ⊆ rdnLSel (j+1)`, swap `k` inside
  set Sel := rdnLSel (rdnLF δ j α) (j + 1)
  have hfac_nn : ∀ σ, 0 ≤ armFac Cg D₁ σ := fun σ => by
    unfold armFac
    exact mul_nonneg (pow_nonneg hCg _) (List.prod_nonneg fun y hy => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; positivity)
  have hgI_nn : ∀ s L x z, 0 ≤ armGreenI G T d s L x z := fun s L x z =>
    sum_nonneg fun h _ => SCPos0.greenLen_nonneg (restr G T) d h x z
  have hstep3 :
      sibMajSgg G T b α δ d j C₁ D D' i i' ≤
        rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
            ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
            ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
            ∑ s₁ ∈ S, ∑ s₂ ∈ S,
              (∑ k ∈ range (j + 1), ε *
                Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
              ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
    have hk_bound : ∀ k ∈ range (j + 1),
        ∑ r ∈ M.recs k, M.recordProb r *
          (ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                  ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z)) ≤
        rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
            ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
            ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
            ∑ s₁ ∈ S, ∑ s₂ ∈ S,
              (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
              ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
      intro k hk
      have hk_le : k ≤ j + 1 := Nat.le_of_lt (mem_range.mp hk)
      have hsub : rdnLSel (rdnLF δ j α) k ⊆ Sel := gg_ss_rdnLSel_mono _ hk_le
      have hA :
          ∑ r ∈ M.recs k, M.recordProb r *
            (ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
              ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
                (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                  ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                    ∑ z, g1 σ₁ m₁ r z * g2 σ₂ m₂ r z)) ≤
          ∑ r ∈ M.recs k, M.recordProb r *
            (ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
              ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
                (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                  ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z)) := by
        refine sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ =>
                  mul_le_mul_of_nonneg_left (hstep1 k r σ₁ σ₂)
                    (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _)
                      (pow_nonneg (mul_nonneg hε0.le hCB0) _)))
                (mul_nonneg hLam0 hCR2)) hε0.le)
            (SCClock.ClockData.recordProb_nonneg hM r)
      have hrearr :
          ∑ r ∈ M.recs k, M.recordProb r *
            (ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
              ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
                (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                  ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z)) =
          rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                ∑ s₁ ∈ S, ∑ s₂ ∈ S, ε *
                  ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z := by
        simp_rw [← mul_assoc]
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s₂ _ => ?_
        refine sum_congr rfl fun r _ => ?_
        ring
      have hB :
          rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
                ∑ s₁ ∈ S, ∑ s₂ ∈ S, ε *
                  ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z ≤
          rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
              ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S,
                (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
                ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ₁ hσ₁ => sum_le_sum fun σ₂ hσ₂ => ?_)
          (mul_nonneg hLam0 hCR2)
        have h1 :
            (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S, ε *
                ∑ r ∈ M.recs k, M.recordProb r * ∑ z, X1 σ₁ s₁ r z * X2 σ₂ s₂ r z ≤
            (ε * rdn_ss_CB d) ^ σ₁.length * (ε * rdn_ss_CB d) ^ σ₂.length *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S, ε *
                (armFac Cg D₁ σ₁ * armFac Cg D₁ σ₂ *
                  Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k)) *
                  ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                    armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ =>
              mul_le_mul_of_nonneg_left (hstep2 k hk σ₁ hσ₁ σ₂ hσ₂ s₁ hs₁ s₂ hs₂) hε0.le)
            (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _)
              (pow_nonneg (mul_nonneg hε0.le hCB0) _))
        refine h1.trans (le_of_eq ?_)
        simp_rw [mul_sum]
        refine sum_congr rfl fun s₁ _ => sum_congr rfl fun s₂ _ => by ring
      have hC :
          rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
              ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S,
                (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
                ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z ≤
          rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
              ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
              ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S,
                (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
                ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := by
        have hterm_nn : ∀ σ₁ σ₂,
            0 ≤ ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
              ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S,
                (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
                ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := fun σ₁ σ₂ =>
          mul_nonneg
            (mul_nonneg
              (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₁))
              (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₂)))
            (sum_nonneg fun s₁ _ => sum_nonneg fun s₂ _ =>
              mul_nonneg (mul_nonneg hε0.le (Real.exp_pos _).le)
                (sum_nonneg fun z _ => mul_nonneg (hgI_nn _ _ _ _) (hgI_nn _ _ _ _)))
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hLam0 hCR2)
        refine (sum_le_sum_of_subset_of_nonneg hsub fun σ₁ _ _ =>
          sum_nonneg fun σ₂ _ => hterm_nn σ₁ σ₂).trans ?_
        exact sum_le_sum fun σ₁ _ =>
          sum_le_sum_of_subset_of_nonneg hsub fun σ₂ _ _ => hterm_nn σ₁ σ₂
      exact hA.trans (hrearr.le.trans (hB.trans hC))
    calc sibMajSgg G T b α δ d j C₁ D D' i i'
        ≤ ∑ k ∈ range (j + 1), rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
            ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
              ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
              ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
              ∑ s₁ ∈ S, ∑ s₂ ∈ S,
                (ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k))) *
                ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                  armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z := sum_le_sum hk_bound
      _ = _ := by
          rw [← mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine sum_congr rfl fun σ₁ _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun σ₂ _ => ?_
          rw [← mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun s₂ _ => ?_
          rw [← sum_mul]
  -- Step 4: Time sum bound (`sib_time_sum`) + factor out `2/cg + ε(2N+3)`
  set Msum := rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
    ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
      ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
      ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) *
        ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
          armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z
  have htime : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      ∑ k ∈ range (j + 1), ε * Real.exp (-(cg * ((s₁ : ℝ) + (s₂ : ℝ)) * SCClock.gridT ε k)) ≤
        (2 / cg + ε * (2 * (N : ℝ) + 3)) * (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) := by
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨h1a, h1b⟩ := gg_ss_scales_bounds hs₁
    obtain ⟨h2a, h2b⟩ := gg_ss_scales_bounds hs₂
    have hs1_1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast h1a
    have hs2_1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast h2a
    have hts := sib_time_sum hcg hε0 hε1 (j + 1) (r := (s₁ : ℝ)) (r' := (s₂ : ℝ))
      (by linarith) (by linarith) (by linarith)
    have hsum_le : 1 + (s₁ : ℝ) + (s₂ : ℝ) ≤ 2 * (N : ℝ) + 3 := by
      have a1 : (s₁ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1b
      have a2 : (s₂ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h2b
      linarith
    have hden : (0 : ℝ) < 1 + (s₁ : ℝ) + (s₂ : ℝ) := by linarith
    have hε_le : ε ≤ ε * (2 * (N : ℝ) + 3) * (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ hden]
      nlinarith
    have h2_eq : 2 / (cg * (1 + (s₁ : ℝ) + (s₂ : ℝ))) =
        (2 / cg) * (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) := by field_simp
    linarith
  have hstep4 : sibMajSgg G T b α δ d j C₁ D D' i i' ≤
      (2 / cg + ε * (2 * (N : ℝ) + 3)) * Msum := by
    refine hstep3.trans ?_
    have hpull :
        rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
            ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
            ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
            ∑ s₁ ∈ S, ∑ s₂ ∈ S,
              ((2 / cg + ε * (2 * (N : ℝ) + 3)) * (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ)))) *
              ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
                armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z =
        (2 / cg + ε * (2 * (N : ℝ) + 3)) * Msum := by
      simp only [Msum]
      simp_rw [mul_sum]
      refine sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ =>
        sum_congr rfl fun s₁ _ => sum_congr rfl fun s₂ _ => by ring
    rw [← hpull]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ =>
        mul_le_mul_of_nonneg_right (htime s₁ hs₁ s₂ hs₂)
          (sum_nonneg fun z _ => mul_nonneg (hgI_nn _ _ _ _) (hgI_nn _ _ _ _)))
        (mul_nonneg
          (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₁))
          (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₂))))
      (mul_nonneg hLam0 hCR2)
  -- Step 5: Bound `Msum ≤ Ctot * cycleSum G d v` via dyadic splicing + `rdn_lls_prefix_le`
  have hMsum_le : Msum ≤ Ctot * cycleSum G d v := by
    have hsp : ∀ σ₁ σ₂ : List (ℕ × ℕ),
        ∑ s₁ ∈ S, ∑ s₂ ∈ S, (1 / (1 + (s₁ : ℝ) + (s₂ : ℝ))) *
            ∑ z, armGreenI G T d s₁ (σ₁.map Prod.snd).sum i z *
              armGreenI G T d s₂ (σ₂.map Prod.snd).sum i' z ≤
          27 * (((σ₁.map Prod.snd).sum : ℝ) + 1) ^ 2 *
            (((σ₂.map Prod.snd).sum : ℝ) + 1) ^ 2 * (Csc * cycleSum G d v) := fun σ₁ σ₂ =>
      (gg_ss_sum_scales_armGreenI_le G T d (σ₁.map Prod.snd).sum (σ₂.map Prod.snd).sum i i').trans
        (mul_le_mul_of_nonneg_left hsc (by positivity))
    set PrefSum := ∑ σ ∈ Sel, (ε * rdn_ss_CB d) ^ σ.length * armFac Cg D₁ σ *
      (((σ.map Prod.snd).sum : ℝ) + 1) ^ 2
    have hPref0 : 0 ≤ PrefSum := sum_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ)) (sq_nonneg _)
    have hPref_le : PrefSum ≤ Pbd := gg_ss_prefix_sum_le hα hδ0 hδ1 hαD hCg j
    have hM1 : Msum ≤ rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
        (27 * (Csc * cycleSum G d v) * PrefSum ^ 2) := by
      have hsub : Msum ≤ rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ Sel, ∑ σ₂ ∈ Sel,
            ((ε * rdn_ss_CB d) ^ σ₁.length * armFac Cg D₁ σ₁) *
            ((ε * rdn_ss_CB d) ^ σ₂.length * armFac Cg D₁ σ₂) *
            (27 * (((σ₁.map Prod.snd).sum : ℝ) + 1) ^ 2 *
              (((σ₂.map Prod.snd).sum : ℝ) + 1) ^ 2 * (Csc * cycleSum G d v)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ =>
          mul_le_mul_of_nonneg_left (hsp σ₁ σ₂)
            (mul_nonneg
              (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₁))
              (mul_nonneg (pow_nonneg (mul_nonneg hε0.le hCB0) _) (hfac_nn σ₂))))
          (mul_nonneg hLam0 hCR2)
      refine hsub.trans (le_of_eq ?_)
      congr 1
      rw [sq, Finset.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ₂ _ => by ring
    calc Msum ≤ rdn_ss_Lam d * rdn_ss_CR d ^ 2 * (27 * (Csc * cycleSum G d v) * PrefSum ^ 2) :=
          hM1
      _ ≤ rdn_ss_Lam d * rdn_ss_CR d ^ 2 * (27 * (Csc * cycleSum G d v) * Pbd ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_nonneg hLam0 hCR2)
          exact pow_le_pow_left₀ hPref0 hPref_le 2
      _ = Ctot * cycleSum G d v := by simp only [Ctot]; ring
  -- Step 6: Finish with `ε * Berr ≤ η`
  have hεBerr : ε * Berr ≤ η := by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hceil : δ * Berr / η ≤ (j₁ : ℝ) := Nat.le_ceil _
    have hj_ge : δ * Berr / η ≤ (j : ℝ) + 1 := by
      have : (j₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hdiv : δ * Berr / ((j : ℝ) + 1) ≤ η := by
      rw [div_le_iff₀ hj_pos]
      have := (div_le_iff₀ hη).mp hj_ge
      linarith
    calc ε * Berr ≤ (δ / ((j : ℝ) + 1)) * Berr := mul_le_mul_of_nonneg_right hεle hBerr0
      _ = δ * Berr / ((j : ℝ) + 1) := by ring
      _ ≤ η := hdiv
  calc sibMajSgg G T b α δ d j C₁ D D' i i'
      ≤ (2 / cg + ε * (2 * (N : ℝ) + 3)) * Msum := hstep4
    _ ≤ (2 / cg + ε * (2 * (N : ℝ) + 3)) * (Ctot * cycleSum G d v) :=
        mul_le_mul_of_nonneg_left hMsum_le (by positivity)
    _ = (2 / cg) * Ctot * cycleSum G d v + ε * Berr := by simp only [Berr]; ring
    _ ≤ (2 / cg) * Ctot * cycleSum G d v + η := by linarith

/-- [GG-S] `pathpairs.tex:197-206`; `clocks.md:414-420`. -/
theorem gg_ss_proof {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGSSStmt d := by
  obtain ⟨Csc, hCsc, hsc⟩ := sib_splice_cycle H_splice H_cyc
  obtain ⟨cg, D₁, hcg, C₁₀, hC₁⟩ := H_good
  refine ⟨C₁₀, fun C₁ hC₁le => ?_⟩
  obtain ⟨D₀, hD⟩ := hC₁ C₁ hC₁le
  refine ⟨D₀, fun D hDle => ?_⟩
  obtain ⟨D'₀, hD'⟩ := hD D hDle
  refine ⟨D'₀, fun D' hD'le => ?_⟩
  obtain ⟨s₀g, Cg, hs₀g, hCg, hgood⟩ := hD' D' hD'le
  refine ⟨min s₀g 1, lt_min hs₀g one_pos, fun δ hδ0 hδle => ?_⟩
  have hδg : δ ≤ s₀g := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
  set α₀ : ℝ := 1 / (2 * (((D₁ + 2 : ℕ) : ℝ) + 1))
  refine ⟨α₀, by positivity, fun α hα0 hαle => ?_⟩
  have hαD : α * (((D₁ + 2 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hposD : (0 : ℝ) < (((D₁ + 2 : ℕ) : ℝ) + 1) := by positivity
    calc α * (((D₁ + 2 : ℕ) : ℝ) + 1)
        ≤ α₀ * (((D₁ + 2 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right hαle hposD.le
      _ = 1 / 2 := by simp only [α₀]; field_simp
  set C : ℝ := (2 / cg) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 27 * Csc *
    (Cg * Real.exp (2 * 3 ^ (D₁ + 3) * (rdn_ss_CB d * Cg))) ^ 2)
  have hLam0 : 0 ≤ rdn_ss_Lam d := zero_le_one.trans (rdn_ss_one_le_Lam d)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_, ?_⟩
  · intro V _ _ G _ hdeg v b hadm hpos i i' hne hvi hvi' η hη
    have hadm' : SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
      rwa [gg_ss_rootsOf_erase]
    exact gg_ss_core hcg hCg hCsc hα0 hδ0 hδ1 hαD G hdeg v (univ.erase v) Subset.rfl b hadm' hpos
      i i' hne hvi hvi'
      (hgood δ hδ0 hδg V G hdeg (univ.erase v) b hadm' hpos i)
      (hgood δ hδ0 hδg V G hdeg (univ.erase v) b hadm' hpos i')
      (hsc V G hdeg v i i' hne hvi hvi' (univ.erase v) Subset.rfl) η hη
  · intro V _ _ P t w bs hbs b hadm hpos i _ i' _ hne hvi hvi' η hη
    set l := SCGreen.barePath P w
    have hadm' : SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
      rwa [gg_ss_rootsOf_extV]
    have hsub : extV P l ⊆ univ.erase bs.cur := sib_extV_subset P w bs hbs
    exact gg_ss_core hcg hCg hCsc hα0 hδ0 hδ1 hαD P.GS P.GS_degree_le bs.cur (extV P l) hsub b
      hadm' hpos i i' hne hvi hvi'
      (hgood δ hδ0 hδg V P.GS P.GS_degree_le (extV P l) b hadm' hpos i)
      (hgood δ hδ0 hδg V P.GS P.GS_degree_le (extV P l) b hadm' hpos i')
      (hsc V P.GS P.GS_degree_le bs.cur i i' hne hvi hvi' (extV P l) hsub) η hη

end N
end SM
end SCClkSib
end CritFPTAS
