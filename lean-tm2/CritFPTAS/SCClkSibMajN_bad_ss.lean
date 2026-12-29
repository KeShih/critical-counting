import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le

/-!
# SIB-MAJ node [BAD-S] `bad_ss`: proof of `BadSSStmt d`

Source: `paper/parts/pathpairs.tex:216-235` ("A failed test" and the last paragraph);
`proof/clocks.md:422-432` ((C32)). Frozen statement: `SCClkSibMajNodes.lean:117`
(`SCClkSibMajDefs.lean:2004`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP
open scoped Matrix

/-! ## §1. Elementary combinatorics, exterior roots, and time-cutoff bounds -/

section aux

private lemma bad_ss_rdnLSel_pairwise (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by
    simp only [rdnLSel, mem_singleton] at h; subst h; simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', -⟩, rfl⟩
    · exact bad_ss_rdnLSel_pairwise F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨bad_ss_rdnLSel_pairwise F k σ' hσ', by simp, fun a ha b hb => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]
      rw [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact rdnLSel_fst_lt F k σ' hσ' q hq

private lemma bad_ss_rdnLSel_shapeOK (F : ℕ → Finset ℕ) (k : ℕ) {σ : List (ℕ × ℕ)}
    (hσ : σ ∈ rdnLSel F k) : ShapeOK k σ :=
  ⟨rdnLSel_fst_lt F k σ hσ, bad_ss_rdnLSel_pairwise F k σ hσ⟩

private lemma bad_ss_rootsOf_erase {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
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
    exact ⟨fun e => G.loopless.irrefl v (e ▸ hvx), v, fun h => h rfl, hvx.symm⟩

private lemma bad_ss_rootsOf_extV {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    rootsOf P.GS (extV P l) = SCForest.exX P l := by
  classical
  ext x
  simp only [rootsOf, extV, SCForest.exX, SCForest.extRoots, mem_filter, mem_sdiff, mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨_, hxl⟩, y, hy, hxy⟩
    refine ⟨hxl, y, ?_, hxy.symm⟩
    have hyS : y ∈ P.S := hxy.2.2
    by_contra hyl
    exact hy ⟨hyS, hyl⟩
  · rintro ⟨hxl, y, hyl, hyx⟩
    exact ⟨⟨hyx.2.2, hxl⟩, y, fun h => h.2 hyl, hyx.symm⟩

private lemma bad_ss_bFail_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) : 0 ≤ bFail G d h x :=
  sum_nonneg fun _ hl => Walks.disp_nonneg x hd hdeg (mem_filter.1 hl).1

private lemma bad_ss_armCost_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    0 ≤ armCost G T d C₁ D D' i S := by
  classical
  unfold armCost
  refine add_nonneg (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) ?_)
    (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (bad_ss_bFail_nonneg G hd hdeg _ x))
  split_ifs <;> norm_num

private lemma bad_ss_armCostCur_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (C₁ D D' S : ℕ) (t : ℕ) (w : Word d t) :
    0 ≤ armCostCur P C₁ D D' S t w := by
  unfold armCostCur
  cases P.bareRun w with
  | none => exact le_rfl
  | some bs =>
    exact sum_nonneg fun i _ =>
      bad_ss_armCost_nonneg P.GS _ hd (fun v => P.GS_degree_le v) C₁ D D' i S

private lemma bad_ss_armCostCur_dead {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (C₁ D D' S : ℕ) {t : ℕ} {w : Word d t}
    (hw : ¬ P.bareLiveP t w) : armCostCur P C₁ D D' S t w = 0 := by
  have h : P.bareRun w = none := by
    simpa [DirectedProblem.bareLiveP, Option.isSome_iff_ne_none] using hw
  unfold armCostCur
  rw [h]

private def badSS_P (σ : List (ℕ × ℕ)) : ℝ := (σ.map (fun q => (q.2 : ℝ) + 2)).prod

private lemma bad_ss_P_ge_one (σ : List (ℕ × ℕ)) : 1 ≤ badSS_P σ :=
  rdn_lls_one_le_prod _ (fun q => by have : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _; linarith) σ

private lemma bad_ss_len_add_sum : ∀ σ : List (ℕ × ℕ),
    ((σ.length + (σ.map Prod.snd).sum : ℕ) : ℝ) = (σ.map (fun q => (1 : ℝ) + q.2)).sum
  | [] => by simp
  | q :: σ => by
    rw [List.length_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have ih := bad_ss_len_add_sum σ
    push_cast at ih ⊢
    linarith

private lemma bad_ss_armSz_ge_two (σ : List (ℕ × ℕ)) (s : ℕ) : 2 ≤ armSz σ s := by
  unfold armSz; omega

private lemma bad_ss_armSz_pow_le (σ : List (ℕ × ℕ)) (b : ℕ) :
    (armSz σ (2 ^ b) : ℝ) ≤ 4 * badSS_P σ * (2 : ℝ) ^ b := by
  have hmom := rdn_lls_moment σ
  have hP := bad_ss_P_ge_one σ
  have h2b : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hlen := bad_ss_len_add_sum σ
  have heq : (armSz σ (2 ^ b) : ℝ) =
      2 + (σ.map (fun q => (1 : ℝ) + q.2)).sum + 2 * (2 : ℝ) ^ b := by
    unfold armSz
    rw [← hlen]
    push_cast
    ring
  rw [heq]
  have hP' : (σ.map (fun q => (1 : ℝ) + q.2)).sum ≤ badSS_P σ - 1 := by
    change _ ≤ badSS_P σ at hmom; linarith
  nlinarith

private lemma bad_ss_dyScale_lt {m b : ℕ} (h : dyScale m = 2 ^ b) : m < 2 * 2 ^ b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos b)
  · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    rw [pow_succ, mul_comm] at hlt
    unfold dyScale at h
    rw [← h]
    exact hlt

private lemma bad_ss_one_le_cutL {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {j k : ℕ} (hk : k ≤ j) : 1 ≤ cutL α δ (j + 1) k := by
  set u : ℝ := ((k : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    have hkj : ((k : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.succ_le_succ hk
    nlinarith
  have hpow : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  unfold cutL
  exact (Nat.one_le_floor_iff _).2 hpow

private lemma bad_ss_blk_empty_of_gt {N C b : ℕ} (hC : 1 ≤ C) (hgt : ¬ (2 ^ b ≤ C)) :
    (range (N + 1)).filter (fun m => dyScale m = 2 ^ b ∧ m ≤ C) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro m _ hm
  apply hgt
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [dyScale] at hm
    omega
  · have hle := Nat.pow_log_le_self 2 hm0.ne'
    unfold dyScale at hm
    omega

/-- Time sum on the grid for scales `2 ^ b ≤ cutL`: with `α ≤ 1 / N`, the total step weight over
all steps `k ≤ j` where `2 ^ b ≤ cutL α δ (j + 1) k` is at most `(2 ^ b) ^ (-N)`. -/
private lemma bad_ss_time_cut_le {α δ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α)
    (hαN : α ≤ 1 / (N : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j b : ℕ) :
    ∑ k ∈ (range (j + 1)).filter (fun k => 2 ^ b ≤ cutL α δ (j + 1) k), epsJ δ (j + 1) ≤
      (((2 : ℝ) ^ b) ^ N)⁻¹ := by
  set F := (range (j + 1)).filter (fun k => 2 ^ b ≤ cutL α δ (j + 1) k)
  by_cases hF : F.Nonempty
  · set km := F.max' hF
    have hkm_mem : km ∈ F := Finset.max'_mem F hF
    have hkm_lt : km < j + 1 := mem_range.1 (mem_filter.1 hkm_mem).1
    have hkm_cut : 2 ^ b ≤ cutL α δ (j + 1) km := (mem_filter.1 hkm_mem).2
    have hsub : F ⊆ range (km + 1) := fun k hk =>
      mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' F k hk))
    have hcard : F.card ≤ km + 1 := (Finset.card_le_card hsub).trans (by simp)
    set u : ℝ := ((km : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one (by positivity)]
      have : ((km : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by
        push_cast; exact_mod_cast hkm_lt
      nlinarith
    have h2b_le_u : (2 : ℝ) ^ b ≤ u ^ (-α) := by
      have h1 : (2 : ℝ) ^ b ≤ (cutL α δ (j + 1) km : ℝ) := by exact_mod_cast hkm_cut
      exact h1.trans (rdn_lls_cutL_le hδ0.le j km)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hu_le : u ^ (-α) ≤ u ^ (-(1 / (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
    have hpow : ((2 : ℝ) ^ b) ^ N ≤ u⁻¹ := by
      have h1 : ((2 : ℝ) ^ b) ^ N ≤ (u ^ (-(1 / (N : ℝ)))) ^ N :=
        pow_le_pow_left₀ (by positivity) (h2b_le_u.trans hu_le) N
      have h2 : (u ^ (-(1 / (N : ℝ)))) ^ N = u⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        have he : -(1 / (N : ℝ)) * (N : ℝ) = -1 := by field_simp [hNpos.ne']
        rw [he, Real.rpow_neg_one]
      rwa [h2] at h1
    have hu_inv : u ≤ (((2 : ℝ) ^ b) ^ N)⁻¹ := by
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ b) ^ N := by positivity
      rw [le_inv_comm₀ hu0 hpos]
      exact hpow
    have hε := rd_eps_facts hδ0.le j
    have hcardR : (F.card : ℝ) ≤ (km : ℝ) + 1 := by exact_mod_cast hcard
    calc ∑ k ∈ F, epsJ δ (j + 1) = (F.card : ℝ) * epsJ δ (j + 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((km : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
          mul_le_mul hcardR hε.2.2.1 hε.2.1 (by positivity)
      _ = u := by rw [hu]; push_cast; ring
      _ ≤ (((2 : ℝ) ^ b) ^ N)⁻¹ := hu_inv
  · rw [Finset.not_nonempty_iff_eq_empty.1 hF, sum_empty]
    positivity

private lemma bad_ss_geom_sum_le_two : ∀ N : ℕ, ∑ b ∈ range N, ((2 : ℝ)⁻¹) ^ b ≤ 2
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ']
    have ih := bad_ss_geom_sum_le_two N
    have hshift : ∑ b ∈ range N, ((2 : ℝ)⁻¹) ^ (b + 1) =
        (2 : ℝ)⁻¹ * ∑ b ∈ range N, ((2 : ℝ)⁻¹) ^ b := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [pow_succ']
    rw [pow_zero, hshift]
    linarith

private lemma bad_ss_dyadic_pair_sum (N M : ℕ) :
    ∑ b₁ ∈ range N, ∑ b₂ ∈ range N,
      ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) * (((2 : ℝ) ^ max b₁ b₂) ^ (M + 4))⁻¹ ≤ 4 := by
  have hterm : ∀ b₁ b₂ : ℕ,
      ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) * (((2 : ℝ) ^ max b₁ b₂) ^ (M + 4))⁻¹ ≤
        ((2 : ℝ)⁻¹) ^ b₁ * ((2 : ℝ)⁻¹) ^ b₂ := by
    intro b₁ b₂
    set x : ℝ := (2 : ℝ) ^ max b₁ b₂
    have hx : 0 < x := by positivity
    have heq : x ^ (M + 2) * (x ^ (M + 4))⁻¹ = (x ^ 2)⁻¹ := by
      have h1 : x ^ (M + 4) = x ^ (M + 2) * x ^ 2 := pow_add x (M + 2) 2
      rw [h1]
      field_simp [hx.ne']
    rw [heq]
    have h1 : (2 : ℝ) ^ b₁ ≤ x := pow_le_pow_right₀ (by norm_num) (le_max_left b₁ b₂)
    have h2 : (2 : ℝ) ^ b₂ ≤ x := pow_le_pow_right₀ (by norm_num) (le_max_right b₁ b₂)
    have hmul : (2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂ ≤ x ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (by positivity) hx.le
    calc (x ^ 2)⁻¹ ≤ ((2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂)⁻¹ := inv_anti₀ (by positivity) hmul
      _ = ((2 : ℝ)⁻¹) ^ b₁ * ((2 : ℝ)⁻¹) ^ b₂ := by rw [mul_inv, inv_pow, inv_pow]
  calc ∑ b₁ ∈ range N, ∑ b₂ ∈ range N,
        ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) * (((2 : ℝ) ^ max b₁ b₂) ^ (M + 4))⁻¹
      ≤ ∑ b₁ ∈ range N, ∑ b₂ ∈ range N, ((2 : ℝ)⁻¹) ^ b₁ * ((2 : ℝ)⁻¹) ^ b₂ :=
        sum_le_sum fun b₁ _ => sum_le_sum fun b₂ _ => hterm b₁ b₂
    _ = (∑ b ∈ range N, ((2 : ℝ)⁻¹) ^ b) * (∑ b ∈ range N, ((2 : ℝ)⁻¹) ^ b) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ 2 * 2 := mul_le_mul (bad_ss_geom_sum_le_two N) (bad_ss_geom_sum_le_two N)
        (sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 4 := by norm_num

private lemma bad_ss_sum_mul_le_tsum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (idx : ι → ℕ) (f : ι → ℝ) (g : ℕ → ℝ) {W : ℝ}
    (hf : ∀ x ∈ I, 0 ≤ f x) (hg : ∀ n, 0 ≤ g n) (hW : ∑ x ∈ I, f x ≤ W)
    (hidx : ∀ x ∈ I, 2 ≤ idx x)
    (hsumm : Summable (fun n : ℕ => if 2 ≤ n then g n else 0)) :
    ∑ x ∈ I, f x * g (idx x) ≤ W * ∑' n : ℕ, (if 2 ≤ n then g n else 0) := by
  have hW0 : 0 ≤ W := (sum_nonneg hf).trans hW
  rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image idx) (g := idx)
    (fun x hx => mem_image_of_mem idx hx) (f := fun x => f x * g (idx x))]
  have hfib : ∀ n ∈ I.image idx,
      ∑ x ∈ I.filter (fun x => idx x = n), f x * g (idx x) ≤
        W * (if 2 ≤ n then g n else 0) := by
    intro n hn
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hn
    rw [if_pos (hidx x₀ hx₀)]
    have hcongr : ∑ x ∈ I.filter (fun x => idx x = idx x₀), f x * g (idx x) =
        (∑ x ∈ I.filter (fun x => idx x = idx x₀), f x) * g (idx x₀) := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (hg _)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ I) fun x hx _ => hf x hx).trans hW
  calc ∑ n ∈ I.image idx, ∑ x ∈ I.filter (fun x => idx x = n), f x * g (idx x)
      ≤ ∑ n ∈ I.image idx, W * (if 2 ≤ n then g n else 0) := sum_le_sum hfib
    _ = W * ∑ n ∈ I.image idx, (if 2 ≤ n then g n else 0) := (mul_sum _ _ _).symm
    _ ≤ W * ∑' n : ℕ, (if 2 ≤ n then g n else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ hW0
        exact hsumm.sum_le_tsum (I.image idx) fun n _ => by split_ifs; exact hg n; exact le_rfl

private lemma bad_ss_tail_factor_le {K_cut S₁ S₂ : ℕ} (hK : 1 ≤ K_cut)
    (hS₁ : 2 ≤ S₁) (hS₂ : 2 ≤ S₂) (hnot : ¬ (S₁ < K_cut ∧ S₂ < K_cut)) :
    (1 : ℝ) ≤ (K_cut : ℝ)⁻¹ * (S₁ : ℝ) * (S₂ : ℝ) := by
  have hKpos : (0 : ℝ) < K_cut := by exact_mod_cast hK
  have hmul : K_cut ≤ S₁ * S₂ := by
    by_cases h1 : S₁ < K_cut
    · have h2 : K_cut ≤ S₂ := by omega
      calc K_cut ≤ S₂ := h2
        _ ≤ S₁ * S₂ := Nat.le_mul_of_pos_left S₂ (by omega)
    · have h1' : K_cut ≤ S₁ := by omega
      calc K_cut ≤ S₁ := h1'
        _ ≤ S₁ * S₂ := Nat.le_mul_of_pos_right S₁ (by omega)
  have hmulR : (K_cut : ℝ) ≤ (S₁ : ℝ) * (S₂ : ℝ) := by exact_mod_cast hmul
  rw [mul_assoc, ← div_eq_inv_mul, one_le_div hKpos]
  exact hmulR

end aux

/-! ## §2. `PotLe` and `UnifRem` for convergent series -/

section series

private lemma bad_ss_potLe_tsum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (c : ℕ → ℝ) (f : ℕ → V → ℝ) (M : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hf : ∀ n v, 0 ≤ f n v)
    (hpot : ∀ n, PotLe G d (f n) (M n)) (hsumm : Summable (fun n => c n * M n)) :
    (∀ v, Summable (fun n => c n * f n v)) ∧
      PotLe G d (fun v => ∑' n, c n * f n v) (∑' n, c n * M n) := by
  have hfv : ∀ n v, f n v ≤ M n := fun n v => by
    have h1 : 1 ≤ Walks.greenFn G d v v := Walks.one_le_greenFn_self G d v
    have h2 : Walks.greenFn G d v v * f n v ≤ ∑ y, Walks.greenFn G d v y * f n y :=
      single_le_sum (f := fun y => Walks.greenFn G d v y * f n y)
        (fun y _ => mul_nonneg (Walks.greenFn_nonneg G d v y) (hf n y)) (mem_univ v)
    calc f n v ≤ Walks.greenFn G d v v * f n v := le_mul_of_one_le_left (hf n v) h1
      _ ≤ ∑ y, Walks.greenFn G d v y * f n y := h2
      _ ≤ M n := hpot n v
  have hs : ∀ v, Summable (fun n => c n * f n v) := fun v =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (hf n v))
      (fun n => mul_le_mul_of_nonneg_left (hfv n v) (hc n)) hsumm
  refine ⟨hs, fun x => ?_⟩
  have hsum_y : ∀ y : V, Summable (fun n => Walks.greenFn G d x y * (c n * f n y)) := fun y =>
    (hs y).mul_left (Walks.greenFn G d x y)
  have heq : ∑ y, Walks.greenFn G d x y * (∑' n, c n * f n y) =
      ∑' n, c n * ∑ y, Walks.greenFn G d x y * f n y := by
    calc ∑ y, Walks.greenFn G d x y * (∑' n, c n * f n y)
        = ∑ y, ∑' n, Walks.greenFn G d x y * (c n * f n y) :=
          sum_congr rfl fun y _ => tsum_mul_left.symm
      _ = ∑' n, ∑ y, Walks.greenFn G d x y * (c n * f n y) :=
          (Summable.tsum_finsetSum fun y _ => hsum_y y).symm
      _ = ∑' n, c n * ∑ y, Walks.greenFn G d x y * f n y := by
          refine tsum_congr fun n => ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
  rw [heq]
  have hs_lhs : Summable (fun n => c n * ∑ y, Walks.greenFn G d x y * f n y) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hc n)
        (sum_nonneg fun y _ => mul_nonneg (Walks.greenFn_nonneg G d x y) (hf n y)))
      (fun n => mul_le_mul_of_nonneg_left (hpot n x) (hc n)) hsumm
  exact hs_lhs.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hpot n x) (hc n)) hsumm

private lemma bad_ss_remSum_one {d : ℕ} (live : LiveP d) (a : Fn d) (t : ℕ) (w : Word d t)
    (hw : live t w) : remSum live a 1 t w = a t w := by
  simp only [remSum, if_pos hw]
  unfold DeletionTree.avgL
  simp

private lemma bad_ss_remSum_tsum {d : ℕ} (live : LiveP d) (g : ℕ → Fn d) (M : ℕ → ℝ)
    (hg : ∀ n t w, 0 ≤ g n t w) (hM : ∀ n, UnifRem live (g n) (M n))
    (hpt : ∀ n t w, g n t w ≤ M n) (hsumm : Summable M) :
    ∀ (k t : ℕ) (w : Word d t),
      remSum live (fun t w => ∑' n, g n t w) k t w = ∑' n, remSum live (g n) k t w
  | 0, _, _ => by simp [remSum]
  | k + 1, t, w => by
    have hsg : ∀ (t' : ℕ) (w' : Word d t'), Summable (fun n => g n t' w') := fun t' w' =>
      Summable.of_nonneg_of_le (fun n => hg n t' w') (fun n => hpt n t' w') hsumm
    have hsr : ∀ (k' t' : ℕ) (w' : Word d t'), Summable (fun n => remSum live (g n) k' t' w') :=
      fun k' t' w' =>
        Summable.of_nonneg_of_le
          (fun n => s1_remSum_nonneg live (fun a b _ => hg n a b) k' t' w')
          (fun n => hM n k' t' w') hsumm
    by_cases hw : live t w
    · simp only [remSum, if_pos hw]
      have hih : (fun ℓ => remSum live (fun t w => ∑' n, g n t w) k (t + 1) (ext w ℓ)) =
          fun ℓ => ∑' n, remSum live (g n) k (t + 1) (ext w ℓ) := by
        funext ℓ; exact bad_ss_remSum_tsum live g M hg hM hpt hsumm k (t + 1) (ext w ℓ)
      rw [hih]
      have havg : DeletionTree.avgL (fun ℓ => ∑' n, remSum live (g n) k (t + 1) (ext w ℓ)) =
          ∑' n, DeletionTree.avgL (fun ℓ => remSum live (g n) k (t + 1) (ext w ℓ)) := by
        unfold DeletionTree.avgL
        rw [← Summable.tsum_finsetSum (fun ℓ _ => hsr k (t + 1) (ext w ℓ)), ← tsum_mul_left]
      have hsavg : Summable
          (fun n => DeletionTree.avgL (fun ℓ => remSum live (g n) k (t + 1) (ext w ℓ))) := by
        unfold DeletionTree.avgL
        exact (summable_sum fun ℓ _ => hsr k (t + 1) (ext w ℓ)).mul_left _
      rw [havg, ← (hsg t w).tsum_add hsavg]
    · simp only [remSum, if_neg hw, tsum_zero]

private lemma bad_ss_unifRem_tsum {d : ℕ} (live : LiveP d)
    (c : ℕ → ℝ) (f : ℕ → Fn d) (M : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hf : ∀ n t w, 0 ≤ f n t w)
    (hdead : ∀ n t w, ¬ live t w → f n t w = 0)
    (hunif : ∀ n, UnifRem live (f n) (M n))
    (hsumm : Summable (fun n => c n * M n)) :
    (∀ t w, Summable (fun n => c n * f n t w)) ∧
      UnifRem live (fun t w => ∑' n, c n * f n t w) (∑' n, c n * M n) := by
  have hM0 : ∀ n, 0 ≤ M n := fun n => by
    have := hunif n 0 0 (fun i => (i.elim0))
    simpa [remSum] using this
  have hpt : ∀ n t w, f n t w ≤ M n := fun n t w => by
    by_cases hw : live t w
    · rw [← bad_ss_remSum_one live (f n) t w hw]; exact hunif n 1 t w
    · rw [hdead n t w hw]; exact hM0 n
  have hcf_unif : ∀ n, UnifRem live (fun t w => c n * f n t w) (c n * M n) := fun n k t w => by
    rw [s1_remSum_smul]
    exact mul_le_mul_of_nonneg_left (hunif n k t w) (hc n)
  have hcf_pt : ∀ n t w, c n * f n t w ≤ c n * M n := fun n t w =>
    mul_le_mul_of_nonneg_left (hpt n t w) (hc n)
  have hsg : ∀ t w, Summable (fun n => c n * f n t w) := fun t w =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (hf n t w))
      (fun n => hcf_pt n t w) hsumm
  refine ⟨hsg, fun k t w => ?_⟩
  rw [bad_ss_remSum_tsum live (fun n t w => c n * f n t w) (fun n => c n * M n)
    (fun n t w => mul_nonneg (hc n) (hf n t w)) hcf_unif hcf_pt hsumm k t w]
  have hs_lhs : Summable (fun n => remSum live (fun t w => c n * f n t w) k t w) :=
    Summable.of_nonneg_of_le
      (fun n => s1_remSum_nonneg live (fun a b _ => mul_nonneg (hc n) (hf n a b)) k t w)
      (fun n => hcf_unif n k t w) hsumm
  exact hs_lhs.tsum_le_tsum (fun n => hcf_unif n k t w) hsumm

end series

/-! ## §3. Exact arm-pair expansion of `sibMajS` and uniform upper bound -/

section expand

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

private lemma bad_ss_Pi_eq_sel (r : List (Finset V)) :
    rdn_ss_Pi G T b α δ d j r =
      ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length,
        ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ.length • rdChainK G d (rdnLCh G T b δ j r σ) := by
  unfold rdn_ss_Pi
  rw [rdB_eq_prod]
  have hfac : ∀ i ∈ List.range r.length,
      (1 : Matrix V V ℝ) + (rdM G T b δ j).ε •
        (rdn_ss_CB d • rdn_ss_Pt G T b α δ d j (r.drop (r.length - i))) =
      1 + ∑ l ∈ rdnLF δ j α i,
        ((rdM G T b δ j).ε * rdn_ss_CB d) • rdIntRowT G d (rdnLKap G T b δ j r i) l := by
    intro i hi
    have hi' : i < r.length := List.mem_range.mp hi
    have hlen : (r.drop (r.length - i)).length = i := by rw [List.length_drop]; omega
    unfold rdn_ss_Pt
    rw [hlen, smul_smul, Finset.smul_sum]
    rfl
  rw [List.map_congr_left hfac, rdn_lls_expand]
  refine sum_congr rfl fun σ _ => ?_
  rw [rdn_lls_prod_smul]
  unfold rdChainK rdnLCh
  rw [List.map_map]
  rfl

private lemma bad_ss_sibQ_eq_sel (r : List (Finset V)) (v z : V) :
    sibQ G T b α δ d j r v z =
      rdn_ss_CR d * ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length,
        ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ.length *
          ∑ m ∈ range (cutL α δ (j + 1) r.length + 1),
            rdChainK G d (armChain G T b δ j σ r m) v z := by
  unfold sibQ
  rw [bad_ss_Pi_eq_sel r, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  unfold rdn_ss_Pt
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  unfold armChain
  rw [rdn_lls_chainK_append_single]

private lemma bad_ss_sibQ_nonneg (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (r : List (Finset V))
    (u z : V) : 0 ≤ sibQ G T b α δ d j r u z := by
  unfold sibQ
  rw [Matrix.mul_apply]
  refine sum_nonneg fun w _ => mul_nonneg (rdn_ss_Pi_nonneg hb hδ r u w) ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (le_trans zero_le_one (rdn_ss_one_le_CR d)) (rdn_ss_Pt_nonneg hb r w z)

private lemma bad_ss_sibMajS_rec_eq (r : List (Finset V)) {k : ℕ} (hr : r.length = k) (v x : V) :
    rdn_ss_Lam d * ∑ z, sibQ G T b α δ d j r v z * sibQ G T b α δ d j r x z =
      rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
        ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ₁.length *
          ((rdM G T b δ j).ε * rdn_ss_CB d) ^ σ₂.length *
          ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
            ∑ z, rdChainK G d (armChain G T b δ j σ₁ r m₁) v z *
                 rdChainK G d (armChain G T b δ j σ₂ r m₂) x z := by
  set S := rdnLSel (rdnLF δ j α) k
  set R := range (cutL α δ (j + 1) k + 1)
  set c := (rdM G T b δ j).ε * rdn_ss_CB d
  have hQ : ∀ u z, sibQ G T b α δ d j r u z =
      rdn_ss_CR d * ∑ σ ∈ S, ∑ m ∈ R, c ^ σ.length *
        rdChainK G d (armChain G T b δ j σ r m) u z := fun u z => by
    rw [bad_ss_sibQ_eq_sel r u z, hr]
    congr 1
    refine sum_congr rfl fun σ _ => mul_sum _ _ _
  simp_rw [hQ]
  rw [rdn_lls_rearr]
  rw [← mul_assoc]
  congr 1
  refine sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ₂ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m₁ _ => ?_
  rw [mul_sum]

private lemma bad_ss_armPaths_eq_nil_of_card_lt :
    ∀ (L : List (DescCfg V × ℕ)), (∃ q ∈ L, Fintype.card V < q.2) →
      ∀ x z : V, armPaths L x z = []
  | [], ⟨_, hq, _⟩, _, _ => by simp at hq
  | q' :: L, ⟨q, hq, hlt⟩, x, z => by
    simp only [armPaths]
    split_ifs with hx
    · rw [List.flatMap_eq_nil_iff]
      intro y _
      rw [List.flatMap_eq_nil_iff]
      intro Γ hΓ
      rcases List.mem_cons.1 hq with rfl | hqL
      · exfalso
        rw [List.mem_filter] at hΓ
        have hlen := rdn_lls_opaths_len q.1.ord q.1.T x y Γ hΓ.1
        have heq : Γ.length = q.2 := by simpa using hΓ.2
        omega
      · rw [bad_ss_armPaths_eq_nil_of_card_lt L ⟨q, hqL, hlt⟩ y z]
        simp
    · rfl

private lemma bad_ss_armChainK_eq_zero_of_card_lt (σ : List (ℕ × ℕ)) (r : List (Finset V))
    {m : ℕ} (hm : Fintype.card V < m) (i z : V) :
    rdChainK G d (armChain G T b δ j σ r m) i z = 0 := by
  rw [sib_chainK_eq]
  have hnil : armPaths (armChain G T b δ j σ r m) i z = [] :=
    bad_ss_armPaths_eq_nil_of_card_lt _
      ⟨(rdKappa G T b δ j (rdOrd G) r, m), by simp [armChain], hm⟩ i z
  rw [hnil]; simp

private lemma bad_ss_armGoodOne_eq_zero_of_card_lt (C₁ D D' : ℕ) (keep : V → Prop)
    (σ : List (ℕ × ℕ)) (r : List (Finset V)) {m : ℕ} (hm : Fintype.card V < m) (i z : V) :
    armGoodOne G T b δ d j C₁ D D' keep σ m r i z = 0 := by
  unfold armGoodOne armSumK
  have hnil : armPaths (armChain G T b δ j σ r m) i z = [] :=
    bad_ss_armPaths_eq_nil_of_card_lt _
      ⟨(rdKappa G T b δ j (rdOrd G) r, m), by simp [armChain], hm⟩ i z
  rw [hnil]; simp

private lemma bad_ss_sum_range_cut_dyadic (C : ℕ) (hC : 1 ≤ C) (f : ℕ → ℝ)
    (hf0 : ∀ m, Fintype.card V < m → f m = 0) :
    ∑ m ∈ range (C + 1), f m =
      ∑ bv ∈ range (Fintype.card V + 1),
        if 2 ^ bv ≤ C then
          ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ bv ∧ m ≤ C), f m
        else 0 := by
  have hcut_eq : ∑ m ∈ range (C + 1), f m =
      ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => m ≤ C), f m := by
    have h1 : ∑ m ∈ range (C + 1), f m =
        ∑ m ∈ (range (C + 1)).filter (fun m => m ≤ Fintype.card V), f m := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun m hm hnot => ?_
      have hgt : Fintype.card V < m := by
        simp only [mem_filter, hm, true_and] at hnot; omega
      exact hf0 m hgt
    rw [h1]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m; simp only [mem_filter, mem_range]; omega
  rw [hcut_eq]
  have hmaps : ∀ m ∈ (range (Fintype.card V + 1)).filter (fun m => m ≤ C),
      Nat.log 2 m ∈ range (Fintype.card V + 1) := by
    intro m hm
    have hm' := mem_range.1 (mem_filter.1 hm).1
    rw [mem_range]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have h1 := Nat.lt_two_pow_self (n := Nat.log 2 m)
      have h2 := Nat.pow_log_le_self 2 hm0.ne'
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine sum_congr rfl fun bv _ => ?_
  have hfilt : ((range (Fintype.card V + 1)).filter (fun m => m ≤ C)).filter
      (fun m => Nat.log 2 m = bv) =
      (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ bv ∧ m ≤ C) := by
    ext m
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hlog⟩
      exact ⟨hm1, by unfold dyScale; rw [hlog], hm2⟩
    · rintro ⟨hm1, hdy, hm2⟩
      exact ⟨⟨hm1, hm2⟩, Nat.pow_right_injective (by norm_num) hdy⟩
  rw [hfilt]
  by_cases hle : 2 ^ bv ≤ C
  · rw [if_pos hle]
  · rw [if_neg hle, bad_ss_blk_empty_of_gt hC hle, sum_empty]

private lemma bad_ss_armGood_add_bad_true (C₁ D D' : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ)
    (r : List (Finset V)) (i z : V) :
    armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z +
      armBadOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z =
      rdChainK G d (armChain G T b δ j σ r m) i z := by
  rw [armGood_add_bad]
  unfold armSumK
  rw [sib_chainK_eq]
  congr 2
  exact List.filter_eq_self.2 (fun _ _ => by simp)

private lemma bad_ss_armChain_b_nonneg (hb : ∀ v, 0 ≤ b v) (σ : List (ℕ × ℕ))
    (r : List (Finset V)) (m : ℕ) :
    ∀ q ∈ armChain G T b δ j σ r m, ∀ v, 0 ≤ q.1.b v := by
  intro q hq v
  unfold armChain at hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · unfold rdnLCh at hq
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
    exact hb v
  · exact hb v

private lemma bad_ss_armGoodOne_nonneg (hb : ∀ v, 0 ≤ b v) (C₁ D D' : ℕ)
    (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) (i z : V) :
    0 ≤ armGoodOne G T b δ d j C₁ D D' keep σ m r i z := by
  unfold armGoodOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d _ (bad_ss_armChain_b_nonneg hb σ r m) ps

private lemma bad_ss_armBadOne_nonneg (hb : ∀ v, 0 ≤ b v) (C₁ D D' : ℕ)
    (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) (i z : V) :
    0 ≤ armBadOne G T b δ d j C₁ D D' keep σ m r i z := by
  unfold armBadOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d _ (bad_ss_armChain_b_nonneg hb σ r m) ps

private lemma bad_ss_armChainK_nonneg (hb : ∀ v, 0 ≤ b v) (σ : List (ℕ × ℕ))
    (r : List (Finset V)) (m : ℕ) (i z : V) :
    0 ≤ rdChainK G d (armChain G T b δ j σ r m) i z :=
  rdn_term_chainK_nonneg G d _ (bad_ss_armChain_b_nonneg hb σ r m) i z

private lemma bad_ss_armChain_ok (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ∀ q ∈ armChain G T b δ j σ r m, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord := by
  intro q hq
  unfold armChain at hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · unfold rdnLCh at hq
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
    exact ⟨fun _ hy => (SCClock.ClockData.mem_avail.1 hy).1, rdOrd_isSlotOrder G⟩
  · exact ⟨fun _ hy => (SCClock.ClockData.mem_avail.1 hy).1, rdOrd_isSlotOrder G⟩

private lemma bad_ss_armChain_sum_snd (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ((armChain G T b δ j σ r m).map Prod.snd).sum = (σ.map Prod.snd).sum + m := by
  unfold armChain rdnLCh
  rw [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
  rfl

private lemma bad_ss_prefix_bad_le {D₁ M k : ℕ} {C_bad : ℝ} (hCb : 0 ≤ C_bad)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hαD : α * (((D₁ + M : ℕ) : ℝ) + 1) ≤ 1 / 2) (hk : k ≤ j + 1) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * armFac C_bad D₁ σ * badSS_P σ ^ M ≤
      C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (rdn_ss_CB d * C_bad)) := by
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hterm : ∀ σ ∈ rdnLSel (rdnLF δ j α) k,
      (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * armFac C_bad D₁ σ * badSS_P σ ^ M ≤
      C_bad * (σ.map (fun q => epsJ δ (j + 1) *
        ((rdn_ss_CB d * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := by
    intro σ _
    unfold armFac badSS_P
    rw [pow_succ', ← rdn_term_prod_map_pow]
    have hmul : (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
        (C_bad * C_bad ^ σ.length * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod) *
        (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod =
        C_bad * (σ.map (fun q => epsJ δ (j + 1) *
          ((rdn_ss_CB d * C_bad) * (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)))).prod := by
      have heq : (σ.map (fun q => epsJ δ (j + 1) *
            ((rdn_ss_CB d * C_bad) * (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)))).prod =
          (epsJ δ (j + 1) * (rdn_ss_CB d * C_bad)) ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod) := by
        have hstep : (σ.map (fun q => (epsJ δ (j + 1) * (rdn_ss_CB d * C_bad)) *
              (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M))).prod =
            (σ.map (fun _ => epsJ δ (j + 1) * (rdn_ss_CB d * C_bad))).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)).prod :=
          List.prod_map_mul
        have hstep2 : (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)).prod =
            (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod :=
          List.prod_map_mul
        rw [← rdn_term_prod_map_const, ← hstep2, ← hstep]
        congr 1; refine List.map_congr_left fun q _ => by ring
      rw [heq, mul_pow, mul_pow, mul_pow]
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ hCb
    refine rdn_lls_prod_mono _ _ (fun q => by positivity) (fun q => ?_) σ
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCB0 hCb)) hε0
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) D₁) (by positivity)
  calc _ ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
          C_bad * (σ.map (fun q => epsJ δ (j + 1) *
            ((rdn_ss_CB d * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := sum_le_sum hterm
    _ = C_bad * ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
          (σ.map (fun q => epsJ δ (j + 1) *
            ((rdn_ss_CB d * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := (mul_sum _ _ _).symm
    _ ≤ C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (rdn_ss_CB d * C_bad)) :=
        mul_le_mul_of_nonneg_left
          (rdn_lls_prefix_le hα hδ0 hδ1 hαD (mul_nonneg hCB0 hCb) j k hk) hCb

private lemma bad_ss_prefix_max_le {k : ℕ} {C_max : ℝ} (hCm : 0 ≤ C_max)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα1 : α * (((1 : ℕ) : ℝ) + 1) ≤ 1 / 2) (hk : k ≤ j + 1) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * C_max ^ (σ.length + 1) * badSS_P σ ≤
      C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max)) := by
  have h := bad_ss_prefix_bad_le (α := α) (δ := δ) (d := d) (j := j) (D₁ := 0) (M := 1) (k := k)
    hCm hα hδ0 hδ1 (by simpa using hα1) hk
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun σ _ => ?_
  unfold armFac
  simp

/-- Uniform bound on `sibMajS` (independent of `V, G, T, b, j, i, i'`) via fixed-length row sums. -/
private lemma bad_ss_sibMajS_le_KS (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hα : 0 < α) (hα14 : α ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (i i' : V) :
    sibMajS G T b α δ d j i i' ≤
      rdn_ss_Lam d *
        (rdn_ss_CR d * Real.sqrt (2 * CI) *
          Real.exp (2 * 3 ^ 1 * (rdn_ss_CB d * Real.sqrt (2 * CI)))) ^ 2 * 8 := by
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  have hCR0 : 0 ≤ rdn_ss_CR d := le_trans zero_le_one (rdn_ss_one_le_CR d)
  have hLam0 : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
  set R0 : ℝ := Real.sqrt (2 * CI)
  have hR0 : 0 ≤ R0 := Real.sqrt_nonneg _
  set Epi : ℝ := Real.exp (2 * 3 ^ 1 * (rdn_ss_CB d * R0))
  have hEpi0 : 0 ≤ Epi := (Real.exp_pos _).le
  have hQrow : ∀ (k : ℕ), k ≤ j + 1 → ∀ r ∈ (rdM G T b δ j).recs k, ∀ u : V,
      ∑ z, sibQ G T b α δ d j r u z ≤
        rdn_ss_CR d * R0 * Epi * ((cutL α δ (j + 1) k : ℝ) + 1) := by
    intro k hk r hr u
    have hrlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hgood := rdn_lls_ch_good (G := G) (T := T) (b := b) (j := j) hb hδ0.le r
    have hκ := rdn_lls_kappa_good (G := G) (T := T) (j := j) hb hδ0.le r
    have hsum_eq : ∑ z, sibQ G T b α δ d j r u z =
        rdn_ss_CR d * ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
          (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
            ∑ m ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z := by
      simp_rw [bad_ss_sibQ_eq_sel r u, hrlen]
      rw [← mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hsum_eq]
    have hchain_row : ∀ σ m, ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z ≤
        R0 ^ (σ.length + 1) := by
      intro σ m
      have hok : ∀ q ∈ armChain G T b δ j σ r m, RdnLGood G d q.1 := by
        intro q hq
        unfold armChain at hq
        rw [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hgood σ q hq
        · exact hκ
      have h := rdn_lls_chain_rowsum hR0 (armChain G T b δ j σ r m) hok
        (fun q hq y => rdn_lls_piece_rowsum hd1 hdeg hcI hCI hI (hok q hq) q.2 y) u
      have hlen : (armChain G T b δ j σ r m).length = σ.length + 1 := by
        simp [armChain, rdnLCh]
      rwa [hlen] at h
    have hinner : ∀ σ ∈ rdnLSel (rdnLF δ j α) k,
        (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
          ∑ m ∈ range (cutL α δ (j + 1) k + 1),
            ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z ≤
        R0 * ((cutL α δ (j + 1) k : ℝ) + 1) *
          (σ.map (fun q => epsJ δ (j + 1) * ((rdn_ss_CB d * R0) * ((q.2 : ℝ) + 2) ^ 0))).prod := by
      intro σ _
      have hm_le : ∑ m ∈ range (cutL α δ (j + 1) k + 1),
            ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z ≤
          ((cutL α δ (j + 1) k : ℝ) + 1) * R0 ^ (σ.length + 1) := by
        calc _ ≤ ∑ m ∈ range (cutL α δ (j + 1) k + 1), R0 ^ (σ.length + 1) :=
              sum_le_sum fun m _ => hchain_row σ m
          _ = ((cutL α δ (j + 1) k : ℝ) + 1) * R0 ^ (σ.length + 1) := by
              rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      have hprod_eq : (σ.map (fun q => epsJ δ (j + 1) *
            ((rdn_ss_CB d * R0) * ((q.2 : ℝ) + 2) ^ 0))).prod =
          (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * R0 ^ σ.length := by
        simp only [pow_zero, mul_one, rdn_term_prod_map_const, mul_pow, mul_assoc]
      calc (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
            ∑ m ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z
          ≤ (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
              (((cutL α δ (j + 1) k : ℝ) + 1) * R0 ^ (σ.length + 1)) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = R0 * ((cutL α δ (j + 1) k : ℝ) + 1) *
              ((epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length * R0 ^ σ.length) := by
            rw [pow_succ]; ring
        _ = _ := by rw [hprod_eq]
    have hpre := rdn_lls_prefix_le hα hδ0 hδ1 (D := 0) (by simp; linarith)
      (mul_nonneg hCB0 hR0) j k hk
    calc rdn_ss_CR d * ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
          (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ.length *
            ∑ m ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, rdChainK G d (armChain G T b δ j σ r m) u z
        ≤ rdn_ss_CR d * ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
            R0 * ((cutL α δ (j + 1) k : ℝ) + 1) *
              (σ.map (fun q => epsJ δ (j + 1) *
                ((rdn_ss_CB d * R0) * ((q.2 : ℝ) + 2) ^ 0))).prod :=
          mul_le_mul_of_nonneg_left (sum_le_sum hinner) hCR0
      _ = rdn_ss_CR d * (R0 * ((cutL α δ (j + 1) k : ℝ) + 1) *
            ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
              (σ.map (fun q => epsJ δ (j + 1) *
                ((rdn_ss_CB d * R0) * ((q.2 : ℝ) + 2) ^ 0))).prod) := by rw [← mul_sum]
      _ ≤ rdn_ss_CR d * (R0 * ((cutL α δ (j + 1) k : ℝ) + 1) * Epi) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpre (by positivity)) hCR0
      _ = rdn_ss_CR d * R0 * Epi * ((cutL α δ (j + 1) k : ℝ) + 1) := by ring
  have hrec : ∀ k ∈ range (j + 1), ∀ r ∈ (rdM G T b δ j).recs k,
      rdn_ss_Lam d * ∑ z, sibQ G T b α δ d j r i z * sibQ G T b α δ d j r i' z ≤
        rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 *
          (4 * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(2 * α))) := by
    intro k hk r hr
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h1 := hQrow k (by omega) r hr i
    have h2 := hQrow k (by omega) r hr i'
    have hpair : ∑ z, sibQ G T b α δ d j r i z * sibQ G T b α δ d j r i' z ≤
        (∑ z, sibQ G T b α δ d j r i z) * (∑ z, sibQ G T b α δ d j r i' z) := by
      refine sib_sum_le_rowsum_max univ (fun z _ => bad_ss_sibQ_nonneg hb0 hδ0.le r i z) ?_
      intro z _
      exact single_le_sum (fun z' _ => bad_ss_sibQ_nonneg hb0 hδ0.le r i' z') (mem_univ z)
    have hcut := rdn_ss_cut_le hα.le hδ0 hδ1 hkj
    set u : ℝ := ((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))
    have hu0 : 0 < u := by positivity
    have hcut_sq : ((cutL α δ (j + 1) k : ℝ) + 1) ^ 2 ≤ 4 * u ^ (-(2 * α)) := by
      have hsq : ((cutL α δ (j + 1) k : ℝ) + 1) ^ 2 ≤ (2 * u ^ (-α)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcut 2
      have he : (2 * u ^ (-α)) ^ 2 = 4 * u ^ (-(2 * α)) := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ (-α)), ← Real.rpow_mul hu0.le]
        norm_num; congr 2; ring
      rwa [he] at hsq
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hLam0
    calc ∑ z, sibQ G T b α δ d j r i z * sibQ G T b α δ d j r i' z
        ≤ (∑ z, sibQ G T b α δ d j r i z) * (∑ z, sibQ G T b α δ d j r i' z) := hpair
      _ ≤ (rdn_ss_CR d * R0 * Epi * ((cutL α δ (j + 1) k : ℝ) + 1)) *
            (rdn_ss_CR d * R0 * Epi * ((cutL α δ (j + 1) k : ℝ) + 1)) :=
          mul_le_mul h1 h2 (sum_nonneg fun z _ => bad_ss_sibQ_nonneg hb0 hδ0.le r i' z)
            (by positivity)
      _ = (rdn_ss_CR d * R0 * Epi) ^ 2 * ((cutL α δ (j + 1) k : ℝ) + 1) ^ 2 := by ring
      _ ≤ (rdn_ss_CR d * R0 * Epi) ^ 2 * (4 * u ^ (-(2 * α))) :=
          mul_le_mul_of_nonneg_left hcut_sq (sq_nonneg _)
  have htsum := rdn_ss_time_sum (β := 2 * α) (by linarith) (by linarith) hδ0 hδ1 j
  have h2α : 1 / (1 - 2 * α) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold sibMajS
  calc ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε *
          (rdn_ss_Lam d * ∑ z, sibQ G T b α δ d j r i z * sibQ G T b α δ d j r i' z))
      ≤ ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          (epsJ δ (j + 1) * (rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 *
            (4 * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(2 * α))))) :=
        sum_le_sum fun k hk => sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hrec k hk r hr) hε0)
            (SCClock.ClockData.recordProb_nonneg hM r)
    _ = ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 *
          (4 * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(2 * α)))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]
    _ = rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 * 4 *
          ∑ k ∈ range (j + 1), epsJ δ (j + 1) *
            (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(2 * α)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by ring
    _ ≤ rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 * 4 * 2 :=
        mul_le_mul_of_nonneg_left (htsum.trans h2α) (by positivity)
    _ = rdn_ss_Lam d * (rdn_ss_CR d * R0 * Epi) ^ 2 * 8 := by ring

end expand

/-! ## §4. Tail bound for one bad–full arm pair and unified instance bound -/

section instance_bound

open Classical in
/-- Asymmetric tail bound: arm 1 (from `u₁`) bad, arm 2 (from `u₂`) full, with `¬ InBnd`. -/
private lemma bad_ss_qtail_one {d : ℕ} (hd : 2 ≤ d)
    {c_bad C_bad c_max C_max : ℝ} {D₁ C₁ D D' D₂ D₄ K_cut : ℕ}
    (hc_bad : 0 < c_bad) (hC_bad : 0 ≤ C_bad) (hc_max : 0 < c_max) (hC_max : 0 ≤ C_max)
    (hK_cut : 1 ≤ K_cut)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hαD : α * (((D₁ + (D₂ + D₄ + 3) : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hαN : α ≤ 1 / (((D₂ + D₄ + 3) + 4 : ℕ) : ℝ))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ lamc d)
    (u₁ u₂ : V) (j : ℕ)
    (hbad : ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armBadOne G T b δ d j C₁ D D' (keep m) σ m r u₁ z ≤
          armFac C_bad D₁ σ * Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' u₁ (armSz σ s))
    (hmax : ∀ (k : ℕ), k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (z : V),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) u₂ w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          C_max ^ (σ.length + 1) *
            Real.exp (-(c_max * SCClock.gridT (epsJ δ (j + 1)) k * s)) * s)
    (hsumm : Summable (fun n : ℕ =>
      if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' u₁ n else 0)) :
    ∑ k ∈ range (j + 1),
      epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
                ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) then
              (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ₁.length *
              (epsJ δ (j + 1) * rdn_ss_CB d) ^ σ₂.length *
              ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
                ∑ m₁ ∈ (range (Fintype.card V + 1)).filter
                    (fun m => dyScale m = 2 ^ b₁ ∧ m ≤ cutL α δ (j + 1) k),
                  ∑ m₂ ∈ (range (Fintype.card V + 1)).filter
                      (fun m => dyScale m = 2 ^ b₂ ∧ m ≤ cutL α δ (j + 1) k),
                    ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                         rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z
            else 0) ≤
      (K_cut : ℝ)⁻¹ *
        (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ ((D₂ + D₄ + 3) + 1) *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) * (rdn_ss_CB d * C_bad))) *
          (C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))) * 4) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' u₁ n else 0) := by
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  have hCR0 : 0 ≤ rdn_ss_CR d := le_trans zero_le_one (rdn_ss_one_le_CR d)
  have hLam0 : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
  set M := D₂ + D₄ + 3
  set ω : ℝ := epsJ δ (j + 1) * rdn_ss_CB d
  have hω0 : 0 ≤ ω := mul_nonneg hε0 hCB0
  set KbadP : ℝ := C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (rdn_ss_CB d * C_bad))
  set KmaxP : ℝ := C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))
  have hKbadP0 : 0 ≤ KbadP := by positivity
  have hKmaxP0 : 0 ≤ KmaxP := by positivity
  have hα1 : α * (((1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hle : (((1 : ℕ) : ℝ) + 1) ≤ (((D₁ + M : ℕ) : ℝ) + 1) := by
      have : 1 ≤ D₁ + M := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    exact (mul_le_mul_of_nonneg_left hle hα.le).trans hαD
  let blk : ℕ → ℕ → Finset ℕ := fun k bv =>
    (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ bv ∧ m ≤ cutL α δ (j + 1) k)
  let I : Finset (Σ k : ℕ, (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) :=
    (range (j + 1)).sigma fun k =>
      (range (Fintype.card V + 1) ×ˢ range (Fintype.card V + 1)) ×ˢ
        (rdnLSel (rdnLF δ j α) k ×ˢ rdnLSel (rdnLF δ j α) k)
  let f : (Σ _ : ℕ, (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) → ℝ := fun x =>
    if 2 ^ x.2.1.1 ≤ cutL α δ (j + 1) x.1 ∧ 2 ^ x.2.1.2 ≤ cutL α δ (j + 1) x.1 then
      (K_cut : ℝ)⁻¹ * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1)) *
        (epsJ δ (j + 1) * ((2 : ℝ) ^ max x.2.1.1 x.2.1.2) ^ (M + 2)) *
        (ω ^ x.2.2.1.length * armFac C_bad D₁ x.2.2.1 * badSS_P x.2.2.1 ^ M) *
        (ω ^ x.2.2.2.length * C_max ^ (x.2.2.2.length + 1) * badSS_P x.2.2.2)
    else 0
  let g : ℕ → ℝ := fun n => ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' u₁ n
  have hf0 : ∀ x ∈ I, 0 ≤ f x := by
    intro x _
    simp only [f]
    split_ifs
    · have hfac0 : 0 ≤ armFac C_bad D₁ x.2.2.1 := by
        unfold armFac
        exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
      have hP1 : 0 ≤ badSS_P x.2.2.1 := le_trans zero_le_one (bad_ss_P_ge_one _)
      have hP2 : 0 ≤ badSS_P x.2.2.2 := le_trans zero_le_one (bad_ss_P_ge_one _)
      positivity
    · exact le_rfl
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (by positivity) (bad_ss_armCost_nonneg G T hd1 hdeg C₁ D D' u₁ n)
  -- Sum of `f` over `I`
  have hf_sum : ∑ x ∈ I, f x ≤
      (K_cut : ℝ)⁻¹ * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1) * KbadP * KmaxP * 4) := by
    have hI_eq : ∑ x ∈ I, f x =
        (K_cut : ℝ)⁻¹ * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1)) *
          ∑ k ∈ range (j + 1),
            (∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
              if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
              else 0) *
            (∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
              ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) *
            (∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂) := by
      simp only [I, Finset.sum_sigma, Finset.sum_product, f]
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      set C0 : ℝ := (K_cut : ℝ)⁻¹ * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1))
      set B : ℕ → ℕ → ℝ := fun b₁ b₂ =>
        if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
          epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
        else 0
      set A1 : ℝ := ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
        ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M
      set A2 : ℝ := ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂
      have hinner : ∀ b₁ b₂,
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
              C0 * (epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)) *
                (ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) *
                (ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂)
            else 0) = C0 * (B b₁ b₂ * A1 * A2) := by
        intro b₁ b₂
        by_cases hc : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k
        · simp only [B, if_pos hc]
          have h2 : ∀ σ₁, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              C0 * (epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)) *
                (ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) *
                (ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂) =
              (C0 * (epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)) * A2) *
                (ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) := fun σ₁ => by
            rw [← mul_sum]; ring
          simp_rw [h2, ← mul_sum]; ring
        · simp [B, hc]
      simp_rw [hinner, ← mul_sum, ← sum_mul]
      rfl
    rw [hI_eq]
    have hstep1 : ∑ k ∈ range (j + 1),
        (∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
            epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
          else 0) *
        (∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
          ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) *
        (∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂) ≤
        (KbadP * KmaxP) *
          ∑ k ∈ range (j + 1), ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
            if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
              epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
            else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk1 : k ≤ j + 1 := Nat.le_of_lt (mem_range.1 hk)
      have hb_nn : 0 ≤ ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
            epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
          else 0 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hs1_nn : 0 ≤ ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
          ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M :=
        sum_nonneg fun σ₁ _ => by
          unfold armFac
          have := le_trans zero_le_one (bad_ss_P_ge_one σ₁)
          exact mul_nonneg (mul_nonneg (pow_nonneg hω0 _)
            (mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)))
            (pow_nonneg this _)
      have hs2_nn : 0 ≤ ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂ :=
        sum_nonneg fun σ₂ _ =>
          mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hC_max _))
            (le_trans zero_le_one (bad_ss_P_ge_one σ₂))
      have hp1 := bad_ss_prefix_bad_le (α := α) (δ := δ) (d := d) (j := j) (D₁ := D₁) (M := M)
        (k := k) hC_bad hα hδ0 hδ1 hαD hk1
      have hp2 := bad_ss_prefix_max_le (α := α) (δ := δ) (d := d) (j := j) (k := k)
        hC_max hα hδ0 hδ1 hα1 hk1
      have hmul := mul_le_mul hp1 hp2 hs2_nn hKbadP0
      calc _ = (∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
                ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badSS_P σ₁ ^ M) *
              (∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
                ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badSS_P σ₂) *
              (∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
                if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                  epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
                else 0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmul hb_nn
    have hstep2 : ∑ k ∈ range (j + 1), ∑ b₁ ∈ range (Fintype.card V + 1),
          ∑ b₂ ∈ range (Fintype.card V + 1),
            (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
              epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
            else 0) ≤ 4 := by
      rw [Finset.sum_comm]
      have hcomm : ∑ b₁ ∈ range (Fintype.card V + 1), ∑ k ∈ range (j + 1),
            ∑ b₂ ∈ range (Fintype.card V + 1),
              (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                epsJ δ (j + 1) * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)
              else 0) =
          ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
            ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) *
              ∑ k ∈ (range (j + 1)).filter
                  (fun k => 2 ^ max b₁ b₂ ≤ cutL α δ (j + 1) k), epsJ δ (j + 1) := by
        refine sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_filter, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hiff : (2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k) ↔
            2 ^ max b₁ b₂ ≤ cutL α δ (j + 1) k := by
          rcases le_total b₁ b₂ with h | h
          · rw [max_eq_right h]
            exact ⟨fun h' => h'.2, fun h' =>
              ⟨(Nat.pow_le_pow_right (by norm_num) h).trans h', h'⟩⟩
          · rw [max_eq_left h]
            exact ⟨fun h' => h'.1, fun h' =>
              ⟨h', (Nat.pow_le_pow_right (by norm_num) h).trans h'⟩⟩
        by_cases hc : 2 ^ max b₁ b₂ ≤ cutL α δ (j + 1) k
        · rw [if_pos (hiff.2 hc), if_pos hc]; ring
        · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc, mul_zero]
      rw [hcomm]
      calc _ ≤ ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
              ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) * (((2 : ℝ) ^ max b₁ b₂) ^ (M + 4))⁻¹ :=
            sum_le_sum fun b₁ _ => sum_le_sum fun b₂ _ =>
              mul_le_mul_of_nonneg_left
                (bad_ss_time_cut_le (by omega) hα hαN hδ0 hδ1 j (max b₁ b₂)) (by positivity)
        _ ≤ 4 := bad_ss_dyadic_pair_sum (Fintype.card V + 1) M
    calc _ ≤ (K_cut : ℝ)⁻¹ * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1)) *
            ((KbadP * KmaxP) * 4) :=
          mul_le_mul_of_nonneg_left
            (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hKbadP0 hKmaxP0)))
            (by positivity)
      _ = _ := by ring
  -- Pointwise comparison on `I`
  have hpt : ∀ x ∈ I,
      epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        (if 2 ^ x.2.1.1 ≤ cutL α δ (j + 1) x.1 ∧ 2 ^ x.2.1.2 ≤ cutL α δ (j + 1) x.1 ∧
            ¬ (armSz x.2.2.1 (2 ^ x.2.1.1) < K_cut ∧ armSz x.2.2.2 (2 ^ x.2.1.2) < K_cut) then
          ω ^ x.2.2.1.length * ω ^ x.2.2.2.length *
          ∑ r ∈ (rdM G T b δ j).recs x.1, (rdM G T b δ j).recordProb r *
            ∑ m₁ ∈ blk x.1 x.2.1.1, ∑ m₂ ∈ blk x.1 x.2.1.2,
              ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) x.2.2.1 m₁ r u₁ z *
                   rdChainK G d (armChain G T b δ j x.2.2.2 r m₂) u₂ z
        else 0) ≤ f x * g (armSz x.2.2.1 (2 ^ x.2.1.1)) := by
    rintro ⟨k, ⟨b₁, b₂⟩, ⟨σ₁, σ₂⟩⟩ hx
    have hk : k ∈ range (j + 1) := (mem_sigma.1 hx).1
    have hk1 : k ≤ j + 1 := Nat.le_of_lt (mem_range.1 hk)
    have hσ₁ : σ₁ ∈ rdnLSel (rdnLF δ j α) k := (mem_product.1 (mem_product.1 (mem_sigma.1 hx).2).2).1
    by_cases hcond : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
        ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut)
    · rw [if_pos hcond]
      obtain ⟨hcb₁, hcb₂, hnot⟩ := hcond
      set S₁ := armSz σ₁ (2 ^ b₁)
      set S₂ := armSz σ₂ (2 ^ b₂)
      have hS₁2 : 2 ≤ S₁ := bad_ss_armSz_ge_two _ _
      have hS₂2 : 2 ≤ S₂ := bad_ss_armSz_ge_two _ _
      have hS₁pos : (0 : ℝ) < S₁ := by exact_mod_cast (by omega : 0 < S₁)
      -- Bound the `m₂` sum pointwise in `r, z` via `hmax`
      have hK2_max : ∀ r ∈ (rdM G T b δ j).recs k, ∀ z : V,
          ∑ m₂ ∈ blk k b₂, rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z ≤
            C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂ := by
        intro r hr z
        have hsub : blk k b₂ ⊆ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₂) :=
          fun m hm => mem_filter.2 ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2.1⟩
        have h1 : ∑ m₂ ∈ blk k b₂, rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z ≤
            ∑ m₂ ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₂),
              rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z :=
          sum_le_sum_of_subset_of_nonneg hsub
            (fun m _ _ => bad_ss_armChainK_nonneg hb0 _ _ _ _ _)
        have h2 := hmax k hk1 σ₂ (2 ^ b₂) r hr (fun _ _ => True) z
        simp only [if_true] at h2
        have hLHS : ∑ m₂ ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₂),
            ∑ w, rdChainK G d (rdnLCh G T b δ j r σ₂) u₂ w *
              rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m₂ w z =
            ∑ m₂ ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₂),
              rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z := by
          refine sum_congr rfl fun m₂ _ => ?_
          change (rdChainK G d (rdnLCh G T b δ j r σ₂) *
            rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m₂) u₂ z = _
          simp only [armChain, rdn_lls_chainK_append_single]
        rw [hLHS] at h2
        have ht0 : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := rd_gridT_nonneg hδ0.le j k
        have hexp1 : Real.exp (-(c_max * SCClock.gridT (epsJ δ (j + 1)) k *
            ((2 ^ b₂ : ℕ) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        calc _ ≤ _ := h1
          _ ≤ C_max ^ (σ₂.length + 1) *
                Real.exp (-(c_max * SCClock.gridT (epsJ δ (j + 1)) k * ((2 ^ b₂ : ℕ) : ℝ))) *
                ((2 ^ b₂ : ℕ) : ℝ) := h2
          _ ≤ C_max ^ (σ₂.length + 1) * 1 * (2 : ℝ) ^ b₂ := by
              have hcast : ((2 ^ b₂ : ℕ) : ℝ) = (2 : ℝ) ^ b₂ := by push_cast; rfl
              rw [hcast] at hexp1 ⊢
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp1 (pow_nonneg hC_max _)) (by positivity)
          _ = C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂ := by ring
      -- Bound the record expectation using `hK2_max` and `hbad`
      have hrec_le : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
              ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                   rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z ≤
          (C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂) *
            (armFac C_bad D₁ σ₁ * (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' u₁ S₁) := by
        have hstep1 : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
              ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                     rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z ≤
            (C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂) *
              ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
                ∑ z, ∑ m₁ ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₁),
                  armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z := by
          rw [mul_sum]
          refine sum_le_sum fun r hr => ?_
          rw [← mul_assoc, mul_comm (C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (SCClock.ClockData.recordProb_nonneg hM r)
          have hrearr : ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                     rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z =
              ∑ z, (∑ m₁ ∈ blk k b₁, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z) *
                (∑ m₂ ∈ blk k b₂, rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z) := by
            have h1 : ∀ m₁, ∑ m₂ ∈ blk k b₂,
                  ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                       rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z =
                ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                  ∑ m₂ ∈ blk k b₂, rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z := fun m₁ => by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun z _ => (mul_sum _ _ _).symm
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun z _ => (sum_mul _ _ _).symm
          rw [hrearr]
          have hmax_z := sib_sum_le_rowsum_max univ
            (f := fun z => ∑ m₁ ∈ blk k b₁,
              armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z)
            (fun z _ => sum_nonneg fun m₁ _ => bad_ss_armBadOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
            (fun z _ => hK2_max r hr z)
          have hsub1 : blk k b₁ ⊆
              (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₁) :=
            fun m hm => mem_filter.2 ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2.1⟩
          refine hmax_z.trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hsub1
            (fun m _ _ => bad_ss_armBadOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
        have hstep2 := hbad k hk1 σ₁ (bad_ss_rdnLSel_shapeOK _ _ hσ₁) (2 ^ b₁) (fun _ _ => True)
        have ht0 : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := rd_gridT_nonneg hδ0.le j k
        have hexp1 : Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) k *
            ((2 ^ b₁ : ℕ) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        have hfac0 : 0 ≤ armFac C_bad D₁ σ₁ := by
          unfold armFac
          exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
        have hcost0 : 0 ≤ armCost G T d C₁ D D' u₁ S₁ :=
          bad_ss_armCost_nonneg G T hd1 hdeg C₁ D D' u₁ S₁
        have hstep2' : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
              ∑ z, ∑ m₁ ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b₁),
                armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z ≤
            armFac C_bad D₁ σ₁ * (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' u₁ S₁ := by
          refine hstep2.trans ?_
          have h1 : armFac C_bad D₁ σ₁ *
              Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) k * ((2 ^ b₁ : ℕ) : ℝ))) ≤
              armFac C_bad D₁ σ₁ := by
            calc _ ≤ armFac C_bad D₁ σ₁ * 1 := mul_le_mul_of_nonneg_left hexp1 hfac0
              _ = armFac C_bad D₁ σ₁ := mul_one _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by positivity)) hcost0
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2' (by positivity))
      -- Bound `(2 ^ b₂) * S₁ ^ D₂` using `1 ≤ K_cut⁻¹ * S₁ * S₂`
      have htail1 := bad_ss_tail_factor_le hK_cut hS₁2 hS₂2 hnot
      have hS₁_pow : (2 : ℝ) ^ b₂ * (S₁ : ℝ) ^ D₂ ≤
          (K_cut : ℝ)⁻¹ * ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
            (4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2)) := by
        have hS₁_le := bad_ss_armSz_pow_le σ₁ b₁
        have hS₂_le := bad_ss_armSz_pow_le σ₂ b₂
        have hM_eq : (S₁ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ)) =
            ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ * ((S₁ : ℝ) ^ M * (S₂ : ℝ)) := by
          have hne0 : (S₁ : ℝ) ^ (D₄ + 2) ≠ 0 := pow_ne_zero _ hS₁pos.ne'
          have hpow : (S₁ : ℝ) ^ M = (S₁ : ℝ) ^ (D₄ + 2) * (S₁ : ℝ) ^ (D₂ + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, pow_succ (S₁ : ℝ) D₂]
          field_simp [hne0]
        have h2b1 : ((2 : ℝ) ^ b₁) ^ M ≤ ((2 : ℝ) ^ max b₁ b₂) ^ M :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (le_max_left b₁ b₂)) M
        have h2b2 : ((2 : ℝ) ^ b₂) ^ 2 ≤ ((2 : ℝ) ^ max b₁ b₂) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (le_max_right b₁ b₂)) 2
        have h2mul : ((2 : ℝ) ^ b₁) ^ M * ((2 : ℝ) ^ b₂) ^ 2 ≤ ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) := by
          rw [pow_add ((2 : ℝ) ^ max b₁ b₂) M 2]
          exact mul_le_mul h2b1 h2b2 (by positivity) (by positivity)
        have hSM : (2 : ℝ) ^ b₂ * ((S₁ : ℝ) ^ M * (S₂ : ℝ)) ≤
            4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) := by
          have h1 : (S₁ : ℝ) ^ M ≤ (4 * badSS_P σ₁ * (2 : ℝ) ^ b₁) ^ M :=
            pow_le_pow_left₀ hS₁pos.le hS₁_le M
          have hP10 : 0 ≤ badSS_P σ₁ := le_trans zero_le_one (bad_ss_P_ge_one σ₁)
          have hP20 : 0 ≤ badSS_P σ₂ := le_trans zero_le_one (bad_ss_P_ge_one σ₂)
          calc (2 : ℝ) ^ b₂ * ((S₁ : ℝ) ^ M * (S₂ : ℝ))
              ≤ (2 : ℝ) ^ b₂ * ((4 * badSS_P σ₁ * (2 : ℝ) ^ b₁) ^ M *
                  (4 * badSS_P σ₂ * (2 : ℝ) ^ b₂)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 hS₂_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
            _ = 4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ *
                  (((2 : ℝ) ^ b₁) ^ M * ((2 : ℝ) ^ b₂) ^ 2) := by
                rw [mul_pow, mul_pow, pow_succ]; ring
            _ ≤ 4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2) :=
                mul_le_mul_of_nonneg_left h2mul (by positivity)
        calc (2 : ℝ) ^ b₂ * (S₁ : ℝ) ^ D₂
            ≤ (2 : ℝ) ^ b₂ * (S₁ : ℝ) ^ D₂ * ((K_cut : ℝ)⁻¹ * (S₁ : ℝ) * (S₂ : ℝ)) :=
              le_mul_of_one_le_right (by positivity) htail1
          _ = (K_cut : ℝ)⁻¹ * ((2 : ℝ) ^ b₂ * ((S₁ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ)))) := by ring
          _ = (K_cut : ℝ)⁻¹ * (((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
                ((2 : ℝ) ^ b₂ * ((S₁ : ℝ) ^ M * (S₂ : ℝ)))) := by rw [hM_eq]; ring
          _ ≤ (K_cut : ℝ)⁻¹ * (((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSM (by positivity))
                (by positivity)
          _ = _ := by ring
      have hfac0 : 0 ≤ armFac C_bad D₁ σ₁ := by
        unfold armFac
        exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
      have hcost0 : 0 ≤ armCost G T d C₁ D D' u₁ S₁ :=
        bad_ss_armCost_nonneg G T hd1 hdeg C₁ D D' u₁ S₁
      have hpre0 : 0 ≤ epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
          (ω ^ σ₁.length * ω ^ σ₂.length) := by positivity
      calc epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
            (ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
                ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                  ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                       rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z)
          = (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
              (ω ^ σ₁.length * ω ^ σ₂.length)) *
            ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
              ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                     rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z := by ring
        _ ≤ (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
              (ω ^ σ₁.length * ω ^ σ₂.length)) *
            ((C_max ^ (σ₂.length + 1) * (2 : ℝ) ^ b₂) *
              (armFac C_bad D₁ σ₁ * (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' u₁ S₁)) :=
            mul_le_mul_of_nonneg_left hrec_le hpre0
        _ = (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
              (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₂.length + 1) *
              armFac C_bad D₁ σ₁ * armCost G T d C₁ D D' u₁ S₁) *
              ((2 : ℝ) ^ b₂ * (S₁ : ℝ) ^ D₂) := by ring
        _ ≤ (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
              (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₂.length + 1) *
              armFac C_bad D₁ σ₁ * armCost G T d C₁ D D' u₁ S₁) *
              ((K_cut : ℝ)⁻¹ * ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * badSS_P σ₁ ^ M * badSS_P σ₂ * ((2 : ℝ) ^ max b₁ b₂) ^ (M + 2))) :=
            mul_le_mul_of_nonneg_left hS₁_pow (by positivity)
        _ = f ⟨k, ((b₁, b₂), (σ₁, σ₂))⟩ * g S₁ := by
            have hcb : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k := ⟨hcb₁, hcb₂⟩
            simp only [f, g, if_pos hcb]; ring
    · rw [if_neg hcond, mul_zero]
      exact mul_nonneg (hf0 _ hx) (hg0 _)
  have hLHS_eq : ∑ k ∈ range (j + 1),
      epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
                ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) then
              ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
                ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                  ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r u₁ z *
                       rdChainK G d (armChain G T b δ j σ₂ r m₂) u₂ z
            else 0) =
      ∑ x ∈ I, epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        (if 2 ^ x.2.1.1 ≤ cutL α δ (j + 1) x.1 ∧ 2 ^ x.2.1.2 ≤ cutL α δ (j + 1) x.1 ∧
            ¬ (armSz x.2.2.1 (2 ^ x.2.1.1) < K_cut ∧ armSz x.2.2.2 (2 ^ x.2.1.2) < K_cut) then
          ω ^ x.2.2.1.length * ω ^ x.2.2.2.length *
          ∑ r ∈ (rdM G T b δ j).recs x.1, (rdM G T b δ j).recordProb r *
            ∑ m₁ ∈ blk x.1 x.2.1.1, ∑ m₂ ∈ blk x.1 x.2.1.2,
              ∑ z, armBadOne G T b δ d j C₁ D D' (fun _ => True) x.2.2.1 m₁ r u₁ z *
                   rdChainK G d (armChain G T b δ j x.2.2.2 r m₂) u₂ z
        else 0) := by
    simp only [I, Finset.sum_sigma, Finset.sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [mul_sum]
  rw [hLHS_eq]
  calc _ ≤ ∑ x ∈ I, f x * g (armSz x.2.2.1 (2 ^ x.2.1.1)) := sum_le_sum hpt
    _ ≤ _ := bad_ss_sum_mul_le_tsum I (fun x => armSz x.2.2.1 (2 ^ x.2.1.1)) f g
        hf0 hg0 hf_sum (fun x _ => bad_ss_armSz_ge_two _ _) hsumm

open Classical in
/-- Unified instance bound for `|sibMajS - sibMajSgg|` (both single-pivot and changing-exterior). -/
private lemma bad_ss_instance_bound {d : ℕ} (hd : 2 ≤ d)
    {c_bad C_bad c_max C_max cI CI c_cyc : ℝ}
    {D₁ C₁ D D' D₂ D₄ K_cut : ℕ}
    (hc_bad : 0 < c_bad) (hC_bad : 0 ≤ C_bad) (hc_max : 0 < c_max) (hC_max : 0 ≤ C_max)
    (hcI : 0 < cI) (hCI : 0 ≤ CI) (hc_cyc : 0 < c_cyc) (hK_cut : 1 ≤ K_cut)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hαD : α * (((D₁ + (D₂ + D₄ + 3) : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hαN : α ≤ 1 / (((D₂ + D₄ + 3) + 4 : ℕ) : ℝ))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (T : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ lamc d)
    (v i i' : V) (hne : i ≠ i') (hvi : G.Adj v i) (hvi' : G.Adj v i')
    (hT : T ⊆ univ.erase v)
    (hcyc : ∀ q K : ℝ, q ≤ K → (q ≠ 0 → ∃ p : (restr G T).Walk i i', p.length ≤ 2 * K_cut) →
      q ≤ max K 0 / c_cyc * cycleSum G d v)
    (j : ℕ)
    (hbad_i : ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤
          armFac C_bad D₁ σ * Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' i (armSz σ s))
    (hbad_i' : ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop),
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
              armBadOne G T b δ d j C₁ D D' (keep m) σ m r i' z ≤
          armFac C_bad D₁ σ * Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
            ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' i' (armSz σ s))
    (hmax : ∀ (k : ℕ), k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (u z : V),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) u w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          C_max ^ (σ.length + 1) *
            Real.exp (-(c_max * SCClock.gridT (epsJ δ (j + 1)) k * s)) * s)
    (hsumm_i : Summable (fun n : ℕ =>
      if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i n else 0))
    (hsumm_i' : Summable (fun n : ℕ =>
      if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n else 0)) :
    |sibMajS G T b α δ d j i i' - sibMajSgg G T b α δ d j C₁ D D' i i'| ≤
      max (rdn_ss_Lam d *
        (rdn_ss_CR d * Real.sqrt (2 * CI) *
          Real.exp (2 * 3 ^ 1 * (rdn_ss_CB d * Real.sqrt (2 * CI)))) ^ 2 * 8) 0 / c_cyc *
          cycleSum G d v +
      (K_cut : ℝ)⁻¹ *
        (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ ((D₂ + D₄ + 3) + 1) *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) * (rdn_ss_CB d * C_bad))) *
          (C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))) * 4) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i n else 0) +
      (K_cut : ℝ)⁻¹ *
        (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ ((D₂ + D₄ + 3) + 1) *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) * (rdn_ss_CB d * C_bad))) *
          (C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))) * 4) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n else 0) := by
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hCB0 : 0 ≤ rdn_ss_CB d := (rdn_ss_CB_pos d).le
  have hCR0 : 0 ≤ rdn_ss_CR d := le_trans zero_le_one (rdn_ss_one_le_CR d)
  have hLam0 : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
  have hP0 : ∀ r, 0 ≤ (rdM G T b δ j).recordProb r :=
    fun r => SCClock.ClockData.recordProb_nonneg hM r
  set M := D₂ + D₄ + 3
  set ω : ℝ := epsJ δ (j + 1) * rdn_ss_CB d
  have hω0 : 0 ≤ ω := mul_nonneg hε0 hCB0
  set KS : ℝ := rdn_ss_Lam d *
    (rdn_ss_CR d * Real.sqrt (2 * CI) *
      Real.exp (2 * 3 ^ 1 * (rdn_ss_CB d * Real.sqrt (2 * CI)))) ^ 2 * 8
  have hα14 : α ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ ((D₁ + M : ℕ) : ℝ) + 1 := by
      have : 3 ≤ D₁ + M := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have h8 : α * 4 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h4 hα.le).trans hαD
    linarith
  let K₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m₁ r z => rdChainK G d (armChain G T b δ j σ₁ r m₁) i z
  let K₂ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₂ m₂ r z => rdChainK G d (armChain G T b δ j σ₂ r m₂) i' z
  let G₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m₁ r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r i z
  let G₂ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₂ m₂ r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ m₂ r i' z
  let B₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m₁ r z => armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m₁ r i z
  let B₂ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₂ m₂ r z => armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₂ m₂ r i' z
  let blk : ℕ → ℕ → Finset ℕ := fun k bv =>
    (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ bv ∧ m ≤ cutL α δ (j + 1) k)
  let InBnd : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop :=
    fun b₁ b₂ σ₁ σ₂ => armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut
  let termDiff : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℝ := fun k b₁ b₂ σ₁ σ₂ =>
    if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
      ω ^ σ₁.length * ω ^ σ₂.length *
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
            ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
    else 0
  have hKG_nonneg : ∀ σ₁ σ₂ m₁ m₂ r z,
      0 ≤ K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z := by
    intro σ₁ σ₂ m₁ m₂ r z
    have e1 := bad_ss_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₁ m₁ r i z
    have e2 := bad_ss_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₂ m₂ r i' z
    have hg1 := bad_ss_armGoodOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m₁ r i z
    have hb1 := bad_ss_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m₁ r i z
    have hg2 := bad_ss_armGoodOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ m₂ r i' z
    have hb2 := bad_ss_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ m₂ r i' z
    change G₁ σ₁ m₁ r z + B₁ σ₁ m₁ r z = K₁ σ₁ m₁ r z at e1
    change G₂ σ₂ m₂ r z + B₂ σ₂ m₂ r z = K₂ σ₂ m₂ r z at e2
    rw [← e1, ← e2]
    nlinarith [mul_nonneg hg1 hb2, mul_nonneg hb1 hg2, mul_nonneg hb1 hb2]
  have hKG_le : ∀ σ₁ σ₂ m₁ m₂ r z,
      K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z ≤
        B₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z + K₁ σ₁ m₁ r z * B₂ σ₂ m₂ r z := by
    intro σ₁ σ₂ m₁ m₂ r z
    have e1 := bad_ss_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₁ m₁ r i z
    have e2 := bad_ss_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₂ m₂ r i' z
    have hb1 := bad_ss_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m₁ r i z
    have hb2 := bad_ss_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ m₂ r i' z
    change G₁ σ₁ m₁ r z + B₁ σ₁ m₁ r z = K₁ σ₁ m₁ r z at e1
    change G₂ σ₂ m₂ r z + B₂ σ₂ m₂ r z = K₂ σ₂ m₂ r z at e2
    rw [← e1, ← e2]
    nlinarith [mul_nonneg hb1 hb2]
  have htd_nonneg : ∀ k b₁ b₂ σ₁ σ₂, 0 ≤ termDiff k b₁ b₂ σ₁ σ₂ := fun k b₁ b₂ σ₁ σ₂ => by
    simp only [termDiff]
    split_ifs
    · exact mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
        (sum_nonneg fun r _ => mul_nonneg (hP0 r)
          (sum_nonneg fun m₁ _ => sum_nonneg fun m₂ _ =>
            sum_nonneg fun z _ => hKG_nonneg σ₁ σ₂ m₁ m₂ r z))
    · exact le_rfl
  -- Exact identity for `sibMajS - sibMajSgg`
  have hdiff_eq : sibMajS G T b α δ d j i i' - sibMajSgg G T b α δ d j C₁ D D' i i' =
      ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            termDiff k b₁ b₂ σ₁ σ₂ := by
    unfold sibMajS sibMajSgg
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hcut1 : 1 ≤ cutL α δ (j + 1) k := bad_ss_one_le_cutL hα hδ0 hδ1 hkj
    rw [← sum_sub_distrib]
    have hsub_r : ∀ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε *
          (rdn_ss_Lam d * ∑ z, sibQ G T b α δ d j r i z * sibQ G T b α δ d j r i' z)) -
        (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)) =
        epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
          ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                ω ^ σ₁.length * ω ^ σ₂.length *
                  ((rdM G T b δ j).recordProb r *
                    ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                      ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z))
              else 0 := by
      intro r hr
      have hrlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
      rw [bad_ss_sibMajS_rec_eq r hrlen i i']
      change (rdM G T b δ j).recordProb r * (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
        ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z)) -
        (rdM G T b δ j).recordProb r * (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 *
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)) = _
      rw [← mul_sub, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
      have hinner : ∀ σ₁ σ₂,
          ω ^ σ₁.length * ω ^ σ₂.length *
            (∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) -
          ω ^ σ₁.length * ω ^ σ₂.length *
            (∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
              ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z) =
          ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
            if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
              ω ^ σ₁.length * ω ^ σ₂.length *
                ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                  ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
            else 0 := by
        intro σ₁ σ₂
        rw [← mul_sub, ← sum_sub_distrib]
        have hm1_eq : ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1),
              ((∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) -
               (∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)) =
            ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
              if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                  ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
              else 0 := by
          have hm1_zero : ∀ m₁, Fintype.card V < m₁ →
              (∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) -
              (∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z) = 0 := by
            intro m₁ hm₁
            have hK0 : ∀ z, K₁ σ₁ m₁ r z = 0 := fun z =>
              bad_ss_armChainK_eq_zero_of_card_lt σ₁ r hm₁ i z
            have hG0 : ∀ z, G₁ σ₁ m₁ r z = 0 := fun z =>
              bad_ss_armGoodOne_eq_zero_of_card_lt C₁ D D' _ σ₁ r hm₁ i z
            simp [hK0, hG0]
          rw [bad_ss_sum_range_cut_dyadic (cutL α δ (j + 1) k) hcut1 _ hm1_zero]
          refine sum_congr rfl fun b₁ _ => ?_
          by_cases hb₁ : 2 ^ b₁ ≤ cutL α δ (j + 1) k
          · rw [if_pos hb₁]
            have hm2_eq : ∀ m₁,
                (∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) -
                (∑ m₂ ∈ range (cutL α δ (j + 1) k + 1), ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z) =
                ∑ b₂ ∈ range (Fintype.card V + 1),
                  if 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                    ∑ m₂ ∈ blk k b₂,
                      ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
                  else 0 := by
              intro m₁
              rw [← sum_sub_distrib]
              have hsub_z : ∀ m₂,
                  (∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) - (∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z) =
                  ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z) := fun m₂ =>
                (sum_sub_distrib _ _).symm
              simp_rw [hsub_z]
              refine bad_ss_sum_range_cut_dyadic (cutL α δ (j + 1) k) hcut1 _ fun m₂ hm₂ => ?_
              have hK0 : ∀ z, K₂ σ₂ m₂ r z = 0 := fun z =>
                bad_ss_armChainK_eq_zero_of_card_lt σ₂ r hm₂ i' z
              have hG0 : ∀ z, G₂ σ₂ m₂ r z = 0 := fun z =>
                bad_ss_armGoodOne_eq_zero_of_card_lt C₁ D D' _ σ₂ r hm₂ i' z
              simp [hK0, hG0]
            simp_rw [hm2_eq]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun b₂ _ => ?_
            by_cases hb₂ : 2 ^ b₂ ≤ cutL α δ (j + 1) k
            · simp only [blk, if_pos hb₂, if_pos (And.intro hb₁ hb₂)]
            · have hnb : ¬ (2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k) :=
                fun h => hb₂ h.2
              simp only [blk, if_neg hb₂, sum_const_zero, if_neg hnb]
          · rw [if_neg hb₁]
            symm
            exact sum_eq_zero fun b₂ _ => by simp [hb₁]
        rw [hm1_eq, mul_sum]
        refine sum_congr rfl fun b₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b₂ _ => ?_
        split_ifs <;> ring
      have hsum_sig : ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k,
          ((∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k, ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z) -
           (∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k, ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ m₁ ∈ range (cutL α δ (j + 1) k + 1), ∑ m₂ ∈ range (cutL α δ (j + 1) k + 1),
                ∑ z, G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)) =
          ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
            ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
              if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                ω ^ σ₁.length * ω ^ σ₂.length *
                  ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                    ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
              else 0 := by
        simp_rw [← sum_sub_distrib, hinner]
        have hstep : ∀ σ₁, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
              (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                ω ^ σ₁.length * ω ^ σ₂.length *
                  ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                    ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
              else 0) =
            ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
              ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
                (if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
                  ω ^ σ₁.length * ω ^ σ₂.length *
                    ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                      ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
                else 0) := fun σ₁ => by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun b₁ _ => Finset.sum_comm
        simp_rw [hstep]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun b₁ _ => Finset.sum_comm
      rw [hsum_sig]
      set sumr := ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
        ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k then
            ω ^ σ₁.length * ω ^ σ₂.length *
              ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂,
                ∑ z, (K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z - G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z)
          else 0
      rw [show (rdM G T b δ j).recordProb r * (epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * sumr)) =
          epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
            ((rdM G T b δ j).recordProb r * sumr) by ring]
      congr 1
      simp only [sumr]
      rw [mul_sum]
      refine sum_congr rfl fun b₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b₂ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun σ₂ _ => ?_
      split_ifs <;> ring
    refine (sum_congr rfl hsub_r).trans ?_
    rw [← mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₂ _ => ?_
    simp only [termDiff]
    by_cases hc : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k
    · simp only [if_pos hc, mul_sum]
    · simp [hc]
  -- Split into bounded and tail parts
  set Qbnd := ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
    ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        if InBnd b₁ b₂ σ₁ σ₂ then termDiff k b₁ b₂ σ₁ σ₂ else 0
  set Qtail := ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
    ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        if ¬ InBnd b₁ b₂ σ₁ σ₂ then termDiff k b₁ b₂ σ₁ σ₂ else 0
  have hQbnd0 : 0 ≤ Qbnd :=
    sum_nonneg fun k _ => mul_nonneg (by positivity)
      (sum_nonneg fun b₁ _ => sum_nonneg fun b₂ _ => sum_nonneg fun σ₁ _ =>
        sum_nonneg fun σ₂ _ => by split_ifs; exact htd_nonneg k b₁ b₂ σ₁ σ₂; exact le_rfl)
  have hQtail0 : 0 ≤ Qtail :=
    sum_nonneg fun k _ => mul_nonneg (by positivity)
      (sum_nonneg fun b₁ _ => sum_nonneg fun b₂ _ => sum_nonneg fun σ₁ _ =>
        sum_nonneg fun σ₂ _ => by
          by_cases h : ¬ InBnd b₁ b₂ σ₁ σ₂
          · rw [if_pos h]; exact htd_nonneg k b₁ b₂ σ₁ σ₂
          · rw [if_neg h])
  have hsplit : sibMajS G T b α δ d j i i' - sibMajSgg G T b α δ d j C₁ D D' i i' =
      Qbnd + Qtail := by
    rw [hdiff_eq]
    simp only [Qbnd, Qtail, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun b₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b₂ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ₂ _ => ?_
    by_cases h : InBnd b₁ b₂ σ₁ σ₂ <;> simp [h]
  have hgg0 : 0 ≤ sibMajSgg G T b α δ d j C₁ D D' i i' := by
    unfold sibMajSgg
    refine sum_nonneg fun k _ => sum_nonneg fun r _ =>
      mul_nonneg (hP0 r) (mul_nonneg hε0 (mul_nonneg (by positivity)
        (sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ =>
          mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
            (sum_nonneg fun m₁ _ => sum_nonneg fun m₂ _ =>
              sum_nonneg fun z _ => mul_nonneg
                (bad_ss_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
                (bad_ss_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)))))
  -- Step 1: Bound `Qbnd` via `hcyc` and `bad_ss_sibMajS_le_KS`
  have hQbnd_le_KS : Qbnd ≤ KS := by
    have h1 : Qbnd ≤ sibMajS G T b α δ d j i i' := by linarith [hsplit, hQtail0, hgg0]
    exact h1.trans (bad_ss_sibMajS_le_KS hd hdeg hb hα hα14 hδ0 hδ1 hcI hCI hI i i')
  have hQbnd_walk : Qbnd ≠ 0 → ∃ p : (restr G T).Walk i i', p.length ≤ 2 * K_cut := by
    intro hne0
    obtain ⟨k, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    obtain ⟨b₁, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    obtain ⟨b₂, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    obtain ⟨σ₁, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    obtain ⟨σ₂, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
    have hIn : InBnd b₁ b₂ σ₁ σ₂ := by
      by_contra hnot; rw [if_neg hnot] at h5; exact h5 rfl
    rw [if_pos hIn] at h5
    simp only [termDiff] at h5
    have hcut : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k := by
      by_contra hnot; rw [if_neg hnot] at h5; exact h5 rfl
    rw [if_pos hcut] at h5
    obtain ⟨r, -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h5)
    obtain ⟨m₁, hm₁, h7⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h6)
    obtain ⟨m₂, hm₂, h8⟩ := Finset.exists_ne_zero_of_sum_ne_zero h7
    have hKsum_ne : ∑ z, K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z ≠ 0 := by
      intro hzero
      apply h8
      refine sum_eq_zero fun z _ => ?_
      have hK0 : ∀ z, 0 ≤ K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z := fun z =>
        mul_nonneg (bad_ss_armChainK_nonneg hb0 _ _ _ _ _)
          (bad_ss_armChainK_nonneg hb0 _ _ _ _ _)
      have hKz : K₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hK0 z).1 hzero z (mem_univ z)
      have hG0 : 0 ≤ G₁ σ₁ m₁ r z * G₂ σ₂ m₂ r z :=
        mul_nonneg (bad_ss_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
          (bad_ss_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
      have hdiff0 := hKG_nonneg σ₁ σ₂ m₁ m₂ r z
      linarith
    obtain ⟨p, hp⟩ := sib_matched_walk T d (armChain G T b δ j σ₁ r m₁)
      (armChain G T b δ j σ₂ r m₂) (bad_ss_armChain_ok σ₁ r m₁) (bad_ss_armChain_ok σ₂ r m₂)
      i i' hKsum_ne
    refine ⟨p, ?_⟩
    rw [hp, bad_ss_armChain_sum_snd, bad_ss_armChain_sum_snd]
    have hm₁_lt : m₁ < 2 * 2 ^ b₁ := bad_ss_dyScale_lt (mem_filter.1 hm₁).2.1
    have hm₂_lt : m₂ < 2 * 2 ^ b₂ := bad_ss_dyScale_lt (mem_filter.1 hm₂).2.1
    have hsz1 : (σ₁.map Prod.snd).sum + 2 * 2 ^ b₁ ≤ armSz σ₁ (2 ^ b₁) := by unfold armSz; omega
    have hsz2 : (σ₂.map Prod.snd).sum + 2 * 2 ^ b₂ ≤ armSz σ₂ (2 ^ b₂) := by unfold armSz; omega
    have hIn1 : armSz σ₁ (2 ^ b₁) < K_cut := hIn.1
    have hIn2 : armSz σ₂ (2 ^ b₂) < K_cut := hIn.2
    omega
  have hQbnd_bd : Qbnd ≤ max KS 0 / c_cyc * cycleSum G d v :=
    hcyc Qbnd KS hQbnd_le_KS hQbnd_walk
  -- Step 2: Split `Qtail ≤ QtailA + QtailB` and apply `bad_ss_qtail_one` to both
  let QtailA := ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
    ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
            ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) then
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
              ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂, ∑ z, B₁ σ₁ m₁ r z * K₂ σ₂ m₂ r z
        else 0
  let QtailB := ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
    ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
            ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) then
          ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
              ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂, ∑ z, K₁ σ₁ m₁ r z * B₂ σ₂ m₂ r z
        else 0
  have hQtail_le : Qtail ≤ QtailA + QtailB := by
    simp only [Qtail, QtailA, QtailB, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun b₁ _ => ?_) (by positivity)
    rw [← sum_add_distrib]
    refine sum_le_sum fun b₂ _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun σ₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun σ₂ _ => ?_
    by_cases hnot : ¬ InBnd b₁ b₂ σ₁ σ₂
    · by_cases hc : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k
      · have hcand : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
            ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) :=
          ⟨hc.1, hc.2, hnot⟩
        rw [if_pos hnot, if_pos hcand, if_pos hcand]
        simp only [termDiff, if_pos hc]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
        rw [← sum_add_distrib]
        refine sum_le_sum fun r _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hP0 r)
        rw [← sum_add_distrib]
        refine sum_le_sum fun m₁ _ => ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun m₂ _ => ?_
        rw [← sum_add_distrib]
        exact sum_le_sum fun z _ => hKG_le σ₁ σ₂ m₁ m₂ r z
      · have hncand : ¬ (2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
            ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut)) :=
          fun h => hc ⟨h.1, h.2.1⟩
        rw [if_pos hnot, if_neg hncand, if_neg hncand]
        simp only [termDiff, if_neg hc, add_zero, le_rfl]
    · have hncand : ¬ (2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
          ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut)) :=
        fun h => hnot h.2.2
      rw [if_neg hnot, if_neg hncand, if_neg hncand, add_zero]
  have hQtailA_bd := bad_ss_qtail_one hd hc_bad hC_bad hc_max hC_max hK_cut hδ0 hδ1 hα hαD hαN
    G hdeg T b hb i i' j hbad_i (fun k hk σ s r hr keep z => hmax k hk σ s r hr keep i' z) hsumm_i
  have hQtailB_symm : QtailB =
      ∑ k ∈ range (j + 1), epsJ δ (j + 1) * (rdn_ss_Lam d * rdn_ss_CR d ^ 2) *
        ∑ b₁ ∈ range (Fintype.card V + 1), ∑ b₂ ∈ range (Fintype.card V + 1),
          ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
            if 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
                ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut) then
              ω ^ σ₁.length * ω ^ σ₂.length *
                ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
                  ∑ m₁ ∈ blk k b₁, ∑ m₂ ∈ blk k b₂, ∑ z, B₂ σ₁ m₁ r z * K₁ σ₂ m₂ r z
            else 0 := by
    refine sum_congr rfl fun k _ => congrArg _ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => ?_
    have hiff : (2 ^ b₂ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧
        ¬ (armSz σ₂ (2 ^ b₂) < K_cut ∧ armSz σ₁ (2 ^ b₁) < K_cut)) ↔
        (2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
        ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut)) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun ⟨a, b⟩ => h3 ⟨b, a⟩⟩,
       fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun ⟨a, b⟩ => h3 ⟨b, a⟩⟩⟩
    by_cases hc : 2 ^ b₁ ≤ cutL α δ (j + 1) k ∧ 2 ^ b₂ ≤ cutL α δ (j + 1) k ∧
        ¬ (armSz σ₁ (2 ^ b₁) < K_cut ∧ armSz σ₂ (2 ^ b₂) < K_cut)
    · rw [if_pos (hiff.2 hc), if_pos hc, mul_comm (ω ^ σ₂.length)]
      refine congrArg _ (sum_congr rfl fun r _ => congrArg _ ?_)
      rw [Finset.sum_comm]
      exact sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ => sum_congr rfl fun z _ =>
        mul_comm _ _
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
  have hQtailB_bd : QtailB ≤
      (K_cut : ℝ)⁻¹ *
        (rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ ((D₂ + D₄ + 3) + 1) *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) * (rdn_ss_CB d * C_bad))) *
          (C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))) * 4) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n else 0) := by
    rw [hQtailB_symm]
    exact bad_ss_qtail_one hd hc_bad hC_bad hc_max hC_max hK_cut hδ0 hδ1 hα hαD hαN
      G hdeg T b hb i' i j hbad_i' (fun k hk σ s r hr keep z => hmax k hk σ s r hr keep i z)
      hsumm_i'
  rw [hsplit, abs_of_nonneg (add_nonneg hQbnd0 hQtail0), add_assoc]
  exact add_le_add hQbnd_bd (hQtail_le.trans (add_le_add hQtailA_bd hQtailB_bd))

end instance_bound

/-! ## §5. Main theorem `bad_ss_proof` -/

/-- [BAD-S] the short–short rest. -/
theorem bad_ss_proof {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadSSStmt d := by
  intro _ _
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c_max, C_max, hc_max, hC_max, hMaxAll⟩ := H_max
  obtain ⟨cI, CI, hcI, hCI, hIAll⟩ := SCClkRows.NP.intW_sq_le hd
  obtain ⟨c_bad, D₁, hc_bad, C₁₀, hBad1⟩ := H_bad
  refine ⟨C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hBad2⟩ := hBad1 C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hBad3⟩ := hBad2 D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  obtain ⟨D₂, s₀_bad, C_bad, hs₀_bad, hC_bad, hBad4⟩ := hBad3 D' hD'
  obtain ⟨D₄, C_cost, hC_cost, hCostAll⟩ := H_cost C₁ D D'
  set s₀ : ℝ := min s₀_bad 1
  have hs₀ : 0 < s₀ := lt_min hs₀_bad one_pos
  refine ⟨s₀, hs₀, fun δ hδ0 hδ_le => ?_⟩
  have hδ_bad : δ ≤ s₀_bad := hδ_le.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ_le.trans (min_le_right _ _)
  set M := D₂ + D₄ + 3
  set N_exp := M + 4
  set α₀ : ℝ := min (1 / (2 * (((D₁ + M : ℕ) : ℝ) + 1))) (1 / (N_exp : ℝ))
  have hα₀ : 0 < α₀ := lt_min (by positivity) (by positivity)
  refine ⟨α₀, hα₀, fun α hα0 hα_le => ?_⟩
  have hαD : α * (((D₁ + M : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < ((D₁ + M : ℕ) : ℝ) + 1 := by positivity
    have h1 : α ≤ 1 / (2 * (((D₁ + M : ℕ) : ℝ) + 1)) := hα_le.trans (min_le_left _ _)
    calc α * (((D₁ + M : ℕ) : ℝ) + 1)
        ≤ 1 / (2 * (((D₁ + M : ℕ) : ℝ) + 1)) * (((D₁ + M : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 / 2 := by field_simp
  have hαN : α ≤ 1 / (N_exp : ℝ) := hα_le.trans (min_le_right _ _)
  refine ⟨0, fun J _ A M' C11 CJ _ => ?_⟩
  -- Prove `SibTwoNorm d (sibMajS - sibMajSgg)`
  set KbadP : ℝ := C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (rdn_ss_CB d * C_bad))
  set KmaxP : ℝ := C_max * Real.exp (2 * 3 ^ 2 * (rdn_ss_CB d * C_max))
  set W : ℝ := rdn_ss_Lam d * rdn_ss_CR d ^ 2 * 4 ^ (M + 1) * KbadP * KmaxP * 4
  have hLam0 : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
  have hCR0 : 0 ≤ rdn_ss_CR d := le_trans zero_le_one (rdn_ss_one_le_CR d)
  have hW0 : 0 ≤ W := by positivity
  set KS : ℝ := rdn_ss_Lam d *
    (rdn_ss_CR d * Real.sqrt (2 * CI) *
      Real.exp (2 * 3 ^ 1 * (rdn_ss_CB d * Real.sqrt (2 * CI)))) ^ 2 * 8
  have hP2_summ : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by norm_num)
  set S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  have hS₂0 : 0 ≤ S₂ := tsum_nonneg fun n => by positivity
  intro ε hε
  set K_cut : ℕ := max 1 (Nat.ceil ((2 * W * C_cost * S₂ + 1) / ε))
  have hK_cut1 : 1 ≤ K_cut := le_max_left _ _
  have hK_cut_pos : (0 : ℝ) < K_cut := by exact_mod_cast hK_cut1
  have hK_cut_bd : (K_cut : ℝ)⁻¹ * (2 * W) * C_cost * S₂ ≤ ε := by
    have hceil : (2 * W * C_cost * S₂ + 1) / ε ≤ (K_cut : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h1 : 2 * W * C_cost * S₂ + 1 ≤ (K_cut : ℝ) * ε := (div_le_iff₀ hε).1 hceil
    have h2 : (2 * W) * C_cost * S₂ ≤ (K_cut : ℝ) * ε := by linarith
    rw [mul_assoc, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hK_cut_pos]
    linarith
  obtain ⟨c_cyc, hc_cyc, hCycAll⟩ := sib_bounded_remainder H_cyc (2 * K_cut)
  let c_ser : ℕ → ℝ := fun n =>
    if 2 ≤ n then (K_cut : ℝ)⁻¹ * (2 * W) * ((n : ℝ) ^ (D₄ + 2))⁻¹ else 0
  let M_ser : ℕ → ℝ := fun n => if 2 ≤ n then C_cost * (n : ℝ) ^ D₄ else 0
  have hc_ser0 : ∀ n, 0 ≤ c_ser n := fun n => by simp only [c_ser]; split_ifs <;> positivity
  have hcM_eq : ∀ n, c_ser n * M_ser n =
      if 2 ≤ n then (K_cut : ℝ)⁻¹ * (2 * W) * C_cost * ((n : ℝ) ^ 2)⁻¹ else 0 := fun n => by
    simp only [c_ser, M_ser]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn, if_pos hn, if_pos hn]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [pow_add]
      field_simp [hn0]
    · simp [hn]
  have hcM_summ : Summable (fun n => c_ser n * M_ser n) := by
    refine Summable.of_nonneg_of_le (fun n => by rw [hcM_eq]; split_ifs <;> positivity)
      (fun n => ?_) (hP2_summ.mul_left ((K_cut : ℝ)⁻¹ * (2 * W) * C_cost))
    rw [hcM_eq]
    split_ifs
    · exact le_rfl
    · positivity
  have hcM_tsum : ∑' n, c_ser n * M_ser n ≤ ε := by
    have h1 : ∑' n : ℕ, c_ser n * M_ser n ≤
        ∑' n : ℕ, (K_cut : ℝ)⁻¹ * (2 * W) * C_cost * ((n : ℝ) ^ 2)⁻¹ :=
      hcM_summ.tsum_le_tsum (fun n => by rw [hcM_eq]; split_ifs; exact le_rfl; positivity)
        (hP2_summ.mul_left _)
    rw [tsum_mul_left] at h1
    exact h1.trans hK_cut_bd
  refine ⟨0, max KS 0 / c_cyc, div_nonneg (le_max_right _ _) hc_cyc.le, ?_, ?_⟩
  · -- Case 1: Single pivot
    intro V _ _ G _ hdeg
    let fG : ℕ → V → ℝ := fun n v =>
      if 2 ≤ n then ∑ u ∈ univ.filter (G.Adj v), armCost G (univ.erase v) d C₁ D D' u n else 0
    have hfG0 : ∀ n v, 0 ≤ fG n v := fun n v => by
      simp only [fG]; split_ifs
      · exact sum_nonneg fun u _ => bad_ss_armCost_nonneg G _ hd1 hdeg C₁ D D' u n
      · exact le_rfl
    have hfG_pot : ∀ n, PotLe G d (fG n) (M_ser n) := fun n => by
      simp only [fG, M_ser]
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn]
        exact (hCostAll n hn).1 V G hdeg
      · intro x; simp [hn]
    obtain ⟨hsumm_G, hpot_G⟩ := bad_ss_potLe_tsum G d c_ser fG M_ser hc_ser0 hfG0 hfG_pot hcM_summ
    refine ⟨fun v => ∑' n, c_ser n * fG n v,
      fun v => tsum_nonneg fun n => mul_nonneg (hc_ser0 n) (hfG0 n v),
      fun x => (hpot_G x).trans hcM_tsum, ?_⟩
    intro v b hadm hpos i i' hne hvi hvi' η hη
    have hadm' : SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
      rwa [bad_ss_rootsOf_erase]
    obtain ⟨j₀_i, hj₀_i⟩ := hBad4 δ hδ0 hδ_bad V G hdeg (univ.erase v) b hadm' hpos i
    obtain ⟨j₀_i', hj₀_i'⟩ := hBad4 δ hδ0 hδ_bad V G hdeg (univ.erase v) b hadm' hpos i'
    refine ⟨max j₀_i j₀_i', fun j hj => ?_⟩
    have hle_i : ∀ n, 2 ≤ n → armCost G (univ.erase v) d C₁ D D' i n ≤ fG n v := fun n hn => by
      simp only [fG, if_pos hn]
      exact single_le_sum (f := fun u => armCost G (univ.erase v) d C₁ D D' u n)
        (fun u _ => bad_ss_armCost_nonneg G _ hd1 hdeg C₁ D D' u n)
        (mem_filter.2 ⟨mem_univ i, hvi⟩)
    have hle_i' : ∀ n, 2 ≤ n → armCost G (univ.erase v) d C₁ D D' i' n ≤ fG n v := fun n hn => by
      simp only [fG, if_pos hn]
      exact single_le_sum (f := fun u => armCost G (univ.erase v) d C₁ D D' u n)
        (fun u _ => bad_ss_armCost_nonneg G _ hd1 hdeg C₁ D D' u n)
        (mem_filter.2 ⟨mem_univ i', hvi'⟩)
    have hfv_le : ∀ n, 2 ≤ n → fG n v ≤ C_cost * (n : ℝ) ^ D₄ := fun n hn => by
      have h1 : 1 ≤ Walks.greenFn G d v v := Walks.one_le_greenFn_self G d v
      have h2 := hfG_pot n v
      simp only [M_ser, if_pos hn] at h2
      have h3 : Walks.greenFn G d v v * fG n v ≤ ∑ y, Walks.greenFn G d v y * fG n y :=
        single_le_sum (f := fun y => Walks.greenFn G d v y * fG n y)
          (fun y _ => mul_nonneg (Walks.greenFn_nonneg G d v y) (hfG0 n y)) (mem_univ v)
      exact (le_mul_of_one_le_left (hfG0 n v) h1).trans (h3.trans h2)
    have hsumm_u : ∀ u, (∀ n, 2 ≤ n → armCost G (univ.erase v) d C₁ D D' u n ≤ fG n v) →
        Summable (fun n : ℕ =>
          if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' u n else 0) := by
      intro u hu
      refine Summable.of_nonneg_of_le (fun n => by
          split_ifs; exact mul_nonneg (by positivity) (bad_ss_armCost_nonneg G _ hd1 hdeg C₁ D D' u n); exact le_rfl)
        (fun n => ?_) (hP2_summ.mul_left C_cost)
      by_cases hn : 2 ≤ n
      · rw [if_pos hn]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        calc ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' u n
            ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ * (C_cost * (n : ℝ) ^ D₄) :=
              mul_le_mul_of_nonneg_left ((hu n hn).trans (hfv_le n hn)) (by positivity)
          _ = C_cost * ((n : ℝ) ^ 2)⁻¹ := by rw [pow_add]; field_simp [hn0]
      · rw [if_neg hn]; positivity
    have hsi := hsumm_u i hle_i
    have hsi' := hsumm_u i' hle_i'
    have hinst := bad_ss_instance_bound hd hc_bad hC_bad hc_max hC_max hcI hCI hc_cyc hK_cut1
      hδ0 hδ1 hα0 hαD hαN G hdeg (hIAll V G hdeg) (univ.erase v) b hadm.1 v i i' hne hvi hvi'
      Subset.rfl (hCycAll V G v i i' hne hvi hvi' (univ.erase v) Subset.rfl) j
      (hj₀_i j (le_of_max_le_left hj))
      (hj₀_i' j (le_of_max_le_right hj))
      (fun k hk σ s r hr keep u z => (hMaxAll V G hdeg (univ.erase v) b hadm.1 δ hδ0.le hδ1 j k
        hk σ s r hr keep u z).1)
      hsi hsi'
    have htail_le_E :
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i' n else 0) ≤
        ∑' n, c_ser n * fG n v := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsi.mul_left ((K_cut : ℝ)⁻¹ * W)).tsum_add (hsi'.mul_left ((K_cut : ℝ)⁻¹ * W))]
      refine ((hsi.mul_left _).add (hsi'.mul_left _)).tsum_le_tsum (fun n => ?_) (hsumm_G v)
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn, c_ser]
        have h1 := hle_i n hn
        have h2 := hle_i' n hn
        have hinv0 : (0 : ℝ) ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ := by positivity
        have hkw : 0 ≤ (K_cut : ℝ)⁻¹ * W := by positivity
        calc (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n) +
              (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i' n)
            ≤ (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v) +
              (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v) :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hinv0) hkw)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hinv0) hkw)
          _ = (K_cut : ℝ)⁻¹ * (2 * W) * ((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v := by ring
      · simp [hn, c_ser]
    have hball := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum G d 0 v)
      (div_nonneg (le_max_right KS 0) hc_cyc.le)
    have hinst' : |sibMajS G (univ.erase v) b α δ d j i i' -
        sibMajSgg G (univ.erase v) b α δ d j C₁ D D' i i'| ≤
        max KS 0 / c_cyc * cycleSum G d v +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i' n else 0) :=
      hinst
    dsimp only
    linarith
  · -- Case 2: Changing exterior
    intro V _ _ P
    have hdegP : ∀ v, P.GS.degree v ≤ d + 1 := fun v => P.GS_degree_le v
    let fP : ℕ → Fn d := fun n t w => if 2 ≤ n then armCostCur P C₁ D D' n t w else 0
    have hfP0 : ∀ n t w, 0 ≤ fP n t w := fun n t w => by
      simp only [fP]; split_ifs
      · exact bad_ss_armCostCur_nonneg hd1 P C₁ D D' n t w
      · exact le_rfl
    have hfP_dead : ∀ n t w, ¬ P.bareLiveP t w → fP n t w = 0 := fun n t w hw => by
      simp only [fP]; split_ifs
      · exact bad_ss_armCostCur_dead P C₁ D D' n hw
      · rfl
    have hfP_unif : ∀ n, UnifRem P.bareLiveP (fP n) (M_ser n) := fun n => by
      simp only [fP, M_ser]
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn]
        exact (hCostAll n hn).2 V P
      · intro k t w
        simp only [if_neg hn]
        rw [sib_remSum_zero]
    obtain ⟨hsumm_P, hunif_P⟩ := bad_ss_unifRem_tsum P.bareLiveP c_ser fP M_ser
      hc_ser0 hfP0 hfP_dead hfP_unif hcM_summ
    refine ⟨fun t w => ∑' n, c_ser n * fP n t w,
      fun t w => tsum_nonneg fun n => mul_nonneg (hc_ser0 n) (hfP0 n t w),
      fun k t w => (hunif_P k t w).trans hcM_tsum, ?_⟩
    intro t w bs hbs b hadm hpos i hi i' hi' hne hci hci' η hη
    set l := SCGreen.barePath P w
    have hadm' : SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
      rwa [bad_ss_rootsOf_extV]
    obtain ⟨j₀_i, hj₀_i⟩ := hBad4 δ hδ0 hδ_bad V P.GS hdegP (extV P l) b hadm' hpos i
    obtain ⟨j₀_i', hj₀_i'⟩ := hBad4 δ hδ0 hδ_bad V P.GS hdegP (extV P l) b hadm' hpos i'
    refine ⟨max j₀_i j₀_i', fun j hj => ?_⟩
    have hle_i : ∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' i n ≤ fP n t w := fun n hn => by
      simp only [fP, if_pos hn, armCostCur, hbs]
      exact single_le_sum (f := fun u => armCost P.GS (extV P l) d C₁ D D' u n)
        (fun u _ => bad_ss_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n)
        (mem_filter.2 ⟨hi, hci⟩)
    have hle_i' : ∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' i' n ≤ fP n t w := fun n hn => by
      simp only [fP, if_pos hn, armCostCur, hbs]
      exact single_le_sum (f := fun u => armCost P.GS (extV P l) d C₁ D D' u n)
        (fun u _ => bad_ss_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n)
        (mem_filter.2 ⟨hi', hci'⟩)
    have hlive : P.bareLiveP t w := by show (P.bareRun w).isSome = true; rw [hbs]; rfl
    have hfw_le : ∀ n, 2 ≤ n → fP n t w ≤ C_cost * (n : ℝ) ^ D₄ := fun n hn => by
      have h1 := hfP_unif n 1 t w
      rw [bad_ss_remSum_one P.bareLiveP (fP n) t w hlive] at h1
      simpa only [M_ser, if_pos hn] using h1
    have hsumm_u : ∀ u, (∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' u n ≤ fP n t w) →
        Summable (fun n : ℕ =>
          if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' u n else 0) := by
      intro u hu
      refine Summable.of_nonneg_of_le (fun n => by
          split_ifs; exact mul_nonneg (by positivity) (bad_ss_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n); exact le_rfl)
        (fun n => ?_) (hP2_summ.mul_left C_cost)
      by_cases hn : 2 ≤ n
      · rw [if_pos hn]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        calc ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' u n
            ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ * (C_cost * (n : ℝ) ^ D₄) :=
              mul_le_mul_of_nonneg_left ((hu n hn).trans (hfw_le n hn)) (by positivity)
          _ = C_cost * ((n : ℝ) ^ 2)⁻¹ := by rw [pow_add]; field_simp [hn0]
      · rw [if_neg hn]; positivity
    have hsi := hsumm_u i hle_i
    have hsi' := hsumm_u i' hle_i'
    have hsub : extV P l ⊆ univ.erase bs.cur := sib_extV_subset P w bs hbs
    have hinst := bad_ss_instance_bound hd hc_bad hC_bad hc_max hC_max hcI hCI hc_cyc hK_cut1
      hδ0 hδ1 hα0 hαD hαN P.GS hdegP (hIAll V P.GS hdegP) (extV P l) b hadm.1 bs.cur i i' hne hci
      hci' hsub (hCycAll V P.GS bs.cur i i' hne hci hci' (extV P l) hsub) j
      (hj₀_i j (le_of_max_le_left hj))
      (hj₀_i' j (le_of_max_le_right hj))
      (fun k hk σ s r hr keep u z => (hMaxAll V P.GS hdegP (extV P l) b hadm.1 δ hδ0.le hδ1 j k
        hk σ s r hr keep u z).1)
      hsi hsi'
    have htail_le_E :
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n else 0) ≤
        ∑' n, c_ser n * fP n t w := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsi.mul_left ((K_cut : ℝ)⁻¹ * W)).tsum_add (hsi'.mul_left ((K_cut : ℝ)⁻¹ * W))]
      refine ((hsi.mul_left _).add (hsi'.mul_left _)).tsum_le_tsum (fun n => ?_) (hsumm_P t w)
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn, c_ser]
        have h1 := hle_i n hn
        have h2 := hle_i' n hn
        have hinv0 : (0 : ℝ) ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ := by positivity
        have hkw : 0 ≤ (K_cut : ℝ)⁻¹ * W := by positivity
        calc (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n) +
              (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n)
            ≤ (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w) +
              (K_cut : ℝ)⁻¹ * W * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w) :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hinv0) hkw)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hinv0) hkw)
          _ = (K_cut : ℝ)⁻¹ * (2 * W) * ((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w := by ring
      · simp [hn, c_ser]
    have hball : ballD P 0 t w = ballSum P.GS (cycleSum P.GS d) 0 bs.cur := by
      simp only [ballD, curVal, hbs]
    have hcyc_le := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum P.GS d 0 bs.cur)
      (div_nonneg (le_max_right KS 0) hc_cyc.le)
    have hinst' : |sibMajS P.GS (extV P l) b α δ d j i i' -
        sibMajSgg P.GS (extV P l) b α δ d j C₁ D D' i i'| ≤
        max KS 0 / c_cyc * cycleSum P.GS d bs.cur +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n else 0) :=
      hinst
    rw [hball]
    dsimp only
    linarith

end N
end SM
end SCClkSib
end CritFPTAS
