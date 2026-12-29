import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le

/-!
# SIB-MAJ node [BAD-T] `bad_term`: proof of `BadTermStmt d`

Source: `paper/parts/pathpairs.tex:216-235` ("A failed test" and the last paragraph);
`proof/clocks.md:422-432` ((C32)). Frozen statement: `SCClkSibMajNodes.lean:113`
(`SCClkSibMajDefs.lean:1994`).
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

/-! ## §1. Elementary combinatorics, exterior roots, and summability helpers -/

section aux

private lemma bad_term_rdnLSel_pairwise (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by
    simp only [rdnLSel, mem_singleton] at h; subst h; simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', -⟩, rfl⟩
    · exact bad_term_rdnLSel_pairwise F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨bad_term_rdnLSel_pairwise F k σ' hσ', by simp, fun a ha b hb => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]
      rw [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact rdnLSel_fst_lt F k σ' hσ' q hq

private lemma bad_term_rdnLSel_shapeOK (F : ℕ → Finset ℕ) (k : ℕ) {σ : List (ℕ × ℕ)}
    (hσ : σ ∈ rdnLSel F k) : ShapeOK k σ :=
  ⟨rdnLSel_fst_lt F k σ hσ, bad_term_rdnLSel_pairwise F k σ hσ⟩

private lemma bad_term_rootsOf_erase {V : Type} [Fintype V] [DecidableEq V]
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

private lemma bad_term_rootsOf_extV {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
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

private lemma bad_term_bFail_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) : 0 ≤ bFail G d h x :=
  sum_nonneg fun _ hl => Walks.disp_nonneg x hd hdeg (mem_filter.1 hl).1

private lemma bad_term_armCost_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (C₁ D D' : ℕ) (i : V) (S : ℕ) :
    0 ≤ armCost G T d C₁ D D' i S := by
  classical
  unfold armCost
  refine add_nonneg (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) ?_)
    (sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
      (bad_term_bFail_nonneg G hd hdeg _ x))
  split_ifs <;> norm_num

private lemma bad_term_armCostCur_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (C₁ D D' S : ℕ) (t : ℕ) (w : Word d t) :
    0 ≤ armCostCur P C₁ D D' S t w := by
  unfold armCostCur
  cases P.bareRun w with
  | none => exact le_rfl
  | some bs =>
    exact sum_nonneg fun i _ =>
      bad_term_armCost_nonneg P.GS _ hd (fun v => P.GS_degree_le v) C₁ D D' i S

private lemma bad_term_armCostCur_dead {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (C₁ D D' S : ℕ) {t : ℕ} {w : Word d t}
    (hw : ¬ P.bareLiveP t w) : armCostCur P C₁ D D' S t w = 0 := by
  have h : P.bareRun w = none := by
    simpa [DirectedProblem.bareLiveP, Option.isSome_iff_ne_none] using hw
  unfold armCostCur
  rw [h]

private def badTermP (σ : List (ℕ × ℕ)) : ℝ := (σ.map (fun q => (q.2 : ℝ) + 2)).prod

private lemma bad_term_P_ge_one (σ : List (ℕ × ℕ)) : 1 ≤ badTermP σ :=
  rdn_lls_one_le_prod _ (fun q => by have : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _; linarith) σ

private lemma bad_term_len_add_sum : ∀ σ : List (ℕ × ℕ),
    ((σ.length + (σ.map Prod.snd).sum : ℕ) : ℝ) = (σ.map (fun q => (1 : ℝ) + q.2)).sum
  | [] => by simp
  | q :: σ => by
    rw [List.length_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have ih := bad_term_len_add_sum σ
    push_cast at ih ⊢
    linarith

private lemma bad_term_armSz_ge_two (σ : List (ℕ × ℕ)) (s : ℕ) : 2 ≤ armSz σ s := by
  unfold armSz; omega

private lemma bad_term_armSz_pow_le (σ : List (ℕ × ℕ)) (b : ℕ) :
    (armSz σ (2 ^ b) : ℝ) ≤ 4 * badTermP σ * (2 : ℝ) ^ b := by
  have hmom := rdn_lls_moment σ
  have hP := bad_term_P_ge_one σ
  have h2b : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hlen := bad_term_len_add_sum σ
  have heq : (armSz σ (2 ^ b) : ℝ) =
      2 + (σ.map (fun q => (1 : ℝ) + q.2)).sum + 2 * (2 : ℝ) ^ b := by
    unfold armSz
    rw [← hlen]
    push_cast
    ring
  rw [heq]
  have hP' : (σ.map (fun q => (1 : ℝ) + q.2)).sum ≤ badTermP σ - 1 := by
    change _ ≤ badTermP σ at hmom; linarith
  nlinarith

private lemma bad_term_armSz_one_le (σ : List (ℕ × ℕ)) :
    (armSz σ 1 : ℝ) ≤ 4 * badTermP σ := by
  have hmom := rdn_lls_moment σ
  have hP := bad_term_P_ge_one σ
  have hlen := bad_term_len_add_sum σ
  have heq : (armSz σ 1 : ℝ) = 4 + (σ.map (fun q => (1 : ℝ) + q.2)).sum := by
    unfold armSz
    rw [← hlen]
    push_cast
    ring
  rw [heq]
  change 1 + (σ.map (fun q => (1 : ℝ) + q.2)).sum ≤ badTermP σ at hmom
  linarith

private lemma bad_term_dyScale_lt {m b : ℕ} (h : dyScale m = 2 ^ b) : m < 2 * 2 ^ b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos b)
  · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    rw [pow_succ, mul_comm] at hlt
    unfold dyScale at h
    rw [← h]
    exact hlt

private lemma bad_term_sum_dyadic_exp {a : ℝ} (ha : 0 < a) (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ∑ b ∈ range N, ((2 : ℝ) ^ b) ^ J * Real.exp (-(a * (2 : ℝ) ^ b)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := rdn_term_poly_exp_sum ha J
  refine ⟨K, hK0, fun N => ?_⟩
  have h1 : ∑ b ∈ range N, ((2 : ℝ) ^ b) ^ J * Real.exp (-(a * (2 : ℝ) ^ b)) ≤
      ∑ b ∈ range N, (((2 ^ b : ℕ) : ℝ) + 1) ^ J * Real.exp (-(a * ((2 ^ b : ℕ) : ℝ))) := by
    refine sum_le_sum fun b _ => ?_
    have hexp : Real.exp (-(a * ((2 ^ b : ℕ) : ℝ))) = Real.exp (-(a * (2 : ℝ) ^ b)) := by
      push_cast; rfl
    rw [hexp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hle : (2 : ℝ) ^ b ≤ ((2 ^ b : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact pow_le_pow_left₀ (by positivity) hle J
  have hinj : Set.InjOn (fun b : ℕ => (2 : ℕ) ^ b) (range N : Set ℕ) := fun x _ y _ h =>
    Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
  have hsub : (range N).image (fun b : ℕ => (2 : ℕ) ^ b) ⊆ range (2 ^ N) := by
    intro m hm
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hm
    exact mem_range.2 (Nat.pow_lt_pow_right (by norm_num) (mem_range.1 hb))
  calc ∑ b ∈ range N, ((2 : ℝ) ^ b) ^ J * Real.exp (-(a * (2 : ℝ) ^ b))
      ≤ ∑ b ∈ range N, (((2 ^ b : ℕ) : ℝ) + 1) ^ J * Real.exp (-(a * ((2 ^ b : ℕ) : ℝ))) := h1
    _ = ∑ m ∈ (range N).image (fun b : ℕ => (2 : ℕ) ^ b),
          ((m : ℝ) + 1) ^ J * Real.exp (-(a * (m : ℝ))) :=
        (Finset.sum_image (f := fun m : ℕ => ((m : ℝ) + 1) ^ J * Real.exp (-(a * (m : ℝ)))) hinj).symm
    _ ≤ ∑ m ∈ range (2 ^ N), ((m : ℝ) + 1) ^ J * Real.exp (-(a * (m : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ K := hK (2 ^ N)

private lemma bad_term_sum_mul_le_tsum {ι : Type*} [DecidableEq ι] (I : Finset ι)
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

private lemma bad_term_tail_factor_le {K_cut S₁ S₂ : ℕ} (hK : 1 ≤ K_cut)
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

private lemma bad_term_potLe_tsum {V : Type} [Fintype V] [DecidableEq V]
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

private lemma bad_term_remSum_one {d : ℕ} (live : LiveP d) (a : Fn d) (t : ℕ) (w : Word d t)
    (hw : live t w) : remSum live a 1 t w = a t w := by
  simp only [remSum, if_pos hw]
  unfold DeletionTree.avgL
  simp

private lemma bad_term_remSum_tsum {d : ℕ} (live : LiveP d) (g : ℕ → Fn d) (M : ℕ → ℝ)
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
        funext ℓ; exact bad_term_remSum_tsum live g M hg hM hpt hsumm k (t + 1) (ext w ℓ)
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

private lemma bad_term_unifRem_tsum {d : ℕ} (live : LiveP d)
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
    · rw [← bad_term_remSum_one live (f n) t w hw]; exact hunif n 1 t w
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
  rw [bad_term_remSum_tsum live (fun n t w => c n * f n t w) (fun n => c n * M n)
    (fun n t w => mul_nonneg (hc n) (hf n t w)) hcf_unif hcf_pt hsumm k t w]
  have hs_lhs : Summable (fun n => remSum live (fun t w => c n * f n t w) k t w) :=
    Summable.of_nonneg_of_le
      (fun n => s1_remSum_nonneg live (fun a b _ => mul_nonneg (hc n) (hf n a b)) k t w)
      (fun n => hcf_unif n k t w) hsumm
  exact hs_lhs.tsum_le_tsum (fun n => hcf_unif n k t w) hsumm

end series

/-! ## §3. Exact arm-pair expansion of `sibMajT` and uniform upper bound -/

section expand

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

private lemma bad_term_sibBtT_eq_sel (r : List (Finset V)) (hr : r.length = j + 1) :
    sibBtT G T b α δ d j r =
      ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
        (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length •
          rdChainK G d (rdnLCh G T b δ j r σ) := by
  set ω : ℝ := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  unfold sibBtT rdn_term_Bt rdn_term_Slots
  rw [List.map_map]
  have hfac : ∀ i ∈ List.range r.length,
      ((fun Q : List (DescCfg V × ℕ) =>
          (1 : Matrix V V ℝ) + (Q.map (fun q => ω • rdIntRowT G d q.1 q.2)).sum) ∘
        fun i => rdn_term_Slot G T b α δ j (r.drop (r.length - i))) i =
      1 + ∑ l ∈ rdnLF δ j α i, ω • rdIntRowT G d (rdnLKap G T b δ j r i) l := by
    intro i hi
    simp only [Function.comp, rdn_term_Slot, List.map_map]
    have hlen : (r.drop (r.length - i)).length = i :=
      rdn_term_drop_length r (List.mem_range.1 hi)
    rw [hlen]
    congr 1
  rw [List.map_congr_left hfac, hr, rdn_lls_expand]
  refine sum_congr rfl fun σ _ => ?_
  rw [rdn_lls_prod_smul]
  unfold rdChainK rdnLCh
  rw [List.map_map]
  rfl

private lemma bad_term_rdIntRowT_zero_ne (κ : DescCfg V) (hord : SCGen.IsSlotOrder G κ.ord)
    {w z : V} (hwz : w ≠ z) : rdIntRowT G d κ 0 w z = 0 := by
  unfold rdIntRowT intRow
  split_ifs with hw
  · have hnil : (SCGen.opaths κ.ord κ.T w z).filter (fun Γ => Γ.length = 0) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun Γ hΓ => ?_
      rw [List.mem_filter] at hΓ
      have hlen0 : Γ.length = 0 := by simpa using hΓ.2
      have hΓnil : Γ = [] := List.eq_nil_of_length_eq_zero hlen0
      exact hwz ((rd_path_props G hord z _ κ.T w Γ hΓ.1).2.1 hΓnil)
    rw [hnil]; simp
  · rfl

private lemma bad_term_rdIntRowT_notMem (κ : DescCfg V) (hord : SCGen.IsSlotOrder G κ.ord)
    (m : ℕ) (w : V) {z : V} (hz : z ∉ κ.T) : rdIntRowT G d κ m w z = 0 := by
  unfold rdIntRowT intRow
  split_ifs with hw
  · have hnil : (SCGen.opaths κ.ord κ.T w z).filter (fun Γ => Γ.length = m) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun Γ hΓ => ?_
      rw [List.mem_filter] at hΓ
      obtain ⟨h1, h2, h3⟩ := rd_path_props G hord z _ κ.T w Γ hΓ.1
      by_cases hΓ0 : Γ = []
      · exact hz (h2 hΓ0 ▸ hw)
      · have hq := h1 _ (List.getLast_mem hΓ0)
        exact hz (h3 hΓ0 ▸ hq.1 hq.2)
    rw [hnil]; simp
  · rfl

private lemma bad_term_armChain_zero (σ : List (ℕ × ℕ)) (r : List (Finset V)) (x z : V) :
    rdChainK G d (armChain G T b δ j σ r 0) x z =
      if z ∈ (rdKappa G T b δ j (rdOrd G) r).T then
        rdChainK G d (rdnLCh G T b δ j r σ) x z
      else 0 := by
  unfold armChain
  rw [rdn_lls_chainK_append_single, Matrix.mul_apply]
  have hsingle : ∀ w ∈ (univ : Finset V), w ≠ z →
      rdChainK G d (rdnLCh G T b δ j r σ) x w *
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) 0 w z = 0 := fun w _ hwz => by
    rw [bad_term_rdIntRowT_zero_ne (G := G) _ (rdOrd_isSlotOrder G) hwz, mul_zero]
  rw [Finset.sum_eq_single z hsingle (fun h => absurd (mem_univ z) h), rdn_term_iw_zero_self]
  split_ifs <;> ring

private lemma bad_term_armChain_notMem (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ)
    (v : V) {z : V} (hz : z ∉ (rdKappa G T b δ j (rdOrd G) r).T) :
    rdChainK G d (armChain G T b δ j σ r m) v z = 0 := by
  unfold armChain
  rw [rdn_lls_chainK_append_single, Matrix.mul_apply]
  refine sum_eq_zero fun w _ => ?_
  rw [bad_term_rdIntRowT_notMem (G := G) _ (rdOrd_isSlotOrder G) m w hz, mul_zero]

private lemma bad_term_sibMajT_term_eq (r : List (Finset V)) (hr : r.length = j + 1)
    (m : ℕ) (v x : V) :
    (sibBtT G T b α δ d j r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
        (sibBtT G T b α δ d j r)ᵀ) v x =
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) (j + 1), ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) (j + 1),
        (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ₁.length *
          (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ₂.length *
          ∑ z, rdChainK G d (armChain G T b δ j σ₁ r m) v z *
            rdChainK G d (armChain G T b δ j σ₂ r 0) x z := by
  set ω : ℝ := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  set S := rdnLSel (rdnLF δ j α) (j + 1)
  set κ := rdKappa G T b δ j (rdOrd G) r
  have hBt := bad_term_sibBtT_eq_sel (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d)
    (j := j) r hr
  have hmat : sibBtT G T b α δ d j r * rdIntRowT G d κ m * (sibBtT G T b α δ d j r)ᵀ =
      ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
        (ω ^ σ₁.length * ω ^ σ₂.length) •
          (rdChainK G d (armChain G T b δ j σ₁ r m) * (rdChainK G d (rdnLCh G T b δ j r σ₂))ᵀ) := by
    rw [hBt, Matrix.sum_mul, Matrix.sum_mul]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [Matrix.transpose_sum, Matrix.mul_sum]
    refine sum_congr rfl fun σ₂ _ => ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    unfold armChain
    rw [rdn_lls_chainK_append_single]
  rw [hmat, Matrix.sum_apply]
  refine sum_congr rfl fun σ₁ _ => ?_
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun σ₂ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.transpose_apply, bad_term_armChain_zero]
  by_cases hz : z ∈ κ.T
  · rw [if_pos hz]
  · rw [if_neg hz, bad_term_armChain_notMem _ _ _ _ hz, zero_mul, zero_mul]

private lemma bad_term_armGood_add_bad_true (C₁ D D' : ℕ) (σ : List (ℕ × ℕ)) (m : ℕ)
    (r : List (Finset V)) (i z : V) :
    armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z +
      armBadOne G T b δ d j C₁ D D' (fun _ => True) σ m r i z =
      rdChainK G d (armChain G T b δ j σ r m) i z := by
  rw [armGood_add_bad]
  unfold armSumK
  rw [sib_chainK_eq]
  congr 2
  exact List.filter_eq_self.2 (fun _ _ => by simp)

private lemma bad_term_armChain_b_nonneg (hb : ∀ v, 0 ≤ b v) (σ : List (ℕ × ℕ))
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

private lemma bad_term_armGoodOne_nonneg (hb : ∀ v, 0 ≤ b v) (C₁ D D' : ℕ)
    (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) (i z : V) :
    0 ≤ armGoodOne G T b δ d j C₁ D D' keep σ m r i z := by
  unfold armGoodOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d _ (bad_term_armChain_b_nonneg hb σ r m) ps

private lemma bad_term_armBadOne_nonneg (hb : ∀ v, 0 ≤ b v) (C₁ D D' : ℕ)
    (keep : V → Prop) (σ : List (ℕ × ℕ)) (m : ℕ) (r : List (Finset V)) (i z : V) :
    0 ≤ armBadOne G T b δ d j C₁ D D' keep σ m r i z := by
  unfold armBadOne armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d _ (bad_term_armChain_b_nonneg hb σ r m) ps

private lemma bad_term_armChainK_nonneg (hb : ∀ v, 0 ≤ b v) (σ : List (ℕ × ℕ))
    (r : List (Finset V)) (m : ℕ) (i z : V) :
    0 ≤ rdChainK G d (armChain G T b δ j σ r m) i z :=
  rdn_term_chainK_nonneg G d _ (bad_term_armChain_b_nonneg hb σ r m) i z

private lemma bad_term_armChain_ok (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ∀ q ∈ armChain G T b δ j σ r m, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord := by
  intro q hq
  unfold armChain at hq
  rw [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · unfold rdnLCh at hq
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
    exact ⟨fun _ hy => (SCClock.ClockData.mem_avail.1 hy).1, rdOrd_isSlotOrder G⟩
  · exact ⟨fun _ hy => (SCClock.ClockData.mem_avail.1 hy).1, rdOrd_isSlotOrder G⟩

private lemma bad_term_armChain_sum_snd (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ((armChain G T b δ j σ r m).map Prod.snd).sum = (σ.map Prod.snd).sum + m := by
  unfold armChain rdnLCh
  rw [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
  rfl

private lemma bad_term_sum_range_dyadic (f : ℕ → ℝ) :
    ∑ m ∈ range (Fintype.card V + 1), f m =
      ∑ b ∈ range (Fintype.card V + 1),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ b), f m := by
  have hmaps : ∀ m ∈ range (Fintype.card V + 1), Nat.log 2 m ∈ range (Fintype.card V + 1) := by
    intro m hm
    rw [mem_range] at hm ⊢
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have h1 := Nat.lt_two_pow_self (n := Nat.log 2 m)
      have h2 := Nat.pow_log_le_self 2 hm0.ne'
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine sum_congr rfl fun b _ => sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter]
  exact and_congr_right fun _ => by
    unfold dyScale
    exact ⟨fun h => congrArg (2 ^ ·) h, fun h => Nat.pow_right_injective (by norm_num) h⟩

private lemma bad_term_sibMajT_le_KT (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hα : 0 < α) (hα12 : α ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {cI CI Kp : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hKp : ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) ^ 0 * Real.exp (-(cI * δ / 2 * m)) ≤ Kp)
    (i i' : V) :
    sibMajT G T b α δ d j i i' ≤
      Real.exp (2 * δ * rdCA d) *
        ((d : ℝ) * Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ 1 * 2) ^ 2 *
          Real.sqrt (2 * CI) * Kp) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ0.le j
  have hβ2 := rdn_term_beta_le (d := d) hδ0.le j
  have hβ20 : 0 ≤ (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) := by
    have := (rd_eps_facts hδ0.le j).2.1; have := one_le_rdCA d; positivity
  set K0 := (d : ℝ) *
    Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ 1 * 2) ^ 2 *
      Real.sqrt (2 * CI) * Kp
  have hKp0 : 0 ≤ Kp := le_trans (by simp) (hKp 0)
  have hK0 : 0 ≤ K0 := by positivity
  have hrec : ∀ r ∈ (rdM G T b δ j).recs (j + 1),
      (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * d *
        ∑ m ∈ range (Fintype.card V + 1),
          (sibBtT G T b α δ d j r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
            (sibBtT G T b α δ d j r)ᵀ) i i' ≤ Real.exp (2 * δ * rdCA d) * K0 := by
    intro r hr
    have hlen : r.length = j + 1 := SCClock.ClockData.length_of_mem_recs hr
    have hmom := rdn_term_momJ_le (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
      (by omega) hdeg hb hα hδ0 hδ1 hcI hCI hI 0 (by simpa using hα12) hKp r hlen i i'
    have hBt_eq : rdn_term_Bt G T b α δ d j
        (fun q => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) * ((q.2 : ℝ) + 2) ^ 0) r =
        sibBtT G T b α δ d j r := by
      unfold sibBtT
      congr 1; funext q; simp
    rw [hBt_eq] at hmom
    have hsum_eq : (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1),
        (sibBtT G T b α δ d j r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
          (sibBtT G T b α δ d j r)ᵀ) i i' ≤ K0 := by
      rw [mul_sum]
      refine le_trans (le_of_eq ?_) hmom
      refine sum_congr rfl fun m _ => by simp
    have hsum0 : 0 ≤ (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1),
        (sibBtT G T b α δ d j r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
          (sibBtT G T b α δ d j r)ᵀ) i i' := by
      refine mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun m _ => ?_)
      rw [bad_term_sibMajT_term_eq r hlen m i i']
      have hω0 : 0 ≤ max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) := by
        have := (rd_eps_facts hδ0.le j).2.1
        have := rdn_term_CA_nonneg d
        have : (0 : ℝ) ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
        positivity
      exact sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
          (sum_nonneg fun z _ => mul_nonneg (bad_term_armChainK_nonneg (fun v => (hb v).1) _ _ _ _ _)
            (bad_term_armChainK_nonneg (fun v => (hb v).1) _ _ _ _ _))
    rw [mul_assoc]
    exact mul_le_mul hβ2 hsum_eq hsum0 (Real.exp_pos _).le
  unfold sibMajT
  calc ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r * _
      ≤ ∑ r ∈ (rdM G T b δ j).recs (j + 1),
          (rdM G T b δ j).recordProb r * (Real.exp (2 * δ * rdCA d) * K0) :=
        sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left (hrec r hr) (SCClock.ClockData.recordProb_nonneg hM r)
    _ = (∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r) *
          (Real.exp (2 * δ * rdCA d) * K0) := (sum_mul _ _ _).symm
    _ = Real.exp (2 * δ * rdCA d) * K0 := by
        rw [SCClock.ClockData.sum_recordProb hM (j + 1), one_mul]

private lemma bad_term_prefix_bad_le {D₁ M : ℕ} {C_bad : ℝ} (hCb : 0 ≤ C_bad)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hαD : α * (((D₁ + M : ℕ) : ℝ) + 1) ≤ 1 / 2) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
      (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length *
        armFac C_bad D₁ σ * badTermP σ ^ M ≤
      C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (max 1 (lamc d) * rdn_term_CA d * C_bad)) := by
  set lam1 : ℝ := max 1 (lamc d) * rdn_term_CA d
  have hlam1 : 0 ≤ lam1 := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (rdn_term_CA_nonneg d)
  have hε0 : 0 ≤ epsJ δ (j + 1) := (rd_eps_facts hδ0.le j).2.1
  have hterm : ∀ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
      (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length *
        armFac C_bad D₁ σ * badTermP σ ^ M ≤
      C_bad * (σ.map (fun q => epsJ δ (j + 1) *
        ((lam1 * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := by
    intro σ _
    unfold armFac badTermP
    rw [pow_succ', ← rdn_term_prod_map_pow]
    have hmul : (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length *
        (C_bad * C_bad ^ σ.length * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod) *
        (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod =
        C_bad * (σ.map (fun q => epsJ δ (j + 1) *
          ((lam1 * C_bad) * (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)))).prod := by
      have h1 : ∀ c : ℝ, c ^ σ.length = (σ.map (fun _ => c)).prod := fun c =>
        (rdn_term_prod_map_const c σ).symm
      have heq : (σ.map (fun q => epsJ δ (j + 1) *
            ((lam1 * C_bad) * (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)))).prod =
          (epsJ δ (j + 1) * (lam1 * C_bad)) ^ σ.length *
            ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod) := by
        have hstep : (σ.map (fun q => (epsJ δ (j + 1) * (lam1 * C_bad)) *
              (((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M))).prod =
            (σ.map (fun _ => epsJ δ (j + 1) * (lam1 * C_bad))).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)).prod :=
          List.prod_map_mul
        have hstep2 : (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁ * ((q.2 : ℝ) + 2) ^ M)).prod =
            (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
              (σ.map (fun q => ((q.2 : ℝ) + 2) ^ M)).prod :=
          List.prod_map_mul
        rw [← rdn_term_prod_map_const, ← hstep2, ← hstep]
        congr 1; refine List.map_congr_left fun q _ => by ring
      have hlam_eq : max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) = epsJ δ (j + 1) * lam1 := by
        simp only [lam1]; ring
      rw [heq, hlam_eq, mul_pow, mul_pow, mul_pow]
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have hprod_le : ∀ (L : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ),
        (∀ q, 0 ≤ f q) → (∀ q, f q ≤ g q) → (L.map f).prod ≤ (L.map g).prod := by
      intro L f g hf hfg
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        exact mul_le_mul (hfg a) ih (rdn_term_prod_nonneg f hf L) ((hf a).trans (hfg a))
    refine hprod_le σ _ _ (fun q => by positivity) (fun q => ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam1 hCb)) hε0
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) D₁) (by positivity)
  calc _ ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          C_bad * (σ.map (fun q => epsJ δ (j + 1) *
            ((lam1 * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := sum_le_sum hterm
    _ = C_bad * ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
          (σ.map (fun q => epsJ δ (j + 1) *
            ((lam1 * C_bad) * ((q.2 : ℝ) + 2) ^ (D₁ + M)))).prod := (mul_sum _ _ _).symm
    _ ≤ C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (lam1 * C_bad)) :=
        mul_le_mul_of_nonneg_left
          (rdn_lls_prefix_le hα hδ0 hδ1 hαD (mul_nonneg hlam1 hCb) j (j + 1) le_rfl) hCb

private lemma bad_term_prefix_max_le {C_max : ℝ} (hCm : 0 ≤ C_max)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα1 : α * (((1 : ℕ) : ℝ) + 1) ≤ 1 / 2) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) (j + 1),
      (max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) ^ σ.length *
        C_max ^ (σ.length + 1) * badTermP σ ≤
      C_max * Real.exp (2 * 3 ^ 2 * (max 1 (lamc d) * rdn_term_CA d * C_max)) := by
  have h := bad_term_prefix_bad_le (α := α) (δ := δ) (d := d) (j := j) (D₁ := 0) (M := 1)
    hCm hα hδ0 hδ1 (by simpa using hα1)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun σ _ => ?_
  unfold armFac
  simp

end expand

/-! ## §4. Unified instance bound for `sibMajT - sibMajTgg` -/

section instance_bound

open Classical in
private lemma bad_term_instance_bound {d : ℕ} (hd : 2 ≤ d)
    {c_bad C_bad c_max C_max cI CI Kp c_cyc K_expA K_expB : ℝ}
    {D₁ C₁ D D' D₂ D₄ K_cut : ℕ}
    (hc_bad : 0 < c_bad) (hC_bad : 0 ≤ C_bad) (hc_max : 0 < c_max) (hC_max : 0 ≤ C_max)
    (hcI : 0 < cI) (hCI : 0 ≤ CI) (hc_cyc : 0 < c_cyc)
    (hK_expA : 0 ≤ K_expA) (hK_expB : 0 ≤ K_expB) (hK_cut : 1 ≤ K_cut)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hαD : α * (((D₁ + (D₂ + D₄ + 3) : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hExpA : ∀ N : ℕ, ∑ b ∈ range N, ((2 : ℝ) ^ b) ^ (D₂ + D₄ + 3) *
      Real.exp (-(c_bad * δ * (2 : ℝ) ^ b)) ≤ K_expA)
    (hExpB : ∀ N : ℕ, ∑ b ∈ range N, ((2 : ℝ) ^ b) ^ 2 *
      Real.exp (-(c_max * δ * (2 : ℝ) ^ b)) ≤ K_expB)
    (hKp : ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) ^ 0 * Real.exp (-(cI * δ / 2 * m)) ≤ Kp)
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
    (hbad_i : ∀ σ : List (ℕ × ℕ), ShapeOK (j + 1) σ → ∀ (s : ℕ) (keep : ℕ → V → Prop),
      ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
          ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armBadOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤
        armFac C_bad D₁ σ * Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) (j + 1) * s)) *
          ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' i (armSz σ s))
    (hbad_i' : ∀ σ : List (ℕ × ℕ), ShapeOK (j + 1) σ → ∀ (s : ℕ) (keep : ℕ → V → Prop),
      ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
          ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armBadOne G T b δ d j C₁ D D' (keep m) σ m r i' z ≤
        armFac C_bad D₁ σ * Real.exp (-(c_bad * SCClock.gridT (epsJ δ (j + 1)) (j + 1) * s)) *
          ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' i' (armSz σ s))
    (hmax : ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs (j + 1) → ∀ (keep : ℕ → V → Prop) (u z : V),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) u w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          C_max ^ (σ.length + 1) *
            Real.exp (-(c_max * SCClock.gridT (epsJ δ (j + 1)) (j + 1) * s)) * s)
    (hsumm_i : Summable (fun n : ℕ =>
      if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i n else 0))
    (hsumm_i' : Summable (fun n : ℕ =>
      if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n else 0)) :
    |sibMajT G T b α δ d j i i' - sibMajTgg G T b α δ d j C₁ D D' i i'| ≤
      max (Real.exp (2 * δ * rdCA d) *
          ((d : ℝ) * Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ 1 * 2) ^ 2 *
            Real.sqrt (2 * CI) * Kp)) 0 / c_cyc * cycleSum G d v +
      (K_cut : ℝ)⁻¹ *
        (Real.exp (2 * δ * rdCA d) * (d : ℝ) * 4 ^ (D₂ + D₄ + 4) * K_expA *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) *
            (max 1 (lamc d) * rdn_term_CA d * C_bad))) *
          (C_max * Real.exp (2 * 3 ^ 2 * (max 1 (lamc d) * rdn_term_CA d * C_max)))) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i n else 0) +
      (K_cut : ℝ)⁻¹ *
        (Real.exp (2 * δ * rdCA d) * (d : ℝ) * 4 ^ (D₂ + D₄ + 4) * K_expB *
          (C_max * Real.exp (2 * 3 ^ 2 * (max 1 (lamc d) * rdn_term_CA d * C_max))) *
          (C_bad * Real.exp (2 * 3 ^ (D₁ + (D₂ + D₄ + 3) + 1) *
            (max 1 (lamc d) * rdn_term_CA d * C_bad)))) *
        ∑' n : ℕ, (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n else 0) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hgrid : SCClock.gridT (epsJ δ (j + 1)) (j + 1) = δ := (rd_eps_facts hδ0.le j).1
  set M := D₂ + D₄ + 3
  set R := (rdM G T b δ j).recs (j + 1)
  set S := rdnLSel (rdnLF δ j α) (j + 1)
  set ω : ℝ := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  set β₂ : ℝ := (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1))
  set Eβ : ℝ := Real.exp (2 * δ * rdCA d)
  set KbadP : ℝ := C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (max 1 (lamc d) * rdn_term_CA d * C_bad))
  set KmaxP : ℝ := C_max * Real.exp (2 * 3 ^ 2 * (max 1 (lamc d) * rdn_term_CA d * C_max))
  set KT : ℝ := Eβ * ((d : ℝ) *
    Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ 1 * 2) ^ 2 *
      Real.sqrt (2 * CI) * Kp)
  have hω0 : 0 ≤ ω := by
    have := (rd_eps_facts hδ0.le j).2.1; have := rdn_term_CA_nonneg d
    have : (0 : ℝ) ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hβ₂0 : 0 ≤ β₂ := by
    have := (rd_eps_facts hδ0.le j).2.1; have := one_le_rdCA d; positivity
  have hβ₂_le : β₂ ≤ Eβ := rdn_term_beta_le hδ0.le j
  have hP0 : ∀ r, 0 ≤ (rdM G T b δ j).recordProb r :=
    fun r => SCClock.ClockData.recordProb_nonneg hM r
  have hα1 : α * (((1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hle : (((1 : ℕ) : ℝ) + 1) ≤ (((D₁ + M : ℕ) : ℝ) + 1) := by
      have : 1 ≤ D₁ + M := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    exact (mul_le_mul_of_nonneg_left hle hα.le).trans hαD
  have hα12 : α ≤ 1 / 2 := by linarith [hα1]
  -- Shorthands for the arm kernels
  let K₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m r z => rdChainK G d (armChain G T b δ j σ₁ r m) i z
  let K₂ : List (ℕ × ℕ) → List (Finset V) → V → ℝ :=
    fun σ₂ r z => rdChainK G d (armChain G T b δ j σ₂ r 0) i' z
  let G₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z
  let G₂ : List (ℕ × ℕ) → List (Finset V) → V → ℝ :=
    fun σ₂ r z => armGoodOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r i' z
  let B₁ : List (ℕ × ℕ) → ℕ → List (Finset V) → V → ℝ :=
    fun σ₁ m r z => armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₁ m r i z
  let B₂ : List (ℕ × ℕ) → List (Finset V) → V → ℝ :=
    fun σ₂ r z => armBadOne G T b δ d j C₁ D D' (fun _ => True) σ₂ 0 r i' z
  let blk : ℕ → Finset ℕ := fun bv => (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ bv)
  let InBnd : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop :=
    fun bv σ₁ σ₂ => armSz σ₁ (2 ^ bv) < K_cut ∧ armSz σ₂ 1 < K_cut
  let termDiff : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℝ := fun bv σ₁ σ₂ =>
    β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
      ∑ r ∈ R, (rdM G T b δ j).recordProb r *
        ∑ m ∈ blk bv, ∑ z, (K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z)
  have hKG_nonneg : ∀ σ₁ σ₂ m r z, 0 ≤ K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z := by
    intro σ₁ σ₂ m r z
    have e1 := bad_term_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₁ m r i z
    have e2 := bad_term_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₂ 0 r i' z
    have hg1 := bad_term_armGoodOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m r i z
    have hb1 := bad_term_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m r i z
    have hg2 := bad_term_armGoodOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ 0 r i' z
    have hb2 := bad_term_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ 0 r i' z
    change G₁ σ₁ m r z + B₁ σ₁ m r z = K₁ σ₁ m r z at e1
    change G₂ σ₂ r z + B₂ σ₂ r z = K₂ σ₂ r z at e2
    change 0 ≤ G₁ σ₁ m r z at hg1
    change 0 ≤ G₂ σ₂ r z at hg2
    change 0 ≤ B₁ σ₁ m r z at hb1
    change 0 ≤ B₂ σ₂ r z at hb2
    rw [← e1, ← e2]
    nlinarith [mul_nonneg hg1 hb2, mul_nonneg hb1 hg2, mul_nonneg hb1 hb2]
  have hKG_le : ∀ σ₁ σ₂ m r z,
      K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z ≤
        B₁ σ₁ m r z * K₂ σ₂ r z + K₁ σ₁ m r z * B₂ σ₂ r z := by
    intro σ₁ σ₂ m r z
    have e1 := bad_term_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₁ m r i z
    have e2 := bad_term_armGood_add_bad_true (G := G) (T := T) (b := b) (δ := δ) (d := d) (j := j)
      C₁ D D' σ₂ 0 r i' z
    have hb1 := bad_term_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₁ m r i z
    have hb2 := bad_term_armBadOne_nonneg (G := G) (T := T) (δ := δ) (d := d) (j := j) hb0 C₁ D D'
      (fun _ => True) σ₂ 0 r i' z
    change G₁ σ₁ m r z + B₁ σ₁ m r z = K₁ σ₁ m r z at e1
    change G₂ σ₂ r z + B₂ σ₂ r z = K₂ σ₂ r z at e2
    change 0 ≤ B₁ σ₁ m r z at hb1
    change 0 ≤ B₂ σ₂ r z at hb2
    rw [← e1, ← e2]
    nlinarith [mul_nonneg hb1 hb2]
  have htd_nonneg : ∀ bv σ₁ σ₂, 0 ≤ termDiff bv σ₁ σ₂ := fun bv σ₁ σ₂ =>
    mul_nonneg (mul_nonneg (mul_nonneg hβ₂0 (Nat.cast_nonneg d))
      (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _)))
      (sum_nonneg fun r _ => mul_nonneg (hP0 r)
        (sum_nonneg fun m _ => sum_nonneg fun z _ => hKG_nonneg σ₁ σ₂ m r z))
  -- Exact identity for `sibMajT - sibMajTgg`
  have hdiff_eq : sibMajT G T b α δ d j i i' - sibMajTgg G T b α δ d j C₁ D D' i i' =
      ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, termDiff bv σ₁ σ₂ := by
    have hT_eq : sibMajT G T b α δ d j i i' =
        ∑ r ∈ R, (rdM G T b δ j).recordProb r *
          (β₂ * (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
            ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, K₁ σ₁ m r z * K₂ σ₂ r z) := by
      unfold sibMajT
      refine sum_congr rfl fun r hr => ?_
      have hlen : r.length = j + 1 := SCClock.ClockData.length_of_mem_recs hr
      congr 2
      refine sum_congr rfl fun m _ => ?_
      exact bad_term_sibMajT_term_eq r hlen m i i'
    rw [hT_eq]
    unfold sibMajTgg
    rw [← sum_sub_distrib]
    have hsub_r : ∀ r ∈ R,
        (rdM G T b δ j).recordProb r *
          (β₂ * (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
            ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, K₁ σ₁ m r z * K₂ σ₂ r z) -
        (rdM G T b δ j).recordProb r *
          (β₂ * (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
            ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, G₁ σ₁ m r z * G₂ σ₂ r z) =
        ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
          β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
            ((rdM G T b δ j).recordProb r *
              ∑ m ∈ blk bv, ∑ z, (K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z)) := by
      intro r _
      rw [← mul_sub, ← mul_sub, ← sum_sub_distrib]
      have hinner : ∀ m,
          (∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, K₁ σ₁ m r z * K₂ σ₂ r z) -
          (∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length * ∑ z, G₁ σ₁ m r z * G₂ σ₂ r z) =
          ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ω ^ σ₁.length * ω ^ σ₂.length *
            ∑ z, (K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z) := by
        intro m
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [← mul_sub, ← sum_sub_distrib]
      simp_rw [hinner]
      rw [bad_term_sum_range_dyadic (V := V)]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun bv _ => ?_
      rw [Finset.sum_comm]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_comm]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun σ₂ _ => ?_
      rw [← mul_sum]
      ring
    rw [sum_congr rfl hsub_r]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun bv _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₂ _ => ?_
    simp only [termDiff, mul_sum]
  -- Split into bounded and tail parts
  set Qbnd := ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
    if InBnd bv σ₁ σ₂ then termDiff bv σ₁ σ₂ else 0
  set Qtail := ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
    if ¬ InBnd bv σ₁ σ₂ then termDiff bv σ₁ σ₂ else 0
  have hQbnd0 : 0 ≤ Qbnd :=
    sum_nonneg fun bv _ => sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ => by
      split_ifs; exact htd_nonneg bv σ₁ σ₂; exact le_rfl
  have hQtail0 : 0 ≤ Qtail :=
    sum_nonneg fun bv _ => sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ => by
      by_cases h : ¬ InBnd bv σ₁ σ₂
      · rw [if_pos h]; exact htd_nonneg bv σ₁ σ₂
      · rw [if_neg h]
  have hsplit : sibMajT G T b α δ d j i i' - sibMajTgg G T b α δ d j C₁ D D' i i' =
      Qbnd + Qtail := by
    rw [hdiff_eq]
    simp only [Qbnd, Qtail, ← sum_add_distrib]
    refine sum_congr rfl fun bv _ => sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => ?_
    by_cases h : InBnd bv σ₁ σ₂ <;> simp [h]
  have hgg0 : 0 ≤ sibMajTgg G T b α δ d j C₁ D D' i i' := by
    unfold sibMajTgg
    refine sum_nonneg fun r _ => mul_nonneg (hP0 r) (mul_nonneg (mul_nonneg hβ₂0 (Nat.cast_nonneg d))
      (sum_nonneg fun m _ => sum_nonneg fun σ₁ _ => sum_nonneg fun σ₂ _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
          (sum_nonneg fun z _ => mul_nonneg
            (bad_term_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
            (bad_term_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _))))
  -- Step 1: Bound `Qbnd` via `hcyc` and `bad_term_sibMajT_le_KT`
  have hQbnd_le_KT : Qbnd ≤ KT := by
    have h1 : Qbnd ≤ sibMajT G T b α δ d j i i' := by linarith [hsplit, hQtail0, hgg0]
    exact h1.trans (bad_term_sibMajT_le_KT hd hdeg hb hα hα12 hδ0 hδ1 hcI hCI hI hKp i i')
  have hQbnd_walk : Qbnd ≠ 0 → ∃ p : (restr G T).Walk i i', p.length ≤ 2 * K_cut := by
    intro hne0
    obtain ⟨bv, hbv, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    obtain ⟨σ₁, hσ₁, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨σ₂, hσ₂, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hIn : InBnd bv σ₁ σ₂ := by
      by_contra hnot; rw [if_neg hnot] at h3; exact h3 rfl
    rw [if_pos hIn] at h3
    have h4 : ∑ r ∈ R, (rdM G T b δ j).recordProb r *
        ∑ m ∈ blk bv, ∑ z, (K₁ σ₁ m r z * K₂ σ₂ r z - G₁ σ₁ m r z * G₂ σ₂ r z) ≠ 0 :=
      right_ne_zero_of_mul h3
    obtain ⟨r, -, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
    obtain ⟨m, hm, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h5)
    have hKsum_ne : ∑ z, K₁ σ₁ m r z * K₂ σ₂ r z ≠ 0 := by
      intro hzero
      apply h6
      refine sum_eq_zero fun z _ => ?_
      have hK0 : ∀ z, 0 ≤ K₁ σ₁ m r z * K₂ σ₂ r z := fun z =>
        mul_nonneg (bad_term_armChainK_nonneg hb0 _ _ _ _ _)
          (bad_term_armChainK_nonneg hb0 _ _ _ _ _)
      have hKz : K₁ σ₁ m r z * K₂ σ₂ r z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hK0 z).1 hzero z (mem_univ z)
      have hG0 : 0 ≤ G₁ σ₁ m r z * G₂ σ₂ r z :=
        mul_nonneg (bad_term_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
          (bad_term_armGoodOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
      have hdiff0 := hKG_nonneg σ₁ σ₂ m r z
      linarith
    obtain ⟨p, hp⟩ := sib_matched_walk T d (armChain G T b δ j σ₁ r m)
      (armChain G T b δ j σ₂ r 0) (bad_term_armChain_ok σ₁ r m) (bad_term_armChain_ok σ₂ r 0)
      i i' hKsum_ne
    refine ⟨p, ?_⟩
    rw [hp, bad_term_armChain_sum_snd, bad_term_armChain_sum_snd]
    have hm_lt : m < 2 * 2 ^ bv := bad_term_dyScale_lt (mem_filter.1 hm).2
    have hsz1 : (σ₁.map Prod.snd).sum + 2 * 2 ^ bv ≤ armSz σ₁ (2 ^ bv) := by unfold armSz; omega
    have hsz2 : (σ₂.map Prod.snd).sum ≤ armSz σ₂ 1 := by unfold armSz; omega
    have hIn1 : armSz σ₁ (2 ^ bv) < K_cut := hIn.1
    have hIn2 : armSz σ₂ 1 < K_cut := hIn.2
    omega
  have hQbnd_bd : Qbnd ≤ max KT 0 / c_cyc * cycleSum G d v :=
    hcyc Qbnd KT hQbnd_le_KT hQbnd_walk
  -- Step 2: Bound `Qtail` by `QtailA + QtailB`
  let QtailA := ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
    if ¬ InBnd bv σ₁ σ₂ then
      β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
        ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ m ∈ blk bv, ∑ z, B₁ σ₁ m r z * K₂ σ₂ r z
    else 0
  let QtailB := ∑ bv ∈ range (Fintype.card V + 1), ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
    if ¬ InBnd bv σ₁ σ₂ then
      β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
        ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ m ∈ blk bv, ∑ z, K₁ σ₁ m r z * B₂ σ₂ r z
    else 0
  have hQtail_le : Qtail ≤ QtailA + QtailB := by
    simp only [Qtail, QtailA, QtailB, ← sum_add_distrib]
    refine sum_le_sum fun bv _ => sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ => ?_
    by_cases h : ¬ InBnd bv σ₁ σ₂
    · simp only [if_pos h, termDiff, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg hβ₂0 (Nat.cast_nonneg d))
          (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _)))
      rw [← sum_add_distrib]
      refine sum_le_sum fun r _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hP0 r)
      rw [← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun z _ => hKG_le σ₁ σ₂ m r z
    · simp [if_neg h]
  -- Helper: `ArmMax` for `K₂ σ₂ r z` (m = 0, s = 1)
  have hK2_max : ∀ σ₂ r, r ∈ R → ∀ z, K₂ σ₂ r z ≤ C_max ^ (σ₂.length + 1) := by
    intro σ₂ r hr z
    have h := hmax σ₂ 1 r hr (fun m _ => m = 0) i' z
    rw [hgrid] at h
    have h0mem : 0 ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 1) := by
      simp [dyScale]
    have hK2_le : K₂ σ₂ r z ≤ C_max ^ (σ₂.length + 1) *
        Real.exp (-(c_max * δ * ((1 : ℕ) : ℝ))) * ((1 : ℕ) : ℝ) := by
      refine le_trans (le_of_eq ?_) h
      symm
      rw [Finset.sum_eq_single 0]
      · simp only [if_true]
        change (rdChainK G d (rdnLCh G T b δ j r σ₂) *
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) 0) i' z = K₂ σ₂ r z
        simp only [K₂, armChain, rdn_lls_chainK_append_single]
      · intro m _ hm0
        simp [hm0]
      · intro h0; exact absurd h0mem h0
    have hexp1 : Real.exp (-(c_max * δ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc K₂ σ₂ r z ≤ C_max ^ (σ₂.length + 1) * Real.exp (-(c_max * δ * ((1 : ℕ) : ℝ))) *
          ((1 : ℕ) : ℝ) := hK2_le
      _ = C_max ^ (σ₂.length + 1) * Real.exp (-(c_max * δ)) := by simp
      _ ≤ C_max ^ (σ₂.length + 1) * 1 := mul_le_mul_of_nonneg_left hexp1 (pow_nonneg hC_max _)
      _ = C_max ^ (σ₂.length + 1) := mul_one _
  -- Helper: `ArmMax` for `∑ m ∈ blk bv, K₁ σ₁ m r z`
  have hK1_max : ∀ bv σ₁ r, r ∈ R → ∀ z,
      ∑ m ∈ blk bv, K₁ σ₁ m r z ≤
        C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * (2 : ℝ) ^ bv := by
    intro bv σ₁ r hr z
    have h := hmax σ₁ (2 ^ bv) r hr (fun _ _ => True) i z
    rw [hgrid] at h
    have hLHS : ∑ m ∈ blk bv, ∑ w,
        rdChainK G d (rdnLCh G T b δ j r σ₁) i w *
          (if True then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) =
        ∑ m ∈ blk bv, K₁ σ₁ m r z := by
      refine sum_congr rfl fun m _ => ?_
      simp only [if_true]
      change (rdChainK G d (rdnLCh G T b δ j r σ₁) *
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m) i z = K₁ σ₁ m r z
      simp only [K₁, armChain, rdn_lls_chainK_append_single]
    rw [← hLHS]
    simpa [Nat.cast_pow] using h
  -- Helper: `ArmBad` for `B₂` (m = 0, s = 1)
  have hB2_bad : ∀ σ₂ ∈ S,
      ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ z, B₂ σ₂ r z ≤
        armFac C_bad D₁ σ₂ * ((armSz σ₂ 1 : ℕ) : ℝ) ^ D₂ *
          armCost G T d C₁ D D' i' (armSz σ₂ 1) := by
    intro σ₂ hσ₂
    have h := hbad_i' σ₂ (bad_term_rdnLSel_shapeOK _ _ hσ₂) 1 (fun m _ => m = 0)
    rw [hgrid] at h
    have h0mem : 0 ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 1) := by
      simp [dyScale]
    have hLHS : ∀ r z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 1),
        armBadOne G T b δ d j C₁ D D' (fun _ => m = 0) σ₂ m r i' z = B₂ σ₂ r z := by
      intro r z
      rw [Finset.sum_eq_single 0]
      · unfold armBadOne armSumK
        change (((armPaths (armChain G T b δ j σ₂ r 0) i' z).filter _).map _).sum =
          (((armPaths (armChain G T b δ j σ₂ r 0) i' z).filter _).map _).sum
        congr 2
        exact List.filter_congr fun ps _ => by simp
      · intro m _ hm0
        unfold armBadOne armSumK
        rw [List.filter_eq_nil_iff.2 (fun ps _ => by simp [hm0])]
        simp
      · intro h0; exact absurd h0mem h0
    simp_rw [hLHS] at h
    have hexp1 : Real.exp (-(c_bad * δ * ((1 : ℕ) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; simp; positivity
    have hfac0 : 0 ≤ armFac C_bad D₁ σ₂ := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) σ₂)
    have hcost0 : 0 ≤ armCost G T d C₁ D D' i' (armSz σ₂ 1) :=
      bad_term_armCost_nonneg G T hd1 hdeg C₁ D D' i' _
    refine h.trans ?_
    have h1 : armFac C_bad D₁ σ₂ * Real.exp (-(c_bad * δ * ((1 : ℕ) : ℝ))) ≤
        armFac C_bad D₁ σ₂ := by
      calc _ ≤ armFac C_bad D₁ σ₂ * 1 := mul_le_mul_of_nonneg_left hexp1 hfac0
        _ = armFac C_bad D₁ σ₂ := mul_one _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) hcost0
  -- Step 2A: Bound `QtailA`
  set I := (range (Fintype.card V + 1) ×ˢ S) ×ˢ S
  let fA : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) → ℝ := fun x =>
    (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
      (((2 : ℝ) ^ x.1.1) ^ M * Real.exp (-(c_bad * δ * (2 : ℝ) ^ x.1.1))) *
      (ω ^ x.1.2.length * armFac C_bad D₁ x.1.2 * badTermP x.1.2 ^ M) *
      (ω ^ x.2.length * C_max ^ (x.2.length + 1) * badTermP x.2)
  have hfA0 : ∀ x ∈ I, 0 ≤ fA x := by
    intro x _
    have hfac0 : 0 ≤ armFac C_bad D₁ x.1.2 := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
    have hP1 : 0 ≤ badTermP x.1.2 := le_trans zero_le_one (bad_term_P_ge_one _)
    have hP2 : 0 ≤ badTermP x.2 := le_trans zero_le_one (bad_term_P_ge_one _)
    positivity
  have hfA_sum : ∑ x ∈ I, fA x ≤
      (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expA * KbadP * KmaxP) := by
    have hprod_sum : ∑ x ∈ I, fA x =
        (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
          (∑ bv ∈ range (Fintype.card V + 1),
            ((2 : ℝ) ^ bv) ^ M * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv))) *
          (∑ σ₁ ∈ S, ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badTermP σ₁ ^ M) *
          (∑ σ₂ ∈ S, ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badTermP σ₂) := by
      simp only [I, fA, Finset.sum_product]
      simp_rw [← mul_sum, ← sum_mul]
      congr 1
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum]
    rw [hprod_sum]
    have h1 := hExpA (Fintype.card V + 1)
    have h2 := bad_term_prefix_bad_le (α := α) (δ := δ) (d := d)
      (j := j) (D₁ := D₁) (M := M) hC_bad hα hδ0 hδ1 hαD
    have h3 := bad_term_prefix_max_le (α := α) (δ := δ) (d := d)
      (j := j) hC_max hα hδ0 hδ1 hα1
    have hs1 : 0 ≤ ∑ bv ∈ range (Fintype.card V + 1),
        ((2 : ℝ) ^ bv) ^ M * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) :=
      sum_nonneg fun _ _ => by positivity
    have hs2 : 0 ≤ ∑ σ₁ ∈ S, ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badTermP σ₁ ^ M :=
      sum_nonneg fun σ₁ _ => by
        unfold armFac
        have := le_trans zero_le_one (bad_term_P_ge_one σ₁)
        exact mul_nonneg (mul_nonneg (pow_nonneg hω0 _)
          (mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)))
          (pow_nonneg this _)
    have hs3 : 0 ≤ ∑ σ₂ ∈ S, ω ^ σ₂.length * C_max ^ (σ₂.length + 1) * badTermP σ₂ :=
      sum_nonneg fun σ₂ _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hC_max _))
          (le_trans zero_le_one (bad_term_P_ge_one σ₂))
    have hc0 : 0 ≤ (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) := by positivity
    have hKbadP0 : 0 ≤ KbadP := by positivity
    have h12 : (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
        (∑ bv ∈ range (Fintype.card V + 1),
          ((2 : ℝ) ^ bv) ^ M * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv))) *
        (∑ σ₁ ∈ S, ω ^ σ₁.length * armFac C_bad D₁ σ₁ * badTermP σ₁ ^ M) ≤
        (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) * K_expA * KbadP :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hc0) h2 hs2 (mul_nonneg hc0 hK_expA)
    calc _ ≤ (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) * K_expA * KbadP * KmaxP :=
          mul_le_mul h12 h3 hs3 (mul_nonneg (mul_nonneg hc0 hK_expA) hKbadP0)
      _ = _ := by ring
  let gA : ℕ → ℝ := fun n => ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i n
  have hgA0 : ∀ n, 0 ≤ gA n := fun n =>
    mul_nonneg (by positivity) (bad_term_armCost_nonneg G T hd1 hdeg C₁ D D' i n)
  have hQtailA_pt : ∀ x ∈ I,
      (if ¬ InBnd x.1.1 x.1.2 x.2 then
        β₂ * (d : ℝ) * (ω ^ x.1.2.length * ω ^ x.2.length) *
          ∑ r ∈ R, (rdM G T b δ j).recordProb r *
            ∑ m ∈ blk x.1.1, ∑ z, B₁ x.1.2 m r z * K₂ x.2 r z
      else 0) ≤ fA x * gA (armSz x.1.2 (2 ^ x.1.1)) := by
    intro ⟨⟨bv, σ₁⟩, σ₂⟩ hx
    have hσ₁ : σ₁ ∈ S := (mem_product.1 (mem_product.1 hx).1).2
    by_cases hnot : ¬ InBnd bv σ₁ σ₂
    · rw [if_pos hnot]
      set S₁ := armSz σ₁ (2 ^ bv)
      set S₂ := armSz σ₂ 1
      have hS₁2 : 2 ≤ S₁ := bad_term_armSz_ge_two _ _
      have hS₂2 : 2 ≤ S₂ := bad_term_armSz_ge_two _ _
      have hS₁pos : (0 : ℝ) < S₁ := by exact_mod_cast (by omega : 0 < S₁)
      -- Pull out `K₂ ≤ C_max^(|σ₂|+1)` and apply `hbad_i`
      have hrec_le : ∑ r ∈ R, (rdM G T b δ j).recordProb r *
            ∑ m ∈ blk bv, ∑ z, B₁ σ₁ m r z * K₂ σ₂ r z ≤
          C_max ^ (σ₂.length + 1) *
            (armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
              (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' i S₁) := by
        have hstep1 : ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk bv, ∑ z, B₁ σ₁ m r z * K₂ σ₂ r z ≤
            C_max ^ (σ₂.length + 1) *
              ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ z, ∑ m ∈ blk bv, B₁ σ₁ m r z := by
          rw [mul_sum]
          refine sum_le_sum fun r hr => ?_
          rw [← mul_assoc, mul_comm (C_max ^ (σ₂.length + 1)), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hP0 r)
          rw [Finset.sum_comm, mul_comm (C_max ^ (σ₂.length + 1))]
          refine (sum_le_sum fun z _ => ?_).trans (le_of_eq (sum_mul _ _ _).symm)
          exact sib_sum_le_rowsum_max (blk bv)
            (fun m _ => bad_term_armBadOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
            (fun _ _ => hK2_max σ₂ r hr z)
        have hstep2 := hbad_i σ₁ (bad_term_rdnLSel_shapeOK _ _ hσ₁) (2 ^ bv) (fun _ _ => True)
        rw [hgrid] at hstep2
        have hstep2' : ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ z, ∑ m ∈ blk bv, B₁ σ₁ m r z ≤
            armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
              (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' i S₁ := by
          simpa [Nat.cast_pow] using hstep2
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2' (pow_nonneg hC_max _))
      -- Bound `(S₁ : ℝ) ^ D₂` using the tail factor `1 ≤ K_cut⁻¹ * S₁ * S₂`
      have htail1 := bad_term_tail_factor_le hK_cut hS₁2 hS₂2 hnot
      have hS₁_pow : (S₁ : ℝ) ^ D₂ ≤
          (K_cut : ℝ)⁻¹ * ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
            (4 ^ (M + 1) * badTermP σ₁ ^ M * ((2 : ℝ) ^ bv) ^ M * badTermP σ₂) := by
        have hS₁_le := bad_term_armSz_pow_le σ₁ bv
        have hS₂_le := bad_term_armSz_one_le σ₂
        have hM_eq : (S₁ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ)) =
            ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ * ((S₁ : ℝ) ^ M * (S₂ : ℝ)) := by
          have hne0 : (S₁ : ℝ) ^ (D₄ + 2) ≠ 0 := pow_ne_zero _ hS₁pos.ne'
          have hpow : (S₁ : ℝ) ^ M = (S₁ : ℝ) ^ (D₄ + 2) * (S₁ : ℝ) ^ (D₂ + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, pow_succ (S₁ : ℝ) D₂]
          field_simp [hne0]
        have hSM : (S₁ : ℝ) ^ M * (S₂ : ℝ) ≤
            4 ^ (M + 1) * badTermP σ₁ ^ M * ((2 : ℝ) ^ bv) ^ M * badTermP σ₂ := by
          have h1 : (S₁ : ℝ) ^ M ≤ (4 * badTermP σ₁ * (2 : ℝ) ^ bv) ^ M :=
            pow_le_pow_left₀ hS₁pos.le hS₁_le M
          have h2 : (4 * badTermP σ₁ * (2 : ℝ) ^ bv) ^ M * (4 * badTermP σ₂) =
              4 ^ (M + 1) * badTermP σ₁ ^ M * ((2 : ℝ) ^ bv) ^ M * badTermP σ₂ := by
            rw [mul_pow, mul_pow, pow_succ]; ring
          rw [← h2]
          exact mul_le_mul h1 hS₂_le (Nat.cast_nonneg _) (by
            have := le_trans zero_le_one (bad_term_P_ge_one σ₁); positivity)
        calc (S₁ : ℝ) ^ D₂ ≤ (S₁ : ℝ) ^ D₂ * ((K_cut : ℝ)⁻¹ * (S₁ : ℝ) * (S₂ : ℝ)) :=
              le_mul_of_one_le_right (by positivity) htail1
          _ = (K_cut : ℝ)⁻¹ * ((S₁ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ))) := by ring
          _ = (K_cut : ℝ)⁻¹ * (((S₁ : ℝ) ^ (D₄ + 2))⁻¹ * ((S₁ : ℝ) ^ M * (S₂ : ℝ))) := by
              rw [hM_eq]
          _ ≤ (K_cut : ℝ)⁻¹ * (((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * badTermP σ₁ ^ M * ((2 : ℝ) ^ bv) ^ M * badTermP σ₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSM (by positivity))
                (by positivity)
          _ = _ := by ring
      have hfac0 : 0 ≤ armFac C_bad D₁ σ₁ := by
        unfold armFac
        exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
      have hcost0 : 0 ≤ armCost G T d C₁ D D' i S₁ :=
        bad_term_armCost_nonneg G T hd1 hdeg C₁ D D' i S₁
      have hpre0 : 0 ≤ β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) :=
        mul_nonneg (mul_nonneg hβ₂0 (Nat.cast_nonneg d))
          (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      have hpre_le : β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) ≤
          Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ₂_le (Nat.cast_nonneg d))
          (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      have hrhs0 : 0 ≤ C_max ^ (σ₂.length + 1) *
          (armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
            (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' i S₁) := by positivity
      calc β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
            ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk bv, ∑ z, B₁ σ₁ m r z * K₂ σ₂ r z
          ≤ β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
              (C_max ^ (σ₂.length + 1) *
                (armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
                  (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' i S₁)) :=
            mul_le_mul_of_nonneg_left hrec_le hpre0
        _ ≤ Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
              (C_max ^ (σ₂.length + 1) *
                (armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
                  (S₁ : ℝ) ^ D₂ * armCost G T d C₁ D D' i S₁)) :=
            mul_le_mul_of_nonneg_right hpre_le hrhs0
        _ = (Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₂.length + 1) *
              armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
              armCost G T d C₁ D D' i S₁) * (S₁ : ℝ) ^ D₂ := by ring
        _ ≤ (Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₂.length + 1) *
              armFac C_bad D₁ σ₁ * Real.exp (-(c_bad * δ * (2 : ℝ) ^ bv)) *
              armCost G T d C₁ D D' i S₁) *
              ((K_cut : ℝ)⁻¹ * ((S₁ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * badTermP σ₁ ^ M * ((2 : ℝ) ^ bv) ^ M * badTermP σ₂)) :=
            mul_le_mul_of_nonneg_left hS₁_pow (by positivity)
        _ = fA ((bv, σ₁), σ₂) * gA S₁ := by simp only [fA, gA]; ring
    · rw [if_neg hnot]
      exact mul_nonneg (hfA0 _ hx) (hgA0 _)
  have hQtailA_bd : QtailA ≤
      (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expA * KbadP * KmaxP) *
        ∑' n : ℕ, (if 2 ≤ n then gA n else 0) := by
    have hQtailA_eq : QtailA = ∑ x ∈ I,
        if ¬ InBnd x.1.1 x.1.2 x.2 then
          β₂ * (d : ℝ) * (ω ^ x.1.2.length * ω ^ x.2.length) *
            ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk x.1.1, ∑ z, B₁ x.1.2 m r z * K₂ x.2 r z
        else 0 := by
      simp only [QtailA, I, Finset.sum_product]
    rw [hQtailA_eq]
    calc _ ≤ ∑ x ∈ I, fA x * gA (armSz x.1.2 (2 ^ x.1.1)) := sum_le_sum hQtailA_pt
      _ ≤ _ := bad_term_sum_mul_le_tsum I (fun x => armSz x.1.2 (2 ^ x.1.1)) fA gA
          hfA0 hgA0 hfA_sum (fun x _ => bad_term_armSz_ge_two _ _) hsumm_i
  -- Step 2B: Bound `QtailB`
  let fB : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) → ℝ := fun x =>
    (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
      (((2 : ℝ) ^ x.1.1) ^ 2 * Real.exp (-(c_max * δ * (2 : ℝ) ^ x.1.1))) *
      (ω ^ x.1.2.length * C_max ^ (x.1.2.length + 1) * badTermP x.1.2) *
      (ω ^ x.2.length * armFac C_bad D₁ x.2 * badTermP x.2 ^ M)
  have hfB0 : ∀ x ∈ I, 0 ≤ fB x := by
    intro x _
    have hfac0 : 0 ≤ armFac C_bad D₁ x.2 := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
    have hP1 : 0 ≤ badTermP x.1.2 := le_trans zero_le_one (bad_term_P_ge_one _)
    have hP2 : 0 ≤ badTermP x.2 := le_trans zero_le_one (bad_term_P_ge_one _)
    positivity
  have hfB_sum : ∑ x ∈ I, fB x ≤
      (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expB * KmaxP * KbadP) := by
    have hprod_sum : ∑ x ∈ I, fB x =
        (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
          (∑ bv ∈ range (Fintype.card V + 1),
            ((2 : ℝ) ^ bv) ^ 2 * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv))) *
          (∑ σ₁ ∈ S, ω ^ σ₁.length * C_max ^ (σ₁.length + 1) * badTermP σ₁) *
          (∑ σ₂ ∈ S, ω ^ σ₂.length * armFac C_bad D₁ σ₂ * badTermP σ₂ ^ M) := by
      simp only [I, fB, Finset.sum_product]
      simp_rw [← mul_sum, ← sum_mul]
      congr 1
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum]
    rw [hprod_sum]
    have h1 := hExpB (Fintype.card V + 1)
    have h2 := bad_term_prefix_max_le (α := α) (δ := δ) (d := d)
      (j := j) hC_max hα hδ0 hδ1 hα1
    have h3 := bad_term_prefix_bad_le (α := α) (δ := δ) (d := d)
      (j := j) (D₁ := D₁) (M := M) hC_bad hα hδ0 hδ1 hαD
    have hs2 : 0 ≤ ∑ σ₁ ∈ S, ω ^ σ₁.length * C_max ^ (σ₁.length + 1) * badTermP σ₁ :=
      sum_nonneg fun σ₁ _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hC_max _))
          (le_trans zero_le_one (bad_term_P_ge_one σ₁))
    have hs3 : 0 ≤ ∑ σ₂ ∈ S, ω ^ σ₂.length * armFac C_bad D₁ σ₂ * badTermP σ₂ ^ M :=
      sum_nonneg fun σ₂ _ => by
        unfold armFac
        have := le_trans zero_le_one (bad_term_P_ge_one σ₂)
        exact mul_nonneg (mul_nonneg (pow_nonneg hω0 _)
          (mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)))
          (pow_nonneg this _)
    have hc0 : 0 ≤ (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) := by positivity
    have hKmaxP0 : 0 ≤ KmaxP := by positivity
    have h12 : (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) *
        (∑ bv ∈ range (Fintype.card V + 1),
          ((2 : ℝ) ^ bv) ^ 2 * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv))) *
        (∑ σ₁ ∈ S, ω ^ σ₁.length * C_max ^ (σ₁.length + 1) * badTermP σ₁) ≤
        (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) * K_expB * KmaxP :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hc0) h2 hs2 (mul_nonneg hc0 hK_expB)
    calc _ ≤ (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1)) * K_expB * KmaxP * KbadP :=
          mul_le_mul h12 h3 hs3 (mul_nonneg (mul_nonneg hc0 hK_expB) hKmaxP0)
      _ = _ := by ring
  let gB : ℕ → ℝ := fun n => ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G T d C₁ D D' i' n
  have hgB0 : ∀ n, 0 ≤ gB n := fun n =>
    mul_nonneg (by positivity) (bad_term_armCost_nonneg G T hd1 hdeg C₁ D D' i' n)
  have hQtailB_pt : ∀ x ∈ I,
      (if ¬ InBnd x.1.1 x.1.2 x.2 then
        β₂ * (d : ℝ) * (ω ^ x.1.2.length * ω ^ x.2.length) *
          ∑ r ∈ R, (rdM G T b δ j).recordProb r *
            ∑ m ∈ blk x.1.1, ∑ z, K₁ x.1.2 m r z * B₂ x.2 r z
      else 0) ≤ fB x * gB (armSz x.2 1) := by
    intro ⟨⟨bv, σ₁⟩, σ₂⟩ hx
    have hσ₂ : σ₂ ∈ S := (mem_product.1 hx).2
    by_cases hnot : ¬ InBnd bv σ₁ σ₂
    · rw [if_pos hnot]
      set S₁ := armSz σ₁ (2 ^ bv)
      set S₂ := armSz σ₂ 1
      have hS₁2 : 2 ≤ S₁ := bad_term_armSz_ge_two _ _
      have hS₂2 : 2 ≤ S₂ := bad_term_armSz_ge_two _ _
      have hS₂pos : (0 : ℝ) < S₂ := by exact_mod_cast (by omega : 0 < S₂)
      -- Pull out `∑ m ∈ blk bv, K₁ ≤ C_max^(|σ₁|+1) * exp(...) * 2^bv` and apply `hB2_bad`
      have hrec_le : ∑ r ∈ R, (rdM G T b δ j).recordProb r *
            ∑ m ∈ blk bv, ∑ z, K₁ σ₁ m r z * B₂ σ₂ r z ≤
          (C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * (2 : ℝ) ^ bv) *
            (armFac C_bad D₁ σ₂ * (S₂ : ℝ) ^ D₂ * armCost G T d C₁ D D' i' S₂) := by
        have hstep1 : ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk bv, ∑ z, K₁ σ₁ m r z * B₂ σ₂ r z ≤
            (C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * (2 : ℝ) ^ bv) *
              ∑ r ∈ R, (rdM G T b δ j).recordProb r * ∑ z, B₂ σ₂ r z := by
          rw [mul_sum]
          refine sum_le_sum fun r hr => ?_
          have hr_eq : (C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * (2 : ℝ) ^ bv) *
              ((rdM G T b δ j).recordProb r * ∑ z, B₂ σ₂ r z) =
              (rdM G T b δ j).recordProb r * ((∑ z, B₂ σ₂ r z) *
                (C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * (2 : ℝ) ^ bv)) := by ring
          rw [hr_eq]
          refine mul_le_mul_of_nonneg_left ?_ (hP0 r)
          rw [Finset.sum_comm]
          have e : ∀ z, ∑ m ∈ blk bv, K₁ σ₁ m r z * B₂ σ₂ r z =
              B₂ σ₂ r z * ∑ m ∈ blk bv, K₁ σ₁ m r z := fun z => by
            rw [mul_sum]; exact sum_congr rfl fun m _ => mul_comm _ _
          simp_rw [e]
          exact sib_sum_le_rowsum_max univ
            (fun z _ => bad_term_armBadOne_nonneg hb0 C₁ D D' _ _ _ _ _ _)
            (fun z _ => hK1_max bv σ₁ r hr z)
        exact hstep1.trans (mul_le_mul_of_nonneg_left (hB2_bad σ₂ hσ₂) (by positivity))
      -- Bound `(2^bv) * (S₂ : ℝ) ^ D₂` using `1 ≤ K_cut⁻¹ * S₁ * S₂`
      have htail1 := bad_term_tail_factor_le hK_cut hS₁2 hS₂2 hnot
      have hS₂_pow : (2 : ℝ) ^ bv * (S₂ : ℝ) ^ D₂ ≤
          (K_cut : ℝ)⁻¹ * ((S₂ : ℝ) ^ (D₄ + 2))⁻¹ *
            (4 ^ (M + 1) * ((2 : ℝ) ^ bv) ^ 2 * badTermP σ₁ * badTermP σ₂ ^ M) := by
        have hS₁_le := bad_term_armSz_pow_le σ₁ bv
        have hS₂_le := bad_term_armSz_one_le σ₂
        have hM_eq : (S₂ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ)) =
            ((S₂ : ℝ) ^ (D₄ + 2))⁻¹ * ((S₁ : ℝ) * (S₂ : ℝ) ^ M) := by
          have hne0 : (S₂ : ℝ) ^ (D₄ + 2) ≠ 0 := pow_ne_zero _ hS₂pos.ne'
          have hpow : (S₂ : ℝ) ^ M = (S₂ : ℝ) ^ (D₄ + 2) * (S₂ : ℝ) ^ (D₂ + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, pow_succ (S₂ : ℝ) D₂]
          field_simp [hne0]
        have hSM : (2 : ℝ) ^ bv * ((S₁ : ℝ) * (S₂ : ℝ) ^ M) ≤
            4 ^ (M + 1) * ((2 : ℝ) ^ bv) ^ 2 * badTermP σ₁ * badTermP σ₂ ^ M := by
          have h1 : (S₂ : ℝ) ^ M ≤ (4 * badTermP σ₂) ^ M :=
            pow_le_pow_left₀ hS₂pos.le hS₂_le M
          have h2 : (2 : ℝ) ^ bv * ((4 * badTermP σ₁ * (2 : ℝ) ^ bv) * (4 * badTermP σ₂) ^ M) =
              4 ^ (M + 1) * ((2 : ℝ) ^ bv) ^ 2 * badTermP σ₁ * badTermP σ₂ ^ M := by
            rw [mul_pow, pow_succ]; ring
          rw [← h2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hS₁_le h1 (by positivity) (by
              have := le_trans zero_le_one (bad_term_P_ge_one σ₁); positivity))
            (by positivity)
        calc (2 : ℝ) ^ bv * (S₂ : ℝ) ^ D₂
            ≤ (2 : ℝ) ^ bv * (S₂ : ℝ) ^ D₂ * ((K_cut : ℝ)⁻¹ * (S₁ : ℝ) * (S₂ : ℝ)) :=
              le_mul_of_one_le_right (by positivity) htail1
          _ = (K_cut : ℝ)⁻¹ * ((2 : ℝ) ^ bv * ((S₂ : ℝ) ^ D₂ * ((S₁ : ℝ) * (S₂ : ℝ)))) := by ring
          _ = (K_cut : ℝ)⁻¹ * (((S₂ : ℝ) ^ (D₄ + 2))⁻¹ * ((2 : ℝ) ^ bv * ((S₁ : ℝ) * (S₂ : ℝ) ^ M))) := by
              rw [hM_eq]; ring
          _ ≤ (K_cut : ℝ)⁻¹ * (((S₂ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * ((2 : ℝ) ^ bv) ^ 2 * badTermP σ₁ * badTermP σ₂ ^ M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSM (by positivity))
                (by positivity)
          _ = _ := by ring
      have hfac0 : 0 ≤ armFac C_bad D₁ σ₂ := by
        unfold armFac
        exact mul_nonneg (pow_nonneg hC_bad _) (rdn_term_prod_nonneg _ (fun q => by positivity) _)
      have hcost0 : 0 ≤ armCost G T d C₁ D D' i' S₂ :=
        bad_term_armCost_nonneg G T hd1 hdeg C₁ D D' i' S₂
      have hpre0 : 0 ≤ β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) :=
        mul_nonneg (mul_nonneg hβ₂0 (Nat.cast_nonneg d))
          (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      have hpre_le : β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) ≤
          Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ₂_le (Nat.cast_nonneg d))
          (mul_nonneg (pow_nonneg hω0 _) (pow_nonneg hω0 _))
      have hrhs0 : 0 ≤ (C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) *
          (2 : ℝ) ^ bv) * (armFac C_bad D₁ σ₂ * (S₂ : ℝ) ^ D₂ *
            armCost G T d C₁ D D' i' S₂) := by positivity
      calc β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
            ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk bv, ∑ z, K₁ σ₁ m r z * B₂ σ₂ r z
          ≤ β₂ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
              ((C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) *
                (2 : ℝ) ^ bv) * (armFac C_bad D₁ σ₂ * (S₂ : ℝ) ^ D₂ *
                  armCost G T d C₁ D D' i' S₂)) :=
            mul_le_mul_of_nonneg_left hrec_le hpre0
        _ ≤ Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) *
              ((C_max ^ (σ₁.length + 1) * Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) *
                (2 : ℝ) ^ bv) * (armFac C_bad D₁ σ₂ * (S₂ : ℝ) ^ D₂ *
                  armCost G T d C₁ D D' i' S₂)) :=
            mul_le_mul_of_nonneg_right hpre_le hrhs0
        _ = (Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₁.length + 1) *
              Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * armFac C_bad D₁ σ₂ *
              armCost G T d C₁ D D' i' S₂) * ((2 : ℝ) ^ bv * (S₂ : ℝ) ^ D₂) := by ring
        _ ≤ (Eβ * (d : ℝ) * (ω ^ σ₁.length * ω ^ σ₂.length) * C_max ^ (σ₁.length + 1) *
              Real.exp (-(c_max * δ * (2 : ℝ) ^ bv)) * armFac C_bad D₁ σ₂ *
              armCost G T d C₁ D D' i' S₂) *
              ((K_cut : ℝ)⁻¹ * ((S₂ : ℝ) ^ (D₄ + 2))⁻¹ *
                (4 ^ (M + 1) * ((2 : ℝ) ^ bv) ^ 2 * badTermP σ₁ * badTermP σ₂ ^ M)) :=
            mul_le_mul_of_nonneg_left hS₂_pow (by positivity)
        _ = fB ((bv, σ₁), σ₂) * gB S₂ := by simp only [fB, gB]; ring
    · rw [if_neg hnot]
      exact mul_nonneg (hfB0 _ hx) (hgB0 _)
  have hQtailB_bd : QtailB ≤
      (K_cut : ℝ)⁻¹ * (Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expB * KmaxP * KbadP) *
        ∑' n : ℕ, (if 2 ≤ n then gB n else 0) := by
    have hQtailB_eq : QtailB = ∑ x ∈ I,
        if ¬ InBnd x.1.1 x.1.2 x.2 then
          β₂ * (d : ℝ) * (ω ^ x.1.2.length * ω ^ x.2.length) *
            ∑ r ∈ R, (rdM G T b δ j).recordProb r *
              ∑ m ∈ blk x.1.1, ∑ z, K₁ x.1.2 m r z * B₂ x.2 r z
        else 0 := by
      simp only [QtailB, I, Finset.sum_product]
    rw [hQtailB_eq]
    calc _ ≤ ∑ x ∈ I, fB x * gB (armSz x.2 1) := sum_le_sum hQtailB_pt
      _ ≤ _ := bad_term_sum_mul_le_tsum I (fun x => armSz x.2 1) fB gB
          hfB0 hgB0 hfB_sum (fun x _ => bad_term_armSz_ge_two _ _) hsumm_i'
  -- Combine
  rw [hsplit, abs_of_nonneg (add_nonneg hQbnd0 hQtail0)]
  linarith

end instance_bound

/-! ## §5. Main theorem `bad_term_proof` -/

/-- [BAD-T] pathpairs.tex "A failed test" and the last paragraph (terminal term); clocks.md (C32). -/
theorem bad_term_proof {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadTermStmt d := by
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
  set α₀ : ℝ := 1 / (2 * (((D₁ + M : ℕ) : ℝ) + 1))
  have hα₀ : 0 < α₀ := by positivity
  refine ⟨α₀, hα₀, fun α hα0 hα_le => ?_⟩
  have hαD : α * (((D₁ + M : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < ((D₁ + M : ℕ) : ℝ) + 1 := by positivity
    calc α * (((D₁ + M : ℕ) : ℝ) + 1)
        ≤ α₀ * (((D₁ + M : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right hα_le hpos.le
      _ = 1 / 2 := by simp only [α₀]; field_simp
  refine ⟨0, fun J _ A M' C11 CJ _ => ?_⟩
  -- Now prove `SibTwoNorm d (sibMajT - sibMajTgg)`
  obtain ⟨K_expA, hK_expA, hExpA⟩ := bad_term_sum_dyadic_exp (a := c_bad * δ) (by positivity) M
  obtain ⟨K_expB, hK_expB, hExpB⟩ := bad_term_sum_dyadic_exp (a := c_max * δ) (by positivity) 2
  obtain ⟨Kp, -, hKp⟩ := rdn_term_poly_exp_sum (a := cI * δ / 2) (by positivity) 0
  set Eβ : ℝ := Real.exp (2 * δ * rdCA d)
  set KbadP : ℝ := C_bad * Real.exp (2 * 3 ^ (D₁ + M + 1) * (max 1 (lamc d) * rdn_term_CA d * C_bad))
  set KmaxP : ℝ := C_max * Real.exp (2 * 3 ^ 2 * (max 1 (lamc d) * rdn_term_CA d * C_max))
  set W_A : ℝ := Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expA * KbadP * KmaxP
  set W_B : ℝ := Eβ * (d : ℝ) * 4 ^ (M + 1) * K_expB * KmaxP * KbadP
  have hWA0 : 0 ≤ W_A := by positivity
  have hWB0 : 0 ≤ W_B := by positivity
  set KT : ℝ := Eβ * ((d : ℝ) *
    Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ 1 * 2) ^ 2 *
      Real.sqrt (2 * CI) * Kp)
  have hP2_summ : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by norm_num)
  set S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  have hS₂0 : 0 ≤ S₂ := tsum_nonneg fun n => by positivity
  intro ε hε
  set K_cut : ℕ := Nat.ceil ((W_A + W_B) * C_cost * S₂ / ε) + 1
  have hK_cut1 : 1 ≤ K_cut := Nat.le_add_left 1 _
  have hK_cut_pos : (0 : ℝ) < K_cut := by exact_mod_cast (by omega : 0 < K_cut)
  have hK_cut_bd : (K_cut : ℝ)⁻¹ * (W_A + W_B) * C_cost * S₂ ≤ ε := by
    have hceil : (W_A + W_B) * C_cost * S₂ / ε ≤ (K_cut : ℝ) := by
      have h1 := Nat.le_ceil ((W_A + W_B) * C_cost * S₂ / ε)
      have h2 : (Nat.ceil ((W_A + W_B) * C_cost * S₂ / ε) : ℝ) ≤ (K_cut : ℝ) := by
        simp only [K_cut]; push_cast; linarith
      exact h1.trans h2
    have hmul : (W_A + W_B) * C_cost * S₂ ≤ ε * (K_cut : ℝ) := by
      rw [div_le_iff₀ hε] at hceil; linarith
    rw [mul_assoc, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hK_cut_pos]
    linarith
  obtain ⟨c_cyc, hc_cyc, hCycAll⟩ := sib_bounded_remainder H_cyc (2 * K_cut)
  -- Series weights `c_ser n` and norms `M_ser n`
  let c_ser : ℕ → ℝ := fun n =>
    if 2 ≤ n then (K_cut : ℝ)⁻¹ * (W_A + W_B) * ((n : ℝ) ^ (D₄ + 2))⁻¹ else 0
  let M_ser : ℕ → ℝ := fun n => if 2 ≤ n then C_cost * (n : ℝ) ^ D₄ else 0
  have hc_ser0 : ∀ n, 0 ≤ c_ser n := fun n => by
    simp only [c_ser]; split_ifs <;> positivity
  have hcM_eq : ∀ n, c_ser n * M_ser n =
      if 2 ≤ n then (K_cut : ℝ)⁻¹ * (W_A + W_B) * C_cost * ((n : ℝ) ^ 2)⁻¹ else 0 := by
    intro n
    simp only [c_ser, M_ser]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn, if_pos hn, if_pos hn]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [pow_add]
      field_simp [hn0]
    · simp [hn]
  have hcM_summ : Summable (fun n => c_ser n * M_ser n) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (hP2_summ.mul_left ((K_cut : ℝ)⁻¹ * (W_A + W_B) * C_cost))
    · rw [hcM_eq]; split_ifs <;> positivity
    · rw [hcM_eq]; split_ifs
      · exact le_rfl
      · positivity
  have hcM_tsum : ∑' n, c_ser n * M_ser n ≤ ε := by
    have h1 : ∑' n : ℕ, c_ser n * M_ser n ≤
        ∑' n : ℕ, (K_cut : ℝ)⁻¹ * (W_A + W_B) * C_cost * ((n : ℝ) ^ 2)⁻¹ :=
      hcM_summ.tsum_le_tsum (fun n => by rw [hcM_eq]; split_ifs; exact le_rfl; positivity)
        (hP2_summ.mul_left _)
    rw [tsum_mul_left] at h1
    exact h1.trans hK_cut_bd
  refine ⟨0, max KT 0 / c_cyc, div_nonneg (le_max_right _ _) hc_cyc.le, ?_, ?_⟩
  · -- Case 1: Single pivot
    intro V _ _ G _ hdeg
    let fG : ℕ → V → ℝ := fun n v =>
      if 2 ≤ n then ∑ u ∈ univ.filter (G.Adj v), armCost G (univ.erase v) d C₁ D D' u n else 0
    have hfG0 : ∀ n v, 0 ≤ fG n v := fun n v => by
      simp only [fG]; split_ifs
      · exact sum_nonneg fun u _ => bad_term_armCost_nonneg G _ hd1 hdeg C₁ D D' u n
      · exact le_rfl
    have hfG_pot : ∀ n, PotLe G d (fG n) (M_ser n) := fun n => by
      simp only [fG, M_ser]
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn]
        exact (hCostAll n hn).1 V G hdeg
      · intro x; simp [hn]
    obtain ⟨hsumm_G, hpot_G⟩ := bad_term_potLe_tsum G d c_ser fG M_ser hc_ser0 hfG0 hfG_pot hcM_summ
    refine ⟨fun v => ∑' n, c_ser n * fG n v,
      fun v => tsum_nonneg fun n => mul_nonneg (hc_ser0 n) (hfG0 n v),
      fun x => (hpot_G x).trans hcM_tsum, ?_⟩
    intro v b hadm hpos i i' hne hvi hvi' η hη
    have hadm' : SibAdm d (univ.erase v) (rootsOf G (univ.erase v)) b := by
      rwa [bad_term_rootsOf_erase]
    obtain ⟨j₀_i, hj₀_i⟩ := hBad4 δ hδ0 hδ_bad V G hdeg (univ.erase v) b hadm' hpos i
    obtain ⟨j₀_i', hj₀_i'⟩ := hBad4 δ hδ0 hδ_bad V G hdeg (univ.erase v) b hadm' hpos i'
    refine ⟨max j₀_i j₀_i', fun j hj => ?_⟩
    have hle_i : ∀ n, 2 ≤ n → armCost G (univ.erase v) d C₁ D D' i n ≤ fG n v := fun n hn => by
      simp only [fG, if_pos hn]
      exact single_le_sum (f := fun u => armCost G (univ.erase v) d C₁ D D' u n)
        (fun u _ => bad_term_armCost_nonneg G _ hd1 hdeg C₁ D D' u n)
        (mem_filter.2 ⟨mem_univ i, hvi⟩)
    have hle_i' : ∀ n, 2 ≤ n → armCost G (univ.erase v) d C₁ D D' i' n ≤ fG n v := fun n hn => by
      simp only [fG, if_pos hn]
      exact single_le_sum (f := fun u => armCost G (univ.erase v) d C₁ D D' u n)
        (fun u _ => bad_term_armCost_nonneg G _ hd1 hdeg C₁ D D' u n)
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
          split_ifs; exact mul_nonneg (by positivity) (bad_term_armCost_nonneg G _ hd1 hdeg C₁ D D' u n); exact le_rfl)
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
    have hinst := bad_term_instance_bound hd hc_bad hC_bad hc_max hC_max hcI hCI hc_cyc
      hK_expA hK_expB hK_cut1 hδ0 hδ1 hα0 hαD hExpA hExpB hKp G hdeg (hIAll V G hdeg)
      (univ.erase v) b hadm.1 v i i' hne hvi hvi' Subset.rfl
      (hCycAll V G v i i' hne hvi hvi' (univ.erase v) Subset.rfl) j
      (hj₀_i j (le_of_max_le_left hj) (j + 1) le_rfl)
      (hj₀_i' j (le_of_max_le_right hj) (j + 1) le_rfl)
      (fun σ s r hr keep u z => (hMaxAll V G hdeg (univ.erase v) b hadm.1 δ hδ0.le hδ1 j (j + 1)
        le_rfl σ s r hr keep u z).1)
      hsi hsi'
    have htail_le_E :
        (K_cut : ℝ)⁻¹ * W_A * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W_B * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i' n else 0) ≤
        ∑' n, c_ser n * fG n v := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsi.mul_left ((K_cut : ℝ)⁻¹ * W_A)).tsum_add (hsi'.mul_left ((K_cut : ℝ)⁻¹ * W_B))]
      refine ((hsi.mul_left _).add (hsi'.mul_left _)).tsum_le_tsum (fun n => ?_) (hsumm_G v)
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn, c_ser]
        have h1 := hle_i n hn
        have h2 := hle_i' n hn
        have hinv0 : (0 : ℝ) ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ := by positivity
        have hkwA : 0 ≤ (K_cut : ℝ)⁻¹ * W_A := by positivity
        have hkwB : 0 ≤ (K_cut : ℝ)⁻¹ * W_B := by positivity
        calc (K_cut : ℝ)⁻¹ * W_A * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n) +
              (K_cut : ℝ)⁻¹ * W_B * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i' n)
            ≤ (K_cut : ℝ)⁻¹ * W_A * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v) +
              (K_cut : ℝ)⁻¹ * W_B * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v) :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hinv0) hkwA)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hinv0) hkwB)
          _ = (K_cut : ℝ)⁻¹ * (W_A + W_B) * ((n : ℝ) ^ (D₄ + 2))⁻¹ * fG n v := by ring
      · simp [hn, c_ser]
    have hball := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum G d 0 v)
      (div_nonneg (le_max_right KT 0) hc_cyc.le)
    have hinst' : |sibMajT G (univ.erase v) b α δ d j i i' -
        sibMajTgg G (univ.erase v) b α δ d j C₁ D D' i i'| ≤
        max KT 0 / c_cyc * cycleSum G d v +
        (K_cut : ℝ)⁻¹ * W_A * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost G (univ.erase v) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W_B * ∑' n : ℕ,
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
      · exact bad_term_armCostCur_nonneg hd1 P C₁ D D' n t w
      · exact le_rfl
    have hfP_dead : ∀ n t w, ¬ P.bareLiveP t w → fP n t w = 0 := fun n t w hw => by
      simp only [fP]; split_ifs
      · exact bad_term_armCostCur_dead P C₁ D D' n hw
      · rfl
    have hfP_unif : ∀ n, UnifRem P.bareLiveP (fP n) (M_ser n) := fun n => by
      simp only [fP, M_ser]
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn]
        exact (hCostAll n hn).2 V P
      · intro k t w
        simp only [if_neg hn]
        rw [sib_remSum_zero]
    obtain ⟨hsumm_P, hunif_P⟩ := bad_term_unifRem_tsum P.bareLiveP c_ser fP M_ser
      hc_ser0 hfP0 hfP_dead hfP_unif hcM_summ
    refine ⟨fun t w => ∑' n, c_ser n * fP n t w,
      fun t w => tsum_nonneg fun n => mul_nonneg (hc_ser0 n) (hfP0 n t w),
      fun k t w => (hunif_P k t w).trans hcM_tsum, ?_⟩
    intro t w bs hbs b hadm hpos i hi i' hi' hne hci hci' η hη
    set l := SCGreen.barePath P w
    have hadm' : SibAdm d (extV P l) (rootsOf P.GS (extV P l)) b := by
      rwa [bad_term_rootsOf_extV]
    obtain ⟨j₀_i, hj₀_i⟩ := hBad4 δ hδ0 hδ_bad V P.GS hdegP (extV P l) b hadm' hpos i
    obtain ⟨j₀_i', hj₀_i'⟩ := hBad4 δ hδ0 hδ_bad V P.GS hdegP (extV P l) b hadm' hpos i'
    refine ⟨max j₀_i j₀_i', fun j hj => ?_⟩
    have hle_i : ∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' i n ≤ fP n t w := fun n hn => by
      simp only [fP, if_pos hn, armCostCur, hbs]
      exact single_le_sum (f := fun u => armCost P.GS (extV P l) d C₁ D D' u n)
        (fun u _ => bad_term_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n)
        (mem_filter.2 ⟨hi, hci⟩)
    have hle_i' : ∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' i' n ≤ fP n t w := fun n hn => by
      simp only [fP, if_pos hn, armCostCur, hbs]
      exact single_le_sum (f := fun u => armCost P.GS (extV P l) d C₁ D D' u n)
        (fun u _ => bad_term_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n)
        (mem_filter.2 ⟨hi', hci'⟩)
    have hlive : P.bareLiveP t w := by show (P.bareRun w).isSome = true; rw [hbs]; rfl
    have hfw_le : ∀ n, 2 ≤ n → fP n t w ≤ C_cost * (n : ℝ) ^ D₄ := fun n hn => by
      have h1 := hfP_unif n 1 t w
      rw [bad_term_remSum_one P.bareLiveP (fP n) t w hlive] at h1
      simpa only [M_ser, if_pos hn] using h1
    have hsumm_u : ∀ u, (∀ n, 2 ≤ n → armCost P.GS (extV P l) d C₁ D D' u n ≤ fP n t w) →
        Summable (fun n : ℕ =>
          if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' u n else 0) := by
      intro u hu
      refine Summable.of_nonneg_of_le (fun n => by
          split_ifs; exact mul_nonneg (by positivity) (bad_term_armCost_nonneg P.GS _ hd1 hdegP C₁ D D' u n); exact le_rfl)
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
    have hinst := bad_term_instance_bound hd hc_bad hC_bad hc_max hC_max hcI hCI hc_cyc
      hK_expA hK_expB hK_cut1 hδ0 hδ1 hα0 hαD hExpA hExpB hKp P.GS hdegP (hIAll V P.GS hdegP)
      (extV P l) b hadm.1 bs.cur i i' hne hci hci' hsub
      (hCycAll V P.GS bs.cur i i' hne hci hci' (extV P l) hsub) j
      (hj₀_i j (le_of_max_le_left hj) (j + 1) le_rfl)
      (hj₀_i' j (le_of_max_le_right hj) (j + 1) le_rfl)
      (fun σ s r hr keep u z => (hMaxAll V P.GS hdegP (extV P l) b hadm.1 δ hδ0.le hδ1 j (j + 1)
        le_rfl σ s r hr keep u z).1)
      hsi hsi'
    have htail_le_E :
        (K_cut : ℝ)⁻¹ * W_A * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W_B * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n else 0) ≤
        ∑' n, c_ser n * fP n t w := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsi.mul_left ((K_cut : ℝ)⁻¹ * W_A)).tsum_add (hsi'.mul_left ((K_cut : ℝ)⁻¹ * W_B))]
      refine ((hsi.mul_left _).add (hsi'.mul_left _)).tsum_le_tsum (fun n => ?_) (hsumm_P t w)
      by_cases hn : 2 ≤ n
      · simp only [if_pos hn, c_ser]
        have h1 := hle_i n hn
        have h2 := hle_i' n hn
        have hinv0 : (0 : ℝ) ≤ ((n : ℝ) ^ (D₄ + 2))⁻¹ := by positivity
        have hkwA : 0 ≤ (K_cut : ℝ)⁻¹ * W_A := by positivity
        have hkwB : 0 ≤ (K_cut : ℝ)⁻¹ * W_B := by positivity
        calc (K_cut : ℝ)⁻¹ * W_A * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n) +
              (K_cut : ℝ)⁻¹ * W_B * (((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n)
            ≤ (K_cut : ℝ)⁻¹ * W_A * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w) +
              (K_cut : ℝ)⁻¹ * W_B * (((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w) :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hinv0) hkwA)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hinv0) hkwB)
          _ = (K_cut : ℝ)⁻¹ * (W_A + W_B) * ((n : ℝ) ^ (D₄ + 2))⁻¹ * fP n t w := by ring
      · simp [hn, c_ser]
    have hball : ballD P 0 t w = ballSum P.GS (cycleSum P.GS d) 0 bs.cur := by
      simp only [ballD, curVal, hbs]
    have hcyc_le := mul_le_mul_of_nonneg_left (sib_cycleSum_le_ballSum P.GS d 0 bs.cur)
      (div_nonneg (le_max_right KT 0) hc_cyc.le)
    have hinst' : |sibMajT P.GS (extV P l) b α δ d j i i' -
        sibMajTgg P.GS (extV P l) b α δ d j C₁ D D' i i'| ≤
        max KT 0 / c_cyc * cycleSum P.GS d bs.cur +
        (K_cut : ℝ)⁻¹ * W_A * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i n else 0) +
        (K_cut : ℝ)⁻¹ * W_B * ∑' n : ℕ,
            (if 2 ≤ n then ((n : ℝ) ^ (D₄ + 2))⁻¹ * armCost P.GS (extV P l) d C₁ D D' i' n else 0) :=
      hinst
    rw [hball]
    dsimp only
    linarith

end N
end SM
end SCClkSib
end CritFPTAS
