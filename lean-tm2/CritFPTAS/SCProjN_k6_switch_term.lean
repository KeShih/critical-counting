import CritFPTAS.SCProjN_k6_term
import CritFPTAS.SCProjN_k6_switch
import CritFPTAS.SCProjN_k6_first
import Batteries.Tactic.OpenPrivate

/-!
# Node `k6_switch_term` (`SCProjNodes.lean:667`; source `proof/projection.md:83, 89–91`)

Proves the frozen statement verbatim as `k6_switch_term_proof`, unconditionally; imports the proved
node files `SCProjN_k6_term`, `SCProjN_k6_switch`, `SCProjN_k6_first`.

* Conjunct 1 follows from conjunct 2 and the proved node `k6_term_proof` (`|K̂| ≤ |K̂−K| + |K|`).
* Conjunct 2, by cases (`reports/SCPROJ-design.md:217`): `p = e.dropLast ∉ T` (no change);
  `z ∉ T`; `p <+: z` (`k6_switch_proof`, one extra edge); `a <+: z` (`k6_term_proof`, hatted
  coefficients vanish); otherwise the genuine mixed case `kst_main`.
* The mixed case: induction down the chain of `a` (`kst_ind`, four-point identity); block mixed
  differences from `MixedBlock` (`kst_blk`); the mixed forward difference at the shells
  (`kst_mu`: branching vertex `kst_branch`, second-order step `kst_step2`, `kst_seq_mixed`); tails
  from the private route lemmas `k6s_main`, `k6s_Htail` (`SCProjN_k6_switch.lean`) and
  `expC_diff_k6t` (`SCProjN_k6_term.lean`), reused through `open private` (Batteries).
-/

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

open private dpow_pos_k6t dpow_mul_k6t dpow_anti_k6t one_le_dpow_k6t dpow_le_one_k6t
  unionLen_two_k6t card_routeE_k6t length_le_unionLen_k6t unionLen_le_k6t cutAt_nil_k6t
  sub_cutAt_incomp_k6t not_mem_nodes_cutAt_k6t mem_nodes_cutAt_k6t cutAt_of_not_mem_k6t
  sub_cutAt_self_k6t promAt_update_k6t tv_cutAt_k6t tv01_k6t chJ_k6t node_chJ_k6t node_shift_k6t
  side_incomp_k6t chain_facts_k6t shell_sand_k6t sand_one_k6t K5Chain_k6t LT_k6t MB_k6t
  mixed_first_k6t GG_k6t GG_parts_k6t expC_diff_k6t dpow_shift_k6t last_piece_k6t
  mem_nodes_sub_k6t length_lt_mx_k6t take_succ_of_prefix_k6t mem_nodes_iff_sub_k6t
  from CritFPTAS.SCProjN_k6_term
open private k6s_caseC k6s_hat_facts k6s_chain_sand k6s_chain_diff k6s_HA k6s_HB k6s_Htail
  k6s_main k6s_expC_ov_incomp k6s_expC_ov_zero k6s_tvO_incomp k6s_sand_one k6s_unionLen_le
  k6s_routeE_mono k6s_routeE_card k6s_blkA_congr k6s_blkC_congr k6s_comparable
  k6s_exists_node_of_tv_recur k6s_unionLen_two from CritFPTAS.SCProjN_k6_switch

variable {n : ℕ}

/-! ## 1. Block coefficients: the `MixedBlock` bounds -/

private lemma kst_bump_apply (t : Pos n → ℝ) (s : Pos n) (δ : ℝ) (γ : Pos n) :
    bump t s δ γ = if γ = s then t γ + δ else t γ := by
  simp only [bump, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

/-- The corner condition of `MixedBlock` (`SCProjDefs.lean:479`). -/
private def kstCor (L : ℕ) (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ) : Prop :=
  ∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) 1 ∧
    bump t s₁ δ₁ s ∈ SCAng.sandI (n + 1) 1 ∧ bump t s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1 ∧
    bump (bump t s₁ δ₁) s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1

/-- A single changed shell coordinate (first difference of `MixedBlock`). -/
private lemma kst_vl1 {L : ℕ} {M : ℝ} {f : (Pos n → ℝ) → ℝ}
    (hcg : ∀ x y : Pos n → ℝ, (∀ s, s.length = L → x s = y s) → f x = f y)
    (h1 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ → |f (bump t s₁ δ₁) - f t| ≤ M * |δ₁|)
    {t t' : Pos n → ℝ} {s0 : Pos n}
    (hag : ∀ s, s.length = L → s ≠ s0 → t s = t' s)
    (hI : ∀ s, s.length = L → t s ∈ SCAng.sandI (n + 1) 1 ∧ t' s ∈ SCAng.sandI (n + 1) 1) :
    |f t' - f t| ≤ M * |t' s0 - t s0| := by
  have hb : ∀ s, s.length = L → bump t s0 (t' s0 - t s0) s = t' s := by
    intro s hs
    rw [kst_bump_apply]
    split_ifs with h
    · subst h; ring
    · exact hag s hs h
  have hb0 : ∀ (g : Pos n → ℝ) s, bump g s0 0 s = g s := by
    intro g s; rw [kst_bump_apply]; split_ifs <;> ring
  rw [hcg t' (bump t s0 (t' s0 - t s0)) (fun s hs => (hb s hs).symm)]
  apply h1 t s0 s0 _ 0
  intro s hs
  have hsl := (mem_leaves_full L s).1 hs
  refine ⟨(hI s hsl).1, by rw [hb s hsl]; exact (hI s hsl).2, by rw [hb0]; exact (hI s hsl).1, ?_⟩
  rw [hb0, hb s hsl]; exact (hI s hsl).2

/-- Two distinct changed shell coordinates (mixed second difference of `MixedBlock`). -/
private lemma kst_vl2 {L : ℕ} {M : ℝ} {f : (Pos n → ℝ) → ℝ}
    (hcg : ∀ x y : Pos n → ℝ, (∀ s, s.length = L → x s = y s) → f x = f y)
    (h2 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ →
      |sd2 f t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂|)
    {t1 t2 t3 t4 : Pos n → ℝ} {se sa : Pos n} (hne : se ≠ sa)
    (h34 : ∀ s, s.length = L → s ≠ se → t3 s = t4 s)
    (h24 : ∀ s, s.length = L → s ≠ sa → t2 s = t4 s)
    (h13 : ∀ s, s.length = L → s ≠ sa → t1 s = t3 s)
    (h12 : ∀ s, s.length = L → s ≠ se → t1 s = t2 s)
    (hI : ∀ s, s.length = L → t1 s ∈ SCAng.sandI (n + 1) 1 ∧ t2 s ∈ SCAng.sandI (n + 1) 1 ∧
      t3 s ∈ SCAng.sandI (n + 1) 1 ∧ t4 s ∈ SCAng.sandI (n + 1) 1) :
    |f t1 - f t2 - f t3 + f t4| ≤ M * |t3 se - t4 se| * |t2 sa - t4 sa| := by
  set δe := t3 se - t4 se with hδe
  set δa := t2 sa - t4 sa with hδa
  have hbe : ∀ s, s.length = L → bump t4 se δe s = t3 s := by
    intro s hs; rw [kst_bump_apply]; split_ifs with h
    · rw [h, hδe]; ring
    · exact (h34 s hs h).symm
  have hba : ∀ s, s.length = L → bump t4 sa δa s = t2 s := by
    intro s hs; rw [kst_bump_apply]; split_ifs with h
    · rw [h, hδa]; ring
    · exact (h24 s hs h).symm
  have hbb : ∀ s, s.length = L → bump (bump t4 se δe) sa δa s = t1 s := by
    intro s hs
    by_cases h : s = sa
    · rw [h] at hs ⊢
      rw [kst_bump_apply, if_pos rfl, kst_bump_apply, if_neg (fun h' => hne h'.symm),
        h12 sa hs (fun h' => hne h'.symm), hδa]
      ring
    · rw [kst_bump_apply, if_neg h, hbe s hs, h13 s hs h]
  rw [← hcg _ _ hbb, ← hcg _ _ hbe, ← hcg _ _ hba]
  have hc : kstCor L t4 se sa δe δa := by
    intro s hs
    have hsl := (mem_leaves_full L s).1 hs
    obtain ⟨i1, i2, i3, i4⟩ := hI s hsl
    exact ⟨i4, by rw [hbe s hsl]; exact i3, by rw [hba s hsl]; exact i2,
      by rw [hbb s hsl]; exact i1⟩
  have := h2 t4 se sa δe δa hc
  unfold sd2 at this
  calc _ = |f (bump (bump t4 se δe) sa δa) - f (bump t4 se δe) - f (bump t4 sa δa) + f t4| := by
        congr 1; ring
    _ ≤ _ := this

/-- One shell coordinate taking four values (`sd2` at a repeated site plus a first difference). -/
private lemma kst_vl3 {L : ℕ} {M : ℝ} {f : (Pos n → ℝ) → ℝ}
    (hcg : ∀ x y : Pos n → ℝ, (∀ s, s.length = L → x s = y s) → f x = f y)
    (h1 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ → |f (bump t s₁ δ₁) - f t| ≤ M * |δ₁|)
    (h2 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ →
      |sd2 f t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂|)
    {t1 t2 t3 t4 : Pos n → ℝ} {s0 : Pos n}
    (hag : ∀ s, s.length = L → s ≠ s0 → t1 s = t4 s ∧ t2 s = t4 s ∧ t3 s = t4 s)
    (hI : ∀ s, s.length = L → t1 s ∈ SCAng.sandI (n + 1) 1 ∧ t2 s ∈ SCAng.sandI (n + 1) 1 ∧
      t3 s ∈ SCAng.sandI (n + 1) 1 ∧ t4 s ∈ SCAng.sandI (n + 1) 1)
    (hy : t2 s0 + t3 s0 - t4 s0 ∈ SCAng.sandI (n + 1) 1) :
    |f t1 - f t2 - f t3 + f t4| ≤
      M * (|t2 s0 - t4 s0| * |t3 s0 - t4 s0| + |t1 s0 - t2 s0 - t3 s0 + t4 s0|) := by
  set δ2 := t2 s0 - t4 s0 with hδ2
  set δ3 := t3 s0 - t4 s0 with hδ3
  have hb2 : ∀ s, s.length = L → bump t4 s0 δ2 s = t2 s := by
    intro s hs; rw [kst_bump_apply]; split_ifs with h
    · rw [h, hδ2]; ring
    · exact ((hag s hs h).2.1).symm
  have hb3 : ∀ s, s.length = L → bump t4 s0 δ3 s = t3 s := by
    intro s hs; rw [kst_bump_apply]; split_ifs with h
    · rw [h, hδ3]; ring
    · exact ((hag s hs h).2.2).symm
  have hty : ∀ s, bump (bump t4 s0 δ2) s0 δ3 s =
      if s = s0 then t2 s0 + t3 s0 - t4 s0 else t4 s := by
    intro s; rw [kst_bump_apply, kst_bump_apply]
    split_ifs with h
    · rw [h, hδ2, hδ3]; ring
    · rfl
  have hc : kstCor L t4 s0 s0 δ2 δ3 := by
    intro s hs
    have hsl := (mem_leaves_full L s).1 hs
    obtain ⟨i1, i2, i3, i4⟩ := hI s hsl
    refine ⟨i4, by rw [hb2 s hsl]; exact i2, by rw [hb3 s hsl]; exact i3, ?_⟩
    rw [hty]; split_ifs
    · exact hy
    · exact i4
  have hsd := h2 t4 s0 s0 δ2 δ3 hc
  unfold sd2 at hsd
  rw [hcg _ _ hb2, hcg _ _ hb3] at hsd
  set ty := bump (bump t4 s0 δ2) s0 δ3
  have hfirst : |f t1 - f ty| ≤ M * |t1 s0 - ty s0| := by
    apply kst_vl1 hcg h1
    · intro s _ h; rw [hty, if_neg h]; exact ((hag s ‹_› h).1).symm
    · intro s hs
      refine ⟨?_, (hI s hs).1⟩
      rw [hty]; split_ifs
      · exact hy
      · exact (hI s hs).2.2.2
  have hty0 : ty s0 = t2 s0 + t3 s0 - t4 s0 := by rw [hty, if_pos rfl]
  rw [hty0] at hfirst
  calc |f t1 - f t2 - f t3 + f t4| = |(f t1 - f ty) + (f ty - f t2 - f t3 + f t4)| := by
        congr 1; ring
    _ ≤ |f t1 - f ty| + |f ty - f t2 - f t3 + f t4| := abs_add_le _ _
    _ ≤ M * |t1 s0 - (t2 s0 + t3 s0 - t4 s0)| + M * |δ2| * |δ3| := add_le_add hfirst hsd
    _ = _ := by
        have : t1 s0 - (t2 s0 + t3 s0 - t4 s0) = t1 s0 - t2 s0 - t3 s0 + t4 s0 := by ring
        rw [this]; ring

/-! ## 2. One forward step: second differences -/

/-- The per-step envelope of `K5.step_le_env` (`SCProjK5Chain.lean:120`). -/
private lemma kst_env {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (_hr0 : 0 ≤ r) (hrq : r ≤ qd d)
    (s : Fin d → ℝ) (j : Fin d) {v v' : ℝ} (hs : ∀ i, i ≠ j → |s i - 1 / d| ≤ r)
    (hv : |v - 1 / d| ≤ r) (hv' : |v' - 1 / d| ≤ r) :
    K5.sideW d s j / ((1 + K5.sideW d s j * (1 - v)) * (1 + K5.sideW d s j * (1 - v'))) ≤
      K5.stepEnv d r ∧ 0 < 1 + K5.sideW d s j * (1 - v) ∧ 0 < 1 + K5.sideW d s j * (1 - v') ∧
      0 ≤ K5.sideW d s j := by
  have hq := K5.one_sub_inv_d hd
  have hl := lamc_pos hd
  have hqr : 0 ≤ qd d - r := by linarith
  have hcard : (univ.erase j).card = d - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsi : ∀ i ∈ univ.erase j, qd d - r ≤ 1 - s i ∧ 1 - s i ≤ qd d + r := by
    intro i hi
    have := hs i (ne_of_mem_erase hi)
    rw [abs_le] at this
    constructor <;> linarith
  set P := K5.sideW d s j with hPdef
  have hPlo : lamc d * (qd d - r) ^ (d - 1) ≤ P := by
    have : (qd d - r) ^ (d - 1) ≤ ∏ i ∈ univ.erase j, (1 - s i) := by
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => hqr) (fun i hi => (hsi i hi).1)
    exact mul_le_mul_of_nonneg_left this hl.le
  have hPhi : P ≤ lamc d * (qd d + r) ^ (d - 1) := by
    have : ∏ i ∈ univ.erase j, (1 - s i) ≤ (qd d + r) ^ (d - 1) := by
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun i hi => le_trans hqr (hsi i hi).1) (fun i hi => (hsi i hi).2)
    exact mul_le_mul_of_nonneg_left this hl.le
  have hPmin0 : 0 ≤ lamc d * (qd d - r) ^ (d - 1) := mul_nonneg hl.le (pow_nonneg hqr _)
  have hP0 : 0 ≤ P := le_trans hPmin0 hPlo
  have h1v : qd d - r ≤ 1 - v := by rw [abs_le] at hv; linarith
  have h1v' : qd d - r ≤ 1 - v' := by rw [abs_le] at hv'; linarith
  set E := 1 + lamc d * (qd d - r) ^ d with hE
  have hE0 : 0 < E := by have := pow_nonneg hqr d; positivity
  have hpw : lamc d * (qd d - r) ^ d = lamc d * (qd d - r) ^ (d - 1) * (qd d - r) := by
    rw [mul_assoc, ← pow_succ]; congr 2; omega
  have hD1 : E ≤ 1 + P * (1 - v) := by
    have := mul_le_mul hPlo h1v hqr hP0
    rw [hE, hpw]; linarith
  have hD2 : E ≤ 1 + P * (1 - v') := by
    have := mul_le_mul hPlo h1v' hqr hP0
    rw [hE, hpw]; linarith
  have hD1p : 0 < 1 + P * (1 - v) := lt_of_lt_of_le hE0 hD1
  have hD2p : 0 < 1 + P * (1 - v') := lt_of_lt_of_le hE0 hD2
  refine ⟨?_, hD1p, hD2p, hP0⟩
  unfold K5.stepEnv
  apply div_le_div₀ (le_trans hP0 hPhi) hPhi (by positivity)
  rw [pow_two]
  exact mul_le_mul hD1 hD2 hE0.le hD1p.le

/-- Core of the second-order step at a fixed side weight `P`. -/
private lemma kst_step2_core {P θ lam x1 x2 x3 x4 : ℝ} (hP0 : 0 ≤ P) (hPl : P ≤ lam)
    (hθ : P / ((1 + P * (1 - x1)) * (1 + P * (1 - x3))) ≤ θ)
    (h1 : 0 ≤ x1 ∧ x1 ≤ 1) (h2 : 0 ≤ x2 ∧ x2 ≤ 1) (h3 : 0 ≤ x3 ∧ x3 ≤ 1) (h4 : 0 ≤ x4 ∧ x4 ≤ 1) :
    |K5.stepF P x1 - K5.stepF P x2 - K5.stepF P x3 + K5.stepF P x4| ≤
      θ * |x1 - x2 - x3 + x4| + lam ^ 2 * (1 + lam) * ((|x1 - x2| + |x3 - x4|) * |x2 - x4|) := by
  have hb : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → 1 ≤ 1 + P * (1 - x) ∧ 1 + P * (1 - x) ≤ 1 + P := by
    intro x hx
    constructor
    · have := mul_nonneg hP0 (by linarith [hx.2] : (0:ℝ) ≤ 1 - x); linarith
    · have := mul_le_mul_of_nonneg_left (by linarith [hx.1] : 1 - x ≤ 1) hP0; linarith
  obtain ⟨ha1, -⟩ := hb x1 h1
  obtain ⟨ha2, ha2u⟩ := hb x2 h2
  obtain ⟨ha3, ha3u⟩ := hb x3 h3
  obtain ⟨ha4, -⟩ := hb x4 h4
  have e13 := K5.stepF_sub (P := P) (v := x1) (v' := x3) (by linarith) (by linarith)
  have e24 := K5.stepF_sub (P := P) (v := x2) (v' := x4) (by linarith) (by linarith)
  have hl0 : 0 ≤ lam := le_trans hP0 hPl
  generalize hA1 : 1 + P * (1 - x1) = a1 at *
  generalize hA2 : 1 + P * (1 - x2) = a2 at *
  generalize hA3 : 1 + P * (1 - x3) = a3 at *
  generalize hA4 : 1 + P * (1 - x4) = a4 at *
  have hid : K5.stepF P x1 - K5.stepF P x2 - K5.stepF P x3 + K5.stepF P x4 =
      -(P / (a1 * a3)) * (x1 - x2 - x3 + x4) +
        P * (x2 - x4) * ((a1 * a3 - a2 * a4) / (a1 * a3 * (a2 * a4))) := by
    have : K5.stepF P x1 - K5.stepF P x2 - K5.stepF P x3 + K5.stepF P x4 =
        (K5.stepF P x1 - K5.stepF P x3) - (K5.stepF P x2 - K5.stepF P x4) := by ring
    rw [this, e13, e24]
    have : a1 ≠ 0 := by linarith
    have : a2 ≠ 0 := by linarith
    have : a3 ≠ 0 := by linarith
    have : a4 ≠ 0 := by linarith
    field_simp
    ring
  rw [hid]
  have hden : 0 < a1 * a3 * (a2 * a4) := by
    have : 0 < a1 := by linarith
    have : 0 < a2 := by linarith
    have : 0 < a3 := by linarith
    have : 0 < a4 := by linarith
    positivity
  have hdiff : |a1 * a3 - a2 * a4| ≤ (1 + P) * P * (|x3 - x4| + |x1 - x2|) := by
    have : a1 * a3 - a2 * a4 = -(a2 * (P * (x3 - x4)) + a3 * (P * (x1 - x2))) := by
      rw [← hA1, ← hA2, ← hA3, ← hA4]; ring
    rw [this, abs_neg]
    calc _ ≤ |a2 * (P * (x3 - x4))| + |a3 * (P * (x1 - x2))| := abs_add_le _ _
      _ = a2 * (P * |x3 - x4|) + a3 * (P * |x1 - x2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a2),
            abs_of_pos (by linarith : 0 < a3), abs_of_nonneg hP0]
      _ ≤ (1 + P) * (P * |x3 - x4|) + (1 + P) * (P * |x1 - x2|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right ha2u (mul_nonneg hP0 (abs_nonneg _))
          · exact mul_le_mul_of_nonneg_right ha3u (mul_nonneg hP0 (abs_nonneg _))
      _ = _ := by ring
  have hq1 : |(a1 * a3 - a2 * a4) / (a1 * a3 * (a2 * a4))| ≤ |a1 * a3 - a2 * a4| := by
    rw [abs_div, abs_of_pos hden]
    refine div_le_self (abs_nonneg _) ?_
    have : 1 ≤ a1 * a3 := by nlinarith
    have : 1 ≤ a2 * a4 := by nlinarith
    nlinarith
  calc _ ≤ |-(P / (a1 * a3)) * (x1 - x2 - x3 + x4)| +
        |P * (x2 - x4) * ((a1 * a3 - a2 * a4) / (a1 * a3 * (a2 * a4)))| := abs_add_le _ _
    _ ≤ θ * |x1 - x2 - x3 + x4| +
        P * |x2 - x4| * ((1 + P) * P * (|x3 - x4| + |x1 - x2|)) := by
        apply add_le_add
        · rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hP0 (by nlinarith))]
          exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_nonneg hP0]
          exact mul_le_mul_of_nonneg_left (hq1.trans hdiff) (mul_nonneg hP0 (abs_nonneg _))
    _ ≤ _ := by
        have hA : P * |x2 - x4| * ((1 + P) * P * (|x3 - x4| + |x1 - x2|)) =
            (P * P * (1 + P)) * ((|x1 - x2| + |x3 - x4|) * |x2 - x4|) := by ring
        rw [hA]
        have hPP : P * P * (1 + P) ≤ lam ^ 2 * (1 + lam) := by
          rw [pow_two]
          exact mul_le_mul (mul_le_mul hPl hPl hP0 hl0) (by linarith) (by linarith)
            (mul_nonneg hl0 hl0)
        have := mul_le_mul_of_nonneg_right hPP
          (mul_nonneg (add_nonneg (abs_nonneg (x1 - x2)) (abs_nonneg (x3 - x4))) (abs_nonneg (x2 - x4)))
        linarith

/-- One chain step, second order, with the route input taking four values. -/
private lemma kst_step2 {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ qd d)
    (s : Fin d → ℝ) (j : Fin d) (hs : ∀ i, i ≠ j → |s i - 1 / d| ≤ r)
    (hs01 : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    {x1 x2 x3 x4 : ℝ} (h1 : |x1 - 1 / d| ≤ r) (h3 : |x3 - 1 / d| ≤ r)
    (h01 : (0 ≤ x1 ∧ x1 ≤ 1) ∧ (0 ≤ x2 ∧ x2 ≤ 1) ∧ (0 ≤ x3 ∧ x3 ≤ 1) ∧ (0 ≤ x4 ∧ x4 ≤ 1)) :
    |SCAng.fwdV (lamc d) (Function.update s j x1) - SCAng.fwdV (lamc d) (Function.update s j x2) -
        SCAng.fwdV (lamc d) (Function.update s j x3) + SCAng.fwdV (lamc d) (Function.update s j x4)| ≤
      K5.stepEnv d r * |x1 - x2 - x3 + x4| +
        lamc d ^ 2 * (1 + lamc d) * ((|x1 - x2| + |x3 - x4|) * |x2 - x4|) := by
  simp only [K5.fwdV_update]
  obtain ⟨hE13, -, -, hP0⟩ := kst_env hd hr0 hrq s j hs h1 h3
  have hPl : K5.sideW d s j ≤ lamc d := by
    have hl := lamc_pos hd
    have : ∏ i ∈ univ.erase j, (1 - s i) ≤ 1 :=
      prod_le_one₀ (fun i _ => by linarith [(hs01 i).2]) (fun i _ => by linarith [(hs01 i).1])
    calc K5.sideW d s j = lamc d * ∏ i ∈ univ.erase j, (1 - s i) := rfl
      _ ≤ lamc d * 1 := mul_le_mul_of_nonneg_left this hl.le
      _ = lamc d := mul_one _
  exact kst_step2_core hP0 hPl hE13 h01.1 h01.2.1 h01.2.2.1 h01.2.2.2

private lemma kst_phi_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (1 + x) - y / (1 + y) = (x - y) * (1 / ((1 + x) * (1 + y))) := by
  have : 1 + x ≠ 0 := by linarith
  have : 1 + y ≠ 0 := by linarith
  field_simp
  ring

/-- Core of the branching bound in the variables `X = A(1−u)(1−h)`. -/
private lemma kst_branch_core {A lam u u' h h' : ℝ} (hA0 : 0 ≤ A) (hAl : A ≤ lam)
    (hu : 0 ≤ u ∧ u ≤ 1) (hu' : 0 ≤ u' ∧ u' ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1) (hh' : 0 ≤ h' ∧ h' ≤ 1) :
    |(A * ((1 - u) * (1 - h))) / (1 + A * ((1 - u) * (1 - h))) -
        (A * ((1 - u') * (1 - h))) / (1 + A * ((1 - u') * (1 - h))) -
        (A * ((1 - u) * (1 - h'))) / (1 + A * ((1 - u) * (1 - h'))) +
        (A * ((1 - u') * (1 - h'))) / (1 + A * ((1 - u') * (1 - h')))| ≤
      lam * (1 + 2 * lam * (1 + lam)) * (|u - u'| * |h - h'|) := by
  have hX : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ A * ((1 - x) * (1 - y)) ∧ A * ((1 - x) * (1 - y)) ≤ A := by
    intro x y hx0 hx1 hy0 hy1
    have h0 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have h1 : (1 - x) * (1 - y) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hA0 h0, by nlinarith⟩
  obtain ⟨hX10, hX1A⟩ := hX u h hu.1 hu.2 hh.1 hh.2
  obtain ⟨hX20, hX2A⟩ := hX u h' hu.1 hu.2 hh'.1 hh'.2
  obtain ⟨hX30, hX3A⟩ := hX u' h hu'.1 hu'.2 hh.1 hh.2
  obtain ⟨hX40, hX4A⟩ := hX u' h' hu'.1 hu'.2 hh'.1 hh'.2
  have e12 : A * ((1 - u) * (1 - h)) - A * ((1 - u) * (1 - h')) = A * (h' - h) * (1 - u) := by ring
  have e34 : A * ((1 - u') * (1 - h)) - A * ((1 - u') * (1 - h')) = A * (h' - h) * (1 - u') := by
    ring
  have e31 : A * ((1 - u') * (1 - h)) - A * ((1 - u) * (1 - h)) = A * (1 - h) * (u - u') := by ring
  have e42 : A * ((1 - u') * (1 - h')) - A * ((1 - u) * (1 - h')) = A * (1 - h') * (u - u') := by
    ring
  have p12 := kst_phi_sub hX10 hX20
  have p34 := kst_phi_sub hX30 hX40
  generalize A * ((1 - u) * (1 - h)) = X1 at *
  generalize A * ((1 - u) * (1 - h')) = X2 at *
  generalize A * ((1 - u') * (1 - h)) = X3 at *
  generalize A * ((1 - u') * (1 - h')) = X4 at *
  have hid : X1 / (1 + X1) - X3 / (1 + X3) - X2 / (1 + X2) + X4 / (1 + X4) =
      A * (h' - h) * ((u' - u) * (1 / ((1 + X1) * (1 + X2))) +
        (1 - u') * (1 / ((1 + X1) * (1 + X2)) - 1 / ((1 + X3) * (1 + X4)))) := by
    have : X1 / (1 + X1) - X3 / (1 + X3) - X2 / (1 + X2) + X4 / (1 + X4) =
        (X1 / (1 + X1) - X2 / (1 + X2)) - (X3 / (1 + X3) - X4 / (1 + X4)) := by ring
    rw [this, p12, p34, e12, e34]
    ring
  rw [hid]
  have hm1 : 0 ≤ 1 / ((1 + X1) * (1 + X2)) ∧ 1 / ((1 + X1) * (1 + X2)) ≤ 1 := by
    have : 1 ≤ (1 + X1) * (1 + X2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact this⟩
  have hm12 : |1 / ((1 + X1) * (1 + X2)) - 1 / ((1 + X3) * (1 + X4))| ≤
      2 * A * (1 + A) * |u - u'| := by
    have : 1 / ((1 + X1) * (1 + X2)) - 1 / ((1 + X3) * (1 + X4)) =
        ((X3 - X1) * (1 + X4) + (1 + X1) * (X4 - X2)) *
          (1 / ((1 + X1) * (1 + X2) * ((1 + X3) * (1 + X4)))) := by
      have : 1 + X1 ≠ 0 := by linarith
      have : 1 + X2 ≠ 0 := by linarith
      have : 1 + X3 ≠ 0 := by linarith
      have : 1 + X4 ≠ 0 := by linarith
      field_simp
      ring
    rw [this, abs_mul, e31, e42]
    have hb : |1 / ((1 + X1) * (1 + X2) * ((1 + X3) * (1 + X4)))| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      have h12 : 1 ≤ (1 + X1) * (1 + X2) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      have h34 : 1 ≤ (1 + X3) * (1 + X4) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact one_le_mul_of_one_le_of_one_le h12 h34
    have hh1 : |A * (1 - h)| ≤ A := by
      rw [abs_of_nonneg (mul_nonneg hA0 (by linarith [hh.2]))]
      calc A * (1 - h) ≤ A * 1 := mul_le_mul_of_nonneg_left (by linarith [hh.1]) hA0
        _ = A := mul_one A
    have hh2 : |A * (1 - h')| ≤ A := by
      rw [abs_of_nonneg (mul_nonneg hA0 (by linarith [hh'.2]))]
      calc A * (1 - h') ≤ A * 1 := mul_le_mul_of_nonneg_left (by linarith [hh'.1]) hA0
        _ = A := mul_one A
    have hn : |A * (1 - h) * (u - u') * (1 + X4) + (1 + X1) * (A * (1 - h') * (u - u'))| ≤
        2 * A * (1 + A) * |u - u'| := by
      calc _ ≤ |A * (1 - h) * (u - u') * (1 + X4)| + |(1 + X1) * (A * (1 - h') * (u - u'))| :=
            abs_add_le _ _
        _ = |A * (1 - h)| * |u - u'| * (1 + X4) + (1 + X1) * (|A * (1 - h')| * |u - u'|) := by
            rw [abs_mul (A * (1 - h) * (u - u')), abs_mul (A * (1 - h)),
              abs_mul (1 + X1), abs_mul (A * (1 - h')), abs_of_pos (by linarith : 0 < 1 + X4),
              abs_of_pos (by linarith : 0 < 1 + X1)]
        _ ≤ A * |u - u'| * (1 + A) + (1 + A) * (A * |u - u'|) := by
            apply add_le_add
            · exact mul_le_mul (mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)) (by linarith)
                (by linarith) (mul_nonneg hA0 (abs_nonneg _))
            · exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hh2 (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
        _ = _ := by ring
    calc _ ≤ (2 * A * (1 + A) * |u - u'|) * 1 :=
          mul_le_mul hn hb (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hu1 : |1 - u'| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
  have hl0 : 0 ≤ lam := le_trans hA0 hAl
  calc _ = A * |h - h'| * |(u' - u) * (1 / ((1 + X1) * (1 + X2))) +
          (1 - u') * (1 / ((1 + X1) * (1 + X2)) - 1 / ((1 + X3) * (1 + X4)))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_sub_comm h' h]
    _ ≤ A * |h - h'| * (|u - u'| * 1 + 1 * (2 * A * (1 + A) * |u - u'|)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA0 (abs_nonneg _))
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hm1.1, abs_sub_comm u' u]
        exact add_le_add (mul_le_mul_of_nonneg_left hm1.2 (abs_nonneg _))
          (mul_le_mul hu1 hm12 (abs_nonneg _) zero_le_one)
    _ = A * (1 + 2 * A * (1 + A)) * (|u - u'| * |h - h'|) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have : 1 + 2 * A * (1 + A) ≤ 1 + 2 * lam * (1 + lam) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hAl (by norm_num : (0:ℝ) ≤ 2))
            (by linarith : 1 + A ≤ 1 + lam) (by linarith) (by linarith)
          linarith
        exact mul_le_mul hAl this (by positivity) hl0

/-- The branching vertex: two distinct children vary (`projection.md:89`). -/
private lemma kst_branch {d : ℕ} (hd : 2 ≤ d) (q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {ie ia : Fin d} (hne : ie ≠ ia) {u u' h h' : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hu' : 0 ≤ u' ∧ u' ≤ 1)
    (hh : 0 ≤ h ∧ h ≤ 1) (hh' : 0 ≤ h' ∧ h' ≤ 1) :
    |SCAng.fwdV (lamc d) (Function.update (Function.update q ie u) ia h) -
        SCAng.fwdV (lamc d) (Function.update (Function.update q ie u') ia h) -
        SCAng.fwdV (lamc d) (Function.update (Function.update q ie u) ia h') +
        SCAng.fwdV (lamc d) (Function.update (Function.update q ie u') ia h')| ≤
      lamc d * (1 + 2 * lamc d * (1 + lamc d)) * (|u - u'| * |h - h'|) := by
  have hR0 : 0 ≤ ∏ i ∈ (univ.erase ia).erase ie, (1 - q i) :=
    prod_nonneg (fun i _ => by linarith [(hq i).2])
  have hR1 : ∏ i ∈ (univ.erase ia).erase ie, (1 - q i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [(hq i).2]) (fun i _ => by linarith [(hq i).1])
  have hprod : ∀ x y : ℝ, ∏ i, (1 - Function.update (Function.update q ie x) ia y i) =
      (1 - y) * ((1 - x) * ∏ i ∈ (univ.erase ia).erase ie, (1 - q i)) := by
    intro x y
    rw [← Finset.mul_prod_erase univ _ (mem_univ ia), Function.update_self,
      ← Finset.mul_prod_erase (univ.erase ia) _ (mem_erase.2 ⟨hne, mem_univ ie⟩),
      Function.update_of_ne hne, Function.update_self]
    congr 2
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hi)),
      Function.update_of_ne (ne_of_mem_erase hi)]
  have hl := lamc_pos hd
  have hfw : ∀ x y : ℝ, SCAng.fwdV (lamc d) (Function.update (Function.update q ie x) ia y) =
      (lamc d * ∏ i ∈ (univ.erase ia).erase ie, (1 - q i)) * ((1 - x) * (1 - y)) /
        (1 + (lamc d * ∏ i ∈ (univ.erase ia).erase ie, (1 - q i)) * ((1 - x) * (1 - y))) := by
    intro x y
    unfold SCAng.fwdV
    rw [hprod]
    ring_nf
  simp only [hfw]
  apply kst_branch_core (mul_nonneg hl.le hR0) _ hu hu' hh hh'
  calc lamc d * ∏ i ∈ (univ.erase ia).erase ie, (1 - q i) ≤ lamc d * 1 :=
        mul_le_mul_of_nonneg_left hR1 hl.le
    _ = lamc d := mul_one _

/-- Propagation of the mixed difference up a chain (`projection.md:89`). -/
private lemma kst_seq_mixed {α θ Kμ Ks X : ℝ} (hθ : 0 ≤ θ)
    (hslack' : ∀ k : ℕ, θ * Kμ * dpow n (α * (X - k - 1)) + Ks * dpow n (α * (X - k)) ≤
      Kμ * dpow n (α * (X - k))) :
    ∀ (l : ℕ) (μ : ℕ → ℝ), (∀ k, k < l → |μ k| ≤ θ * |μ (k + 1)| + Ks * dpow n (α * (X - k))) →
      |μ l| ≤ Kμ * dpow n (α * (X - l)) → ∀ k, k ≤ l → |μ k| ≤ Kμ * dpow n (α * (X - k)) := by
  intro l μ hstep hbase
  have key : ∀ j k, k + j = l → |μ k| ≤ Kμ * dpow n (α * (X - k)) := by
    intro j
    induction j with
    | zero => intro k hk; rw [show k = l by omega]; exact hbase
    | succ j ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have h2 := hstep k (by omega)
      have h3 := hslack' k
      push_cast at h1
      have : θ * |μ (k + 1)| ≤ θ * (Kμ * dpow n (α * (X - (k + 1)))) :=
        mul_le_mul_of_nonneg_left h1 hθ
      have e : X - (k + 1 : ℝ) = X - k - 1 := by ring
      rw [e] at this
      nlinarith
  intro k hk
  exact key (l - k) k (by omega)

/-! ## 3. Tree lemmas: cuts commute, values off the cut -/

private lemma kst_cutAt_leaf (a : Pos n) : cutAt (leaf : PTree n) a = leaf := by cases a <;> rfl

private lemma kst_cutAt_comm : ∀ (T : PTree n) (p a : Pos n),
    cutAt (cutAt T p) a = cutAt (cutAt T a) p
  | T, [], a => by rw [cutAt_nil_k6t, kst_cutAt_leaf, cutAt_nil_k6t]
  | T, _ :: _, [] => by rw [cutAt_nil_k6t, cutAt_nil_k6t, kst_cutAt_leaf]
  | leaf, i :: p, j :: a => by simp only [cutAt]
  | node c, i :: p, j :: a => by
      simp only [cutAt]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki
        by_cases hkj : k = j
        · subst hkj; simp only [if_true]; exact kst_cutAt_comm (c k) p a
        · simp only [if_true, if_neg hkj]
      · by_cases hkj : k = j
        · subst hkj; simp only [if_true, if_neg hki]
        · simp only [if_neg hki, if_neg hkj]

private lemma kst_cutAt_below : ∀ (T : PTree n) (a p : Pos n), a <+: p →
    cutAt (cutAt T p) a = cutAt T a
  | T, [], p, _ => by rw [cutAt_nil_k6t, cutAt_nil_k6t]
  | T, _ :: _, [], h => absurd h.length_le (by simp)
  | leaf, i :: a, j :: p, _ => by simp only [cutAt]
  | node c, i :: a, j :: p, h => by
      obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      simp only [cutAt]
      congr 1; funext k
      by_cases hk : k = i
      · subst hk; simp only [if_true]; exact kst_cutAt_below (c k) a p h'
      · simp only [hk, if_false]

private lemma kst_occ_cutAt_incomp (T : PTree n) (h : Pos n → ℝ) {p γ : Pos n}
    (h1 : ¬ p <+: γ) (h2 : ¬ γ <+: p) : Bridge.occ (cutAt T p) h γ = Bridge.occ T h γ := by
  unfold Bridge.occ; rw [sub_cutAt_incomp_k6t T p γ h1 h2]

/-- Off the promotion route the recalculated values do not see the promotion. -/
private lemma kst_tvO_cut (T : PTree n) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) {p γ : Pos n}
    (h1 : ¬ p <+: γ) (h2 : ¬ γ <+: p) : tvO (cutAt T p) σ a pa γ = tvO T σ a pa γ := by
  unfold tvO; rw [kst_cutAt_comm]; exact kst_occ_cutAt_incomp _ _ h1 h2

/-- A promotion below `a` does not change the recalculated values. -/
private lemma kst_tvO_below (T : PTree n) (σ : Pos n → Bool) {a p : Pos n} (pa : ℝ)
    (hap : a <+: p) : tvO (cutAt T p) σ a pa = tvO T σ a pa := by
  unfold tvO; rw [kst_cutAt_below T a p hap]

private lemma kst_tvO01 (hd : 2 ≤ n + 1) (T : PTree n) (σ : Pos n → Bool) (a γ : Pos n) :
    0 ≤ tvO T σ a (pN n) γ ∧ tvO T σ a (pN n) γ ≤ 1 := by
  unfold tvO
  apply Bridge.occ_mem hd
  intro δ
  split_ifs
  · constructor
    · unfold pN; positivity
    · unfold pN
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      exact this
  · unfold sp bv; split_ifs <;> norm_num

/-- A child of `w` off the route `p` is incomparable with `p`. -/
private lemma kst_incomp_child {w p : Pos n} {c : Fin (n + 1)} (_hwp : w <+: p)
    (hlen : w.length < p.length) (hne : p.take (w.length + 1) ≠ w ++ [c]) :
    ¬ (w ++ [c]) <+: p ∧ ¬ p <+: (w ++ [c]) := by
  have hl : (w ++ [c]).length = w.length + 1 := by simp
  refine ⟨fun h => hne ?_, fun h => hne ?_⟩
  · rw [List.prefix_iff_eq_take.mp h, hl]
  · have h1 := h.length_le
    rw [hl] at h1
    have h2 : p = w ++ [c] := h.eq_of_length (by rw [hl]; omega)
    rw [show w.length + 1 = p.length by omega, List.take_length]; exact h2

/-! ## 4. The promotion change along `p` at every depth (cf. `contraction_k6t`) -/

private lemma kst_contr (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {α₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (hK5 : K5Chain_k6t n b α₂) {T0 : PTree n} {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) (st st' σ : Pos n → Bool) {p : Pos n}
    (hT' : actT b T0 stopped st' = cutAt (actT b T0 stopped st) p) {m : ℕ}
    (hmp : m * L ≤ p.length) (hreg : ∀ i < m, isRegOf L b T0 stopped (p.take (i * L)) = true)
    (j : ℕ) :
    |tv (actT b T0 stopped st) σ (p.take j) - tv (actT b T0 stopped st') σ (p.take j)|
      ≤ dpow n (α₂ * ((m : ℝ) * L - j)) := by
  have hq1 : ∀ γ, |tv (actT b T0 stopped st) σ γ - tv (actT b T0 stopped st') σ γ| ≤ 1 := by
    intro γ
    have e1 := tv01_k6t hd (actT b T0 stopped st) σ γ
    have e2 := tv01_k6t hd (actT b T0 stopped st') σ γ
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  by_cases hj : m * L ≤ j
  · refine (hq1 _).trans (one_le_dpow_k6t ?_)
    have : ((m * L : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at this
    nlinarith
  push Not at hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hj
    · exact h
  obtain ⟨h1, h2, h3⟩ := chain_facts_k6t hd hL hm hstop st σ p hmp hreg
  obtain ⟨h1', -, h3'⟩ := chain_facts_k6t hd hL hm hstop st' σ p hmp hreg
  set l := m * L - j with hl
  have hal : j + l = m * L := by omega
  have hnode : ∀ k ≤ l, p.take j ++ K5.node (fun i => chJ_k6t p (j + i)) k = p.take (j + k) := by
    intro k hk
    rw [← node_chJ_k6t p j (by omega), node_shift_k6t, node_chJ_k6t p _ (by omega)]
  have key := hK5 l (fun i => chJ_k6t p (j + i))
    (fun δ => tv (actT b T0 stopped st) σ (p.take j ++ δ))
    (fun δ => tv (actT b T0 stopped st') σ (p.take j ++ δ))
    (fun k hk => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h1 (j + k) (by omega))
    (fun k hk => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h1' (j + k) (by omega))
    (fun k hk i hi => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h2 (j + k) (by omega) i hi)
    (fun k hk i hi => by
      simp only [← List.append_assoc, hnode k hk.le]
      obtain ⟨hi1, hi2⟩ := side_incomp_k6t p (k := j + k) (by omega) hi
      rw [hT', tv_cutAt_k6t _ σ hi1 hi2])
    (by simp only [← List.append_assoc, hnode l le_rfl, hal]; exact h3)
    (by
      simp only [hnode l le_rfl, hal]
      simpa using SCAng.sand_mem hd hb h3')
  have hlr : (l : ℝ) = (m : ℝ) * L - j := by
    have e3 : ((m * L - j : ℕ) : ℝ) = ((m * L : ℕ) : ℝ) - ((j : ℕ) : ℝ) := Nat.cast_sub hj.le
    rw [hl, e3]; push_cast; ring
  simp only [List.append_nil] at key
  calc _ ≤ _ := key
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α₂ * (l : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left (hq1 _) (by positivity)
    _ = dpow n (α₂ * ((m : ℝ) * L - j)) := by rw [mul_one, hlr]; rfl

/-! ## 5. The recalculated chain values lie in `I_b` -/

private lemma kst_hat_sand (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) {T : PTree n}
    {σ : Pos n → Bool} {J : ℕ → Fin (n + 1)} {N : ℕ}
    (hq' : ∀ k < N, tvO T σ (K5.node J N) (pN n) (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i])))
    (hside : ∀ k < N, ∀ i, i ≠ J k →
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv T σ (K5.node J k ++ [i] ++ δ)))
    (hagree : ∀ k < N, ∀ i, i ≠ J k →
      tv T σ (K5.node J k ++ [i]) = tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i]))
    (hhat : tvO T σ (K5.node J N) (pN n) (K5.node J N) = 1 / ((n + 1 : ℕ) : ℝ)) :
    ∀ k ≤ N, tvO T σ (K5.node J N) (pN n) (K5.node J k) ∈ SCAng.sandI (n + 1) b := by
  have hupd : ∀ k, Function.update (fun i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i]))
      (J k) (tvO T σ (K5.node J N) (pN n) (K5.node J (k + 1))) =
      fun i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i]) := by
    intro k
    funext i
    by_cases hi : i = J k
    · subst hi; rw [Function.update_self, K5.node_succ]
    · rw [Function.update_of_ne hi]
  refine K5.route_mem hd hb N (fun k => tvO T σ (K5.node J N) (pN n) (K5.node J k))
    (fun k i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i])) J (fun k hk => ?_)
    (fun k hk i hi => ?_) ?_
  · show tvO T σ (K5.node J N) (pN n) (K5.node J k) = _
    rw [hupd k]; exact hq' k hk
  · rw [← hagree k hk i hi]
    have := SCAng.sand_mem hd hb (hside k hk i hi)
    simpa using this
  · show tvO T σ (K5.node J N) (pN n) (K5.node J N) ∈ _
    rw [hhat]; exact SCAng.sand_fixed hd hb

/-- `1/d < f(0) = λ_c/(1+λ_c)`. -/
private lemma kst_inv_lt_fwd0 (hd : 2 ≤ n + 1) :
    1 / ((n + 1 : ℕ) : ℝ) < SCAng.fwd (n + 1) 0 := by
  have hfix := SCAng.fwd_fixed (d := n + 1) hd
  have hl := lamc_pos hd
  set q : ℝ := (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) with hq
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hb0 : 0 ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hb1 : 1 - 1 / ((n + 1 : ℕ) : ℝ) < 1 := by
    have : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hq0 : 0 ≤ q := pow_nonneg hb0 _
  have hq1 : q < 1 := pow_lt_one₀ hb0 hb1 (by omega)
  rw [SCAng.fwd_def] at hfix
  have hcast : (((n + 1 : ℕ) : ℝ)) = ((n : ℝ) + 1) := by push_cast; ring
  rw [← hfix, SCAng.fwd_def]
  simp only [sub_zero, one_pow, mul_one]
  have hlq : lamc (n + 1) * q < lamc (n + 1) := by nlinarith
  have hx0 : 0 ≤ lamc (n + 1) * q := mul_nonneg hl.le hq0
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Three points of `I_b` combine into `I_1` for large `b`. -/
private lemma kst_comb (hd : 2 ≤ n + 1) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ x y w : ℝ, x ∈ SCAng.sandI (n + 1) b →
      y ∈ SCAng.sandI (n + 1) b → w ∈ SCAng.sandI (n + 1) b → x + y - w ∈ SCAng.sandI (n + 1) 1 := by
  obtain ⟨C, hC, hnear⟩ := K5.sandI_near hd
  have hlt := kst_inv_lt_fwd0 hd
  set ε := min (1 / ((n + 1 : ℕ) : ℝ)) (SCAng.fwd (n + 1) 0 - 1 / ((n + 1 : ℕ) : ℝ)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by linarith)
  obtain ⟨b₀, hb₀, hb⟩ := K5.exists_b0 hC (show 0 < ε / 3 by linarith)
  refine ⟨b₀, hb₀, fun b hbb x y w hx hy hw => ?_⟩
  have hb1 : 1 ≤ b := le_trans hb₀ hbb
  have h1 := (hnear b hb1 x hx).trans (hb b hbb)
  have h2 := (hnear b hb1 y hy).trans (hb b hbb)
  have h3 := (hnear b hb1 w hw).trans (hb b hbb)
  rw [abs_le] at h1 h2 h3
  have hf0 : 0 ≤ SCAng.fwd (n + 1) 0 := SCAng.fwd_nonneg hd (by norm_num)
  rw [SCAng.sandI_one, Set.uIcc_of_ge hf0, Set.mem_Icc]
  have e1 : ε ≤ 1 / ((n + 1 : ℕ) : ℝ) := min_le_left _ _
  have e2 : ε ≤ SCAng.fwd (n + 1) 0 - 1 / ((n + 1 : ℕ) : ℝ) := min_le_right _ _
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## 6. The mixed difference of the forward values along the common route of `a` and `p` -/

private lemma kst_D2 {α x1 x2 y c : ℝ} (hα : 0 ≤ α) (h : y - c ≤ x1 + x2) :
    dpow n (α * x1) * dpow n (α * x2) ≤ dpow n (-(α * c)) * dpow n (α * y) := by
  rw [dpow_mul_k6t, show α * x1 + α * x2 = α * (x1 + x2) by ring]
  exact dpow_shift_k6t hα h

/-- The mixed second difference of the forward values on the common route of `a`, `p` (`projection.md:89`). -/
private lemma kst_mu (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) {T T' : PTree n} {σ : Pos n → Bool}
    {J : ℕ → Fin (n + 1)} {N W : ℕ} {p : Pos n} (hT' : T' = cutAt T p)
    (hq : ∀ k < N, tv T σ (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tv T σ (K5.node J k ++ [i])))
    (hq' : ∀ k < N, tv T' σ (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tv T' σ (K5.node J k ++ [i])))
    (hside : ∀ k < N, ∀ i, i ≠ J k →
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv T σ (K5.node J k ++ [i] ++ δ)))
    (hh1 : ∀ k < N, tvO T σ (K5.node J N) (pN n) (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i])))
    (hh2 : ∀ k < N, ∀ i, i ≠ J k →
      tv T σ (K5.node J k ++ [i]) = tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i]))
    (hh1' : ∀ k < N, tvO T' σ (K5.node J N) (pN n) (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tvO T' σ (K5.node J N) (pN n) (K5.node J k ++ [i])))
    (hh2' : ∀ k < N, ∀ i, i ≠ J k →
      tv T' σ (K5.node J k ++ [i]) = tvO T' σ (K5.node J N) (pN n) (K5.node J k ++ [i]))
    (hs1 : ∀ k ≤ N, tvO T σ (K5.node J N) (pN n) (K5.node J k) ∈ SCAng.sandI (n + 1) b)
    (hs2 : ∀ k ≤ N, tvO T' σ (K5.node J N) (pN n) (K5.node J k) ∈ SCAng.sandI (n + 1) b)
    {r θ : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ qd (n + 1)) (henv : K5.stepEnv (n + 1) r ≤ θ)
    (hθ : 0 ≤ θ)
    (hnear : ∀ x ∈ SCAng.sandI (n + 1) b, |x - 1 / ((n + 1 : ℕ) : ℝ)| ≤ r)
    (hW : W < N) (hwp : K5.node J W <+: p) (hbr : ¬ K5.node J (W + 1) <+: p)
    (hWp : W < p.length) {α E Kh Kμ : ℝ} (hα : 0 ≤ α) (hKh : 0 ≤ Kh)
    (he : ∀ j : ℕ, |tv T σ (p.take j) - tv T' σ (p.take j)| ≤ dpow n (α * (E - j)))
    (ha1 : ∀ j ≤ N, |tv T σ (K5.node J j) - tvO T σ (K5.node J N) (pN n) (K5.node J j)| ≤
      Kh * dpow n (α * ((N : ℝ) - j)))
    (ha2 : ∀ j ≤ N, |tv T' σ (K5.node J j) - tvO T' σ (K5.node J N) (pN n) (K5.node J j)| ≤
      Kh * dpow n (α * ((N : ℝ) - j)))
    (hbase : lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) * Kh *
      dpow n (-(α * 2)) ≤ Kμ)
    (hslack : θ * dpow n (-α) * Kμ +
      2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) ≤ Kμ) :
    ∀ k ≤ W, |tvO T σ (K5.node J N) (pN n) (K5.node J k) -
        tvO T' σ (K5.node J N) (pN n) (K5.node J k) - tv T σ (K5.node J k) +
        tv T' σ (K5.node J k)| ≤ Kμ * dpow n (α * ((N : ℝ) + E - W - k)) := by
  set a := K5.node J N with ha
  set X : ℝ := (N : ℝ) + E - W with hX
  set μ : ℕ → ℝ := fun k => tvO T σ a (pN n) (K5.node J k) - tvO T' σ a (pN n) (K5.node J k) -
    tv T σ (K5.node J k) + tv T' σ (K5.node J k) with hμ
  have hpk : ∀ k ≤ W, K5.node J k = p.take k := by
    intro k hk
    have h1 : K5.node J W = p.take W := by
      have := List.prefix_iff_eq_take.mp hwp
      rwa [Bridge.node_length] at this
    rw [← Bridge.node_take J hk, h1, List.take_take, min_eq_left hk]
  have hl0 := lamc_pos hd
  have hcm : 0 ≤ lamc (n + 1) ^ 2 * (1 + lamc (n + 1)) := by positivity
  -- sides off the route are common to the four value functions
  have hoff : ∀ k < W + 1, ∀ c, p.take (k + 1) ≠ K5.node J k ++ [c] →
      tv T' σ (K5.node J k ++ [c]) = tv T σ (K5.node J k ++ [c]) := by
    intro k hk c hc
    have hkw : K5.node J k <+: p := by rw [hpk k (by omega)]; exact List.take_prefix _ _
    have hkl : (K5.node J k).length < p.length := by rw [Bridge.node_length]; omega
    obtain ⟨i1, i2⟩ := kst_incomp_child (c := c) hkw hkl (by rw [Bridge.node_length]; exact hc)
    rw [hT']; exact tv_cutAt_k6t T σ i2 i1
  have hnext : ∀ k < W, p.take (k + 1) = K5.node J k ++ [J k] := by
    intro k hk; rw [← hpk (k + 1) (by omega), K5.node_succ]
  have hstep : ∀ k, k < W → |μ k| ≤ θ * |μ (k + 1)| +
      2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) *
        dpow n (α * (X - k)) := by
    intro k hk
    set S : Fin (n + 1) → ℝ := fun c => tv T σ (K5.node J k ++ [c]) with hS
    have hsideeq : ∀ c, c ≠ J k → tv T' σ (K5.node J k ++ [c]) = S c := by
      intro c hc
      apply hoff k (by omega) c
      rw [hnext k hk]
      intro h; exact hc (by simpa using (List.append_cancel_left h).symm)
    have hrep : ∀ (q : Pos n → ℝ), (∀ c, c ≠ J k → q (K5.node J k ++ [c]) = S c) →
        (fun c => q (K5.node J k ++ [c])) = Function.update S (J k) (q (K5.node J (k + 1))) := by
      intro q hq0
      funext c
      by_cases hc : c = J k
      · subst hc; rw [Function.update_self, K5.node_succ]
      · rw [Function.update_of_ne hc]; exact hq0 c hc
    have e1 : tvO T σ a (pN n) (K5.node J k) = SCAng.fwdV (lamc (n + 1))
        (Function.update S (J k) (tvO T σ a (pN n) (K5.node J (k + 1)))) := by
      rw [hh1 k (by omega), hrep _ (fun c hc => (hh2 k (by omega) c hc).symm)]
    have e2 : tvO T' σ a (pN n) (K5.node J k) = SCAng.fwdV (lamc (n + 1))
        (Function.update S (J k) (tvO T' σ a (pN n) (K5.node J (k + 1)))) := by
      rw [hh1' k (by omega), hrep _ (fun c hc => by
        rw [← hh2' k (by omega) c hc]; exact hsideeq c hc)]
    have e3 : tv T σ (K5.node J k) = SCAng.fwdV (lamc (n + 1))
        (Function.update S (J k) (tv T σ (K5.node J (k + 1)))) := by
      rw [hq k (by omega), hrep _ (fun c _ => rfl)]
    have e4 : tv T' σ (K5.node J k) = SCAng.fwdV (lamc (n + 1))
        (Function.update S (J k) (tv T' σ (K5.node J (k + 1)))) := by
      rw [hq' k (by omega), hrep _ hsideeq]
    have hsS : ∀ c, c ≠ J k → |S c - 1 / ((n + 1 : ℕ) : ℝ)| ≤ r := by
      intro c hc
      apply hnear
      have := SCAng.sand_mem hd hb (hside k (by omega) c hc)
      simpa using this
    have h2 := kst_step2 hd hr0 hrq S (J k) hsS (fun c => tv01_k6t hd T σ _)
      (x1 := tvO T σ a (pN n) (K5.node J (k + 1))) (x2 := tv T σ (K5.node J (k + 1)))
      (x3 := tvO T' σ a (pN n) (K5.node J (k + 1))) (x4 := tv T' σ (K5.node J (k + 1)))
      (hnear _ (hs1 (k + 1) (by omega))) (hnear _ (hs2 (k + 1) (by omega)))
      ⟨kst_tvO01 hd T σ a _, tv01_k6t hd T σ _, kst_tvO01 hd T' σ a _, tv01_k6t hd T' σ _⟩
    rw [← e1, ← e3, ← e2, ← e4] at h2
    have hμk : μ k = tvO T σ a (pN n) (K5.node J k) - tv T σ (K5.node J k) -
        tvO T' σ a (pN n) (K5.node J k) + tv T' σ (K5.node J k) := by simp only [hμ]; ring
    have hμk1 : |tvO T σ a (pN n) (K5.node J (k + 1)) - tv T σ (K5.node J (k + 1)) -
        tvO T' σ a (pN n) (K5.node J (k + 1)) + tv T' σ (K5.node J (k + 1))| = |μ (k + 1)| := by
      simp only [hμ]; congr 1; ring
    rw [hμk1] at h2
    have hb1 : |tvO T σ a (pN n) (K5.node J (k + 1)) - tv T σ (K5.node J (k + 1))| ≤
        Kh * dpow n (α * ((N : ℝ) - (k + 1 : ℕ))) := by
      rw [abs_sub_comm]; exact ha1 (k + 1) (by omega)
    have hb2 : |tvO T' σ a (pN n) (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))| ≤
        Kh * dpow n (α * ((N : ℝ) - (k + 1 : ℕ))) := by
      rw [abs_sub_comm]; exact ha2 (k + 1) (by omega)
    have hb3 : |tv T σ (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))| ≤
        dpow n (α * (E - (k + 1 : ℕ))) := by
      rw [hpk (k + 1) (by omega)]; exact he (k + 1)
    have hprod : (|tvO T σ a (pN n) (K5.node J (k + 1)) - tv T σ (K5.node J (k + 1))| +
        |tvO T' σ a (pN n) (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))|) *
        |tv T σ (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))| ≤
        2 * Kh * dpow n (-(α * 2)) * dpow n (α * (X - k)) := by
      have hkW : (k : ℝ) ≤ W := by exact_mod_cast hk.le
      have hD := kst_D2 (n := n) (x1 := (N : ℝ) - (k + 1 : ℕ)) (x2 := E - (k + 1 : ℕ))
        (y := X - k) (c := 2) hα (by rw [hX]; push_cast; linarith)
      calc _ ≤ (Kh * dpow n (α * ((N : ℝ) - (k + 1 : ℕ))) +
              Kh * dpow n (α * ((N : ℝ) - (k + 1 : ℕ)))) * dpow n (α * (E - (k + 1 : ℕ))) :=
            mul_le_mul (add_le_add hb1 hb2) hb3 (abs_nonneg _)
              (add_nonneg (mul_nonneg hKh (dpow_pos_k6t _).le) (mul_nonneg hKh (dpow_pos_k6t _).le))
        _ = 2 * Kh * (dpow n (α * ((N : ℝ) - (k + 1 : ℕ))) * dpow n (α * (E - (k + 1 : ℕ)))) := by
            ring
        _ ≤ 2 * Kh * (dpow n (-(α * 2)) * dpow n (α * (X - k))) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ = _ := by ring
    calc |μ k| ≤ K5.stepEnv (n + 1) r * |μ (k + 1)| + lamc (n + 1) ^ 2 * (1 + lamc (n + 1)) *
          ((|tvO T σ a (pN n) (K5.node J (k + 1)) - tv T σ (K5.node J (k + 1))| +
            |tvO T' σ a (pN n) (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))|) *
            |tv T σ (K5.node J (k + 1)) - tv T' σ (K5.node J (k + 1))|) := by rw [hμk]; exact h2
      _ ≤ θ * |μ (k + 1)| + lamc (n + 1) ^ 2 * (1 + lamc (n + 1)) *
          (2 * Kh * dpow n (-(α * 2)) * dpow n (α * (X - k))) :=
          add_le_add (mul_le_mul_of_nonneg_right henv (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hprod hcm)
      _ = _ := by ring
  -- the branching vertex
  have hbase' : |μ W| ≤ Kμ * dpow n (α * (X - W)) := by
    set w := K5.node J W with hw
    have hpW : p.take W = w := (hpk W le_rfl).symm
    set ie : Fin (n + 1) := p[W] with hie
    have hce : p.take (W + 1) = w ++ [ie] := by
      rw [List.take_succ_eq_append_getElem hWp, hpW]
    have hca : K5.node J (W + 1) = w ++ [J W] := K5.node_succ J W
    have hne : ie ≠ J W := by
      intro h; apply hbr; rw [hca, ← h, ← hce]; exact List.take_prefix _ _
    have hwl : w.length = W := Bridge.node_length J W
    have hwp' : w <+: p := hwp
    have hinc : ∀ c, c ≠ ie → ¬ (w ++ [c]) <+: p ∧ ¬ p <+: (w ++ [c]) := by
      intro c hc
      refine kst_incomp_child hwp' (by rw [hwl]; exact hWp) ?_
      rw [hwl, hce]; intro h; exact hc (by simpa using (List.append_cancel_left h).symm)
    set S : Fin (n + 1) → ℝ := fun c => tv T σ (w ++ [c]) with hS
    set u := tv T σ (w ++ [ie])
    set u' := tv T' σ (w ++ [ie])
    set h := tvO T σ a (pN n) (w ++ [J W])
    set h' := tv T σ (w ++ [J W])
    have hupd : ∀ (g : Pos n → ℝ) (x y : ℝ), g (w ++ [J W]) = y → g (w ++ [ie]) = x →
        (∀ c, c ≠ J W → c ≠ ie → g (w ++ [c]) = S c) →
        (fun c => g (w ++ [c])) = Function.update (Function.update S ie x) (J W) y := by
      intro g x y h1 h2 h3
      funext c
      by_cases hc : c = J W
      · subst hc; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hc]
        by_cases hc' : c = ie
        · subst hc'; rw [Function.update_self]; exact h2
        · rw [Function.update_of_ne hc']; exact h3 c hc hc'
    have f1 : tvO T σ a (pN n) w = SCAng.fwdV (lamc (n + 1))
        (Function.update (Function.update S ie u) (J W) h) := by
      rw [hh1 W hW, hupd _ u h rfl (hh2 W hW ie hne).symm
        (fun c hc _ => (hh2 W hW c hc).symm)]
    have f2 : tvO T' σ a (pN n) w = SCAng.fwdV (lamc (n + 1))
        (Function.update (Function.update S ie u') (J W) h) := by
      rw [hh1' W hW, hupd _ u' h ?_ (hh2' W hW ie hne).symm ?_]
      · obtain ⟨i1, i2⟩ := hinc (J W) hne.symm
        rw [hT']; exact kst_tvO_cut T σ a (pN n) i2 i1
      · intro c hc hc'
        rw [← hh2' W hW c hc]
        obtain ⟨i1, i2⟩ := hinc c hc'
        rw [hT']; exact tv_cutAt_k6t T σ i2 i1
    have f3 : tv T σ w = SCAng.fwdV (lamc (n + 1))
        (Function.update (Function.update S ie u) (J W) h') := by
      rw [hq W hW, hupd _ u h' rfl rfl (fun c _ _ => rfl)]
    have f4 : tv T' σ w = SCAng.fwdV (lamc (n + 1))
        (Function.update (Function.update S ie u') (J W) h') := by
      rw [hq' W hW, hupd _ u' h' ?_ rfl ?_]
      · obtain ⟨i1, i2⟩ := hinc (J W) hne.symm
        rw [hT']; exact tv_cutAt_k6t T σ i2 i1
      · intro c _ hc'
        obtain ⟨i1, i2⟩ := hinc c hc'
        rw [hT']; exact tv_cutAt_k6t T σ i2 i1
    have hbr' := kst_branch hd S (fun c => tv01_k6t hd T σ _) hne
      (u := u) (u' := u') (h := h) (h' := h') (tv01_k6t hd T σ _) (tv01_k6t hd T' σ _)
      (kst_tvO01 hd T σ a _) (tv01_k6t hd T σ _)
    rw [← f1, ← f2, ← f3, ← f4] at hbr'
    have hu : |u - u'| ≤ dpow n (α * (E - (W + 1 : ℕ))) := by
      have := he (W + 1); rwa [hce] at this
    have hh : |h - h'| ≤ Kh * dpow n (α * ((N : ℝ) - (W + 1 : ℕ))) := by
      have := ha1 (W + 1) (by omega)
      rw [hca, abs_sub_comm] at this; exact this
    have hD := kst_D2 (n := n) (x1 := E - (W + 1 : ℕ)) (x2 := (N : ℝ) - (W + 1 : ℕ))
      (y := X - W) (c := 2) hα (by rw [hX]; push_cast; linarith)
    have hΛ : 0 ≤ lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) := by positivity
    calc |μ W| ≤ lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) *
          (|u - u'| * |h - h'|) := by simpa only [hμ] using hbr'
      _ ≤ lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) *
          (dpow n (α * (E - (W + 1 : ℕ))) * (Kh * dpow n (α * ((N : ℝ) - (W + 1 : ℕ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu hh (abs_nonneg _) (dpow_pos_k6t _).le) hΛ
      _ = lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) * Kh *
          (dpow n (α * (E - (W + 1 : ℕ))) * dpow n (α * ((N : ℝ) - (W + 1 : ℕ)))) := by ring
      _ ≤ lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) * Kh *
          (dpow n (-(α * 2)) * dpow n (α * (X - W))) :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg hΛ hKh)
      _ ≤ Kμ * dpow n (α * (X - W)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbase (dpow_pos_k6t _).le
  have hslack' : ∀ k : ℕ, θ * Kμ * dpow n (α * (X - k - 1)) +
      2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) *
        dpow n (α * (X - k)) ≤ Kμ * dpow n (α * (X - k)) := by
    intro k
    have e : dpow n (α * (X - k - 1)) = dpow n (-α) * dpow n (α * (X - k)) := by
      rw [dpow_mul_k6t]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hslack (dpow_pos_k6t (n := n) (α * (X - k))).le
    nlinarith
  intro k hk
  have := kst_seq_mixed hθ hslack' W μ hstep hbase' k hk
  simpa only [hμ, hX, sub_sub] using this

/-! ## 7. The route induction down the chain of `a` -/

/-- The route induction down the chain of `a`, by the four-point identity (`projection.md:90`). -/
private lemma kst_ind {L : ℕ} (hL : 1 ≤ L) {T T' : PTree n} {isReg : Pos n → Bool} {σu : Bool}
    {σ : Pos n → Bool} {a : Pos n} {pa : ℝ} {m : ℕ} (ha : a.length = m * L)
    (hregc : ∀ k < m, isReg (a.take (k * L)) = true) {α' K U : ℝ} (hK : 0 ≤ K) {z : Pos n}
    (haz : ¬ a <+: z)
    (HA : ∀ k < m, ∀ s, |bA L T (some (a, pa)) σu σ (a.take (k * L)) s| ≤ dpow n (α' * L))
    (Hfin : ∀ k < m, a.take (k * L) <+: z → z.length < k * L + L →
      |bC L T (some (a, pa)) σu σ (a.take (k * L)) (z.drop (k * L)) -
          bC L T' (some (a, pa)) σu σ (a.take (k * L)) (z.drop (k * L)) -
          bC L T none σu σ (a.take (k * L)) (z.drop (k * L)) +
          bC L T' none σu σ (a.take (k * L)) (z.drop (k * L))| ≤ K * dpow n (α' * (U - k * L)))
    (Hstep : ∀ k < m, a.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |bA L T (some (a, pa)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T' (some (a, pa)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) +
          bA L T' none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
        |expC L T' isReg none σu σ f (z.take (k * L + L)) z| +
      |bA L T (some (a, pa)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
        |expC L T isReg none σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| +
      (if z.take (k * L + L) = a.take ((k + 1) * L) then
        |bA L T (some (a, pa)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
            bA L T' (some (a, pa)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
          |expC L T' isReg (some (a, pa)) σu σ f (z.take (k * L + L)) z -
            expC L T' isReg none σu σ f (z.take (k * L + L)) z|
      else 0) ≤ K * dpow n (α' * (U - k * L))) :
    ∀ (j k : ℕ), k + j + 1 = m → a.take (k * L) <+: z → ∀ f, z.length + 1 ≤ k * L + f →
      |expC L T isReg (some (a, pa)) σu σ f (a.take (k * L)) z -
          expC L T' isReg (some (a, pa)) σu σ f (a.take (k * L)) z -
          expC L T isReg none σu σ f (a.take (k * L)) z +
          expC L T' isReg none σu σ f (a.take (k * L)) z| ≤
        K * ((j : ℝ) + 1) * dpow n (α' * (U - k * L)) := by
  have hlenk : ∀ k, k ≤ m → (a.take (k * L)).length = k * L := by
    intro k hk; rw [List.length_take, ha]; exact min_eq_left (Nat.mul_le_mul_right L hk)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro k hkj hcz f hf
  have hk : k < m := by omega
  have hck := hlenk k hk.le
  have hzl : k * L ≤ z.length := by have := hcz.length_le; rw [hck] at this; exact this
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hD0 : 0 ≤ dpow n (α' * (U - k * L)) := (dpow_pos_k6t _).le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hKD : K * dpow n (α' * (U - k * L)) ≤ K * ((j : ℝ) + 1) * dpow n (α' * (U - k * L)) := by
    have := mul_nonneg hK hD0; nlinarith
  simp only [expC, if_pos hcz, if_pos (hregc k hk), hck]
  by_cases hlt : z.length < k * L + L
  · rw [if_pos hlt, if_pos hlt, if_pos hlt, if_pos hlt]
    exact (Hfin k hk hcz hlt).trans hKD
  · rw [if_neg hlt, if_neg hlt, if_neg hlt, if_neg hlt]
    have hr'z : z.take (k * L + L) <+: z := List.take_prefix _ _
    have hr'a : z.take (k * L + L) ≠ a := fun h => haz (h ▸ hr'z)
    have hne : ¬ (Option.map Prod.fst (some (a, pa)) = some (z.take (k * L + L))) := by
      simp only [Option.map_some, Option.some.injEq]; intro h; exact hr'a h.symm
    have hne' : ¬ (Option.map Prod.fst (none : Option (Pos n × ℝ)) =
        some (z.take (k * L + L))) := by simp
    rw [if_neg hne, if_neg hne, if_neg hne', if_neg hne']
    have hst := Hstep k hk hcz (by omega) f (by omega)
    set sl := (z.take (k * L + L)).drop (k * L)
    set A1 := bA L T (some (a, pa)) σu σ (a.take (k * L)) sl
    set A2 := bA L T' (some (a, pa)) σu σ (a.take (k * L)) sl
    set A3 := bA L T none σu σ (a.take (k * L)) sl
    set A4 := bA L T' none σu σ (a.take (k * L)) sl
    set Y1 := expC L T isReg (some (a, pa)) σu σ f (z.take (k * L + L)) z
    set Y2 := expC L T' isReg (some (a, pa)) σu σ f (z.take (k * L + L)) z
    set Y3 := expC L T isReg none σu σ f (z.take (k * L + L)) z
    set Y4 := expC L T' isReg none σu σ f (z.take (k * L + L)) z
    by_cases hcont : z.take (k * L + L) = a.take ((k + 1) * L)
    · rw [if_pos hcont] at hst
      have hk1 : k + 1 < m := by
        by_contra h
        have hkm : k + 1 = m := by omega
        apply hr'a
        rw [hcont, hkm, ← ha, List.take_length]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hcz1 : a.take ((k + 1) * L) <+: z := hcont ▸ hr'z
      have hIH := ih j' (by omega) (k + 1) (by omega) hcz1 f (by rw [add_mul, one_mul]; omega)
      rw [← hcont] at hIH
      have hid : A1 * Y1 - A2 * Y2 - A3 * Y3 + A4 * Y4 =
          (A1 - A2 - A3 + A4) * Y4 + A1 * (Y1 - Y2 - Y3 + Y4) + (A1 - A2) * (Y2 - Y4) +
            (A1 - A3) * (Y3 - Y4) := by ring
      rw [hid]
      have h2 : |A1 * (Y1 - Y2 - Y3 + Y4)| ≤ K * ((j' : ℝ) + 1) * dpow n (α' * (U - k * L)) := by
        rw [abs_mul]
        calc |A1| * |Y1 - Y2 - Y3 + Y4| ≤ dpow n (α' * L) *
              (K * ((j' : ℝ) + 1) * dpow n (α' * (U - ((k + 1 : ℕ) : ℝ) * L))) :=
            mul_le_mul (HA k hk sl) hIH (abs_nonneg _) (dpow_pos_k6t _).le
          _ = K * ((j' : ℝ) + 1) * (dpow n (α' * L) *
              dpow n (α' * (U - ((k + 1 : ℕ) : ℝ) * L))) := by ring
          _ = _ := by rw [dpow_mul_k6t]; congr 2; push_cast; ring
      calc _ ≤ |(A1 - A2 - A3 + A4) * Y4| + |A1 * (Y1 - Y2 - Y3 + Y4)| +
            |(A1 - A2) * (Y2 - Y4)| + |(A1 - A3) * (Y3 - Y4)| := by
            refine (abs_add_le _ _).trans ?_
            refine add_le_add ((abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
        _ ≤ K * dpow n (α' * (U - k * L)) + K * ((j' : ℝ) + 1) * dpow n (α' * (U - k * L)) := by
            simp only [abs_mul] at h2 ⊢
            linarith
        _ = K * (((j' + 1 : ℕ) : ℝ) + 1) * dpow n (α' * (U - k * L)) := by push_cast; ring
    · rw [if_neg hcont] at hst
      have hr'len : (z.take (k * L + L)).length = k * L + L := by
        rw [List.length_take]; omega
      have hinc1 : ¬ z.take (k * L + L) <+: a := by
        intro h
        apply hcont
        rw [List.prefix_iff_eq_take.mp h, hr'len, add_mul, one_mul]
      have hinc2 : ¬ a <+: z.take (k * L + L) := fun h => haz (h.trans hr'z)
      have e1 : Y1 = Y3 := k6s_expC_ov_incomp T isReg σu σ a pa z f _ hinc1 hinc2
      have e2 : Y2 = Y4 := k6s_expC_ov_incomp T' isReg σu σ a pa z f _ hinc1 hinc2
      rw [e1, e2]
      have hid : A1 * Y3 - A2 * Y4 - A3 * Y3 + A4 * Y4 =
          (A1 - A2 - A3 + A4) * Y4 + (A1 - A3) * (Y3 - Y4) := by ring
      rw [hid]
      calc _ ≤ |(A1 - A2 - A3 + A4) * Y4| + |(A1 - A3) * (Y3 - Y4)| := abs_add_le _ _
        _ ≤ K * dpow n (α' * (U - k * L)) := by simp only [abs_mul]; linarith
        _ ≤ _ := hKD

/-! ## 8. One block of the chain: the four shell vectors -/

/-- The body of `MixedBlock` at a fixed `L, M` (`SCProjDefs.lean:479`). -/
private abbrev MBody (n L : ℕ) (M : ℝ) : Prop :=
  ∀ (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ), kstCor L t s₁ s₂ δ₁ δ₂ →
    (∀ (τ : Pos n → Bool) (s : Pos n),
      |sd2 (fun x => blkA (𝕜 := ℝ) L x τ s) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |blkA (𝕜 := ℝ) L (bump t s₁ δ₁) τ s - blkA (𝕜 := ℝ) L t τ s| ≤ M * |δ₁|) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      |sd2 (fun x => blkC (𝕜 := ℝ) L x σ z) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |blkC (𝕜 := ℝ) L (bump t s₁ δ₁) σ z - blkC (𝕜 := ℝ) L t σ z| ≤ M * |δ₁|) ∧
    (|sd2 (fun x => fullV (𝕜 := ℝ) L x) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |fullV (𝕜 := ℝ) L (bump t s₁ δ₁) - fullV (𝕜 := ℝ) L t| ≤ M * |δ₁|)

/-- One block coefficient with shell changes at `ge` (promotion) and `ga` (recalculation). -/
private lemma kst_blk_f (hd : 2 ≤ n + 1) {L b : ℕ} (hb1 : 1 ≤ b) {M : ℝ}
    {f : (Pos n → ℝ) → ℝ}
    (hcg : ∀ x y : Pos n → ℝ, (∀ s, s.length = L → x s = y s) → f x = f y)
    (h1 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ → |f (bump t s₁ δ₁) - f t| ≤ M * |δ₁|)
    (h2 : ∀ t s₁ s₂ δ₁ δ₂, kstCor L t s₁ s₂ δ₁ δ₂ → |sd2 f t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂|)
    (hM0 : 0 ≤ M)
    (hcomb : ∀ x y w : ℝ, x ∈ SCAng.sandI (n + 1) b → y ∈ SCAng.sandI (n + 1) b →
      w ∈ SCAng.sandI (n + 1) b → x + y - w ∈ SCAng.sandI (n + 1) 1)
    {t1 t2 t3 t4 : Pos n → ℝ} {ga ge : Pos n} (hgaL : ga.length = L) (hgeL : ge.length = L)
    {De Da Dm : ℝ} (hDe : 0 ≤ De) (hDa : 0 ≤ Da) (hDm : 0 ≤ Dm)
    (Fs : ∀ γ : Pos n, γ.length = L → t1 γ ∈ SCAng.sandI (n + 1) b ∧ t2 γ ∈ SCAng.sandI (n + 1) b ∧
      t3 γ ∈ SCAng.sandI (n + 1) b ∧ t4 γ ∈ SCAng.sandI (n + 1) b)
    (Fa : ∀ γ : Pos n, γ.length = L → γ ≠ ga → t1 γ = t3 γ ∧ t2 γ = t4 γ)
    (Fe : ∀ γ : Pos n, γ.length = L → γ ≠ ge → t1 γ = t2 γ ∧ t3 γ = t4 γ)
    (hde : |t3 ge - t4 ge| ≤ De) (hda : |t2 ga - t4 ga| ≤ Da)
    (hdm : ge = ga → |t1 ga - t2 ga - t3 ga + t4 ga| ≤ Dm) :
    |f t1 - f t2 - f t3 + f t4| ≤ M * (De * Da + Dm) ∧ |f t1 - f t2| ≤ M * (De + Dm) := by
  have hs1 : ∀ γ : Pos n, γ.length = L → t1 γ ∈ SCAng.sandI (n + 1) 1 ∧
      t2 γ ∈ SCAng.sandI (n + 1) 1 ∧ t3 γ ∈ SCAng.sandI (n + 1) 1 ∧
      t4 γ ∈ SCAng.sandI (n + 1) 1 := by
    intro γ hγ
    obtain ⟨i1, i2, i3, i4⟩ := Fs γ hγ
    exact ⟨k6s_sand_one hd b hb1 i1, k6s_sand_one hd b hb1 i2, k6s_sand_one hd b hb1 i3,
      k6s_sand_one hd b hb1 i4⟩
  have hfirst : |f t1 - f t2| ≤ M * |t1 ge - t2 ge| := by
    have := kst_vl1 hcg h1 (t := t2) (t' := t1) (s0 := ge)
      (fun s hs hne => ((Fe s hs hne).1).symm) (fun s hs => ⟨(hs1 s hs).2.1, (hs1 s hs).1⟩)
    rw [abs_sub_comm (t1 ge)] at this
    rw [abs_sub_comm (t1 ge)]; exact this
  by_cases hge : ge = ga
  · subst hge
    have hag : ∀ s : Pos n, s.length = L → s ≠ ge → t1 s = t4 s ∧ t2 s = t4 s ∧ t3 s = t4 s :=
      fun s hs hne => ⟨((Fa s hs hne).1).trans ((Fe s hs hne).2), (Fa s hs hne).2,
        (Fe s hs hne).2⟩
    obtain ⟨-, i2, i3, i4⟩ := Fs ge hgeL
    have hm := kst_vl3 hcg h1 h2 hag hs1 (hcomb _ _ _ i2 i3 i4)
    have hdm' := hdm rfl
    refine ⟨hm.trans (mul_le_mul_of_nonneg_left ?_ hM0), hfirst.trans
      (mul_le_mul_of_nonneg_left ?_ hM0)⟩
    · have := mul_le_mul hda hde (abs_nonneg _) hDa
      linarith
    · calc |t1 ge - t2 ge| = |(t3 ge - t4 ge) + (t1 ge - t2 ge - t3 ge + t4 ge)| := by
            congr 1; ring
        _ ≤ |t3 ge - t4 ge| + |t1 ge - t2 ge - t3 ge + t4 ge| := abs_add_le _ _
        _ ≤ De + Dm := add_le_add hde hdm'
  · have hm := kst_vl2 hcg h2 hge (fun s hs hne => (Fe s hs hne).2) (fun s hs hne => (Fa s hs hne).2)
      (fun s hs hne => (Fa s hs hne).1) (fun s hs hne => (Fe s hs hne).1) hs1
    have e1 := Fa ge hgeL hge
    refine ⟨hm.trans ?_, hfirst.trans (mul_le_mul_of_nonneg_left ?_ hM0)⟩
    · have := mul_le_mul hde hda (abs_nonneg _) hDe
      have := mul_nonneg hM0 hDm
      nlinarith
    · rw [e1.1, e1.2]; linarith

/-- The block at a chain root `r`: no change off `p`; the bounds of `kst_blk_f` on `p`. -/
private lemma kst_blk (hd : 2 ≤ n + 1) {L b : ℕ} (hb1 : 1 ≤ b) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : MBody n L M)
    (hcomb : ∀ x y w : ℝ, x ∈ SCAng.sandI (n + 1) b → y ∈ SCAng.sandI (n + 1) b →
      w ∈ SCAng.sandI (n + 1) b → x + y - w ∈ SCAng.sandI (n + 1) 1)
    {T T' : PTree n} {σu : Bool} {σ : Pos n → Bool} {a p r ga : Pos n} (hgaL : ga.length = L)
    {De Da Dm : ℝ} (hDe : 0 ≤ De) (hDa : 0 ≤ Da) (hDm : 0 ≤ Dm)
    (Fs : ∀ γ : Pos n, γ.length = L →
      tf T σ (some (a, pN n)) (r ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T' σ (some (a, pN n)) (r ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T σ none (r ++ γ) ∈ SCAng.sandI (n + 1) b ∧ tf T' σ none (r ++ γ) ∈ SCAng.sandI (n + 1) b)
    (Fa : ∀ γ : Pos n, γ.length = L → γ ≠ ga →
      tf T σ (some (a, pN n)) (r ++ γ) = tf T σ none (r ++ γ) ∧
      tf T' σ (some (a, pN n)) (r ++ γ) = tf T' σ none (r ++ γ))
    (Fe : ∀ γ : Pos n, γ.length = L → ¬ (r ++ γ) <+: p →
      tf T σ (some (a, pN n)) (r ++ γ) = tf T' σ (some (a, pN n)) (r ++ γ) ∧
      tf T σ none (r ++ γ) = tf T' σ none (r ++ γ))
    (hde : r <+: p → ∃ ge : Pos n, ge.length = L ∧ r ++ ge <+: p ∧
      |tf T σ none (r ++ ge) - tf T' σ none (r ++ ge)| ≤ De)
    (hda : |tf T' σ (some (a, pN n)) (r ++ ga) - tf T' σ none (r ++ ga)| ≤ Da)
    (hdm : r ++ ga <+: p → |tf T σ (some (a, pN n)) (r ++ ga) - tf T' σ (some (a, pN n)) (r ++ ga) -
      tf T σ none (r ++ ga) + tf T' σ none (r ++ ga)| ≤ Dm) :
    (¬ r <+: p → ∀ s γ : Pos n,
      bA L T (some (a, pN n)) σu σ r s = bA L T' (some (a, pN n)) σu σ r s ∧
      bA L T none σu σ r s = bA L T' none σu σ r s ∧
      bC L T (some (a, pN n)) σu σ r γ = bC L T' (some (a, pN n)) σu σ r γ ∧
      bC L T none σu σ r γ = bC L T' none σu σ r γ) ∧
    (r <+: p → ∀ s γ : Pos n,
      |bA L T (some (a, pN n)) σu σ r s - bA L T' (some (a, pN n)) σu σ r s -
        bA L T none σu σ r s + bA L T' none σu σ r s| ≤ M * (De * Da + Dm) ∧
      |bC L T (some (a, pN n)) σu σ r γ - bC L T' (some (a, pN n)) σu σ r γ -
        bC L T none σu σ r γ + bC L T' none σu σ r γ| ≤ M * (De * Da + Dm) ∧
      |bA L T (some (a, pN n)) σu σ r s - bA L T' (some (a, pN n)) σu σ r s| ≤ M * (De + Dm)) := by
  have hB1 : 0 ≤ M * (De * Da + Dm) := mul_nonneg hM0 (add_nonneg (mul_nonneg hDe hDa) hDm)
  have hB2 : 0 ≤ M * (De + Dm) := mul_nonneg hM0 (add_nonneg hDe hDm)
  refine ⟨fun hrp s γ => ?_, fun hrp s γ => ?_⟩
  · have hall : ∀ γ : Pos n, γ.length = L →
        tf T σ (some (a, pN n)) (r ++ γ) = tf T' σ (some (a, pN n)) (r ++ γ) ∧
        tf T σ none (r ++ γ) = tf T' σ none (r ++ γ) :=
      fun γ hγ => Fe γ hγ (fun h => hrp ((List.prefix_append r γ).trans h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold bA; split_ifs
      · rfl
      · exact k6s_blkA_congr L _ _ (fun γ hγ => (hall γ hγ).1) _ s
    · unfold bA; split_ifs
      · rfl
      · exact k6s_blkA_congr L _ _ (fun γ hγ => (hall γ hγ).2) _ s
    · unfold bC; split_ifs
      · rfl
      · exact k6s_blkC_congr L _ _ (fun γ hγ => (hall γ hγ).1) _ γ
    · unfold bC; split_ifs
      · rfl
      · exact k6s_blkC_congr L _ _ (fun γ hγ => (hall γ hγ).2) _ γ
  · obtain ⟨ge, hgeL, hgep, hde'⟩ := hde hrp
    have Fe' : ∀ γ : Pos n, γ.length = L → γ ≠ ge →
        tf T σ (some (a, pN n)) (r ++ γ) = tf T' σ (some (a, pN n)) (r ++ γ) ∧
        tf T σ none (r ++ γ) = tf T' σ none (r ++ γ) := by
      intro γ hγ hne
      refine Fe γ hγ (fun h => hne ?_)
      have hl : (r ++ γ).length = (r ++ ge).length := by simp [hγ, hgeL]
      have := (List.prefix_of_prefix_length_le h hgep hl.le).eq_of_length hl
      exact List.append_cancel_left this
    have hdm' : ge = ga → |tf T σ (some (a, pN n)) (r ++ ga) - tf T' σ (some (a, pN n)) (r ++ ga) -
        tf T σ none (r ++ ga) + tf T' σ none (r ++ ga)| ≤ Dm := by
      intro h; subst h; exact hdm hgep
    have hA := kst_blk_f hd hb1 (f := fun x => blkA (𝕜 := ℝ) L x (fun γ => σ (r ++ γ)) s)
      (fun x y h => k6s_blkA_congr L x y h _ s)
      (fun t s₁ s₂ δ₁ δ₂ hc => ((hMb t s₁ s₂ δ₁ δ₂ hc).1 _ s).2)
      (fun t s₁ s₂ δ₁ δ₂ hc => ((hMb t s₁ s₂ δ₁ δ₂ hc).1 _ s).1) hM0 hcomb
      (t1 := fun γ => tf T σ (some (a, pN n)) (r ++ γ)) (t2 := fun γ => tf T' σ (some (a, pN n)) (r ++ γ))
      (t3 := fun γ => tf T σ none (r ++ γ)) (t4 := fun γ => tf T' σ none (r ++ γ))
      hgaL hgeL hDe hDa hDm Fs Fa Fe' hde' hda hdm'
    have hC := kst_blk_f hd hb1 (f := fun x => blkC (𝕜 := ℝ) L x (fun γ' => σ (r ++ γ')) γ)
      (fun x y h => k6s_blkC_congr L x y h _ γ)
      (fun t s₁ s₂ δ₁ δ₂ hc => ((hMb t s₁ s₂ δ₁ δ₂ hc).2.1 _ γ).2)
      (fun t s₁ s₂ δ₁ δ₂ hc => ((hMb t s₁ s₂ δ₁ δ₂ hc).2.1 _ γ).1) hM0 hcomb
      (t1 := fun γ => tf T σ (some (a, pN n)) (r ++ γ)) (t2 := fun γ => tf T' σ (some (a, pN n)) (r ++ γ))
      (t3 := fun γ => tf T σ none (r ++ γ)) (t4 := fun γ => tf T' σ none (r ++ γ))
      hgaL hgeL hDe hDa hDm Fs Fa Fe' hde' hda hdm'
    refine ⟨?_, ?_, ?_⟩
    · unfold bA; split_ifs
      · simpa using hB1
      · exact hA.1
    · unfold bC; split_ifs
      · simpa using hB1
      · exact hC.1
    · unfold bA; split_ifs
      · simpa using hB2
      · exact hA.2

/-! ## 9. The mixed coefficient: assembly along the chain -/

private lemma kst_D3 {α x1 x2 x3 y c : ℝ} (hα : 0 ≤ α) (h : y - c ≤ x1 + x2 + x3) :
    dpow n (α * x1) * dpow n (α * x2) * dpow n (α * x3) ≤ dpow n (-(α * c)) * dpow n (α * y) := by
  rw [dpow_mul_k6t, dpow_mul_k6t, show α * x1 + α * x2 + α * x3 = α * (x1 + x2 + x3) by ring]
  exact dpow_shift_k6t hα h

/-- The constant of the mixed bound. -/
private def KK (n : ℕ) (α' M Kh Kμ C₁ G Ks B Lr : ℝ) : ℝ :=
  (M * C₁ * (Kh + Kμ) + M * Kh * G + M * (1 + Kμ) * Ks + M * (Kh + Kμ)) *
    dpow n (-(α' * (3 * Lr + B + 1)))

private lemma KK_nonneg {α' M Kh Kμ C₁ G Ks B Lr : ℝ} (hM0 : 0 ≤ M) (hKh : 0 ≤ Kh)
    (hKμ : 0 ≤ Kμ) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G) (hKs : 0 ≤ Ks) :
    0 ≤ KK n α' M Kh Kμ C₁ G Ks B Lr := by
  unfold KK
  have := dpow_pos_k6t (n := n) (-(α' * (3 * Lr + B + 1)))
  have h1 : 0 ≤ M * C₁ * (Kh + Kμ) := mul_nonneg (mul_nonneg hM0 hC₁) (add_nonneg hKh hKμ)
  have h2 : 0 ≤ M * Kh * G := mul_nonneg (mul_nonneg hM0 hKh) hG
  have h3 : 0 ≤ M * (1 + Kμ) * Ks := mul_nonneg (mul_nonneg hM0 (by linarith)) hKs
  have h4 : 0 ≤ M * (Kh + Kμ) := mul_nonneg hM0 (add_nonneg hKh hKμ)
  exact mul_nonneg (by linarith) this.le

/-- The final block of a chain root (pure arithmetic). -/
private lemma kst_finbd {α' M Kh Kμ C₁ G Ks E W B U mL kL Lr zl : ℝ} (hα' : 0 ≤ α')
    (hM0 : 0 ≤ M) (hKh : 0 ≤ Kh) (hKμ : 0 ≤ Kμ) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G) (hKs : 0 ≤ Ks)
    (hU0 : 0 ≤ U) (hLr : 0 ≤ Lr) {P : Prop} {C1 C2 C3 C4 : ℝ}
    (hno : ¬ P → C1 = C2 ∧ C3 = C4)
    (hyes : P → |C1 - C2 - C3 + C4| ≤ M * (dpow n (α' * (E - (kL + Lr))) *
      (Kh * dpow n (α' * (mL - (kL + Lr)))) + Kμ * dpow n (α' * (mL + E - W - (kL + Lr)))))
    (hzl : zl < kL + Lr) (hU3 : P → U ≤ zl + mL + E + B + 1 - 2 * kL)
    (hU4 : U ≤ zl + mL - kL + E + B + 1 - W) :
    |C1 - C2 - C3 + C4| ≤ KK n α' M Kh Kμ C₁ G Ks B Lr * (U + 1) * dpow n (α' * (U - kL)) := by
  have hK0 := KK_nonneg (n := n) (α' := α') (B := B) (Lr := Lr) hM0 hKh hKμ hC₁ hG hKs
  have hDk := (dpow_pos_k6t (n := n) (α' * (U - kL))).le
  set P3 := dpow n (-(α' * (3 * Lr + B + 1))) with hP3
  have hP30 : 0 ≤ P3 := (dpow_pos_k6t _).le
  by_cases hP : P
  · have hb := hyes hP
    have h3 := hU3 hP
    have d1 := kst_D2 (n := n) (x1 := E - (kL + Lr)) (x2 := mL - (kL + Lr)) (y := U - kL)
      (c := 3 * Lr + B + 1) hα' (by linarith)
    have d2 := dpow_shift_k6t (n := n) (x := mL + E - W - (kL + Lr)) (y := U - kL)
      (c := 3 * Lr + B + 1) hα' (by linarith)
    have hQ := mul_nonneg hP30 hDk
    calc _ ≤ M * (Kh * (dpow n (α' * (E - (kL + Lr))) * dpow n (α' * (mL - (kL + Lr)))) +
          Kμ * dpow n (α' * (mL + E - W - (kL + Lr)))) := by
          refine hb.trans (le_of_eq ?_); ring
      _ ≤ M * (Kh * (P3 * dpow n (α' * (U - kL))) + Kμ * (P3 * dpow n (α' * (U - kL)))) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact add_le_add (mul_le_mul_of_nonneg_left d1 hKh) (mul_le_mul_of_nonneg_left d2 hKμ)
      _ = M * (Kh + Kμ) * (P3 * dpow n (α' * (U - kL))) := by ring
      _ ≤ KK n α' M Kh Kμ C₁ G Ks B Lr * (U + 1) * dpow n (α' * (U - kL)) := by
          unfold KK
          rw [← hP3]
          have e1 := mul_nonneg (mul_nonneg (mul_nonneg hM0 hC₁) (add_nonneg hKh hKμ)) hQ
          have e2 := mul_nonneg (mul_nonneg (mul_nonneg hM0 hKh) hG) hQ
          have e3 := mul_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ 1 + Kμ)) hKs) hQ
          have e4 := mul_nonneg (mul_nonneg hM0 (add_nonneg hKh hKμ)) hQ
          have hsplit : (M * C₁ * (Kh + Kμ) + M * Kh * G + M * (1 + Kμ) * Ks + M * (Kh + Kμ)) *
              P3 * (U + 1) * dpow n (α' * (U - kL)) =
              (M * C₁ * (Kh + Kμ) * (P3 * dpow n (α' * (U - kL))) +
                M * Kh * G * (P3 * dpow n (α' * (U - kL))) +
                M * (1 + Kμ) * Ks * (P3 * dpow n (α' * (U - kL))) +
                M * (Kh + Kμ) * (P3 * dpow n (α' * (U - kL)))) * (U + 1) := by ring
          rw [hsplit]
          have hs0 : 0 ≤ M * C₁ * (Kh + Kμ) * (P3 * dpow n (α' * (U - kL))) +
              M * Kh * G * (P3 * dpow n (α' * (U - kL))) +
              M * (1 + Kμ) * Ks * (P3 * dpow n (α' * (U - kL))) := by linarith
          have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ U + 1) (add_nonneg hs0 e4)
          linarith
  · obtain ⟨e1, e2⟩ := hno hP
    rw [e1, e2, sub_self, zero_sub, neg_add_cancel, abs_zero]
    exact mul_nonneg (mul_nonneg hK0 (by linarith)) hDk

/-- One chain step (pure arithmetic): the three products of `kst_ind`. -/
private lemma kst_stepbd {α' M Kh Kμ C₁ G Ks E W B U Ue Ua mL kL Lr zl : ℝ} (hα' : 0 ≤ α')
    (hM0 : 0 ≤ M) (hKh : 0 ≤ Kh) (hKμ : 0 ≤ Kμ) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G) (hKs : 0 ≤ Ks)
    (hB : 0 ≤ B) (hU0 : 0 ≤ U) (hLr : 0 ≤ Lr) (hWm : W ≤ mL) {P c : Prop} [Decidable c]
    {A1 A2 A3 A4 Y2 Y3 Y4 : ℝ}
    (hno : ¬ P → A1 = A2 ∧ A3 = A4)
    (hyes : P → |A1 - A2 - A3 + A4| ≤ M * (dpow n (α' * (E - (kL + Lr))) *
        (Kh * dpow n (α' * (mL - (kL + Lr)))) + Kμ * dpow n (α' * (mL + E - W - (kL + Lr)))) ∧
      |A1 - A2| ≤ M * (dpow n (α' * (E - (kL + Lr))) +
        Kμ * dpow n (α' * (mL + E - W - (kL + Lr)))))
    (hBk : |A1 - A3| ≤ M * (Kh * dpow n (α' * (mL - (kL + Lr)))))
    (hY4 : |Y4| ≤ C₁ * dpow n (α' * (zl - (kL + Lr))))
    (hY34 : |Y3 - Y4| ≤ G * (U + 1) * dpow n (α' * (Ue - (kL + Lr))))
    (hY24 : c → |Y2 - Y4| ≤ Ks * (U + 1) * dpow n (α' * (Ua - (kL + Lr))))
    (hU1 : U ≤ Ue + mL - kL) (hU2 : P → U ≤ Ua + E + B + 1 - kL)
    (hU3 : P → U ≤ zl + mL + E + B + 1 - 2 * kL) (hU4 : U ≤ zl + mL - kL + E + B + 1 - W) :
    |A1 - A2 - A3 + A4| * |Y4| + |A1 - A3| * |Y3 - Y4| +
      (if c then |A1 - A2| * |Y2 - Y4| else 0) ≤
      KK n α' M Kh Kμ C₁ G Ks B Lr * (U + 1) * dpow n (α' * (U - kL)) := by
  set Dk := dpow n (α' * (U - kL)) with hDkdef
  have hDk : 0 ≤ Dk := (dpow_pos_k6t _).le
  set P3 := dpow n (-(α' * (3 * Lr + B + 1))) with hP3
  have hP30 : 0 ≤ P3 := (dpow_pos_k6t _).le
  have hQ := mul_nonneg hP30 hDk
  have hU1' : (0 : ℝ) ≤ U + 1 := by linarith
  have t2 : |A1 - A3| * |Y3 - Y4| ≤ M * Kh * G * (U + 1) * (P3 * Dk) := by
    have d := kst_D2 (n := n) (x1 := mL - (kL + Lr)) (x2 := Ue - (kL + Lr)) (y := U - kL)
      (c := 3 * Lr + B + 1) hα' (by linarith)
    have hp0 : 0 ≤ M * (Kh * dpow n (α' * (mL - (kL + Lr)))) :=
      mul_nonneg hM0 (mul_nonneg hKh (dpow_pos_k6t _).le)
    calc _ ≤ (M * (Kh * dpow n (α' * (mL - (kL + Lr))))) *
          (G * (U + 1) * dpow n (α' * (Ue - (kL + Lr)))) :=
        mul_le_mul hBk hY34 (abs_nonneg _) hp0
      _ = M * Kh * G * (U + 1) * (dpow n (α' * (mL - (kL + Lr))) *
          dpow n (α' * (Ue - (kL + Lr)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left d
          (mul_nonneg (mul_nonneg (mul_nonneg hM0 hKh) hG) hU1')
  have hsum : ∀ X1 X3 : ℝ, X1 ≤ M * C₁ * (Kh + Kμ) * (P3 * Dk) →
      X3 ≤ M * (1 + Kμ) * Ks * (U + 1) * (P3 * Dk) →
      X1 + |A1 - A3| * |Y3 - Y4| + X3 ≤ KK n α' M Kh Kμ C₁ G Ks B Lr * (U + 1) * Dk := by
    intro X1 X3 h1 h3
    unfold KK
    rw [← hP3]
    have e1 := mul_nonneg (mul_nonneg (mul_nonneg hM0 hC₁) (add_nonneg hKh hKμ)) hQ
    have e4 := mul_nonneg (mul_nonneg hM0 (add_nonneg hKh hKμ)) hQ
    have hsplit : (M * C₁ * (Kh + Kμ) + M * Kh * G + M * (1 + Kμ) * Ks + M * (Kh + Kμ)) *
        P3 * (U + 1) * Dk =
        M * C₁ * (Kh + Kμ) * (P3 * Dk) * (U + 1) + M * Kh * G * (U + 1) * (P3 * Dk) +
          M * (1 + Kμ) * Ks * (U + 1) * (P3 * Dk) + M * (Kh + Kμ) * (P3 * Dk) * (U + 1) := by ring
    rw [hsplit]
    have f1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ U + 1) e1
    have f4 := mul_nonneg e4 hU1'
    linarith
  by_cases hP : P
  · obtain ⟨hmA, hdA⟩ := hyes hP
    have h3 := hU3 hP
    have h2 := hU2 hP
    have t1 : |A1 - A2 - A3 + A4| * |Y4| ≤ M * C₁ * (Kh + Kμ) * (P3 * Dk) := by
      have d1 := kst_D3 (n := n) (x1 := E - (kL + Lr)) (x2 := mL - (kL + Lr))
        (x3 := zl - (kL + Lr)) (y := U - kL) (c := 3 * Lr + B + 1) hα' (by linarith)
      have d2 := kst_D2 (n := n) (x1 := mL + E - W - (kL + Lr)) (x2 := zl - (kL + Lr))
        (y := U - kL) (c := 3 * Lr + B + 1) hα' (by linarith)
      have hp0 : 0 ≤ M * (dpow n (α' * (E - (kL + Lr))) * (Kh * dpow n (α' * (mL - (kL + Lr)))) +
          Kμ * dpow n (α' * (mL + E - W - (kL + Lr)))) :=
        mul_nonneg hM0 (add_nonneg (mul_nonneg (dpow_pos_k6t _).le
          (mul_nonneg hKh (dpow_pos_k6t _).le)) (mul_nonneg hKμ (dpow_pos_k6t _).le))
      calc _ ≤ (M * (dpow n (α' * (E - (kL + Lr))) * (Kh * dpow n (α' * (mL - (kL + Lr)))) +
            Kμ * dpow n (α' * (mL + E - W - (kL + Lr))))) *
            (C₁ * dpow n (α' * (zl - (kL + Lr)))) := mul_le_mul hmA hY4 (abs_nonneg _) hp0
        _ = M * C₁ * (Kh * (dpow n (α' * (E - (kL + Lr))) * dpow n (α' * (mL - (kL + Lr))) *
            dpow n (α' * (zl - (kL + Lr)))) +
            Kμ * (dpow n (α' * (mL + E - W - (kL + Lr))) * dpow n (α' * (zl - (kL + Lr))))) := by
            ring
        _ ≤ M * C₁ * (Kh * (P3 * Dk) + Kμ * (P3 * Dk)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM0 hC₁)
            exact add_le_add (mul_le_mul_of_nonneg_left d1 hKh) (mul_le_mul_of_nonneg_left d2 hKμ)
        _ = _ := by ring
    have t3 : (if c then |A1 - A2| * |Y2 - Y4| else 0) ≤
        M * (1 + Kμ) * Ks * (U + 1) * (P3 * Dk) := by
      split_ifs with hc
      · have hY := hY24 hc
        have hmono : dpow n (α' * (mL + E - W - (kL + Lr))) ≤ dpow n (α' * (E - (kL + Lr))) := by
          apply dpow_anti_k6t; nlinarith
        have hdA' : |A1 - A2| ≤ M * (1 + Kμ) * dpow n (α' * (E - (kL + Lr))) := by
          refine hdA.trans ?_
          have := mul_le_mul_of_nonneg_left hmono hKμ
          have := mul_le_mul_of_nonneg_left
            (add_le_add_left this (dpow n (α' * (E - (kL + Lr))))) hM0
          linarith
        have d := kst_D2 (n := n) (x1 := E - (kL + Lr)) (x2 := Ua - (kL + Lr)) (y := U - kL)
          (c := 3 * Lr + B + 1) hα' (by linarith)
        have hp0 : 0 ≤ M * (1 + Kμ) * dpow n (α' * (E - (kL + Lr))) :=
          mul_nonneg (mul_nonneg hM0 (by linarith)) (dpow_pos_k6t _).le
        calc _ ≤ (M * (1 + Kμ) * dpow n (α' * (E - (kL + Lr)))) *
              (Ks * (U + 1) * dpow n (α' * (Ua - (kL + Lr)))) :=
            mul_le_mul hdA' hY (abs_nonneg _) hp0
          _ = M * (1 + Kμ) * Ks * (U + 1) * (dpow n (α' * (E - (kL + Lr))) *
              dpow n (α' * (Ua - (kL + Lr)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left d
              (mul_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith)) hKs) hU1')
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith)) hKs) hU1') hQ
    exact hsum _ _ t1 t3
  · obtain ⟨e1, e2⟩ := hno hP
    have hz1 : |A1 - A2 - A3 + A4| * |Y4| = 0 := by rw [e1, e2]; simp
    have hz3 : (if c then |A1 - A2| * |Y2 - Y4| else 0) = 0 := by
      split_ifs <;> simp [e1]
    rw [hz1, hz3]
    have := hsum 0 0 (mul_nonneg (mul_nonneg (mul_nonneg hM0 hC₁) (add_nonneg hKh hKμ)) hQ)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith)) hKs) hU1') hQ)
    linarith

/-- The mixed coefficient from the shell facts, the tails and the exponents (`projection.md:83, 89–90`). -/
private lemma kst_core (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb1 : 1 ≤ b) {T T' : PTree n}
    {isReg : Pos n → Bool} {σu : Bool} {σ : Pos n → Bool} {a p z : Pos n} {m : ℕ}
    (ha : a.length = m * L) (hregc : ∀ k < m, isReg (a.take (k * L)) = true) (haz : ¬ a <+: z)
    (hz : z ∈ nodes T) (hz' : z ∈ nodes T')
    {α' M Kh Kμ C₁ G Ks E W B U Ue Ua : ℝ} (hα' : 0 ≤ α') (hM0 : 0 ≤ M) (hKh : 0 ≤ Kh)
    (hKμ : 0 ≤ Kμ) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G) (hKs : 0 ≤ Ks) (hB : 0 ≤ B) (hU0 : 0 ≤ U)
    (hMb : MBody n L M)
    (hcomb : ∀ x y w : ℝ, x ∈ SCAng.sandI (n + 1) b → y ∈ SCAng.sandI (n + 1) b →
      w ∈ SCAng.sandI (n + 1) b → x + y - w ∈ SCAng.sandI (n + 1) 1)
    (Fs : ∀ k < m, ∀ γ : Pos n, γ.length = L →
      tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T' σ (some (a, pN n)) (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T σ none (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T' σ none (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b)
    (Fa : ∀ k < m, ∀ γ : Pos n, γ.length = L → γ ≠ (a.take ((k + 1) * L)).drop (k * L) →
      tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) = tf T σ none (a.take (k * L) ++ γ) ∧
      tf T' σ (some (a, pN n)) (a.take (k * L) ++ γ) = tf T' σ none (a.take (k * L) ++ γ))
    (Fe : ∀ k < m, a.take (k * L) <+: z → ∀ γ : Pos n, γ.length = L →
      ¬ (a.take (k * L) ++ γ) <+: p →
      tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) =
        tf T' σ (some (a, pN n)) (a.take (k * L) ++ γ) ∧
      tf T σ none (a.take (k * L) ++ γ) = tf T' σ none (a.take (k * L) ++ γ))
    (Fda : ∀ k < m, |tf T' σ (some (a, pN n)) (a.take ((k + 1) * L)) -
      tf T' σ none (a.take ((k + 1) * L))| ≤ Kh * dpow n (α' * ((m : ℝ) * L - ((k : ℝ) * L + L))))
    (Fde : ∀ k < m, a.take (k * L) <+: z → a.take (k * L) <+: p →
      k * L + L + 2 ≤ p.length ∧
      |tf T σ none (p.take (k * L + L)) - tf T' σ none (p.take (k * L + L))| ≤
        dpow n (α' * (E - ((k : ℝ) * L + L))))
    (Fmu : ∀ k < m, a.take ((k + 1) * L) <+: p →
      |tf T σ (some (a, pN n)) (a.take ((k + 1) * L)) -
        tf T' σ (some (a, pN n)) (a.take ((k + 1) * L)) -
        tf T σ none (a.take ((k + 1) * L)) + tf T' σ none (a.take ((k + 1) * L))| ≤
        Kμ * dpow n (α' * ((m : ℝ) * L + E - W - ((k : ℝ) * L + L))))
    (hWm : W ≤ (m : ℝ) * L)
    (HY4 : ∀ k < m, a.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        C₁ * dpow n (α' * ((z.length : ℝ) - ((k : ℝ) * L + L))))
    (HY34 : ∀ k < m, a.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |expC L T isReg none σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        G * (U + 1) * dpow n (α' * (Ue - ((k : ℝ) * L + L))))
    (HY24 : ∀ k < m, a.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f → z.take (k * L + L) = a.take ((k + 1) * L) →
      |expC L T' isReg (some (a, pN n)) σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        Ks * (U + 1) * dpow n (α' * (Ua - ((k : ℝ) * L + L))))
    (HA : ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s| ≤ dpow n (α' * L))
    (HB : ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s -
        bA L T none σu σ (a.take (k * L)) s| ≤
      M * (Kh * dpow n (α' * ((m : ℝ) * L - ((k : ℝ) * L + L)))))
    (hU1 : ∀ k < m, a.take (k * L) <+: z → U ≤ Ue + (m : ℝ) * L - (k : ℝ) * L)
    (hU2 : ∀ k < m, a.take (k * L) <+: z → a.take (k * L) <+: p →
      U ≤ Ua + E + B + 1 - (k : ℝ) * L)
    (hU3 : ∀ k < m, a.take (k * L) <+: z → a.take (k * L) <+: p →
      U ≤ (z.length : ℝ) + (m : ℝ) * L + E + B + 1 - 2 * ((k : ℝ) * L))
    (hU4 : ∀ k < m, a.take (k * L) <+: z →
      U ≤ (z.length : ℝ) + (m : ℝ) * L - (k : ℝ) * L + E + B + 1 - W)
    (hmU : (m : ℝ) ≤ U + 1) :
    |k3C L T isReg (some (a, pN n)) σu σ z - k3C L T' isReg (some (a, pN n)) σu σ z -
        k3C L T isReg none σu σ z + k3C L T' isReg none σu σ z| ≤
      KK n α' M Kh Kμ C₁ G Ks B L * (U + 1) ^ 2 * dpow n (α' * U) := by
  have hK0 := KK_nonneg (n := n) (α' := α') (B := B) (Lr := (L : ℝ)) hM0 hKh hKμ hC₁ hG hKs
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      exfalso; apply haz
      have : a = [] := List.eq_nil_of_length_eq_zero (by rw [ha]; simp)
      rw [this]; exact List.nil_prefix
    · exact h
  have hmL : ∀ k < m, k * L + L ≤ m * L := by
    intro k hk
    have := Nat.mul_le_mul_right L (show k + 1 ≤ m by omega); rw [add_mul, one_mul] at this
    exact this
  have hlenk : ∀ k < m, (a.take (k * L)).length = k * L := by
    intro k hk; rw [List.length_take, ha]; exact min_eq_left (by have := hmL k hk; omega)
  have hraga : ∀ k < m, a.take (k * L) ++ (a.take ((k + 1) * L)).drop (k * L) =
      a.take ((k + 1) * L) := by
    intro k hk
    have h1 : (a.take ((k + 1) * L)).take (k * L) = a.take (k * L) := by
      rw [List.take_take, min_eq_left (Nat.mul_le_mul_right L (by omega))]
    rw [← h1]; exact List.take_append_drop _ _
  have hgaL : ∀ k < m, ((a.take ((k + 1) * L)).drop (k * L)).length = L := by
    intro k hk
    rw [List.length_drop, List.length_take, ha, min_eq_left (Nat.mul_le_mul_right L (by omega))]
    rw [add_mul, one_mul]; omega
  -- the block facts at the chain root `k`
  have hblk := fun (k : ℕ) (hk : k < m) (hcz : a.take (k * L) <+: z) =>
    kst_blk hd hb1 hM0 hMb hcomb (T := T) (T' := T') (σu := σu) (σ := σ) (a := a) (p := p)
      (r := a.take (k * L)) (hgaL k hk) (dpow_pos_k6t _).le
      (mul_nonneg hKh (dpow_pos_k6t _).le) (mul_nonneg hKμ (dpow_pos_k6t _).le)
      (Fs k hk) (Fa k hk) (Fe k hk hcz)
      (fun hrp => by
        obtain ⟨hpl, hb⟩ := Fde k hk hcz hrp
        have hr : a.take (k * L) = p.take (k * L) := by
          rw [List.prefix_iff_eq_take.mp hrp, hlenk k hk]
        have hpe : a.take (k * L) ++ (p.take (k * L + L)).drop (k * L) = p.take (k * L + L) := by
          rw [hr, show p.take (k * L) = (p.take (k * L + L)).take (k * L) by
            rw [List.take_take, min_eq_left (by omega)], List.take_append_drop]
        refine ⟨(p.take (k * L + L)).drop (k * L), ?_, ?_, ?_⟩
        · rw [List.length_drop, List.length_take]; omega
        · rw [hpe]; exact List.take_prefix _ _
        · rw [hpe]; exact hb)
      (by rw [hraga k hk]; exact Fda k hk)
      (fun h => by rw [hraga k hk] at h ⊢; exact Fmu k hk h)
  have hfin : ∀ k < m, a.take (k * L) <+: z → z.length < k * L + L →
      |bC L T (some (a, pN n)) σu σ (a.take (k * L)) (z.drop (k * L)) -
          bC L T' (some (a, pN n)) σu σ (a.take (k * L)) (z.drop (k * L)) -
          bC L T none σu σ (a.take (k * L)) (z.drop (k * L)) +
          bC L T' none σu σ (a.take (k * L)) (z.drop (k * L))| ≤
        KK n α' M Kh Kμ C₁ G Ks B L * (U + 1) * dpow n (α' * (U - (k : ℝ) * L)) := by
    intro k hk hcz hlt
    obtain ⟨hno, hyes⟩ := hblk k hk hcz
    have hzR : (z.length : ℝ) < (k : ℝ) * L + L := by exact_mod_cast hlt
    exact kst_finbd (n := n) hα' hM0 hKh hKμ hC₁ hG hKs hU0 hLr (C₁ := C₁) (G := G) (Ks := Ks)
      (P := a.take (k * L) <+: p)
      (fun h => ⟨(hno h [] (z.drop (k * L))).2.2.1, (hno h [] (z.drop (k * L))).2.2.2⟩)
      (fun h => (hyes h [] (z.drop (k * L))).2.1) hzR (hU3 k hk hcz) (hU4 k hk hcz)
  have hstep : ∀ k < m, a.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |bA L T (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T' (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) +
          bA L T' none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
        |expC L T' isReg none σu σ f (z.take (k * L + L)) z| +
      |bA L T (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
          bA L T none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
        |expC L T isReg none σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| +
      (if z.take (k * L + L) = a.take ((k + 1) * L) then
        |bA L T (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L)) -
            bA L T' (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))| *
          |expC L T' isReg (some (a, pN n)) σu σ f (z.take (k * L + L)) z -
            expC L T' isReg none σu σ f (z.take (k * L + L)) z|
      else 0) ≤ KK n α' M Kh Kμ C₁ G Ks B L * (U + 1) * dpow n (α' * (U - (k : ℝ) * L)) := by
    intro k hk hcz hkz f hf
    obtain ⟨hno, hyes⟩ := hblk k hk hcz
    set sl := (z.take (k * L + L)).drop (k * L)
    exact kst_stepbd (n := n) hα' hM0 hKh hKμ hC₁ hG hKs hB hU0 hLr hWm
      (P := a.take (k * L) <+: p)
      (fun h => ⟨(hno h sl []).1, (hno h sl []).2.1⟩)
      (fun h => ⟨(hyes h sl []).1, (hyes h sl []).2.2⟩) (HB k hk sl)
      (HY4 k hk hcz hkz f hf) (HY34 k hk hcz hkz f hf) (HY24 k hk hcz hkz f hf)
      (hU1 k hk hcz) (hU2 k hk hcz) (hU3 k hk hcz) (hU4 k hk hcz)
  unfold k3C
  simp only [if_pos hz, if_pos hz']
  have hmain := kst_ind (n := n) hL (T := T) (T' := T') (isReg := isReg) (σu := σu) (σ := σ)
    (pa := pN n) ha hregc (α' := α') (K := KK n α' M Kh Kμ C₁ G Ks B L * (U + 1)) (U := U)
    (mul_nonneg hK0 (by linarith)) haz HA hfin hstep (m - 1) 0 (by omega) (by simp)
    (z.length + 1) (by simp)
  simp only [List.take_zero, Nat.cast_zero, zero_mul, sub_zero] at hmain
  have hm' : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm1]; push_cast; ring
  rw [hm'] at hmain
  calc _ ≤ _ := hmain
    _ ≤ KK n α' M Kh Kμ C₁ G Ks B L * (U + 1) * (U + 1) * dpow n (α' * U) := by
        apply mul_le_mul_of_nonneg_right _ (dpow_pos_k6t _).le
        exact mul_le_mul_of_nonneg_left hmU (mul_nonneg hK0 (by linarith))
    _ = _ := by ring

/-! ## 10. Route unions of three routes -/

private lemma kst_card_tail {S : Finset (Pos n)} {w x : Pos n} (hwx : w <+: x)
    (hS : routeE w ⊆ S) : (S ∪ routeE x).card ≤ S.card + (x.length - w.length) := by
  have hsub : S ∪ routeE x ⊆
      S ∪ (Finset.Ico w.length x.length).image (fun k => x.take (k + 1)) := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_left _ h
    · unfold routeE at h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_range] at hk
      by_cases hkw : k < w.length
      · apply Finset.mem_union_left; apply hS
        unfold routeE
        refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkw, ?_⟩
        exact (take_succ_of_prefix_k6t hwx hkw).symm
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨by omega, hk⟩, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ S.card + ((Finset.Ico w.length x.length).image (fun k => x.take (k + 1))).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left ((Finset.card_image_le).trans (by simp)) _

private lemma kst_U3 (z e a : Pos n) :
    unionLen [z, e, a] = (routeE z ∪ routeE e ∪ routeE a).card := by
  simp [unionLen, Finset.union_assoc]

/-- `|Γ ∪ [x,e] ∪ [x,a]| ≤ |Γ ∪ [x,e]| + |a| − |r|` for a common prefix `r` of `z` and `a`. -/
private lemma kst_U1 {z e a r : Pos n} (hrz : r <+: z) (hra : r <+: a) :
    unionLen [z, e, a] ≤ unionLen [z, e] + (a.length - r.length) := by
  rw [kst_U3, unionLen_two_k6t]
  exact kst_card_tail hra ((k6s_routeE_mono hrz).trans Finset.subset_union_left)

/-- `|Γ ∪ [x,e] ∪ [x,a]| ≤ |Γ ∪ [x,a]| + |e| − |r|` for a common prefix `r` of `z` and `e`. -/
private lemma kst_U2 {z e a r : Pos n} (hrz : r <+: z) (hre : r <+: e) :
    unionLen [z, e, a] ≤ unionLen [z, a] + (e.length - r.length) := by
  rw [kst_U3, k6s_unionLen_two, show routeE z ∪ routeE e ∪ routeE a =
    routeE z ∪ routeE a ∪ routeE e by
      rw [Finset.union_assoc, Finset.union_comm (routeE e), ← Finset.union_assoc]]
  exact kst_card_tail hre ((k6s_routeE_mono hrz).trans Finset.subset_union_left)

/-- `|Γ ∪ [x,e] ∪ [x,a]| + |r| + |w| ≤ |z| + |a| + |e|`. -/
private lemma kst_U4 {z e a r w : Pos n} (hrz : r <+: z) (hra : r <+: a) (hwa : w <+: a)
    (hwe : w <+: e) : unionLen [z, e, a] + r.length + w.length ≤ z.length + a.length + e.length := by
  have h1 : unionLen [z, e, a] ≤ unionLen [z, a] + (e.length - w.length) := by
    rw [kst_U3, k6s_unionLen_two, show routeE z ∪ routeE e ∪ routeE a =
      routeE z ∪ routeE a ∪ routeE e by
        rw [Finset.union_assoc, Finset.union_comm (routeE e), ← Finset.union_assoc]]
    exact kst_card_tail hwe ((k6s_routeE_mono hwa).trans Finset.subset_union_right)
  have h2 := k6s_unionLen_le hrz hra
  have h3 := hwe.length_le
  omega

private lemma kst_U5 {z e a : Pos n} (haz : a <+: z) : unionLen [z, e, a] ≤ unionLen [z, e] := by
  rw [kst_U3, unionLen_two_k6t]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact h
  · exact Finset.mem_union_left _ (k6s_routeE_mono haz h)

private lemma kst_U6 (z e a : Pos n) : unionLen [z, e] ≤ unionLen [z, e, a] := by
  rw [kst_U3, unionLen_two_k6t]; exact Finset.card_le_card Finset.subset_union_left

private lemma kst_U7 (z e a : Pos n) : z.length ≤ unionLen [z, e, a] ∧ a.length ≤ unionLen [z, e, a] := by
  rw [kst_U3, ← k6s_routeE_card z, ← k6s_routeE_card a]
  exact ⟨Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left),
    Finset.card_le_card Finset.subset_union_right⟩

/-- The longest common prefix of `a` and `p`. -/
private lemma kst_lcp (a p : Pos n) : ∃ W, W ≤ a.length ∧ W ≤ p.length ∧ a.take W = p.take W ∧
    (W < a.length → W < p.length → a.take (W + 1) ≠ p.take (W + 1)) ∧
    ∀ j, j ≤ a.length → j ≤ p.length → a.take j = p.take j → j ≤ W := by
  classical
  let P : ℕ → Prop := fun j => a.take j = p.take j
  have h0 : P 0 := by simp [P]
  set W := Nat.findGreatest P (min a.length p.length) with hW
  refine ⟨W, ?_, ?_, Nat.findGreatest_spec (P := P) (Nat.zero_le _) h0, fun h1 h2 heq => ?_,
    fun j hj1 hj2 hj => Nat.le_findGreatest (le_min hj1 hj2) hj⟩
  · exact (Nat.findGreatest_le _).trans (min_le_left _ _)
  · exact (Nat.findGreatest_le _).trans (min_le_right _ _)
  · have := Nat.le_findGreatest (P := P)
      (le_min (show W + 1 ≤ a.length by omega) (show W + 1 ≤ p.length by omega)) heq
    omega

/-- The constant of the mixed forward bound. -/
private def Kmu (n : ℕ) (α θ Kh : ℝ) : ℝ :=
  max (max (lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)))
    (2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) /
      (1 - θ * dpow n (-α)))) 1

private lemma Kmu_props {α θ Kh : ℝ} (hρ : θ * dpow n (-α) < 1) :
    1 ≤ Kmu n α θ Kh ∧
    lamc (n + 1) * (1 + 2 * lamc (n + 1) * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) ≤
      Kmu n α θ Kh ∧
    θ * dpow n (-α) * Kmu n α θ Kh +
      2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2)) ≤ Kmu n α θ Kh := by
  refine ⟨le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  set Ks := 2 * (lamc (n + 1) ^ 2 * (1 + lamc (n + 1))) * Kh * dpow n (-(α * 2))
  have h1 : Ks / (1 - θ * dpow n (-α)) ≤ Kmu n α θ Kh := (le_max_right _ _).trans (le_max_left _ _)
  have hpos : 0 < 1 - θ * dpow n (-α) := by linarith
  rw [div_le_iff₀ hpos] at h1
  linarith

/-! ## 11. The mixed case on the actual trees -/

/-- The genuine mixed case `z, e ∉ I[a]` on the actual trees (`reports/SCPROJ-design.md:217`). -/
private lemma kst_main (hd : 2 ≤ n + 1) {L b : ℕ} (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    {α' θ r Cch C₁ M M' : ℝ} (hα'0 : 0 ≤ α')
    (hLT : LT_k6t n L b α') (hK5 : K5Chain_k6t n b α')
    (hchain : ∀ (l : ℕ) (J : ℕ → Fin (n + 1)) (q q' : List (Fin (n + 1)) → ℝ),
      (∀ k, k < l → q (K5.node J k) = SCAng.fwdV (lamc (n + 1)) (fun i => q (K5.node J k ++ [i]))) →
      (∀ k, k < l → q' (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => q' (K5.node J k ++ [i]))) →
      (∀ k, k < l → ∀ i, i ≠ J k →
        SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J k ++ [i] ++ δ))) →
      (∀ k, k < l → ∀ i, i ≠ J k → q (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
      SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J l ++ δ)) →
      q' (K5.node J l) = 1 / ((n + 1 : ℕ) : ℝ) →
      |q [] - q' []| ≤ Cch / Real.sqrt b * ((n + 1 : ℕ) : ℝ) ^ (-(α' * l)))
    (hCch : 0 ≤ Cch) (hF1 : K6First n α' L b C₁) (hC₁ : 0 ≤ C₁)
    (hM0 : 0 ≤ M) (hMb : MBody n L M) (hM'0 : 0 ≤ M') (hMB' : MB_k6t n L M')
    (hcomb : ∀ x y w : ℝ, x ∈ SCAng.sandI (n + 1) b → y ∈ SCAng.sandI (n + 1) b →
      w ∈ SCAng.sandI (n + 1) b → x + y - w ∈ SCAng.sandI (n + 1) 1)
    (hr0 : 0 ≤ r) (hrq : r ≤ qd (n + 1)) (henv : K5.stepEnv (n + 1) r ≤ θ) (hθ : 0 ≤ θ)
    (hρ : θ * dpow n (-α') < 1)
    (hnear : ∀ x ∈ SCAng.sandI (n + 1) b, |x - 1 / ((n + 1 : ℕ) : ℝ)| ≤ r)
    {T0 : PTree n} (hbal : Balanced 4 T0) {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool)
    {e : Pos n} (he : e ∈ leaves (shortAt b T0 stopped))
    (_hσ : TFeas (actT b T0 stopped st) σu σ)
    (hσ' : TFeas (actT b T0 stopped (Function.update st e true)) σu σ)
    {Bbuf : ℕ} {ω : ℝ} {g : ℕ} {J : ℕ → Fin (n + 1)}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) {z : Pos n}
    (hz : z ∈ nodes (actT b T0 stopped st)) (hpz : ¬ e.dropLast <+: z)
    (haz : ¬ k4a L Bbuf ω g J <+: z) (hp : e.dropLast ∈ nodes (actT b T0 stopped st)) :
    |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) (some (k4a L Bbuf ω g J, pN n)) σu σ z -
        k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped)
          (some (k4a L Bbuf ω g J, pN n)) σu σ z -
        k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z +
        k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none σu σ z| ≤
      KK n α' M Cch (Kmu n α' θ Cch) C₁ (GG_k6t n L b α' M')
        (M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L))) (Blast L b) L *
        ((unionLen [z, e, k4a L Bbuf ω g J] : ℝ) + 1) ^ 2 *
        dpow n (α' * unionLen [z, e, k4a L Bbuf ω g J]) := by
  have hb1 : 1 ≤ b := by omega
  have hT' : actT b T0 stopped (Function.update st e true) =
      cutAt (actT b T0 stopped st) e.dropLast := promAt_update_k6t _ st e he
  obtain ⟨m, hm, hla, ha, hregT0, hns, hregc⟩ := k6s_caseC hL1 hc
  rw [ha] at haz ⊢
  set st' := Function.update st e true with hst'
  set T := actT b T0 stopped st with hTdef
  set T' := actT b T0 stopped st' with hT'def
  set p := e.dropLast with hpdef
  set isReg := isRegOf L b T0 stopped with hisReg
  set A := K5.node J (m * L) with hA
  have hpe : p <+: e := List.dropLast_prefix e
  have hel : e.length ≤ p.length + 1 := by rw [hpdef, List.length_dropLast]; omega
  have hal : A.length = m * L := Bridge.node_length J _
  have htakej : ∀ j ≤ m * L, A.take j = K5.node J j := fun j hj => Bridge.node_take J hj
  have htake : ∀ k ≤ m, A.take (k * L) = K5.node J (k * L) :=
    fun k hk => htakej _ (Nat.mul_le_mul_right L hk)
  have hregc' : ∀ k < m, isReg (A.take (k * L)) = true := fun k hk => by
    rw [htake k hk.le]; exact hregc k hk
  have hmL : ∀ k < m, k * L + L ≤ m * L := by
    intro k hk
    have := Nat.mul_le_mul_right L (show k + 1 ≤ m by omega); rw [add_mul, one_mul] at this
    exact this
  have hlenk : ∀ k < m, (A.take (k * L)).length = k * L := by
    intro k hk; rw [List.length_take, hal]; exact min_eq_left (by have := hmL k hk; omega)
  have hraga : ∀ k < m, A.take (k * L) ++ (A.take ((k + 1) * L)).drop (k * L) =
      A.take ((k + 1) * L) := by
    intro k hk
    have h1 : (A.take ((k + 1) * L)).take (k * L) = A.take (k * L) := by
      rw [List.take_take, min_eq_left (Nat.mul_le_mul_right L (by omega))]
    rw [← h1]; exact List.take_append_drop _ _
  -- chain facts in both trees
  obtain ⟨hq, hside, hbot⟩ := layout_k5_short_proof hd hL1 hm T0 stopped hstop st J hregT0 hns σ
  obtain ⟨hq', hside', hbot'⟩ :=
    layout_k5_short_proof hd hL1 hm T0 stopped hstop st' J hregT0 hns σ
  obtain ⟨hh1, hh2, hh3⟩ := k6s_hat_facts hd hb1 hq hbot
  obtain ⟨hh1', hh2', hh3'⟩ := k6s_hat_facts hd hb1 hq' hbot'
  have hs1 := kst_hat_sand hd hb1 hh1 hside hh2 hh3
  have hs2 := kst_hat_sand hd hb1 hh1' hside' hh2' hh3'
  have hsandc := k6s_chain_sand hd hb1 hq hside hbot
  have hsandc' := k6s_chain_sand hd hb1 hq' hside' hbot'
  have hdiffc := k6s_chain_diff hchain J (m * L) _ _ hq hh1 hside hh2 hbot hh3
  have hdiffc' := k6s_chain_diff hchain J (m * L) _ _ hq' hh1' hside' hh2' hbot' hh3'
  have hsis := shell_in_sand_proof hd hL1 hb1 hstop st hc σ
  have hsis' := shell_in_sand_proof hd hL1 hb1 hstop st' hc σ
  rw [hla, Nat.mul_div_cancel _ (by omega : 0 < L), ha] at hsis hsis'
  have HA := k6s_HA (σu := σu) hLT htake hsis
  have HA' := k6s_HA (σu := σu) hLT htake hsis'
  have HB := k6s_HB hd hb1 hM0 hCch hMb (σu := σu) (rfl : A = K5.node J (m * L)) hsis hsandc hdiffc
  have HB' := k6s_HB hd hb1 hM0 hCch hMb (σu := σu) (rfl : A = K5.node J (m * L)) hsis' hsandc'
    hdiffc'
  have Htail' := k6s_Htail hL1 hF1 hbal hstop hσ' (rfl : A = K5.node J (m * L)) hregT0 hns
  have hz' : z ∈ nodes T' := by rw [hT', mem_nodes_cutAt_k6t _ p z hpz]; exact hz
  -- the regular chain along `p`
  classical
  let P : ℕ → Prop := fun m' => m' * L ≤ p.length ∧ ∀ i < m', isReg (p.take (i * L)) = true
  have hP0 : P 0 := ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hPb : ∀ m', P m' → m' ≤ p.length := fun m' h =>
    le_trans (Nat.le_mul_of_pos_right m' hL1) h.1
  set me := Nat.findGreatest P p.length with hmedef
  have hPm : P me := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hmax : ∀ m' : ℕ, m' * L ≤ p.length →
      (∀ i < m', isRegOf L b T0 stopped (p.take (i * L)) = true) → m' ≤ me :=
    fun m' h1 h2 => Nat.le_findGreatest (hPb m' ⟨h1, h2⟩) ⟨h1, h2⟩
  have hpH : p.length < me * L + Blast L b := by
    have hBL : L ≤ Blast L b := by unfold Blast; omega
    by_cases hreg_m : isRegOf L b T0 stopped (p.take (me * L)) = true
    · by_contra hcon
      have h1 : (me + 1) * L ≤ p.length := by rw [Nat.succ_mul]; omega
      have := hmax (me + 1) h1 (fun i hi =>
        (lt_or_eq_of_le (Nat.lt_succ_iff.1 hi)).elim (hPm.2 i) (fun h => h ▸ hreg_m))
      omega
    · obtain ⟨s, hs, hsmx⟩ := last_piece_k6t hL1 hbal hstop st hp hPm.1 hPm.2
        (Bool.eq_false_iff.2 hreg_m)
      have hmem := mem_nodes_sub_k6t (δ := p.drop (me * L)) hs
        (by rw [List.take_append_drop]; exact hp)
      have := length_lt_mx_k6t s _ hmem
      rw [List.length_drop] at this; omega
  -- `p` is not above `a`
  have haT' : A ∈ nodes T' := by
    have hrec := hbot'.recur [] (by simp; omega)
    simp only [List.append_nil, List.nil_append] at hrec
    obtain ⟨c, hc'⟩ := k6s_exists_node_of_tv_recur hd hrec
    exact (mem_nodes_iff_sub_k6t T' _).2 ⟨c, hc'⟩
  have hpa : ¬ p <+: A := fun h => not_mem_nodes_cutAt_k6t T p A h (hT' ▸ haT')
  -- shell facts
  have Fs : ∀ k < m, ∀ γ : Pos n, γ.length = L →
      tf T σ (some (A, pN n)) (A.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T' σ (some (A, pN n)) (A.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T σ none (A.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b ∧
      tf T' σ none (A.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b := by
    intro k hk γ hγ
    have hγl : γ ∈ leaves (full L : PTree n) := (mem_leaves_full L γ).2 hγ
    have hkL : k * L ≤ A.length := by rw [hal]; have := hmL k hk; omega
    have hreg' : ∀ i ≤ k, isRegOf L b T0 stopped (A.take (i * L)) = true :=
      fun i hi => hregc' i (by omega)
    refine ⟨?_, ?_, shell_sand_k6t hd hL1 hb1 hstop st σ hkL hreg' γ hγ,
      shell_sand_k6t hd hL1 hb1 hstop st' σ hkL hreg' γ hγ⟩
    · rw [htake k hk.le]; exact hsis k hk γ hγl
    · rw [htake k hk.le]; exact hsis' k hk γ hγl
  have Fa : ∀ k < m, ∀ γ : Pos n, γ.length = L → γ ≠ (A.take ((k + 1) * L)).drop (k * L) →
      tf T σ (some (A, pN n)) (A.take (k * L) ++ γ) = tf T σ none (A.take (k * L) ++ γ) ∧
      tf T' σ (some (A, pN n)) (A.take (k * L) ++ γ) = tf T' σ none (A.take (k * L) ++ γ) := by
    intro k hk γ hγ hne
    have hlen : (A.take (k * L) ++ γ).length = k * L + L := by
      rw [List.length_append, hlenk k hk, hγ]
    have hra : ¬ (A.take (k * L) ++ γ) <+: A := by
      intro h
      apply hne
      have h1 := List.prefix_iff_eq_take.mp h
      rw [hlen, show k * L + L = (k + 1) * L by ring, ← hraga k hk] at h1
      exact List.append_cancel_left h1
    have har : ¬ A <+: (A.take (k * L) ++ γ) := by
      intro h
      have heq : A = A.take (k * L) ++ γ :=
        h.eq_of_length (by have := h.length_le; rw [hlen, hal] at this ⊢; have := hmL k hk; omega)
      exact hra (heq ▸ List.prefix_refl _)
    exact ⟨k6s_tvO_incomp T σ (pN n) hra har, k6s_tvO_incomp T' σ (pN n) hra har⟩
  have hplen : ∀ k < m, A.take (k * L) <+: p → k * L + L + 2 ≤ p.length := by
    intro k hk hrp
    obtain ⟨s, hs, hsmn⟩ :=
      layout_pieces_ok_proof hL1 hb2 T0 stopped hstop st' (A.take (k * L)) (hregc' k hk)
    have hleaf : T'.sub p = some leaf := by rw [hT']; exact sub_cutAt_self_k6t T p hp
    obtain ⟨δ, hδ⟩ := hrp
    rw [← hδ, sub_append (A.take (k * L)) δ hs] at hleaf
    have hmn := mn_sub_le δ hleaf
    rw [mn_leaf] at hmn
    rw [← hδ, List.length_append, hlenk k hk]; omega
  have Fe : ∀ k < m, A.take (k * L) <+: z → ∀ γ : Pos n, γ.length = L →
      ¬ (A.take (k * L) ++ γ) <+: p →
      tf T σ (some (A, pN n)) (A.take (k * L) ++ γ) =
        tf T' σ (some (A, pN n)) (A.take (k * L) ++ γ) ∧
      tf T σ none (A.take (k * L) ++ γ) = tf T' σ none (A.take (k * L) ++ γ) := by
    intro k hk hcz γ hγ hnp
    have hpn : ¬ p <+: (A.take (k * L) ++ γ) := by
      intro h
      by_cases hrp : A.take (k * L) <+: p
      · have h1 := hplen k hk hrp
        have h2 := h.length_le
        rw [List.length_append, hlenk k hk, hγ] at h2; omega
      · rcases k6s_comparable h (List.prefix_append _ γ) with h' | h'
        · exact hpz (h'.trans hcz)
        · exact hrp h'
    constructor
    · show tvO T σ A (pN n) _ = tvO T' σ A (pN n) _
      rw [hT', kst_tvO_cut T σ A (pN n) hpn hnp]
    · show tv T σ _ = tv T' σ _
      rw [hT', tv_cutAt_k6t T σ hpn hnp]
  have hsq : Cch / Real.sqrt b ≤ Cch := by
    have : 1 ≤ Real.sqrt b := by rw [Real.one_le_sqrt]; exact_mod_cast hb1
    exact div_le_self hCch this
  have hdA : ∀ (X : PTree n), (∀ j ≤ m * L, |tv X σ (K5.node J j) - tvO X σ A (pN n) (K5.node J j)| ≤
      Cch / Real.sqrt b * dpow n (α' * ((m * L - j : ℕ) : ℝ))) →
      ∀ j ≤ m * L, |tv X σ (K5.node J j) - tvO X σ A (pN n) (K5.node J j)| ≤
        Cch * dpow n (α' * (((m * L : ℕ) : ℝ) - j)) := by
    intro X hX j hj
    refine (hX j hj).trans ?_
    rw [Nat.cast_sub hj]
    exact mul_le_mul_of_nonneg_right hsq (dpow_pos_k6t _).le
  have Fda : ∀ k < m, |tf T' σ (some (A, pN n)) (A.take ((k + 1) * L)) -
      tf T' σ none (A.take ((k + 1) * L))| ≤
      Cch * dpow n (α' * ((m : ℝ) * L - ((k : ℝ) * L + L))) := by
    intro k hk
    have hj : (k + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
    rw [htakej _ hj]
    have h := hdA T' hdiffc' ((k + 1) * L) hj
    rw [abs_sub_comm] at h
    refine h.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  have Fde : ∀ k < m, A.take (k * L) <+: z → A.take (k * L) <+: p →
      k * L + L + 2 ≤ p.length ∧
      |tf T σ none (p.take (k * L + L)) - tf T' σ none (p.take (k * L + L))| ≤
        dpow n (α' * ((me : ℝ) * L - ((k : ℝ) * L + L))) := by
    intro k hk _ hrp
    refine ⟨hplen k hk hrp, ?_⟩
    have := kst_contr hd hL1 hb1 hα'0 hK5 hstop st st' σ hT' hPm.1 hPm.2 (k * L + L)
    push_cast at this; exact this
  -- the mixed forward differences
  obtain ⟨W, hWa, hWp, hWeq, hWbr, hWmax⟩ := kst_lcp A p
  obtain ⟨hK1, hKb, hKs⟩ := Kmu_props (n := n) (α := α') (θ := θ) (Kh := Cch) hρ
  have hμ : ∀ j ≤ m * L, A.take j <+: p →
      |tvO T σ A (pN n) (A.take j) - tvO T' σ A (pN n) (A.take j) - tv T σ (A.take j) +
        tv T' σ (A.take j)| ≤
        Kmu n α' θ Cch * dpow n (α' * ((m : ℝ) * L + (me : ℝ) * L - W - j)) := by
    intro j hj hjp
    have hjA : (A.take j).length = j := by rw [List.length_take, hal]; omega
    have hpj : A.take j = p.take j := by rw [List.prefix_iff_eq_take.mp hjp, hjA]
    have hcon := kst_contr hd hL1 hb1 hα'0 hK5 hstop st st' σ hT' hPm.1 hPm.2
    by_cases hAp : W = A.length
    · have hap : A <+: p := by
        have : A.take W = A := by rw [hAp, List.take_length]
        rw [← this, hWeq]; exact List.take_prefix _ _
      have hWr : (W : ℝ) = (m : ℝ) * L := by rw [hAp, hal]; push_cast; ring
      have e1 : tvO T' σ A (pN n) = tvO T σ A (pN n) := by rw [hT']; exact kst_tvO_below T σ (pN n) hap
      rw [e1]
      have h := hcon j
      rw [← hpj] at h
      calc _ = |tv T σ (A.take j) - tv T' σ (A.take j)| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ dpow n (α' * ((me : ℝ) * L - j)) := h
        _ ≤ Kmu n α' θ Cch * dpow n (α' * ((m : ℝ) * L + (me : ℝ) * L - W - j)) := by
            rw [hWr, show (m : ℝ) * L + (me : ℝ) * L - (m : ℝ) * L - j = (me : ℝ) * L - j by ring]
            have := (dpow_pos_k6t (n := n) (α' * ((me : ℝ) * L - j))).le
            nlinarith
    · have hWlt : W < A.length := lt_of_le_of_ne hWa hAp
      have hWlt' : W < p.length := by
        rcases lt_or_eq_of_le hWp with h | h
        · exact h
        · exfalso; apply hpa
          have : p.take W = p := by rw [h, List.take_length]
          rw [← this, ← hWeq]; exact List.take_prefix _ _
      have hjW : j ≤ W := hWmax j (by rw [hal]; exact hj)
        (by have := hjp.length_le; rwa [hjA] at this) (by rw [hpj])
      have hwp : K5.node J W <+: p := by
        rw [← htakej W (by rw [← hal]; exact hWa), hWeq]; exact List.take_prefix _ _
      have hbr : ¬ K5.node J (W + 1) <+: p := by
        intro h
        apply hWbr hWlt hWlt'
        rw [htakej (W + 1) (by rw [← hal]; omega), List.prefix_iff_eq_take.mp h,
          Bridge.node_length]
      have hWN : W < m * L := by rw [← hal]; exact hWlt
      have key := kst_mu hd hb1 hT' hq hq' hside hh1 hh2 hh1' hh2' hs1 hs2 hr0 hrq henv hθ hnear
        hWN hwp hbr hWlt' hα'0 hCch (E := (me : ℝ) * L) (fun j => hcon j)
        (hdA T hdiffc) (hdA T' hdiffc') hKb hKs j hjW
      rw [htakej j hj]
      refine key.trans (le_of_eq ?_)
      congr 2; push_cast; ring
  have Fmu : ∀ k < m, A.take ((k + 1) * L) <+: p →
      |tf T σ (some (A, pN n)) (A.take ((k + 1) * L)) -
        tf T' σ (some (A, pN n)) (A.take ((k + 1) * L)) -
        tf T σ none (A.take ((k + 1) * L)) + tf T' σ none (A.take ((k + 1) * L))| ≤
        Kmu n α' θ Cch * dpow n (α' * ((m : ℝ) * L + (me : ℝ) * L - W - ((k : ℝ) * L + L))) := by
    intro k hk h
    have := hμ ((k + 1) * L) (Nat.mul_le_mul_right L (by omega)) h
    refine this.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  -- tails
  have hzA : ∀ k < m, A.take (k * L) <+: z → ∀ i ≤ k, z.take (i * L) = A.take (i * L) := by
    intro k hk hcz i hi
    have h1 : A.take (k * L) = z.take (k * L) := by
      rw [List.prefix_iff_eq_take.mp hcz, hlenk k hk]
    have hiL : i * L ≤ k * L := Nat.mul_le_mul_right L hi
    rw [show z.take (i * L) = (z.take (k * L)).take (i * L) by
      rw [List.take_take, min_eq_left hiL], ← h1, List.take_take, min_eq_left hiL]
  set U : ℝ := (unionLen [z, e, A] : ℝ) with hUdef
  set Ue : ℝ := (unionLen [z, e] : ℝ) with hUedef
  set Ua : ℝ := (unionLen [z, A] : ℝ) with hUadef
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hzU : (z.length : ℝ) ≤ U := by rw [hUdef]; exact_mod_cast (kst_U7 z e A).1
  have hAU : ((m * L : ℕ) : ℝ) ≤ U := by rw [hUdef, ← hal]; exact_mod_cast (kst_U7 z e A).2
  have hmU : (m : ℝ) ≤ U + 1 := by
    have : m ≤ m * L := Nat.le_mul_of_pos_right m hL1
    have h' : (m : ℝ) ≤ ((m * L : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have HY4 : ∀ k < m, A.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        C₁ * dpow n (α' * ((z.length : ℝ) - ((k : ℝ) * L + L))) := by
    intro k hk hcz hkz f hf
    have hr'len : (z.take (k * L + L)).length = (k + 1) * L := by
      rw [List.length_take, add_mul, one_mul]; omega
    have hcr' : A.take (k * L) <+: z.take (k * L + L) :=
      List.prefix_take_iff.2 ⟨hcz, by rw [hlenk k hk]; omega⟩
    have h := Htail' k hk _ hr'len hcr' z hz' (List.take_prefix _ _) f
      (by rw [hr'len, add_mul, one_mul]; omega)
    rw [hr'len] at h
    refine h.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  have hUe : ∀ w : Pos n, w <+: z → w <+: p → Ue ≤ (z.length : ℝ) + p.length + 1 - w.length := by
    intro w hwz hwp
    have h1 := unionLen_le_k6t hwz (hwp.trans hpe)
    have hwl : w.length ≤ e.length := (hwp.trans hpe).length_le
    have h2 : (unionLen [z, e] : ℝ) ≤ z.length + ((e.length - w.length : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub hwl] at h2
    have h3 : (e.length : ℝ) ≤ p.length + 1 := by exact_mod_cast hel
    rw [hUedef]; linarith
  obtain ⟨hG0, -⟩ := GG_parts_k6t n L b α' hM'0
  have HY34 : ∀ k < m, A.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f →
      |expC L T isReg none σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        GG_k6t n L b α' M' * (U + 1) * dpow n (α' * (Ue - ((k : ℝ) * L + L))) := by
    intro k hk hcz hkz f hf
    have hreg1 : ∀ i < k + 1, isRegOf L b T0 stopped (z.take (i * L)) = true := by
      intro i hi
      rw [hzA k hk hcz i (by omega)]; exact hregc' i (by omega)
    have h := expC_diff_k6t hd hL1 hb2 hα'0 hLT hM'0 hMB' hK5 hbal hstop st st' σu σ hT' hp hpz hz
      hz' hPm.2 hPm.1 hpH hmax hUe f (k + 1) (by rw [add_mul, one_mul]; omega)
      (by rw [add_mul, one_mul]; omega) hreg1
    rw [show (k + 1) * L = k * L + L by ring] at h
    refine h.trans ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk1, show ((k : ℝ) + 1) * L = (k : ℝ) * L + L by ring]
    apply mul_le_mul_of_nonneg_right _ (dpow_pos_k6t _).le
    apply mul_le_mul_of_nonneg_left _ hG0
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have HY24 : ∀ k < m, A.take (k * L) <+: z → k * L + L ≤ z.length → ∀ f : ℕ,
      z.length + 1 ≤ k * L + L + f → z.take (k * L + L) = A.take ((k + 1) * L) →
      |expC L T' isReg (some (A, pN n)) σu σ f (z.take (k * L + L)) z -
          expC L T' isReg none σu σ f (z.take (k * L + L)) z| ≤
        M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L)) * (U + 1) *
          dpow n (α' * (Ua - ((k : ℝ) * L + L))) := by
    intro k hk hcz hkz f hf hcont
    have hk1 : k + 1 < m := by
      by_contra h
      have hkm : k + 1 = m := by omega
      apply haz
      have : z.take (k * L + L) = A := by rw [hcont, hkm, ← hal, List.take_length]
      rw [← this]; exact List.take_prefix _ _
    have hcz1 : A.take ((k + 1) * L) <+: z := hcont ▸ List.take_prefix _ _
    have h := k6s_main hL1 hd hal hregc' hα'0 hM0 hCch hC₁ HA' (fun k hk => (HB' k hk).1)
      (fun k hk => (HB' k hk).2) Htail' (m - (k + 1) - 1) (k + 1) (by omega) z hz' hcz1 haz f
      (by rw [add_mul, one_mul]; omega)
    rw [← hcont] at h
    refine h.trans ?_
    have hP : 0 ≤ M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM0 hCch) (by linarith)) (dpow_pos_k6t _).le
    have hj : (((m - (k + 1) - 1 : ℕ) : ℝ) + 1) ≤ U + 1 := by
      have : m - (k + 1) - 1 + 1 ≤ m := by omega
      have h' : ((m - (k + 1) - 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have e : ((k + 1 : ℕ) : ℝ) * L = (k : ℝ) * L + L := by push_cast; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (dpow_pos_k6t _).le
    exact mul_le_mul_of_nonneg_left hj hP
  -- the exponents
  have hpE : (p.length : ℝ) < (me : ℝ) * L + (Blast L b : ℝ) := by exact_mod_cast hpH
  have heR : (e.length : ℝ) ≤ p.length + 1 := by exact_mod_cast hel
  have hU1 : ∀ k < m, A.take (k * L) <+: z → U ≤ Ue + (m : ℝ) * L - (k : ℝ) * L := by
    intro k hk hcz
    have h := kst_U1 (e := e) hcz (List.take_prefix (k * L) A)
    rw [hal, hlenk k hk] at h
    have h' : ((unionLen [z, e, A] : ℕ) : ℝ) ≤ ((unionLen [z, e] + (m * L - k * L) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_sub (by have := hmL k hk; omega)] at h'
    push_cast at h'
    rw [hUdef, hUedef]; linarith
  have hU2 : ∀ k < m, A.take (k * L) <+: z → A.take (k * L) <+: p →
      U ≤ Ua + (me : ℝ) * L + (Blast L b : ℝ) + 1 - (k : ℝ) * L := by
    intro k hk hcz hrp
    have h := kst_U2 (a := A) hcz (hrp.trans hpe)
    rw [hlenk k hk] at h
    have hke : k * L ≤ e.length := by
      have := (hrp.trans hpe).length_le; rwa [hlenk k hk] at this
    have h' : ((unionLen [z, e, A] : ℕ) : ℝ) ≤ ((unionLen [z, A] + (e.length - k * L) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_sub hke] at h'
    push_cast at h'
    rw [hUdef, hUadef]; linarith
  have hU3 : ∀ k < m, A.take (k * L) <+: z → A.take (k * L) <+: p →
      U ≤ (z.length : ℝ) + (m : ℝ) * L + (me : ℝ) * L + (Blast L b : ℝ) + 1 - 2 * ((k : ℝ) * L) := by
    intro k hk hcz hrp
    have h := kst_U4 hcz (List.take_prefix (k * L) A) (List.take_prefix (k * L) A) (hrp.trans hpe)
    rw [hlenk k hk, hal] at h
    have h' : ((unionLen [z, e, A] + k * L + k * L : ℕ) : ℝ) ≤ ((z.length + m * L + e.length : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [hUdef]; linarith
  have hwA : (A.take W).length = W := by rw [List.length_take, hal]; rw [← hal]; omega
  have hwe : A.take W <+: e := by rw [hWeq]; exact (List.take_prefix _ _).trans hpe
  have hU4 : ∀ k < m, A.take (k * L) <+: z →
      U ≤ (z.length : ℝ) + (m : ℝ) * L - (k : ℝ) * L + (me : ℝ) * L + (Blast L b : ℝ) + 1 - W := by
    intro k hk hcz
    have h := kst_U4 hcz (List.take_prefix (k * L) A) (List.take_prefix W A) hwe
    rw [hlenk k hk, hal, hwA] at h
    have h' : ((unionLen [z, e, A] + k * L + W : ℕ) : ℝ) ≤ ((z.length + m * L + e.length : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [hUdef]; linarith
  have hWm : (W : ℝ) ≤ (m : ℝ) * L := by
    have : W ≤ m * L := by rw [← hal]; exact hWa
    exact_mod_cast this
  have hcore := kst_core hd hL1 hb1 (T := T) (T' := T') (isReg := isReg) (σu := σu) (σ := σ)
    (a := A) (p := p) (z := z) (m := m) hal hregc' haz hz hz' (α' := α') (M := M) (Kh := Cch)
    (Kμ := Kmu n α' θ Cch) (C₁ := C₁) (G := GG_k6t n L b α' M')
    (Ks := M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L))) (E := (me : ℝ) * L) (W := (W : ℝ))
    (B := (Blast L b : ℝ)) (U := U) (Ue := Ue) (Ua := Ua) hα'0 hM0 hCch (by linarith) hC₁ hG0
    (mul_nonneg (mul_nonneg (mul_nonneg hM0 hCch) (by linarith)) (dpow_pos_k6t _).le)
    (Nat.cast_nonneg _) hU0 hMb hcomb Fs Fa Fe Fda Fde Fmu hWm HY4 HY34 HY24 HA
    (fun k hk s => by
      have h := (HB k hk).1 s
      refine h.trans (le_of_eq ?_)
      congr 3; ring)
    hU1 hU2 hU3 hU4 hmU
  exact hcore

/-! ## 12. The node -/

private lemma kst_poly2 (hd : 2 ≤ n + 1) {α₁ α₂ : ℝ} (h12 : α₁ < α₂) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 0 ≤ x → (x + 1) ^ 2 * dpow n (α₂ * x) ≤ C₀ * dpow n (α₁ * x) := by
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨K, hK, hp⟩ := SCGeom.poly_absorb hd1 (sub_pos.2 h12) 2
  refine ⟨K, hK.le, fun x hx => ?_⟩
  have h1 := hp x hx
  have hsplit : ((n + 1 : ℕ) : ℝ) ^ ((α₂ - α₁) * x) * dpow n (α₂ * x) = dpow n (α₁ * x) := by
    unfold dpow
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  calc (x + 1) ^ 2 * dpow n (α₂ * x)
      ≤ (K * ((n + 1 : ℕ) : ℝ) ^ ((α₂ - α₁) * x)) * dpow n (α₂ * x) :=
        mul_le_mul_of_nonneg_right (by rw [add_comm]; exact h1) (dpow_pos_k6t _).le
    _ = K * dpow n (α₁ * x) := by rw [mul_assoc, hsplit]

/-- **Node K6-SWITCH-TERM**, frozen statement `SCProjNodes.lean:667` (`projection.md:83, 89–91`). -/
theorem k6_switch_term_proof (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6SwitchTerm n α L b C := by
  intro α hα
  set α₁ := max α 0 with hα₁
  have hα₁0 : 0 ≤ α₁ := le_max_right _ _
  have hα₁1 : α₁ < 1 := max_lt hα one_pos
  have hαα₁ : α ≤ α₁ := le_max_left _ _
  set α' := (α₁ + 1) / 2 with hα'
  have hα'0 : 0 ≤ α' := by rw [hα']; linarith
  have hα'1 : α' < 1 := by rw [hα']; linarith
  have hα₁' : α₁ < α' := by rw [hα']; linarith
  obtain ⟨Lt, bt, hLt, hbt, hTerm⟩ := k6_term_proof hd hT hM α₁ hα₁1
  obtain ⟨Ls, bs, hLs, hbs, hSw⟩ :=
    k6_switch_proof (fun hd hT => k6_first_proof hd hT) hd hT hM α₁ hα₁1
  obtain ⟨Lf, bf, hLf, hbf, hFirst⟩ := k6_first_proof hd hT α' hα'1
  obtain ⟨L₁, b₁, hL₁, hb₁, hLT⟩ := hT α' hα'1
  obtain ⟨b₂, hb₂, hK5⟩ := K5.k5_tree_chain hd hα'1
  obtain ⟨Cch, hCch, bch, hbch, hchain⟩ := K5.k5_tree_chain_hat hd hα'1
  have hdlt : 1 / ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (-α') := K5.inv_lt_rpow_neg hd hα'1
  set θ := (1 / ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ (-α')) / 2 with hθdef
  obtain ⟨r, hr0, hrq, henv⟩ := K5.step_bound hd (show 1 / ((n + 1 : ℕ) : ℝ) < θ by
    rw [hθdef]; linarith)
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hρ : θ * dpow n (-α') < 1 := by
    have e : ((n + 1 : ℕ) : ℝ) ^ (-α') * dpow n (-α') = 1 := by
      unfold dpow; rw [← Real.rpow_add (by positivity)]; simp
    have hθlt : θ < ((n + 1 : ℕ) : ℝ) ^ (-α') := by rw [hθdef]; linarith
    have := mul_lt_mul_of_pos_right hθlt (dpow_pos_k6t (n := n) (-α'))
    linarith
  obtain ⟨Cn, hCn, hnear⟩ := K5.sandI_near hd
  obtain ⟨b₃, hb₃, hb₃r⟩ := K5.exists_b0 hCn hr0
  obtain ⟨b₄, hb₄, hcomb⟩ := kst_comb hd
  obtain ⟨C₀, hC₀, hpoly⟩ := kst_poly2 (n := n) hd hα₁'
  refine ⟨max (max Lt Ls) (max Lf L₁), max (max (max bt bs) (max bf b₁))
    (max (max b₂ bch) (max (max b₃ b₄) 2)),
    le_trans hLt (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun L hL b hb => ?_⟩
  have hLt' : Lt ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLs' : Ls ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLf' : Lf ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL₁' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans hLt hLt'
  have hbt' : bt ≤ b := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hb
  have hbs' : bs ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hb
  have hbf' : bf ≤ b := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hb
  have hb₁' : b₁ ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hb
  have hb₂' : b₂ ≤ b := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hb
  have hbch' : bch ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hb
  have hb₃' : b₃ ≤ b := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hb
  have hb₄' : b₄ ≤ b := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hb
  have hb2 : 2 ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨CT, hCT, hTermL⟩ := hTerm L hLt' b hbt'
  obtain ⟨CS, hCS, hSwL⟩ := hSw L hLs' b hbs'
  obtain ⟨C₁, hC₁, hF1⟩ := hFirst L hLf' b hbf'
  obtain ⟨M, hM0, hMb⟩ := hM L
  obtain ⟨M', hM'0, hMB'⟩ := mixed_first_k6t hM L
  obtain ⟨hG0, -⟩ := GG_parts_k6t n L b α' hM'0
  set K0 := KK n α' M Cch (Kmu n α' θ Cch) C₁ (GG_k6t n L b α' M')
    (M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L))) (Blast L b) L with hK0def
  have hK0 : 0 ≤ K0 := KK_nonneg hM0 hCch (by linarith [(Kmu_props (n := n) (α := α')
    (θ := θ) (Kh := Cch) hρ).1]) hC₁ hG0
    (mul_nonneg (mul_nonneg (mul_nonneg hM0 hCch) (by linarith)) (dpow_pos_k6t _).le)
  set C2 := K0 * C₀ + CS * dpow n (-α₁) + CT with hC2
  have hC20 : 0 ≤ C2 := by have := (dpow_pos_k6t (n := n) (-α₁)).le; positivity
  refine ⟨C2 + CT, by linarith, ?_⟩
  intro T0 hbal stopped hstop st σu σ e he hσ hσ' Bbuf ω g J hc z
  dsimp only
  have hT' : actT b T0 stopped (Function.update st e true) =
      cutAt (actT b T0 stopped st) e.dropLast := promAt_update_k6t _ st e he
  set U : ℝ := (unionLen [z, e, k4a L Bbuf ω g J] : ℝ) with hUdef
  set Ue : ℝ := (unionLen [z, e] : ℝ) with hUedef
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hUe0 : 0 ≤ Ue := Nat.cast_nonneg _
  have hUeU : Ue ≤ U := by rw [hUdef, hUedef]; exact_mod_cast kst_U6 z e _
  have hKt := hTermL T0 hbal stopped hstop st σu σ e he hσ hσ' z
  -- the second conjunct at `α₁`
  have key : |(k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped)
        (some (k4a L Bbuf ω g J, pN n)) σu σ z -
        k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped)
          (some (k4a L Bbuf ω g J, pN n)) σu σ z) -
      (k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z -
        k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none
          σu σ z)| ≤ C2 * dpow n (α₁ * U) := by
    have hD := (dpow_pos_k6t (n := n) (α₁ * U)).le
    by_cases hp : e.dropLast ∈ nodes (actT b T0 stopped st)
    swap
    · rw [hT', cutAt_of_not_mem_k6t _ _ hp, sub_self, sub_self, sub_self, abs_zero]
      exact mul_nonneg hC20 hD
    by_cases hz : z ∈ nodes (actT b T0 stopped st)
    swap
    · have hz' : z ∉ nodes (actT b T0 stopped (Function.update st e true)) := by
        rw [hT']
        by_cases hpz : e.dropLast <+: z
        · exact not_mem_nodes_cutAt_k6t _ _ z hpz
        · rw [mem_nodes_cutAt_k6t _ _ z hpz]; exact hz
      unfold k3C
      simp only [if_neg hz, if_neg hz', sub_self, abs_zero]
      exact mul_nonneg hC20 hD
    by_cases hpz : e.dropLast <+: z
    · have hz' : z ∉ nodes (actT b T0 stopped (Function.update st e true)) := by
        rw [hT']; exact not_mem_nodes_cutAt_k6t _ _ z hpz
      have hS := (hSwL T0 hbal stopped hstop st σu σ hσ Bbuf ω g J hc z).2
      have e1 : ∀ ov, k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped)
          ov σu σ z = 0 := fun ov => by unfold k3C; rw [if_neg hz']
      rw [e1, e1, sub_zero, sub_zero]
      have hU : U ≤ (unionLen [z, k4a L Bbuf ω g J] : ℝ) + 1 := by
        have h := kst_U2 (a := k4a L Bbuf ω g J) hpz (List.dropLast_prefix e)
        have hel : e.length ≤ e.dropLast.length + 1 := by rw [List.length_dropLast]; omega
        have h' : unionLen [z, e, k4a L Bbuf ω g J] ≤ unionLen [z, k4a L Bbuf ω g J] + 1 := by omega
        rw [hUdef]; exact_mod_cast h'
      calc _ ≤ CS * dpow n (α₁ * (unionLen [z, k4a L Bbuf ω g J] : ℝ)) := hS
        _ ≤ CS * (dpow n (-(α₁ * 1)) * dpow n (α₁ * U)) :=
            mul_le_mul_of_nonneg_left (dpow_shift_k6t hα₁0 (by linarith)) hCS
        _ = CS * dpow n (-α₁) * dpow n (α₁ * U) := by rw [mul_one]; ring
        _ ≤ C2 * dpow n (α₁ * U) := by
            apply mul_le_mul_of_nonneg_right _ hD
            have := mul_nonneg hK0 hC₀
            rw [hC2]; linarith
    have hz' : z ∈ nodes (actT b T0 stopped (Function.update st e true)) := by
      rw [hT', mem_nodes_cutAt_k6t _ _ z hpz]; exact hz
    by_cases haz : k4a L Bbuf ω g J <+: z
    · obtain ⟨m, hm, -, ha, -, -, hregc⟩ := k6s_caseC hL1 hc
      have hal : (k4a L Bbuf ω g J).length = m * L := by rw [ha, Bridge.node_length]
      have hregc' : ∀ k < m, isRegOf L b T0 stopped ((k4a L Bbuf ω g J).take (k * L)) = true := by
        intro k hk; rw [ha, Bridge.node_take J (Nat.mul_le_mul_right L hk.le)]; exact hregc k hk
      have hmz : m - 1 + 1 ≤ z.length + 1 := by
        have h1 := haz.length_le
        rw [hal] at h1
        have h2 : m ≤ m * L := Nat.le_mul_of_pos_right m hL1
        omega
      have h0 : ∀ X : PTree n, X = actT b T0 stopped st ∨
          X = actT b T0 stopped (Function.update st e true) →
          k3C L X (isRegOf L b T0 stopped) (some (k4a L Bbuf ω g J, pN n)) σu σ z = 0 := by
        intro X _
        unfold k3C
        split_ifs
        · have := k6s_expC_ov_zero hL1 X (isRegOf L b T0 stopped) σu σ _ (pN n) m hal hregc' z haz
            (m - 1) 0 (z.length + 1) (by omega) hmz
          simpa only [zero_mul, List.take_zero] using this
        · rfl
      rw [h0 _ (Or.inl rfl), h0 _ (Or.inr rfl), sub_self, zero_sub, abs_neg]
      have hU : U ≤ Ue := by rw [hUdef, hUedef]; exact_mod_cast kst_U5 haz
      calc _ ≤ CT * dpow n (α₁ * Ue) := hKt
        _ ≤ CT * dpow n (α₁ * U) := by
            apply mul_le_mul_of_nonneg_left _ hCT
            exact dpow_anti_k6t (mul_le_mul_of_nonneg_left hU hα₁0)
        _ ≤ C2 * dpow n (α₁ * U) := by
            apply mul_le_mul_of_nonneg_right _ hD
            have := mul_nonneg hK0 hC₀
            have := mul_nonneg hCS (dpow_pos_k6t (n := n) (-α₁)).le
            rw [hC2]; linarith
    · have hmain := kst_main hd hL1 hb2 hα'0 (hLT L hL₁' b hb₁') (hK5 b hb₂') (hchain b hbch')
        hCch hF1 hC₁ hM0 hMb hM'0 hMB' (hcomb b hb₄') hr0.le hrq henv hθ0 hρ
        (fun x hx => (hnear b hb1 x hx).trans (hb₃r b hb₃')) hbal hstop st σu σ he hσ hσ' hc hz
        hpz haz hp
      rw [← hK0def, ← hUdef] at hmain
      have hp2 := hpoly U hU0
      calc _ = |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z -
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z -
            k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z +
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none
              σu σ z| := by congr 1; ring
        _ ≤ K0 * (U + 1) ^ 2 * dpow n (α' * U) := hmain
        _ ≤ K0 * (C₀ * dpow n (α₁ * U)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp2 hK0
        _ ≤ C2 * dpow n (α₁ * U) := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hD
            have := mul_nonneg hCS (dpow_pos_k6t (n := n) (-α₁)).le
            rw [hC2]; linarith
  have hDU : dpow n (α₁ * U) ≤ dpow n (α * U) :=
    dpow_anti_k6t (mul_le_mul_of_nonneg_right hαα₁ hU0)
  have hDUe : dpow n (α₁ * Ue) ≤ dpow n (α * Ue) :=
    dpow_anti_k6t (mul_le_mul_of_nonneg_right hαα₁ hUe0)
  have hDUUe : dpow n (α₁ * U) ≤ dpow n (α₁ * Ue) :=
    dpow_anti_k6t (mul_le_mul_of_nonneg_left hUeU hα₁0)
  refine ⟨?_, ?_⟩
  · calc _ = |((k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z -
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z) -
          (k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z -
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none
              σu σ z)) +
          (k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z -
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none
              σu σ z)| := by congr 1; ring
      _ ≤ C2 * dpow n (α₁ * U) + CT * dpow n (α₁ * Ue) := (abs_add_le _ _).trans (add_le_add key hKt)
      _ ≤ C2 * dpow n (α₁ * Ue) + CT * dpow n (α₁ * Ue) :=
          add_le_add (mul_le_mul_of_nonneg_left hDUUe hC20) le_rfl
      _ = (C2 + CT) * dpow n (α₁ * Ue) := by ring
      _ ≤ (C2 + CT) * dpow n (α * Ue) := mul_le_mul_of_nonneg_left hDUe (by linarith)
  · calc _ ≤ C2 * dpow n (α₁ * U) := key
      _ ≤ (C2 + CT) * dpow n (α * U) :=
          mul_le_mul (by linarith) hDU (dpow_pos_k6t _).le (by linarith)

end CritFPTAS.SC.Proj.N
