import CritFPTAS.SCBatchesStmts
import Mathlib.Analysis.MeanInequalities

/-!
# SC-BATCHES node [J11] `j11`: proof (the frozen type `J11Stmt`)

Source: `proof/batches.md:182-186`. No `may_assume` inputs. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Hard-core occupancy bounds for `sRow` and `pst` -/

private lemma hcWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (σ : V → Bool) : 0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun v _ => hlam v
  · exact le_rfl

private lemma hcWeight_false {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by
    ext v; simp [SCProb.occSet]
  have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (Finset.notMem_empty x)
  simp [SCProb.hcWeight, hocc, hind]

private lemma occB_nonneg {V : Type} (z : V) (σ : V → Bool) :
    0 ≤ SCCutsPre.occB z σ := by
  unfold SCCutsPre.occB; split_ifs <;> norm_num

private lemma occB_le_one {V : Type} (z : V) (σ : V → Bool) :
    SCCutsPre.occB z σ ≤ 1 := by
  unfold SCCutsPre.occB; split_ifs <;> norm_num

private lemma sRow_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a z : V} (hadj : G.Adj a z) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a z ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a z ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 : (1 : ℝ) ≤ ∑ τ, SCProb.hcWeight G lam τ := by
      rw [← hcWeight_false G lam]
      exact Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (Finset.mem_univ _)
    linarith
  have hμf : 0 < μ (fun _ => false) := by
    change 0 < SCProb.hcWeight G lam (fun _ => false) / ∑ τ, SCProb.hcWeight G lam τ
    rw [hcWeight_false]
    exact div_pos one_pos hZpos
  have hsub : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := by
    calc 1 - SCCutsPre.Ex μ (SCCutsPre.occB a)
        = (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB a τ := by rw [hμ1]; rfl
      _ = ∑ τ, (μ τ - μ τ * SCCutsPre.occB a τ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := Finset.sum_congr rfl fun τ _ => by ring
  have hden_pos : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    have hle : μ (fun _ => false) * (1 - SCCutsPre.occB a (fun _ => false)) ≤
        ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) :=
      Finset.single_le_sum (f := fun τ => μ τ * (1 - SCCutsPre.occB a τ))
        (fun τ _ => mul_nonneg (hμ0 τ) (by linarith [occB_le_one a τ]))
        (Finset.mem_univ (fun _ => false))
    have h0 : SCCutsPre.occB a (fun _ => false) = 0 := by simp [SCCutsPre.occB]
    rw [h0] at hle
    linarith
  have hnum_nn : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB z) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (occB_nonneg z τ)
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB z) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hz : τ z = true
    · by_cases ha : τ a = true
      · have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
          hind a (by simp [SCProb.occSet, ha]) z (by simp [SCProb.occSet, hz]) hadj
        have hμz : μ τ = 0 := by
          change SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' = 0
          simp [SCProb.hcWeight, hnot]
        simp [hμz]
      · have haf : τ a = false := Bool.eq_false_iff.2 ha
        simp [SCCutsPre.occB, hz, haf]
    · have hzf : τ z = false := Bool.eq_false_iff.2 hz
      have h0 : SCCutsPre.occB z τ = 0 := by simp [SCCutsPre.occB, hzf]
      rw [h0, mul_zero]
      exact mul_nonneg (hμ0 τ) (by linarith [occB_le_one a τ])
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 hnum_le⟩

private lemma pst_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (I : Finset V) (z w : V) (σ : V → Bool) :
    0 ≤ pst (SCProb.hcMu G lam) I z w σ ∧ pst (SCProb.hcMu G lam) I z w σ ≤ 1 := by
  have hμ0 := SCPositive.hcMu_nonneg G hlam
  unfold pst SCCutsPre.condE
  have hnum_nn : 0 ≤ ∑ τ, if (∀ v ∈ insert z (univ \ I), τ v = Function.update σ z false v) then
      SCProb.hcMu G lam τ * SCCutsPre.occB w τ else 0 :=
    Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact mul_nonneg (hμ0 τ) (occB_nonneg w τ)
      · exact le_rfl
  have hden_nn : 0 ≤ ∑ τ, if (∀ v ∈ insert z (univ \ I), τ v = Function.update σ z false v) then
      SCProb.hcMu G lam τ else 0 :=
    Finset.sum_nonneg fun τ _ => by split_ifs <;> [exact hμ0 τ; exact le_rfl]
  have hle : (∑ τ, if (∀ v ∈ insert z (univ \ I), τ v = Function.update σ z false v) then
        SCProb.hcMu G lam τ * SCCutsPre.occB w τ else 0) ≤
      ∑ τ, if (∀ v ∈ insert z (univ \ I), τ v = Function.update σ z false v) then
        SCProb.hcMu G lam τ else 0 :=
    Finset.sum_le_sum fun τ _ => by
      split_ifs
      · calc SCProb.hcMu G lam τ * SCCutsPre.occB w τ
            ≤ SCProb.hcMu G lam τ * 1 := mul_le_mul_of_nonneg_left (occB_le_one w τ) (hμ0 τ)
          _ = SCProb.hcMu G lam τ := mul_one _
      · exact le_rfl
  exact ⟨div_nonneg hnum_nn hden_nn, div_le_one_of_le₀ hle hden_nn⟩

private lemma hcMu_le_lam_mul_update_false {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {w : V} {τ : V → Bool} (ht : τ w = true) :
    SCProb.hcMu G lam τ ≤ lam w * SCProb.hcMu G lam (Function.update τ w false) := by
  have hZnn : 0 ≤ ∑ τ', SCProb.hcWeight G lam τ' :=
    Finset.sum_nonneg fun τ' _ => hcWeight_nonneg G hlam τ'
  have hw : SCProb.hcWeight G lam τ ≤
      lam w * SCProb.hcWeight G lam (Function.update τ w false) := by
    unfold SCProb.hcWeight
    by_cases hI : IsIndep G (SCProb.occSet τ)
    · have hocc : SCProb.occSet (Function.update τ w false) = (SCProb.occSet τ).erase w := by
        ext v
        by_cases hv : v = w
        · subst hv; simp [SCProb.occSet]
        · simp [SCProb.occSet, hv]
      have hI' : IsIndep G (SCProb.occSet (Function.update τ w false)) := by
        rw [hocc]
        intro x hx y hy
        exact hI x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have hwmem : w ∈ SCProb.occSet τ := by simp [SCProb.occSet, ht]
      rw [if_pos hI, if_pos hI', hocc, Finset.mul_prod_erase _ _ hwmem]
    · rw [if_neg hI]
      exact mul_nonneg (hlam w) (hcWeight_nonneg G hlam _)
  unfold SCProb.hcMu
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw hZnn

private lemma pst_le_activity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {z w : V} (hwz : w ≠ z) (hwI : w ∈ I) (σ : V → Bool) :
    pst (SCProb.hcMu G lam) I z w σ ≤ lam w / (1 + lam w) := by
  set μ := SCProb.hcMu G lam
  set B : Finset V := insert z (univ \ I)
  set σ' : V → Bool := Function.update σ z false
  have hwB : w ∉ B := by simp [B, hwz, hwI]
  set S : Finset (V → Bool) := univ.filter (fun τ => ∀ v ∈ B, τ v = σ' v)
  set S1 : Finset (V → Bool) := S.filter (fun τ => τ w = true)
  set S0 : Finset (V → Bool) := S.filter (fun τ => τ w = false)
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hnum : (∑ τ, if (∀ v ∈ B, τ v = σ' v) then μ τ * SCCutsPre.occB w τ else 0) =
      ∑ τ ∈ S1, μ τ := by
    rw [← Finset.sum_filter]
    have h1 : ∑ τ ∈ S, μ τ * SCCutsPre.occB w τ =
        ∑ τ ∈ S, if τ w = true then μ τ else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold SCCutsPre.occB; split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
  have hden : (∑ τ, if (∀ v ∈ B, τ v = σ' v) then μ τ else 0) =
      (∑ τ ∈ S1, μ τ) + ∑ τ ∈ S0, μ τ := by
    rw [← Finset.sum_filter]
    have hS0 : S0 = S.filter (fun τ => ¬ (τ w = true)) := by
      ext τ
      simp only [S0, Finset.mem_filter, Bool.not_eq_true]
    rw [hS0, Finset.sum_filter_add_sum_filter_not]
  have hA0 : 0 ≤ ∑ τ ∈ S1, μ τ := Finset.sum_nonneg fun τ _ => hμ0 τ
  have hB0 : 0 ≤ ∑ τ ∈ S0, μ τ := Finset.sum_nonneg fun τ _ => hμ0 τ
  have hAB : ∑ τ ∈ S1, μ τ ≤ lam w * ∑ τ ∈ S0, μ τ := by
    let f : (V → Bool) → (V → Bool) := fun τ => Function.update τ w false
    have hinj : Set.InjOn f (S1 : Set (V → Bool)) := by
      intro τ₁ hτ₁ τ₂ hτ₂ heq
      funext v
      by_cases hv : v = w
      · subst hv
        rw [(Finset.mem_filter.1 hτ₁).2, (Finset.mem_filter.1 hτ₂).2]
      · have h := congr_fun heq v
        simpa [f, Function.update_of_ne hv] using h
    have hsub : S1.image f ⊆ S0 := by
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hτ'
      have hτS := (Finset.mem_filter.1 hτ).1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v hv => ?_⟩, by simp [f]⟩
      have hvw : v ≠ w := fun h => hwB (h ▸ hv)
      dsimp only [f]
      rw [Function.update_of_ne hvw]
      exact (Finset.mem_filter.1 hτS).2 v hv
    calc ∑ τ ∈ S1, μ τ
        ≤ ∑ τ ∈ S1, lam w * μ (f τ) :=
          Finset.sum_le_sum fun τ hτ =>
            hcMu_le_lam_mul_update_false G hlam (Finset.mem_filter.1 hτ).2
      _ = lam w * ∑ τ ∈ S1, μ (f τ) := by rw [← Finset.mul_sum]
      _ = lam w * ∑ τ' ∈ S1.image f, μ τ' := by rw [Finset.sum_image hinj]
      _ ≤ lam w * ∑ τ' ∈ S0, μ τ' :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ' _ _ => hμ0 τ') (hlam w)
  change (∑ τ, if (∀ v ∈ B, τ v = σ' v) then μ τ * SCCutsPre.occB w τ else 0) /
      (∑ τ, if (∀ v ∈ B, τ v = σ' v) then μ τ else 0) ≤ lam w / (1 + lam w)
  rw [hnum, hden]
  by_cases hzero : (∑ τ ∈ S1, μ τ) + ∑ τ ∈ S0, μ τ = 0
  · rw [hzero, div_zero]
    exact div_nonneg (hlam w) (by linarith [hlam w])
  · have hpos : 0 < (∑ τ ∈ S1, μ τ) + ∑ τ ∈ S0, μ τ :=
      lt_of_le_of_ne (add_nonneg hA0 hB0) (Ne.symm hzero)
    rw [div_le_div_iff₀ hpos (by linarith [hlam w])]
    nlinarith

private lemma activity_div_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## Batch parameter bounds and path membership in `bInt` -/

private lemma batAt_mem_batches {K NB : ℕ} {R : ℕ} {θ : RPar K NB} {k : ℕ}
    (hk : k < nBat R θ) : batAt R θ k ∈ batches R θ := by
  unfold batAt nBat at *
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

private lemma batAt_len_le_R {K NB : ℕ} {R : ℕ} {θ : RPar K NB} {k : ℕ}
    (hk : k < nBat R θ) : (batAt R θ k).len ≤ R := by
  have hmem := batAt_mem_batches hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hb⟩ := hmem
  rw [List.mem_map] at hb
  obtain ⟨b, _, hEq⟩ := hb
  rw [← hEq]
  exact min_le_left _ _

private lemma two_mul_R_le_batAt_dep {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    2 * R ≤ (batAt R θ k).dep := by
  have hmem := batAt_mem_batches hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hb⟩ := hmem
  rw [List.mem_map] at hb
  obtain ⟨b, _, hEq⟩ := hb
  rw [← hEq]
  dsimp only [depAt]
  split_ifs with hlt
  · have h2 := (Finset.mem_product.1 hθ).2
    have hh := Fintype.mem_piFinset.1 h2 h
    have hdep := Fintype.mem_piFinset.1 hh ⟨b, hlt⟩
    exact (Finset.mem_Icc.1 hdep).1
  · exact le_rfl

private lemma extSet_mem_props {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a₀ x : V} {t j : ℕ} {u u' : List V}
    (hu : u ∈ rtPre G a₀ x t) (hu' : u' ∈ extSet G a₀ x u j) :
    u' ∈ Walks.pfrom G x ∧ u'.length = t + j + 1 ∧ a₀ ∉ u' ∧ u <+: u' := by
  have hu_len : u.length = t + 1 := (Finset.mem_filter.1 hu).2.1
  have hu'_filt := Finset.mem_filter.1 hu'
  have hu'_rt := Finset.mem_filter.1 hu'_filt.1
  refine ⟨hu'_rt.1, ?_, hu'_rt.2.2, hu'_filt.2⟩
  omega

private lemma vtx_adj_of_pfrom {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {u' : List V}
    (hu' : u' ∈ Walks.pfrom G x) {s : ℕ} (hs : s + 1 < u'.length) :
    G.Adj (vtx x u' s) (vtx x u' (s + 1)) := by
  have hchain := (Walks.mem_pfrom.1 hu').2.2
  have hs0 : s < u'.length := by omega
  unfold vtx
  rw [List.getD_eq_getElem _ _ hs0, List.getD_eq_getElem _ _ hs]
  exact List.isChain_iff_getElem.1 hchain s hs

private lemma vtx_mem_bInt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} (hk : k < nBat R θ)
    {u u' : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hu' : u' ∈ extSet G a₀ x u (batAt R θ k).len)
    {m : ℕ} (hm : m < (batAt R θ k).len) :
    vtx x u' ((batAt R θ k).start + m) ∈ bInt G R θ a₀ x u k := by
  set t := (batAt R θ k).start
  set l := (batAt R θ k).len
  set D := (batAt R θ k).dep
  obtain ⟨hu'_pf, hu'_len, ha₀, hpre⟩ := extSet_mem_props G hu hu'
  obtain ⟨hu'_head, hu'_nodup, hu'_chain⟩ := Walks.mem_pfrom.1 hu'_pf
  have hu_len : u.length = t + 1 := (Finset.mem_filter.1 hu).2.1
  have hu_head : u.head? = some x := (Walks.mem_pfrom.1 (Finset.mem_filter.1 hu).1).1
  have hmD : m < D := by
    have h1 := batAt_len_le_R hk
    have h2 := two_mul_R_le_batAt_dep hθ hk
    omega
  let full : List V := a₀ :: u'
  have hfull_len : full.length = t + l + 2 := by simp [full, hu'_len]
  have hfull_nodup : full.Nodup := List.nodup_cons.2 ⟨ha₀, hu'_nodup⟩
  have hfull_chain : full.IsChain G.Adj := by
    cases h_eq : u' with
    | nil => simp [h_eq] at hu'_head
    | cons y rest =>
      rw [h_eq] at hu'_head hu'_chain
      have hy : y = x := Option.some.inj hu'_head
      subst hy
      dsimp only [full]
      rw [h_eq]
      exact List.isChain_cons_cons.2 ⟨hadj, hu'_chain⟩
  let q : List V := (full.drop t).take (m + 2)
  have hq_len : q.length = m + 2 := by
    simp only [q, List.length_take, List.length_drop, hfull_len]
    omega
  have hq_get : ∀ j (hj : j < m + 2), q[j]'(by omega) = full[t + j]'(by omega) := by
    intro j hj
    simp only [q, List.getElem_take, List.getElem_drop]
  have hpre_get : ∀ j (hj : j < u.length), u[j] = u'[j]'(by
      have := hpre.length_le; omega) := by
    intro j hj
    exact List.IsPrefix.getElem hpre hj
  have hfull_t : full[t]'(by omega) = prd a₀ u t := by
    by_cases ht : t = 0
    · have h0 : full[t]'(by omega) = full[0]'(by omega) := by congr 1
      rw [h0]
      simp [full, prd, ht]
    · have ht1 : t - 1 < u.length := by omega
      have h1 : full[t]'(by omega) = full[(t - 1) + 1]'(by omega) := by congr 1; omega
      rw [h1]
      change u'[t - 1]'(by omega) = prd a₀ u t
      rw [← hpre_get (t - 1) ht1]
      unfold prd
      rw [if_neg ht, List.getD_eq_getElem _ _ ht1]
  have hfull_t1 : full[t + 1]'(by omega) = vtx x u t := by
    have ht : t < u.length := by omega
    have : full[t + 1]'(by omega) = u'[t]'(by omega) := rfl
    rw [this, ← hpre_get t ht]
    unfold vtx
    rw [List.getD_eq_getElem _ _ ht]
  have hq_head : q.head? = some (prd a₀ u t) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simpa using (hq_get 0 (by omega)).trans hfull_t
  have hq_nodup : q.Nodup :=
    hfull_nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hq_chain : q.IsChain G.Adj := (hfull_chain.drop t).take (m + 2)
  have hq_pf : q ∈ Walks.pfrom G (prd a₀ u t) :=
    Walks.mem_pfrom.2 ⟨hq_head, hq_nodup, hq_chain⟩
  have hq_one : q[1]? = some (vtx x u t) := by
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    exact (hq_get 1 (by omega)).trans hfull_t1
  have hq_fwd : q ∈ SCLarge.fwdPaths G (prd a₀ u t) (vtx x u t) m :=
    Finset.mem_filter.2 ⟨hq_pf, hq_len, hq_one⟩
  have hq_last : q.getLastD (prd a₀ u t) = vtx x u' (t + m) := by
    have hne : q ≠ [] := by intro h; simp [h] at hq_len
    apply (Walks.getLastD_eq_iff hne).2
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1
    have heq : q[q.length - 1]'(by omega) = q[m + 1]'(by omega) := by
      congr 1; omega
    rw [heq, hq_get (m + 1) (by omega)]
    have htm : t + m < u'.length := by omega
    calc full[t + (m + 1)]'(by omega)
        = full[(t + m) + 1]'(by omega) := rfl
      _ = u'[t + m]'htm := rfl
      _ = vtx x u' (t + m) := by unfold vtx; rw [List.getD_eq_getElem _ _ htm]
  refine Finset.mem_union_right _ ?_
  unfold fwdSet
  refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hmD, ?_⟩
  exact Finset.mem_image.2 ⟨q, hq_fwd, hq_last⟩

/-! ## Pointwise bound on `zCoef` -/

private lemma abs_zCoef_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {u u' : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hu' : u' ∈ extSet G a₀ x u (batAt R θ k).len)
    {i : ℕ} (hi : i ≤ (batAt R θ k).len) (σ : V → Bool) :
    |zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' (batAt R θ k).start (batAt R θ k).len i σ| ≤
      (lamc d / (1 + lamc d))⁻¹ * (lamc d / (1 + lamc d)) ^ ((batAt R θ k).len - i) := by
  set t := (batAt R θ k).start
  set l := (batAt R θ k).len
  set I := bInt G R θ a₀ x u k
  set β : ℝ := lamc d / (1 + lamc d)
  have hlc : 0 < lamc d := lamc_pos hd
  have hβ_pos : 0 < β := div_pos hlc (by linarith)
  have hβ_lt : β < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hRow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hlam_le : ∀ v, lam v ≤ lamc d := fun v => by
    rcases hRow.lam_ok v with h | h
    · rw [h]; exact hlc.le
    · exact h.2
  obtain ⟨hu'_pf, hu'_len, _, _⟩ := extSet_mem_props G hu hu'
  unfold zCoef
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte, abs_one, Nat.sub_self, pow_zero, mul_one]
    exact (one_le_inv₀ hβ_pos).2 hβ_lt.le
  · have hilt : i < l := lt_of_le_of_ne hi hil
    rw [if_neg hil, abs_mul, abs_mul]
    have hsign : |(if i = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [hsign, one_mul]
    have hadj_l : G.Adj (vtx x u' (t + l - 1)) (vtx x u' (t + l)) := by
      have heq : t + l - 1 + 1 = t + l := by omega
      have h := vtx_adj_of_pfrom G hu'_pf (s := t + l - 1) (by omega)
      rwa [heq] at h
    have hs := sRow_bounds G hlam0 hadj_l
    have hp := pst_bounds G hlam0 I (vtx x u' (t + l - 1)) (vtx x u' (t + l)) σ
    have hdiff : |SCCutsPre.sRow (SCProb.hcMu G lam) (vtx x u' (t + l - 1)) (vtx x u' (t + l)) -
        pst (SCProb.hcMu G lam) I (vtx x u' (t + l - 1)) (vtx x u' (t + l)) σ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hprod : |∏ m ∈ Ioo i l,
        (-pst (SCProb.hcMu G lam) I (vtx x u' (t + m - 1)) (vtx x u' (t + m)) σ)| ≤
        β ^ (l - i - 1) := by
      rw [Finset.abs_prod]
      calc ∏ m ∈ Ioo i l,
            |-pst (SCProb.hcMu G lam) I (vtx x u' (t + m - 1)) (vtx x u' (t + m)) σ|
          ≤ ∏ _m ∈ Ioo i l, β := by
            refine Finset.prod_le_prod₀ (fun m _ => abs_nonneg _) fun m hm => ?_
            have hm1 : i < m := (Finset.mem_Ioo.1 hm).1
            have hm2 : m < l := (Finset.mem_Ioo.1 hm).2
            rw [abs_neg]
            have hpm := pst_bounds G hlam0 I (vtx x u' (t + m - 1)) (vtx x u' (t + m)) σ
            rw [abs_of_nonneg hpm.1]
            have hadj_m : G.Adj (vtx x u' (t + m - 1)) (vtx x u' (t + m)) := by
              have heq : t + m - 1 + 1 = t + m := by omega
              have h := vtx_adj_of_pfrom G hu'_pf (s := t + m - 1) (by omega)
              rwa [heq] at h
            have hne : vtx x u' (t + m) ≠ vtx x u' (t + m - 1) := hadj_m.ne.symm
            have hmem : vtx x u' (t + m) ∈ I := vtx_mem_bInt G hθ hRow.dart hk hu hu' hm2
            exact (pst_le_activity G hlam0 hne hmem σ).trans
              (activity_div_mono (hlam0 _) (hlam_le _))
        _ = β ^ (Ioo i l).card := by rw [Finset.prod_const]
        _ = β ^ (l - i - 1) := by rw [Nat.card_Ioo]
    have hβeq : β ^ (l - i - 1) = β⁻¹ * β ^ (l - i) := by
      have he : l - i = (l - i - 1) + 1 := by omega
      conv_rhs => rw [he, pow_succ']
      rw [inv_mul_cancel_left₀ hβ_pos.ne']
    calc |SCCutsPre.sRow (SCProb.hcMu G lam) (vtx x u' (t + l - 1)) (vtx x u' (t + l)) -
            pst (SCProb.hcMu G lam) I (vtx x u' (t + l - 1)) (vtx x u' (t + l)) σ| *
          |∏ m ∈ Ioo i l,
            (-pst (SCProb.hcMu G lam) I (vtx x u' (t + m - 1)) (vtx x u' (t + m)) σ)|
        ≤ 1 * β ^ (l - i - 1) :=
          mul_le_mul hdiff hprod (abs_nonneg _) zero_le_one
      _ = β⁻¹ * β ^ (l - i) := by rw [one_mul, hβeq]

/-! ## Branching count for simple path continuations -/

private lemma card_pfrom_prefix_one_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (x : V) (w : List V) (hw : w ∈ Walks.pfrom G x) (hlen : 2 ≤ w.length) :
    ((Walks.pfrom G x).filter (fun v => v.length = w.length + 1 ∧ w <+: v)).card ≤ d := by
  let curr : V := w[w.length - 1]'(by omega)
  let prev : V := w[w.length - 2]'(by omega)
  have hw_chain := (Walks.mem_pfrom.1 hw).2.2
  have hadj_pc : G.Adj prev curr := by
    have h := List.isChain_iff_getElem.1 hw_chain (w.length - 2) (by omega)
    have heq : w.length - 2 + 1 = w.length - 1 := by omega
    simpa [prev, curr, heq] using h
  have hprev_mem : prev ∈ G.neighborFinset curr :=
    (SimpleGraph.mem_neighborFinset G curr prev).2 hadj_pc.symm
  have hcard_nb : ((G.neighborFinset curr).erase prev).card ≤ d := by
    rw [Finset.card_erase_of_mem hprev_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg curr
    omega
  refine le_trans ?_ hcard_nb
  refine Finset.card_le_card_of_injOn (fun v => v.getLastD x) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    obtain ⟨hv_pf, hv_len, hv_pre⟩ := hv
    obtain ⟨s, rfl⟩ := hv_pre
    have hs_len : s.length = 1 := by simp at hv_len; omega
    cases s with
    | nil => simp at hs_len
    | cons y rest =>
      have hrest : rest = [] := by simpa using hs_len
      subst hrest
      have hlast : (w ++ [y]).getLastD x = y := by simp
      dsimp only
      rw [hlast, Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      obtain ⟨_, hv_nodup, hv_chain⟩ := Walks.mem_pfrom.1 hv_pf
      have hy_not_w : y ∉ w := by
        rw [List.nodup_append] at hv_nodup
        intro hyw
        exact hv_nodup.2.2 y hyw y (by simp) rfl
      have hne : y ≠ prev := fun h => hy_not_w (h ▸ List.getElem_mem (by omega))
      have hadj_cy : G.Adj curr y := by
        have hlen_app : (w ++ [y]).length = w.length + 1 := by simp
        have h := List.isChain_iff_getElem.1 hv_chain (w.length - 1) (by omega)
        have h1 : (w ++ [y])[w.length - 1]'(by omega) = curr := by
          rw [List.getElem_append_left (by omega)]
        have h2 : (w ++ [y])[w.length - 1 + 1]'(by omega) = y := by
          have heq : w.length - 1 + 1 = w.length := by omega
          simp [heq]
        rwa [h1, h2] at h
      exact ⟨hne, hadj_cy⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
    obtain ⟨s₁, rfl⟩ := hv₁.2.2
    obtain ⟨s₂, rfl⟩ := hv₂.2.2
    have hs₁ : s₁.length = 1 := by have := hv₁.2.1; simp at this; omega
    have hs₂ : s₂.length = 1 := by have := hv₂.2.1; simp at this; omega
    cases s₁ with
    | nil => simp at hs₁
    | cons y₁ r₁ =>
      cases s₂ with
      | nil => simp at hs₂
      | cons y₂ r₂ =>
        have hr₁ : r₁ = [] := by simpa using hs₁
        have hr₂ : r₂ = [] := by simpa using hs₂
        subst hr₁; subst hr₂
        have : y₁ = y₂ := by simpa using heq
        rw [this]

private lemma card_pfrom_prefix_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (x : V) :
    ∀ (m : ℕ) (w : List V), w ∈ Walks.pfrom G x → 2 ≤ w.length →
      ((Walks.pfrom G x).filter (fun u' => u'.length = w.length + m ∧ w <+: u')).card ≤
        d ^ m := by
  intro m
  induction m with
  | zero =>
    intro w hw _
    have hsub : (Walks.pfrom G x).filter (fun u' => u'.length = w.length + 0 ∧ w <+: u') ⊆ {w} := by
      intro u' hu'
      rw [Finset.mem_filter] at hu'
      rw [Finset.mem_singleton]
      obtain ⟨s, rfl⟩ := hu'.2.2
      have hs : s = [] := by have := hu'.2.1; simp at this; exact this
      simp [hs]
    calc _ ≤ ({w} : Finset (List V)).card := Finset.card_le_card hsub
      _ = d ^ 0 := by simp
  | succ m ih =>
    intro w hw hlen
    set S1 := (Walks.pfrom G x).filter (fun v => v.length = w.length + 1 ∧ w <+: v)
    have hsub : (Walks.pfrom G x).filter (fun u' => u'.length = w.length + (m + 1) ∧ w <+: u') ⊆
        S1.biUnion (fun v =>
          (Walks.pfrom G x).filter (fun u' => u'.length = v.length + m ∧ v <+: u')) := by
      intro u' hu'
      rw [Finset.mem_filter] at hu'
      obtain ⟨hu'_pf, hu'_len, hu'_pre⟩ := hu'
      let v : List V := u'.take (w.length + 1)
      have hv_len : v.length = w.length + 1 := by simp [v, hu'_len]
      have hv_pf : v ∈ Walks.pfrom G x := by
        obtain ⟨hhead, hnodup, hchain⟩ := Walks.mem_pfrom.1 hu'_pf
        refine Walks.mem_pfrom.2 ⟨?_, hnodup.sublist (List.take_sublist _ _), hchain.take _⟩
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
        simpa [v] using hhead
      have hv_pre : w <+: v := by
        obtain ⟨s, rfl⟩ := hu'_pre
        refine ⟨s.take 1, ?_⟩
        simp [v, List.take_append]
      have hv_mem : v ∈ S1 := Finset.mem_filter.2 ⟨hv_pf, hv_len, hv_pre⟩
      refine Finset.mem_biUnion.2 ⟨v, hv_mem, Finset.mem_filter.2 ⟨hu'_pf, ?_, List.take_prefix _ _⟩⟩
      omega
    calc ((Walks.pfrom G x).filter (fun u' => u'.length = w.length + (m + 1) ∧ w <+: u')).card
        ≤ (S1.biUnion (fun v =>
            (Walks.pfrom G x).filter (fun u' => u'.length = v.length + m ∧ v <+: u'))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S1,
            ((Walks.pfrom G x).filter (fun u' => u'.length = v.length + m ∧ v <+: u')).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S1, d ^ m := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv' := Finset.mem_filter.1 hv
          exact ih v hv'.1 (by omega)
      _ = S1.card * d ^ m := by simp
      _ ≤ d * d ^ m := Nat.mul_le_mul_right _ (card_pfrom_prefix_one_le G hdeg x w hw hlen)
      _ = d ^ (m + 1) := by rw [pow_succ']

private lemma card_extSet_filter_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} {t l i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ l) {u w : List V}
    (hu : u ∈ rtPre G a₀ x t) (hw : w ∈ extSet G a₀ x u i) :
    ((extSet G a₀ x u l).filter (fun u' => w <+: u')).card ≤ d ^ (l - i) := by
  obtain ⟨hw_pf, hw_len, _, _⟩ := extSet_mem_props G hu hw
  have hsub : (extSet G a₀ x u l).filter (fun u' => w <+: u') ⊆
      (Walks.pfrom G x).filter (fun u' => u'.length = w.length + (l - i) ∧ w <+: u') := by
    intro u' hu'
    rw [Finset.mem_filter] at hu' ⊢
    obtain ⟨hu'_pf, hu'_len, _, _⟩ := extSet_mem_props G hu hu'.1
    exact ⟨hu'_pf, by omega, hu'.2⟩
  exact (Finset.card_le_card hsub).trans (card_pfrom_prefix_le G hdeg x (l - i) w hw_pf (by omega))

/-! ## [J11] proof -/

/-- **[J11]** (`proof/batches.md:182-186`). -/
theorem j11_proof {d : ℕ} (hd : 2 ≤ d) : J11Stmt d := by
  intro b hb lamLo Cb c0 K hlo V _ _ G _ hdeg lam O W a₀ x hRow R hR θ hθ k hk u hu hlive σ hσ
  set t := (batAt R θ k).start
  set l := (batAt R θ k).len
  set β : ℝ := lamc d / (1 + lamc d)
  have hlc : 0 < lamc d := lamc_pos hd
  have hβ_pos : 0 < β := div_pos hlc (by linarith)
  have hd_pos : (0 : ℝ) < d := by positivity
  -- Part 1: pointwise bound on `|dW|`
  have hpart1 : ∀ i ∈ Icc 1 l, ∀ w ∈ extSet G a₀ x u i,
      |dW G d lam R θ a₀ x u w k σ| ≤ β⁻¹ * β ^ (l - i) *
        ∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
          |cEnd G d lam R θ a₀ x u u' k σ| := by
    intro i hi w hw
    have hil : i ≤ l := (Finset.mem_Icc.1 hi).2
    obtain ⟨_, hw_len, _, _⟩ := extSet_mem_props G hu hw
    have hidx : w.length - 1 - t = i := by omega
    unfold dW
    calc |∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
            cEnd G d lam R θ a₀ x u u' k σ *
              zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' t l (w.length - 1 - t) σ|
        ≤ ∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
            |cEnd G d lam R θ a₀ x u u' k σ *
              zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' t l (w.length - 1 - t) σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
            |cEnd G d lam R θ a₀ x u u' k σ| * (β⁻¹ * β ^ (l - i)) := by
          refine Finset.sum_le_sum fun u' hu' => ?_
          rw [abs_mul, hidx]
          exact mul_le_mul_of_nonneg_left
            (abs_zCoef_le G hd hlo hRow hθ hk hu (Finset.mem_filter.1 hu').1 hil σ)
            (abs_nonneg _)
      _ = β⁻¹ * β ^ (l - i) *
            ∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
              |cEnd G d lam R θ a₀ x u u' k σ| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u' _ => mul_comm _ _
  -- Part 2: `ℓ^b` bound by Hölder and prefix disjointness
  have hpart2 : ∀ i ∈ Icc 1 l,
      ∑ w ∈ extSet G a₀ x u i, |dW G d lam R θ a₀ x u w k σ| ^ b ≤
        β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) * (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
          ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| ^ b := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hil : i ≤ l := (Finset.mem_Icc.1 hi).2
    set S : List V → Finset (List V) := fun w => (extSet G a₀ x u l).filter (fun u' => w <+: u')
    have hpow_coef : (β⁻¹ * β ^ (l - i)) ^ b = β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) := by
      rw [Real.mul_rpow (inv_nonneg.2 hβ_pos.le) (pow_nonneg hβ_pos.le _),
        Real.inv_rpow hβ_pos.le, ← Real.rpow_neg hβ_pos.le,
        ← Real.rpow_natCast β (l - i), ← Real.rpow_mul hβ_pos.le, mul_comm ((l - i : ℕ) : ℝ) b]
    have hterm : ∀ w ∈ extSet G a₀ x u i,
        |dW G d lam R θ a₀ x u w k σ| ^ b ≤
          β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) * (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
            ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b := by
      intro w hw
      have h1 := hpart1 i hi w hw
      have h2 : |dW G d lam R θ a₀ x u w k σ| ^ b ≤
          ((β⁻¹ * β ^ (l - i)) * ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ|) ^ b :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      have hsum_nn : 0 ≤ ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| :=
        Finset.sum_nonneg fun u' _ => abs_nonneg _
      rw [Real.mul_rpow (mul_nonneg (inv_nonneg.2 hβ_pos.le) (pow_nonneg hβ_pos.le _)) hsum_nn,
        hpow_coef] at h2
      have hholder : (∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ|) ^ b ≤
          ((S w).card : ℝ) ^ (b - 1) * ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S w) hb (fun u' _ => abs_nonneg _)
      have hcard_le : ((S w).card : ℝ) ≤ (d : ℝ) ^ (l - i) := by
        exact_mod_cast card_extSet_filter_le G hdeg hi1 hil hu hw
      have hcard_rpow : ((S w).card : ℝ) ^ (b - 1) ≤ (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) := by
        calc ((S w).card : ℝ) ^ (b - 1)
            ≤ ((d : ℝ) ^ (l - i)) ^ (b - 1) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by linarith)
          _ = ((d : ℝ) ^ ((l - i : ℕ) : ℝ)) ^ (b - 1) := by rw [Real.rpow_natCast]
          _ = (d : ℝ) ^ (((l - i : ℕ) : ℝ) * (b - 1)) := by rw [← Real.rpow_mul hd_pos.le]
          _ = (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) := by rw [mul_comm]
      have hrb_nn : 0 ≤ ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b :=
        Finset.sum_nonneg fun u' _ => Real.rpow_nonneg (abs_nonneg _) b
      have hcoef_nn : 0 ≤ β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (Real.rpow_nonneg hβ_pos.le _)
      calc |dW G d lam R θ a₀ x u w k σ| ^ b
          ≤ β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) *
              (((S w).card : ℝ) ^ (b - 1) * ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b) :=
            h2.trans (mul_le_mul_of_nonneg_left hholder hcoef_nn)
        _ ≤ β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) *
              ((d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
                ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_rpow hrb_nn) hcoef_nn
        _ = _ := by ring
    have hdisj : Set.PairwiseDisjoint (extSet G a₀ x u i : Set (List V)) S := by
      intro w₁ hw₁ w₂ hw₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u' hu'₁ hu'₂
      have hpre₁ := (Finset.mem_filter.1 hu'₁).2
      have hpre₂ := (Finset.mem_filter.1 hu'₂).2
      have hl₁ := (extSet_mem_props G hu hw₁).2.1
      have hl₂ := (extSet_mem_props G hu hw₂).2.1
      have heq : w₁ = w₂ := by
        obtain ⟨s₁, hs₁⟩ := hpre₁
        obtain ⟨s₂, hs₂⟩ := hpre₂
        have ht₁ : u'.take w₁.length = w₁ := by rw [← hs₁]; simp
        have ht₂ : u'.take w₂.length = w₂ := by rw [← hs₂]; simp
        rw [← ht₁, ← ht₂, hl₁, hl₂]
      exact hne heq
    have hsub : (extSet G a₀ x u i).biUnion S ⊆ extSet G a₀ x u l := by
      intro u' hu'
      obtain ⟨w, _, hu'w⟩ := Finset.mem_biUnion.1 hu'
      exact (Finset.mem_filter.1 hu'w).1
    have hsum_le : ∑ w ∈ extSet G a₀ x u i, ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b ≤
        ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| ^ b := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u' _ _ =>
        Real.rpow_nonneg (abs_nonneg _) b
    have hC_nn : 0 ≤ β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) *
        (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) := by
      positivity
    calc ∑ w ∈ extSet G a₀ x u i, |dW G d lam R θ a₀ x u w k σ| ^ b
        ≤ ∑ w ∈ extSet G a₀ x u i,
            β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) * (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
              ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b :=
          Finset.sum_le_sum hterm
      _ = β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) * (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
            ∑ w ∈ extSet G a₀ x u i, ∑ u' ∈ S w, |cEnd G d lam R θ a₀ x u u' k σ| ^ b := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hC_nn
  -- Part 3: root bound
  have hpart3 : |dRoot G d lam R θ a₀ x u k σ| ≤ β⁻¹ * β ^ l *
      ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := by
    unfold dRoot
    calc |∑ u' ∈ extSet G a₀ x u l,
            cEnd G d lam R θ a₀ x u u' k σ *
              zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' t l 0 σ|
        ≤ ∑ u' ∈ extSet G a₀ x u l,
            |cEnd G d lam R θ a₀ x u u' k σ *
              zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' t l 0 σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| * (β⁻¹ * β ^ l) := by
          refine Finset.sum_le_sum fun u' hu' => ?_
          rw [abs_mul]
          have hz := abs_zCoef_le G hd hlo hRow hθ hk hu hu' (Nat.zero_le l) σ
          simp only [Nat.sub_zero] at hz
          exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = β⁻¹ * β ^ l * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u' _ => mul_comm _ _
  exact ⟨hpart1, hpart2, hpart3⟩

end CritFPTAS.SCBatches.N
