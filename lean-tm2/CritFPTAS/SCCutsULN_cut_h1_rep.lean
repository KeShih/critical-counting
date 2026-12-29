import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCHeatFinal
import CritFPTAS.snprobFinal

/-!
# CUTS-UL node `cut_h1_rep`: interior `(H1)` representation of `Y_i - M_i` on a cut

Proves `CutH1RepStmt d` (`proof/cuts.md:128-132`) via `SCCutsPre.cut_markov` and `SCHeat.heat_H1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Positive `hcMu` mass implies independence and positive activities on occupied sites. -/
private lemma hcMu_pos_facts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    IsIndep G (SCProb.occSet σ) ∧ ∀ v, σ v = true → 0 < lam v := by
  have hwt_nn : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    refine lt_of_lt_of_le one_pos ?_
    rw [← h0]
    exact Finset.single_le_sum (fun τ _ => hwt_nn τ) (Finset.mem_univ _)
  have hwt_pos : 0 < SCProb.hcWeight G lam σ := by
    unfold SCProb.hcMu at hσ
    exact (div_pos_iff_of_pos_right hZpos).1 hσ
  have hind : IsIndep G (SCProb.occSet σ) := by
    by_contra hnot
    unfold SCProb.hcWeight at hwt_pos
    rw [if_neg hnot] at hwt_pos
    exact lt_irrefl 0 hwt_pos
  refine ⟨hind, fun v hv => ?_⟩
  rcases (hlam v).eq_or_lt with h0 | hpos
  · exfalso
    have hv_mem : v ∈ SCProb.occSet σ := mem_filter.2 ⟨mem_univ _, hv⟩
    unfold SCProb.hcWeight at hwt_pos
    rw [if_pos hind, Finset.prod_eq_zero hv_mem h0.symm] at hwt_pos
    exact lt_irrefl 0 hwt_pos
  · exact hpos

/-- For any nonnegative activities and adjacent `a ~ x`, `sRow (hcMu G lam) a x ∈ [0, 1]`. -/
private lemma sRow_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a x ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a x ≤ 1 := by
  obtain ⟨hμ, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    refine lt_of_lt_of_le one_pos ?_
    rw [← h0]
    refine Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ _)
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hfalse_pos : 0 < SCProb.hcMu G lam (fun _ => false) := by
    unfold SCProb.hcMu
    have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    rw [h0]; exact div_pos one_pos hZpos
  have h1sub : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) =
      ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) := by
    unfold SCCutsPre.Ex
    calc 1 - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ
        = ∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ := by rw [hμ1]
      _ = ∑ σ, (SCProb.hcMu G lam σ - SCProb.hcMu G lam σ * SCCutsPre.occB a σ) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ σ, SCProb.hcMu G lam σ * (1 - SCCutsPre.occB a σ) :=
          Finset.sum_congr rfl fun σ _ => by ring
  have hden_pos : 0 < 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) := by
    rw [h1sub]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => ?_)
      (Finset.mem_univ (fun _ : V => false)))
    · simpa [SCCutsPre.occB] using hfalse_pos
    · unfold SCCutsPre.occB
      split_ifs <;> linarith [hμ σ]
  have hnum_nn : 0 ≤ SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun σ _ =>
      mul_nonneg (hμ σ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
  have hle : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) ≤
      1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) := by
    rw [h1sub]
    unfold SCCutsPre.Ex
    refine Finset.sum_le_sum fun σ _ => ?_
    rcases (hμ σ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hind := (hcMu_pos_facts hlam hpos).1
      have hnb : ¬ (σ a = true ∧ σ x = true) := by
        rintro ⟨ha, hx⟩
        exact hind a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have hox : SCCutsPre.occB x σ ≤ 1 - SCCutsPre.occB a σ := by
        unfold SCCutsPre.occB
        by_cases ha : σ a = true <;> by_cases hx : σ x = true <;> simp_all
      exact mul_le_mul_of_nonneg_left hox (hμ σ)
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 hle⟩

/-- The last vertex of `route d T u` is `T.lab u`. -/
private lemma route_getLastD {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (T : SCCutsPre.Cut V d) (u : List (Fin (d + 1))) (x : V) :
    (SCCutsPre.route d T u).getLastD x = T.lab u := by
  induction u using List.reverseRecOn with
  | nil => rw [SCCutsPre.route_nil]; rfl
  | append_singleton u' i _ => rw [SCCutsPre.route_concat]; simp

/-- `route d T` is injective on interior words `T.S`. -/
private lemma route_injOn_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x pre T) :
    Set.InjOn (SCCutsPre.route d T) (T.S : Set (List (Fin (d + 1)))) := by
  intro u hu v hv heq
  have h1 := congrArg (fun l => l.getLastD x) heq
  rw [route_getLastD, route_getLastD] at h1
  exact hcut.inj hu hv h1

/-- Every interior word of a cut with `DepthLe d pre T m` satisfies `u.length + 1 ≤ m`. -/
private lemma length_add_one_le_of_depthLe {V : Type*} {d : ℕ} (hd : 2 ≤ d)
    {pre : Option V} {T : SCCutsPre.Cut V d} {m : ℕ} (hdep : SCCutsPre.DepthLe d pre T m)
    {u : List (Fin (d + 1))} (hu : u ∈ T.S) : u.length + 1 ≤ m := by
  let E := T.S.filter (fun v => u <+: v)
  have hE : E.Nonempty := ⟨u, mem_filter.2 ⟨hu, List.prefix_refl u⟩⟩
  obtain ⟨v, hvE, hvmax⟩ := Finset.exists_max_image E List.length hE
  obtain ⟨hvS, huv⟩ := mem_filter.1 hvE
  have huv_len : u.length ≤ v.length := huv.length_le
  by_cases hP : ∃ i : Fin (d + 1), v ++ [i] ∈ T.P
  · obtain ⟨i, hiP⟩ := hP
    have hle := hdep.1 (v ++ [i]) hiP
    simp at hle
    omega
  · push Not at hP
    have hkid : SCCutsPre.kidCount d T v = 0 := by
      unfold SCCutsPre.kidCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hmem
      rcases Finset.mem_union.1 hmem with hiS | hiP
      · have hviE : v ++ [i] ∈ E := mem_filter.2 ⟨hiS, huv.trans (List.prefix_append v [i])⟩
        have hle := hvmax (v ++ [i]) hviE
        simp at hle
      · exact hP i hiP
    have hmiss : 0 < SCCutsPre.missing d pre T v := by
      unfold SCCutsPre.missing SCCutsPre.slotCount
      rw [hkid]
      split_ifs <;> omega
    have hle := hdep.2 v hvS hmiss
    omega

/-- The occupied interior words `jOf T σ` form an independent subset of `pinS T.S T.P T.lab σ`. -/
private lemma jOf_mem_indepSets_pinS {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x pre T)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    SCCutsPre.N.cut_markov_aux.jOf T σ ∈
      indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS T.S T.P T.lab σ) := by
  have hindG := (hcMu_pos_facts hlam hσ).1
  rw [SCAn.Poisson.mem_indepSets_iff]
  refine ⟨?_, ?_⟩
  · intro γ hγ
    obtain ⟨hγS, hγt⟩ := mem_filter.1 hγ
    refine mem_filter.2 ⟨hγS, fun γ' hγ' hpar => ?_⟩
    by_contra hne_false
    have hγ't : σ (T.lab γ') = true := by simpa using hne_false
    have hne : γ' ≠ [] := fun h => SCCutsPre.N.cut_markov_aux.nil_not_mem_P hcut (h ▸ hγ')
    have hadj := hcut.adj γ' (mem_union_right _ hγ') hne
    rw [hpar] at hadj
    exact hindG (T.lab γ) (by simp [SCProb.occSet, hγt])
      (T.lab γ') (by simp [SCProb.occSet, hγ't]) hadj
  · have hJsub : SCCutsPre.N.cut_markov_aux.jOf T σ ⊆ T.S := filter_subset _ _
    rw [← SCCutsPre.N.cut_markov_aux.isIndep_image_iff hcut hJsub]
    intro u hu v hv hadj
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hu
    obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hv
    exact hindG (T.lab γ) (by simp [SCProb.occSet, (mem_filter.1 hγ).2])
      (T.lab γ') (by simp [SCProb.occSet, (mem_filter.1 hγ').2]) hadj

/-- On free interior sites `u ∈ pinS`, the tree heat-bath residual agrees with `SCProb.hbRes`. -/
private lemma hD_eq_hbRes {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x pre T)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (hpre_vac : ∀ b, pre = some b → lam b = 0)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {u : List (Fin (d + 1))} (hu : u ∈ SCHeat.pinS T.S T.P T.lab σ) :
    SCHeat.hD (fun γ => lam (T.lab γ)) u (SCCutsPre.N.cut_markov_aux.jOf T σ) =
      SCProb.hbRes (SCProb.hcMu G lam) (T.lab u) σ := by
  rw [SCProb.hbRes_hcMu G lam hlam σ hσ (T.lab u)]
  unfold SCHeat.hD SCAn.Poisson.hcD
  obtain ⟨huS, hpin⟩ := mem_filter.1 hu
  have h1 : (u ∈ SCCutsPre.N.cut_markov_aux.jOf T σ) ↔ σ (T.lab u) = true := by
    simp [SCCutsPre.N.cut_markov_aux.jOf, huS]
  have h2 : (∀ w ∈ SCCutsPre.N.cut_markov_aux.jOf T σ, ¬ (SCHeat.treeG (Fin (d + 1))).Adj u w) ↔
      (∀ y ∈ SCProb.occSet σ, ¬ G.Adj (T.lab u) y) := by
    constructor
    · intro h y hy hadj
      have hyt : σ y = true := (mem_filter.1 hy).2
      rcases hcut.complete u huS y hadj with ⟨hne, rfl⟩ | ⟨rfl, hpre⟩ | ⟨i, hi, rfl⟩
      · have hpar : u.dropLast ∈ T.S := hcut.par_mem u (mem_union_left _ huS) hne
        have hmem : u.dropLast ∈ SCCutsPre.N.cut_markov_aux.jOf T σ :=
          mem_filter.2 ⟨hpar, hyt⟩
        exact h u.dropLast hmem ((SCCutsPre.N.cut_markov_aux.adj_iff_tree hcut huS hpar).1 hadj)
      · have hpos := (hcMu_pos_facts hlam hσ).2 y hyt
        linarith [hpre_vac y hpre]
      · rcases mem_union.1 hi with hiS | hiP
        · have hmem : u ++ [i] ∈ SCCutsPre.N.cut_markov_aux.jOf T σ :=
            mem_filter.2 ⟨hiS, hyt⟩
          exact h (u ++ [i]) hmem (Or.inl ⟨i, rfl⟩)
        · have hfalse := hpin (u ++ [i]) hiP List.dropLast_concat
          rw [hfalse] at hyt
          exact Bool.false_ne_true hyt
    · intro h w hw hadj
      obtain ⟨hwS, hwt⟩ := mem_filter.1 hw
      exact h (T.lab w) (mem_filter.2 ⟨mem_univ _, hwt⟩)
        ((SCCutsPre.N.cut_markov_aux.adj_iff_tree hcut huS hwS).2 hadj)
  simp only [h1, h2]

/-- Represent `Yrow` and `Mrow` via an interior `rowObs` with `|a0| + Σ |w| ≤ 2`. -/
private lemma exists_rowObs_of_pre {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d Ccut n : ℕ} (hd : 2 ≤ d)
    {lam W : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a x : V} {pre : Option V} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hax : G.Adj a x) (hcut : SCCutsPre.IsCut G d x pre T)
    (hmass : SCCutsPre.leafMass d pre T ≤ (Ccut : ℝ) * Vi)
    (hpre : pre = none ∨ pre = some a) (hn_eq : n = SCTransport.rIdx d Vi)
    (hVi_pos : 0 < Vi) (hVi_le : Vi ≤ SCCutsPre.Vc G d W x)
    (hn_cut : Ccut + 4 ≤ n) (hpre_vac : ∀ b', pre = some b' → lam b' = 0) :
    ∃ (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ),
      |a0| + ∑ k, |w k| ≤ 2 ∧
      (∀ k, w k ≠ 0 → [k] ∈ T.S) ∧
      (∀ τ, 0 < SCProb.hcMu G lam τ →
        SCCutsPre.Yrow (SCProb.hcMu G lam) a x τ = SCCutsPre.rowObs T c0 a0 w τ) ∧
      (∀ σ, SCCutsPre.Mrow (SCProb.hcMu G lam) a x T σ =
        SCCutsPre.Mcut (SCProb.hcMu G lam) T (SCCutsPre.rowObs T c0 a0 w) σ) := by
  set μ := SCProb.hcMu G lam
  set s := SCCutsPre.sRow μ a x
  obtain ⟨hs0, hs1⟩ := sRow_mem_Icc G hlam hax
  rcases hpre with rfl | rfl
  · -- Full cut (`pre = none`): `leafMass < d^{-2}` forces `[k0] ∈ T.S`.
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hd0 : (0 : ℝ) < d := by linarith
    have hVi_le1 : Vi ≤ 1 := hVi_le.trans (min_le_left _ _)
    have hVup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := by
      rw [hn_eq]; exact SCCutsPre.N.rIdx_upper hd hVi_pos hVi_le1
    have hCd : (Ccut : ℝ) * (d : ℝ) < (d : ℝ) ^ (Ccut + 2) := by
      have hnat : Ccut < d ^ (Ccut + 1) := by
        have h1 : Ccut + 1 < 2 ^ (Ccut + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (Ccut + 1) ≤ d ^ (Ccut + 1) := Nat.pow_le_pow_left hd (Ccut + 1)
        omega
      have hnatR : (Ccut : ℝ) < (d : ℝ) ^ (Ccut + 1) := by exact_mod_cast hnat
      calc (Ccut : ℝ) * (d : ℝ) < (d : ℝ) ^ (Ccut + 1) * (d : ℝ) :=
            mul_lt_mul_of_pos_right hnatR hd0
        _ = (d : ℝ) ^ (Ccut + 2) := by rw [← pow_succ]
    have hle_pow : (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n ≤ ((d : ℝ)⁻¹) ^ (2 * 1) := by
      calc (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n
          = (d : ℝ) ^ (Ccut + 2) * (((d : ℝ)⁻¹) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ (n - (Ccut + 2))) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : Ccut + 2 ≤ n)]
        _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ (n - (Ccut + 2)) := by
              rw [← mul_assoc, ← mul_pow]
        _ = ((d : ℝ)⁻¹) ^ (n - (Ccut + 2)) := by rw [mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
        _ ≤ ((d : ℝ)⁻¹) ^ (2 * 1) :=
              pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) (inv_le_one_of_one_le₀ hd1.le) (by omega)
    have hmass_lt : SCCutsPre.leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * 1) :=
      calc SCCutsPre.leafMass d none T ≤ (Ccut : ℝ) * Vi := hmass
        _ ≤ (Ccut : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
            mul_le_mul_of_nonneg_left hVup (Nat.cast_nonneg Ccut)
        _ = ((Ccut : ℝ) * (d : ℝ)) * ((d : ℝ)⁻¹) ^ n := by ring
        _ < (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n :=
            mul_lt_mul_of_pos_right hCd (by positivity)
        _ ≤ ((d : ℝ)⁻¹) ^ (2 * 1) := hle_pow
    have hxa : G.Adj (T.lab []) a := by rw [hcut.root_lab]; exact hax.symm
    obtain ⟨k0, hk0, hlab0⟩ : ∃ k0 : Fin (d + 1), [k0] ∈ T.S ∪ T.P ∧ T.lab [k0] = a := by
      rcases hcut.complete [] hcut.root_mem a hxa with ⟨h, _⟩ | ⟨_, h⟩ | ⟨k0, hk0, hlab0⟩
      · exact absurd rfl h
      · simp at h
      · exact ⟨k0, hk0, hlab0⟩
    have hk0S : [k0] ∈ T.S := by
      rcases mem_union.1 hk0 with hS | hP
      · exact hS
      · exfalso
        have hgt := SCCutsPre.N.p8_aux.no_real_leaf_le hd hmass_lt [k0] hP
        simp at hgt
    refine ⟨s, -1, Pi.single k0 (-s), ?_, ?_, ?_, ?_⟩
    · have hsum : ∑ k : Fin (d + 1), |(Pi.single k0 (-s) : Fin (d + 1) → ℝ) k| = |s| := by
        rw [Finset.sum_eq_single k0]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (mem_univ k0) h
      rw [hsum, abs_neg, abs_one, abs_of_nonneg hs0]
      linarith
    · intro k hk
      by_cases hkk0 : k = k0
      · exact hkk0 ▸ hk0S
      · exfalso; simp [Pi.single_eq_of_ne hkk0] at hk
    · intro τ _
      unfold SCCutsPre.Yrow SCCutsPre.rowObs
      rw [hcut.root_lab, Finset.sum_eq_single k0]
      · simp [hlab0]; ring
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (mem_univ k0) h
    · intro σ
      have heq : SCCutsPre.Yrow μ a x = SCCutsPre.rowObs T s (-1) (Pi.single k0 (-s)) := by
        funext τ
        unfold SCCutsPre.Yrow SCCutsPre.rowObs
        rw [hcut.root_lab, Finset.sum_eq_single k0]
        · simp [hlab0]; ring
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (mem_univ k0) h
      unfold SCCutsPre.Mrow
      rw [heq]
  · -- Forward cut (`pre = some a`): `lam a = 0` forces `σ a = false` on support.
    have hlma : lam a = 0 := hpre_vac a rfl
    have hY_pt : ∀ τ, 0 < μ τ →
        SCCutsPre.Yrow μ a x τ = SCCutsPre.rowObs T s (-1) 0 τ := by
      intro τ hτ
      have haf : τ a = false := by
        by_contra h
        have hat : τ a = true := by simpa using h
        have hpos := (hcMu_pos_facts hlam hτ).2 a hat
        linarith
      unfold SCCutsPre.Yrow SCCutsPre.rowObs
      rw [hcut.root_lab]
      by_cases hx : τ x = true <;> simp [SCCutsPre.occB, haf, hx, s]
      ring
    refine ⟨s, -1, 0, ?_, ?_, hY_pt, ?_⟩
    · simp
    · intro k hk; exact absurd rfl hk
    · intro σ
      unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
      obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G lam hlam
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with h
      · rcases (hμ τ).eq_or_lt with h0 | hpos
        · change 0 = μ τ at h0; rw [← h0]; simp
        · rw [hY_pt τ hpos]
      · rfl

/-- Interior `(H1)` representation of `Y_i − M_i` on a cut (`proof/cuts.md:128-132`). -/
theorem cut_h1_rep_proof {d : ℕ} (hd : 2 ≤ d) : CutH1RepStmt d := by
  classical
  intro lamLo δ Ccut hlo hδ
  obtain ⟨ρ, hρ, hH1⟩ := SCHeat.heat_H1 hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨C_H1, hC_H1, hH1b⟩ := hH1 b hb hbρ
  refine ⟨⌈1 / δ⌉₊ + Ccut, (2 : ℝ) ^ b * C_H1, by positivity, ?_⟩
  intro V _ _ G _ hdeg lam W hlam0 hW0 a x pre n Vi T hax hcut hdep hmass hpre hn_eq
    hVi_pos hVi_le hcmp hn_ge hlam_int hpre_vac
  set μ := SCProb.hcMu G lam
  obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G lam hlam0
  obtain ⟨c0, a0, w, hw2, hwS, hYeq, hMeq⟩ :=
    exists_rowObs_of_pre hd hlam0 hax hcut hmass hpre hn_eq hVi_pos hVi_le
      ((le_max_left _ _).trans hn_ge) hpre_vac
  have hPT : SCHeat.PinTree d lamLo T.S T.P (fun γ => lam (T.lab γ)) :=
    SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hcut hlam_int
  have hw_half : |a0 / 2| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    simp only [abs_div, abs_two, ← Finset.sum_div]
    linarith
  let cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ := fun Sf =>
    if h : SCHeat.HeatTree d lamLo Sf (fun γ => lam (T.lab γ)) then
      Classical.choose (hH1b (Fin (d + 1)) Sf (fun γ => lam (T.lab γ)) h
        (a0 / 2) (fun k => w k / 2) hw_half)
    else fun _ _ => 0
  have hcTree_spec : ∀ (Sf : Finset (List (Fin (d + 1))))
      (h : SCHeat.HeatTree d lamLo Sf (fun γ => lam (T.lab γ))),
      (∀ I : SCHeat.Cfg Sf,
        SCHeat.linObs (a0 / 2) (fun k => w k / 2) I.1 -
          SCHeat.hcE Sf (fun γ => lam (T.lab γ)) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) =
          ∑ u ∈ Sf, cTree Sf u (I.1.erase u) * SCHeat.hD (fun γ => lam (T.lab γ)) u I.1) ∧
      (∀ (I : SCHeat.Cfg Sf) (k : ℕ),
        ∑ u ∈ SCHeat.level Sf k,
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * cTree Sf u (I.1.erase u)| ^ b ≤ C_H1) := by
    intro Sf h
    simp only [cTree, dif_pos h]
    exact Classical.choose_spec (hH1b (Fin (d + 1)) Sf (fun γ => lam (T.lab γ)) h
      (a0 / 2) (fun k => w k / 2) hw_half)
  let cInt : List V → (V → Bool) → ℝ := fun γ σ =>
    ∑ u ∈ (SCHeat.pinS T.S T.P T.lab σ).filter (fun u => SCCutsPre.route d T u = γ),
      2 * cTree (SCHeat.pinS T.S T.P T.lab σ) u
        ((SCCutsPre.N.cut_markov_aux.jOf T σ).erase u)
  have hcInt_route : ∀ (σ : V → Bool) {u : List (Fin (d + 1))},
      u ∈ SCHeat.pinS T.S T.P T.lab σ →
      cInt (SCCutsPre.route d T u) σ =
        2 * cTree (SCHeat.pinS T.S T.P T.lab σ) u
          ((SCCutsPre.N.cut_markov_aux.jOf T σ).erase u) := by
    intro σ u hu
    have hfil : (SCHeat.pinS T.S T.P T.lab σ).filter
        (fun v => SCCutsPre.route d T v = SCCutsPre.route d T u) = {u} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hrv⟩
        exact route_injOn_S hcut (mem_filter.1 hv).1 (mem_filter.1 hu).1 hrv
      · rintro rfl; exact ⟨hu, rfl⟩
    simp only [cInt, hfil, Finset.sum_singleton]
  have hcInt_zero : ∀ (σ : V → Bool) (γ : List V),
      γ ∉ (SCHeat.pinS T.S T.P T.lab σ).image (SCCutsPre.route d T) → cInt γ σ = 0 := by
    intro σ γ hnot
    have hfil : (SCHeat.pinS T.S T.P T.lab σ).filter
        (fun v => SCCutsPre.route d T v = γ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hv heq
      exact hnot (mem_image.2 ⟨v, hv, heq⟩)
    simp only [cInt, hfil, Finset.sum_empty]
  -- Scale bound `n + Ccut ≤ (⌈1/δ⌉₊ + Ccut) * rx` from `Comparable` and `⌈1/δ⌉₊ ≤ n`.
  have hrx_ge1 : 1 ≤ SCCutsPre.rx G d W x := by
    have hceil : 1 / δ ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast (le_max_right _ _).trans hn_ge)
    have h1 : (1 : ℝ) ≤ δ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    have h2 : (1 : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) := h1.trans hcmp
    exact_mod_cast h2
  have hn_le_rx : n ≤ ⌈1 / δ⌉₊ * SCCutsPre.rx G d W x := by
    have h1 : (n : ℝ) ≤ (1 / δ) * (SCCutsPre.rx G d W x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hcmp (inv_nonneg.2 hδ.le)
      rw [inv_mul_cancel_left₀ hδ.ne'] at this
      simpa [one_div] using this
    have h2 : (n : ℝ) ≤ (⌈1 / δ⌉₊ : ℝ) * (SCCutsPre.rx G d W x : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
    exact_mod_cast h2
  have hlen_bd : n + Ccut ≤ (⌈1 / δ⌉₊ + Ccut) * SCCutsPre.rx G d W x := by
    have hCcut_le : Ccut ≤ Ccut * SCCutsPre.rx G d W x := Nat.le_mul_of_pos_right Ccut hrx_ge1
    rw [add_mul]
    omega
  refine ⟨cInt, ?_, ?_, ?_, ?_⟩
  · -- (1) Identity `Yrow - Mrow = ∑ γ ∈ pfrom G x, cInt γ σ * hbRes μ (γ.getLastD x) σ`
    intro σ hσ
    set Sf := SCHeat.pinS T.S T.P T.lab σ with hSf_def
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ with hJ_def
    have hI : J ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf :=
      jOf_mem_indepSets_pinS hcut hlam0 hσ
    have hfib_pos : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then μ τ else 0) := by
      refine lt_of_lt_of_le hσ ?_
      have hterm := Finset.single_le_sum (f := fun τ =>
        if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then μ τ else 0)
        (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ)
      simpa using hterm
    have hM_eq : SCCutsPre.Mrow μ a x T σ =
        c0 + SCHeat.predObs T.S T.P T.lab (fun γ => lam (T.lab γ)) σ a0 w := by
      rw [hMeq σ]
      exact SCCutsPre.cut_markov hd V G lam hlam0 x pre T hcut
        (fun γ hγ => lt_of_lt_of_le hlo (hlam_int γ hγ).1) hpre_vac c0 a0 w hwS σ hfib_pos
    have hY_eq : SCCutsPre.Yrow μ a x σ = c0 + SCHeat.linObs a0 w J := by
      rw [hYeq σ hσ]
      unfold SCCutsPre.rowObs SCHeat.linObs SCCutsPre.occB SCHeat.ind
      rw [add_assoc]
      congr 1
      congr 1
      · have hnil : ([] : List (Fin (d + 1))) ∈ J ↔ σ (T.lab []) = true := by
          simp [J, SCCutsPre.N.cut_markov_aux.jOf, hcut.root_mem]
        by_cases h : σ (T.lab []) = true <;> simp [hnil, h]
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : w k = 0
        · simp [hk]
        · have hkS : [k] ∈ T.S := hwS k hk
          have hmem : [k] ∈ J ↔ σ (T.lab [k]) = true := by
            simp [J, SCCutsPre.N.cut_markov_aux.jOf, hkS]
          by_cases h : σ (T.lab [k]) = true <;> simp [hmem, h]
    have hlin_half : ∀ K : Finset (List (Fin (d + 1))),
        SCHeat.linObs (a0 / 2) (fun k => w k / 2) K = (1 / 2) * SCHeat.linObs a0 w K := by
      intro K
      unfold SCHeat.linObs
      simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
      ring
    have hhcE_half : SCHeat.hcE Sf (fun γ => lam (T.lab γ))
        (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) =
        (1 / 2) * SCHeat.hcE Sf (fun γ => lam (T.lab γ)) (SCHeat.linObs a0 w) := by
      unfold SCHeat.hcE
      simp only [hlin_half]
      have : ∑ I : SCHeat.Cfg Sf, SCHeat.wt Sf (fun γ => lam (T.lab γ)) I *
          (1 / 2 * SCHeat.linObs a0 w I.1) =
          (1 / 2) * ∑ I : SCHeat.Cfg Sf, SCHeat.wt Sf (fun γ => lam (T.lab γ)) I *
            SCHeat.linObs a0 w I.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring
      rw [this, mul_div_assoc]
    have htree_id := (hcTree_spec Sf (hPT.heat T.lab σ)).1 ⟨J, hI⟩
    have hsub : Sf.image (SCCutsPre.route d T) ⊆ Walks.pfrom G x := by
      intro γ hγ
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hγ
      exact SCCutsPre.route_mem_pfrom hcut u (mem_union_left _ (mem_filter.1 hu).1)
    have hsum_eq : ∑ γ ∈ Walks.pfrom G x, cInt γ σ * SCProb.hbRes μ (γ.getLastD x) σ =
        ∑ u ∈ Sf, (2 * cTree Sf u (J.erase u)) * SCHeat.hD (fun γ => lam (T.lab γ)) u J := by
      rw [← Finset.sum_subset hsub (fun γ _ hnot => by rw [hcInt_zero σ γ hnot, zero_mul])]
      rw [Finset.sum_image (s := Sf) (fun u hu v hv heq =>
        route_injOn_S hcut (mem_filter.1 hu).1 (mem_filter.1 hv).1 heq)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hcInt_route σ hu, route_getLastD, hD_eq_hbRes hcut hlam0 hpre_vac hσ hu]
    rw [hY_eq, hM_eq, hsum_eq]
    unfold SCHeat.predObs
    rw [← hSf_def]
    have hmul2 : ∑ u ∈ Sf, (2 * cTree Sf u (J.erase u)) *
        SCHeat.hD (fun γ => lam (T.lab γ)) u J =
        2 * ∑ u ∈ Sf, cTree Sf u (J.erase u) * SCHeat.hD (fun γ => lam (T.lab γ)) u J := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hmul2, ← htree_id, hlin_half, hhcE_half]
    ring
  · -- (2) Omission of tested spin `γ.getLastD x`
    intro γ σ _ _
    set z := γ.getLastD x
    set σ1 := Function.update σ z true
    set σ0 := Function.update σ z false
    by_cases hex : ∃ u ∈ T.S, SCCutsPre.route d T u = γ
    · obtain ⟨u, huS, hru⟩ := hex
      have hzu : z = T.lab u := by
        simp only [z, ← hru, route_getLastD]
      have hpin_eq : SCHeat.pinS T.S T.P T.lab σ1 = SCHeat.pinS T.S T.P T.lab σ0 := by
        ext v
        simp only [SCHeat.pinS, mem_filter]
        refine and_congr_right fun _ => forall₂_congr fun γ' hγ' => forall_congr' fun _ => ?_
        have hne : T.lab γ' ≠ z := by rw [hzu]; exact hcut.bdry_out γ' hγ' u huS
        simp [σ1, σ0, Function.update_of_ne hne]
      have hJ_eq : (SCCutsPre.N.cut_markov_aux.jOf T σ1).erase u =
          (SCCutsPre.N.cut_markov_aux.jOf T σ0).erase u := by
        ext v
        simp only [mem_erase, SCCutsPre.N.cut_markov_aux.jOf, mem_filter]
        refine and_congr_right fun hvu => and_congr_right fun hvS => ?_
        have hne : T.lab v ≠ z := by
          rw [hzu]
          intro heq
          exact hvu (hcut.inj hvS huS heq)
        simp [σ1, σ0, Function.update_of_ne hne]
      simp only [cInt, hpin_eq]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_eq : v = u :=
        route_injOn_S hcut (mem_filter.1 (mem_filter.1 hv).1).1 huS ((mem_filter.1 hv).2.trans hru.symm)
      rw [hv_eq, hJ_eq]
    · have h0 : ∀ τ : V → Bool, cInt γ τ = 0 := fun τ =>
        hcInt_zero τ γ (fun h => by
          obtain ⟨u, hu, hru⟩ := mem_image.1 h
          exact hex ⟨u, (mem_filter.1 hu).1, hru⟩)
      rw [h0 σ1, h0 σ0]
  · -- (3) Vanishing on `bdry d T`
    intro γ σ hne hbdry
    have hmem : γ ∈ (SCHeat.pinS T.S T.P T.lab σ).image (SCCutsPre.route d T) := by
      by_contra hnot
      exact hne (hcInt_zero σ γ hnot)
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hmem
    rw [route_getLastD] at hbdry
    obtain ⟨γ', hγ', hlab'⟩ := mem_image.1 hbdry
    exact hcut.bdry_out γ' hγ' u (mem_filter.1 hu).1 hlab'
  · -- (4) `P12Form`
    intro σ hσ _
    set Sf := SCHeat.pinS T.S T.P T.lab σ with hSf_def
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ with hJ_def
    have hI : J ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf :=
      jOf_mem_indepSets_pinS hcut hlam0 hσ
    constructor
    · intro γ hne
      have hmem : γ ∈ Sf.image (SCCutsPre.route d T) := by
        by_contra hnot
        exact hne (hcInt_zero σ γ hnot)
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hmem
      have huS : u ∈ T.S := (mem_filter.1 hu).1
      refine ⟨SCCutsPre.route_mem_pfrom hcut u (mem_union_left _ huS), ?_⟩
      rw [SCCutsPre.length_route]
      have hu_len := length_add_one_le_of_depthLe hd hdep huS
      dsimp only
      omega
    · intro k
      have hb0 : 0 < b := by linarith
      have hsub : (SCHeat.level Sf k).image (SCCutsPre.route d T) ⊆
          (Walks.pfrom G x).filter (fun γ => γ.length = k + 1) := by
        intro γ hγ
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hγ
        obtain ⟨huSf, hulen⟩ := mem_filter.1 hu
        refine mem_filter.2 ⟨SCCutsPre.route_mem_pfrom hcut u
          (mem_union_left _ (mem_filter.1 huSf).1), ?_⟩
        rw [SCCutsPre.length_route, hulen]
      have hsum_eq :
          ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * cInt γ σ| ^ b =
          (2 : ℝ) ^ b * ∑ u ∈ SCHeat.level Sf k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * cTree Sf u (J.erase u)| ^ b := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (s := SCHeat.level Sf k) (fun u hu v hv heq =>
            route_injOn_S hcut (mem_filter.1 (mem_filter.1 hu).1).1
              (mem_filter.1 (mem_filter.1 hv).1).1 heq)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hcInt_route σ (mem_filter.1 hu).1]
          have h1 : |(d : ℝ) ^ k * (2 * cTree Sf u (J.erase u))| =
              2 * |(d : ℝ) ^ k * cTree Sf u (J.erase u)| := by
            rw [show (d : ℝ) ^ k * (2 * cTree Sf u (J.erase u)) =
              2 * ((d : ℝ) ^ k * cTree Sf u (J.erase u)) by ring, abs_mul, abs_two]
          rw [h1, Real.mul_rpow (by norm_num) (abs_nonneg _)]
          ring
        · intro γ hγ hnot
          have hc0 : cInt γ σ = 0 := by
            by_contra hne
            have hmem : γ ∈ Sf.image (SCCutsPre.route d T) := by
              by_contra hn
              exact hne (hcInt_zero σ γ hn)
            obtain ⟨u, hu, rfl⟩ := mem_image.1 hmem
            have hlen := (mem_filter.1 hγ).2
            rw [SCCutsPre.length_route] at hlen
            exact hnot (mem_image.2 ⟨u, mem_filter.2 ⟨hu, by omega⟩, rfl⟩)
          rw [hc0, mul_zero, abs_zero, Real.zero_rpow hb0.ne', mul_zero]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left ((hcTree_spec Sf (hPT.heat T.lab σ)).2 ⟨J, hI⟩ k)
        (by positivity)

end CritFPTAS.SCCutsUL.N
