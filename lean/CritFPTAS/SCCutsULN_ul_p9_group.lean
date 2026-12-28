import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.snprobFinal

/-!
# CUTS-UL node `ul_p9_group` (proved leaf node)

Proves `ULP9GroupStmt d` (`proof/cuts.md:138`): constructs a `SCCutsPre.RowFam` realizing `Mrow`
as `Mcut _ _ (rowObs ...)` (using `Ccut + 4 ≤ n i` to place the neighbor slot of `a i` in
`(T i).S` when `pre i = none`, and `lam (a i) = 0` when `pre i = some (a i)`), obtains
`LeafProfile` from `SCCutsPre.p1_profile`, and applies `(SCCutsPre.p9 hd).1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- `0 ≤ s_{ax} ≤ 1` for adjacent vertices under any nonnegative-activity hard-core law (`proof/cuts.md:9`). -/
private lemma sRow_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a x ∧
      SCCutsPre.sRow (SCProb.hcMu G lam) a x ≤ 1 := by
  set μ := SCProb.hcMu G lam
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  have hocc0 : ∀ (z : V) τ, 0 ≤ SCCutsPre.occB z τ := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) τ, SCCutsPre.occB z τ ≤ 1 := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h0' : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    refine lt_of_lt_of_le one_pos ?_
    rw [← h0']
    refine Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ _)
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun y _ => hlam y
    · exact le_rfl
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ0 τ).lt_or_eq with hp | h0
    · have hw_pos : 0 < SCProb.hcWeight G lam τ :=
        (div_pos_iff_of_pos_right hZpos).1 hp
      have hI : IsIndep G (SCProb.occSet τ) := by
        unfold SCProb.hcWeight at hw_pos
        by_contra hni
        rw [if_neg hni] at hw_pos
        exact lt_irrefl 0 hw_pos
      have hnb : ¬ (τ a = true ∧ τ x = true) := by
        rintro ⟨ha, hx⟩
        exact hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have hox : SCCutsPre.occB x τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ0 τ]
    · have hμz : μ τ = 0 := h0.symm
      rw [hμz]; simp; exact hμ0 τ
  have hτ0 : 0 < μ (fun _ => false) := by
    change 0 < SCProb.hcWeight G lam (fun _ => false) / ∑ τ, SCProb.hcWeight G lam τ
    have h0' : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    rw [h0']
    exact div_pos one_pos hZpos
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    refine Finset.sum_lt_sum (fun τ _ => by nlinarith [hμ0 τ, hocc1 a τ])
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    simpa [SCCutsPre.occB] using hτ0
  have hden : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by linarith
  have hnum : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc0 x τ)
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

/-- On a full cut with `Ccut + 4 ≤ rIdx d Vi`, every neighbor of the root lies in `T.S` (`proof/cuts.md:138`). -/
private lemma exists_adj_slot_mem_S {d Ccut : ℕ} (hd : 2 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a x : V} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hadj : G.Adj a x) (hcut : SCCutsPre.IsCut G d x none T)
    (hmass : SCCutsPre.leafMass d none T ≤ (Ccut : ℝ) * Vi)
    (hVi0 : 0 < Vi) (hVi1 : Vi ≤ 1) (hn : Ccut + 4 ≤ SCTransport.rIdx d Vi) :
    ∃ k₀ : Fin (d + 1), [k₀] ∈ T.S ∧ T.lab [k₀] = a := by
  have hadj' : G.Adj (T.lab []) a := by rw [hcut.root_lab]; exact hadj.symm
  rcases hcut.complete [] hcut.root_mem a hadj' with ⟨hne, -⟩ | ⟨-, hpre⟩ | ⟨k₀, hk₀mem, hk₀lab⟩
  · exact absurd rfl hne
  · simp at hpre
  · simp only [List.nil_append] at hk₀mem hk₀lab
    refine ⟨k₀, ?_, hk₀lab⟩
    rcases Finset.mem_union.1 hk₀mem with hS | hP
    · exact hS
    · exfalso
      set n := SCTransport.rIdx d Vi
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
      have hVup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := SCCutsPre.N.rIdx_upper hd hVi0 hVi1
      have hCd : (Ccut : ℝ) * (d : ℝ) < (d : ℝ) ^ (Ccut + 2) := by
        have hnat : Ccut < d ^ (Ccut + 1) := by
          have h1 : Ccut + 1 < 2 ^ (Ccut + 1) := Nat.lt_two_pow_self
          have h2 : 2 ^ (Ccut + 1) ≤ d ^ (Ccut + 1) := Nat.pow_le_pow_left hd (Ccut + 1)
          omega
        have hnatR : (Ccut : ℝ) < (d : ℝ) ^ (Ccut + 1) := by exact_mod_cast hnat
        calc (Ccut : ℝ) * (d : ℝ) < (d : ℝ) ^ (Ccut + 1) * (d : ℝ) :=
              mul_lt_mul_of_pos_right hnatR hd0
          _ = (d : ℝ) ^ (Ccut + 2) := by rw [← pow_succ]
      have hinvpos : 0 < ((d : ℝ)⁻¹) ^ n := by positivity
      have hle : (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n ≤ ((d : ℝ)⁻¹) ^ (2 * 1) := by
        calc (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n
            = (d : ℝ) ^ (Ccut + 2) *
                (((d : ℝ)⁻¹) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ (n - (Ccut + 2))) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega : Ccut + 2 ≤ n)]
          _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ (n - (Ccut + 2)) := by
                rw [← mul_assoc, ← mul_pow]
          _ = ((d : ℝ)⁻¹) ^ (n - (Ccut + 2)) := by rw [mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
          _ ≤ ((d : ℝ)⁻¹) ^ (2 * 1) :=
                pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) (inv_le_one_of_one_le₀ hd1.le) (by omega)
      have hlt : SCCutsPre.leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * 1) := by
        calc SCCutsPre.leafMass d none T ≤ (Ccut : ℝ) * Vi := hmass
          _ ≤ (Ccut : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
              mul_le_mul_of_nonneg_left hVup (Nat.cast_nonneg Ccut)
          _ = ((Ccut : ℝ) * (d : ℝ)) * ((d : ℝ)⁻¹) ^ n := by ring
          _ < (d : ℝ) ^ (Ccut + 2) * ((d : ℝ)⁻¹) ^ n := mul_lt_mul_of_pos_right hCd hinvpos
          _ ≤ ((d : ℝ)⁻¹) ^ (2 * 1) := hle
      have hlen := SCCutsPre.N.p8_aux.no_real_leaf_le hd hlt [k₀] hP
      simp at hlen

/-- Per-group bilinear norm bound of `(P9)` for `Mrow` (`proof/cuts.md:138`). -/
theorem ul_p9_group_proof {d : ℕ} (hd : 2 ≤ d) : ULP9GroupStmt d := by
  intro lamLo Kth Kb Ccut mult hlo hKth hKb
  obtain ⟨C₀, Hp1⟩ := SCCutsPre.p1_profile hd Kb Ccut
  obtain ⟨C₉, hC₉, Hp9⟩ := (SCCutsPre.p9 hd).1 lamLo hlo Kth hKth C₀ mult Kb hKb
  refine ⟨C₉, hC₉, ?_⟩
  intro V _ _ G _ hdeg A lam Gm ι _ _ a x pre n Vi T hlam hadj hxA hmult hadm hpre hn hVi hnge
    hlam_int hpre_vac hret σ m u v
  classical
  set μ := SCProb.hcMu G lam
  have hlam0 : ∀ z, 0 ≤ lam z := fun z => by
    rcases hlam z with hz | ⟨hz, _⟩
    · rw [hz]
    · linarith
  have hex : ∀ i, pre i = none → ∃ k₀ : Fin (d + 1), [k₀] ∈ (T i).S ∧ (T i).lab [k₀] = a i := by
    intro i hpi
    have hcut : SCCutsPre.IsCut G d (x i) none (T i) := hpi ▸ (hadm i).cut
    have hmass : SCCutsPre.leafMass d none (T i) ≤ (Ccut : ℝ) * Vi i := hpi ▸ (hadm i).mass
    have hnr : Ccut + 4 ≤ SCTransport.rIdx d (Vi i) := hn i ▸ hnge i
    exact exists_adj_slot_mem_S hd (hadj i) hcut hmass (hVi i).1 (hVi i).2 hnr
  let k₀ : ∀ i, pre i = none → Fin (d + 1) := fun i h => Classical.choose (hex i h)
  let F : SCCutsPre.RowFam V d ι :=
    { x := x
      pre := pre
      T := T
      n := n
      c0 := fun i => SCCutsPre.sRow μ (a i) (x i)
      a0 := fun _ => -1
      w := fun i => if h : pre i = none then
          Pi.single (k₀ i h) (-SCCutsPre.sRow μ (a i) (x i))
        else 0 }
  have hOK : SCCutsPre.RowsOK G d lamLo lam A Kb C₀ mult F :=
    { cut := fun i => (hadm i).cut
      bal := fun i => (hadm i).bal
      prof := fun i => by
        dsimp only [F]
        rw [hn i]
        exact Hp1 V G Gm (x i) (pre i) (Vi i) (T i) (hVi i).1 (hVi i).2 (hn i ▸ hadm i)
      root_mem := hxA
      mult_le := hmult
      obs_le := fun i => by
        dsimp only [F]
        split_ifs with h
        · have hs := sRow_mem_Icc G hlam0 (hadj i)
          have hsum : ∑ k : Fin (d + 1),
              |Pi.single (k₀ i h) (-SCCutsPre.sRow μ (a i) (x i)) k| =
              |-SCCutsPre.sRow μ (a i) (x i)| := by
            rw [Finset.sum_eq_single (k₀ i h)]
            · simp
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hs0 : 0 ≤ SCCutsPre.sRow μ (a i) (x i) := hs.1
          rw [hsum, abs_neg, abs_neg, abs_one, abs_of_nonneg hs0]
          linarith [hs.2]
        · simp
      obs_int := fun i k hk => by
        dsimp only [F] at hk
        split_ifs at hk with h
        · have heq : k = k₀ i h := by
            by_contra hne
            exact hk (Pi.single_eq_of_ne hne _)
          rw [heq]
          exact (Classical.choose_spec (hex i h)).1
        · simp at hk
      lam_int := hlam_int
      pre_vac := hpre_vac }
  have hMeq : ∀ i, SCCutsPre.Mrow μ (a i) (x i) (T i) =
      SCCutsPre.Mcut μ (T i) (SCCutsPre.rowObs (T i) (F.c0 i) (F.a0 i) (F.w i)) := by
    intro i
    funext τ₀
    unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
    have hmul : ∀ τ : V → Bool,
        μ τ * SCCutsPre.Yrow μ (a i) (x i) τ =
          μ τ * SCCutsPre.rowObs (T i) (F.c0 i) (F.a0 i) (F.w i) τ := by
      intro τ
      rcases hpre i with hpi | hpi
      · congr 1
        dsimp only [F]
        rw [dif_pos hpi]
        unfold SCCutsPre.Yrow SCCutsPre.rowObs
        rw [(hadm i).cut.root_lab]
        have hlab : (T i).lab [k₀ i hpi] = a i := (Classical.choose_spec (hex i hpi)).2
        have hsum : ∑ k : Fin (d + 1),
            (Pi.single (k₀ i hpi) (-SCCutsPre.sRow μ (a i) (x i)) : Fin (d + 1) → ℝ) k *
              SCCutsPre.occB ((T i).lab [k]) τ =
            (-SCCutsPre.sRow μ (a i) (x i)) * SCCutsPre.occB (a i) τ := by
          rw [Finset.sum_eq_single (k₀ i hpi)]
          · simp [hlab]
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        ring
      · have hnot : ¬ pre i = none := by rw [hpi]; simp
        have hl0 : lam (a i) = 0 := hpre_vac i (a i) hpi
        by_cases hτa : τ (a i) = true
        · have hmem : a i ∈ SCProb.occSet τ := by simp [SCProb.occSet, hτa]
          have hprod : ∏ z ∈ SCProb.occSet τ, lam z = 0 := Finset.prod_eq_zero hmem hl0
          have hw0 : SCProb.hcWeight G lam τ = 0 := by
            unfold SCProb.hcWeight; split_ifs <;> [exact hprod; rfl]
          have hμz : μ τ = 0 := by unfold μ SCProb.hcMu; rw [hw0, zero_div]
          rw [hμz, zero_mul, zero_mul]
        · have hfa : τ (a i) = false := Bool.eq_false_iff.2 hτa
          congr 1
          dsimp only [F]
          rw [dif_neg hnot]
          unfold SCCutsPre.Yrow SCCutsPre.rowObs SCCutsPre.occB
          rw [(hadm i).cut.root_lab, hfa]
          simp
          split_ifs <;> ring
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs
    · exact hmul τ
    · rfl
  have hgrp : univ.filter (fun i => Nat.log 2 (n i) = m) = SCCutsPre.grp G d Kth A F (2 ^ m) := by
    ext i
    simp only [SCCutsPre.grp, Finset.mem_filter, Finset.mem_univ, true_and, F]
    have hni0 : n i ≠ 0 := by have := hnge i; omega
    constructor
    · intro hm
      refine ⟨?_, ?_, ?_⟩
      · rw [← hm]; exact Nat.pow_log_le_self 2 hni0
      · rw [← pow_succ', ← hm]; exact Nat.lt_pow_succ_log_self (by norm_num) (n i)
      · have hri := hret i
        unfold SCCutsPre.Retained SCCutsPre.dyScale at hri
        rwa [hm] at hri
    · rintro ⟨h1, h2, -⟩
      have hle : m ≤ Nat.log 2 (n i) := Nat.le_log_of_pow_le (by norm_num) h1
      have hlt : Nat.log 2 (n i) < m + 1 :=
        Nat.log_lt_of_lt_pow hni0 (by rw [pow_succ']; exact h2)
      omega
  have h1R : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hbound := Hp9 V G hdeg A lam hlam ι F hOK (2 ^ m) h1R σ u v
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  rw [← hgrp, hcast] at hbound
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  unfold SCCutsPre.Gam
  rw [hMeq i]

end CritFPTAS.SCCutsUL.N
