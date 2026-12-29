import CritFPTAS.SCCutsULDefs
import CritFPTAS.snprobFinal
import CritFPTAS.SCLargeBasic

/-!
# CUTS-UL node `p3_cut_sep` (assumes `CutCondESepStmt`)

Proves `P3CutSepStmt d` (`proof/cuts.md:156`) via the tower property of `SCCutsPre.condE` and
conditional Jensen for `t ↦ t^2` and `Real.exp` on `S`-fibers.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- A site with activity zero cannot be occupied under `SCProb.hcMu` (`proof/cuts.md:156`). -/
private lemma hcMu_eq_zero_of_lam_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) {a : V} (hlama : lam a = 0)
    {σ : V → Bool} (hσa : σ a = true) : SCProb.hcMu G lam σ = 0 := by
  have ha : a ∈ SCProb.occSet σ := by simp [SCProb.occSet, hσa]
  have hprod : ∏ z ∈ SCProb.occSet σ, lam z = 0 := Finset.prod_eq_zero ha hlama
  simp [SCProb.hcMu, SCProb.hcWeight, hprod]

/-- On support, a vacant pivot simplifies `Mrow` to `Ex (occB x) - condE (bdry d T) (occB x)` (`proof/cuts.md:156`). -/
private lemma mrow_eq_of_lam_zero {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    {a x : V} (hlama : lam a = 0) (T : SCCutsPre.Cut V d) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) :
    SCCutsPre.Mrow (SCProb.hcMu G lam) a x T σ =
      SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) -
        SCCutsPre.condE (SCProb.hcMu G lam) (SCCutsPre.bdry d T) (SCCutsPre.occB x) σ := by
  set μ := SCProb.hcMu G lam
  have hμ : ∀ τ, 0 ≤ μ τ := (SCProb.hcMu_prob G lam hlam).1
  have hμ_occ_a : ∀ τ, μ τ * SCCutsPre.occB a τ = 0 := by
    intro τ
    cases hτa : τ a
    · simp [SCCutsPre.occB, hτa]
    · have h0 : μ τ = 0 := hcMu_eq_zero_of_lam_zero G lam hlama hτa
      rw [h0, zero_mul]
  have hEx_a : SCCutsPre.Ex μ (SCCutsPre.occB a) = 0 := by
    unfold SCCutsPre.Ex
    exact Finset.sum_eq_zero fun τ _ => hμ_occ_a τ
  have hsRow : SCCutsPre.sRow μ a x = SCCutsPre.Ex μ (SCCutsPre.occB x) := by
    simp [SCCutsPre.sRow, hEx_a]
  have hμY : ∀ τ, μ τ * SCCutsPre.Yrow μ a x τ =
      μ τ * SCCutsPre.Ex μ (SCCutsPre.occB x) - μ τ * SCCutsPre.occB x τ := by
    intro τ
    unfold SCCutsPre.Yrow
    rw [hsRow]
    have h1 : μ τ * (SCCutsPre.Ex μ (SCCutsPre.occB x) * (1 - SCCutsPre.occB a τ) -
        SCCutsPre.occB x τ) =
        μ τ * SCCutsPre.Ex μ (SCCutsPre.occB x) -
          SCCutsPre.Ex μ (SCCutsPre.occB x) * (μ τ * SCCutsPre.occB a τ) -
          μ τ * SCCutsPre.occB x τ := by ring
    rw [h1, hμ_occ_a τ, mul_zero, sub_zero]
  set D := ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then μ τ else 0
  have hDpos : 0 < D := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ σ))
    · simpa using hσ
    · split_ifs
      · exact hμ τ
      · exact le_rfl
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  have hnum : (∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then
        μ τ * SCCutsPre.Yrow μ a x τ else 0) =
      D * SCCutsPre.Ex μ (SCCutsPre.occB x) -
        ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then
          μ τ * SCCutsPre.occB x τ else 0 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs
    · exact hμY τ
    · ring
  rw [hnum, sub_div, mul_div_cancel_left₀ _ hDpos.ne']

/-- Tower sum identity for `SCCutsPre.condE` along `S ⊆ B` (`proof/cuts.md:156`). -/
private lemma sum_fiber_condE {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) {S B : Finset V} (hSB : S ⊆ B)
    (f : (V → Bool) → ℝ) (r : S → Bool) :
    ∑ τ ∈ univ.filter (fun τ : V → Bool => (fun z : S => τ z.1) = r),
        μ τ * SCCutsPre.condE μ B f τ =
      ∑ τ ∈ univ.filter (fun τ : V → Bool => (fun z : S => τ z.1) = r), μ τ * f τ := by
  set FS := univ.filter (fun τ : V → Bool => (fun z : S => τ z.1) = r)
  have hsplit := fun (h : (V → Bool) → ℝ) =>
    (Finset.sum_fiberwise_of_maps_to (s := FS) (t := (univ : Finset (B → Bool)))
      (g := fun τ (z : B) => τ z.1) (fun _ _ => mem_univ _) h).symm
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hcompat : ∀ z : S, q ⟨z.1, hSB z.2⟩ = r z
  · have hE : FS.filter (fun τ : V → Bool => (fun z : B => τ z.1) = q) =
        univ.filter (fun τ : V → Bool => (fun z : B => τ z.1) = q) := by
      ext τ
      simp only [FS, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hq
      funext z
      have hz := congr_fun hq ⟨z.1, hSB z.2⟩
      exact hz.trans (hcompat z)
    rw [hE]
    set FB := univ.filter (fun τ : V → Bool => (fun z : B => τ z.1) = q)
    have hcond : ∀ τ ∈ FB, SCCutsPre.condE μ B f τ =
        (∑ τ' ∈ FB, μ τ' * f τ') / (∑ τ' ∈ FB, μ τ') := by
      intro τ hτ
      have hτq : (fun z : B => τ z.1) = q := (mem_filter.1 hτ).2
      have hiff : ∀ τ' : V → Bool, (∀ z ∈ B, τ' z = τ z) ↔ (fun z : B => τ' z.1) = q := by
        intro τ'
        rw [← hτq, funext_iff]
        exact ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
      unfold SCCutsPre.condE
      simp_rw [hiff, ← Finset.sum_filter]
      rfl
    rw [Finset.sum_congr rfl fun τ hτ => by rw [hcond τ hτ], ← Finset.sum_mul]
    set DB := ∑ τ ∈ FB, μ τ
    have hDB_nn : 0 ≤ DB := Finset.sum_nonneg fun τ _ => hμ τ
    rcases hDB_nn.eq_or_lt with hDB0 | hDBpos
    · have hzero : ∀ τ ∈ FB, μ τ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ τ).1 hDB0.symm
      rw [← hDB0, zero_mul]
      exact (Finset.sum_eq_zero fun τ hτ => by rw [hzero τ hτ, zero_mul]).symm
    · exact mul_div_cancel₀ _ hDBpos.ne'
  · have hE : FS.filter (fun τ : V → Bool => (fun z : B => τ z.1) = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro τ hτ hq
      apply hcompat
      intro z
      have hz1 : τ z.1 = q ⟨z.1, hSB z.2⟩ := congr_fun hq ⟨z.1, hSB z.2⟩
      have hz2 : τ z.1 = r z := congr_fun (mem_filter.1 hτ).2 z
      exact hz1.symm.trans hz2
    rw [hE, Finset.sum_empty, Finset.sum_empty]

/-- Finite weighted Jensen inequality for `t ↦ t ^ 2` (`proof/cuts.md:156`). -/
private lemma sq_sum_le_sum_sq {α : Type*} (F : Finset α) (w g : α → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (hw1 : ∑ x ∈ F, w x = 1) :
    (∑ x ∈ F, w x * g x) ^ 2 ≤ ∑ x ∈ F, w x * g x ^ 2 := by
  set m := ∑ x ∈ F, w x * g x
  have h0 : 0 ≤ ∑ x ∈ F, w x * (g x - m) ^ 2 :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hexp : ∑ x ∈ F, w x * (g x - m) ^ 2 = (∑ x ∈ F, w x * g x ^ 2) - m ^ 2 := by
    have h1 : ∀ x, w x * (g x - m) ^ 2 =
        w x * g x ^ 2 - 2 * m * (w x * g x) + m ^ 2 * w x := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
    ring
  linarith

/-- Tower property and conditional Jensen for `(P3)` (`proof/cuts.md:156`). -/
theorem p3_cut_sep_proof {d : ℕ} (hd : 2 ≤ d) (hsep : CutCondESepStmt d) : P3CutSepStmt d := by
  have _ := hd
  intro V _ _ G _ lam hlam S ι _ _ a x T hcut hlama hdisj c hc
  set μ := SCProb.hcMu G lam with hμdef
  have hμ : ∀ σ, 0 ≤ μ σ := (SCProb.hcMu_prob G lam hlam).1
  have hμ1 : ∑ σ, μ σ = 1 := (SCProb.hcMu_prob G lam hlam).2
  unfold SCPositive.logMGF
  refine Real.log_le_log (SCLarge.sum_mu_exp_pos hμ hμ1 _) ?_
  have hsplit := fun (h : (V → Bool) → ℝ) =>
    (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (V → Bool)))
      (t := (univ : Finset (S → Bool))) (g := fun σ (z : S) => σ z.1)
      (fun _ _ => mem_univ _) h).symm
  rw [hsplit, hsplit]
  refine Finset.sum_le_sum fun r _ => ?_
  set Fr := univ.filter (fun σ : V → Bool => (fun z : S => σ z.1) = r)
  set D := ∑ σ ∈ Fr, μ σ
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun σ _ => hμ σ
  rcases hD_nn.eq_or_lt with hD0 | hDpos
  · have hzero : ∀ σ ∈ Fr, μ σ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hμ σ).1 hD0.symm
    have hL : ∑ σ ∈ Fr, μ σ * Real.exp (c * ∑ i,
        (SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ -
          SCCutsPre.Ex μ (SCCutsPre.occB (x i))) ^ 2) = 0 :=
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul]
    have hR : ∑ σ ∈ Fr, μ σ * Real.exp (c * ∑ i,
        SCCutsPre.Mrow μ (a i) (x i) (T i) σ ^ 2) = 0 :=
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul]
    rw [hL, hR]
  · set w : (V → Bool) → ℝ := fun τ => μ τ / D
    have hw : ∀ τ ∈ Fr, 0 ≤ w τ := fun τ _ => div_nonneg (hμ τ) hDpos.le
    have hw1 : ∑ τ ∈ Fr, w τ = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hDpos.ne'
    set m : ι → ℝ := fun i => ∑ τ ∈ Fr, w τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ
    have hm_eq : ∀ i, ∀ σ ∈ Fr,
        SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ -
          SCCutsPre.Ex μ (SCCutsPre.occB (x i)) = -m i := by
      intro i σ hσ
      have hσr : (fun z : S => σ z.1) = r := (mem_filter.1 hσ).2
      have hiff : ∀ τ : V → Bool, (∀ z ∈ S, τ z = σ z) ↔ (fun z : S => τ z.1) = r := by
        intro τ
        rw [← hσr, funext_iff]
        exact ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
      have hcondS : SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ =
          (∑ τ ∈ Fr, μ τ * SCCutsPre.occB (x i) τ) / D := by
        unfold SCCutsPre.condE
        simp_rw [hiff, ← Finset.sum_filter]
        rfl
      have hμM : ∀ τ : V → Bool,
          μ τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ =
            μ τ * SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
              μ τ * SCCutsPre.condE μ (SCCutsPre.bdry d (T i) ∪ S) (SCCutsPre.occB (x i)) τ := by
        intro τ
        rcases (hμ τ).eq_or_lt with h0 | hpos
        · simp [← h0]
        · simp only [hμdef] at hpos ⊢
          rw [mrow_eq_of_lam_zero G lam hlam (hlama i) (T i) hpos,
            ← hsep V G lam hlam S (a i) (x i) (T i) (hcut i) (hlama i) (hdisj i) τ hpos]
          ring
      have hsumM : ∑ τ ∈ Fr, μ τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ =
          D * SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
            ∑ τ ∈ Fr, μ τ * SCCutsPre.occB (x i) τ := by
        calc ∑ τ ∈ Fr, μ τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ
            = ∑ τ ∈ Fr, (μ τ * SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
                μ τ * SCCutsPre.condE μ (SCCutsPre.bdry d (T i) ∪ S) (SCCutsPre.occB (x i)) τ) :=
              Finset.sum_congr rfl fun τ _ => hμM τ
          _ = D * SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
                ∑ τ ∈ Fr, μ τ * SCCutsPre.condE μ (SCCutsPre.bdry d (T i) ∪ S)
                  (SCCutsPre.occB (x i)) τ := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = D * SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
                ∑ τ ∈ Fr, μ τ * SCCutsPre.occB (x i) τ := by
              rw [sum_fiber_condE hμ Finset.subset_union_right (SCCutsPre.occB (x i)) r]
      have hm_val : m i = SCCutsPre.Ex μ (SCCutsPre.occB (x i)) -
          SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ := by
        have h1 : m i = (∑ τ ∈ Fr, μ τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ) / D := by
          simp only [m, w, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [h1, hsumM, sub_div, mul_div_cancel_left₀ _ hDpos.ne', hcondS]
      linarith
    have hLHS : ∑ σ ∈ Fr, μ σ * Real.exp (c * ∑ i,
        (SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ -
          SCCutsPre.Ex μ (SCCutsPre.occB (x i))) ^ 2) =
        D * Real.exp (c * ∑ i, m i ^ 2) := by
      rw [Finset.sum_congr rfl fun σ hσ => by
        have hsq : (∑ i, (SCCutsPre.condE μ S (SCCutsPre.occB (x i)) σ -
            SCCutsPre.Ex μ (SCCutsPre.occB (x i))) ^ 2) = ∑ i, m i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hm_eq i σ hσ, neg_sq]
        rw [hsq]]
      rw [← Finset.sum_mul]
    have hquad : c * ∑ i, m i ^ 2 ≤
        ∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) := by
      calc c * ∑ i, m i ^ 2
          ≤ c * ∑ i, ∑ τ ∈ Fr, w τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => sq_sum_le_sum_sq Fr w _ hw hw1) hc
        _ = c * ∑ τ ∈ Fr, ∑ i, w τ * SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2 := by
            rw [Finset.sum_comm]
        _ = ∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.mul_sum]; ring
    have hjensen : Real.exp (c * ∑ i, m i ^ 2) ≤
        ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) := by
      calc Real.exp (c * ∑ i, m i ^ 2)
          ≤ Real.exp (∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2)) :=
            Real.exp_le_exp.2 hquad
        _ ≤ ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) := by
            simpa only [smul_eq_mul] using
              convexOn_exp.map_sum_le hw hw1 (fun _ _ => Set.mem_univ _)
    rw [hLHS]
    calc D * Real.exp (c * ∑ i, m i ^ 2)
        ≤ D * ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) :=
          mul_le_mul_of_nonneg_left hjensen hDpos.le
      _ = ∑ τ ∈ Fr, μ τ * Real.exp (c * ∑ i, SCCutsPre.Mrow μ (a i) (x i) (T i) τ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [w]
          field_simp [hDpos.ne']

end CritFPTAS.SCCutsUL.N
