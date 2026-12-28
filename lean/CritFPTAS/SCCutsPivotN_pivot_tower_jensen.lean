import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.snprobFinal
import CritFPTAS.SCLargeBasic

/-!
# CUTS-PIVOT node 5 `pivot_tower_jensen` (assumes `HcMarkovSepStmt`)

Proves `PivotTowerJensenStmt d` (`proof/cuts.md:280–283`): Markov separation across the forward
part, the tower property of `SCCutsPre.condE` on `P`-fibers, and conditional Jensen for `t ↦ t ^ 2`
and `Real.exp`. Fiber pattern adapted from `SCCutsULN_p3_cut_sep.lean:83–150`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tower sum identity for `condE` along `S ⊆ B` (adapted from `SCCutsULN_p3_cut_sep.lean:84`). -/
private lemma sum_fiber_condE {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) {S B : Finset V}
    (hSB : S ⊆ B) (f : (V → Bool) → ℝ) (r : S → Bool) :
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

/-- Hard-core exclusion on the support (`proof/cuts.md:280`). -/
private lemma not_adj_of_pos {G : SimpleGraph V} [DecidableRel G.Adj] {lam : V → ℝ}
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) {u v : V} (huv : G.Adj u v)
    (hu : σ u = true) : σ v = false := by
  have hind : IsIndep G (SCProb.occSet σ) := by
    by_contra hn
    simp [SCProb.hcMu, SCProb.hcWeight, hn] at hσ
  cases hv : σ v
  · rfl
  · exact absurd huv (hind u (by simp [SCProb.occSet, hu]) v (by simp [SCProb.occSet, hv]))

/-- On a `P`-fiber, `Yrow` and `(1 − σ_a) Frow` have equal `μ`-sums (`proof/cuts.md:280–282`). -/
private lemma fiber_Y_eq {d : ℕ} {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ)
    {Pf : Finset V} {a x : V} {T : SCCutsPre.Cut V d} (ha : a ∈ Pf)
    (hexcl : ∀ τ, 0 < μ τ → τ a = true → τ x = false)
    (hmk : ∀ τ, 0 < μ τ →
      SCCutsPre.condE μ (insert a (SCCutsPre.bdry d T)) (SCCutsPre.occB x) τ =
        SCCutsPre.condE μ (insert a (SCCutsPre.bdry d T) ∪ Pf) (SCCutsPre.occB x) τ)
    (r : Pf → Bool) :
    ∑ τ ∈ univ.filter (fun τ : V → Bool => (fun z : Pf => τ z.1) = r),
        μ τ * SCCutsPre.Yrow μ a x τ =
      ∑ τ ∈ univ.filter (fun τ : V → Bool => (fun z : Pf => τ z.1) = r),
        μ τ * ((1 - SCCutsPre.occB a τ) * SCCutsPre.Frow μ a x T τ) := by
  have hτa : ∀ τ ∈ univ.filter (fun τ : V → Bool => (fun z : Pf => τ z.1) = r),
      τ a = r ⟨a, ha⟩ := fun τ hτ => congr_fun (mem_filter.1 hτ).2 ⟨a, ha⟩
  cases hr : r ⟨a, ha⟩
  · have hY : ∀ τ ∈ univ.filter (fun τ : V → Bool => (fun z : Pf => τ z.1) = r),
        μ τ * SCCutsPre.Yrow μ a x τ =
          μ τ * SCCutsPre.sRow μ a x - μ τ * SCCutsPre.occB x τ := by
      intro τ hτ
      have h0 : SCCutsPre.occB a τ = 0 := by simp [SCCutsPre.occB, (hτa τ hτ).trans hr]
      rw [SCCutsPre.Yrow, h0]; ring
    have hF : ∀ τ ∈ univ.filter (fun τ : V → Bool => (fun z : Pf => τ z.1) = r),
        μ τ * ((1 - SCCutsPre.occB a τ) * SCCutsPre.Frow μ a x T τ) =
          μ τ * SCCutsPre.sRow μ a x - μ τ * SCCutsPre.condE μ
            (insert a (SCCutsPre.bdry d T) ∪ Pf) (SCCutsPre.occB x) τ := by
      intro τ hτ
      have hτ0 : τ a = false := (hτa τ hτ).trans hr
      have h0 : SCCutsPre.occB a τ = 0 := by simp [SCCutsPre.occB, hτ0]
      have hupd : Function.update τ a false = τ := by
        rw [← hτ0]; exact Function.update_eq_self a τ
      rcases (hμ τ).eq_or_lt with h | hpos
      · rw [← h]; ring
      · rw [h0, SCCutsPre.Frow, hupd, hmk τ hpos]; ring
    rw [sum_congr rfl hY, sum_congr rfl hF, sum_sub_distrib, sum_sub_distrib,
      sum_fiber_condE hμ subset_union_right (SCCutsPre.occB x) r]
  · refine sum_congr rfl fun τ hτ => ?_
    have hτ1 : τ a = true := (hτa τ hτ).trans hr
    have h1 : SCCutsPre.occB a τ = 1 := by simp [SCCutsPre.occB, hτ1]
    rcases (hμ τ).eq_or_lt with h | hpos
    · rw [← h, zero_mul, zero_mul]
    · have hx : SCCutsPre.occB x τ = 0 := by simp [SCCutsPre.occB, hexcl τ hpos hτ1]
      rw [SCCutsPre.Yrow, h1, hx]; ring

end helpers

/-- Markov separation across the forward part, via `hsep` twice (`proof/cuts.md:280`). -/
private lemma markov_fwd {d : ℕ} (hsep : HcMarkovSepStmt) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    (Pf : Finset V) (a x : V) (T : SCCutsPre.Cut V d)
    (hT : SCCutsPre.IsCut G d x none T)
    (hF : SCCutsPre.IsCut G d x (some a) (SCCutsPre.fwdPart d T a))
    (hP : ∀ γ ∈ (SCCutsPre.fwdPart d T a).S, T.lab γ ∉ Pf)
    (τ : V → Bool) (hτ : 0 < SCProb.hcMu G lam τ) :
    SCCutsPre.condE (SCProb.hcMu G lam) (insert a (SCCutsPre.bdry d T)) (SCCutsPre.occB x) τ =
      SCCutsPre.condE (SCProb.hcMu G lam) (insert a (SCCutsPre.bdry d T) ∪ Pf)
        (SCCutsPre.occB x) τ := by
  have hB₀B : insert a (SCCutsPre.bdry d (SCCutsPre.fwdPart d T a)) ⊆
      insert a (SCCutsPre.bdry d T) := by
    apply Finset.insert_subset_insert
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨γ, (Finset.mem_filter.1 hγ).1, rfl⟩
  have hdisjB : Disjoint ((SCCutsPre.fwdPart d T a).S.image T.lab)
      (insert a (SCCutsPre.bdry d T)) := by
    rw [Finset.disjoint_left]
    intro v hvI hvB
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hvI
    rcases Finset.mem_insert.1 hvB with h | h
    · exact hF.pre_out a rfl γ hγ h
    · obtain ⟨γ', hγ', hlab⟩ := Finset.mem_image.1 h
      exact hT.bdry_out γ' hγ' γ (Finset.mem_filter.1 hγ).1 hlab
  have hdisjP : Disjoint ((SCCutsPre.fwdPart d T a).S.image T.lab) Pf := by
    rw [Finset.disjoint_left]
    intro v hvI hvP
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hvI
    exact hP γ hγ hvP
  have hxI : x ∈ (SCCutsPre.fwdPart d T a).S.image T.lab :=
    Finset.mem_image.2 ⟨[], hF.root_mem, hF.root_lab⟩
  have hnb : ∀ u ∈ (SCCutsPre.fwdPart d T a).S.image T.lab, ∀ v : V, G.Adj u v →
      v ∈ (SCCutsPre.fwdPart d T a).S.image T.lab ∪
        insert a (SCCutsPre.bdry d (SCCutsPre.fwdPart d T a)) := by
    intro u hu v huv
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hu
    rcases hF.complete γ hγ v huv with ⟨hne, rfl⟩ | ⟨_, h⟩ | ⟨i, hi, hlab⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ.dropLast,
        hF.par_mem γ (Finset.mem_union_left _ hγ) hne, rfl⟩)
    · obtain rfl := Option.some_inj.1 h
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.1 hi with hiS | hiP
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hiS, hlab⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hiP, hlab⟩))
  have h1 := hsep V G lam hlam _ _ _ x hB₀B hdisjB hxI hnb τ hτ
  have h2 := hsep V G lam hlam _ _ _ x (hB₀B.trans Finset.subset_union_left)
    (Finset.disjoint_union_right.2 ⟨hdisjB, hdisjP⟩) hxI hnb τ hτ
  rw [h1, h2]

/-- **[PIVOT-TOWER-JENSEN]** (`proof/cuts.md:280–283`): tower + Markov separation + conditional
Jensen, assuming node 4 (`hsep`). -/
theorem pivot_tower_jensen_proof {d : ℕ} (hd : 2 ≤ d) (hsep : HcMarkovSepStmt) :
    PivotTowerJensenStmt d := by
  intro V _ _ G _ P ι _ _ a x T ha hax hT hF hP c hc
  have hlam : ∀ v : V, 0 ≤ (fun _ => lamc d) v := fun _ => (lamc_pos hd).le
  set μ := SCCutsPre.muC G d with hμdef
  have hμ : ∀ σ, 0 ≤ μ σ := (SCProb.hcMu_prob G (fun _ => lamc d) hlam).1
  have hμ1 : ∑ σ, μ σ = 1 := (SCProb.hcMu_prob G (fun _ => lamc d) hlam).2
  set Pf := P.toFinset with hPf
  have hexcl : ∀ i τ, 0 < μ τ → τ (a i) = true → τ (x i) = false := fun i τ hτ h1 =>
    not_adj_of_pos (G := G) (lam := fun _ => lamc d) hτ (hax i) h1
  have hmk : ∀ i τ, 0 < μ τ →
      SCCutsPre.condE μ (insert (a i) (SCCutsPre.bdry d (T i))) (SCCutsPre.occB (x i)) τ =
        SCCutsPre.condE μ (insert (a i) (SCCutsPre.bdry d (T i)) ∪ Pf)
          (SCCutsPre.occB (x i)) τ := fun i τ hτ =>
    markov_fwd hsep G (fun _ => lamc d) hlam Pf (a i) (x i) (T i) (hT i) (hF i) (hP i) τ hτ
  set Hf : ι → (V → Bool) → ℝ := fun i τ =>
    (1 - SCCutsPre.occB (a i) τ) * SCCutsPre.Frow μ (a i) (x i) (T i) τ with hHf
  have hh : ∀ i τ, Hf i τ ^ 2 ≤ SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2 := by
    intro i τ
    simp only [Hf, SCCutsPre.occB]
    split_ifs <;> nlinarith [sq_nonneg (SCCutsPre.Frow μ (a i) (x i) (T i) τ)]
  unfold SCPositive.logMGF
  refine Real.log_le_log (SCLarge.sum_mu_exp_pos hμ hμ1 _) ?_
  have hsplit := fun (g : (V → Bool) → ℝ) =>
    (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (V → Bool)))
      (t := (univ : Finset (Pf → Bool))) (g := fun σ (z : Pf) => σ z.1)
      (fun _ _ => mem_univ _) g).symm
  rw [hsplit, hsplit]
  refine Finset.sum_le_sum fun r _ => ?_
  set Fr := univ.filter (fun σ : V → Bool => (fun z : Pf => σ z.1) = r)
  set D := ∑ σ ∈ Fr, μ σ
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun σ _ => hμ σ
  rcases hD_nn.eq_or_lt with hD0 | hDpos
  · have hzero : ∀ σ ∈ Fr, μ σ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hμ σ).1 hD0.symm
    rw [Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul],
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul]]
  · set w : (V → Bool) → ℝ := fun τ => μ τ / D
    have hw : ∀ τ ∈ Fr, 0 ≤ w τ := fun τ _ => div_nonneg (hμ τ) hDpos.le
    have hw1 : ∑ τ ∈ Fr, w τ = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hDpos.ne'
    set m : ι → ℝ := fun i => ∑ τ ∈ Fr, w τ * Hf i τ
    have hm_eq : ∀ i, ∀ σ ∈ Fr,
        SCCutsPre.condE μ Pf (SCCutsPre.Yrow μ (a i) (x i)) σ = m i := by
      intro i σ hσ
      have hσr : (fun z : Pf => σ z.1) = r := (mem_filter.1 hσ).2
      have hiff : ∀ τ : V → Bool, (∀ z ∈ Pf, τ z = σ z) ↔ (fun z : Pf => τ z.1) = r := by
        intro τ
        rw [← hσr, funext_iff]
        exact ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
      have hcond : SCCutsPre.condE μ Pf (SCCutsPre.Yrow μ (a i) (x i)) σ =
          (∑ τ ∈ Fr, μ τ * SCCutsPre.Yrow μ (a i) (x i) τ) / D := by
        unfold SCCutsPre.condE
        simp_rw [hiff, ← Finset.sum_filter]
        rfl
      rw [hcond, fiber_Y_eq hμ (ha i) (hexcl i) (hmk i) r]
      simp only [m, w, Hf, div_mul_eq_mul_div, ← Finset.sum_div]
      rfl
    have hLHS : ∑ σ ∈ Fr, μ σ * Real.exp (c * ∑ i,
        SCCutsPre.condE μ Pf (SCCutsPre.Yrow μ (a i) (x i)) σ ^ 2) =
        D * Real.exp (c * ∑ i, m i ^ 2) := by
      rw [Finset.sum_congr rfl fun σ hσ => by
        have hsq : (∑ i, SCCutsPre.condE μ Pf (SCCutsPre.Yrow μ (a i) (x i)) σ ^ 2) =
            ∑ i, m i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hm_eq i σ hσ]
        rw [hsq]]
      rw [← Finset.sum_mul]
    have hquad : c * ∑ i, m i ^ 2 ≤
        ∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) := by
      calc c * ∑ i, m i ^ 2
          ≤ c * ∑ i, ∑ τ ∈ Fr, w τ * SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc
            calc m i ^ 2 ≤ ∑ τ ∈ Fr, w τ * Hf i τ ^ 2 := by
                  simpa only [smul_eq_mul] using
                    (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le hw hw1
                      (fun _ _ => Set.mem_univ _)
              _ ≤ _ := Finset.sum_le_sum fun τ hτ =>
                  mul_le_mul_of_nonneg_left (hh i τ) (hw τ hτ)
        _ = c * ∑ τ ∈ Fr, ∑ i, w τ * SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2 := by
            rw [Finset.sum_comm]
        _ = ∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.mul_sum]; ring
    have hjensen : Real.exp (c * ∑ i, m i ^ 2) ≤
        ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) := by
      calc Real.exp (c * ∑ i, m i ^ 2)
          ≤ Real.exp (∑ τ ∈ Fr, w τ * (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2)) :=
            Real.exp_le_exp.2 hquad
        _ ≤ ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) := by
            simpa only [smul_eq_mul] using
              convexOn_exp.map_sum_le hw hw1 (fun _ _ => Set.mem_univ _)
    rw [hLHS]
    calc D * Real.exp (c * ∑ i, m i ^ 2)
        ≤ D * ∑ τ ∈ Fr, w τ * Real.exp (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) :=
          mul_le_mul_of_nonneg_left hjensen hDpos.le
      _ = ∑ τ ∈ Fr, μ τ * Real.exp (c * ∑ i, SCCutsPre.Frow μ (a i) (x i) (T i) τ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [w]
          field_simp [hDpos.ne']

end CritFPTAS.SCCutsPivot.N
