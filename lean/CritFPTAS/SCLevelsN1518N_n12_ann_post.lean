import CritFPTAS.SCLevelsN1518Defs
import CritFPTAS.snprobN_hbRes_hcMu

/-!
# SC-LEVELS F3a/F3b quick node `n12_ann_post` (`levels.md:155–160`)

Proves `N12AnnPostStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n12_ann_post_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCClock

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem occSet_bv (I : Finset V) : SCProb.occSet (bv I) = I := by
  ext x
  simp [SCProb.occSet, bv]

private theorem muC_bv_pos (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {I : Finset V} (hI : I ∈ indepSets G univ) : 0 < SCCutsPre.muC G d (bv I) := by
  have hlc : 0 < lamc d := lamc_pos hd
  have hind : IsIndep G (SCProb.occSet (bv I)) := by
    rw [occSet_bv]; exact (mem_indepSets.1 hI).2
  have hWpos : 0 < SCProb.hcWeight G (fun _ => lamc d) (bv I) := by
    unfold SCProb.hcWeight
    rw [if_pos hind]
    exact prod_pos fun _ _ => hlc
  have hW0 : ∀ τ, 0 ≤ SCProb.hcWeight G (fun _ => lamc d) τ := fun τ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact prod_nonneg fun _ _ => hlc.le
    · exact le_rfl
  have hden : 0 < ∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ :=
    lt_of_lt_of_le hWpos (single_le_sum (fun τ _ => hW0 τ) (mem_univ (bv I)))
  exact div_pos hWpos hden

private theorem hcE_add (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V)
    (f g : Finset V → ℝ) :
    hcE G b T (fun J => f J + g J) = hcE G b T f + hcE G b T g := by
  unfold hcE
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun J _ => by ring

private theorem hcE_sum {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    (T : Finset V) (s : Finset ι) (F : ι → Finset V → ℝ) :
    hcE G b T (fun J => ∑ i ∈ s, F i J) = ∑ i ∈ s, hcE G b T (F i) := by
  unfold hcE
  rw [← sum_div]
  congr 1
  have : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ∑ i ∈ s, F i J =
      ∑ J ∈ indepSets G T, ∑ i ∈ s, (∏ v ∈ J, b v) * F i J :=
    sum_congr rfl fun J _ => mul_sum _ _ _
  rw [this, sum_comm]

private theorem hcE_congr_fun (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V)
    {f g : Finset V → ℝ} (h : ∀ J ∈ indepSets G T, f J = g J) :
    hcE G b T f = hcE G b T g := by
  unfold hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [h J hJ]

private theorem abs_hcE_le (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T : Finset V) {f : Finset V → ℝ} {B : ℝ}
    (h : ∀ J ∈ indepSets G T, |f J| ≤ B) : |hcE G b T f| ≤ B := by
  rw [abs_le]
  constructor
  · have := SCN10.hcE_mono (G := G) hb (T := T) (f := fun _ => -B) (f' := f)
      (fun J hJ => (abs_le.1 (h J hJ)).1)
    rwa [hcE_const hb] at this
  · have := SCN10.hcE_mono (G := G) hb (T := T) (f := f) (f' := fun _ => B)
      (fun J hJ => (abs_le.1 (h J hJ)).2)
    rwa [hcE_const hb] at this

private theorem flipAt_bv_insert {A J : Finset V} {z : V} (hzA : z ∉ A) (hzJ : z ∉ J) :
    bv (A ∪ insert z J) = SCProb.flipAt (bv (A ∪ J)) z := by
  funext y
  by_cases hy : y = z
  · subst hy
    have hnot : y ∉ A ∪ J := by simp [hzA, hzJ]
    simp [SCProb.flipAt, bv, hnot]
  · simp [SCProb.flipAt, bv, hy]

private theorem mem_indepSets_delN_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {z : V} {J : Finset V} :
    J ∈ indepSets G (delN G U z) ↔
      J ∈ indepSets G U ∧ z ∉ J ∧ ∀ w ∈ J, ¬ G.Adj z w := by
  rw [mem_indepSets, mem_indepSets]
  constructor
  · rintro ⟨hsub, hind⟩
    refine ⟨⟨fun u hu => ?_, hind⟩, fun hz => ?_, fun w hw => ?_⟩
    · have := hsub hu; unfold delN at this; rw [mem_filter, mem_erase] at this; exact this.1.2
    · have := hsub hz; unfold delN at this; rw [mem_filter, mem_erase] at this; exact this.1.1 rfl
    · have := hsub hw; unfold delN at this; rw [mem_filter, mem_erase] at this; exact this.2
  · rintro ⟨⟨hsub, hind⟩, hzJ, hnbr⟩
    refine ⟨fun u hu => ?_, hind⟩
    unfold delN
    rw [mem_filter, mem_erase]
    exact ⟨⟨fun h => hzJ (h ▸ hu), hsub hu⟩, hnbr u hu⟩

end Helpers

/-- **Node 1 (`n12_ann_post`) proved** (`levels.md:155–160`): `(N12)` announcement posterior bound. -/
theorem n12_ann_post_proof {d : ℕ} (hd : 2 ≤ d) : N12AnnPostStmt d := by
  intro V _ _ G _ t ht A hA S ξ c L ε hL hε hrep homit hc hξ
  set U := SCN10.availS G univ A with hUdef
  set lamt := lamc d * Real.exp (-t) with hlamtdef
  set μ := SCCutsPre.muC G d with hμdef
  have hlamc : 0 < lamc d := lamc_pos hd
  have hlamt : 0 < lamt := mul_pos hlamc (Real.exp_pos _)
  have hlamt0 : ∀ _ : V, 0 ≤ lamt := fun _ => hlamt.le
  have hmu_pos : ∀ J ∈ indepSets G U, 0 < μ (bv (A ∪ J)) := fun J hJ =>
    muC_bv_pos G hd (SCN10.L.union_mem_availS hA hJ)
  -- Expand `piAnn` via `(N7)`
  have hpi : piAnn G d t A S =
      (∑ z : V, hcE G (fun _ => lamt) U
          (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))) +
        hcE G (fun _ => lamt) U (fun J => ξ (bv (A ∪ J))) := by
    unfold piAnn
    rw [hcE_congr_fun G (fun _ => lamt) U (fun J hJ => hrep (bv (A ∪ J)) (hmu_pos J hJ))]
    rw [hcE_add, hcE_sum]
  rw [hpi]
  -- Bound the `ξ` term
  have hxi_bd : |hcE G (fun _ => lamt) U (fun J => ξ (bv (A ∪ J)))| ≤ ε :=
    abs_hcE_le G hlamt0 U fun J hJ => hξ _ (hmu_pos J hJ)
  -- Bound each `z` term
  set pc := lamc d / (1 + lamc d) with hpcdef
  set pt := lamt / (1 + lamt) with hptdef
  have hpc0 : 0 ≤ pc := by positivity
  have hpc1 : pc ≤ 1 := by
    rw [hpcdef, div_le_one (by linarith)]; linarith
  have hpt_pc : |pt - pc| ≤ lamc d * t := by
    have hlam_le : lamt ≤ lamc d :=
      mul_le_of_le_one_right hlamc.le (Real.exp_le_one_iff.2 (by linarith))
    have hdiff : pc - pt = (lamc d - lamt) / ((1 + lamc d) * (1 + lamt)) := by
      rw [hpcdef, hptdef]; field_simp; ring
    have hnonneg : 0 ≤ pc - pt := by rw [hdiff]; exact div_nonneg (by linarith) (by positivity)
    have hden1 : 1 ≤ (1 + lamc d) * (1 + lamt) := by nlinarith
    have h1 : pc - pt ≤ lamc d - lamt := by
      rw [hdiff]; exact div_le_self (by linarith) hden1
    have h2 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t); linarith
    have h3 : lamc d - lamt ≤ lamc d * t := by
      rw [hlamtdef]
      calc lamc d - lamc d * Real.exp (-t) = lamc d * (1 - Real.exp (-t)) := by ring
        _ ≤ lamc d * t := mul_le_mul_of_nonneg_left h2 hlamc.le
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith
  have hz_inA : ∀ z ∈ A,
      |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| ≤ L z := by
    intro z _
    refine abs_hcE_le G hlamt0 U fun J hJ => ?_
    have hres := SCProb.N.hbRes_hcMu G (fun _ => lamc d) (fun _ => hlamc.le) (bv (A ∪ J))
      (hmu_pos J hJ) z
    have hres_abs : |SCProb.hbRes μ z (bv (A ∪ J))| ≤ 1 := by
      rw [hμdef]; unfold SCCutsPre.muC; rw [hres]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc |c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J))|
        = |c z (bv (A ∪ J))| * |SCProb.hbRes μ z (bv (A ∪ J))| := abs_mul _ _
      _ ≤ L z * 1 := mul_le_mul (hc z _ (hmu_pos J hJ)) hres_abs (abs_nonneg _) (hL z)
      _ = L z := mul_one _
  have hz_notA : ∀ z, z ∉ A →
      |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| ≤
        lamc d * t * L z := by
    intro z hzA
    by_cases hnbrA : ∀ u ∈ A, ¬ G.Adj u z
    · -- `z ∈ U = availS G univ A`
      have hzU : z ∈ U := by
        rw [hUdef]; unfold SCN10.availS
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hzA, hnbrA⟩
      -- Decompose `hbRes μ z (bv (A ∪ J))` into zero-mean `g₁` + drift `g₂`
      let f₁ : Finset V → ℝ := fun J =>
        c z (bv (A ∪ J)) * ((if z ∈ J then (1 : ℝ) else 0) -
          pt * (if ∀ w ∈ J, ¬ G.Adj z w then 1 else 0))
      let f₂ : Finset V → ℝ := fun J =>
        c z (bv (A ∪ J)) * ((pt - pc) * (if ∀ w ∈ J, ¬ G.Adj z w then 1 else 0))
      have hdecomp : ∀ J ∈ indepSets G U,
          c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)) = f₁ J + f₂ J := by
        intro J hJ
        have hres := SCProb.N.hbRes_hcMu G (fun _ => lamc d) (fun _ => hlamc.le) (bv (A ∪ J))
          (hmu_pos J hJ) z
        have hbz : bv (A ∪ J) z = decide (z ∈ J) := by simp [bv, hzA]
        have hnb : (∀ w ∈ SCProb.occSet (bv (A ∪ J)), ¬ G.Adj z w) ↔
            (∀ w ∈ J, ¬ G.Adj z w) := by
          rw [occSet_bv]
          constructor
          · intro h w hw; exact h w (mem_union_right _ hw)
          · intro h w hw
            rcases mem_union.1 hw with hwA | hwJ
            · exact fun hadj => hnbrA w hwA hadj.symm
            · exact h w hwJ
        have hres' : SCProb.hbRes μ z (bv (A ∪ J)) =
            (if z ∈ J then (1 : ℝ) else 0) - pc * (if ∀ w ∈ J, ¬ G.Adj z w then 1 else 0) := by
          rw [hμdef]; unfold SCCutsPre.muC; rw [hres, hbz]
          have h1 : (if decide (z ∈ J) = true then (1 : ℝ) else 0) = if z ∈ J then 1 else 0 := by
            by_cases h : z ∈ J <;> simp [h]
          have h2 : (if ∀ w ∈ SCProb.occSet (bv (A ∪ J)), ¬ G.Adj z w then (1 : ℝ) else 0) =
              if ∀ w ∈ J, ¬ G.Adj z w then 1 else 0 := by
            by_cases h : ∀ w ∈ J, ¬ G.Adj z w
            · rw [if_pos (hnb.2 h), if_pos h]
            · rw [if_neg (fun h' => h (hnb.1 h')), if_neg h]
          rw [h1, h2]
        rw [hres']; dsimp [f₁, f₂]; ring
      -- Zero expectation of `f₁` under `hcE G (fun _ => lamt) U`
      have hf1_zero : hcE G (fun _ => lamt) U f₁ = 0 := by
        unfold hcE
        suffices hnum : ∑ J ∈ indepSets G U, (∏ _v ∈ J, lamt) * f₁ J = 0 by
          rw [hnum, zero_div]
        rw [← sum_filter_add_sum_filter_not (indepSets G U) (fun J => z ∈ J)]
        -- Part 1: `z ∈ J`
        have hpart1 : ∑ J ∈ (indepSets G U).filter (fun J => z ∈ J), (∏ _v ∈ J, lamt) * f₁ J =
            pt * ∑ J' ∈ indepSets G (delN G U z), (∏ _v ∈ J', lamt) * c z (bv (A ∪ J')) := by
          have hrew : ∑ J ∈ (indepSets G U).filter (fun J => z ∈ J), (∏ _v ∈ J, lamt) * f₁ J =
              ∑ J ∈ (indepSets G U).filter (fun J => z ∈ J),
                (∏ _v ∈ J, lamt) * (c z (bv (A ∪ J)) * (1 - pt)) := by
            refine sum_congr rfl fun J hJ => ?_
            obtain ⟨hJind, hzJ⟩ := mem_filter.1 hJ
            have hno : ∀ w ∈ J, ¬ G.Adj z w := fun w hw => (mem_indepSets.1 hJind).2 z hzJ w hw
            dsimp [f₁]; rw [if_pos hzJ, if_pos hno, mul_one]
          rw [hrew, sum_filter_mem_eq hzU, mul_sum]
          refine sum_congr rfl fun J' hJ' => ?_
          have hzJ' : z ∉ J' := (mem_indepSets_delN_iff G).1 hJ' |>.2.1
          rw [prod_insert hzJ', flipAt_bv_insert hzA hzJ', homit z (bv (A ∪ J'))]
          have hlpt : lamt * (1 - pt) = pt := by
            rw [hptdef]; field_simp; ring
          calc lamt * (∏ _v ∈ J', lamt) * (c z (bv (A ∪ J')) * (1 - pt))
              = (lamt * (1 - pt)) * ((∏ _v ∈ J', lamt) * c z (bv (A ∪ J'))) := by ring
            _ = pt * ((∏ _v ∈ J', lamt) * c z (bv (A ∪ J'))) := by rw [hlpt]
        -- Part 2: `z ∉ J`
        have hpart2 : ∑ J ∈ (indepSets G U).filter (fun J => z ∉ J), (∏ _v ∈ J, lamt) * f₁ J =
            -(pt * ∑ J' ∈ indepSets G (delN G U z), (∏ _v ∈ J', lamt) * c z (bv (A ∪ J'))) := by
          rw [← sum_filter_add_sum_filter_not _ (fun J => ∀ w ∈ J, ¬ G.Adj z w)]
          have hzero : ∑ J ∈ ((indepSets G U).filter (fun J => z ∉ J)).filter
              (fun J => ¬ ∀ w ∈ J, ¬ G.Adj z w), (∏ _v ∈ J, lamt) * f₁ J = 0 := by
            refine sum_eq_zero fun J hJ => ?_
            obtain ⟨h1, hnot⟩ := mem_filter.1 hJ
            have hzJ : z ∉ J := (mem_filter.1 h1).2
            dsimp [f₁]; rw [if_neg hzJ, if_neg hnot]; ring
          rw [hzero, add_zero]
          have hset : ((indepSets G U).filter (fun J => z ∉ J)).filter
              (fun J => ∀ w ∈ J, ¬ G.Adj z w) = indepSets G (delN G U z) := by
            ext J
            rw [mem_filter, mem_filter, mem_indepSets_delN_iff G]
            tauto
          rw [hset, mul_sum, ← sum_neg_distrib]
          refine sum_congr rfl fun J' hJ' => ?_
          obtain ⟨_, hzJ', hno⟩ := (mem_indepSets_delN_iff G).1 hJ'
          dsimp [f₁]; rw [if_neg hzJ', if_pos hno]; ring
        rw [hpart1, hpart2]; ring
      -- Bound `f₂`
      have hf2_bd : |hcE G (fun _ => lamt) U f₂| ≤ lamc d * t * L z := by
        refine abs_hcE_le G hlamt0 U fun J hJ => ?_
        dsimp [f₂]
        have h1 : |(if ∀ w ∈ J, ¬ G.Adj z w then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        calc |c z (bv (A ∪ J)) * ((pt - pc) * (if ∀ w ∈ J, ¬ G.Adj z w then 1 else 0))|
            = |c z (bv (A ∪ J))| * (|pt - pc| * |if ∀ w ∈ J, ¬ G.Adj z w then (1 : ℝ) else 0|) := by
              rw [abs_mul, abs_mul]
          _ ≤ L z * ((lamc d * t) * 1) := by
              refine mul_le_mul (hc z _ (hmu_pos J hJ))
                (mul_le_mul hpt_pc h1 (abs_nonneg _) (by positivity))
                (by positivity) (hL z)
          _ = lamc d * t * L z := by ring
      rw [hcE_congr_fun G (fun _ => lamt) U hdecomp, hcE_add, hf1_zero, zero_add]
      exact hf2_bd
    · -- `z ∉ A` and `∃ u ∈ A, G.Adj u z`: `hbRes = 0` everywhere on `indepSets G U`
      have hex : ∃ u ∈ A, G.Adj u z := by
        by_contra h; exact hnbrA fun u hu hadj => h ⟨u, hu, hadj⟩
      obtain ⟨u, huA, huz⟩ := hex
      have hzero : hcE G (fun _ => lamt) U
          (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J))) = 0 := by
        rw [hcE_congr_fun G (fun _ => lamt) U (g := fun _ => 0)]
        · exact hcE_const hlamt0 U 0
        · intro J hJ
          have hzJ : z ∉ J := by
            intro hzJ
            have hzU := (mem_indepSets.1 hJ).1 hzJ
            rw [hUdef] at hzU; unfold SCN10.availS at hzU
            simp only [mem_filter, mem_univ, true_and] at hzU
            exact hzU.2 u huA huz
          have hres := SCProb.N.hbRes_hcMu G (fun _ => lamc d) (fun _ => hlamc.le) (bv (A ∪ J))
            (hmu_pos J hJ) z
          have hbz : bv (A ∪ J) z = false := by simp [bv, hzA, hzJ]
          have hnot : ¬ ∀ w ∈ SCProb.occSet (bv (A ∪ J)), ¬ G.Adj z w := by
            intro h; exact h u (by rw [occSet_bv]; exact mem_union_left _ huA) huz.symm
          have hres0 : SCProb.hbRes μ z (bv (A ∪ J)) = 0 := by
            rw [hμdef]; unfold SCCutsPre.muC; rw [hres, hbz, if_neg hnot]; simp
          rw [hres0, mul_zero]
      rw [hzero, abs_zero]
      exact mul_nonneg (mul_nonneg hlamc.le ht) (hL z)
  -- Combine all `z : V` and `ξ`
  have hsum_z : ∑ z : V,
      |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| ≤
      lamc d * t * ∑ z : V, L z + ∑ z ∈ A, L z := by
    rw [← sum_filter_add_sum_filter_not (univ : Finset V) (fun z => z ∈ A)]
    have hfiltA : (univ : Finset V).filter (fun z => z ∈ A) = A := by ext z; simp
    rw [hfiltA]
    have h1 : ∑ z ∈ A,
        |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| ≤
        ∑ z ∈ A, L z := sum_le_sum hz_inA
    have h2 : ∑ z ∈ (univ : Finset V).filter (fun z => z ∉ A),
        |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| ≤
        lamc d * t * ∑ z : V, L z := by
      calc ∑ z ∈ (univ : Finset V).filter (fun z => z ∉ A),
            |hcE G (fun _ => lamt) U (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))|
          ≤ ∑ z ∈ (univ : Finset V).filter (fun z => z ∉ A), lamc d * t * L z :=
            sum_le_sum fun z hz => hz_notA z (mem_filter.1 hz).2
        _ ≤ ∑ z : V, lamc d * t * L z :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
              mul_nonneg (mul_nonneg hlamc.le ht) (hL z)
        _ = lamc d * t * ∑ z : V, L z := by rw [← mul_sum]
    linarith
  calc |∑ z : V, hcE G (fun _ => lamt) U
            (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J))) +
          hcE G (fun _ => lamt) U (fun J => ξ (bv (A ∪ J)))|
      ≤ |∑ z : V, hcE G (fun _ => lamt) U
            (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))| +
          |hcE G (fun _ => lamt) U (fun J => ξ (bv (A ∪ J)))| := abs_add_le _ _
    _ ≤ (∑ z : V, |hcE G (fun _ => lamt) U
            (fun J => c z (bv (A ∪ J)) * SCProb.hbRes μ z (bv (A ∪ J)))|) + ε :=
          add_le_add (abs_sum_le_sum_abs _ _) hxi_bd
    _ ≤ ε + lamc d * t * ∑ z : V, L z + ∑ z ∈ A, L z := by linarith

end CritFPTAS.SCLevelsN1518.N
