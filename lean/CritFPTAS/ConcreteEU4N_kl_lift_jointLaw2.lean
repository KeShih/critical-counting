import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.SCB26Final
import CritFPTAS.snprobFinal

/-! # ConcreteEU4 node proof: `kl_lift_jointLaw2` (KL data processing + `P.S` product lift + `fcCut` locality) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (bbOf bv apreY)
open CritFPTAS.SC.Phi
open CritFPTAS.AH

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Log-sum inequality on one finite fiber: `(Σ a) log((Σ a)/(Σ b)) ≤ Σ a log(a/b)` (`SCProb.mul_log_div_ge`). -/
private lemma fiber_log_sum {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hac : ∀ x, b x = 0 → a x = 0) :
    (∑ x, a x) * Real.log ((∑ x, a x) / (∑ x, b x)) ≤
      ∑ x, a x * Real.log (a x / b x) := by
  set A := ∑ x, a x
  set B := ∑ x, b x
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => ha x
  have hB0 : 0 ≤ B := sum_nonneg fun x _ => hb x
  rcases hA0.eq_or_lt with hA | hApos
  · have ha0 : ∀ x, a x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg (fun y _ => ha y)).1 hA.symm x (mem_univ x)
    rw [← hA, zero_mul]
    exact le_of_eq (sum_eq_zero fun x _ => by rw [ha0 x, zero_mul]).symm
  · have hBpos : 0 < B := by
      rcases hB0.eq_or_lt with hB | hBpos
      · have hb0 : ∀ x, b x = 0 := fun x =>
          (sum_eq_zero_iff_of_nonneg (fun y _ => hb y)).1 hB.symm x (mem_univ x)
        have ha0 : A = 0 := sum_eq_zero fun x _ => hac x (hb0 x)
        linarith
      · exact hBpos
    have hpt : ∀ x, a x - (A / B) * b x ≤
        a x * Real.log (a x / b x) - a x * Real.log (A / B) := by
      intro x
      have h1 := SCProb.mul_log_div_ge (ha x) (mul_nonneg (div_nonneg hApos.le hBpos.le) (hb x))
        (fun h => by
          rcases mul_eq_zero.1 h with hq | hbx
          · exact absurd hq (div_pos hApos hBpos).ne'
          · exact hac x hbx)
      rcases (ha x).eq_or_lt with hax | haxpos
      · rw [← hax] at h1 ⊢; simpa using h1
      · have hbxpos : 0 < b x := by
          rcases (hb x).eq_or_lt with hbx | hbxpos
          · exact absurd (hac x hbx.symm) haxpos.ne'
          · exact hbxpos
        have hlog : Real.log (a x / ((A / B) * b x)) =
            Real.log (a x / b x) - Real.log (A / B) := by
          rw [show a x / ((A / B) * b x) = (a x / b x) / (A / B) by field_simp,
            Real.log_div (div_pos haxpos hbxpos).ne' (div_pos hApos hBpos).ne']
        rw [hlog, mul_sub] at h1
        exact h1
    have hsum := sum_le_sum fun x (_ : x ∈ univ) => hpt x
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul] at hsum
    have hzero : A - A / B * B = 0 := by field_simp [hBpos.ne']; ring
    change A - A / B * B ≤ (∑ x, a x * Real.log (a x / b x)) - A * Real.log (A / B) at hsum
    linarith

private lemma isIndep_GS_split (P : DirectedProblem V d) (I : Finset V) :
    IsIndep P.GS I ↔ IsIndep P.G (I ∩ P.S) := by
  unfold IsIndep DirectedProblem.GS
  constructor
  · intro h u hu v hv hadj
    exact h u (mem_inter.1 hu).1 v (mem_inter.1 hv).1 ⟨hadj, (mem_inter.1 hu).2, (mem_inter.1 hv).2⟩
  · intro h u hu v hv hadj
    exact h u (mem_inter.2 ⟨hu, hadj.2.1⟩) v (mem_inter.2 ⟨hv, hadj.2.2⟩) hadj.1

private def occBvEquiv (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := SCProb.occSet
  invFun := bv
  left_inv σ := by funext z; simp [SCProb.occSet, bv]
  right_inv I := by ext z; simp [SCProb.occSet, bv]

private lemma sum_occSet (g : Finset V → ℝ) :
    ∑ σ : V → Bool, g (SCProb.occSet σ) = ∑ I : Finset V, g I :=
  Fintype.sum_equiv (occBvEquiv V) _ _ fun _ => rfl

private lemma restrictS4_occSet_inter (S : Finset V) (σ : V → Bool) :
    ConcreteD4.restrictS4 S σ = bv (SCProb.occSet σ ∩ S) := by
  funext u
  unfold ConcreteD4.restrictS4 bv SCProb.occSet
  by_cases hu : u ∈ S <;> simp [hu]

private lemma sum_finset_split (S : Finset V) (g : Finset V → Finset V → ℝ) :
    ∑ I : Finset V, g (I ∩ S) (I \ S) =
      ∑ J ∈ S.powerset, ∑ K ∈ Sᶜ.powerset, g J K := by
  rw [← sum_product']
  refine Finset.sum_bij' (fun I _ => (I ∩ S, I \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩
  · intro _ _; exact mem_univ _
  · intro I _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact hx1
        · exact absurd hxS (mem_compl.1 (hp.2 hx2))
      · intro hx1; exact ⟨Or.inl hx1, hp.1 hx1⟩
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact absurd (hp.1 hx1) hxS
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, mem_compl.1 (hp.2 hx2)⟩
  · intro _ _; rfl

/-- Exact factorization of `SCCutsPre.muC P.GS d` across `P.S` and `P.Sᶜ`. -/
private lemma muC_GS_factor (hd : 2 ≤ d) (P : DirectedProblem V d) (σ : V → Bool) :
    SCCutsPre.muC P.GS d σ =
      Hid2.spinLaw P (SCProb.occSet σ ∩ P.S) *
        (lamc d ^ (SCProb.occSet σ \ P.S).card / ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card) := by
  have hlam : 0 < lamc d := lamc_pos hd
  set Cout := ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card
  have hCout : 0 < Cout := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle := single_le_sum (f := fun K : Finset V => lamc d ^ K.card)
      (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hZpos : 0 < Z P.G (lamc d) P.S := Z_pos hlam.le P.S
  have hwt : ∀ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      (if SCProb.occSet τ ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (SCProb.occSet τ ∩ P.S).card else 0) *
        lamc d ^ (SCProb.occSet τ \ P.S).card := by
    intro τ
    set I := SCProb.occSet τ
    have hcard : I.card = (I ∩ P.S).card + (I \ P.S).card := by
      have hdisj : Disjoint (I ∩ P.S) (I \ P.S) :=
        disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
      have hunion : (I ∩ P.S) ∪ (I \ P.S) = I := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]
        by_cases hx : x ∈ P.S <;> simp [hx]
      rw [← card_union_of_disjoint hdisj, hunion]
    have hind : IsIndep P.GS I ↔ I ∩ P.S ∈ indepSets P.G P.S := by
      rw [isIndep_GS_split P I]
      simp [indepSets, inter_subset_right]
    unfold SCProb.hcWeight
    simp only [Finset.prod_const]
    by_cases h1 : IsIndep P.GS I
    · rw [if_pos h1, if_pos (hind.1 h1), hcard, pow_add]
    · rw [if_neg h1, if_neg (mt hind.2 h1), zero_mul]
  have hden : ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      Z P.G (lamc d) P.S * Cout := by
    simp_rw [hwt]
    rw [sum_occSet (fun I : Finset V =>
      (if I ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (I ∩ P.S).card else 0) *
        lamc d ^ (I \ P.S).card)]
    rw [sum_finset_split P.S (fun J K => (if J ∈ indepSets P.G P.S then lamc d ^ J.card else 0) * lamc d ^ K.card)]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext J; simp [indepSets]
  unfold SCCutsPre.muC SCProb.hcMu Hid2.spinLaw AH.gibbsW
  rw [hwt σ, hden]
  split_ifs
  · field_simp [hZpos.ne', hCout.ne']
  · simp

/-! ### `P.S`-locality of `fcCut` on promoted subtrees of any `RowOK` cut -/

private lemma condE_congr_on (μ : (V → Bool) → ℝ) (B : Finset V) (f : (V → Bool) → ℝ)
    {σ σ' : V → Bool} (h : ∀ z ∈ B, σ z = σ' z) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ B f σ' := by
  unfold SCCutsPre.condE
  congr 1 <;> refine sum_congr rfl fun τ _ => by
    have hiff : (∀ z ∈ B, τ z = σ z) ↔ (∀ z ∈ B, τ z = σ' z) :=
      ⟨fun h1 z hz => (h1 z hz).trans (h z hz), fun h1 z hz => (h1 z hz).trans (h z hz).symm⟩
    simp only [hiff]

private lemma cut_lab_mem_S (P : DirectedProblem V d) {a x : V} {T : SCCutsPre.Cut V d}
    (hadj : P.GS.Adj a x) (hcut : SCCutsPre.IsCut P.GS d x (some a) T) :
    ∀ γ ∈ T.S ∪ T.P, T.lab γ ∈ P.S := by
  intro γ hγ
  by_cases hnil : γ = []
  · subst hnil; rw [hcut.root_lab]; exact hadj.2.2
  · exact (hcut.adj γ hγ hnil).2.2

private lemma treeU_append_mem (T : SCCutsPre.Cut V d) (u : SCLevels.Wd d) (r : ℕ) :
    ∀ δ ∈ (SCLevels.treeU T u r).S ∪ (SCLevels.treeU T u r).P, u ++ δ ∈ T.S ∪ T.P := by
  intro δ hδ
  simp only [SCLevels.treeU, SCLevels.subCut, SCLevels.truncCut, mem_union, mem_image,
    mem_filter] at hδ
  rcases hδ with ⟨γ, ⟨⟨hS, _⟩, hpref⟩, rfl⟩ | ⟨γ, ⟨hP | hS, hpref⟩, rfl⟩
  · obtain ⟨t', rfl⟩ := hpref; simp [mem_union, hS]
  · obtain ⟨t', rfl⟩ := hpref; simp [mem_union, hP.1]
  · obtain ⟨t', rfl⟩ := hpref; simp [mem_union, hS.1]

private lemma treeP_append_mem (T : SCCutsPre.Cut V d) (u : SCLevels.Wd d) (pm : V → V → Bool) (r : ℕ)
    (hpar : ∀ γ ∈ T.S ∪ T.P, γ ≠ [] → γ.dropLast ∈ T.S) :
    ∀ δ ∈ (SCLevels.treeP T u pm r).S ∪ (SCLevels.treeP T u pm r).P, u ++ δ ∈ T.S ∪ T.P := by
  intro δ hδ
  simp only [SCLevels.treeP, SCLevels.promCut, mem_union, mem_filter] at hδ
  rcases hδ with ⟨hS, _⟩ | (⟨hP, _⟩ | ⟨hprom, _⟩)
  · exact treeU_append_mem T u r δ (mem_union.2 (Or.inl hS))
  · exact treeU_append_mem T u r δ (mem_union.2 (Or.inr hP))
  · simp only [SCLevels.promPar, mem_image, mem_filter] at hprom
    obtain ⟨γ, ⟨hγP, hγne, _⟩, rfl⟩ := hprom
    have hmem := treeU_append_mem T u r γ (mem_union.2 (Or.inr hγP))
    have hne : u ++ γ ≠ [] := fun h => hγne (List.append_eq_nil_iff.1 h).2
    have hdrop : (u ++ γ).dropLast = u ++ γ.dropLast :=
      List.dropLast_append_of_ne_nil hγne
    rw [← hdrop]
    exact mem_union.2 (Or.inl (hpar (u ++ γ) hmem hne))

end Helpers

/-- **Node 4 (`kl_lift_jointLaw2`)**: KL data processing (`jointLaw2 → spinLaw → muC`) for `P.S`-local
observables, plus `P.S`-locality of `fcCut` on promoted subtrees of any `RowOK` cut. -/
theorem kl_lift_jointLaw2_proof {d : ℕ} (hd : 2 ≤ d) : KLLiftJointLaw2Stmt d := by
  refine ⟨?_, ?_⟩
  · intro V _ _ K P X τ ν hν
    have hlam : 0 < lamc d := lamc_pos hd
    set Cout := ∑ K' ∈ P.Sᶜ.powerset, lamc d ^ K'.card
    have hCout : 0 < Cout := by
      have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
      have hle := single_le_sum (f := fun K' : Finset V => lamc d ^ K'.card)
        (fun K' _ => pow_nonneg hlam.le _) h0
      simp only [card_empty, pow_zero] at hle
      linarith
    have hCout_sum : ∑ K' ∈ P.Sᶜ.powerset, lamc d ^ K'.card / Cout = 1 := by
      rw [← sum_div, div_self hCout.ne']
    obtain ⟨hjp, hcol, _⟩ := SCB26.N.jointLaw2_facts hd V K P X τ
    let ν₂ : Finset V → ℝ := fun J => ∑ σ : Finset V, ν (σ, J)
    have hν2_nonneg : ∀ J, 0 ≤ ν₂ J := fun J => sum_nonneg fun σ _ => hν.1 (σ, J)
    have hν2_sum : ∑ J : Finset V, ν₂ J = 1 := by
      dsimp [ν₂]
      rw [sum_comm, ← Fintype.sum_prod_type]
      exact hν.2.1
    have hν2_ac : ∀ J, Hid2.spinLaw P J = 0 → ν₂ J = 0 := by
      intro J hJ
      rw [← hcol J] at hJ
      have hall : ∀ σ, SCB26.jointLaw2 K P X τ (σ, J) = 0 := fun σ =>
        (sum_eq_zero_iff_of_nonneg (fun s _ => hjp.1 (s, J))).1 hJ σ (mem_univ σ)
      exact sum_eq_zero fun σ _ => hν.2.2 (σ, J) (hall σ)
    have hν2_outside : ∀ J : Finset V, ¬ J ⊆ P.S → ν₂ J = 0 := by
      intro J hsub
      apply hν2_ac J
      have hnot : J ∉ indepSets P.G P.S := fun hmem => hsub (mem_powerset.1 (mem_filter.1 hmem).1)
      unfold Hid2.spinLaw
      rw [if_neg hnot]
    have hkl_dp : SCProb.kl ν₂ (Hid2.spinLaw P) ≤ SCProb.kl ν (SCB26.jointLaw2 K P X τ) := by
      unfold SCProb.kl
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_le_sum fun J _ => ?_
      rw [← hcol J]
      exact fiber_log_sum (fun σ => ν (σ, J)) (fun σ => SCB26.jointLaw2 K P X τ (σ, J))
        (fun σ => hν.1 (σ, J)) (fun σ => hjp.1 (σ, J)) (fun σ h0 => hν.2.2 (σ, J) h0)
    let νB : (V → Bool) → ℝ := fun σ =>
      ν₂ (SCProb.occSet σ ∩ P.S) * (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout)
    have hνB_nonneg : ∀ σ, 0 ≤ νB σ := fun σ =>
      mul_nonneg (hν2_nonneg _) (div_nonneg (pow_nonneg hlam.le _) hCout.le)
    have hνB_ac : ∀ σ, SCCutsPre.muC P.GS d σ = 0 → νB σ = 0 := by
      intro σ h0
      rw [muC_GS_factor hd P σ] at h0
      have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
        div_pos (pow_pos hlam _) hCout
      rcases mul_eq_zero.1 h0 with hsp | hq
      · simp [νB, hν2_ac _ hsp]
      · exact absurd hq hpos.ne'
    have hsum_P_pow : ∀ g : Finset V → ℝ, (∀ J, ¬ J ⊆ P.S → g J = 0) →
        ∑ J ∈ P.S.powerset, g J = ∑ J : Finset V, g J := fun g hg =>
      sum_subset (subset_univ _) fun J _ hJ => hg J (fun hsub => hJ (mem_powerset.2 hsub))
    have hνB_sum : ∑ σ : V → Bool, νB σ = 1 := by
      rw [sum_occSet (fun I : Finset V => ν₂ (I ∩ P.S) * (lamc d ^ (I \ P.S).card / Cout))]
      rw [sum_finset_split P.S (fun J K' => ν₂ J * (lamc d ^ K'.card / Cout))]
      simp_rw [← mul_sum, hCout_sum, mul_one]
      rw [hsum_P_pow ν₂ hν2_outside, hν2_sum]
    have hkl_lift : SCProb.kl νB (SCCutsPre.muC P.GS d) = SCProb.kl ν₂ (Hid2.spinLaw P) := by
      unfold SCProb.kl
      have hterm : ∀ σ : V → Bool,
          νB σ * Real.log (νB σ / SCCutsPre.muC P.GS d σ) =
            (ν₂ (SCProb.occSet σ ∩ P.S) * Real.log (ν₂ (SCProb.occSet σ ∩ P.S) /
              Hid2.spinLaw P (SCProb.occSet σ ∩ P.S))) *
            (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := by
        intro σ
        rw [muC_GS_factor hd P σ]
        dsimp [νB]
        have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
          div_pos (pow_pos hlam _) hCout
        rw [mul_div_mul_right _ _ hpos.ne']
        ring
      simp_rw [hterm]
      rw [sum_occSet (fun I : Finset V =>
        (ν₂ (I ∩ P.S) * Real.log (ν₂ (I ∩ P.S) / Hid2.spinLaw P (I ∩ P.S))) *
          (lamc d ^ (I \ P.S).card / Cout))]
      rw [sum_finset_split P.S (fun J K' =>
        (ν₂ J * Real.log (ν₂ J / Hid2.spinLaw P J)) * (lamc d ^ K'.card / Cout))]
      simp_rw [← mul_sum, hCout_sum, mul_one]
      exact hsum_P_pow (fun J => ν₂ J * Real.log (ν₂ J / Hid2.spinLaw P J))
        (fun J hsub => by rw [hν2_outside J hsub, zero_mul])
    refine ⟨νB, ⟨hνB_nonneg, hνB_sum, hνB_ac⟩, hkl_lift.le.trans hkl_dp, ?_⟩
    intro f hf
    have hfloc : ∀ σ : V → Bool, f σ = f (bv (SCProb.occSet σ ∩ P.S)) := fun σ => by
      rw [hf σ, restrictS4_occSet_inter]
    have hrhs : ∑ σ : V → Bool, νB σ * f σ = ∑ J : Finset V, ν₂ J * f (bv J) := by
      have heq : ∀ σ : V → Bool, νB σ * f σ =
          (ν₂ (SCProb.occSet σ ∩ P.S) * f (bv (SCProb.occSet σ ∩ P.S))) *
            (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := fun σ => by
        rw [hfloc σ]; dsimp [νB]; ring
      simp_rw [heq]
      rw [sum_occSet (fun I : Finset V => (ν₂ (I ∩ P.S) * f (bv (I ∩ P.S))) *
        (lamc d ^ (I \ P.S).card / Cout))]
      rw [sum_finset_split P.S (fun J K' => (ν₂ J * f (bv J)) * (lamc d ^ K'.card / Cout))]
      simp_rw [← mul_sum, hCout_sum, mul_one]
      exact hsum_P_pow (fun J => ν₂ J * f (bv J)) (fun J hsub => by rw [hν2_outside J hsub, zero_mul])
    rw [hrhs, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun J _ => ?_
    dsimp [ν₂]; rw [sum_mul]
  · intro V _ _ t P w ι K Cadm CB g F i hrow u hu r σ
    have ha : apreY (bbOf P w) F i u ∈ P.S := by
      unfold apreY
      split_ifs with hnil
      · exact hrow.adj.2.1
      · exact cut_lab_mem_S P hrow.adj hrow.adm.cut u.dropLast
          (mem_union.2 (Or.inl (hrow.adm.cut.par_mem u (mem_union.2 (Or.inl hu)) hnil)))
    have hB : ∀ z ∈ SCCutsPre.bdry d (SCLevels.treeP (F.T i) u (F.pm i) r), z ∈ P.S := by
      intro z hz
      simp only [SCCutsPre.bdry, mem_image] at hz
      obtain ⟨δ, hδP, rfl⟩ := hz
      have hlab : (SCLevels.treeP (F.T i) u (F.pm i) r).lab δ = (F.T i).lab (u ++ δ) := rfl
      rw [hlab]
      exact cut_lab_mem_S P hrow.adj hrow.adm.cut (u ++ δ)
        (treeP_append_mem (F.T i) u (F.pm i) r hrow.adm.cut.par_mem δ (mem_union.2 (Or.inr hδP)))
    unfold SCLevels.fcCut
    refine condE_congr_on _ _ _ fun z hz => ?_
    have hzS : z ∈ P.S := by
      rcases mem_insert.1 hz with rfl | hzB
      · exact ha
      · exact hB z hzB
    by_cases hza : z = apreY (bbOf P w) F i u
    · subst hza; simp
    · simp [Function.update, hza, ConcreteD4.restrictS4, hzS]

end CritFPTAS.ConcreteEU4.N
