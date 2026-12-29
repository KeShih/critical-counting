import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCPositiveFinal
import CritFPTAS.SCCutsPreN_p9_norm

/-!
# SC-OVERLAP node `N.d2`: proof of `N.d2_proof` (frozen type `D2Stmt`)

Proves `N.d2_proof` (`proof/overlap.md:25-40`, frozen `D2Stmt` at `SCOverlapDefs.lean:144`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `condE` is invariant under rescaling the measure by a nonzero constant on the matching fibre. -/
lemma condE_congr_scale {μ μ' : (V → Bool) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (B : Finset V) (σ : V → Bool) (f : (V → Bool) → ℝ)
    (h : ∀ τ, (∀ w ∈ B, τ w = σ w) → μ τ = c * μ' τ) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ' B f σ := by
  unfold SCCutsPre.condE
  have hnum : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ * f τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ * f τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]; ring
    · ring
  have hden : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]
    · ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- `hcWeight` of the all-vacant configuration is `1`. -/
lemma hcWeight_bot (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  unfold SCProb.hcWeight SCProb.occSet
  have : (univ.filter (fun z : V => (fun _ : V => (false : Bool)) z = true)) = ∅ := by
    ext z; simp
  rw [this]
  have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (by simp)
  simp [hind]

/-- The hard-core partition function is positive when all activities are nonnegative. -/
lemma hcZ_pos (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := by
    intro τ
    unfold SCProb.hcWeight
    split_ifs with h
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_refl 0
  have h1 : SCProb.hcWeight G lam (fun _ => false) = 1 := hcWeight_bot G lam
  calc (0 : ℝ) < 1 := one_pos
    _ = SCProb.hcWeight G lam (fun _ => false) := h1.symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ := Finset.single_le_sum (fun τ _ => h0 τ) (Finset.mem_univ _)

/-- Setting a vacant site's activity to `0` preserves `hcWeight` on configurations vacant there. -/
lemma hcWeight_update_of_false {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℝ) (z : V) (τ : V → Bool) (hτz : τ z = false) :
    SCProb.hcWeight G lam τ = SCProb.hcWeight G (Function.update lam z 0) τ := by
  unfold SCProb.hcWeight
  have hz : z ∉ SCProb.occSet τ := by
    unfold SCProb.occSet; simp [hτz]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  have : w ≠ z := by rintro rfl; exact hz hw
  rw [Function.update_of_ne this 0 lam]

/-- Conditioning `hcMu` on a vacant site is insensitive to resetting its activity to `0`. -/
lemma condE_hcMu_update_vacant {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (z : V) (B : Finset V) (hz : z ∈ B)
    (σ : V → Bool) (hσz : σ z = false) (f : (V → Bool) → ℝ) :
    SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
      SCCutsPre.condE (SCProb.hcMu G (Function.update lam z 0)) B f σ := by
  set lam' := Function.update lam z 0 with hlam'def
  have hlam'0 : ∀ v, 0 ≤ lam' v := by
    intro v
    rcases eq_or_ne v z with rfl | hv
    · rw [hlam'def]; simp
    · rw [hlam'def, Function.update_of_ne hv 0 lam]; exact hlam v
  set Z := ∑ τ, SCProb.hcWeight G lam τ with hZdef
  set Z' := ∑ τ, SCProb.hcWeight G lam' τ with hZ'def
  have hZpos : 0 < Z := hcZ_pos G hlam
  have hZ'pos : 0 < Z' := hcZ_pos G hlam'0
  apply condE_congr_scale (c := Z' / Z) (by positivity) B σ f
  intro τ hτ
  have hτz : τ z = false := by rw [← hσz]; exact hτ z hz
  have hw : SCProb.hcWeight G lam τ = SCProb.hcWeight G lam' τ :=
    hcWeight_update_of_false G lam z τ hτz
  show SCProb.hcMu G lam τ = Z' / Z * SCProb.hcMu G lam' τ
  unfold SCProb.hcMu
  rw [← hZdef, ← hZ'def, hw]
  field_simp

/-- `occSet` of a configuration reset to vacant at `z` is `occSet` minus `z`. -/
lemma occSet_update_false {V : Type*} [Fintype V] [DecidableEq V] (σ : V → Bool) (z : V) :
    SCProb.occSet (Function.update σ z false) = (SCProb.occSet σ).erase z := by
  ext w
  unfold SCProb.occSet
  by_cases hw : w = z
  · subst hw; simp
  · simp [hw]

/-- Independence passes to subsets. -/
lemma isIndep_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S S' : Finset V} (hsub : S' ⊆ S) (h : IsIndep G S) : IsIndep G S' :=
  fun x hx y hy => h x (hsub hx) y (hsub hy)

/-- Erasing `z` from a positively-weighted configuration preserves positivity at `update lam z 0`. -/
lemma hcWeight_update_pos_of_erase {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (z : V) (τ : V → Bool)
    (hpos : 0 < SCProb.hcWeight G lam τ) :
    0 < SCProb.hcWeight G (Function.update lam z 0) (Function.update τ z false) := by
  set lam' := Function.update lam z 0 with hlam'def
  have hind : IsIndep G (SCProb.occSet τ) := by
    by_contra h
    unfold SCProb.hcWeight at hpos
    rw [if_neg h] at hpos
    exact lt_irrefl 0 hpos
  have heq : SCProb.occSet (Function.update τ z false) = (SCProb.occSet τ).erase z :=
    occSet_update_false τ z
  have hind' : IsIndep G (SCProb.occSet (Function.update τ z false)) := by
    rw [heq]; exact isIndep_mono G (Finset.erase_subset z _) hind
  unfold SCProb.hcWeight
  rw [if_pos hind']
  refine Finset.prod_pos fun w hw => ?_
  rw [heq] at hw
  have hwz : w ≠ z := (Finset.mem_erase.1 hw).1
  have hwτ : w ∈ SCProb.occSet τ := (Finset.mem_erase.1 hw).2
  have hlamw : lam' w = lam w := by
    rw [hlam'def, Function.update_of_ne hwz]
  rw [hlamw]
  by_contra hle
  push Not at hle
  have hw0 : lam w = 0 := le_antisymm hle (hlam w)
  unfold SCProb.hcWeight at hpos
  rw [if_pos hind] at hpos
  have hz0 : ∏ v ∈ SCProb.occSet τ, lam v = 0 := Finset.prod_eq_zero hwτ hw0
  rw [hz0] at hpos
  exact lt_irrefl 0 hpos

/-- Inserting a `μ`-a.s. vacant site matched by `σ` into `condE`'s conditioning set is a no-op. -/
lemma condE_insert_forced_vacant {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (z : V) (B : Finset V) (hforce : ∀ τ, μ τ ≠ 0 → τ z = false) (σ : V → Bool)
    (hσz : σ z = false) (f : (V → Bool) → ℝ) :
    SCCutsPre.condE μ (insert z B) f σ = SCCutsPre.condE μ B f σ := by
  unfold SCCutsPre.condE
  have key : ∀ (g : (V → Bool) → ℝ), (∀ τ, μ τ = 0 → g τ = 0) →
      (∑ τ, if (∀ w ∈ insert z B, τ w = σ w) then g τ else 0) =
        ∑ τ, if (∀ w ∈ B, τ w = σ w) then g τ else 0 := by
    intro g hg
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hμ : μ τ = 0
    · by_cases hins : ∀ w ∈ insert z B, τ w = σ w
      · by_cases hB : ∀ w ∈ B, τ w = σ w
        · rw [if_pos hins, if_pos hB]
        · rw [if_pos hins, if_neg hB, hg τ hμ]
      · by_cases hB : ∀ w ∈ B, τ w = σ w
        · rw [if_neg hins, if_pos hB, hg τ hμ]
        · rw [if_neg hins, if_neg hB]
    · have hτz : τ z = false := hforce τ hμ
      by_cases hB : ∀ w ∈ B, τ w = σ w
      · have hins : ∀ w ∈ insert z B, τ w = σ w := by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · rw [hτz, hσz]
          · exact hB w hw'
        rw [if_pos hins, if_pos hB]
      · have hins : ¬ ∀ w ∈ insert z B, τ w = σ w := fun h =>
          hB fun w hw => h w (Finset.mem_insert_of_mem hw)
        rw [if_neg hins, if_neg hB]
  rw [key (fun τ => μ τ * f τ) (fun τ h => by rw [h]; ring), key μ (fun _ h => h)]

/-- `tval` rewritten via `CutMarkovStmt` as a tree prediction at `update lam t.tl 0` (overlap.md:20). -/
lemma tval_eq_predObs {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCM : SCCutsPre.CutMarkovStmt d) (lam : V → ℝ)
    (hlam : SCPositive.IsSubcrit d lam) {c3 C3 Cbias : ℝ} {Kt : ℕ} (t : Tst V d)
    (hTst : TstOK G d lam c3 C3 Cbias Kt t) (σ : V → Bool) (hpos : 0 < SCProb.hcMu G lam σ) :
    tval (SCProb.hcMu G lam) t σ = (d : ℝ)⁻¹ -
      SCHeat.predObs t.br.S t.br.P t.br.lab
        (fun γ => Function.update lam t.tl 0 (t.br.lab γ)) (Function.update σ t.tl false)
        1 (fun _ : Fin (d + 1) => (0 : ℝ)) := by
  set lam' := Function.update lam t.tl 0 with hlam'def
  set μ := SCProb.hcMu G lam with hμdef
  set μ' := SCProb.hcMu G lam' with hμ'def
  set σ' := Function.update σ t.tl false with hσ'def
  have hσ'tl : σ' t.tl = false := by rw [hσ'def]; simp
  have step1 : SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ' =
      SCCutsPre.condE μ' (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ' := by
    have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
    exact condE_hcMu_update_vacant G lam hlam0 t.tl (insert t.tl (SCCutsPre.bdry d t.br))
      (Finset.mem_insert_self _ _) σ' hσ'tl (SCCutsPre.occB t.hd)
  have hforce : ∀ τ, μ' τ ≠ 0 → τ t.tl = false := by
    intro τ hτ
    by_contra hττ
    push Not at hττ
    apply hτ
    have htlocc : t.tl ∈ SCProb.occSet τ := by unfold SCProb.occSet; simpa using hττ
    have hw0 : SCProb.hcWeight G lam' τ = 0 := by
      unfold SCProb.hcWeight
      split_ifs with hind
      · have : lam' t.tl = 0 := by rw [hlam'def]; simp
        exact Finset.prod_eq_zero htlocc this
      · rfl
    rw [hμ'def]; unfold SCProb.hcMu; rw [hw0]; simp
  have step2 : SCCutsPre.condE μ' (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ' =
      SCCutsPre.condE μ' (SCCutsPre.bdry d t.br) (SCCutsPre.occB t.hd) σ' :=
    condE_insert_forced_vacant μ' t.tl (SCCutsPre.bdry d t.br) hforce σ' hσ'tl (SCCutsPre.occB t.hd)
  have hlam'0 : ∀ v, 0 ≤ lam' v := by
    intro v
    rcases eq_or_ne v t.tl with rfl | hv
    · rw [hlam'def]; simp
    · rw [hlam'def, Function.update_of_ne hv 0 lam]; exact (hlam v).1
  have hcrit' : ∀ γ ∈ t.br.S, 0 < lam' (t.br.lab γ) := by
    intro γ hγ
    have hne : t.br.lab γ ≠ t.tl := hTst.cut.pre_out t.tl rfl γ hγ
    rw [hlam'def, Function.update_of_ne hne 0 lam, hTst.crit γ hγ]
    exact lamc_pos hd
  have hvac' : ∀ b, (some t.tl : Option V) = some b → lam' b = 0 := by
    intro b hb
    have hbe : t.tl = b := by injection hb
    rw [← hbe, hlam'def]; simp
  have hwsupp : ∀ k : Fin (d + 1), (fun _ : Fin (d + 1) => (0 : ℝ)) k ≠ 0 → [k] ∈ t.br.S := by
    intro k hk; exact absurd rfl hk
  have hmass' : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d t.br, τ z = σ' z) then μ' τ else 0) := by
    have hwtτ : 0 < SCProb.hcWeight G lam σ := by
      have hZ : 0 < ∑ τ, SCProb.hcWeight G lam τ := hcZ_pos G (fun v => (hlam v).1)
      have := hpos
      rw [hμdef] at this; unfold SCProb.hcMu at this
      by_contra hle
      push Not at hle
      have hle0 : SCProb.hcWeight G lam σ ≤ 0 := hle
      have : SCProb.hcWeight G lam σ / ∑ τ, SCProb.hcWeight G lam τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle0 hZ.le
      linarith
    have hσ'pos : 0 < SCProb.hcWeight G lam' σ' :=
      hcWeight_update_pos_of_erase G lam (fun v => (hlam v).1) t.tl σ hwtτ
    have hZ'pos : 0 < ∑ τ, SCProb.hcWeight G lam' τ := hcZ_pos G hlam'0
    have hμ'σ'pos : 0 < μ' σ' := by rw [hμ'def]; unfold SCProb.hcMu; positivity
    set g : (V → Bool) → ℝ := fun τ => if (∀ z ∈ SCCutsPre.bdry d t.br, τ z = σ' z) then μ' τ else 0
      with hgdef
    have hg0 : ∀ τ, (0 : ℝ) ≤ g τ := by
      intro τ
      rw [hgdef]
      dsimp only
      by_cases h : ∀ z ∈ SCCutsPre.bdry d t.br, τ z = σ' z
      · rw [if_pos h]
        exact SCPositive.hcMu_nonneg G hlam'0 τ
      · rw [if_neg h]
    have hgσ' : g σ' = μ' σ' := by rw [hgdef]; simp
    calc (0 : ℝ) < μ' σ' := hμ'σ'pos
      _ = g σ' := hgσ'.symm
      _ ≤ ∑ τ, g τ := Finset.single_le_sum (fun τ _ => hg0 τ) (Finset.mem_univ _)
  have hCMapp := hCM V G lam' hlam'0 t.hd (some t.tl) t.br hTst.cut hcrit' hvac'
    0 1 (fun _ : Fin (d + 1) => (0 : ℝ)) hwsupp σ' hmass'
  have hrow : SCCutsPre.rowObs t.br (0 : ℝ) 1 (fun _ : Fin (d + 1) => (0 : ℝ)) =
      SCCutsPre.occB t.hd := by
    funext τ
    unfold SCCutsPre.rowObs
    rw [hTst.cut.root_lab]
    simp
  unfold SCCutsPre.Mcut at hCMapp
  rw [hrow] at hCMapp
  have step3 : SCCutsPre.condE μ' (SCCutsPre.bdry d t.br) (SCCutsPre.occB t.hd) σ' =
      SCHeat.predObs t.br.S t.br.P t.br.lab (fun γ => lam' (t.br.lab γ)) σ' 1
        (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    rw [hCMapp]; ring
  show (d : ℝ)⁻¹ - SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br))
    (SCCutsPre.occB t.hd) (Function.update σ t.tl false) = _
  rw [← hσ'def, step1, step2, step3]

end helpers

/-! ## Single-test flip bound from `SCHeat.heat_H13_eps` (overlap.md:29-30) -/

section h13_bridge

/-- Padded critical-regular pinned tree for a test's branch `t.br` (overlap.md:20-23). -/
lemma tstOK_padded_tree {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lam : V → ℝ} {c3 C3 Cbias : ℝ} {Kt : ℕ} {t : Tst V d}
    (hTst : TstOK G d lam c3 C3 Cbias Kt t) :
    ∃ (P' : Finset (List (Fin (d + 1)))) (lab' : List (Fin (d + 1)) → V ⊕ List (Fin (d + 1))),
      let lamT := fun γ => Function.update lam t.tl 0 (t.br.lab γ)
      SCHeat.PinTree d (lamc d) t.br.S P' lamT ∧
      SCHeat.IsBalanced (Kt : ℝ) t.br.S P' ∧
      SCHeat.MultBound (d + 1) P' lab' ∧
      SCHeat.IsCritReg d t.br.S P' lamT ∧
      (∀ x : V, P'.filter (fun γ => lab' γ = Sum.inl x) =
        t.br.P.filter (fun γ => t.br.lab γ = x)) ∧
      (∀ σ' : V → Bool,
        SCHeat.predObs t.br.S P' lab' lamT (fun z => Sum.elim σ' (fun _ => false) z)
          1 (fun _ : Fin (d + 1) => (0 : ℝ)) =
        SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ : Fin (d + 1) => (0 : ℝ))) := by
  let lam' := Function.update lam t.tl 0
  let lamT : List (Fin (d + 1)) → ℝ := fun γ => lam' (t.br.lab γ)
  have hlamT_crit : ∀ γ ∈ t.br.S, lamT γ = lamc d := fun γ hγ => by
    have hne : t.br.lab γ ≠ t.tl := hTst.cut.pre_out t.tl rfl γ hγ
    dsimp only [lamT, lam']
    rw [Function.update_of_ne hne 0 lam, hTst.crit γ hγ]
  -- Pad every missing slot of `v ∈ t.br.S` with a formal vacant leaf `v ++ [i]`.
  let used : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun v =>
    univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ t.br.S ∪ t.br.P)
  let avail : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun v => univ \ used v
  have hpad_ex : ∀ v, ∃ s ⊆ avail v, s.card = SCCutsPre.missing d (some t.tl) t.br v := by
    intro v
    apply Finset.exists_subset_card_eq
    have htot : (avail v).card + (used v).card = d + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used v))
      simpa [avail] using h1
    have hmiss : SCCutsPre.missing d (some t.tl) t.br v = d - (used v).card := by
      simp [SCCutsPre.missing, SCCutsPre.slotCount, SCCutsPre.kidCount, used]
    omega
  choose pad hpad_sub hpad_card using hpad_ex
  let Pvac : Finset (List (Fin (d + 1))) :=
    t.br.S.biUnion fun v => (pad v).image fun i => v ++ [i]
  let P' : Finset (List (Fin (d + 1))) := t.br.P ∪ Pvac
  let lab' : List (Fin (d + 1)) → V ⊕ List (Fin (d + 1)) := fun γ =>
    if γ ∈ t.br.P then Sum.inl (t.br.lab γ) else Sum.inr γ
  have hdisj_Pvac : Disjoint Pvac (t.br.S ∪ t.br.P) := by
    refine Finset.disjoint_left.2 fun γ hγ hSP => ?_
    rcases Finset.mem_biUnion.1 hγ with ⟨v, _, hvi⟩
    rcases Finset.mem_image.1 hvi with ⟨i, hi, rfl⟩
    have hav : i ∈ avail v := hpad_sub v hi
    have hnu : i ∉ used v := (Finset.mem_sdiff.1 hav).2
    exact hnu (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSP⟩)
  have hdisj_S_P' : Disjoint t.br.S P' := by
    refine Finset.disjoint_left.2 fun γ hS hP' => ?_
    rcases Finset.mem_union.1 hP' with hP | hV
    · exact Finset.disjoint_left.1 hTst.cut.disj hS hP
    · exact Finset.disjoint_left.1 hdisj_Pvac hV (Finset.mem_union_left _ hS)
  have hdisj_P_Pvac : Disjoint t.br.P Pvac := by
    refine Finset.disjoint_left.2 fun γ hP hV => ?_
    exact Finset.disjoint_left.1 hdisj_Pvac hV (Finset.mem_union_right _ hP)
  have hmem_Pvac_append : ∀ v i, v ++ [i] ∈ Pvac ↔ v ∈ t.br.S ∧ i ∈ pad v := by
    intro v i
    constructor
    · intro h
      rcases Finset.mem_biUnion.1 h with ⟨u, huS, hui⟩
      rcases Finset.mem_image.1 hui with ⟨j, hj, heq⟩
      have hpair := List.append_inj' heq (by simp)
      rcases hpair with ⟨rfl, hij⟩
      have : j = i := by simpa using hij
      subst this
      exact ⟨huS, hj⟩
    · rintro ⟨hvS, hi⟩
      exact Finset.mem_biUnion.2 ⟨v, hvS, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  have hkids_eq : ∀ v ∈ t.br.S,
      univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ t.br.S ∪ P') = used v ∪ pad v := by
    intro v hv
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P', Finset.mem_union, used]
    constructor
    · rintro (hS | hP | hV)
      · exact Or.inl (Or.inl hS)
      · exact Or.inl (Or.inr hP)
      · exact Or.inr ((hmem_Pvac_append v i).1 hV).2
    · rintro ((hS | hP) | hi)
      · exact Or.inl hS
      · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr ((hmem_Pvac_append v i).2 ⟨hv, hi⟩))
  have hkids_card : ∀ v ∈ t.br.S,
      (univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ t.br.S ∪ P')).card =
        (used v).card + (pad v).card := by
    intro v hv
    rw [hkids_eq v hv, Finset.card_union_of_disjoint]
    refine Finset.disjoint_left.2 fun i hu hp => ?_
    exact (Finset.mem_sdiff.1 (hpad_sub v hp)).2 hu
  have hPT_orig := SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hTst.cut
    (lamLo := lamc d) (lam := lam) (fun γ hγ => ⟨(hTst.crit γ hγ).ge, (hTst.crit γ hγ).le⟩)
  have hPT : SCHeat.PinTree d (lamc d) t.br.S P' lamT :=
    { root_mem := hTst.cut.root_mem
      card_le := by simp
      disj := hdisj_S_P'
      pin_par := fun γ hγ => by
        rcases Finset.mem_union.1 hγ with hP | hV
        · exact ⟨SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hTst.cut hP,
            hTst.cut.par_mem γ (Finset.mem_union_right _ hP)
              (SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hTst.cut hP)⟩
        · rcases Finset.mem_biUnion.1 hV with ⟨v, hvS, hvi⟩
          rcases Finset.mem_image.1 hvi with ⟨i, _, rfl⟩
          exact ⟨by simp, by simpa using hvS⟩
      branch := fun v hv => by
        by_cases hvS : v ∈ t.br.S
        · rw [hkids_card v hvS, hpad_card v]
          have hbr : (used v).card ≤ d := hPT_orig.branch v hv
          have hmiss : SCCutsPre.missing d (some t.tl) t.br v = d - (used v).card := by
            simp [SCCutsPre.missing, SCCutsPre.slotCount, SCCutsPre.kidCount, used]
          omega
        · have hemp : univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ t.br.S ∪ P') = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, P', Finset.mem_union]
            rintro (hS | hP | hV)
            · exact hvS (by simpa using hTst.cut.par_mem (v ++ [i]) (Finset.mem_union_left _ hS) (by simp))
            · exact hvS (by simpa using hTst.cut.par_mem (v ++ [i]) (Finset.mem_union_right _ hP) (by simp))
            · exact hvS ((hmem_Pvac_append v i).1 hV).1
          rw [hemp]; simp
      lam_lo := fun v hv => (hlamT_crit v hv).ge
      lam_hi := fun v hv => (hlamT_crit v hv).le }
  have hrel_mem : ∀ v ∈ t.br.S, ∀ γ ∈ P', v <+: γ →
      γ.length - v.length ∈ SCCutsPre.relDepths d (some t.tl) t.br v := by
    intro v hv γ hγ hpre
    rcases Finset.mem_union.1 hγ with hP | hV
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨hP, hpre⟩, rfl⟩)
    · rcases Finset.mem_biUnion.1 hV with ⟨u, huS, hui⟩
      rcases Finset.mem_image.1 hui with ⟨i, hi, rfl⟩
      have hvu : v <+: u := by
        rcases List.prefix_concat_iff.1 hpre with heq | hvu
        · exfalso
          rw [heq] at hv
          exact Finset.disjoint_left.1 hdisj_S_P' hv hγ
        · exact hvu
      have hmiss_pos : 0 < SCCutsPre.missing d (some t.tl) t.br u := by
        rw [← hpad_card u]
        exact Finset.card_pos.2 ⟨i, hi⟩
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨huS, hvu, hmiss_pos⟩, ?_⟩)
      simp
  have hbal : SCHeat.IsBalanced (Kt : ℝ) t.br.S P' := fun v hv γ hγ γ' hγ' hpre hpre' => by
    exact_mod_cast hTst.bal v hv _ (hrel_mem v hv γ hγ hpre) _ (hrel_mem v hv γ' hγ' hpre')
  have hfilt_inl : ∀ x : V,
      P'.filter (fun γ => lab' γ = Sum.inl x) = t.br.P.filter (fun γ => t.br.lab γ = x) := by
    intro x
    ext γ
    simp only [Finset.mem_filter, P', Finset.mem_union, lab']
    by_cases hP : γ ∈ t.br.P
    · simp [hP]
    · simp [hP]
  have hmult : SCHeat.MultBound (d + 1) P' lab' := by
    intro z
    cases z with
    | inl x =>
      rw [hfilt_inl x]
      exact SCCutsPre.N.p9_norm_aux.isCut_multBound hdeg hTst.cut x
    | inr δ =>
      have hsub : P'.filter (fun γ => lab' γ = Sum.inr δ) ⊆ {δ} := by
        intro γ hγ
        have hlab := (Finset.mem_filter.1 hγ).2
        by_cases hP : γ ∈ t.br.P
        · simp [lab', hP] at hlab
        · simp only [lab', if_neg hP, Sum.inr.injEq] at hlab
          exact Finset.mem_singleton.2 hlab
      exact (Finset.card_le_card hsub).trans (by simp)
  have hcrit : SCHeat.IsCritReg d t.br.S P' lamT := by
    refine ⟨fun v hv _ => hlamT_crit v hv, fun v hv => ?_⟩
    rw [hkids_card v hv, hpad_card v]
    have hmiss : SCCutsPre.missing d (some t.tl) t.br v = d - (used v).card := by
      simp [SCCutsPre.missing, SCCutsPre.slotCount, SCCutsPre.kidCount, used]
    omega
  have hpred_eq : ∀ σ' : V → Bool,
      SCHeat.predObs t.br.S P' lab' lamT (fun z => Sum.elim σ' (fun _ => false) z)
        1 (fun _ : Fin (d + 1) => (0 : ℝ)) =
      SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    intro σ'
    unfold SCHeat.predObs
    have hpinS : SCHeat.pinS t.br.S P' lab' (fun z => Sum.elim σ' (fun _ => false) z) =
        SCHeat.pinS t.br.S t.br.P t.br.lab σ' := by
      ext v
      simp only [SCHeat.pinS, Finset.mem_filter, P', Finset.mem_union]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h γ hγP hdrop
        have := h γ (Or.inl hγP) hdrop
        simpa [lab', hγP] using this
      · intro h γ hγ hdrop
        rcases hγ with hγP | hγV
        · simpa [lab', hγP] using h γ hγP hdrop
        · have hnotP : γ ∉ t.br.P := Finset.disjoint_right.1 hdisj_P_Pvac hγV
          simp [lab', hnotP]
    rw [hpinS]
  exact ⟨P', lab', hPT, hbal, hmult, hcrit, hfilt_inl, hpred_eq⟩

/-- Single-test flip bound from `SCHeat.heat_H13_eps` by padding missing slots with vacant pins
(overlap.md:29-30). -/
lemma tval_flipBound_of_h13 {d : ℕ} (hd : 2 ≤ d) (Kt : ℕ) (hKt : 1 ≤ Kt) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C13 : ℝ, 0 ≤ C13 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → SCCutsPre.CutMarkovStmt d →
        ∀ (lam : V → ℝ), SCPositive.IsSubcrit d lam →
        ∀ (c3 C3 Cbias : ℝ) (t : Tst V d), TstOK G d lam c3 C3 Cbias Kt t →
          SCPositive.IsFlipBound G lam (tval (SCProb.hcMu G lam) t)
            (fun z => ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
              C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))) := by
  obtain ⟨C13, hC13, hH13⟩ :=
    SCHeat.heat_H13_eps hd (lamc_pos hd) (Kt : ℝ) (by exact_mod_cast hKt) (d + 1) ζ hζ
  refine ⟨C13, hC13, fun V _ _ G _ hdeg hCM lam hlam c3 C3 Cbias t hTst => ?_⟩
  obtain ⟨P', lab', hPT, hbal, hmult, hcrit, hfilt_inl, hpred_eq⟩ :=
    tstOK_padded_tree hd G hdeg hTst
  let lamT : List (Fin (d + 1)) → ℝ := fun γ => Function.update lam t.tl 0 (t.br.lab γ)
  let lift : (V → Bool) → (V ⊕ List (Fin (d + 1)) → Bool) := fun σ' z =>
    Sum.elim σ' (fun _ => false) z
  have hlift_upd : ∀ (σ' : V → Bool) (z : V) (b : Bool),
      lift (Function.update σ' z b) = Function.update (lift σ') (Sum.inl z) b := by
    intro σ' z b
    funext w
    cases w with
    | inl v =>
      by_cases hv : v = z
      · subst hv; simp [lift]
      · simp [lift, Function.update, hv]
    | inr δ =>
      simp [lift, Function.update]
  intro σ z hwt1 hwt2
  by_cases hztl : z = t.tl
  · subst hztl
    have hupd : Function.update (SCProb.flipAt σ t.tl) t.tl false = Function.update σ t.tl false := by
      funext w
      by_cases hw : w = t.tl
      · subst hw; simp [Function.update]
      · simp [SCProb.flipAt, Function.update, hw]
    have heq : tval (SCProb.hcMu G lam) t (SCProb.flipAt σ t.tl) = tval (SCProb.hcMu G lam) t σ := by
      unfold tval; rw [hupd]
    rw [heq, sub_self, abs_zero]
    exact Finset.sum_nonneg fun γ _ => mul_nonneg hC13 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := hcZ_pos G (fun v => (hlam v).1)
    have hμ1 : 0 < SCProb.hcMu G lam σ := by unfold SCProb.hcMu; exact div_pos hwt1 hZpos
    have hμ2 : 0 < SCProb.hcMu G lam (SCProb.flipAt σ z) := by
      unfold SCProb.hcMu; exact div_pos hwt2 hZpos
    rw [tval_eq_predObs hd G hCM lam hlam t hTst σ hμ1,
      tval_eq_predObs hd G hCM lam hlam t hTst (SCProb.flipAt σ z) hμ2]
    let σ' := Function.update σ t.tl false
    have hupd_flip : Function.update (SCProb.flipAt σ z) t.tl false = SCProb.flipAt σ' z := by
      funext w
      by_cases hw1 : w = t.tl
      · subst hw1; simp [σ', SCProb.flipAt, Function.update, Ne.symm hztl]
      · by_cases hw2 : w = z
        · subst hw2; simp [σ', SCProb.flipAt, Function.update, hw1]
        · simp [σ', SCProb.flipAt, Function.update, hw1, hw2]
    rw [hupd_flip]
    have hsub_eq : ((d : ℝ)⁻¹ - SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ => 0)) -
        ((d : ℝ)⁻¹ - SCHeat.predObs t.br.S t.br.P t.br.lab lamT (SCProb.flipAt σ' z) 1 (fun _ => 0)) =
        SCHeat.predObs t.br.S t.br.P t.br.lab lamT (SCProb.flipAt σ' z) 1 (fun _ => 0) -
          SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ => 0) := by ring
    have hflip_abs :
        |SCHeat.predObs t.br.S t.br.P t.br.lab lamT (SCProb.flipAt σ' z) 1 (fun _ => 0) -
          SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ => 0)| =
        |SCHeat.predObs t.br.S t.br.P t.br.lab lamT (Function.update σ' z true) 1 (fun _ => 0) -
          SCHeat.predObs t.br.S t.br.P t.br.lab lamT (Function.update σ' z false) 1 (fun _ => 0)| := by
      unfold SCProb.flipAt
      cases hz : σ' z
      · have h1 : Function.update σ' z false = σ' := by
          funext w; by_cases hw : w = z <;> simp [Function.update, hw, hz]
        simp [h1]
      · have h1 : Function.update σ' z true = σ' := by
          funext w; by_cases hw : w = z <;> simp [Function.update, hw, hz]
        rw [abs_sub_comm]; simp [h1]
    have hw1 : |(1 : ℝ)| + ∑ _ : Fin (d + 1), |(0 : ℝ)| ≤ 1 := by simp
    calc |((d : ℝ)⁻¹ - SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ => 0)) -
            ((d : ℝ)⁻¹ - SCHeat.predObs t.br.S t.br.P t.br.lab lamT (SCProb.flipAt σ' z) 1 (fun _ => 0))|
        = |SCHeat.predObs t.br.S t.br.P t.br.lab lamT (SCProb.flipAt σ' z) 1 (fun _ => 0) -
            SCHeat.predObs t.br.S t.br.P t.br.lab lamT σ' 1 (fun _ => 0)| := by rw [hsub_eq]
      _ = |SCHeat.predObs t.br.S t.br.P t.br.lab lamT (Function.update σ' z true) 1 (fun _ => 0) -
            SCHeat.predObs t.br.S t.br.P t.br.lab lamT (Function.update σ' z false) 1 (fun _ => 0)| :=
          hflip_abs
      _ = |SCHeat.predObs t.br.S P' lab' lamT (Function.update (lift σ') (Sum.inl z) true) 1 (fun _ => 0) -
            SCHeat.predObs t.br.S P' lab' lamT (Function.update (lift σ') (Sum.inl z) false) 1 (fun _ => 0)| := by
          rw [← hlift_upd, ← hlift_upd, hpred_eq, hpred_eq]
      _ ≤ ∑ γ ∈ P'.filter (fun γ => lab' γ = Sum.inl z),
            C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) :=
          hH13 (Fin (d + 1)) (V ⊕ List (Fin (d + 1))) t.br.S P' lab' lamT
            hPT hbal hmult hcrit 1 (fun _ => 0) hw1 (lift σ') (Sum.inl z)
      _ = ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
            C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) := by
          rw [hfilt_inl z]

end h13_bridge

/-! ## Mean identity, vacancy lower bound, and single-test concentration (overlap.md:30-34) -/

section mean_conc

/-- Tower property of `condE` on the event `σ a = false` when `a ∈ B`. -/
lemma condE_tower_vacant {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) {a : V} (ha : a ∈ B)
    (f : (V → Bool) → ℝ) :
    (∑ σ : V → Bool, if σ a = false then μ σ * SCCutsPre.condE μ B f σ else 0) =
      ∑ σ : V → Bool, if σ a = false then μ σ * f σ else 0 := by
  let rest : (V → Bool) → (B → Bool) := fun σ w => σ w.1
  rw [← Finset.sum_fiberwise (s := (univ : Finset (V → Bool))) (g := rest),
    ← Finset.sum_fiberwise (s := (univ : Finset (V → Bool))) (g := rest)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  set Fφ := (univ : Finset (V → Bool)).filter (fun σ => rest σ = φ)
  have hmemF : ∀ τ, τ ∈ Fφ ↔ ∀ (w : V) (hw : w ∈ B), τ w = φ ⟨w, hw⟩ := by
    intro τ
    simp only [Fφ, Finset.mem_filter, Finset.mem_univ, true_and, rest, funext_iff, Subtype.forall]
  by_cases hφa : φ ⟨a, ha⟩ = false
  · have hcond_eq : ∀ σ ∈ Fφ, SCCutsPre.condE μ B f σ =
        (∑ τ ∈ Fφ, μ τ * f τ) / ∑ τ ∈ Fφ, μ τ := by
      intro σ hσ
      have hmatch : ∀ τ, (∀ w ∈ B, τ w = σ w) ↔ τ ∈ Fφ := fun τ => by
        rw [hmemF]
        exact forall₂_congr fun w hw => by rw [(hmemF σ).1 hσ w hw]
      unfold SCCutsPre.condE
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hfeq : (univ.filter fun τ => ∀ w ∈ B, τ w = σ w) = Fφ := by
        ext τ; simp [hmatch]
      rw [hfeq]
    have hL : (∑ σ ∈ Fφ, if σ a = false then μ σ * SCCutsPre.condE μ B f σ else 0) =
        (∑ σ ∈ Fφ, μ σ) * ((∑ τ ∈ Fφ, μ τ * f τ) / ∑ τ ∈ Fφ, μ τ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσa : σ a = false := by rw [(hmemF σ).1 hσ a ha, hφa]
      rw [if_pos hσa, hcond_eq σ hσ]
    have hR : (∑ σ ∈ Fφ, if σ a = false then μ σ * f σ else 0) = ∑ τ ∈ Fφ, μ τ * f τ :=
      Finset.sum_congr rfl fun σ hσ => by
        have hσa : σ a = false := by rw [(hmemF σ).1 hσ a ha, hφa]
        rw [if_pos hσa]
    rw [hL, hR]
    by_cases hden : ∑ τ ∈ Fφ, μ τ = 0
    · have hz : ∀ τ ∈ Fφ, μ τ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ τ).1 hden
      rw [hden, zero_mul]
      symm
      exact Finset.sum_eq_zero fun τ hτ => by rw [hz τ hτ, zero_mul]
    · exact mul_div_cancel₀ _ hden
  · have h0 : ∀ σ ∈ Fφ, σ a ≠ false := fun σ hσ => by
      rw [(hmemF σ).1 hσ a ha]; exact hφa
    rw [Finset.sum_eq_zero fun σ hσ => if_neg (h0 σ hσ),
      Finset.sum_eq_zero fun σ hσ => if_neg (h0 σ hσ)]

/-- Conditioning `hcMu G lam` on `σ a = false` yields `SCClock.hcOcc G lam (univ.erase a) v`. -/
lemma sum_hcMu_vacant_occ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (a v : V) :
    (∑ σ : V → Bool, if σ a = false then SCProb.hcMu G lam σ * SCCutsPre.occB v σ else 0) =
      (1 - SCPositive.expect (SCProb.hcMu G lam) (SCCutsPre.occB a)) *
        SCClock.hcOcc G lam (univ.erase a) v := by
  set Z := ∑ τ : V → Bool, SCProb.hcWeight G lam τ with hZdef
  have hZpos : 0 < Z := hcZ_pos G hlam
  have hZw_pos : 0 < SCClock.Zw G lam (univ.erase a) := SCClock.Zw_pos hlam (univ.erase a)
  have hbij : ∀ (g : Finset V → ℝ),
      (∑ σ : V → Bool, if σ a = false then SCProb.hcWeight G lam σ * g (SCProb.occSet σ) else 0) =
        ∑ J ∈ indepSets G (univ.erase a), (∏ u ∈ J, lam u) * g J := by
    intro g
    have h1 : (∑ σ : V → Bool,
          if σ a = false then SCProb.hcWeight G lam σ * g (SCProb.occSet σ) else 0) =
        ∑ σ ∈ univ.filter (fun σ : V → Bool => σ a = false ∧ IsIndep G (SCProb.occSet σ)),
          (∏ u ∈ SCProb.occSet σ, lam u) * g (SCProb.occSet σ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases ha : σ a = false
      · unfold SCProb.hcWeight
        by_cases hi : IsIndep G (SCProb.occSet σ)
        · simp [ha, hi]
        · simp [ha, hi]
      · simp [ha]
    rw [h1]
    refine Finset.sum_bij' (fun σ _ => SCProb.occSet σ) (fun J _ => fun u => decide (u ∈ J))
      ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨ha, hi⟩ := (Finset.mem_filter.1 hσ).2
      rw [SCClock.mem_indepSets]
      refine ⟨fun u hu => Finset.mem_erase.2 ⟨?_, Finset.mem_univ u⟩, hi⟩
      rintro rfl
      simp [SCProb.occSet, ha] at hu
    · intro J hJ
      rw [SCClock.mem_indepSets] at hJ
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · have ha : a ∉ J := fun h => (Finset.mem_erase.1 (hJ.1 h)).1 rfl
        simp [ha]
      · have hocc : SCProb.occSet (fun u => decide (u ∈ J)) = J := by
          ext u; simp [SCProb.occSet]
        rw [hocc]; exact hJ.2
    · intro σ _
      funext u
      cases hu : σ u <;> simp [SCProb.occSet, hu]
    · intro J _
      ext u; simp [SCProb.occSet]
    · intro σ _; rfl
  have hden : ∑ σ : V → Bool, (if σ a = false then SCProb.hcWeight G lam σ else 0) =
      SCClock.Zw G lam (univ.erase a) := by
    simpa [SCClock.Zw] using hbij (fun _ => 1)
  have hnum : ∑ σ : V → Bool,
      (if σ a = false then SCProb.hcWeight G lam σ * SCCutsPre.occB v σ else 0) =
      ∑ J ∈ indepSets G (univ.erase a), (∏ u ∈ J, lam u) * SCClock.occ v J := by
    have hocc : ∀ σ : V → Bool, SCCutsPre.occB v σ = SCClock.occ v (SCProb.occSet σ) := fun σ => by
      unfold SCCutsPre.occB SCClock.occ SCProb.occSet; simp
    simpa only [hocc] using hbij (SCClock.occ v)
  have hvac : 1 - SCPositive.expect (SCProb.hcMu G lam) (SCCutsPre.occB a) =
      SCClock.Zw G lam (univ.erase a) / Z := by
    have hμ1 := SCPositive.hcMu_sum_one G hlam
    unfold SCPositive.expect
    calc 1 - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ
        = ∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ := by rw [hμ1]
      _ = ∑ σ, (SCProb.hcMu G lam σ - SCProb.hcMu G lam σ * SCCutsPre.occB a σ) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ σ, if σ a = false then SCProb.hcMu G lam σ else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          cases hσa : σ a <;> simp [SCCutsPre.occB, hσa]
      _ = (∑ σ, if σ a = false then SCProb.hcWeight G lam σ else 0) / Z := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp [SCProb.hcMu, hZdef]
      _ = SCClock.Zw G lam (univ.erase a) / Z := by rw [hden]
  have hL : (∑ σ : V → Bool, if σ a = false then SCProb.hcMu G lam σ * SCCutsPre.occB v σ else 0) =
      (∑ J ∈ indepSets G (univ.erase a), (∏ u ∈ J, lam u) * SCClock.occ v J) / Z := by
    rw [← hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · unfold SCProb.hcMu; rw [← hZdef]; ring
    · simp
  rw [hL, hvac, SCClock.hcOcc, SCClock.hcE]
  field_simp [hZpos.ne', hZw_pos.ne']

/-- Mean identity `E[(1 − σ_a) F] = (1 − E σ_a)(1/d − s_{av})` (overlap.md:32). -/
lemma expect_vacant_mul_tval {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (t : Tst V d) :
    SCPositive.expect (SCProb.hcMu G lam)
      (fun σ => (1 - SCCutsPre.occB t.tl σ) * tval (SCProb.hcMu G lam) t σ) =
      (1 - SCPositive.expect (SCProb.hcMu G lam) (SCCutsPre.occB t.tl)) *
        ((d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd) := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hvac_sum : (∑ σ : V → Bool, if σ t.tl = false then μ σ else 0) =
      1 - SCPositive.expect μ (SCCutsPre.occB t.tl) := by
    unfold SCPositive.expect
    calc ∑ σ, (if σ t.tl = false then μ σ else 0)
        = ∑ σ, (μ σ - μ σ * SCCutsPre.occB t.tl σ) :=
          Finset.sum_congr rfl fun σ _ => by cases h : σ t.tl <;> simp [SCCutsPre.occB, h]
      _ = ∑ σ, μ σ - ∑ σ, μ σ * SCCutsPre.occB t.tl σ := Finset.sum_sub_distrib _ _
      _ = 1 - ∑ σ, μ σ * SCCutsPre.occB t.tl σ := by rw [hμ1]
  have hstep1 : SCPositive.expect μ (fun σ => (1 - SCCutsPre.occB t.tl σ) * tval μ t σ) =
      ∑ σ : V → Bool, if σ t.tl = false then
        μ σ * ((d : ℝ)⁻¹ -
          SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ)
      else 0 := by
    unfold SCPositive.expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h : σ t.tl
    · have hupd : Function.update σ t.tl false = σ := by
        funext w; by_cases hw : w = t.tl <;> simp [Function.update, hw, h]
      simp [SCCutsPre.occB, tval, h, hupd]
    · simp [SCCutsPre.occB, h]
  rw [hstep1]
  have hsplit : (∑ σ : V → Bool, if σ t.tl = false then
        μ σ * ((d : ℝ)⁻¹ -
          SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ)
      else 0) =
      (d : ℝ)⁻¹ * (∑ σ : V → Bool, if σ t.tl = false then μ σ else 0) -
        (∑ σ : V → Bool, if σ t.tl = false then
          μ σ * SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd) σ
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hsplit,
    condE_tower_vacant hμ0 (insert t.tl (SCCutsPre.bdry d t.br)) (Finset.mem_insert_self _ _),
    sum_hcMu_vacant_occ_eq G hlam t.tl t.hd, hvac_sum]
  ring

/-- Subcritical vacancy lower bound `1 − E σ_a ≥ (1 + λ_c)⁻¹` (overlap.md:33). -/
lemma vacant_prob_lower_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : SCPositive.IsSubcrit d lam)
    (a : V) :
    (1 + lamc d)⁻¹ ≤ 1 - SCPositive.expect (SCProb.hcMu G lam) (SCCutsPre.occB a) := by
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hlc : 0 < lamc d := lamc_pos hd
  set W0 : ℝ := ∑ σ : V → Bool, if σ a = false then SCProb.hcWeight G lam σ else 0
  set W1 : ℝ := ∑ σ : V → Bool, if σ a = true then SCProb.hcWeight G lam σ else 0
  set Z : ℝ := ∑ σ : V → Bool, SCProb.hcWeight G lam σ
  have hZpos : 0 < Z := hcZ_pos G hlam0
  have hZeq : W0 + W1 = Z := by
    simp only [W0, W1, Z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ a <;> simp
  have hW1_le : W1 ≤ lamc d * W0 := by
    have h1 : W1 = ∑ σ ∈ univ.filter (fun σ : V → Bool => σ a = true), SCProb.hcWeight G lam σ := by
      simp [W1, Finset.sum_filter]
    have h0 : W0 = ∑ σ ∈ univ.filter (fun σ : V → Bool => σ a = false), SCProb.hcWeight G lam σ := by
      simp [W0, Finset.sum_filter]
    rw [h1, h0, Finset.mul_sum]
    have hreidx : ∑ σ ∈ univ.filter (fun σ : V → Bool => σ a = true), SCProb.hcWeight G lam σ =
        ∑ τ ∈ univ.filter (fun τ : V → Bool => τ a = false),
          SCProb.hcWeight G lam (Function.update τ a true) := by
      refine Finset.sum_bij' (fun σ _ => Function.update σ a false)
        (fun τ _ => Function.update τ a true) ?_ ?_ ?_ ?_ ?_
      · intro σ _; simp
      · intro τ _; simp
      · intro σ hσ
        have hσa : σ a = true := (Finset.mem_filter.1 hσ).2
        funext w; by_cases hw : w = a <;> simp [Function.update, hw, hσa]
      · intro τ hτ
        have hτa : τ a = false := (Finset.mem_filter.1 hτ).2
        funext w; by_cases hw : w = a <;> simp [Function.update, hw, hτa]
      · intro σ hσ
        have hσa : σ a = true := (Finset.mem_filter.1 hσ).2
        congr 1
        funext w; by_cases hw : w = a <;> simp [Function.update, hw, hσa]
    rw [hreidx]
    refine Finset.sum_le_sum fun τ hτ => ?_
    have hτa : τ a = false := (Finset.mem_filter.1 hτ).2
    have hwt0 : 0 ≤ SCProb.hcWeight G lam τ := by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun u _ => hlam0 u
      · exact le_rfl
    unfold SCProb.hcWeight
    by_cases hind : IsIndep G (SCProb.occSet (Function.update τ a true))
    · rw [if_pos hind]
      have ha_mem : a ∈ SCProb.occSet (Function.update τ a true) := by simp [SCProb.occSet]
      have herase : (SCProb.occSet (Function.update τ a true)).erase a = SCProb.occSet τ := by
        ext u; by_cases hu : u = a <;> simp [SCProb.occSet, hu, hτa]
      have hindτ : IsIndep G (SCProb.occSet τ) := by
        rw [← herase]; exact isIndep_mono G (Finset.erase_subset a _) hind
      rw [if_pos hindτ, ← Finset.mul_prod_erase _ _ ha_mem, herase]
      exact mul_le_mul_of_nonneg_right (hlam a).2 (Finset.prod_nonneg fun u _ => hlam0 u)
    · rw [if_neg hind]
      exact mul_nonneg hlc.le hwt0
  have hvac : 1 - SCPositive.expect (SCProb.hcMu G lam) (SCCutsPre.occB a) = W0 / Z := by
    have hμ1 := SCPositive.hcMu_sum_one G hlam0
    unfold SCPositive.expect
    calc 1 - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ
        = ∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * SCCutsPre.occB a σ := by rw [hμ1]
      _ = ∑ σ, (SCProb.hcMu G lam σ - SCProb.hcMu G lam σ * SCCutsPre.occB a σ) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ σ, if σ a = false then SCProb.hcMu G lam σ else 0 :=
          Finset.sum_congr rfl fun σ _ => by cases h : σ a <;> simp [SCCutsPre.occB, h]
      _ = W0 / Z := by
          simp only [W0, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp [SCProb.hcMu, Z]
  rw [hvac, inv_eq_one_div, div_le_div_iff₀ (by linarith) hZpos]
  nlinarith

/-- Two-sided centered log-MGF bound yields `E|F − E F| ≤ 2 e^A / t` (adapted from
`SCLargeN_large_L3.lean:887`). -/
lemma abs_expect_sub_le_of_centLogMGF {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (F : (V → Bool) → ℝ) {t A : ℝ} (ht : 0 < t)
    (hpos : SCPositive.centLogMGF μ (fun σ => t * F σ) ≤ A)
    (hneg : SCPositive.centLogMGF μ (fun σ => -(t * F σ)) ≤ A) :
    SCPositive.expect μ (fun σ => |F σ - SCPositive.expect μ F|) ≤ 2 * Real.exp A / t := by
  set mF := SCPositive.expect μ F
  have hEp : SCPositive.expect μ (fun σ => t * F σ) = t * mF := by
    unfold mF SCPositive.expect; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hEn : SCPositive.expect μ (fun σ => -(t * F σ)) = -(t * mF) := by
    unfold mF SCPositive.expect; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hS1 : ∑ σ, μ σ * Real.exp (t * (F σ - mF)) ≤ Real.exp A := by
    unfold SCPositive.centLogMGF at hpos
    have heq : (∑ σ, μ σ * Real.exp (t * F σ - SCPositive.expect μ (fun σ => t * F σ))) =
        ∑ σ, μ σ * Real.exp (t * (F σ - mF)) :=
      Finset.sum_congr rfl fun σ _ => by rw [hEp]; ring_nf
    rw [heq] at hpos
    exact (Real.log_le_iff_le_exp (sum_mu_exp_pos hμ hμ1 _)).1 hpos
  have hS2 : ∑ σ, μ σ * Real.exp (-(t * (F σ - mF))) ≤ Real.exp A := by
    unfold SCPositive.centLogMGF at hneg
    have heq : (∑ σ, μ σ * Real.exp (-(t * F σ) - SCPositive.expect μ (fun σ => -(t * F σ)))) =
        ∑ σ, μ σ * Real.exp (-(t * (F σ - mF))) :=
      Finset.sum_congr rfl fun σ _ => by rw [hEn]; ring_nf
    rw [heq] at hneg
    exact (Real.log_le_iff_le_exp (sum_mu_exp_pos hμ hμ1 _)).1 hneg
  have hpt : ∀ σ, t * |F σ - mF| ≤
      Real.exp (t * (F σ - mF)) + Real.exp (-(t * (F σ - mF))) := fun σ => by
    have h1 : ∀ x : ℝ, |x| ≤ Real.exp x + Real.exp (-x) := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
      · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
    have := h1 (t * (F σ - mF))
    rwa [abs_mul, abs_of_pos ht] at this
  have hmul : t * SCPositive.expect μ (fun σ => |F σ - mF|) ≤ 2 * Real.exp A := by
    calc t * SCPositive.expect μ (fun σ => |F σ - mF|)
        = ∑ σ, μ σ * (t * |F σ - mF|) := by
          unfold SCPositive.expect; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ ∑ σ, μ σ * (Real.exp (t * (F σ - mF)) + Real.exp (-(t * (F σ - mF)))) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ σ)
      _ = (∑ σ, μ σ * Real.exp (t * (F σ - mF))) +
            (∑ σ, μ σ * Real.exp (-(t * (F σ - mF)))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => mul_add _ _ _
      _ ≤ Real.exp A + Real.exp A := add_le_add hS1 hS2
      _ = 2 * Real.exp A := by ring
  exact (le_div_iff₀' ht).2 hmul

/-- Interpolation `Σ f^{4/3} ≤ M^{1/3} Σ f` for `0 ≤ f ≤ M` (overlap.md:38). -/
lemma rpow_four_thirds_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hM0 : 0 ≤ M) (hfM : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i ^ ((4 : ℝ) / 3) ≤ M ^ ((1 : ℝ) / 3) * ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h43 : f i ^ ((4 : ℝ) / 3) = f i ^ ((1 : ℝ) / 3) * f i := by
    rcases (hf0 i hi).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [Real.zero_rpow]
    · have h1 : f i ^ ((1 : ℝ) / 3) * f i = f i ^ ((1 : ℝ) / 3) * f i ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hpos]
      congr 1; norm_num
  rw [h43]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hf0 i hi) (hfM i hi) (by norm_num)) (hf0 i hi)

/-- `logMGF μ B = expect μ B + centLogMGF μ B` for a probability `μ`. -/
lemma logMGF_eq_expect_add_cent {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (B : (V → Bool) → ℝ) :
    SCPositive.logMGF μ B = SCPositive.expect μ B + SCPositive.centLogMGF μ B := by
  unfold SCPositive.logMGF SCPositive.centLogMGF
  rw [← logE_add_const hμ hμ1]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by congr 2; ring

/-- `|min 1 a - min 1 b| ≤ |a - b|`. -/
lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · simp [min_eq_right ha, min_eq_right hb]
  · simp only [min_eq_right ha, min_eq_left hb]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · simp only [min_eq_left ha, min_eq_right hb]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · simp [min_eq_left ha, min_eq_left hb]

end mean_conc

/-! ## Leaf-sum bounds via `card_leaves_le_greenLen` and `sl1_colSum` (overlap.md:36-38) -/

section leaf_bounds

/-- Real leaves of an admissible test have depths in `[c3 * s, C3 * s]` (overlap.md:21). -/
lemma tstOK_leaf_depths {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : V → ℝ} {c3 C3 Cbias : ℝ} {Kt : ℕ}
    {t : Tst V d} (hTst : TstOK G d lam c3 C3 Cbias Kt t)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ t.br.P) :
    c3 * (t.sc : ℝ) ≤ (γ.length : ℝ) ∧ (γ.length : ℝ) ≤ C3 * (t.sc : ℝ) := by
  have hmem : γ.length ∈ SCCutsPre.relDepths d (some t.tl) t.br [] :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨hγ, List.nil_prefix⟩, by simp⟩)
  exact ⟨hTst.dep_lo _ hmem, hTst.dep_hi _ hmem⟩

/-- Per-test flip weight bounded by a `greenLen` sum depending only on `t.hd` (overlap.md:36-38). -/
lemma leaf_flip_le_greenLen {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : V → ℝ} {c3 C3 C3' Cbias ζ C13 : ℝ} {Kt s : ℕ}
    (hC3' : C3 ≤ C3') (hC3'0 : 0 ≤ C3') (hζ : 0 < ζ) (hC13 : 0 ≤ C13)
    {t : Tst V d} (hsc : t.sc = s) (hTst : TstOK G d lam c3 C3 Cbias Kt t) (z : V) :
    ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
        C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) ≤
      C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
        ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k t.hd z := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set N := ⌊C3' * (s : ℝ)⌋₊
  have hmaps : ∀ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z), γ.length ∈ range (N + 1) := by
    intro γ hγ
    have hhi := (tstOK_leaf_depths hTst (Finset.mem_filter.1 hγ).1).2
    rw [hsc] at hhi
    have hhi' : (γ.length : ℝ) ≤ C3' * (s : ℝ) := hhi.trans (mul_le_mul_of_nonneg_right hC3' (Nat.cast_nonneg s))
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hhi'))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkle : (k : ℝ) ≤ C3' * (s : ℝ) := by
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (Nat.cast_le.2 hkN).trans (Nat.floor_le (mul_nonneg hC3'0 (Nat.cast_nonneg s)))
  have hpow_le : (d : ℝ) ^ (-(1 - ζ) * (k : ℝ)) ≤
      ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) := by
    have e : (d : ℝ) ^ (-(1 - ζ) * (k : ℝ)) = ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ (ζ * (k : ℝ)) := by
      rw [show -(1 - ζ) * (k : ℝ) = -(k : ℝ) + ζ * (k : ℝ) by ring,
        Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkle hζ.le))
      (by positivity)
  have hfilt : (t.br.P.filter (fun γ => t.br.lab γ = z)).filter (fun γ => γ.length = k) =
      t.br.P.filter (fun γ => γ.length = k ∧ t.br.lab γ = z) := by
    ext γ; simp [and_comm, and_left_comm]
  rw [hfilt]
  calc ∑ γ ∈ t.br.P.filter (fun γ => γ.length = k ∧ t.br.lab γ = z),
        C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))
      = ((t.br.P.filter (fun γ => γ.length = k ∧ t.br.lab γ = z)).card : ℝ) *
          (C13 * (d : ℝ) ^ (-(1 - ζ) * (k : ℝ))) := by
        rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2.1],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((t.br.P.filter (fun γ => γ.length = k ∧ t.br.lab γ = z)).card : ℝ) *
          (C13 * (((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ (ζ * C3' * (s : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC13) (Nat.cast_nonneg _)
    _ = C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
          (((t.br.P.filter (fun γ => γ.length = k ∧ t.br.lab γ = z)).card : ℝ) * ((d : ℝ)⁻¹) ^ k) := by
        ring
    _ ≤ C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * Walks.greenLen G d k t.hd z :=
        mul_le_mul_of_nonneg_left
          (SCCutsPre.N.p9_norm_aux.card_leaves_le_greenLen hTst.cut k z)
          (mul_nonneg hC13 (Real.rpow_nonneg hd0.le _))

/-- Sum of `greenLen` over lengths `k ≤ ⌊C3' * s⌋₊` and starting vertex `v` is at most
`2 * (C3' + 1) * (1 + s)`. -/
lemma sum_range_colSum_greenLen {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C3' : ℝ} (hC3'0 : 0 ≤ C3') (s : ℕ) (z : V) :
    ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), ∑ v : V, Walks.greenLen G d k v z ≤
      2 * (C3' + 1) * (1 + (s : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hd0]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlen : ((⌊C3' * (s : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (C3' + 1) * (1 + (s : ℝ)) := by
    push_cast
    have hfl : (⌊C3' * (s : ℝ)⌋₊ : ℝ) ≤ C3' * (s : ℝ) :=
      Nat.floor_le (mul_nonneg hC3'0 (Nat.cast_nonneg s))
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  calc ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), ∑ v : V, Walks.greenLen G d k v z
      ≤ ∑ _k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), (2 : ℝ) :=
        Finset.sum_le_sum fun k _ =>
          (SCTransport.sl1_colSum G (by omega) hdeg k z).trans hd2
    _ = ((⌊C3' * (s : ℝ)⌋₊ + 1 : ℕ) : ℝ) * 2 := by simp
    _ ≤ (C3' + 1) * (1 + (s : ℝ)) * 2 := mul_le_mul_of_nonneg_right hlen (by norm_num)
    _ = 2 * (C3' + 1) * (1 + (s : ℝ)) := by ring

/-- `ℓ¹` bound on a single test's flip weights `a_t` (overlap.md:36). -/
lemma leaf_flip_l1_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lam : V → ℝ} {c3 C3 C3' Cbias ζ C13 : ℝ} {Kt s : ℕ}
    (hC3' : C3 ≤ C3') (hC3'0 : 0 ≤ C3') (hζ : 0 < ζ) (hC13 : 0 ≤ C13)
    {t : Tst V d} (hsc : t.sc = s) (hTst : TstOK G d lam c3 C3 Cbias Kt t) :
    ∑ z : V, ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
        C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) ≤
      2 * (C3' + 1) * C13 * (1 + (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfac0 : 0 ≤ C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) :=
    mul_nonneg hC13 (Real.rpow_nonneg hd0.le _)
  calc ∑ z : V, ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
          C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))
      ≤ ∑ z : V, C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
          ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k t.hd z :=
        Finset.sum_le_sum fun z _ => leaf_flip_le_greenLen hd hC3' hC3'0 hζ hC13 hsc hTst z
    _ = C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
          ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), ∑ z : V, Walks.greenLen G d k z t.hd := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg (C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * ·)
          (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ =>
            SCTransport.vb_greenLen_symm G d k t.hd z)
    _ ≤ C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * (2 * (C3' + 1) * (1 + (s : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_range_colSum_greenLen hd G hdeg hC3'0 s t.hd) hfac0
    _ = 2 * (C3' + 1) * C13 * (1 + (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) := by ring

/-- `ℓ^∞` bound on a single test's flip weights `a_t` (overlap.md:29-30). -/
lemma leaf_flip_linf_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lam : V → ℝ} {c3 C3 Cbias ζ C13 : ℝ} {Kt s : ℕ}
    (hζ1 : ζ ≤ 1) (hC13 : 0 ≤ C13)
    {t : Tst V d} (hsc : t.sc = s) (hTst : TstOK G d lam c3 C3 Cbias Kt t) (z : V) :
    ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
        C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) ≤
      ((d : ℝ) + 1) * C13 * (d : ℝ) ^ (-(1 - ζ) * (c3 * (s : ℝ))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmult : ((t.br.P.filter (fun γ => t.br.lab γ = z)).card : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast SCCutsPre.N.p9_norm_aux.isCut_multBound hdeg hTst.cut z
  calc ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
          C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))
      ≤ ∑ _γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
          C13 * (d : ℝ) ^ (-(1 - ζ) * (c3 * (s : ℝ))) := by
        refine Finset.sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left ?_ hC13
        have hlo := (tstOK_leaf_depths hTst (Finset.mem_filter.1 hγ).1).1
        rw [hsc] at hlo
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith)
    _ = ((t.br.P.filter (fun γ => t.br.lab γ = z)).card : ℝ) *
          (C13 * (d : ℝ) ^ (-(1 - ζ) * (c3 * (s : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1) * (C13 * (d : ℝ) ^ (-(1 - ζ) * (c3 * (s : ℝ)))) :=
        mul_le_mul_of_nonneg_right hmult (mul_nonneg hC13 (Real.rpow_nonneg hd0.le _))
    _ = ((d : ℝ) + 1) * C13 * (d : ℝ) ^ (-(1 - ζ) * (c3 * (s : ℝ))) := by ring

end leaf_bounds

/-- Single-test `L¹` bound `E_μ |tval μ t| ≤ Cmean * d^{-(c3 / 16) * s}` (overlap.md:29-34). -/
lemma single_test_L1_le {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d)
    {c3 C3 Cbias : ℝ} {Kt : ℕ} (hc3 : 0 < c3) (hCbias : 0 ≤ Cbias) (hKt : 1 ≤ Kt) :
    ∃ Cmean : ℝ, 0 ≤ Cmean ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ), SCPositive.IsSubcrit d lam →
        ∀ (t : Tst V d) (s : ℕ), t.sc = s → TstOK G d lam c3 C3 Cbias Kt t →
          SCPositive.expect (SCProb.hcMu G lam) (fun σ => |tval (SCProb.hcMu G lam) t σ|) ≤
            Cmean * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set C3' : ℝ := max C3 c3
  have hC3'pos : 0 < C3' := lt_of_lt_of_le hc3 (le_max_right _ _)
  have hC3le : C3 ≤ C3' := le_max_left _ _
  set ζ0 : ℝ := min (1 / 4 : ℝ) (c3 / (8 * C3'))
  have hζ0pos : 0 < ζ0 := lt_min (by norm_num) (by positivity)
  have hζ0le4 : ζ0 ≤ 1 / 4 := min_le_left _ _
  have hζ0C3 : ζ0 * C3' ≤ c3 / 8 := by
    have h1 : ζ0 ≤ c3 / (8 * C3') := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hC3'pos.le
    have : c3 / (8 * C3') * C3' = c3 / 8 := by field_simp [hC3'pos.ne']
    linarith
  obtain ⟨CNL, hCNL, hNL⟩ := SCPositive.pos_nl hd
  obtain ⟨C13_0, hC13_0, hFlip0⟩ := tval_flipBound_of_h13 hd Kt hKt hζ0pos
  obtain ⟨M1, hM1pos, hpoly1⟩ := poly_le_rpow hd1 1 (η := c3 / 24) (by positivity)
  set A0 : ℝ :=
    CNL * ((((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0 * M1))
  set Cmean : ℝ := Cbias + (2 + lamc d) * (2 * Real.exp A0) with hCmeandef
  have hlc_pos : 0 < lamc d := lamc_pos hd
  have hCmean0 : 0 ≤ Cmean := by
    have : 0 ≤ (2 + lamc d) * (2 * Real.exp A0) := by positivity
    linarith
  refine ⟨Cmean, hCmean0, fun V _ _ G _ hdeg lam hlam t s hsc hTst => ?_⟩
  set μ := SCProb.hcMu G lam
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hμ0 : ∀ σ, 0 ≤ μ σ := SCPositive.hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, μ σ = 1 := SCPositive.hcMu_sum_one G hlam0
  set F : (V → Bool) → ℝ := tval μ t
  set a0 : V → ℝ := fun z =>
    ∑ γ ∈ t.br.P.filter (fun γ => t.br.lab γ = z),
      C13_0 * (d : ℝ) ^ (-(1 - ζ0) * (γ.length : ℝ))
  have ha0_nn : ∀ z, 0 ≤ a0 z := fun z =>
    Finset.sum_nonneg fun γ _ => mul_nonneg hC13_0 (Real.rpow_nonneg hd0.le _)
  have hfb0 : SCPositive.IsFlipBound G lam F a0 :=
    hFlip0 V G hdeg hCM lam hlam c3 C3 Cbias t hTst
  set lam0 : ℝ := (d : ℝ) ^ ((c3 / 16) * (s : ℝ))
  have hlam0_pos : 0 < lam0 := Real.rpow_pos_of_pos hd0 _
  have hfb_pos : SCPositive.IsFlipBound G lam (fun σ => lam0 * F σ) (fun z => lam0 * a0 z) := by
    intro σ z h1 h2
    rw [← mul_sub, abs_mul, abs_of_pos hlam0_pos]
    exact mul_le_mul_of_nonneg_left (hfb0 σ z h1 h2) hlam0_pos.le
  have hfb_neg : SCPositive.IsFlipBound G lam (fun σ => -(lam0 * F σ)) (fun z => lam0 * a0 z) := by
    intro σ z h1 h2
    have : -(lam0 * F σ) - -(lam0 * F (SCProb.flipAt σ z)) =
        -(lam0 * (F σ - F (SCProb.flipAt σ z))) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos hlam0_pos]
    exact mul_le_mul_of_nonneg_left (hfb0 σ z h1 h2) hlam0_pos.le
  have ha0_inf : ∀ z, a0 z ≤ ((d : ℝ) + 1) * C13_0 * (d : ℝ) ^ (-(3 / 4 : ℝ) * (c3 * (s : ℝ))) := by
    intro z
    refine (leaf_flip_linf_le hd hdeg (by linarith) hC13_0 hsc hTst z).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_)
      (mul_nonneg (by positivity) hC13_0)
    have hcs : 0 ≤ c3 * (s : ℝ) := mul_nonneg hc3.le (Nat.cast_nonneg s)
    have h1 : -(1 - ζ0) ≤ -(3 / 4 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h1 hcs
  have ha0_l1 : ∑ z : V, a0 z ≤
      2 * (C3' + 1) * C13_0 * (1 + (s : ℝ)) * (d : ℝ) ^ ((c3 / 8) * (s : ℝ)) := by
    refine (leaf_flip_l1_le hd hdeg hC3le hC3'pos.le hζ0pos hC13_0 hsc hTst).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hζ0C3 (Nat.cast_nonneg s)
  set M0 : ℝ := ((d : ℝ) + 1) * C13_0 * (d : ℝ) ^ (-(3 / 4 : ℝ) * (c3 * (s : ℝ)))
  have hM0_nn : 0 ≤ M0 := mul_nonneg (mul_nonneg (by positivity) hC13_0) (Real.rpow_nonneg hd0.le _)
  have hsum43 : ∑ z : V, (lam0 * a0 z) ^ ((4 : ℝ) / 3) ≤
      (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0 * M1) := by
    have hpull : ∑ z : V, (lam0 * a0 z) ^ ((4 : ℝ) / 3) =
        lam0 ^ ((4 : ℝ) / 3) * ∑ z : V, a0 z ^ ((4 : ℝ) / 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => Real.mul_rpow hlam0_pos.le (ha0_nn z)
    rw [hpull]
    have hinterp := rpow_four_thirds_sum_le univ a0 M0 (fun z _ => ha0_nn z) hM0_nn (fun z _ => ha0_inf z)
    have hM0_rpow : M0 ^ ((1 : ℝ) / 3) =
        (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ (-(1 / 4 : ℝ) * (c3 * (s : ℝ))) := by
      simp only [M0]
      rw [Real.mul_rpow (mul_nonneg (by positivity) hC13_0) (Real.rpow_nonneg hd0.le _),
        ← Real.rpow_mul hd0.le]
      have hexp : -(3 / 4 : ℝ) * (c3 * (s : ℝ)) * ((1 : ℝ) / 3) = -(1 / 4 : ℝ) * (c3 * (s : ℝ)) := by ring
      rw [hexp]
    have hlam0_rpow : lam0 ^ ((4 : ℝ) / 3) = (d : ℝ) ^ ((c3 / 12) * (s : ℝ)) := by
      simp only [lam0, ← Real.rpow_mul hd0.le]
      have hexp : c3 / 16 * (s : ℝ) * ((4 : ℝ) / 3) = c3 / 12 * (s : ℝ) := by ring
      rw [hexp]
    have h1s : (1 + (s : ℝ)) * (d : ℝ) ^ (-(c3 / 24) * (s : ℝ)) ≤ M1 := by
      have hp1 := hpoly1 s
      rw [pow_one] at hp1
      have hpos : 0 < (d : ℝ) ^ (c3 / 24 * (s : ℝ)) := Real.rpow_pos_of_pos hd0 _
      rw [show -(c3 / 24) * (s : ℝ) = -(c3 / 24 * (s : ℝ)) by ring, Real.rpow_neg hd0.le,
        ← div_eq_mul_inv, div_le_iff₀ hpos]
      exact hp1
    have hexp_comb : (d : ℝ) ^ ((c3 / 12) * (s : ℝ)) *
        ((d : ℝ) ^ (-(1 / 4 : ℝ) * (c3 * (s : ℝ))) * (d : ℝ) ^ ((c3 / 8) * (s : ℝ))) =
        (d : ℝ) ^ (-(c3 / 24) * (s : ℝ)) := by
      rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
      have hexp : c3 / 12 * (s : ℝ) + (-(1 / 4 : ℝ) * (c3 * (s : ℝ)) + c3 / 8 * (s : ℝ)) =
          -(c3 / 24) * (s : ℝ) := by ring
      rw [hexp]
    calc lam0 ^ ((4 : ℝ) / 3) * ∑ z : V, a0 z ^ ((4 : ℝ) / 3)
        ≤ lam0 ^ ((4 : ℝ) / 3) * (M0 ^ ((1 : ℝ) / 3) * ∑ z : V, a0 z) :=
          mul_le_mul_of_nonneg_left hinterp (Real.rpow_nonneg hlam0_pos.le _)
      _ ≤ lam0 ^ ((4 : ℝ) / 3) *
            (M0 ^ ((1 : ℝ) / 3) *
              (2 * (C3' + 1) * C13_0 * (1 + (s : ℝ)) * (d : ℝ) ^ ((c3 / 8) * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ha0_l1 (Real.rpow_nonneg hM0_nn _))
            (Real.rpow_nonneg hlam0_pos.le _)
      _ = (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0) *
            ((1 + (s : ℝ)) *
              ((d : ℝ) ^ ((c3 / 12) * (s : ℝ)) *
                ((d : ℝ) ^ (-(1 / 4 : ℝ) * (c3 * (s : ℝ))) * (d : ℝ) ^ ((c3 / 8) * (s : ℝ))))) := by
          rw [hM0_rpow, hlam0_rpow]; ring
      _ = (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0) *
            ((1 + (s : ℝ)) * (d : ℝ) ^ (-(c3 / 24) * (s : ℝ))) := by rw [hexp_comb]
      _ ≤ (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0) * M1 :=
          mul_le_mul_of_nonneg_left h1s
            (mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hC13_0) _) (by positivity))
      _ = (((d : ℝ) + 1) * C13_0) ^ ((1 : ℝ) / 3) * (2 * (C3' + 1) * C13_0 * M1) := by ring
  have hnl_p : SCPositive.centLogMGF μ (fun σ => lam0 * F σ) ≤ A0 :=
    (hNL V G hdeg lam hlam (fun σ => lam0 * F σ) (fun z => lam0 * a0 z)
      (fun z => mul_nonneg hlam0_pos.le (ha0_nn z)) hfb_pos).trans
      (mul_le_mul_of_nonneg_left hsum43 hCNL)
  have hnl_n : SCPositive.centLogMGF μ (fun σ => -(lam0 * F σ)) ≤ A0 :=
    (hNL V G hdeg lam hlam (fun σ => -(lam0 * F σ)) (fun z => lam0 * a0 z)
      (fun z => mul_nonneg hlam0_pos.le (ha0_nn z)) hfb_neg).trans
      (mul_le_mul_of_nonneg_left hsum43 hCNL)
  have hconc : SCPositive.expect μ (fun σ => |F σ - SCPositive.expect μ F|) ≤
      2 * Real.exp A0 * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
    have h1 := abs_expect_sub_le_of_centLogMGF hμ0 hμ1 F hlam0_pos hnl_p hnl_n
    have hinv : lam0⁻¹ = (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
      simp only [lam0, ← Real.rpow_neg hd0.le]
      have hexp : -(c3 / 16 * (s : ℝ)) = -(c3 / 16) * (s : ℝ) := by ring
      rw [hexp]
    rwa [div_eq_mul_inv, hinv] at h1
  set mF := SCPositive.expect μ F
  set p0 := 1 - SCPositive.expect μ (SCCutsPre.occB t.tl)
  have hp0_lb : (1 + lamc d)⁻¹ ≤ p0 := vacant_prob_lower_bound hd G hlam t.tl
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (by positivity) hp0_lb
  have hident := expect_vacant_mul_tval G hlam0 t
  have hdecomp : p0 * mF =
      p0 * ((d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd) -
        SCPositive.expect μ (fun σ => (1 - SCCutsPre.occB t.tl σ) * (F σ - mF)) := by
    rw [← hident]
    have h1 : p0 * mF = SCPositive.expect μ (fun σ => (1 - SCCutsPre.occB t.tl σ) * mF) := by
      unfold p0 SCPositive.expect
      calc (1 - ∑ σ, μ σ * SCCutsPre.occB t.tl σ) * mF
          = (∑ σ, μ σ) * mF - (∑ σ, μ σ * SCCutsPre.occB t.tl σ) * mF := by
            rw [hμ1, sub_mul, one_mul]
        _ = (∑ σ, μ σ * mF) - ∑ σ, μ σ * SCCutsPre.occB t.tl σ * mF := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ σ, μ σ * ((1 - SCCutsPre.occB t.tl σ) * mF) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun σ _ => by ring
    rw [h1]
    unfold SCPositive.expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hrem : |SCPositive.expect μ (fun σ => (1 - SCCutsPre.occB t.tl σ) * (F σ - mF))| ≤
      SCPositive.expect μ (fun σ => |F σ - mF|) := by
    unfold SCPositive.expect
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_nonneg (hμ0 σ), abs_mul]
    have h1sub : |1 - SCCutsPre.occB t.tl σ| ≤ 1 := by
      unfold SCCutsPre.occB; split_ifs <;> norm_num
    calc μ σ * (|1 - SCCutsPre.occB t.tl σ| * |F σ - mF|)
        ≤ μ σ * (1 * |F σ - mF|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1sub (abs_nonneg _)) (hμ0 σ)
      _ = μ σ * |F σ - mF| := by rw [one_mul]
  have hbias : |(d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd| ≤
      Cbias * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
    rw [abs_sub_comm]
    refine hTst.bias.trans ?_
    rw [hsc]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1.le ?_) hCbias
    have : 0 ≤ c3 * (s : ℝ) := mul_nonneg hc3.le (Nat.cast_nonneg s)
    linarith
  have hmF_abs : |mF| ≤
      (Cbias + (1 + lamc d) * (2 * Real.exp A0)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
    have hp0_mul : p0 * |mF| ≤
        p0 * |(d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd| +
          SCPositive.expect μ (fun σ => |F σ - mF|) := by
      have h1 : |p0 * mF| ≤
          |p0 * ((d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd)| +
            |SCPositive.expect μ (fun σ => (1 - SCCutsPre.occB t.tl σ) * (F σ - mF))| := by
        rw [hdecomp]; exact abs_sub _ _
      rw [abs_mul, abs_of_pos hp0_pos, abs_mul, abs_of_pos hp0_pos] at h1
      exact h1.trans (add_le_add le_rfl hrem)
    have hdiv : |mF| ≤ |(d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd| +
        p0⁻¹ * SCPositive.expect μ (fun σ => |F σ - mF|) := by
      have h1 := (le_div_iff₀' hp0_pos).2 hp0_mul
      rw [add_div, mul_div_cancel_left₀ _ hp0_pos.ne', div_eq_inv_mul] at h1
      exact h1
    have hp0_inv : p0⁻¹ ≤ 1 + lamc d := by
      rw [inv_le_comm₀ hp0_pos (by linarith)]
      exact hp0_lb
    have hconc_nn : 0 ≤ SCPositive.expect μ (fun σ => |F σ - mF|) :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (hμ0 σ) (abs_nonneg _)
    have hterm2 : p0⁻¹ * SCPositive.expect μ (fun σ => |F σ - mF|) ≤
        (1 + lamc d) * (2 * Real.exp A0 * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ))) :=
      mul_le_mul hp0_inv hconc hconc_nn (by linarith)
    calc |mF|
        ≤ |(d : ℝ)⁻¹ - SCClock.hcOcc G lam (univ.erase t.tl) t.hd| +
            p0⁻¹ * SCPositive.expect μ (fun σ => |F σ - mF|) := hdiv
      _ ≤ Cbias * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) +
            (1 + lamc d) * (2 * Real.exp A0 * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ))) :=
          add_le_add hbias hterm2
      _ = (Cbias + (1 + lamc d) * (2 * Real.exp A0)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by
          ring
  have htri : SCPositive.expect μ (fun σ => |F σ|) ≤
      SCPositive.expect μ (fun σ => |F σ - mF|) + |mF| := by
    unfold SCPositive.expect
    have hpt : ∀ σ, |F σ| ≤ |F σ - mF| + |mF| := fun σ => by
      simpa [sub_add_cancel] using abs_add_le (F σ - mF) mF
    calc ∑ σ, μ σ * |F σ|
        ≤ ∑ σ, μ σ * (|F σ - mF| + |mF|) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ0 σ)
      _ = (∑ σ, μ σ * |F σ - mF|) + (∑ σ, μ σ) * |mF| := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ σ, μ σ * |F σ - mF|) + |mF| := by rw [hμ1, one_mul]
  calc SCPositive.expect μ (fun σ => |F σ|)
      ≤ SCPositive.expect μ (fun σ => |F σ - mF|) + |mF| := htri
    _ ≤ 2 * Real.exp A0 * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) +
          (Cbias + (1 + lamc d) * (2 * Real.exp A0)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) :=
        add_le_add hconc hmF_abs
    _ = Cmean * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := by rw [hCmeandef]; ring

/-! ## The target [D2] -/

/-- **[D2]** (`N.d2`, overlap.md:25-40): one-scale exponential moment bound for weighted failed
tests via `(H13)` (`tval_flipBound_of_h13`), `(F10)(II)` (`SCPositive.pos_nl`), and `greenLen`
column sums (`SCTransport.sl1_colSum`). -/
theorem N.d2_proof {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) : D2Stmt d := by
  intro c3 C3 Cbias ω Kt hc3 hCbias hω hKt
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set C3' : ℝ := max C3 c3
  have hC3'pos : 0 < C3' := lt_of_lt_of_le hc3 (le_max_right _ _)
  have hC3le : C3 ≤ C3' := le_max_left _ _
  -- Exponents (depend only on `c3, C3, ω`).
  set ζ : ℝ := min (1 / 2 : ℝ) (ω / (16 * C3'))
  have hζpos : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζC3 : ζ * C3' ≤ ω / 16 := by
    have h1 : ζ ≤ ω / (16 * C3') := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hC3'pos.le
    have : ω / (16 * C3') * C3' = ω / 16 := by field_simp [hC3'pos.ne']
    linarith
  set ε : ℝ := min (c3 / 64) (ω / 32)
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  set ξ : ℝ := min (c3 / 64) (ω / 24)
  have hξpos : 0 < ξ := lt_min (by positivity) (by positivity)
  -- Upstream analytic constants (independent of `Cw, L`).
  obtain ⟨CNL, hCNL, hNL⟩ := SCPositive.pos_nl hd
  obtain ⟨C13, hC13, hFlip⟩ := tval_flipBound_of_h13 hd Kt hKt hζpos
  obtain ⟨Cmean, hCmean0, hL1⟩ := single_test_L1_le hd hCM (C3 := C3) hc3 hCbias hKt
  have hη_mean : 0 < c3 / 16 - ε - ξ := by
    have h1 : ε ≤ c3 / 64 := min_le_left _ _
    have h2 : ξ ≤ c3 / 64 := min_le_left _ _
    linarith
  obtain ⟨Mmean, hMmean_pos, hpoly_mean⟩ := poly_le_rpow hd1 2 hη_mean
  have hη_nl : 0 < ω / 3 - (4 / 3 : ℝ) * ε - (4 / 3 : ℝ) * (ζ * C3') - ξ := by
    have h1 : ε ≤ ω / 32 := min_le_right _ _
    have h2 : ξ ≤ ω / 24 := min_le_right _ _
    linarith
  obtain ⟨Mnl, hMnl_pos, hpoly_nl⟩ := poly_le_rpow hd1 4 hη_nl
  set K : ℝ := 2 * (C3' + 1) * C13 with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ε, ξ, hεpos, hξpos, fun Cw L hCw hL => ?_⟩
  set CL : ℝ :=
    L * Cmean * Mmean +
      CNL * L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl with hCLdef
  have hCL0 : 0 ≤ CL := by
    have h1 : 0 ≤ L * Cmean * Mmean := by positivity
    have h2 : 0 ≤ CNL * L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCNL (Real.rpow_nonneg hL _))
        (Real.rpow_nonneg (mul_nonneg hK0 hCw) _)) hK0) hMnl_pos.le
    linarith
  refine ⟨CL, hCL0, ?_⟩
  intro V _ _ G _ hdeg lam hlam τ _ tst w S s hTstOK hw0 hwcap
  set μ := SCProb.hcMu G lam
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hμ0 : ∀ σ, 0 ≤ μ σ := SCPositive.hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, μ σ = 1 := SCPositive.hcMu_sum_one G hlam0
  set WS : ℝ := ∑ t ∈ S, w t with hWSdef
  have hWS0 : 0 ≤ WS := Finset.sum_nonneg fun t _ => hw0 t
  have hsingle_L1 : ∀ t ∈ S,
      SCPositive.expect μ (fun σ => |tval μ (tst t) σ|) ≤
        Cmean * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) := fun t ht =>
    hL1 V G hdeg lam hlam (tst t) s (hTstOK t ht).1 (hTstOK t ht).2
  -- Step 2: majorant `M_t = min 1 ((1 + s)^2 * |tval_t|)` and decomposition `logMGF = E + centLogMGF`.
  set M : τ → (V → Bool) → ℝ := fun t σ => min 1 (((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) σ|)
  set B : (V → Bool) → ℝ := fun σ => L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * M t σ
  have htfail_le_M : ∀ t ∈ S, ∀ σ, tfail μ (tst t) σ ≤ M t σ := by
    intro t ht σ
    have hsc : (tst t).sc = s := (hTstOK t ht).1
    unfold tfail
    simp only [M, hsc]
    split_ifs with hlt
    · refine le_min le_rfl ?_
      have hpos : (0 : ℝ) < ((1 : ℝ) + (s : ℝ)) ^ 2 := by positivity
      have := (inv_lt_iff_one_lt_mul₀' hpos).1 hlt
      linarith
    · exact le_min zero_le_one (by positivity)
  have hlog_mono : SCPositive.logMGF μ
      (fun σ => L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * tfail μ (tst t) σ) ≤
      SCPositive.logMGF μ B := by
    unfold SCPositive.logMGF
    refine logE_mono_supp hμ0 hμ1 fun σ _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (htfail_le_M t ht σ) (hw0 t))
      (mul_nonneg hL (Real.rpow_nonneg hd0.le _))
  -- Step 3: mean bound `E_μ B ≤ L * Cmean * Mmean * d^{-(ξ * s)} * WS`.
  have hmean_B : SCPositive.expect μ B ≤ L * Cmean * Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by
    have hE_eq : SCPositive.expect μ B =
        L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * SCPositive.expect μ (M t) := by
      unfold B SCPositive.expect
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun σ _ => by ring
    have hEM : ∀ t ∈ S, SCPositive.expect μ (M t) ≤
        ((1 : ℝ) + (s : ℝ)) ^ 2 * (Cmean * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ))) := fun t ht => by
      have h1 : SCPositive.expect μ (M t) ≤
          ((1 : ℝ) + (s : ℝ)) ^ 2 * SCPositive.expect μ (fun σ => |tval μ (tst t) σ|) := by
        unfold SCPositive.expect
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ => ?_
        have hle : M t σ ≤ ((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) σ| := min_le_right _ _
        calc μ σ * M t σ ≤ μ σ * (((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) σ|) :=
              mul_le_mul_of_nonneg_left hle (hμ0 σ)
          _ = ((1 : ℝ) + (s : ℝ)) ^ 2 * (μ σ * |tval μ (tst t) σ|) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left (hsingle_L1 t ht) (by positivity))
    have hpoly_m : ((1 : ℝ) + (s : ℝ)) ^ 2 *
        ((d : ℝ) ^ (ε * (s : ℝ)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ))) ≤
        Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) := by
      have hp := hpoly_mean s
      have hsplit : (d : ℝ) ^ (ε * (s : ℝ)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)) =
          (d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg hd0.le, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
        congr 1; ring
      have hpos : 0 < (d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)) := Real.rpow_pos_of_pos hd0 _
      rw [hsplit]
      calc ((1 : ℝ) + (s : ℝ)) ^ 2 *
            ((d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)))⁻¹)
          ≤ (Mmean * (d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ))) *
            ((d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg hd0.le _) (inv_nonneg.2 hpos.le))
        _ = Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) *
            ((d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)) *
              ((d : ℝ) ^ ((c3 / 16 - ε - ξ) * (s : ℝ)))⁻¹) := by ring
        _ = Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) := by rw [mul_inv_cancel₀ hpos.ne', mul_one]
    rw [hE_eq]
    calc L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * SCPositive.expect μ (M t)
        ≤ L * (d : ℝ) ^ (ε * (s : ℝ)) *
            ∑ t ∈ S, w t * (((1 : ℝ) + (s : ℝ)) ^ 2 * (Cmean * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hEM t ht) (hw0 t))
            (mul_nonneg hL (Real.rpow_nonneg hd0.le _))
      _ = L * Cmean * (((1 : ℝ) + (s : ℝ)) ^ 2 *
            ((d : ℝ) ^ (ε * (s : ℝ)) * (d : ℝ) ^ (-(c3 / 16) * (s : ℝ)))) * WS := by
          rw [← Finset.sum_mul, ← hWSdef]; ring
      _ ≤ L * Cmean * (Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ)))) * WS :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_m (mul_nonneg hL hCmean0)) hWS0
      _ = L * Cmean * Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by ring
  -- Step 4: aggregate flip bound `h`, `‖h‖₁`, `‖h‖_∞`, and `(F10)(II)` (`SCPositive.pos_nl`).
  set a : τ → V → ℝ := fun t z =>
    ∑ γ ∈ (tst t).br.P.filter (fun γ => (tst t).br.lab γ = z),
      C13 * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))
  have ha_nn : ∀ t z, 0 ≤ a t z := fun t z =>
    Finset.sum_nonneg fun γ _ => mul_nonneg hC13 (Real.rpow_nonneg hd0.le _)
  set h : V → ℝ := fun z => ((1 : ℝ) + (s : ℝ)) ^ 2 * ∑ t ∈ S, w t * a t z
  have hh_nn : ∀ z, 0 ≤ h z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hw0 t) (ha_nn t z))
  set H : V → ℝ := fun z => L * (d : ℝ) ^ (ε * (s : ℝ)) * h z
  have hH_nn : ∀ z, 0 ≤ H z := fun z =>
    mul_nonneg (mul_nonneg hL (Real.rpow_nonneg hd0.le _)) (hh_nn z)
  have hfb_B : SCPositive.IsFlipBound G lam B H := by
    intro σ z h1 h2
    have hdiff : B σ - B (SCProb.flipAt σ z) =
        L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * (M t σ - M t (SCProb.flipAt σ z)) := by
      simp only [B, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hL (Real.rpow_nonneg hd0.le _))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL (Real.rpow_nonneg hd0.le _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [abs_mul, abs_of_nonneg (hw0 t)]
    have hMt : |M t σ - M t (SCProb.flipAt σ z)| ≤ ((1 : ℝ) + (s : ℝ)) ^ 2 * a t z := by
      have h1' := abs_min_one_sub_le
        (((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) σ|)
        (((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) (SCProb.flipAt σ z)|)
      have h2' : abs (((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) σ| -
          ((1 : ℝ) + (s : ℝ)) ^ 2 * |tval μ (tst t) (SCProb.flipAt σ z)|) =
          ((1 : ℝ) + (s : ℝ)) ^ 2 *
            abs (|tval μ (tst t) σ| - |tval μ (tst t) (SCProb.flipAt σ z)|) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have h3' := abs_abs_sub_abs_le_abs_sub (tval μ (tst t) σ)
        (tval μ (tst t) (SCProb.flipAt σ z))
      have h4' := hFlip V G hdeg hCM lam hlam c3 C3 Cbias (tst t) (hTstOK t ht).2 σ z h1 h2
      exact h1'.trans (h2'.le.trans (mul_le_mul_of_nonneg_left (h3'.trans h4') (by positivity)))
    calc w t * |M t σ - M t (SCProb.flipAt σ z)|
        ≤ w t * (((1 : ℝ) + (s : ℝ)) ^ 2 * a t z) := mul_le_mul_of_nonneg_left hMt (hw0 t)
      _ = ((1 : ℝ) + (s : ℝ)) ^ 2 * (w t * a t z) := by ring
  have hh_l1 : ∑ z : V, h z ≤ K * ((1 : ℝ) + (s : ℝ)) ^ 3 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * WS := by
    calc ∑ z : V, h z
        = ((1 : ℝ) + (s : ℝ)) ^ 2 * ∑ z : V, ∑ t ∈ S, w t * a t z := by
          simp only [h]; rw [← Finset.mul_sum]
      _ = ((1 : ℝ) + (s : ℝ)) ^ 2 * ∑ t ∈ S, w t * ∑ z : V, a t z := by
          apply congrArg (((1 : ℝ) + (s : ℝ)) ^ 2 * ·)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 : ℝ) + (s : ℝ)) ^ 2 *
            ∑ t ∈ S, w t * (K * (1 + (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ))) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw0 t))
            (by positivity)
          rw [hKdef]
          exact leaf_flip_l1_le hd hdeg hC3le hC3'pos.le hζpos hC13
            (hTstOK t ht).1 (hTstOK t ht).2
      _ = K * ((1 : ℝ) + (s : ℝ)) ^ 3 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * WS := by
          rw [← Finset.sum_mul, ← hWSdef]; ring
  set Minf : ℝ := K * Cw * ((1 : ℝ) + (s : ℝ)) ^ 3 * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ))
  have hMinf_nn : 0 ≤ Minf :=
    mul_nonneg (mul_nonneg (mul_nonneg hK0 hCw) (by positivity)) (Real.rpow_nonneg hd0.le _)
  have hh_inf : ∀ z : V, h z ≤ Minf := by
    intro z
    have hgroup : ∑ t ∈ S, w t * a t z =
        ∑ v : V, ∑ t ∈ S.filter (fun t => (tst t).hd = v), w t * a t z :=
      (Finset.sum_fiberwise_of_maps_to (s := S) (t := (univ : Finset V))
        (g := fun t => (tst t).hd) (f := fun t => w t * a t z)
        (fun _ _ => Finset.mem_univ _)).symm
    have hinner : ∑ t ∈ S, w t * a t z ≤
        K * Cw * (1 + (s : ℝ)) * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) := by
      rw [hgroup]
      have hfac0 : 0 ≤ C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) :=
        mul_nonneg hC13 (Real.rpow_nonneg hd0.le _)
      have hGnn : ∀ v : V, 0 ≤ ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k v z :=
        fun v => Finset.sum_nonneg fun k _ => SCPos0.greenLen_nonneg G d k v z
      calc ∑ v : V, ∑ t ∈ S.filter (fun t => (tst t).hd = v), w t * a t z
          ≤ ∑ v : V, ∑ t ∈ S.filter (fun t => (tst t).hd = v),
              w t * (C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
                ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k v z) := by
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun t ht => ?_
            obtain ⟨htS, htv⟩ := Finset.mem_filter.1 ht
            refine mul_le_mul_of_nonneg_left ?_ (hw0 t)
            have hle := leaf_flip_le_greenLen hd hC3le hC3'pos.le hζpos hC13
              (hTstOK t htS).1 (hTstOK t htS).2 z
            rwa [htv] at hle
        _ = ∑ v : V, (∑ t ∈ S.filter (fun t => (tst t).hd = v), w t) *
              (C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
                ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k v z) := by
            refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ v : V, (Cw * (d : ℝ) ^ (-(ω * (s : ℝ)))) *
              (C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) *
                ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), Walks.greenLen G d k v z) := by
            refine Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right (hwcap v) (mul_nonneg hfac0 (hGnn v))
        _ = ∑ v : V, ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1),
              C13 * Cw * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) * Walks.greenLen G d k v z := by
            have hcomb : (d : ℝ) ^ (-(ω * (s : ℝ))) * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) =
                (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) := by
              rw [← Real.rpow_add hd0]
              have hexp : -(ω * (s : ℝ)) + ζ * C3' * (s : ℝ) = (ζ * C3' - ω) * (s : ℝ) := by ring
              rw [hexp]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc Cw * (d : ℝ) ^ (-(ω * (s : ℝ))) *
                  (C13 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * Walks.greenLen G d k v z)
                = C13 * Cw * ((d : ℝ) ^ (-(ω * (s : ℝ))) * (d : ℝ) ^ (ζ * C3' * (s : ℝ))) *
                    Walks.greenLen G d k v z := by ring
              _ = C13 * Cw * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) * Walks.greenLen G d k v z := by
                  rw [hcomb]
        _ = C13 * Cw * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) *
              ∑ k ∈ range (⌊C3' * (s : ℝ)⌋₊ + 1), ∑ v : V, Walks.greenLen G d k v z := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ C13 * Cw * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) * (2 * (C3' + 1) * (1 + (s : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_range_colSum_greenLen hd G hdeg hC3'pos.le s z)
              (mul_nonneg (mul_nonneg hC13 hCw) (Real.rpow_nonneg hd0.le _))
        _ = K * Cw * (1 + (s : ℝ)) * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ)) := by
            rw [hKdef]; ring
    calc h z = ((1 : ℝ) + (s : ℝ)) ^ 2 * ∑ t ∈ S, w t * a t z := rfl
      _ ≤ ((1 : ℝ) + (s : ℝ)) ^ 2 *
            (K * Cw * (1 + (s : ℝ)) * (d : ℝ) ^ ((ζ * C3' - ω) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = Minf := by simp only [Minf]; ring
  have hcent_B : SCPositive.centLogMGF μ B ≤
      CNL * L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
        (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by
    have hnl := hNL V G hdeg lam hlam B H hH_nn hfb_B
    have hHpull : ∑ z : V, H z ^ ((4 : ℝ) / 3) =
        L ^ ((4 : ℝ) / 3) * (d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
          ∑ z : V, h z ^ ((4 : ℝ) / 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [H]
      rw [Real.mul_rpow (mul_nonneg hL (Real.rpow_nonneg hd0.le _)) (hh_nn z),
        Real.mul_rpow hL (Real.rpow_nonneg hd0.le _), ← Real.rpow_mul hd0.le]
      have hexp : ε * (s : ℝ) * ((4 : ℝ) / 3) = (4 / 3 : ℝ) * ε * (s : ℝ) := by ring
      rw [hexp]
    have hMinf_rpow : Minf ^ ((1 : ℝ) / 3) =
        (K * Cw) ^ ((1 : ℝ) / 3) * ((1 : ℝ) + (s : ℝ)) *
          (d : ℝ) ^ (((ζ * C3' - ω) / 3) * (s : ℝ)) := by
      simp only [Minf]
      have h13 : (((1 : ℝ) + (s : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) = (1 : ℝ) + (s : ℝ) := by
        rw [← Real.rpow_natCast ((1 : ℝ) + (s : ℝ)) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hK0 hCw) (by positivity)) (Real.rpow_nonneg hd0.le _),
        Real.mul_rpow (mul_nonneg hK0 hCw) (by positivity), h13, ← Real.rpow_mul hd0.le]
      have hexp : (ζ * C3' - ω) * (s : ℝ) * ((1 : ℝ) / 3) = ((ζ * C3' - ω) / 3) * (s : ℝ) := by ring
      rw [hexp]
    have hpoly4 : ((1 : ℝ) + (s : ℝ)) ^ 4 *
        ((d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
          ((d : ℝ) ^ (((ζ * C3' - ω) / 3) * (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ)))) ≤
        Mnl * (d : ℝ) ^ (-(ξ * (s : ℝ))) := by
      have hp := hpoly_nl s
      set η := ω / 3 - (4 / 3 : ℝ) * ε - (4 / 3 : ℝ) * (ζ * C3') - ξ
      have hpos : 0 < (d : ℝ) ^ (η * (s : ℝ)) := Real.rpow_pos_of_pos hd0 _
      have hsplit : (d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
          ((d : ℝ) ^ (((ζ * C3' - ω) / 3) * (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ))) =
          (d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ (η * (s : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg hd0.le, ← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
        congr 1; simp only [η]; ring
      rw [hsplit]
      calc ((1 : ℝ) + (s : ℝ)) ^ 4 * ((d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ (η * (s : ℝ)))⁻¹)
          ≤ (Mnl * (d : ℝ) ^ (η * (s : ℝ))) *
              ((d : ℝ) ^ (-(ξ * (s : ℝ))) * ((d : ℝ) ^ (η * (s : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_right hp
              (mul_nonneg (Real.rpow_nonneg hd0.le _) (inv_nonneg.2 hpos.le))
        _ = Mnl * (d : ℝ) ^ (-(ξ * (s : ℝ))) *
              ((d : ℝ) ^ (η * (s : ℝ)) * ((d : ℝ) ^ (η * (s : ℝ)))⁻¹) := by ring
        _ = Mnl * (d : ℝ) ^ (-(ξ * (s : ℝ))) := by rw [mul_inv_cancel₀ hpos.ne', mul_one]
    have hinterp := rpow_four_thirds_sum_le univ h Minf (fun z _ => hh_nn z) hMinf_nn (fun z _ => hh_inf z)
    have hsum_H : ∑ z : V, H z ^ ((4 : ℝ) / 3) ≤
        L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
          (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by
      rw [hHpull]
      calc L ^ ((4 : ℝ) / 3) * (d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) * ∑ z : V, h z ^ ((4 : ℝ) / 3)
          ≤ L ^ ((4 : ℝ) / 3) * (d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
              (Minf ^ ((1 : ℝ) / 3) * ∑ z : V, h z) :=
            mul_le_mul_of_nonneg_left hinterp
              (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hd0.le _))
        _ ≤ L ^ ((4 : ℝ) / 3) * (d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
              (Minf ^ ((1 : ℝ) / 3) *
                (K * ((1 : ℝ) + (s : ℝ)) ^ 3 * (d : ℝ) ^ (ζ * C3' * (s : ℝ)) * WS)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hh_l1 (Real.rpow_nonneg hMinf_nn _))
              (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hd0.le _))
        _ = L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K *
              (((1 : ℝ) + (s : ℝ)) ^ 4 *
                ((d : ℝ) ^ ((4 / 3 : ℝ) * ε * (s : ℝ)) *
                  ((d : ℝ) ^ (((ζ * C3' - ω) / 3) * (s : ℝ)) * (d : ℝ) ^ (ζ * C3' * (s : ℝ))))) *
              WS := by
            rw [hMinf_rpow]; ring
        _ ≤ L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K *
              (Mnl * (d : ℝ) ^ (-(ξ * (s : ℝ)))) * WS :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly4
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hL _)
                  (Real.rpow_nonneg (mul_nonneg hK0 hCw) _)) hK0))
              hWS0
        _ = L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
              (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by ring
    calc SCPositive.centLogMGF μ B
        ≤ CNL * ∑ z : V, H z ^ ((4 : ℝ) / 3) := hnl
      _ ≤ CNL * (L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
            (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS) := mul_le_mul_of_nonneg_left hsum_H hCNL
      _ = CNL * L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
            (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by ring
  -- Step 5: assemble.
  calc SCPositive.logMGF μ
        (fun σ => L * (d : ℝ) ^ (ε * (s : ℝ)) * ∑ t ∈ S, w t * tfail μ (tst t) σ)
      ≤ SCPositive.logMGF μ B := hlog_mono
    _ = SCPositive.expect μ B + SCPositive.centLogMGF μ B := logMGF_eq_expect_add_cent hμ0 hμ1 B
    _ ≤ L * Cmean * Mmean * (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS +
          CNL * L ^ ((4 : ℝ) / 3) * (K * Cw) ^ ((1 : ℝ) / 3) * K * Mnl *
            (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := add_le_add hmean_B hcent_B
    _ = CL * (d : ℝ) ^ (-(ξ * (s : ℝ))) * WS := by rw [hCLdef]; ring

end CritFPTAS.SCOverlap
