import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCCutsPreN_p9_norm
import CritFPTAS.SCCutsPreN_p8

/-!
# SC-OVERLAP node `N.cut_rp`: proof of frozen `CutRpStmt` (`overlap.md:52–59`, `heat.md` (H12)/(H13))

Proves `CritFPTAS.SCOverlap.N.cut_rp_proof` verbatim for the frozen node `N.cut_rp` from
`SCCutsPre.CutMarkovStmt`, root `SCHeat.h12_flip`, `SCHeat.h13_route`, `SCRP.rp_eps`,
`SCCutsPre.N.p9_norm_aux.{isCut_pinTree,isCut_isBalanced,isCut_multBound,predObs_scale_two,mem_P_ne_nil}`,
`SCCutsPre.N.p8_aux.sRow_mem`, and `SCOverlapAsm.{yrow_eq_rowObs_full,mrow_eq_rowObs_fwd_hcMu}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS

/-- Row-level RP angle estimate from `P7Stmt` (`cuts.md:73–78`; preserved helper). -/
theorem Ls_of_rp_cut_rp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (hP7 : SCCutsPre.P7Stmt d)
    (lam : V → ℝ) (O : Finset V) (hlo : ∀ v, 0 ≤ lam v ∧ lam v ≤ CritFPTAS.lamc d)
    (hcrit : ∀ v, v ∉ O → lam v = CritFPTAS.lamc d) (a z : V) (hadj : G.Adj a z)
    (hz : lam z = CritFPTAS.lamc d) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
        C * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))) := by
  obtain ⟨C, hC0, hbound⟩ := hP7
  exact ⟨C, hC0, hbound V G hdeg lam O hlo hcrit a z J hadj hz hJ⟩

namespace CutRpAux

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A site with zero activity is never occupied on the support of `hcMu`. -/
private lemma hcMu_eq_zero_of_lam_zero {lam : V → ℝ} {v : V} (hv : lam v = 0)
    {τ : V → Bool} (hτ : τ v = true) : SCProb.hcMu G lam τ = 0 := by
  have hvmem : v ∈ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτ]
  have hw : SCProb.hcWeight G lam τ = 0 := by
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_eq_zero hvmem hv
    · rfl
  unfold SCProb.hcMu
  rw [hw, zero_div]

/-- When `lam x = 0`, `Mrow` vanishes identically. -/
private lemma mrow_eq_zero_of_lam_zero {lam : V → ℝ} {a x : V} (hx : lam x = 0)
    (T : SCCutsPre.Cut V d) (σ : V → Bool) :
    SCCutsPre.Mrow (SCProb.hcMu G lam) a x T σ = 0 := by
  set μ := SCProb.hcMu G lam
  have hEx : SCCutsPre.Ex μ (SCCutsPre.occB x) = 0 := by
    unfold SCCutsPre.Ex
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : τ x = true
    · rw [show μ τ = 0 from hcMu_eq_zero_of_lam_zero hx hτ, zero_mul]
    · simp [SCCutsPre.occB, hτ]
  have hs : SCCutsPre.sRow μ a x = 0 := by
    unfold SCCutsPre.sRow
    rw [hEx, zero_div]
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  have hnum : ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then
      μ τ * SCCutsPre.Yrow μ a x τ else 0) = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs
    · unfold SCCutsPre.Yrow
      rw [hs, zero_mul, zero_sub, mul_neg]
      by_cases hτ : τ x = true
      · rw [show μ τ = 0 from hcMu_eq_zero_of_lam_zero hx hτ, zero_mul, neg_zero]
      · simp [SCCutsPre.occB, hτ]
    · rfl
  rw [hnum, zero_div]

/-- A positive-mass configuration guarantees a positive conditional fiber denominator. -/
private lemma condE_den_pos {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    {σ : V → Bool} (hσ : 0 < μ σ) :
    0 < ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
  refine lt_of_lt_of_le hσ ?_
  have hle := Finset.single_le_sum (s := (univ : Finset (V → Bool)))
    (f := fun τ => if (∀ z ∈ B, τ z = σ z) then μ τ else 0)
    (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ)
  simpa using hle

/-- When `a ∈ bdry d T`, `Mrow` splits off the deterministic boundary term `sRow * (1 - σ_a)`. -/
private lemma mrow_eq_add_of_mem_bdry {μ : (V → Bool) → ℝ} {a x : V} {T : SCCutsPre.Cut V d}
    (hroot : T.lab [] = x) (ha : a ∈ SCCutsPre.bdry d T) {σ : V → Bool}
    (hden : 0 < ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then μ τ else 0) :
    SCCutsPre.Mrow μ a x T σ =
      SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a σ) +
        SCCutsPre.Mcut μ T (SCCutsPre.rowObs T 0 (-1) (fun _ => 0)) σ := by
  set B := SCCutsPre.bdry d T
  set D := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  set c := SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a σ)
  have hsplit : ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.Yrow μ a x τ else 0) =
      c * D + ∑ τ, (if (∀ z ∈ B, τ z = σ z) then
        μ τ * SCCutsPre.rowObs T 0 (-1) (fun _ => 0) τ else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · have hτa : τ a = σ a := h a ha
      have hocc : SCCutsPre.occB a τ = SCCutsPre.occB a σ := by simp [SCCutsPre.occB, hτa]
      unfold SCCutsPre.Yrow SCCutsPre.rowObs
      rw [hocc, hroot]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      ring
    · simp
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  change (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.Yrow μ a x τ else 0) / D =
    c + (∑ τ, if (∀ z ∈ B, τ z = σ z) then
      μ τ * SCCutsPre.rowObs T 0 (-1) (fun _ => 0) τ else 0) / D
  rw [hsplit, add_div, mul_div_cancel_right₀ c hden.ne']

/-- Every interior vertex of a cut has at most `slotCount` used slots. -/
private lemma kidCount_le_slotCount (hdeg : ∀ v, G.degree v ≤ d + 1) {a x : V}
    (hadj : G.Adj a x) {pre : Option V} {T : SCCutsPre.Cut V d}
    (hCut : SCCutsPre.IsCut G d x pre T) (hPre : pre = none ∨ pre = some a)
    {u : List (Fin (d + 1))} (hu : u ∈ T.S) :
    SCCutsPre.kidCount d T u ≤ SCCutsPre.slotCount d pre u := by
  by_cases hu0 : u = []
  · subst hu0
    rcases hPre with rfl | rfl
    · unfold SCCutsPre.kidCount SCCutsPre.slotCount
      simp only [and_self, ↓reduceIte]
      exact (Finset.card_le_univ _).trans (by simp)
    · unfold SCCutsPre.kidCount SCCutsPre.slotCount
      simp only [reduceCtorEq, and_false, ↓reduceIte]
      set U := univ.filter (fun j : Fin (d + 1) => [] ++ [j] ∈ T.S ∪ T.P)
      have ha_mem : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x a).2 hadj.symm
      have hmaps : ∀ j ∈ U, T.lab [j] ∈ (G.neighborFinset x).erase a := by
        intro j hj
        have hj' : [] ++ [j] ∈ T.S ∪ T.P := (mem_filter.1 hj).2
        refine mem_erase.2 ⟨?_, (SimpleGraph.mem_neighborFinset G x _).2 ?_⟩
        · intro heq
          exact (hCut.no_back [] j hj').2 rfl (congrArg some heq.symm)
        · have h1 := hCut.adj [j] (by simpa using hj') (by simp)
          simpa [hCut.root_lab] using h1
      have hinj : Set.InjOn (fun j : Fin (d + 1) => T.lab [j]) (U : Set (Fin (d + 1))) := by
        intro j₁ hj₁ j₂ hj₂ heq
        exact hCut.kids_inj [] j₁ j₂ (mem_filter.1 hj₁).2 (mem_filter.1 hj₂).2 heq
      have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
      rw [Finset.card_erase_of_mem ha_mem, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have hxdeg := hdeg x
      omega
  · unfold SCCutsPre.kidCount SCCutsPre.slotCount
    simp only [hu0, false_and, ↓reduceIte]
    have hpt := SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hCut (lamLo := lamc d)
      (lam := fun _ => lamc d) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    exact hpt.branch u hu0

/-- Completing missing slots of a balanced cut with formal vacant pins preserves `pinS` (hence
`msgW`) and produces a critical regular balanced pinned tree (`SCHeat.PinTree`, `IsBalanced`,
`IsCritReg`). -/
private lemma exists_vacant_completion (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo : ℝ} {lam : V → ℝ}
    {a x : V} {pre : Option V} {Kb : ℕ} {T : SCCutsPre.Cut V d}
    (hadj : G.Adj a x) (hCut : SCCutsPre.IsCut G d x pre T)
    (hBal : SCCutsPre.IsBal d pre Kb T) (hPre : pre = none ∨ pre = some a)
    (hlam : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d)
    (hcritS : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d) :
    ∃ (P' : Finset (List (Fin (d + 1)))) (lab' : List (Fin (d + 1)) → Option V),
      T.P ⊆ P' ∧
      SCHeat.PinTree d lamLo T.S P' (fun γ => lam (T.lab γ)) ∧
      SCHeat.IsBalanced (Kb : ℝ) T.S P' ∧
      SCHeat.IsCritReg d T.S P' (fun γ => lam (T.lab γ)) ∧
      ∀ (σ : V → Bool),
        SCHeat.pinS T.S P' lab' (fun o => Option.elim o false σ) =
          SCHeat.pinS T.S T.P T.lab σ := by
  classical
  let used : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun u =>
    univ.filter (fun j : Fin (d + 1) => u ++ [j] ∈ T.S ∪ T.P)
  let unused : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun u => univ \ used u
  have hex : ∀ u : List (Fin (d + 1)),
      ∃ E : Finset (Fin (d + 1)), E ⊆ unused u ∧ E.card = SCCutsPre.missing d pre T u := by
    intro u
    refine Finset.exists_subset_card_eq ?_
    have hcard_un : (unused u).card = (d + 1) - SCCutsPre.kidCount d T u := by
      have hsub : used u ⊆ univ := subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      rfl
    have hslot : SCCutsPre.slotCount d pre u ≤ d + 1 := by
      unfold SCCutsPre.slotCount; split_ifs <;> omega
    unfold SCCutsPre.missing
    omega
  let extra : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun u => Classical.choose (hex u)
  have hex_sub : ∀ u, extra u ⊆ unused u := fun u => (Classical.choose_spec (hex u)).1
  have hex_card : ∀ u, (extra u).card = SCCutsPre.missing d pre T u :=
    fun u => (Classical.choose_spec (hex u)).2
  let Pvac : Finset (List (Fin (d + 1))) :=
    T.S.biUnion (fun u => (extra u).image (fun j => u ++ [j]))
  let P' : Finset (List (Fin (d + 1))) := T.P ∪ Pvac
  let lab' : List (Fin (d + 1)) → Option V := fun γ => if γ ∈ T.P then some (T.lab γ) else none
  have hmem_Pvac : ∀ γ, γ ∈ Pvac ↔ ∃ u ∈ T.S, ∃ j ∈ extra u, u ++ [j] = γ := by
    intro γ
    simp [Pvac]
  have hmem_Pvac_app : ∀ (u : List (Fin (d + 1))) (j : Fin (d + 1)),
      u ++ [j] ∈ Pvac ↔ u ∈ T.S ∧ j ∈ extra u := by
    intro u j
    rw [hmem_Pvac]
    constructor
    · rintro ⟨u', hu', j', hj', heq⟩
      have hpair := List.append_inj' heq (by simp)
      rcases hpair with ⟨rfl, hj⟩
      simp only [List.cons.injEq, and_true] at hj
      subst hj
      exact ⟨hu', hj'⟩
    · rintro ⟨hu, hj⟩
      exact ⟨u, hu, j, hj, rfl⟩
  have hPvac_not_SP : ∀ γ ∈ Pvac, γ ∉ T.S ∪ T.P := by
    intro γ hγ
    obtain ⟨u, _, j, hj, rfl⟩ := (hmem_Pvac γ).1 hγ
    have hj_un : j ∈ unused u := hex_sub u hj
    have hj_nu : j ∉ used u := (Finset.mem_sdiff.1 hj_un).2
    simpa [used] using hj_nu
  have hdisj_SP' : Disjoint T.S P' := by
    rw [Finset.disjoint_left]
    intro γ hS hP'
    rcases mem_union.1 hP' with hP | hV
    · exact Finset.disjoint_left.1 hCut.disj hS hP
    · exact hPvac_not_SP γ hV (mem_union_left _ hS)
  have hkids_S : ∀ u ∈ T.S,
      (univ.filter (fun j : Fin (d + 1) => u ++ [j] ∈ T.S ∪ P')).card =
        SCCutsPre.slotCount d pre u := by
    intro u hu
    have hfilt : univ.filter (fun j : Fin (d + 1) => u ++ [j] ∈ T.S ∪ P') =
        used u ∪ extra u := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, used, P']
      constructor
      · rintro (hS | hP | hV)
        · exact Or.inl (Or.inl hS)
        · exact Or.inl (Or.inr hP)
        · exact Or.inr ((hmem_Pvac_app u j).1 hV).2
      · rintro ((hS | hP) | hE)
        · exact Or.inl hS
        · exact Or.inr (Or.inl hP)
        · exact Or.inr (Or.inr ((hmem_Pvac_app u j).2 ⟨hu, hE⟩))
    have hdisj_ue : Disjoint (used u) (extra u) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_sdiff.1 (hex_sub u h2)).2 h1
    rw [hfilt, Finset.card_union_of_disjoint hdisj_ue, hex_card u]
    have hle := kidCount_le_slotCount hdeg hadj hCut hPre hu
    change SCCutsPre.kidCount d T u + (SCCutsPre.slotCount d pre u - SCCutsPre.kidCount d T u) =
      SCCutsPre.slotCount d pre u
    omega
  refine ⟨P', lab', subset_union_left, ?_, ?_, ?_, ?_⟩
  · -- `PinTree`
    refine
      { root_mem := hCut.root_mem
        card_le := by simp
        disj := hdisj_SP'
        pin_par := fun γ hγ => by
          rcases mem_union.1 hγ with hP | hV
          · have hne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hP
            exact ⟨hne, hCut.par_mem γ (mem_union_right _ hP) hne⟩
          · obtain ⟨u, hu, j, _, rfl⟩ := (hmem_Pvac γ).1 hV
            exact ⟨by simp, by simpa using hu⟩
        branch := fun u hu0 => by
          by_cases huS : u ∈ T.S
          · rw [hkids_S u huS]
            unfold SCCutsPre.slotCount
            simp [hu0]
          · have hemp : univ.filter (fun j : Fin (d + 1) => u ++ [j] ∈ T.S ∪ P') = ∅ := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_union, notMem_empty, iff_false, P']
              rintro (hS | hP | hV)
              · exact huS (by simpa using hCut.par_mem (u ++ [j]) (mem_union_left _ hS) (by simp))
              · exact huS (by simpa using hCut.par_mem (u ++ [j]) (mem_union_right _ hP) (by simp))
              · exact huS ((hmem_Pvac_app u j).1 hV).1
            rw [hemp]; simp
        lam_lo := fun v hv => (hlam v hv).1
        lam_hi := fun v hv => (hlam v hv).2 }
  · -- `IsBalanced`
    have hrel : ∀ v ∈ T.S, ∀ γ ∈ P', v <+: γ →
        γ.length - v.length ∈ SCCutsPre.relDepths d pre T v := by
      intro v hv γ hγ hpre
      rcases mem_union.1 hγ with hP | hV
      · exact mem_union_left _ (mem_image.2 ⟨γ, mem_filter.2 ⟨hP, hpre⟩, rfl⟩)
      · obtain ⟨u, hu, j, hj, rfl⟩ := (hmem_Pvac γ).1 hV
        have hmiss_pos : 0 < SCCutsPre.missing d pre T u := by
          rw [← hex_card u]
          exact Finset.card_pos.2 ⟨j, hj⟩
        have hvu : v <+: u := by
          rcases List.prefix_concat_iff.1 hpre with heq | hvu
          · exfalso
            exact hPvac_not_SP (u ++ [j]) ((hmem_Pvac_app u j).2 ⟨hu, hj⟩)
              (mem_union_left _ (heq ▸ hv))
          · exact hvu
        have hlen : (u ++ [j]).length = u.length + 1 := by simp
        rw [hlen]
        exact mem_union_right _
          (mem_image.2 ⟨u, mem_filter.2 ⟨hu, hvu, hmiss_pos⟩, rfl⟩)
    intro v hv γ hγ γ' hγ' hpre hpre'
    exact_mod_cast hBal v hv _ (hrel v hv γ hγ hpre) _ (hrel v hv γ' hγ' hpre')
  · -- `IsCritReg`
    refine ⟨hcritS, fun v hv => ?_⟩
    rw [hkids_S v hv]
    unfold SCCutsPre.slotCount
    split_ifs <;> omega
  · -- `pinS` invariance
    intro σ
    ext v
    simp only [SCHeat.pinS, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h γ hγ hdrop
      have h1 := h γ (mem_union_left _ hγ) hdrop
      simpa [lab', hγ] using h1
    · intro h γ hγ hdrop
      by_cases hγP : γ ∈ T.P
      · simpa [lab', hγP] using h γ hγP hdrop
      · simp [lab', hγP]

end helpers

end CutRpAux

/-- **[CUT-RP]** (`N.cut_rp`, `overlap.md:52–59`, `heat.md` (H12)/(H13)). -/
theorem N.cut_rp_proof {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) :
    CutRpStmt d := by
  intro lamLo Kb hlo hKb
  have hKbR : (1 : ℝ) ≤ (Kb : ℝ) := by exact_mod_cast hKb
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨C₀, C12, hC12, hH12⟩ := SCHeat.h12_flip hd hlo (Kb : ℝ) hKbR (d + 1)
  obtain ⟨C13, hC13, hH13⟩ := SCHeat.h13_route hd hlo (Kb : ℝ) hKbR C₀
  set Crp : ℝ := max 1 (2 * C12) with hCrp_def
  have hCrp1 : 1 ≤ Crp := le_max_left _ _
  have hCrp2 : 2 * C12 ≤ Crp := le_max_right _ _
  have hCrp12 : C12 ≤ Crp := by linarith
  have hCrp0 : 0 ≤ Crp := by linarith
  refine ⟨C₀, Crp, hCrp0, fun ζ hζ => ?_⟩
  obtain ⟨Cε, hCε, heps⟩ := SCRP.rp_eps (c := C13) hd1 hζ
  set C : ℝ := C13 * Cε + (d : ℝ) with hC_def
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro V _ _ G _ hdeg lam O a x pre T hLamOK hCrit hadj hCut hBal hPre hIntOut hVac hNone
  set μ := SCProb.hcMu G lam with hμ_def
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ) with hlamT_def
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hLamOK v with h0 | ⟨h1, _⟩
    · linarith
    · linarith
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCCutsPre.N.p9_norm_aux.hcMu_nonneg G hlam0
  -- Case split on `lam x = 0`
  by_cases hx0 : lam x = 0
  · -- Degenerate zero-root case: `Mrow ≡ 0` and `cutRpW ≡ 0`
    have hM0 : ∀ σ, SCCutsPre.Mrow μ a x T σ = 0 := CutRpAux.mrow_eq_zero_of_lam_zero hx0 T
    have hW0 : ∀ lf σ, cutRpW lam x T C₀ lf σ = 0 := fun lf σ => by
      simp [cutRpW, hx0]
    refine ⟨fun σ _ z => ?_, fun lf σ _ => ?_⟩
    · have hfd : SCCutsPre.flipDiff μ (SCCutsPre.Mrow μ a x T) z σ = 0 := by
        unfold SCCutsPre.flipDiff
        split_ifs
        · rw [hM0, hM0, sub_self]
        · rfl
      rw [hfd, abs_zero]
      simp [hW0]
    · rw [hW0]
      exact ⟨le_rfl, mul_nonneg hC0 (Real.rpow_nonneg hd0.le _)⟩
  · -- Positive-root case: `lam` lies in `[lamLo, lamc d]` on `T.S` and is critical off `[]`
    have hx_rng : lamLo ≤ lam x ∧ lam x ≤ lamc d := (hLamOK x).resolve_left hx0
    have hlo_lc : lamLo ≤ lamc d := hx_rng.1.trans hx_rng.2
    have hcritS : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d :=
      fun γ hγ hne => hCrit (T.lab γ) (hIntOut γ hγ hne)
    have hlamS : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d := by
      intro γ hγ
      by_cases hne : γ = []
      · subst hne; rw [hCut.root_lab]; exact hx_rng
      · rw [hcritS γ hγ hne]; exact ⟨hlo_lc, le_rfl⟩
    have hlamS_pos : ∀ γ ∈ T.S, 0 < lam (T.lab γ) :=
      fun γ hγ => lt_of_lt_of_le hlo (hlamS γ hγ).1
    have hPT : SCHeat.PinTree d lamLo T.S T.P lamT :=
      SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hCut hlamS
    have hBalT : SCHeat.IsBalanced (Kb : ℝ) T.S T.P :=
      SCCutsPre.N.p9_norm_aux.isCut_isBalanced hBal
    have hMultT : SCHeat.MultBound (d + 1) T.P T.lab :=
      SCCutsPre.N.p9_norm_aux.isCut_multBound hdeg hCut
    have htr0 : ∀ σ lf, 0 ≤ SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf :=
      fun σ lf => SCRP.truncRoute_nonneg (SCHeat.msgW_nonneg _ _ _ _ _) _ _
    have hW_ge_tr : ∀ σ lf, lf ∈ T.P →
        SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf ≤ cutRpW lam x T C₀ lf σ := by
      intro σ lf hlf
      unfold cutRpW
      rw [if_neg (by push Not; exact ⟨hx0, hlf⟩)]
      have hadd : (0 : ℝ) ≤ if lf.length = 1 then 1 else 0 := by split_ifs <;> norm_num
      linarith
    have hW_nn : ∀ σ lf, 0 ≤ cutRpW lam x T C₀ lf σ := by
      intro σ lf
      unfold cutRpW
      split_ifs <;> linarith [htr0 σ lf]
    constructor
    · -- Part 1: RP sensitivity decomposition of `flipDiff`
      intro σ hσ z
      unfold SCCutsPre.flipDiff
      split_ifs with hfeas
      swap
      · rw [abs_zero]
        exact Finset.sum_nonneg fun lf _ => mul_nonneg hCrp0 (hW_nn σ lf)
      obtain ⟨ht_pos, hf_pos⟩ := hfeas
      have hdt := CutRpAux.condE_den_pos hμ0 (SCCutsPre.bdry d T) ht_pos
      have hdf := CutRpAux.condE_den_pos hμ0 (SCCutsPre.bdry d T) hf_pos
      rcases hPre with rfl | rfl
      · -- Subcase 1B: full cut (`pre = none`), so `O = ∅` and `μ = muC G d`
        have hO : O = ∅ := hNone rfl
        have hlam_eq : lam = fun _ => lamc d := by
          funext v; exact hCrit v (by rw [hO]; exact notMem_empty v)
        have hμ_eq : μ = SCCutsPre.muC G d := by
          rw [hμ_def, hlam_eq]; rfl
        obtain ⟨hs0, hs1⟩ : 0 ≤ SCCutsPre.sRow μ a x ∧ SCCutsPre.sRow μ a x ≤ 1 := by
          rw [hμ_eq]; exact SCCutsPre.N.p8_aux.sRow_mem hd G hadj
        -- Locate predecessor `a` at some root slot `k`
        have hcomp := hCut.complete [] hCut.root_mem a (by rw [hCut.root_lab]; exact hadj.symm)
        rcases hcomp with ⟨hnil, _⟩ | ⟨_, hpre_eq⟩ | ⟨k, hkmem, hklab⟩
        · exact absurd rfl hnil
        · exact absurd hpre_eq (by simp)
        · simp only [List.nil_append] at hkmem hklab
          rcases mem_union.1 hkmem with hkS | hkP
          · -- Subcase 1B(i): `[k] ∈ T.S`
            set w : Fin (d + 1) → ℝ := fun j => if j = k then -(SCCutsPre.sRow μ a x) else 0
            have hw_int : ∀ j, w j ≠ 0 → [j] ∈ T.S := by
              intro j hj
              by_cases hjk : j = k
              · subst hjk; exact hkS
              · exfalso; exact hj (by simp [w, hjk])
            have hY : SCCutsPre.Yrow μ a x =
                SCCutsPre.rowObs T (SCCutsPre.sRow μ a x) (-1) w :=
              yrow_eq_rowObs_full μ T a x k hCut.root_lab hklab
            have hMt : SCCutsPre.Mrow μ a x T (Function.update σ z true) =
                SCCutsPre.sRow μ a x +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) (-1) w := by
              unfold SCCutsPre.Mrow
              rw [hY]
              exact hCM V G lam hlam0 x none T hCut hlamS_pos hVac
                (SCCutsPre.sRow μ a x) (-1) w hw_int (Function.update σ z true) hdt
            have hMf : SCCutsPre.Mrow μ a x T (Function.update σ z false) =
                SCCutsPre.sRow μ a x +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) (-1) w := by
              unfold SCCutsPre.Mrow
              rw [hY]
              exact hCM V G lam hlam0 x none T hCut hlamS_pos hVac
                (SCCutsPre.sRow μ a x) (-1) w hw_int (Function.update σ z false) hdf
            have hobs_half : |((-1 : ℝ) / 2)| + ∑ j, |w j / 2| ≤ 1 := by
              have hsum : ∑ j, |w j / 2| = |SCCutsPre.sRow μ a x| / 2 := by
                have hite : ∀ j, |w j / 2| = if j = k then |SCCutsPre.sRow μ a x| / 2 else 0 := by
                  intro j
                  by_cases hjk : j = k
                  · simp [w, hjk, abs_div]
                  · simp [w, hjk]
                simp [hite]
              rw [hsum, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg hs0]
              linarith
            have hflip := hH12 (Fin (d + 1)) V T.S T.P T.lab lamT hPT hBalT hMultT
              ((-1 : ℝ) / 2) (fun j => w j / 2) hobs_half σ z
            rw [hMt, hMf, add_sub_add_left_eq_sub,
              SCCutsPre.N.p9_norm_aux.predObs_scale_two _ _ _ _ (Function.update σ z true),
              SCCutsPre.N.p9_norm_aux.predObs_scale_two _ _ _ _ (Function.update σ z false),
              ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) ((-1) / 2)
                    (fun j => w j / 2) -
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) ((-1) / 2)
                    (fun j => w j / 2)|
                ≤ 2 * ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                    C12 * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf :=
                  mul_le_mul_of_nonneg_left hflip (by norm_num)
              _ = ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                    (2 * C12) * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), Crp * cutRpW lam x T C₀ lf σ := by
                  refine Finset.sum_le_sum fun lf hlf => ?_
                  exact mul_le_mul hCrp2 (hW_ge_tr σ lf (mem_filter.1 hlf).1) (htr0 σ lf) hCrp0
          · -- Subcase 1B(ii): `[k] ∈ T.P`, so `a ∈ bdry d T`
            have ha_bdry : a ∈ SCCutsPre.bdry d T := mem_image.2 ⟨[k], hkP, hklab⟩
            have hMt : SCCutsPre.Mrow μ a x T (Function.update σ z true) =
                SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a (Function.update σ z true)) +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) (-1) (fun _ => 0) := by
              rw [CutRpAux.mrow_eq_add_of_mem_bdry hCut.root_lab ha_bdry hdt,
                hCM V G lam hlam0 x none T hCut hlamS_pos hVac 0 (-1) (fun _ => 0)
                  (fun _ h => absurd rfl h) (Function.update σ z true) hdt, zero_add]
            have hMf : SCCutsPre.Mrow μ a x T (Function.update σ z false) =
                SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a (Function.update σ z false)) +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) (-1) (fun _ => 0) := by
              rw [CutRpAux.mrow_eq_add_of_mem_bdry hCut.root_lab ha_bdry hdf,
                hCM V G lam hlam0 x none T hCut hlamS_pos hVac 0 (-1) (fun _ => 0)
                  (fun _ h => absurd rfl h) (Function.update σ z false) hdf, zero_add]
            have hobs1 : |(-1 : ℝ)| + ∑ _j : Fin (d + 1), |(0 : ℝ)| ≤ 1 := by simp
            have hflip := hH12 (Fin (d + 1)) V T.S T.P T.lab lamT hPT hBalT hMultT
              (-1) (fun _ => 0) hobs1 σ z
            rw [hMt, hMf]
            have hdiff :
                (SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a (Function.update σ z true)) +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) (-1) (fun _ => 0)) -
                (SCCutsPre.sRow μ a x * (1 - SCCutsPre.occB a (Function.update σ z false)) +
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) (-1) (fun _ => 0)) =
                SCCutsPre.sRow μ a x *
                  ((1 - SCCutsPre.occB a (Function.update σ z true)) -
                    (1 - SCCutsPre.occB a (Function.update σ z false))) +
                (SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) (-1) (fun _ => 0) -
                  SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) (-1) (fun _ => 0)) := by
              ring
            rw [hdiff]
            by_cases hza : z = a
            · subst hza
              have hterm1 : |SCCutsPre.sRow μ z x *
                  ((1 - SCCutsPre.occB z (Function.update σ z true)) -
                    (1 - SCCutsPre.occB z (Function.update σ z false)))| ≤ 1 := by
                simp only [Function.update_self, SCCutsPre.occB, ↓reduceIte, Bool.false_eq_true,
                  sub_self, sub_zero, zero_sub, mul_neg, mul_one, abs_neg, abs_of_nonneg hs0]
                exact hs1
              have hk_filt : [k] ∈ T.P.filter (fun lf => T.lab lf = z) :=
                mem_filter.2 ⟨hkP, hklab⟩
              have hsplit_rhs :
                  ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), Crp * cutRpW lam x T C₀ lf σ =
                    (∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                      Crp * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf) +
                    (∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                      Crp * (if lf.length = 1 then 1 else 0)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun lf hlf => ?_
                have hlfP : lf ∈ T.P := (mem_filter.1 hlf).1
                unfold cutRpW
                rw [if_neg (by push Not; exact ⟨hx0, hlfP⟩), mul_add]
              have hsum1 :
                  ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                    C12 * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf ≤
                  ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                    Crp * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf :=
                Finset.sum_le_sum fun lf _ => mul_le_mul_of_nonneg_right hCrp12 (htr0 σ lf)
              have hsum2 : (1 : ℝ) ≤ ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z),
                  Crp * (if lf.length = 1 then 1 else 0) := by
                have hle := Finset.single_le_sum
                  (f := fun lf : List (Fin (d + 1)) => Crp * (if lf.length = 1 then 1 else 0))
                  (fun lf _ => mul_nonneg hCrp0 (by split_ifs <;> norm_num)) hk_filt
                have h1 : Crp * (if ([k] : List (Fin (d + 1))).length = 1 then (1 : ℝ) else 0) =
                    Crp := by simp
                rw [h1] at hle
                exact hCrp1.trans hle
              rw [hsplit_rhs]
              exact (abs_add_le _ _).trans (by linarith)
            · have hterm1 : SCCutsPre.sRow μ a x *
                  ((1 - SCCutsPre.occB a (Function.update σ z true)) -
                    (1 - SCCutsPre.occB a (Function.update σ z false))) = 0 := by
                simp [SCCutsPre.occB, Function.update_of_ne (Ne.symm hza)]
              rw [hterm1, zero_add]
              refine hflip.trans (Finset.sum_le_sum fun lf hlf => ?_)
              exact mul_le_mul hCrp12 (hW_ge_tr σ lf (mem_filter.1 hlf).1) (htr0 σ lf) hCrp0
      · -- Subcase 1A: forward cut (`pre = some a`), so `lam a = 0`
        have hM_eq := mrow_eq_rowObs_fwd_hcMu G lam T a x hCut.root_lab (hVac a rfl)
        have hMt : SCCutsPre.Mrow μ a x T (Function.update σ z true) =
            SCCutsPre.sRow μ a x +
              SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z true) (-1) (fun _ => 0) := by
          rw [hμ_def, hM_eq]
          exact hCM V G lam hlam0 x (some a) T hCut hlamS_pos hVac
            (SCCutsPre.sRow μ a x) (-1) (fun _ => 0) (fun _ h => absurd rfl h)
            (Function.update σ z true) hdt
        have hMf : SCCutsPre.Mrow μ a x T (Function.update σ z false) =
            SCCutsPre.sRow μ a x +
              SCHeat.predObs T.S T.P T.lab lamT (Function.update σ z false) (-1) (fun _ => 0) := by
          rw [hμ_def, hM_eq]
          exact hCM V G lam hlam0 x (some a) T hCut hlamS_pos hVac
            (SCCutsPre.sRow μ a x) (-1) (fun _ => 0) (fun _ h => absurd rfl h)
            (Function.update σ z false) hdf
        have hobs1 : |(-1 : ℝ)| + ∑ _j : Fin (d + 1), |(0 : ℝ)| ≤ 1 := by simp
        have hflip := hH12 (Fin (d + 1)) V T.S T.P T.lab lamT hPT hBalT hMultT
          (-1) (fun _ => 0) hobs1 σ z
        rw [hMt, hMf, add_sub_add_left_eq_sub]
        refine hflip.trans (Finset.sum_le_sum fun lf hlf => ?_)
        exact mul_le_mul hCrp12 (hW_ge_tr σ lf (mem_filter.1 hlf).1) (htr0 σ lf) hCrp0
    · -- Part 2: rough bound `cutRpW ≤ C * d^{-(1 - ζ) * |lf|}` via vacant-pin completion + `h13_route`
      obtain ⟨P', lab', hPsub, hPT', hBal', hCrit', hpinS⟩ :=
        CutRpAux.exists_vacant_completion hdeg hadj hCut hBal hPre hlamS hcritS
      intro lf σ _
      refine ⟨hW_nn σ lf, ?_⟩
      by_cases hlf : lf ∈ T.P
      swap
      · unfold cutRpW
        rw [if_pos (Or.inr hlf)]
        exact mul_nonneg hC0 (Real.rpow_nonneg hd0.le _)
      have hmsg_eq : SCHeat.msgW T.S P' lab' lamT (fun o => Option.elim o false σ) =
          SCHeat.msgW T.S T.P T.lab lamT σ := by
        unfold SCHeat.msgW
        rw [hpinS σ]
      have hroute := hH13 (Fin (d + 1)) (Option V) T.S P' lab' lamT hPT' hBal' hCrit'
        (fun o => Option.elim o false σ) lf (hPsub hlf)
      rw [hmsg_eq] at hroute
      have hpow_eq : ((d : ℝ)⁻¹) ^ lf.length * (d : ℝ) ^ (ζ * (lf.length : ℝ)) =
          (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := by
        rw [show -(1 - ζ) * (lf.length : ℝ) = -(lf.length : ℝ) + ζ * (lf.length : ℝ) by ring,
          Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
      have htr_le : SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf ≤
          C13 * Cε * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := by
        calc SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf
            ≤ C13 * ((d : ℝ)⁻¹) ^ lf.length * Real.exp (C13 * Real.sqrt lf.length) := hroute
          _ ≤ C13 * ((d : ℝ)⁻¹) ^ lf.length * (Cε * (d : ℝ) ^ (ζ * (lf.length : ℝ))) :=
              mul_le_mul_of_nonneg_left (heps lf.length) (mul_nonneg hC13 (by positivity))
          _ = C13 * Cε * (((d : ℝ)⁻¹) ^ lf.length * (d : ℝ) ^ (ζ * (lf.length : ℝ))) := by ring
          _ = C13 * Cε * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := by rw [hpow_eq]
      have hdep1 : (if lf.length = 1 then (1 : ℝ) else 0) ≤
          (d : ℝ) * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)) := by
        split_ifs with hlen1
        · rw [hlen1]
          have hexp : (-1 : ℝ) ≤ -(1 - ζ) * ((1 : ℕ) : ℝ) := by simp; linarith
          have hrp : (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (-(1 - ζ) * ((1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_neg_one (d : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hd1.le hexp
          calc (1 : ℝ) = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd0.ne').symm
            _ ≤ (d : ℝ) * (d : ℝ) ^ (-(1 - ζ) * ((1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hrp hd0.le
        · exact mul_nonneg hd0.le (Real.rpow_nonneg hd0.le _)
      unfold cutRpW
      rw [if_neg (by push Not; exact ⟨hx0, hlf⟩), hC_def, add_mul]
      linarith

end CritFPTAS.SCOverlap
