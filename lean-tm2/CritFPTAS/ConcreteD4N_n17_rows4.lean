import CritFPTAS.ConcreteD4Defs
import CritFPTAS.sngreenN_bare_path_mass
import CritFPTAS.snprobFinal
import CritFPTAS.SCPathCountBasic
import CritFPTAS.SCCutsPreFinal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# ConcreteD v4 node proof: `n17_rows4` (`levels.md:249–255`; RD13-design §5)

Verbatim copy (namespace `CritFPTAS.ConcreteD4.N17`) of §§1–4 of the v3 proof file `ConcreteDN_n17_rows.lean`
(agy, snapshot 2026-12-25 18:43, sha256 in `reports/CONCRETED4-design.md` §3): the sorry-free theorem
`n17_rows_of_ellOnS` (LV-N17 ⇒ (N17) R3 for the row forecast data, under the `P.S`-locality `EllOnS`), without
the v3 file's last theorem `n17_rows_proof` (one `sorry`, the missing `EllOnS`) and without its §5 (the
counterexample mechanism, not needed here). `n17_rows4_proof` restates it as the v4 node `N17Rows4Stmt`
(`EllOnS4` is `EllOnS` verbatim).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteD4.N17

open Finset Real
open CritFPTAS.ConcreteD CritFPTAS.AH CritFPTAS.SC.Phi

/-! ## 1. `P.S`-locality (`restrictS`, `EllOnS`) and A-LAW (`muC P.GS d` ↔ `spinLaw P`) -/

section Law

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Restrict a Boolean configuration to `S`, setting sites outside `S` to `false`. -/
def restrictS (S : Finset V) (σ : V → Bool) : V → Bool :=
  fun u => if u ∈ S then σ u else false

/-- The missing `P.S`-locality hypothesis on `ellC rp` for long levels rows (`levels.md:242`). -/
def EllOnS (P : DirectedProblem V d) {t co nR : ℕ} (rp : RowRep V d t co nR) : Prop :=
  ∀ i ∈ rowsL rp, rp.short i = false → ∀ σ : V → Bool,
    ellC rp i σ = ellC rp i (restrictS P.S σ)

private lemma restrictS_bv {S I : Finset V} (hI : I ⊆ S) :
    restrictS S (bv I) = bv I := by
  funext u
  unfold restrictS bv
  split_ifs with hu
  · rfl
  · simp [show u ∉ I from fun h => hu (hI h)]

private lemma restrictS_bv_union {S J K : Finset V} (hJ : J ⊆ S) (hK : K ⊆ Sᶜ) :
    restrictS S (bv (J ∪ K)) = bv J := by
  funext u
  unfold restrictS bv
  split_ifs with hu
  · have huK : u ∉ K := fun h => (mem_compl.1 (hK h)) hu
    simp [huK]
  · simp [show u ∉ J from fun h => hu (hJ h)]

private lemma isIndep_GS_union_iff (P : DirectedProblem V d) {J K : Finset V}
    (hJ : J ⊆ P.S) (hK : K ⊆ P.Sᶜ) :
    IsIndep P.GS (J ∪ K) ↔ IsIndep P.G J := by
  unfold IsIndep DirectedProblem.GS
  simp only [mem_union]
  constructor
  · intro h u hu v hv hadj
    exact h u (Or.inl hu) v (Or.inl hv) ⟨hadj, hJ hu, hJ hv⟩
  · intro h u hu v hv hadj
    rcases hu with huJ | huK
    · rcases hv with hvJ | hvK
      · exact h u huJ v hvJ hadj.1
      · exact (mem_compl.1 (hK hvK)) hadj.2.2
    · exact (mem_compl.1 (hK huK)) hadj.2.1

private lemma spinLaw_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (σ : Finset V) :
    0 ≤ μ13 P σ := by
  unfold μ13 Hid2.spinLaw AH.gibbsW
  split_ifs
  · exact div_nonneg (pow_nonneg (lamc_pos hd).le _) (Z_pos (lamc_pos hd).le P.S).le
  · exact le_rfl

private lemma spinLaw_sum_one (hd : 2 ≤ d) (P : DirectedProblem V d) :
    ∑ σ : Finset V, μ13 P σ = 1 := by
  unfold μ13 Hid2.spinLaw
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact AH.sum_gibbsW P hd

/-- Equivalence `(V → Bool) ≃ Finset V` via `occSet` and `bv` (`snprobN_hc_transfer.lean:38`). -/
private def occBvEquiv (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := SCProb.occSet
  invFun := bv
  left_inv σ := by funext z; simp [SCProb.occSet, bv]
  right_inv I := by ext z; simp [SCProb.occSet, bv]

/-- Unnormalized factorization of `hcWeight P.GS` across `P.S` and `P.Sᶜ` for `P.S`-local observables. -/
private lemma sum_hcWeight_GS_of_local (P : DirectedProblem V d) (g : (V → Bool) → ℝ)
    (hg : ∀ σ, g σ = g (restrictS P.S σ)) :
    ∑ σ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) σ * g σ =
      (∑ J ∈ indepSets P.G P.S, lamc d ^ J.card * g (bv J)) *
        (∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card) := by
  have h1 : ∑ σ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) σ * g σ =
      ∑ I : Finset V, (if IsIndep P.GS I then lamc d ^ I.card else 0) * g (bv I) := by
    refine Fintype.sum_equiv (occBvEquiv V) _ _ fun σ => ?_
    have hbv : bv (SCProb.occSet σ) = σ := (occBvEquiv V).left_inv σ
    simp only [occBvEquiv, Equiv.coe_fn_mk, SCProb.hcWeight, Finset.prod_const, hbv]
    rfl
  rw [h1]
  have h2 : ∑ I : Finset V, (if IsIndep P.GS I then lamc d ^ I.card else 0) * g (bv I) =
      ∑ p ∈ P.S.powerset ×ˢ P.Sᶜ.powerset,
        (if IsIndep P.G p.1 then lamc d ^ p.1.card * g (bv p.1) else 0) * lamc d ^ p.2.card := by
    refine Finset.sum_bij' (fun I _ => (I ∩ P.S, I \ P.S)) (fun p _ => p.1 ∪ p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro I _
      rw [mem_product, mem_powerset, mem_powerset]
      refine ⟨inter_subset_right, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩
    · intro _ _; exact mem_univ _
    · intro I _
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      by_cases hx : x ∈ P.S <;> simp [hx]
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
    · intro I _
      set J := I ∩ P.S
      set K := I \ P.S
      have hJ : J ⊆ P.S := inter_subset_right
      have hK : K ⊆ P.Sᶜ := fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
      have hJK : J ∪ K = I := by
        ext x; simp only [J, K, mem_union, mem_inter, mem_sdiff]
        by_cases hx : x ∈ P.S <;> simp [hx]
      have hdisj : Disjoint J K := disjoint_left.2 fun x hxJ hxK => (mem_sdiff.1 hxK).2 (hJ hxJ)
      have hcard : I.card = J.card + K.card := by rw [← hJK, card_union_of_disjoint hdisj]
      have hind : IsIndep P.GS I ↔ IsIndep P.G J := by
        rw [← hJK]; exact isIndep_GS_union_iff P hJ hK
      have hgloc : g (bv I) = g (bv J) := by
        rw [hg (bv I), ← hJK, restrictS_bv_union hJ hK, ← restrictS_bv hJ, ← hg (bv J)]
      simp only [hind, hcard, pow_add, hgloc]
      split_ifs <;> ring
  rw [h2, sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  congr 1
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext J; simp [indepSets]

/-- **A-LAW:** expectations of `P.S`-local observables under `muC P.GS d` equal expectations under `spinLaw P`. -/
theorem sum_muC_eq_sum_spinLaw (hd : 2 ≤ d) (P : DirectedProblem V d) (g : (V → Bool) → ℝ)
    (hg : ∀ σ, g σ = g (restrictS P.S σ)) :
    ∑ σ : V → Bool, SCCutsPre.muC P.GS d σ * g σ = ∑ J : Finset V, μ13 P J * g (bv J) := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hCout : 0 < ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle : lamc d ^ (∅ : Finset V).card ≤ ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card :=
      single_le_sum (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hden : ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      Z P.G (lamc d) P.S * ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card := by
    have h := sum_hcWeight_GS_of_local P (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at h
    exact h
  have hnum := sum_hcWeight_GS_of_local P g hg
  unfold SCCutsPre.muC SCProb.hcMu
  have hlhs : ∑ σ : V → Bool,
      SCProb.hcWeight P.GS (fun _ => lamc d) σ /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) * g σ =
      (∑ σ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) σ * g σ) /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) := by
    rw [sum_div]
    exact sum_congr rfl fun σ _ => by ring
  rw [hlhs, hnum, hden, mul_div_mul_right _ _ hCout.ne']
  unfold μ13 Hid2.spinLaw AH.gibbsW
  rw [sum_div]
  have hite : ∀ J : Finset V,
      (if J ∈ indepSets P.G P.S then lamc d ^ J.card / Z P.G (lamc d) P.S else 0) * g (bv J) =
      if J ∈ indepSets P.G P.S then lamc d ^ J.card / Z P.G (lamc d) P.S * g (bv J) else 0 :=
    fun J => by split_ifs <;> ring
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  exact sum_congr rfl fun J _ => by ring

/-- Marginals of `muC P.GS d` on `P.S` equal `AH.gibbsMarg P` (`AHBias.lean:90`). -/
theorem ex_muC_occB_eq_gibbsMarg (hd : 2 ≤ d) (P : DirectedProblem V d) {u : V} (hu : u ∈ P.S) :
    SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB u) = AH.gibbsMarg P u := by
  have hloc : ∀ σ : V → Bool, SCCutsPre.occB u σ = SCCutsPre.occB u (restrictS P.S σ) := fun σ => by
    simp [SCCutsPre.occB, restrictS, hu]
  unfold SCCutsPre.Ex
  rw [sum_muC_eq_sum_spinLaw hd P _ hloc]
  unfold μ13 Hid2.spinLaw AH.gibbsW AH.gibbsMarg AH.hardcoreProb
  rw [sum_div]
  have h1 : ∀ J : Finset V, (if J ∈ indepSets P.G P.S then
      lamc d ^ J.card / Z P.G (lamc d) P.S else 0) * SCCutsPre.occB u (bv J) =
      if J ∈ indepSets P.G P.S then
        lamc d ^ J.card / Z P.G (lamc d) P.S * SCCutsPre.occB u (bv J) else 0 := fun J => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  refine sum_congr rfl fun J _ => ?_
  unfold SCCutsPre.occB bv
  by_cases huJ : u ∈ J <;> simp [huJ]

/-! ### `P.S`-locality of `fcCut`, `rowT`, `rowS` -/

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

private lemma treeU_nil_mem (T : SCCutsPre.Cut V d) (r : ℕ) :
    ∀ γ ∈ (SCLevels.treeU T [] r).S ∪ (SCLevels.treeU T [] r).P, γ ∈ T.S ∪ T.P := by
  intro γ hγ
  simp only [SCLevels.treeU, SCLevels.subCut, SCLevels.truncCut, List.length_nil, List.drop_zero,
    List.nil_prefix, filter_true, image_id', mem_union, mem_filter] at hγ ⊢
  rcases hγ with ⟨hS, _⟩ | (⟨hP, _⟩ | ⟨hS, _⟩)
  · exact Or.inl hS
  · exact Or.inr hP
  · exact Or.inl hS

private lemma treeP_nil_mem (T : SCCutsPre.Cut V d) (pm : V → V → Bool) (r : ℕ)
    (hpar : ∀ γ ∈ T.S ∪ T.P, γ ≠ [] → γ.dropLast ∈ T.S) :
    ∀ γ ∈ (SCLevels.treeP T [] pm r).S ∪ (SCLevels.treeP T [] pm r).P, γ ∈ T.S ∪ T.P := by
  intro γ hγ
  simp only [SCLevels.treeP, SCLevels.promCut, mem_union, mem_filter] at hγ
  rcases hγ with ⟨hS, _⟩ | (⟨hP, _⟩ | ⟨hprom, _⟩)
  · exact treeU_nil_mem T r γ (mem_union.2 (Or.inl hS))
  · exact treeU_nil_mem T r γ (mem_union.2 (Or.inr hP))
  · simp only [SCLevels.promPar, mem_image, mem_filter] at hprom
    obtain ⟨δ, ⟨hδP, hδne, _⟩, rfl⟩ := hprom
    exact mem_union.2 (Or.inl (hpar δ (treeU_nil_mem T r δ (mem_union.2 (Or.inr hδP))) hδne))

private lemma fcCut_restrictS (P : DirectedProblem V d) {a : V} {T : SCCutsPre.Cut V d}
    (ha : a ∈ P.S) (hB : ∀ z ∈ SCCutsPre.bdry d T, z ∈ P.S) (σ : V → Bool) :
    SCLevels.fcCut P.GS d a T σ = SCLevels.fcCut P.GS d a T (restrictS P.S σ) := by
  unfold SCLevels.fcCut
  refine condE_congr_on _ _ _ fun z hz => ?_
  have hzS : z ∈ P.S := by
    rcases mem_insert.1 hz with rfl | hzB
    · exact ha
    · exact hB z hzB
  by_cases hza : z = a
  · subst hza; simp
  · simp [Function.update, hza, restrictS, hzS]

private lemma rowT_restrictS {t : ℕ} {ι : Type} (P : DirectedProblem V d) (w : Word d t)
    {K Cadm CB : ℕ} (F : SCLevels.LvRows V d ι) (i : ι)
    (hrow : SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB 1 F i) (hy : F.y i = [])
    (r : ℕ) (σ : V → Bool) :
    SCLevels.rowT P.GS (bbOf P w) F i r σ =
      SCLevels.rowT P.GS (bbOf P w) F i r (restrictS P.S σ) := by
  unfold SCLevels.rowT
  have ha : F.apre (bbOf P w) i ∈ P.S := by
    simp only [SCLevels.LvRows.apre, hy, ↓reduceIte]
    exact hrow.adj.2.1
  have hB : ∀ z ∈ SCCutsPre.bdry d (SCLevels.treeP (F.T i) (F.y i) (F.pm i) r), z ∈ P.S := by
    intro z hz
    rw [hy] at hz
    simp only [SCCutsPre.bdry, mem_image] at hz
    obtain ⟨γ, hγP, rfl⟩ := hz
    have hlab : (SCLevels.treeP (F.T i) [] (F.pm i) r).lab γ = (F.T i).lab γ := by
      simp [SCLevels.treeP, SCLevels.promCut, SCLevels.treeU, SCLevels.subCut, SCLevels.truncCut]
    rw [hlab]
    exact cut_lab_mem_S P hrow.adj hrow.adm.cut γ
      (treeP_nil_mem (F.T i) (F.pm i) r hrow.adm.cut.par_mem γ (mem_union.2 (Or.inr hγP)))
  exact fcCut_restrictS P ha hB σ

private lemma rowS_restrictS {t : ℕ} {ι : Type} (P : DirectedProblem V d) (w : Word d t)
    {K Cadm CB : ℕ} (F : SCLevels.LvRows V d ι) (i : ι)
    (hrow : SCLevels.RowOK P.GS d (bbOf P w) t K Cadm CB 1 F i) (hy : F.y i = [])
    (r : ℕ) (k : Fin 3) (σ : V → Bool) :
    SCLevels.rowS P.GS (bbOf P w) F r (i, k) σ =
      SCLevels.rowS P.GS (bbOf P w) F r (i, k) (restrictS P.S σ) := by
  have ha : F.apre (bbOf P w) i ∈ P.S := by
    simp only [SCLevels.LvRows.apre, hy, ↓reduceIte]
    exact hrow.adj.2.1
  have hBP : ∀ r', ∀ z ∈ SCCutsPre.bdry d (SCLevels.treeP (F.T i) (F.y i) (F.pm i) r'), z ∈ P.S := by
    intro r' z hz
    rw [hy] at hz
    simp only [SCCutsPre.bdry, mem_image] at hz
    obtain ⟨γ, hγP, rfl⟩ := hz
    have hlab : (SCLevels.treeP (F.T i) [] (F.pm i) r').lab γ = (F.T i).lab γ := by
      simp [SCLevels.treeP, SCLevels.promCut, SCLevels.treeU, SCLevels.subCut, SCLevels.truncCut]
    rw [hlab]
    exact cut_lab_mem_S P hrow.adj hrow.adm.cut γ
      (treeP_nil_mem (F.T i) (F.pm i) r' hrow.adm.cut.par_mem γ (mem_union.2 (Or.inr hγP)))
  have hBU : ∀ r', ∀ z ∈ SCCutsPre.bdry d (SCLevels.treeU (F.T i) (F.y i) r'), z ∈ P.S := by
    intro r' z hz
    rw [hy] at hz
    simp only [SCCutsPre.bdry, mem_image] at hz
    obtain ⟨γ, hγP, rfl⟩ := hz
    have hlab : (SCLevels.treeU (F.T i) [] r').lab γ = (F.T i).lab γ := by
      simp [SCLevels.treeU, SCLevels.subCut, SCLevels.truncCut]
    rw [hlab]
    exact cut_lab_mem_S P hrow.adj hrow.adm.cut γ
      (treeU_nil_mem (F.T i) r' γ (mem_union.2 (Or.inr hγP)))
  unfold SCLevels.rowS SCLevels.chg3
  fin_cases k
  · dsimp only
    rw [fcCut_restrictS P ha (hBP r) σ, fcCut_restrictS P ha (hBU r) σ]
  · dsimp only
    rw [fcCut_restrictS P ha (hBU r) σ, fcCut_restrictS P ha (hBU (r + 1)) σ]
  · dsimp only
    rw [fcCut_restrictS P ha (hBU (r + 1)) σ, fcCut_restrictS P ha (hBP (r + 1)) σ]

end Law

/-! ## 2. A-BIAS: lower vacancy bound, `sRow` vs `vertexCost`, backbone vs `pivAt`, `yBias` -/

section Bias

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Lower vacancy bound under `muC P.GS d`: `1 / (1 + λ_c) ≤ 1 - E[σ_a]` (`levels.md:255`). -/
private lemma one_sub_ex_occB_ge (hd : 2 ≤ d) (P : DirectedProblem V d) (a : V) :
    1 / (1 + lamc d) ≤ 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hwt0 : ∀ τ : V → Bool, 0 ≤ SCProb.hcWeight P.GS (fun _ => lamc d) τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact prod_nonneg fun _ _ => hlam.le
    · exact le_rfl
  have hZpos : 0 < ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
    have h0 : 0 < SCProb.hcWeight P.GS (fun _ => lamc d) (fun _ => false) := by
      unfold SCProb.hcWeight
      have hemp : SCProb.occSet (fun _ : V => false) = ∅ := by ext x; simp [SCProb.occSet]
      rw [hemp, if_pos (by simp [IsIndep]), prod_empty]
      exact one_pos
    exact lt_of_lt_of_le h0 (single_le_sum (fun τ _ => hwt0 τ) (mem_univ _))
  set S1 : Finset (V → Bool) := univ.filter (fun σ => σ a = true)
  set S0 : Finset (V → Bool) := univ.filter (fun σ => σ a = false)
  have hratio : ∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ ≤
      lamc d * ∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ := by
    rw [mul_sum]
    have hbij : ∑ σ ∈ S1, lamc d * SCProb.hcWeight P.GS (fun _ => lamc d) (Function.update σ a false) =
        ∑ τ ∈ S0, lamc d * SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
      refine Finset.sum_bij' (fun σ _ => Function.update σ a false)
        (fun τ _ => Function.update τ a true) ?_ ?_ ?_ ?_ ?_
      · intro σ _; simp [S0]
      · intro τ _; simp [S1]
      · intro σ hσ
        funext x
        by_cases hxa : x = a
        · subst hxa; simp [(mem_filter.1 hσ).2]
        · simp [Function.update, hxa]
      · intro τ hτ
        funext x
        by_cases hxa : x = a
        · subst hxa; simp [(mem_filter.1 hτ).2]
        · simp [Function.update, hxa]
      · intro _ _; rfl
    rw [← hbij]
    refine sum_le_sum fun σ hσ => ?_
    have hσa : σ a = true := (mem_filter.1 hσ).2
    have ha_mem : a ∈ SCProb.occSet σ := by simp [SCProb.occSet, hσa]
    have hocc : SCProb.occSet (Function.update σ a false) = (SCProb.occSet σ).erase a := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [SCProb.occSet]
      · simp [SCProb.occSet, Function.update, hxa]
    unfold SCProb.hcWeight
    split_ifs with h1 h2
    · rw [hocc]
      exact le_of_eq (Finset.mul_prod_erase (SCProb.occSet σ) (fun _ => lamc d) ha_mem).symm
    · exfalso
      apply h2
      rw [hocc]
      intro u hu v hv
      exact h1 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
    · exact mul_nonneg hlam.le (prod_nonneg fun _ _ => hlam.le)
    · simp
  have hpart : (∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ) +
      (∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ) =
      ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
    have hdisj : Disjoint S1 S0 := disjoint_left.2 fun σ h1 h0 => by
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h0).2; simp_all
    have hunion : S1 ∪ S0 = univ := by
      ext σ; simp only [S1, S0, mem_union, mem_filter, mem_univ, true_and]
      cases σ a <;> simp
    rw [← sum_union hdisj, hunion]
  have hex : SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) =
      (∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ) /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) := by
    unfold SCCutsPre.Ex SCCutsPre.muC SCProb.hcMu SCCutsPre.occB
    rw [sum_div]
    have h1 : ∀ σ : V → Bool,
        SCProb.hcWeight P.GS (fun _ => lamc d) σ /
          (∑ τ, SCProb.hcWeight P.GS (fun _ => lamc d) τ) * (if σ a = true then 1 else 0) =
        if σ a = true then
          SCProb.hcWeight P.GS (fun _ => lamc d) σ /
            (∑ τ, SCProb.hcWeight P.GS (fun _ => lamc d) τ) else 0 := fun σ => by
      split_ifs <;> ring
    simp_rw [h1, ← sum_filter]
    rfl
  have hone_sub : 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) =
      (∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ) /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) := by
    rw [hex, one_sub_div hZpos.ne', ← hpart]
    congr 1; ring
  rw [hone_sub, div_le_div_iff₀ (by linarith) hZpos]
  nlinarith

/-- Adjacent vertices cannot both be occupied: `E[σ_a] + E[σ_x] ≤ 1`. -/
private lemma ex_occB_add_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) {a x : V}
    (hadj : P.GS.Adj a x) :
    SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) +
      SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB x) ≤ 1 := by
  have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  unfold SCCutsPre.Ex
  rw [← sum_add_distrib]
  calc ∑ σ : V → Bool, (SCCutsPre.muC P.GS d σ * SCCutsPre.occB a σ +
          SCCutsPre.muC P.GS d σ * SCCutsPre.occB x σ)
      ≤ ∑ σ : V → Bool, SCCutsPre.muC P.GS d σ := by
        refine sum_le_sum fun σ _ => ?_
        by_cases hμ0 : SCCutsPre.muC P.GS d σ = 0
        · simp [hμ0]
        · have hpos : 0 < SCCutsPre.muC P.GS d σ := lt_of_le_of_ne (hprob.1 σ) (Ne.symm hμ0)
          have hind : IsIndep P.GS (SCProb.occSet σ) := by
            unfold SCCutsPre.muC SCProb.hcMu SCProb.hcWeight at hpos
            by_contra hni
            rw [if_neg hni, zero_div] at hpos
            exact lt_irrefl 0 hpos
          unfold SCCutsPre.occB
          cases ha : σ a <;> cases hx : σ x
          · simp; exact hprob.1 σ
          · simp
          · simp
          · exfalso
            exact hind a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hadj
    _ = 1 := hprob.2

/-- `(sRow - 1/d)^2 ≤ 1` for adjacent vertices in `P.GS` (used for the last pivot `p = t`). -/
private lemma sRow_sub_inv_d_sq_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) {a x : V}
    (hadj : P.GS.Adj a x) :
    (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)) ^ 2 ≤ 1 := by
  have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hden : 0 < 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) (one_sub_ex_occB_ge hd P a)
  have hnum0 : 0 ≤ SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB x) :=
    sum_nonneg fun σ _ => mul_nonneg (hprob.1 σ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
  have hsum := ex_occB_add_le_one hd P hadj
  have hs0 : 0 ≤ SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x := div_nonneg hnum0 hden.le
  have hs1 : SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hd1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
  have habs : |SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [sq_abs (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ))]

/-- **A-BIAS (pointwise):** `(s_{ax} - 1/d)^2 ≤ 2(1 + λ_c)^2 vertexCost P a` (`levels.md:255`, `AHBias.lean:98`). -/
private lemma sRow_sub_inv_d_sq_le_vertexCost (hd : 2 ≤ d) (P : DirectedProblem V d) {a x : V}
    (hadj : P.GS.Adj a x) :
    (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)) ^ 2 ≤
      2 * (1 + lamc d) ^ 2 * AH.vertexCost P a := by
  have haS : a ∈ P.S := hadj.2.1
  have hxS : x ∈ P.S := hadj.2.2
  have hma : SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) = AH.gibbsMarg P a :=
    ex_muC_occB_eq_gibbsMarg hd P haS
  have hmx : SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB x) = AH.gibbsMarg P x :=
    ex_muC_occB_eq_gibbsMarg hd P hxS
  have hlb : 1 / (1 + lamc d) ≤ 1 - AH.gibbsMarg P a := hma ▸ one_sub_ex_occB_ge hd P a
  have hden : 0 < 1 - AH.gibbsMarg P a :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) hlb
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd1' : (d : ℝ) + 1 ≠ 0 := by linarith
  have hp0_ne : (1 : ℝ) - AH.p0 d ≠ 0 := sub_ne_zero.2 (AH.p0_lt_one (by omega)).ne'
  have hp_id : AH.p0 d / (1 - AH.p0 d) = 1 / (d : ℝ) := by
    unfold AH.p0
    field_simp [hd0.ne', hd1']
    ring
  have hdiff : SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ) =
      (AH.biasAt P x + (1 / (d : ℝ)) * AH.biasAt P a) / (1 - AH.gibbsMarg P a) := by
    unfold SCCutsPre.sRow AH.biasAt
    rw [hma, hmx, ← hp_id]
    field_simp [hden.ne', hp0_ne]
    ring
  have hinv_le : (1 - AH.gibbsMarg P a)⁻¹ ≤ 1 + lamc d := by
    rw [inv_le_comm₀ hden (by linarith [lamc_pos hd])]
    simpa [one_div] using hlb
  have hinv_sq : ((1 - AH.gibbsMarg P a)⁻¹) ^ 2 ≤ (1 + lamc d) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 hden.le) hinv_le 2
  have hinv_d_sq : (1 / (d : ℝ)) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]
    nlinarith
  have hpair : AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2 ≤ AH.vertexCost P a := by
    unfold AH.vertexCost
    have hne : x ≠ a := (P.GS.ne_of_adj hadj).symm
    have hxN : x ∈ P.GS.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj
    have hsub : ({a, x} : Finset V) ⊆ insert a (P.GS.neighborFinset a) := by
      intro z hz
      rcases mem_insert.1 hz with hza | hzx
      · rw [hza]; exact mem_insert_self a _
      · exact mem_insert_of_mem (mem_singleton.1 hzx ▸ hxN)
    have hsum2 : ∑ z ∈ ({a, x} : Finset V), AH.biasAt P z ^ 2 =
        AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2 := by
      rw [sum_pair hne.symm]
    rw [← hsum2]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [hdiff, div_eq_mul_inv, mul_pow]
  have hsq : (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤
      2 * (AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2) := by
    have h1 : (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤
        2 * AH.biasAt P x ^ 2 + 2 * (1 / (d : ℝ) * AH.biasAt P a) ^ 2 := by
      nlinarith [sq_nonneg (AH.biasAt P x - 1 / (d : ℝ) * AH.biasAt P a)]
    have h2 : (1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤ AH.biasAt P a ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hinv_d_sq
    linarith
  calc (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 * ((1 - AH.gibbsMarg P a)⁻¹) ^ 2
      ≤ (2 * (AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2)) * (1 + lamc d) ^ 2 :=
        mul_le_mul hsq hinv_sq (sq_nonneg _) (by positivity)
    _ ≤ (2 * AH.vertexCost P a) * (1 + lamc d) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 2 * (1 + lamc d) ^ 2 * AH.vertexCost P a := by ring

/-- The bare path of a bare-live word forms a `P.GS`-backbone (`ConcreteDN_bb_backbone.lean`). -/
private lemma bbOf_backbone (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (hw : (P.bareRun w).isSome) :
    SCLevels.IsBackbone P.GS (bbOf P w) t ∧
      SCLevels.bbList (bbOf P w) t = (SCGreen.barePath P w).reverse := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨⟨_, hnodup, hchain⟩, hlen, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  set l : List V := (SCGreen.barePath P w).reverse with hl_def
  have hl_len : l.length = t + 1 := by simp [hl_def, hlen]
  have hl_nodup : l.Nodup := List.nodup_reverse.2 hnodup
  have hl_chain : l.IsChain P.GS.Adj :=
    List.isChain_reverse.2 (hchain.imp fun _ _ h => h.symm)
  have hbb : ∀ (i : ℕ) (hi : i ≤ t), bbOf P w i = l[i]'(by omega) := fun i hi =>
    List.getD_eq_getElem l P.root (by omega)
  refine ⟨⟨fun k hk => ?_, fun i j hi hj hij => ?_⟩, ?_⟩
  · rw [hbb k (by omega), hbb (k + 1) (by omega)]
    exact List.isChain_iff_getElem.1 hl_chain k (by omega)
  · rw [hbb i hi, hbb j hj] at hij
    exact hl_nodup.getElem_inj_iff.1 hij
  · refine List.ext_getElem (by simp [SCLevels.bbList, hl_len]) fun i _ hi => ?_
    simp only [SCLevels.bbList, List.getElem_map, List.getElem_range]
    exact hbb i (by omega)

/-- Bare state at chronological departure `k` matches `barePath[t - k]` (`SCSparseN_ord_owner_asg.lean:21`). -/
private lemma bareAt_eq_barePath (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome → ∀ k : Fin t,
      ∃ bsk : BareState V,
        AH.bareAt P w k = some bsk ∧ (SCGreen.barePath P w)[t - k.1]? = some bsk.cur
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, -⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : (P.bareRun (Fin.tail w)).isSome := by rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨-, -, hhead0, -, -, -⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], ?_⟩
      rw [hbp, show t + 1 - (Fin.last t).1 = 1 by simp]
      cases hl : SCGreen.barePath P (Fin.tail w) with
      | nil => simp [hl] at hhead0
      | cons a rest =>
        simp only [hl, List.head?_cons] at hhead0
        simpa using hhead0
    · obtain ⟨bsk, hbak, hget⟩ := bareAt_eq_barePath P (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], ?_⟩
      rw [hbp, show t + 1 - k'.castSucc.1 = (t - k'.1) + 1 by simp only [Fin.val_castSucc]; omega,
        List.getElem?_cons_succ]
      exact hget

/-- On a bare-live word, `bbOf P w k` is the `k`-th departed pivot `AH.pivAt P w k` (`k < t`). -/
private lemma bbOf_eq_pivAt (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (hw : (P.bareRun w).isSome) (k : Fin t) :
    bbOf P w k.1 = AH.pivAt P w k := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨-, hlen, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  obtain ⟨bsk, hbak, hget⟩ := bareAt_eq_barePath P w hw k
  have hrev : (SCGreen.barePath P w).reverse.length = t + 1 := by simp [hlen]
  have hget_rev : ((SCGreen.barePath P w).reverse)[k.1]'(by omega) = bsk.cur := by
    rw [List.getElem_reverse]
    have hidx : (SCGreen.barePath P w).length - 1 - k.1 = t - k.1 := by omega
    have hlt : t - k.1 < (SCGreen.barePath P w).length := by omega
    rw [List.getElem?_eq_getElem hlt] at hget
    simpa [hidx] using Option.some.inj hget
  unfold bbOf AH.pivAt
  rw [List.getD_eq_getElem _ _ (by omega), hget_rev, hbak]

end Bias

/-! ## 3. Window weights, static-row pricing, per-window moment, and Jensen -/

section Windows

/-- Window-sum constant for `(m₁ + co) e^{-(b₀/2) m₁}` (`Probe3LEVELS.window_weight_sum`). -/
private def winW (b₀ : ℝ) (co : ℕ) : ℝ :=
  Real.exp (-(b₀ / 2)) / (1 - Real.exp (-(b₀ / 2))) ^ 2 +
    (co : ℝ) / (1 - Real.exp (-(b₀ / 2)))

private lemma winW_pos {b₀ : ℝ} {co : ℕ} (hb₀ : 0 < b₀) (hco : 1 ≤ co) : 0 < winW b₀ co := by
  have hq0 : 0 < Real.exp (-(b₀ / 2)) := Real.exp_pos _
  have hq1 : Real.exp (-(b₀ / 2)) < 1 := by
    simpa using Real.exp_lt_exp.2 (show -(b₀ / 2) < 0 by linarith)
  have h1q : 0 < 1 - Real.exp (-(b₀ / 2)) := by linarith
  have hco' : (0 : ℝ) < (co : ℝ) := by exact_mod_cast (by omega : 0 < co)
  unfold winW
  positivity

private lemma valid_len_off_bounds {d t co nR : ℕ} (hco : 1 ≤ co) {i : Idx13 d t co nR}
    (hi : i ∈ rowsV d t co nR) : i.len < t + 2 ∧ i.off < i.len + co := by
  classical
  simp only [rowsV, mem_filter, mem_univ, true_and] at hi
  cases i with
  | inl p =>
    simp only [Idx13.valid] at hi
    exact ⟨p.2.1.isLt, hi.2.2⟩
  | inr p =>
    exact ⟨by simp [Idx13.len], by simp [Idx13.off, Idx13.len]; omega⟩

private lemma win_index_sum {d t co nR : ℕ} (hco : 1 ≤ co) (s : Finset (Idx13 d t co nR))
    (hs : s ⊆ rowsV d t co nR) (f : Idx13 d t co nR → ℝ) :
    ∑ i ∈ s, f i =
      ∑ m₁ ∈ range (t + 2), ∑ o₁ ∈ range (m₁ + co),
        ∑ i ∈ s.filter (fun i => i.len = m₁ ∧ i.off = o₁), f i := by
  have h1 : ∑ i ∈ s, f i =
      ∑ m₁ ∈ range (t + 2), ∑ i ∈ s.filter (fun i => i.len = m₁), f i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Idx13.len) fun i hi =>
      mem_range.2 (valid_len_off_bounds hco (hs hi)).1]
  rw [h1]
  refine sum_congr rfl fun m₁ _ => ?_
  have h2 : ∑ i ∈ s.filter (fun i => i.len = m₁), f i =
      ∑ o₁ ∈ range (m₁ + co),
        ∑ i ∈ (s.filter (fun i => i.len = m₁)).filter (fun i => i.off = o₁), f i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Idx13.off) fun i hi => ?_]
    have hi' := mem_filter.1 hi
    have hb := (valid_len_off_bounds hco (hs hi'.1)).2
    rw [hi'.2] at hb
    exact mem_range.2 hb
  rw [h2]
  refine sum_congr rfl fun o₁ _ => sum_congr ?_ fun _ _ => rfl
  ext i; simp [and_assoc]

/-- Finite weighted Jensen for `Real.exp` with total weight `≤ 1` and uniform moment bound `B ≥ 1`. -/
private lemma exp_weighted_sum_moment {Sp ι : Type*} [Fintype Sp] [DecidableEq ι]
    (I : Finset ι) (μ : Sp → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (w : ι → ℝ) (hw0 : ∀ p ∈ I, 0 ≤ w p) (hw1 : ∑ p ∈ I, w p ≤ 1)
    (X : ι → Sp → ℝ) {B : ℝ} (hB1 : 1 ≤ B)
    (hX : ∀ p ∈ I, ∑ σ, μ σ * Real.exp (X p σ) ≤ B) :
    ∑ σ, μ σ * Real.exp (∑ p ∈ I, w p * X p σ) ≤ B := by
  have hpt : ∀ σ, Real.exp (∑ p ∈ I, w p * X p σ) ≤
      (1 - ∑ p ∈ I, w p) + ∑ p ∈ I, w p * Real.exp (X p σ) := by
    intro σ
    let S : Finset (Option ι) := insert none (I.image some)
    let w' : Option ι → ℝ := fun o => match o with
      | none => 1 - ∑ p ∈ I, w p
      | some p => w p
    let y' : Option ι → ℝ := fun o => match o with
      | none => 0
      | some p => X p σ
    have hnone : (none : Option ι) ∉ I.image some := by simp
    have hw'_nonneg : ∀ o ∈ S, 0 ≤ w' o := by
      intro o ho
      rcases mem_insert.1 ho with rfl | ho'
      · simp only [w']; linarith
      · rcases mem_image.1 ho' with ⟨p, hp, rfl⟩
        exact hw0 p hp
    have hw'_sum : ∑ o ∈ S, w' o = 1 := by
      rw [sum_insert hnone, sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [w']; ring
    have hconv := convexOn_exp.map_sum_le hw'_nonneg hw'_sum (fun _ _ => Set.mem_univ _) (p := y')
    have hlhs : ∑ o ∈ S, w' o • y' o = ∑ p ∈ I, w p * X p σ := by
      rw [sum_insert hnone, sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp [w', y', smul_eq_mul]
    have hrhs : ∑ o ∈ S, w' o • Real.exp (y' o) =
        (1 - ∑ p ∈ I, w p) + ∑ p ∈ I, w p * Real.exp (X p σ) := by
      rw [sum_insert hnone, sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp [w', y', smul_eq_mul]
    rw [hlhs, hrhs] at hconv
    exact hconv
  have hexp_split :
      ∑ σ, μ σ * ((1 - ∑ p ∈ I, w p) + ∑ p ∈ I, w p * Real.exp (X p σ)) =
      (1 - ∑ p ∈ I, w p) * (∑ σ, μ σ) +
        ∑ p ∈ I, w p * (∑ σ, μ σ * Real.exp (X p σ)) := by
    have h1 : ∀ σ, μ σ * ((1 - ∑ p ∈ I, w p) + ∑ p ∈ I, w p * Real.exp (X p σ)) =
        (1 - ∑ p ∈ I, w p) * μ σ + ∑ p ∈ I, w p * (μ σ * Real.exp (X p σ)) := fun σ => by
      rw [mul_add, mul_sum]; congr 1
      · ring
      · exact sum_congr rfl fun p _ => by ring
    simp_rw [h1]
    rw [sum_add_distrib, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun p _ => by rw [← mul_sum]
  calc ∑ σ, μ σ * Real.exp (∑ p ∈ I, w p * X p σ)
      ≤ ∑ σ, μ σ * ((1 - ∑ p ∈ I, w p) + ∑ p ∈ I, w p * Real.exp (X p σ)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hμ0 σ)
    _ = (1 - ∑ p ∈ I, w p) * (∑ σ, μ σ) +
          ∑ p ∈ I, w p * (∑ σ, μ σ * Real.exp (X p σ)) := hexp_split
    _ ≤ (1 - ∑ p ∈ I, w p) * 1 + ∑ p ∈ I, w p * B := by
        rw [hμ1]
        gcongr with p hp
        · exact hw0 p hp
        · exact hX p hp
    _ = (1 - ∑ p ∈ I, w p) + (∑ p ∈ I, w p) * B := by rw [mul_one, ← sum_mul]
    _ ≤ (1 - ∑ p ∈ I, w p) * B + (∑ p ∈ I, w p) * B := by
        have : 1 - ∑ p ∈ I, w p ≤ (1 - ∑ p ∈ I, w p) * B := by nlinarith
        linarith
    _ = B := by ring

private lemma zN5_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (L : List V) :
    0 ≤ SCLevels.zN5 G d L := by
  unfold SCLevels.zN5
  refine add_nonneg ?_ (sum_nonneg fun x _ => (SCCutsPre.V0c_pos hd V G hdeg x).le)
  unfold SCPathCount.pcN1a
  have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
  have hsup : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
      (fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) :=
    le_trans (div_nonneg (SCPathCount.pairLen_nonneg L 0) (by positivity))
      (le_sup' (f := fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) h0)
  linarith

/-- Static-row deterministic sum bound from `RepOK` clause 5 (`stops.md:3`, `readout.md:72`). -/
private lemma static_rows_bound {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (rc : RowCst) (hco : 1 ≤ rc.co) (w : Word d t)
    (rp : RowRep V d t rc.co rc.nR)
    (hStat : ∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
      ((((rowsV d t rc.co rc.nR).filter
          (fun i => rp.stat i = true ∧ i.len = m₁ ∧ i.off = o₁)).card : ℕ) : ℝ) ≤
        rc.C₃ η * Real.exp (η * m₁) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t))
    (hZ31 : 1 ≤ rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∑ i ∈ (rowsV d t rc.co rc.nR).filter (fun i => rp.stat i = true), Real.exp (-(b₀ * i.len)) ≤
      max (rc.C₃ (b₀ / 2)) 0 * winW b₀ rc.co *
        rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) := by
  classical
  set rowsStat := (rowsV d t rc.co rc.nR).filter (fun i => rp.stat i = true)
  have hsplit : ∑ i ∈ rowsStat, Real.exp (-(b₀ * i.len)) =
      ∑ m₁ ∈ range (t + 2), ∑ o₁ ∈ range (m₁ + rc.co),
        Real.exp (-(b₀ * (m₁ : ℝ))) *
          ((rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁)).card : ℝ) := by
    rw [win_index_sum hco rowsStat (filter_subset _ _)]
    refine sum_congr rfl fun m₁ _ => sum_congr rfl fun o₁ _ => ?_
    have hcongr : ∑ i ∈ rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁),
        Real.exp (-(b₀ * i.len)) =
        ∑ _i ∈ rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁),
          Real.exp (-(b₀ * (m₁ : ℝ))) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2.1]
    rw [hcongr, sum_const, nsmul_eq_mul, mul_comm]
  rw [hsplit]
  have hterm : ∀ (m₁ o₁ : ℕ),
      Real.exp (-(b₀ * (m₁ : ℝ))) *
          ((rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁)).card : ℝ) ≤
        Real.exp (-(b₀ / 2) * (m₁ : ℝ)) *
          (max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) := by
    intro m₁ o₁
    have hfil : rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁) =
        (rowsV d t rc.co rc.nR).filter (fun i => rp.stat i = true ∧ i.len = m₁ ∧ i.off = o₁) := by
      ext i; simp [rowsStat, and_assoc]
    rw [hfil]
    have hst := hStat (b₀ / 2) (by linarith) m₁ o₁
    have hexp : Real.exp (-(b₀ * (m₁ : ℝ))) * Real.exp (b₀ / 2 * (m₁ : ℝ)) =
        Real.exp (-(b₀ / 2) * (m₁ : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(b₀ * (m₁ : ℝ))) *
            (((rowsV d t rc.co rc.nR).filter
              (fun i => rp.stat i = true ∧ i.len = m₁ ∧ i.off = o₁)).card : ℝ)
        ≤ Real.exp (-(b₀ * (m₁ : ℝ))) *
            (rc.C₃ (b₀ / 2) * Real.exp (b₀ / 2 * (m₁ : ℝ)) *
              rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) :=
          mul_le_mul_of_nonneg_left hst (Real.exp_pos _).le
      _ = Real.exp (-(b₀ / 2) * (m₁ : ℝ)) *
            (rc.C₃ (b₀ / 2) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) := by
          rw [← hexp]; ring
      _ ≤ Real.exp (-(b₀ / 2) * (m₁ : ℝ)) *
            (max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_pos _).le
  have hws := Probe3LEVELS.window_weight_sum
    (fun _ _ => max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t))
    (t + 2) rc.co (show 0 < b₀ / 2 by linarith)
    (mul_nonneg (le_max_right _ _) (by linarith)) (fun _ _ => le_rfl)
  calc ∑ m₁ ∈ range (t + 2), ∑ o₁ ∈ range (m₁ + rc.co),
          Real.exp (-(b₀ * (m₁ : ℝ))) *
            ((rowsStat.filter (fun i => i.len = m₁ ∧ i.off = o₁)).card : ℝ)
      ≤ ∑ m₁ ∈ range (t + 2), ∑ o₁ ∈ range (m₁ + rc.co),
          Real.exp (-(b₀ / 2) * (m₁ : ℝ)) *
            (max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) :=
        sum_le_sum fun m₁ _ => sum_le_sum fun o₁ _ => hterm m₁ o₁
    _ ≤ (max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) *
          winW b₀ rc.co := hws
    _ = max (rc.C₃ (b₀ / 2)) 0 * winW b₀ rc.co *
          rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) := by ring

/-- Per-window-class exponential moment bound from `LVN17Stmt`, A-LAW, A-BIAS, and `EllOnS`. -/
private lemma window_class_moment {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (rc : RowCst) (hmult : 0 ≤ rc.mult) (hC15 : 0 < rc.C15)
    (hco : 1 ≤ rc.co) (Z_lv : SCTransport.PathFam) {b₀ κ' c C : ℝ} (hC0 : 0 ≤ C)
    (w : Word d t) (hw : (P.bareRun w).isSome) (rp : RowRep V d t rc.co rc.nR)
    (hR : RepOK (P := P) rc w rp) (hP : PerLevelN15 (P := P) rc.C15 rc.κ w rp rc.Cm rc.Cp)
    (hES : EllOnS P rp)
    (hZlv1 : 1 ≤ Z_lv V P.GS (SCLevels.bbList (bbOf P w) t))
    (hZ31 : 1 ≤ rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t))
    (hLV_inst : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : SCLevels.LvRows V d ι)
      (m o : ι → ℕ) (short : ι → Bool) (ell : ι → (V → Bool) → ℕ),
      (∀ i, SCLevels.RowOK P.GS d (bbOf P w) t rc.K rc.Cadm rc.CB 1 F i) →
      (∀ i, F.y i = []) → (∀ i, o i < m i + rc.co) →
      (∀ m₁ o₁ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
        Probe3LEVELS.ind (F.pos i = p) ≤ rc.mult) →
      (∀ i σ, ell i σ ≤ F.R i) →
      (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
        ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
          rc.C₃ η * Real.exp (η * m₁) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) →
      (∀ i, ([] : SCLevels.Wd d) ∈ (SCLevels.treeP (F.T i) (F.y i) (F.pm i)
          (SC.Phi.Geo3.rhoN4 P.GS (bbOf P w) (F.R i) rc.Cm rc.Cp t (F.pos i))).S →
        ∃ Tc : SCCutsPre.Cut V d,
          SCCutsPre.IsAdmCut P.GS d P.GS rc.K₂ rc.C₂ (F.x i) none
            (SCTransport.rIdx d (SCLevels.vAct P.GS (bbOf P w) t rc.Cm rc.Cp F i))
            (SCLevels.vAct P.GS (bbOf P w) t rc.Cm rc.Cp F i) Tc ∧
          SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (bbOf P w (F.pos i)))
            (SCLevels.treeP (F.T i) (F.y i) (F.pm i)
              (SC.Phi.Geo3.rhoN4 P.GS (bbOf P w) (F.R i) rc.Cm rc.Cp t (F.pos i)))) →
      (∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
        (∀ σ, SCCutsPre.muC P.GS d σ = 0 → ν σ = 0) → ∀ (m₁ o₁ r : ℕ),
        ∑ σ, ν σ * ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁ ∧ short i = false),
            (SCLevels.rowA P.GS (bbOf P w) rc.Cm F r ell i σ ^ 2 +
              |SCLevels.rowE P.GS (bbOf P w) t rc.Cm rc.Cp F r i σ|) ≤
          rc.C15 * Real.exp (-rc.κ * r) *
            (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d))) →
      ∑ σ, SCCutsPre.muC P.GS d σ *
          Real.exp (c * SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp F m short ell (b₀ / 2) κ' σ) ≤
        Real.exp (C * (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + SCLevels.yBias P.GS (bbOf P w) F)))
    (m₁ o₁ : ℕ) :
    ∑ σ : Finset V, μ13 P σ * Real.exp (c *
        ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁),
          Real.exp (-(b₀ / 2 * (m₁ : ℝ))) *
            RD13L.rowBr κ' (bvR P rc.Cm rc.Cp w rp σ i) (if rp.flat i then 0 else rp.F.R i)
              (aR P rc.Cm w rp σ i) (eR P rc.Cm rc.Cp w rp σ i)) ≤
      Real.exp (C * (1 + rc.mult * (2 * (1 + lamc d) ^ 2 + 1)) *
        (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w)) := by
  classical
  obtain ⟨hRowOK, hYnil, hMult, hN3, _, hComp⟩ := hR
  have hC3_nonneg : ∀ η : ℝ, 0 < η → 0 ≤ rc.C₃ η := by
    intro η hη
    have hempty : (rowsL rp).filter (fun i => i.len = t + 2 ∧ i.off = 0) = ∅ := by
      ext i
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hiL hlen _
      have hiV : i ∈ rowsV d t rc.co rc.nR := (mem_filter.1 hiL).1
      have hlt := (valid_len_off_bounds hco hiV).1
      omega
    have h0 := hN3 η hη (t + 2) 0
    rw [hempty, sum_empty] at h0
    have hpos : 0 < Real.exp (η * ((t + 2 : ℕ) : ℝ)) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) :=
      mul_pos (Real.exp_pos _) (by linarith)
    nlinarith
  set s := (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁)
  let ιs := {i : Idx13 d t rc.co rc.nR // i ∈ s}
  let Fs : SCLevels.LvRows V d ιs :=
    { pos := fun i => rp.F.pos i.1
      T := fun i => rp.F.T i.1
      y := fun i => rp.F.y i.1
      W := fun i => rp.F.W i.1
      pm := fun i => rp.F.pm i.1 }
  let ms : ιs → ℕ := fun i => i.1.len
  let os : ιs → ℕ := fun i => i.1.off
  let shorts : ιs → Bool := fun i => rp.short i.1
  let ells : ιs → (V → Bool) → ℕ := fun i σb => ellC rp i.1 σb
  have hsL : ∀ i : ιs, i.1 ∈ rowsL rp := fun i => (mem_filter.1 i.2).1
  have hs_len : ∀ i : ιs, ms i = m₁ := fun i => (mem_filter.1 i.2).2.1
  have hs_off : ∀ i : ιs, os i = o₁ := fun i => (mem_filter.1 i.2).2.2
  have hlv := hLV_inst (ι := ιs) Fs ms os shorts ells
    (fun i => let h := hRowOK i.1 (hsL i); ⟨h.pos_le, h.adj, h.fwd, h.wlo, h.whi, h.adm, h.ymem, h.ylen⟩)
    (fun i => hYnil i.1 (hsL i))
    (fun i => (valid_len_off_bounds hco (mem_filter.1 (hsL i)).1).2)
    (fun m' o' q => by
      by_cases hmo : m₁ = m' ∧ o₁ = o'
      · rcases hmo with ⟨rfl, rfl⟩
        have hfil : (univ : Finset ιs).filter (fun i => ms i = m₁ ∧ os i = o₁) = univ := by
          ext i; simp [hs_len i, hs_off i]
        rw [hfil, Finset.sum_coe_sort s (fun i => Probe3LEVELS.ind (rp.F.pos i = q))]
        exact hMult m₁ o₁ q
      · have hfil : (univ : Finset ιs).filter (fun i => ms i = m' ∧ os i = o') = ∅ := by
          ext i; simp [hs_len i, hs_off i, hmo]
        rw [hfil, sum_empty]; exact hmult)
    (fun i σb => min_le_right _ _)
    (fun η hη m' o' => by
      by_cases hmo : m₁ = m' ∧ o₁ = o'
      · rcases hmo with ⟨rfl, rfl⟩
        have hfil : (univ : Finset ιs).filter (fun i => ms i = m₁ ∧ os i = o₁) = univ := by
          ext i; simp [hs_len i, hs_off i]
        rw [hfil, Finset.sum_coe_sort s (fun i => rp.F.W i)]
        exact hN3 η hη m₁ o₁
      · have hfil : (univ : Finset ιs).filter (fun i => ms i = m' ∧ os i = o') = ∅ := by
          ext i; simp [hs_len i, hs_off i, hmo]
        rw [hfil, sum_empty]
        exact mul_nonneg (mul_nonneg (hC3_nonneg η hη) (Real.exp_pos _).le) (by linarith))
    (fun i hnil => hComp i.1 (hsL i) hnil)
    (fun ν hν0 hν1 hνac m' o' r => by
      by_cases hmo : m₁ = m' ∧ o₁ = o'
      · rcases hmo with ⟨rfl, rfl⟩
        have heq : ∀ σb,
            ∑ i ∈ (univ : Finset ιs).filter (fun i => ms i = m₁ ∧ os i = o₁ ∧ shorts i = false),
              (SCLevels.rowA P.GS (bbOf P w) rc.Cm Fs r ells i σb ^ 2 +
                |SCLevels.rowE P.GS (bbOf P w) t rc.Cm rc.Cp Fs r i σb|) =
            ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false),
              (SCLevels.rowA P.GS (bbOf P w) rc.Cm rp.F r (ellC rp) i σb ^ 2 +
                |SCLevels.rowE P.GS (bbOf P w) t rc.Cm rc.Cp rp.F r i σb|) := by
          intro σb
          refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' := (mem_filter.1 hi).2
            exact mem_filter.2 ⟨hsL i, hs_len i, hs_off i, hi'.2.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro i hi
            have hi' := mem_filter.1 hi
            refine ⟨⟨i, mem_filter.2 ⟨hi'.1, hi'.2.1, hi'.2.2.1⟩⟩, ?_, rfl⟩
            exact mem_filter.2 ⟨mem_univ _, hi'.2.1, hi'.2.2.1, hi'.2.2.2⟩
          · intro i _; rfl
        simp_rw [heq]
        exact hP ν hν0 hν1 hνac m₁ o₁ r
      · have hfil : (univ : Finset ιs).filter
            (fun i => ms i = m' ∧ os i = o' ∧ shorts i = false) = ∅ := by
          ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h; exact hmo ⟨(hs_len i).symm.trans h.1, (hs_off i).symm.trans h.2.1⟩
        simp only [hfil, sum_empty, mul_zero, sum_const_zero]
        have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
        have hkl0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC P.GS d) :=
          SCProb.kl_nonneg_of_le ν _ hν0 hprob.1 hνac (by change ∑ σ, SCProb.hcMu P.GS _ σ ≤ _; rw [hprob.2, hν1])
        exact mul_nonneg (mul_nonneg hC15.le (Real.exp_pos _).le)
          (add_nonneg (zN5_nonneg hd P.GS P.GS_degree_le _) hkl0))
  have hcoe : ∀ σb : V → Bool,
      SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp Fs ms shorts ells (b₀ / 2) κ' σb =
        ∑ i ∈ s, Real.exp (-(b₀ / 2 * (i.len : ℝ))) *
          (if rp.short i then
            ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) rp.F i
              (Geo3.rhoN4 P.GS (bbOf P w) (rp.F.R i) rc.Cm rc.Cp t (rp.F.pos i)) σb) ^ 2
          else
            ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) rp.F i (ellC rp i σb) σb) ^ 2 +
              ∑ r ∈ range (rp.F.R i), Real.exp (κ' * r) *
                (SCLevels.rowA P.GS (bbOf P w) rc.Cm rp.F r (ellC rp) i σb ^ 2 +
                  |SCLevels.rowE P.GS (bbOf P w) t rc.Cm rc.Cp rp.F r i σb|)) := by
    intro σb
    unfold SCLevels.n17Score
    rw [← Finset.sum_coe_sort s (fun i => Real.exp (-(b₀ / 2 * (i.len : ℝ))) *
      (if rp.short i then
        ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) rp.F i
          (Geo3.rhoN4 P.GS (bbOf P w) (rp.F.R i) rc.Cm rc.Cp t (rp.F.pos i)) σb) ^ 2
      else
        ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) rp.F i (ellC rp i σb) σb) ^ 2 +
          ∑ r ∈ range (rp.F.R i), Real.exp (κ' * r) *
            (SCLevels.rowA P.GS (bbOf P w) rc.Cm rp.F r (ellC rp) i σb ^ 2 +
              |SCLevels.rowE P.GS (bbOf P w) t rc.Cm rc.Cp rp.F r i σb|)))]
    exact sum_congr rfl fun i _ => rfl
  have hscore_eq : ∀ σ : Finset V,
      SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp Fs ms shorts ells (b₀ / 2) κ' (bv σ) =
        ∑ i ∈ s, Real.exp (-(b₀ / 2 * (m₁ : ℝ))) *
          RD13L.rowBr κ' (bvR P rc.Cm rc.Cp w rp σ i) (if rp.flat i then 0 else rp.F.R i)
            (aR P rc.Cm w rp σ i) (eR P rc.Cm rc.Cp w rp σ i) := by
    intro σ
    rw [hcoe (bv σ)]
    refine sum_congr rfl fun i hi => ?_
    have hiL : i ∈ rowsL rp := (mem_filter.1 hi).1
    have hst : rp.stat i = false := (mem_filter.1 hiL).2
    have hlen : i.len = m₁ := (mem_filter.1 hi).2.1
    rw [hlen]
    congr 1
    cases hsh : rp.short i
    · have hfl : rp.flat i = false := by simp [RowRep.flat, hst, hsh]
      dsimp only [RD13L.rowBr, bvR, aR, eR, SCStops.pD]
      simp only [Bool.false_eq_true, ↓reduceIte, hfl]
    · have hfl : rp.flat i = true := by simp [RowRep.flat, hst, hsh]
      dsimp only [RD13L.rowBr, bvR, fvR, rhoR, SCStops.pD]
      simp only [↓reduceIte, hfl, hst, Bool.false_eq_true, range_zero, sum_empty, add_zero]
  have hscore_loc : ∀ σb : V → Bool,
      Real.exp (c * SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp Fs ms shorts ells
          (b₀ / 2) κ' σb) =
        Real.exp (c * SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp Fs ms shorts ells
          (b₀ / 2) κ' (restrictS P.S σb)) := by
    intro σb
    apply congrArg Real.exp
    apply congrArg (c * ·)
    rw [hcoe σb, hcoe (restrictS P.S σb)]
    refine sum_congr rfl fun i hi => ?_
    apply congrArg (Real.exp (-(b₀ / 2 * (i.len : ℝ))) * ·)
    have hiL : i ∈ rowsL rp := (mem_filter.1 hi).1
    have hrow := hRowOK i hiL
    have hy := hYnil i hiL
    cases hsh : rp.short i
    · have hell' : ellC rp i σb = ellC rp i (restrictS P.S σb) := hES i hiL hsh σb
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hell', ← rowT_restrictS P w rp.F i hrow hy]
      · refine sum_congr rfl fun r _ => ?_
        apply congrArg (Real.exp (κ' * r) * ·)
        have hdlev : Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) rp.F r) i σb =
            Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) rp.F r) i (restrictS P.S σb) := by
          unfold Probe3LEVELS.Dlev
          exact sum_congr rfl fun k _ => rowS_restrictS P w rp.F i hrow hy r k σb
        refine congrArg₂ (· + ·) ?_ ?_
        · apply congrArg (· ^ 2)
          unfold SCLevels.rowA Probe3LEVELS.Aval
          rw [hell', hdlev]
        · apply congrArg abs
          unfold SCLevels.rowE Probe3LEVELS.Eval
          rw [hdlev]
    · simp only [↓reduceIte]
      rw [← rowT_restrictS P w rp.F i hrow hy]
  have hlhs_eq :
      ∑ σ : Finset V, μ13 P σ * Real.exp (c *
          ∑ i ∈ s, Real.exp (-(b₀ / 2 * (m₁ : ℝ))) *
            RD13L.rowBr κ' (bvR P rc.Cm rc.Cp w rp σ i) (if rp.flat i then 0 else rp.F.R i)
              (aR P rc.Cm w rp σ i) (eR P rc.Cm rc.Cp w rp σ i)) =
      ∑ σb : V → Bool, SCCutsPre.muC P.GS d σb *
        Real.exp (c * SCLevels.n17Score P.GS (bbOf P w) t rc.Cm rc.Cp Fs ms shorts ells
          (b₀ / 2) κ' σb) := by
    rw [sum_muC_eq_sum_spinLaw hd P _ hscore_loc]
    exact sum_congr rfl fun σ _ => by rw [hscore_eq σ]
  have hyBias_le : SCLevels.yBias P.GS (bbOf P w) Fs ≤
      rc.mult * (2 * (1 + lamc d) ^ 2 + 1) *
        (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by
    let gPos : ℕ → ℝ := fun q =>
      if h : q < t then 2 * (1 + lamc d) ^ 2 * AH.vertexCost P (AH.pivAt P w ⟨q, h⟩) else 1
    have hgPos0 : ∀ q, 0 ≤ gPos q := fun q => by
      dsimp [gPos]; split_ifs
      · exact mul_nonneg (by positivity) (AH.vertexCost_nonneg P _)
      · exact zero_le_one
    have hrow_le : ∀ i ∈ s,
        (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (rp.F.pos i)) (rp.F.x i) - 1 / d) ^ 2 ≤
          gPos (rp.F.pos i) := by
      intro i hi
      have hrow := hRowOK i (mem_filter.1 hi).1
      dsimp [gPos]
      split_ifs with hlt
      · rw [← bbOf_eq_pivAt P w hw ⟨rp.F.pos i, hlt⟩]
        exact sRow_sub_inv_d_sq_le_vertexCost hd P hrow.adj
      · exact sRow_sub_inv_d_sq_le_one hd P hrow.adj
    have hy_fib : SCLevels.yBias P.GS (bbOf P w) Fs ≤ ∑ q ∈ range (t + 1), rc.mult * gPos q := by
      have hy_coe : SCLevels.yBias P.GS (bbOf P w) Fs =
          ∑ i ∈ s,
            (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (rp.F.pos i)) (rp.F.x i) - 1 / d) ^ 2 := by
        unfold SCLevels.yBias
        rw [← Finset.sum_coe_sort s (fun i =>
          (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (rp.F.pos i)) (rp.F.x i) - 1 / d) ^ 2)]
        exact sum_congr rfl fun i _ => rfl
      rw [hy_coe]
      calc ∑ i ∈ s,
              (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (rp.F.pos i)) (rp.F.x i) - 1 / d) ^ 2
          ≤ ∑ i ∈ s, gPos (rp.F.pos i) := sum_le_sum hrow_le
        _ = ∑ q ∈ range (t + 1), ∑ i ∈ s.filter (fun i => rp.F.pos i = q), gPos (rp.F.pos i) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := rp.F.pos) fun i hi =>
              mem_range.2 (Nat.lt_succ_of_le (hRowOK i (mem_filter.1 hi).1).pos_le)]
        _ = ∑ q ∈ range (t + 1), (∑ i ∈ s, Probe3LEVELS.ind (rp.F.pos i = q)) * gPos q := by
            refine sum_congr rfl fun q _ => ?_
            have h1 : ∑ i ∈ s.filter (fun i => rp.F.pos i = q), gPos (rp.F.pos i) =
                ∑ i ∈ s.filter (fun i => rp.F.pos i = q), gPos q :=
              sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
            rw [h1, sum_const, nsmul_eq_mul]
            congr 1
            symm
            calc ∑ i ∈ s, Probe3LEVELS.ind (rp.F.pos i = q)
                = ∑ i ∈ s, if rp.F.pos i = q then (1 : ℝ) else 0 :=
                  sum_congr rfl fun i _ => by unfold Probe3LEVELS.ind; split_ifs <;> rfl
              _ = ∑ i ∈ s.filter (fun i => rp.F.pos i = q), (1 : ℝ) := (Finset.sum_filter _ _).symm
              _ = ((s.filter (fun i => rp.F.pos i = q)).card : ℝ) := by simp
        _ ≤ ∑ q ∈ range (t + 1), rc.mult * gPos q :=
            sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hMult m₁ o₁ q) (hgPos0 q)
    have hsum_g : ∑ q ∈ range (t + 1), gPos q =
        2 * (1 + lamc d) ^ 2 * Probe2A5.biasBare P w + 1 := by
      rw [Finset.sum_range_succ]
      have ht : gPos t = 1 := by simp [gPos]
      rw [ht]
      congr 1
      unfold Probe2A5.biasBare
      rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun q => if h : q < t then
        2 * (1 + lamc d) ^ 2 * AH.vertexCost P (AH.pivAt P w ⟨q, h⟩) else 1) t]
      refine sum_congr rfl fun k _ => by simp
    calc SCLevels.yBias P.GS (bbOf P w) Fs
        ≤ rc.mult * (2 * (1 + lamc d) ^ 2 * Probe2A5.biasBare P w + 1) := by
          rw [← mul_sum, hsum_g] at hy_fib; exact hy_fib
      _ ≤ rc.mult * ((2 * (1 + lamc d) ^ 2 + 1) *
            (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w)) := by
          refine mul_le_mul_of_nonneg_left ?_ hmult
          have hbb0 := Probe2A5.biasBare_nonneg P w
          nlinarith [sq_nonneg (1 + lamc d)]
      _ = rc.mult * (2 * (1 + lamc d) ^ 2 + 1) *
            (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by ring
  rw [hlhs_eq]
  refine hlv.trans (Real.exp_le_exp.2 ?_)
  have hbb0 := Probe2A5.biasBare_nonneg P w
  have hZbb : Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + SCLevels.yBias P.GS (bbOf P w) Fs ≤
      (1 + rc.mult * (2 * (1 + lamc d) ^ 2 + 1)) *
        (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by
    linarith
  calc C * (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + SCLevels.yBias P.GS (bbOf P w) Fs)
      ≤ C * ((1 + rc.mult * (2 * (1 + lamc d) ^ 2 + 1)) *
          (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w)) :=
        mul_le_mul_of_nonneg_left hZbb hC0
    _ = C * (1 + rc.mult * (2 * (1 + lamc d) ^ 2 + 1)) *
          (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by ring

end Windows

/-! ## 4. Main proof under `EllOnS`, and `n17_rows_proof` -/

/-- Full sorry-free proof of `n17_rows` under `EllOnS` (`levels.md:249-255`, `RD13-design.md` §5). -/
theorem n17_rows_of_ellOnS {d : ℕ} (hd : 2 ≤ d) :
  SCLevels.LVN17Stmt d →
  ∀ (rc : RowCst), 3 ≤ rc.Cm → 3 ≤ rc.Cp → SCTransport.IsPathCost d rc.Z₃ → 0 ≤ rc.mult →
    0 < rc.C15 → 0 < rc.κ → 1 ≤ rc.co →
  ∃ (Z : SCTransport.PathFam) (κ' : ℝ) (c17 C17 : ℝ → ℝ), SCTransport.IsPathCost d Z ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V, SCB26.zN5Fam d V G L ≤ Z V G L) ∧
    0 < κ' ∧ (∀ b, 0 < b → 0 < c17 b) ∧ (∀ b, 0 < b → 0 ≤ C17 b) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
      (A : InstA m K2 P t)
      (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t rc.co rc.nR),
      (∀ w, (P.bareRun w).isSome → ∀ dat a, RepOK (P := P) rc w (rep w dat a)) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a,
        PerLevelN15 (P := P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a, EllOnS P (rep w dat a)) →
      Probe2A5.N17R3 P t (fun _ => μ13 P) (Probe2A5.zWord P Z) ((ofRows A rc.Cm rc.Cp rep).score κ')
        c17 C17 := by
  classical
  intro hN17 rc hCm hCp hZ3 hmult hC15 hκ hco
  obtain ⟨Z_lv, hZ_lv_pc, hZ_lv_ge, hLV⟩ :=
    hN17 rc.K rc.Cadm 4 rc.CB rc.co (le_refl 4) rc.Cm rc.Cp hCm hCp
      rc.K₂ rc.C₂ rc.Z₃ hZ3 rc.C₃ rc.C15 rc.κ rc.mult hC15 hκ hmult
  let Z : SCTransport.PathFam := fun V _ _ G _ L => Z_lv V G L + rc.Z₃ V G L
  have hZ_pc : SCTransport.IsPathCost d Z := SCTransport.isPathCost_add hZ_lv_pc hZ3
  obtain ⟨_, _, _, hZ3_at⟩ := hZ3
  obtain ⟨_, _, _, hZlv_at⟩ := hZ_lv_pc
  have hZ_ge : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V, SCB26.zN5Fam d V G L ≤ Z V G L := by
    intro V _ _ G _ hdeg L
    have h1 : SCLevels.zN5 G d L ≤ Z_lv V G L := hZ_lv_ge V G hdeg L
    have h2 : (1 : ℝ) ≤ rc.Z₃ V G L := (hZ3_at V G hdeg).1 L
    change SCLevels.zN5 G d L ≤ Z_lv V G L + rc.Z₃ V G L
    linarith
  let κ' : ℝ := rc.κ / 2
  have hκ'_pos : 0 < κ' := by dsimp [κ']; linarith
  have hκ'_lt : κ' < rc.κ := by dsimp [κ']; linarith
  let K_bias : ℝ := rc.mult * (2 * (1 + lamc d) ^ 2 + 1)
  have hK_bias : 0 ≤ K_bias := mul_nonneg hmult (by positivity)
  let cLV : ℝ → ℝ := fun b₀ =>
    if h : 0 < b₀ then (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose else 1
  let CLV : ℝ → ℝ := fun b₀ =>
    if h : 0 < b₀ then (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose_spec.choose else 0
  let c17 : ℝ → ℝ := fun b₀ => cLV b₀ / winW b₀ rc.co
  let C17 : ℝ → ℝ := fun b₀ =>
    CLV b₀ * (1 + K_bias) + cLV b₀ * max (rc.C₃ (b₀ / 2)) 0
  have hcLV_pos : ∀ b₀, 0 < b₀ → 0 < cLV b₀ := fun b₀ hb₀ => by
    dsimp [cLV]; rw [dif_pos hb₀]
    exact (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose_spec.choose_spec.1
  have hCLV_nonneg : ∀ b₀, 0 < b₀ → 0 ≤ CLV b₀ := fun b₀ hb₀ => by
    dsimp [CLV]; rw [dif_pos hb₀]
    exact (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose_spec.choose_spec.2.1
  refine ⟨Z, κ', c17, C17, hZ_pc, hZ_ge, hκ'_pos,
    fun b₀ hb₀ => div_pos (hcLV_pos b₀ hb₀) (winW_pos hb₀ hco),
    fun b₀ hb₀ => add_nonneg (mul_nonneg (hCLV_nonneg b₀ hb₀) (by linarith))
      (mul_nonneg (hcLV_pos b₀ hb₀).le (le_max_right _ _)), ?_⟩
  intro V _ _ m K2 P t A rep hrok hpl hellS b₀ hb₀ w hw τ
  have hcLV_eq : cLV b₀ = (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose := by
    dsimp [cLV]; rw [dif_pos hb₀]
  have hCLV_eq : CLV b₀ = (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose_spec.choose := by
    dsimp [CLV]; rw [dif_pos hb₀]
  set rp := repAt A rep w τ
  have hR : RepOK (P := P) rc w rp := hrok w hw (datOf P A.K A.X.toV2 τ.1) τ.2
  have hP : PerLevelN15 (P := P) rc.C15 rc.κ w rp rc.Cm rc.Cp :=
    hpl w hw (datOf P A.K A.X.toV2 τ.1) τ.2
  have hES : EllOnS P rp := hellS w hw (datOf P A.K A.X.toV2 τ.1) τ.2
  obtain ⟨hbb, hbbList⟩ := bbOf_backbone P w hw
  have hZlv1 : 1 ≤ Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) :=
    (hZlv_at V P.GS P.GS_degree_le).1 _
  have hZ31 : 1 ≤ rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) :=
    (hZ3_at V P.GS P.GS_degree_le).1 _
  have hZ_word : Probe2A5.zWord P Z w =
      Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) := by
    rw [hbbList]; rfl
  -- Split `score` into levels rows (`rowsL rp`) and static rows (`rowsStat`)
  set rowsStat := (rowsV d t rc.co rc.nR).filter (fun i => rp.stat i = true)
  let rowTerm : Finset V → Idx13 d t rc.co rc.nR → ℝ := fun σ i =>
    RD13L.rowBr κ' (bvR P rc.Cm rc.Cp w rp σ i) (if rp.flat i then 0 else rp.F.R i)
      (aR P rc.Cm w rp σ i) (eR P rc.Cm rc.Cp w rp σ i)
  have hstat_term : ∀ σ i, i ∈ rowsStat → rowTerm σ i = 1 := by
    intro σ i hi
    have hst : rp.stat i = true := (mem_filter.1 hi).2
    have hfl : rp.flat i = true := by simp [RowRep.flat, hst]
    dsimp only [rowTerm, RD13L.rowBr, bvR, fvR]
    simp only [hfl, hst, ↓reduceIte, range_zero, sum_empty, add_zero, one_pow]
  let S_stat : ℝ := ∑ i ∈ rowsStat, Real.exp (-(b₀ * i.len))
  let S_L : Finset V → ℝ := fun σ => ∑ i ∈ rowsL rp, Real.exp (-(b₀ * i.len)) * rowTerm σ i
  have hscore_split : ∀ σ, (ofRows A rc.Cm rc.Cp rep).score κ' b₀ w σ τ = S_L σ + S_stat := by
    intro σ
    have hdisj : Disjoint (rowsL rp) rowsStat := disjoint_left.2 fun i h1 h2 => by
      have h1' : rp.stat i = false := (mem_filter.1 h1).2
      have h2' : rp.stat i = true := (mem_filter.1 h2).2
      rw [h1'] at h2'; cases h2'
    have hunion : rowsL rp ∪ rowsStat = rowsV d t rc.co rc.nR := by
      ext i
      simp only [rowsL, rowsStat, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hs : rp.stat i
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
    change ∑ i ∈ rowsV d t rc.co rc.nR, Real.exp (-(b₀ * i.len)) * rowTerm σ i = S_L σ + S_stat
    rw [← hunion, sum_union hdisj]
    congr 1
    refine sum_congr rfl fun i hi => by rw [hstat_term σ i hi, mul_one]
  -- Static-row bound
  have hS_stat : S_stat ≤ max (rc.C₃ (b₀ / 2)) 0 * winW b₀ rc.co *
      rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) :=
    static_rows_bound P rc hco w rp hR.2.2.2.2.1 hZ31 hb₀
  -- Per-window-class exponential moment bound
  let I_win : Finset (ℕ × ℕ) :=
    (range (t + 2) ×ˢ range (t + 2 + rc.co)).filter (fun p => p.2 < p.1 + rc.co)
  let X_cls : ℕ × ℕ → Finset V → ℝ := fun p σ =>
    ∑ i ∈ (rowsL rp).filter (fun i => i.len = p.1 ∧ i.off = p.2),
      Real.exp (-(b₀ / 2 * (p.1 : ℝ))) * rowTerm σ i
  let B_cls : ℝ := Real.exp (CLV b₀ * (1 + K_bias) *
    (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w))
  have hB_ge1 : 1 ≤ B_cls := Real.one_le_exp (mul_nonneg
    (mul_nonneg (hCLV_nonneg b₀ hb₀) (by linarith))
    (add_nonneg (by linarith) (Probe2A5.biasBare_nonneg P w)))
  have hcls_mom : ∀ p ∈ I_win,
      ∑ σ : Finset V, μ13 P σ * Real.exp (cLV b₀ * X_cls p σ) ≤ B_cls := by
    intro p _
    refine window_class_moment hd P rc hmult hC15 hco Z_lv (hCLV_nonneg b₀ hb₀) w hw rp
      hR hP hES hZlv1 hZ31 ?_ p.1 p.2
    intro ι _ _ F m' o' sh' el' h1 h2 h3 h4 h5 h6 h7 h8
    have hspec := (hLV (b₀ / 2) (by linarith) κ' hκ'_pos hκ'_lt).choose_spec.choose_spec.2.2
      V P.GS P.GS_degree_le (bbOf P w) t hbb F m' o' sh' el' h1 h2 h3 h4 h5 h6 h7 h8
    rw [hCLV_eq, hcLV_eq]
    exact hspec
  -- Combine window classes by Jensen
  have hWpos : 0 < winW b₀ rc.co := winW_pos hb₀ hco
  let w_cls : ℕ × ℕ → ℝ := fun p => Real.exp (-(b₀ / 2) * (p.1 : ℝ)) / winW b₀ rc.co
  have hw_nonneg : ∀ p ∈ I_win, 0 ≤ w_cls p := fun _ _ => div_nonneg (Real.exp_pos _).le hWpos.le
  have hI_sum : ∀ f : ℕ × ℕ → ℝ, ∑ p ∈ I_win, f p =
      ∑ m₁ ∈ range (t + 2), ∑ o₁ ∈ range (m₁ + rc.co), f (m₁, o₁) := by
    intro f
    dsimp [I_win]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun m₁ hm₁ => ?_
    have hm1lt : m₁ < t + 2 := mem_range.1 hm₁
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext o₁; simp only [mem_filter, mem_range]; omega
  have hw_sum : ∑ p ∈ I_win, w_cls p ≤ 1 := by
    rw [hI_sum]
    simp only [w_cls, ← sum_div]
    rw [div_le_one hWpos]
    have hws := Probe3LEVELS.window_weight_sum (fun _ _ => (1 : ℝ)) (t + 2) rc.co
      (show 0 < b₀ / 2 by linarith) zero_le_one (fun _ _ => le_rfl)
    simpa [winW] using hws
  have hSL_eq : ∀ σ : Finset V, c17 b₀ * S_L σ = ∑ p ∈ I_win, w_cls p * (cLV b₀ * X_cls p σ) := by
    intro σ
    rw [hI_sum]
    dsimp [S_L, c17, w_cls, X_cls]
    rw [win_index_sum hco (rowsL rp) (filter_subset _ _), mul_sum]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun o₁ _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hlen : i.len = m₁ := (mem_filter.1 hi).2.1
    rw [hlen]
    have hexp : Real.exp (-(b₀ * (m₁ : ℝ))) =
        Real.exp (-(b₀ / 2) * (m₁ : ℝ)) * Real.exp (-(b₀ / 2 * (m₁ : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hSL_mom : ∑ σ : Finset V, μ13 P σ * Real.exp (c17 b₀ * S_L σ) ≤ B_cls := by
    simp_rw [hSL_eq]
    exact exp_weighted_sum_moment I_win (μ13 P) (spinLaw_nonneg hd P) (spinLaw_sum_one hd P)
      w_cls hw_nonneg hw_sum (fun p σ => cLV b₀ * X_cls p σ) hB_ge1 hcls_mom
  -- Combine `S_L` and `S_stat`
  have htot : ∑ σ : Finset V, μ13 P σ *
      Real.exp (c17 b₀ * (ofRows A rc.Cm rc.Cp rep).score κ' b₀ w σ τ) =
      (∑ σ : Finset V, μ13 P σ * Real.exp (c17 b₀ * S_L σ)) * Real.exp (c17 b₀ * S_stat) := by
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [hscore_split σ, mul_add, Real.exp_add]; ring
  rw [htot]
  have hstat_exp : c17 b₀ * S_stat ≤
      cLV b₀ * max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) := by
    have hc17_0 : 0 < c17 b₀ := div_pos (hcLV_pos b₀ hb₀) hWpos
    calc c17 b₀ * S_stat
        ≤ c17 b₀ * (max (rc.C₃ (b₀ / 2)) 0 * winW b₀ rc.co *
            rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) :=
          mul_le_mul_of_nonneg_left hS_stat hc17_0.le
      _ = cLV b₀ * max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) := by
          dsimp [c17]; field_simp [hWpos.ne']
  calc (∑ σ : Finset V, μ13 P σ * Real.exp (c17 b₀ * S_L σ)) * Real.exp (c17 b₀ * S_stat)
      ≤ B_cls * Real.exp (cLV b₀ * max (rc.C₃ (b₀ / 2)) 0 *
          rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) :=
        mul_le_mul hSL_mom (Real.exp_le_exp.2 hstat_exp) (Real.exp_pos _).le (by positivity)
    _ = Real.exp (CLV b₀ * (1 + K_bias) *
            (Z_lv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) +
          cLV b₀ * max (rc.C₃ (b₀ / 2)) 0 * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) := by
        dsimp [B_cls]; rw [← Real.exp_add]
    _ ≤ Real.exp (C17 b₀ * (Probe2A5.zWord P Z w + Probe2A5.biasBare P w)) := by
        refine Real.exp_le_exp.2 ?_
        rw [hZ_word]
        dsimp [C17]
        have h1 : 0 ≤ CLV b₀ * (1 + K_bias) := mul_nonneg (hCLV_nonneg b₀ hb₀) (by linarith)
        have h2 : 0 ≤ cLV b₀ * max (rc.C₃ (b₀ / 2)) 0 :=
          mul_nonneg (hcLV_pos b₀ hb₀).le (le_max_right _ _)
        have hbb0 := Probe2A5.biasBare_nonneg P w
        nlinarith


end CritFPTAS.ConcreteD4.N17

namespace CritFPTAS.ConcreteD4.N

/-- **Node `n17_rows4`** (frozen `ConcreteD4Nodes.lean`; `N17Rows4Stmt`): v3 `n17_rows_of_ellOnS`. -/
theorem n17_rows4_proof {d : ℕ} (hd : 2 ≤ d) : N17Rows4Stmt d := by
  intro hN17 rc hCm hCp hZ3 hmult hC15 hκ hco
  obtain ⟨Z, κ', c17, C17, hZ, hZdom, hκ', hc17, hC17, hmain⟩ :=
    N17.n17_rows_of_ellOnS hd hN17 rc hCm hCp hZ3 hmult hC15 hκ hco
  exact ⟨Z, κ', c17, C17, hZ, hZdom, hκ', hc17, hC17, fun A rep hrok hpl hES => hmain A rep hrok hpl hES⟩

end CritFPTAS.ConcreteD4.N
