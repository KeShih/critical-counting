import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreFinal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels
open CritFPTAS.SCCutsPre (Cut)

private lemma mem_trunc_S {V : Type} {d : ℕ} {T : Cut V d} {r : ℕ} {γ : Wd d} :
    γ ∈ (truncCut T r).S ↔ γ ∈ T.S ∧ γ.length < r := by
  simp [truncCut]

private lemma mem_trunc_P {V : Type} {d : ℕ} {T : Cut V d} {r : ℕ} {γ : Wd d} :
    γ ∈ (truncCut T r).P ↔ (γ ∈ T.P ∧ γ.length ≤ r) ∨ (γ ∈ T.S ∧ γ.length = r) := by
  simp [truncCut, or_and_right]

private lemma mem_sub_S {V : Type} {d : ℕ} {T : Cut V d} {y δ : Wd d} :
    δ ∈ (subCut T y).S ↔ y ++ δ ∈ T.S := by
  constructor
  · intro h
    simp only [subCut, mem_image, mem_filter] at h
    obtain ⟨γ, ⟨hγ, hy⟩, rfl⟩ := h
    rw [List.prefix_append_drop hy] at hγ
    exact hγ
  · intro h
    simp only [subCut, mem_image, mem_filter]
    exact ⟨y ++ δ, ⟨h, List.prefix_append _ _⟩, by simp⟩

private lemma mem_sub_P {V : Type} {d : ℕ} {T : Cut V d} {y δ : Wd d} :
    δ ∈ (subCut T y).P ↔ y ++ δ ∈ T.P := by
  constructor
  · intro h
    simp only [subCut, mem_image, mem_filter] at h
    obtain ⟨γ, ⟨hγ, hy⟩, rfl⟩ := h
    rw [List.prefix_append_drop hy] at hγ
    exact hγ
  · intro h
    simp only [subCut, mem_image, mem_filter]
    exact ⟨y ++ δ, ⟨h, List.prefix_append _ _⟩, by simp⟩

private lemma trunc_shortening {V : Type} {d : ℕ} (T : Cut V d) (r : ℕ) :
    SCCutsPre.IsShortening d (truncCut T r) T := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    exact (mem_trunc_S.1 hγ).1
  · intro γ hγ
    rcases mem_trunc_P.1 hγ with h | h
    · exact mem_union_right _ h.1
    · exact mem_union_left _ h.1
  · intro γ hγ
    rfl

private def subPre {V : Type} {d : ℕ} (pre : Option V) (T : Cut V d) (y : Wd d) : Option V :=
  if y = [] then pre else some (T.lab y.dropLast)

private lemma shortening_trans {V : Type} {d : ℕ} {T₁ T₂ T₃ : Cut V d}
    (h₁₂ : SCCutsPre.IsShortening d T₁ T₂) (h₂₃ : SCCutsPre.IsShortening d T₂ T₃) :
    SCCutsPre.IsShortening d T₁ T₃ := by
  refine ⟨fun γ hγ => h₂₃.1 (h₁₂.1 hγ), fun γ hγ => ?_, fun γ hγ => ?_⟩
  · rcases mem_union.1 (h₁₂.2.1 hγ) with h | h
    · exact mem_union_left _ (h₂₃.1 h)
    · exact h₂₃.2.1 h
  · rw [h₁₂.2.2 γ hγ]
    apply h₂₃.2.2
    rcases mem_union.1 hγ with h | h
    · exact mem_union_left _ (h₁₂.1 h)
    · exact h₁₂.2.1 h

private lemma isCut_trunc {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {r : ℕ} (hT : SCCutsPre.IsCut G d x pre T) (hr : 0 < r) :
    SCCutsPre.IsCut G d x pre (truncCut T r) := by
  classical
  have hparent : ∀ γ ∈ (truncCut T r).S ∪ (truncCut T r).P, γ ≠ [] →
      γ.dropLast ∈ T.S ∧ γ.dropLast.length < r := by
    intro γ hγ hne
    have hlen : 0 < γ.length := List.length_pos_iff.2 hne
    have hpar : γ.dropLast ∈ T.S := by
      apply hT.par_mem γ
      · rcases mem_union.1 hγ with h | h
        · exact mem_union_left _ (mem_trunc_S.1 h).1
        · rcases mem_trunc_P.1 h with h | h
          · exact mem_union_right _ h.1
          · exact mem_union_left _ h.1
      · exact hne
    refine ⟨hpar, ?_⟩
    rw [List.length_dropLast]
    rcases mem_union.1 hγ with h | h
    · have := (mem_trunc_S.1 h).2
      omega
    · rcases mem_trunc_P.1 h with h | h <;> omega
  refine
    { root_mem := mem_trunc_S.2 ⟨hT.root_mem, hr⟩
      root_lab := hT.root_lab
      disj := ?_
      par_mem := fun γ hγ hne => mem_trunc_S.2 (hparent γ hγ hne)
      adj := ?_
      inj := ?_
      bdry_out := ?_
      kids_inj := ?_
      complete := ?_
      no_back := ?_
      pre_out := ?_ }
  · rw [Finset.disjoint_left]
    intro γ hS hP
    have hSold := (mem_trunc_S.1 hS).1
    rcases mem_trunc_P.1 hP with h | h
    · exact Finset.disjoint_left.1 hT.disj hSold h.1
    · have := (mem_trunc_S.1 hS).2
      omega
  · intro γ hγ hne
    apply hT.adj γ
    · rcases mem_union.1 hγ with h | h
      · exact mem_union_left _ (mem_trunc_S.1 h).1
      · rcases mem_trunc_P.1 h with h | h
        · exact mem_union_right _ h.1
        · exact mem_union_left _ h.1
    · exact hne
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    exact hT.inj (mem_trunc_S.1 hγ₁).1 (mem_trunc_S.1 hγ₂).1 heq
  · intro γ hγ γ' hγ' heq
    rcases mem_trunc_P.1 hγ with h | h
    · exact hT.bdry_out γ h.1 γ' (mem_trunc_S.1 hγ').1 heq
    · have he := hT.inj h.1 (mem_trunc_S.1 hγ').1 heq
      have hlen := congrArg List.length he
      have hlt := (mem_trunc_S.1 hγ').2
      rw [h.2] at hlen
      omega
  · intro γ i j hi hj heq
    apply hT.kids_inj γ i j
    · rcases mem_union.1 hi with h | h
      · exact mem_union_left _ (mem_trunc_S.1 h).1
      · rcases mem_trunc_P.1 h with h | h
        · exact mem_union_right _ h.1
        · exact mem_union_left _ h.1
    · rcases mem_union.1 hj with h | h
      · exact mem_union_left _ (mem_trunc_S.1 h).1
      · rcases mem_trunc_P.1 h with h | h
        · exact mem_union_right _ h.1
        · exact mem_union_left _ h.1
    · exact heq
  · intro γ hγ z hz
    have hγold := (mem_trunc_S.1 hγ).1
    rcases hT.complete γ hγold z hz with h | h | ⟨i, hi, hlab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨i, ?_, hlab⟩)
      have hlen : (γ ++ [i]).length = γ.length + 1 := by simp
      have hlt := (mem_trunc_S.1 hγ).2
      rcases mem_union.1 hi with hiS | hiP
      · by_cases hri : (γ ++ [i]).length < r
        · exact mem_union_left _ (mem_trunc_S.2 ⟨hiS, hri⟩)
        · exact mem_union_right _ (mem_trunc_P.2 (Or.inr ⟨hiS, by omega⟩))
      · exact mem_union_right _ (mem_trunc_P.2 (Or.inl ⟨hiP, by omega⟩))
  · intro γ i hi
    apply hT.no_back γ i
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (mem_trunc_S.1 h).1
    · rcases mem_trunc_P.1 h with h | h
      · exact mem_union_right _ h.1
      · exact mem_union_left _ h.1
  · intro a ha γ hγ
    exact hT.pre_out a ha γ (mem_trunc_S.1 hγ).1

private lemma isCut_sub {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} (hT : SCCutsPre.IsCut G d x pre T) (hy : y ∈ T.S) :
    SCCutsPre.IsCut G d (T.lab y) (subPre pre T y) (subCut T y) := by
  classical
  have hold : ∀ δ ∈ (subCut T y).S ∪ (subCut T y).P, y ++ δ ∈ T.S ∪ T.P := by
    intro δ hδ
    rcases mem_union.1 hδ with h | h
    · exact mem_union_left _ (mem_sub_S.1 h)
    · exact mem_union_right _ (mem_sub_P.1 h)
  refine
    { root_mem := mem_sub_S.2 (by simpa using hy)
      root_lab := by simp [subCut]
      disj := ?_
      par_mem := ?_
      adj := ?_
      inj := ?_
      bdry_out := ?_
      kids_inj := ?_
      complete := ?_
      no_back := ?_
      pre_out := ?_ }
  · rw [Finset.disjoint_left]
    intro δ hS hP
    exact Finset.disjoint_left.1 hT.disj (mem_sub_S.1 hS) (mem_sub_P.1 hP)
  · intro δ hδ hne
    apply mem_sub_S.2
    have hp := hT.par_mem (y ++ δ) (hold δ hδ) (by simp [hne])
    simpa [List.dropLast_append_of_ne_nil hne] using hp
  · intro δ hδ hne
    have ha := hT.adj (y ++ δ) (hold δ hδ) (by simp [hne])
    simpa [subCut, List.dropLast_append_of_ne_nil hne] using ha
  · intro δ₁ hδ₁ δ₂ hδ₂ heq
    have he := hT.inj (mem_sub_S.1 hδ₁) (mem_sub_S.1 hδ₂) heq
    exact List.append_right_injective y he
  · intro δ hδ δ' hδ' heq
    exact hT.bdry_out _ (mem_sub_P.1 hδ) _ (mem_sub_S.1 hδ') heq
  · intro δ i j hi hj heq
    apply hT.kids_inj (y ++ δ) i j
    · simpa [List.append_assoc] using hold (δ ++ [i]) hi
    · simpa [List.append_assoc] using hold (δ ++ [j]) hj
    · simpa [subCut, List.append_assoc] using heq
  · intro δ hδ z hz
    have hδold := mem_sub_S.1 hδ
    rcases hT.complete (y ++ δ) hδold z hz with h | h | ⟨i, hi, hlab⟩
    · by_cases hδnil : δ = []
      · subst δ
        by_cases hy0 : y = []
        · simp [hy0] at h
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          simp only [subPre, if_neg hy0, Option.some.injEq]
          simpa using h.2.symm
      · refine Or.inl ⟨hδnil, ?_⟩
        simpa [subCut, List.dropLast_append_of_ne_nil hδnil] using h.2
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.1
      exact Or.inr (Or.inl ⟨rfl, by simpa [subPre] using h.2⟩)
    · refine Or.inr (Or.inr ⟨i, ?_, ?_⟩)
      · rcases mem_union.1 hi with hiS | hiP
        · exact mem_union_left _ (mem_sub_S.2 (by simpa [List.append_assoc] using hiS))
        · exact mem_union_right _ (mem_sub_P.2 (by simpa [List.append_assoc] using hiP))
      · simpa [subCut, List.append_assoc] using hlab
  · intro δ i hi
    have hn := hT.no_back (y ++ δ) i (by simpa [List.append_assoc] using hold (δ ++ [i]) hi)
    constructor
    · intro hδne
      have h := hn.1 (by simp [hδne])
      simpa [subCut, List.append_assoc, List.dropLast_append_of_ne_nil hδne] using h
    · intro hδnil
      subst δ
      by_cases hy0 : y = []
      · subst y
        simpa [subPre, subCut] using hn.2 (by simp)
      · have h := hn.1 (by simp [hy0])
        simp only [subPre, if_neg hy0, Option.some.injEq]
        simpa [subCut] using h.symm
  · intro a ha δ hδ
    by_cases hy0 : y = []
    · subst y
      exact hT.pre_out a (by simpa [subPre] using ha) δ (mem_sub_S.1 hδ)
    · have ha' : T.lab y.dropLast = a := by simpa [subPre, hy0] using ha
      intro heq
      have hparent := hT.par_mem y (mem_union_left _ hy) hy0
      have he := hT.inj hparent (mem_sub_S.1 hδ) (by
        change T.lab y.dropLast = T.lab (y ++ δ)
        rw [ha']
        exact heq.symm)
      have hl := congrArg List.length he
      have hylen : 0 < y.length := List.length_pos_iff.2 hy0
      simp only [List.length_dropLast, List.length_append] at hl
      omega

private lemma mem_promPar {V : Type} {d : ℕ} {T : Cut V d} {pm : V → V → Bool} {q : Wd d} :
    q ∈ promPar T pm ↔ ∃ γ ∈ T.P, γ ≠ [] ∧ pm (T.lab γ) (T.lab γ.dropLast) = true ∧
      γ.dropLast = q := by
  simp [promPar, and_assoc]

private lemma mem_prom_S {V : Type} {d : ℕ} {T : Cut V d} {pm : V → V → Bool} {γ : Wd d} :
    γ ∈ (promCut T pm).S ↔ γ ∈ T.S ∧ ∀ q ∈ promPar T pm, ¬ q <+: γ := by
  simp [promCut]

private lemma mem_prom_P {V : Type} {d : ℕ} {T : Cut V d} {pm : V → V → Bool} {γ : Wd d} :
    γ ∈ (promCut T pm).P ↔
      (γ ∈ T.P ∧ ∀ q ∈ promPar T pm, ¬ q <+: γ) ∨
        (γ ∈ promPar T pm ∧ ∀ q' ∈ promPar T pm, q' <+: γ → q' = γ) := by
  simp [promCut, or_and_right]

private lemma promPar_mem_S {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x pre T)
    {q : Wd d} (hq : q ∈ promPar T pm) : q ∈ T.S := by
  obtain ⟨γ, hγ, hne, -, rfl⟩ := mem_promPar.1 hq
  exact hT.par_mem γ (mem_union_right _ hγ) hne

private lemma prom_shortening {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    (T : Cut V d) (pm : V → V → Bool) (hT : SCCutsPre.IsCut G d x pre T) :
    SCCutsPre.IsShortening d (promCut T pm) T := by
  refine ⟨fun γ hγ => (mem_prom_S.1 hγ).1, ?_, fun γ hγ => rfl⟩
  intro γ hγ
  rcases mem_prom_P.1 hγ with h | h
  · exact mem_union_right _ h.1
  · exact mem_union_left _ (promPar_mem_S hT h.1)

private lemma isCut_prom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x pre T)
    (hroot : [] ∉ promPar T pm) : SCCutsPre.IsCut G d x pre (promCut T pm) := by
  classical
  have hold : ∀ γ ∈ (promCut T pm).S ∪ (promCut T pm).P, γ ∈ T.S ∪ T.P := by
    intro γ hγ
    rcases mem_union.1 hγ with h | h
    · exact mem_union_left _ (mem_prom_S.1 h).1
    · rcases mem_prom_P.1 h with h | h
      · exact mem_union_right _ h.1
      · exact mem_union_left _ (promPar_mem_S hT h.1)
  refine
    { root_mem := mem_prom_S.2 ⟨hT.root_mem, by simpa using hroot⟩
      root_lab := hT.root_lab
      disj := ?_
      par_mem := ?_
      adj := fun γ hγ hne => hT.adj γ (hold γ hγ) hne
      inj := fun γ₁ hγ₁ γ₂ hγ₂ => hT.inj (mem_prom_S.1 hγ₁).1 (mem_prom_S.1 hγ₂).1
      bdry_out := ?_
      kids_inj := fun γ i j hi hj => hT.kids_inj γ i j (hold _ hi) (hold _ hj)
      complete := ?_
      no_back := fun γ i hi => hT.no_back γ i (hold _ hi)
      pre_out := fun a ha γ hγ => hT.pre_out a ha γ (mem_prom_S.1 hγ).1 }
  · rw [Finset.disjoint_left]
    intro γ hS hP
    rcases mem_prom_P.1 hP with h | h
    · exact Finset.disjoint_left.1 hT.disj (mem_prom_S.1 hS).1 h.1
    · exact (mem_prom_S.1 hS).2 γ h.1 (List.prefix_refl _)
  · intro γ hγ hne
    have hp := hT.par_mem γ (hold γ hγ) hne
    apply mem_prom_S.2
    refine ⟨hp, fun q hq hpre => ?_⟩
    have hpreγ : q <+: γ := hpre.trans γ.dropLast_prefix
    rcases mem_union.1 hγ with h | h
    · exact (mem_prom_S.1 h).2 q hq hpreγ
    · rcases mem_prom_P.1 h with h | h
      · exact h.2 q hq hpreγ
      · have heq := h.2 q hq hpreγ
        have hlen := hpre.length_le
        rw [heq, List.length_dropLast] at hlen
        have hpos : 0 < γ.length := List.length_pos_iff.2 hne
        omega
  · intro γ hγ γ' hγ' heq
    rcases mem_prom_P.1 hγ with h | h
    · exact hT.bdry_out γ h.1 γ' (mem_prom_S.1 hγ').1 heq
    · have he := hT.inj (promPar_mem_S hT h.1) (mem_prom_S.1 hγ').1 heq
      subst γ'
      exact (mem_prom_S.1 hγ').2 γ h.1 (List.prefix_refl _)
  · intro γ hγ z hz
    have hγS := mem_prom_S.1 hγ
    rcases hT.complete γ hγS.1 z hz with h | h | ⟨i, hi, hlab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨i, ?_, hlab⟩)
      by_cases hb : ∃ q ∈ promPar T pm, q <+: γ ++ [i]
      · obtain ⟨q, hq, hpre⟩ := hb
        have hqeq : q = γ ++ [i] := by
          rcases List.prefix_concat_iff.1 hpre with h | h
          · exact h
          · exact False.elim (hγS.2 q hq h)
        subst q
        have htop : ∀ q' ∈ promPar T pm, q' <+: γ ++ [i] → q' = γ ++ [i] := by
          intro q' hq' hpre'
          rcases List.prefix_concat_iff.1 hpre' with h | h
          · exact h
          · exact False.elim (hγS.2 q' hq' h)
        exact mem_union_right _ (mem_prom_P.2 (Or.inr ⟨hq, htop⟩))
      · push_neg at hb
        rcases mem_union.1 hi with hiS | hiP
        · exact mem_union_left _ (mem_prom_S.2 ⟨hiS, hb⟩)
        · exact mem_union_right _ (mem_prom_P.2 (Or.inl ⟨hiP, hb⟩))

private lemma isCutOrPin_prom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x (some a) T) :
    IsCutOrPin G d x a (promCut T pm) := by
  classical
  by_cases hroot : [] ∈ promPar T pm
  · refine Or.inr ⟨?_, ?_, hT.root_lab⟩
    · apply Finset.eq_empty_iff_forall_notMem.2
      intro γ hγ
      exact (mem_prom_S.1 hγ).2 [] hroot (List.nil_prefix)
    · apply Finset.ext
      intro γ
      constructor
      · intro hγ
        rcases mem_prom_P.1 hγ with h | h
        · exact False.elim (h.2 [] hroot (List.nil_prefix))
        · have he := h.2 [] hroot (List.nil_prefix)
          simp [← he]
      · intro hγ
        simp only [Finset.mem_singleton] at hγ
        subst γ
        apply mem_prom_P.2
        refine Or.inr ⟨hroot, fun q hq hpre => ?_⟩
        exact List.prefix_nil.1 hpre
  · exact Or.inl (isCut_prom hT hroot)

private lemma kidCount_sub {V : Type} {d : ℕ} (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.kidCount d (subCut T y) δ = SCCutsPre.kidCount d T (y ++ δ) := by
  unfold SCCutsPre.kidCount
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · intro hi
    rcases mem_union.1 hi with h | h
    · simpa [List.append_assoc] using mem_union_left T.P (mem_sub_S.1 h)
    · simpa [List.append_assoc] using mem_union_right T.S (mem_sub_P.1 h)
  · intro hi
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (mem_sub_S.2 (by simpa [List.append_assoc] using h))
    · exact mem_union_right _ (mem_sub_P.2 (by simpa [List.append_assoc] using h))

private lemma missing_sub {V : Type} {d : ℕ} (pre : Option V) (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.missing d (subPre pre T y) (subCut T y) δ = SCCutsPre.missing d pre T (y ++ δ) := by
  have hs : SCCutsPre.slotCount d (subPre pre T y) δ = SCCutsPre.slotCount d pre (y ++ δ) := by
    unfold SCCutsPre.slotCount subPre
    by_cases hδ : δ = [] <;> by_cases hy : y = [] <;> simp [hδ, hy]
  unfold SCCutsPre.missing
  rw [hs, kidCount_sub]

private lemma relDepths_sub {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (pre : Option V) (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.relDepths d (subPre pre T y) (subCut T y) δ =
      SCCutsPre.relDepths d pre T (y ++ δ) := by
  ext n
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths, SCCutsPre.N.cut_bal_aux.mem_relDepths]
  constructor
  · rintro (⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩)
    · exact Or.inl ⟨y ++ γ, ⟨mem_sub_P.1 hγ, (List.prefix_append_right_inj y).2 hpre⟩,
        by simp [Nat.add_sub_add_left]⟩
    · refine Or.inr ⟨y ++ γ, ⟨mem_sub_S.1 hγ, (List.prefix_append_right_inj y).2 hpre, ?_⟩, ?_⟩
      · rwa [← missing_sub]
      · simp only [List.length_append, Nat.add_assoc, Nat.add_sub_add_left]
  · rintro (⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩)
    · have hyγ : y <+: γ := (List.prefix_append _ _).trans hpre
      obtain ⟨η, rfl⟩ := hyγ
      exact Or.inl ⟨η, ⟨mem_sub_P.2 hγ, (List.prefix_append_right_inj y).1 hpre⟩,
        by simp [Nat.add_sub_add_left]⟩
    · have hyγ : y <+: γ := (List.prefix_append _ _).trans hpre
      obtain ⟨η, rfl⟩ := hyγ
      refine Or.inr ⟨η, ⟨mem_sub_S.2 hγ, (List.prefix_append_right_inj y).1 hpre, ?_⟩, ?_⟩
      · rwa [missing_sub]
      · simp only [List.length_append, Nat.add_assoc, Nat.add_sub_add_left]

private lemma isBal_sub {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {pre : Option V} {T : Cut V d} {K : ℕ}
    (hbal : SCCutsPre.IsBal d pre K T) (y : Wd d) :
    SCCutsPre.IsBal d (subPre pre T y) K (subCut T y) := by
  intro δ hδ a ha b hb
  rw [relDepths_sub] at ha hb
  exact hbal (y ++ δ) (mem_sub_S.1 hδ) a ha b hb

private lemma prom_child_mem {V : Type} {d : ℕ} {T : Cut V d} {pm : V → V → Bool}
    {γ : Wd d} (hγ : γ ∈ (promCut T pm).S) {i : Fin (d + 1)}
    (hi : γ ++ [i] ∈ T.S ∪ T.P) : γ ++ [i] ∈ (promCut T pm).S ∪ (promCut T pm).P := by
  have hγS := mem_prom_S.1 hγ
  by_cases hb : ∃ q ∈ promPar T pm, q <+: γ ++ [i]
  · obtain ⟨q, hq, hpre⟩ := hb
    have hqeq : q = γ ++ [i] := by
      rcases List.prefix_concat_iff.1 hpre with h | h
      · exact h
      · exact False.elim (hγS.2 q hq h)
    subst q
    have htop : ∀ q' ∈ promPar T pm, q' <+: γ ++ [i] → q' = γ ++ [i] := by
      intro q' hq' hpre'
      rcases List.prefix_concat_iff.1 hpre' with h | h
      · exact h
      · exact False.elim (hγS.2 q' hq' h)
    exact mem_union_right _ (mem_prom_P.2 (Or.inr ⟨hq, htop⟩))
  · push_neg at hb
    rcases mem_union.1 hi with hiS | hiP
    · exact mem_union_left _ (mem_prom_S.2 ⟨hiS, hb⟩)
    · exact mem_union_right _ (mem_prom_P.2 (Or.inl ⟨hiP, hb⟩))

private lemma kidCount_prom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x pre T)
    {γ : Wd d} (hγ : γ ∈ (promCut T pm).S) :
    SCCutsPre.kidCount d (promCut T pm) γ = SCCutsPre.kidCount d T γ := by
  unfold SCCutsPre.kidCount
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · intro hi
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (mem_prom_S.1 h).1
    · rcases mem_prom_P.1 h with h | h
      · exact mem_union_right _ h.1
      · exact mem_union_left _ (promPar_mem_S hT h.1)
  · exact prom_child_mem hγ

private lemma missing_prom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x pre T)
    {γ : Wd d} (hγ : γ ∈ (promCut T pm).S) :
    SCCutsPre.missing d pre (promCut T pm) γ = SCCutsPre.missing d pre T γ := by
  unfold SCCutsPre.missing
  rw [kidCount_prom hT hγ]

private lemma prom_old_depth {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} (hT : SCCutsPre.IsCut G d x pre T)
    {v : Wd d} {a : ℕ} (ha : a ∈ SCCutsPre.relDepths d pre (promCut T pm) v) :
    ∃ c ∈ SCCutsPre.relDepths d pre T v, a ≤ c ∧ c ≤ a + 1 := by
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at ha
  rcases ha with ⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩
  · rcases mem_prom_P.1 hγ with h | h
    · exact ⟨γ.length - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
        (Or.inl ⟨γ, ⟨h.1, hpre⟩, rfl⟩), le_rfl, by omega⟩
    · obtain ⟨δ, hδ, hne, -, hd⟩ := mem_promPar.1 h.1
      refine ⟨δ.length - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
        (Or.inl ⟨δ, ⟨hδ, hpre.trans ?_⟩, rfl⟩), ?_, ?_⟩
      · rw [← hd]
        exact List.dropLast_prefix δ
      · have hlen : γ.length + 1 = δ.length := by
          have hpos : 0 < δ.length := List.length_pos_iff.2 hne
          rw [← hd, List.length_dropLast]
          omega
        have hv := hpre.length_le
        omega
      · have hlen : γ.length + 1 = δ.length := by
          have hpos : 0 < δ.length := List.length_pos_iff.2 hne
          rw [← hd, List.length_dropLast]
          omega
        have hv := hpre.length_le
        omega
  · have hγS := mem_prom_S.1 hγ
    refine ⟨γ.length + 1 - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
      (Or.inr ⟨γ, ⟨hγS.1, hpre, ?_⟩, rfl⟩), le_rfl, by omega⟩
    rwa [← missing_prom hT hγ]

private lemma isBal_prom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {pm : V → V → Bool} {K : ℕ} (hd : 1 ≤ d)
    (hT : SCCutsPre.IsCut G d x pre T) (hbal : SCCutsPre.IsBal d pre K T) :
    SCCutsPre.IsBal d pre (2 * K) (promCut T pm) := by
  by_cases hroot : [] ∈ promPar T pm
  · intro v hv
    exact False.elim ((mem_prom_S.1 hv).2 [] hroot List.nil_prefix)
  · have hprom := isCut_prom hT hroot
    intro v hv a ha b hb
    have hvold := (mem_prom_S.1 hv).1
    obtain ⟨c, hc, hac, hca⟩ := prom_old_depth hT ha
    obtain ⟨e, he, hbe, heb⟩ := prom_old_depth hT hb
    have hb1 : 1 ≤ b := SCCutsPre.N.cut_bal_aux.one_le_of_mem_relDepths hprom hv hb
    calc
      a ≤ c := hac
      _ ≤ K * e := hbal v hvold c hc e he
      _ ≤ K * (b + 1) := Nat.mul_le_mul_left _ heb
      _ ≤ K * (2 * b) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K * b := by ring

private lemma kidCount_le_slot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hdeg : ∀ v, G.degree v ≤ d + 1) (hT : SCCutsPre.IsCut G d x pre T)
    (hadj : ∀ a, pre = some a → G.Adj x a)
    {γ : Wd d} (hγ : γ ∈ T.S) : SCCutsPre.kidCount d T γ ≤ SCCutsPre.slotCount d pre γ := by
  classical
  by_cases hne : γ = []
  · subst γ
    cases pre with
    | none =>
        unfold SCCutsPre.slotCount SCCutsPre.kidCount
        calc
          (Finset.univ.filter (fun i : Fin (d + 1) => [] ++ [i] ∈ T.S ∪ T.P)).card ≤
              Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = d + 1 := by simp
    | some a =>
        unfold SCCutsPre.kidCount
        have hcard : ((G.neighborFinset (T.lab [])).erase a).card ≤ d := by
          have hmem : a ∈ G.neighborFinset (T.lab []) := by
            apply (SimpleGraph.mem_neighborFinset G _ _).2
            have ha : G.Adj (T.lab []) a := by rw [hT.root_lab]; exact hadj a rfl
            exact ha
          rw [card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg (T.lab [])
          omega
        refine (Finset.card_le_card_of_injOn (fun i : Fin (d + 1) => T.lab [i]) ?_ ?_).trans hcard
        · intro i hi
          simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
          simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
            SimpleGraph.mem_neighborFinset, Set.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · have ha := hT.adj [i] hi (by simp)
            simpa using ha
          · have hn := (hT.no_back [] i hi).2 rfl
            simp only [ne_eq, Option.some.injEq] at hn
            exact fun h => hn h.symm
        · intro i hi j hj hij
          simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          exact hT.kids_inj [] i j hi hj hij
  · simpa [SCCutsPre.slotCount, hne] using
      SCCutsPre.N.cut_complete_aux.kidCount_le hdeg hT hγ hne

private lemma trunc_old_cap {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {pre : Option V} {T : Cut V d} {v q : Wd d} (hd : 1 ≤ d)
    (hq : q ∈ T.S) (hpre : v <+: q) :
    ∃ c ∈ SCCutsPre.relDepths d pre T v, q.length - v.length ≤ c := by
  rcases SCCutsPre.N.cut_bal_aux.exists_leaf_below hd pre T hq with
    ⟨δ, hδ, hqδ⟩ | ⟨δ, hδ, hqδ, hmδ⟩
  · refine ⟨δ.length - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
      (Or.inl ⟨δ, ⟨hδ, hpre.trans hqδ⟩, rfl⟩), ?_⟩
    have h1 := hpre.length_le
    have h2 := hqδ.length_le
    omega
  · refine ⟨δ.length + 1 - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
      (Or.inr ⟨δ, ⟨hδ, hpre.trans hqδ, hmδ⟩, rfl⟩), ?_⟩
    have h1 := hpre.length_le
    have h2 := hqδ.length_le
    omega

private lemma kidCount_trunc_eq {V : Type} {d : ℕ} {pre : Option V} {T : Cut V d}
    {r : ℕ} {γ : Wd d} (hγ : γ.length + 1 < r) :
    SCCutsPre.kidCount d (truncCut T r) γ = SCCutsPre.kidCount d T γ := by
  unfold SCCutsPre.kidCount
  congr 1
  apply Finset.filter_congr
  intro i _
  have hlen : (γ ++ [i]).length < r := by simpa using hγ
  constructor
  · intro hi
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (mem_trunc_S.1 h).1
    · rcases mem_trunc_P.1 h with h | h
      · exact mem_union_right _ h.1
      · exact mem_union_left _ h.1
  · intro hi
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (mem_trunc_S.2 ⟨h, hlen⟩)
    · exact mem_union_right _ (mem_trunc_P.2 (Or.inl ⟨h, hlen.le⟩))

private lemma trunc_cap_bound {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {pre : Option V} {T : Cut V d} {r : ℕ} {v : Wd d} {a : ℕ}
    (ha : a ∈ SCCutsPre.relDepths d pre (truncCut T r) v) : a ≤ r - v.length := by
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at ha
  rcases ha with ⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, -⟩, rfl⟩
  · rcases mem_trunc_P.1 hγ with h | h
    · have hv := hpre.length_le
      omega
    · have hv := hpre.length_le
      omega
  · have hlt := (mem_trunc_S.1 hγ).2
    have hv := hpre.length_le
    omega

private lemma trunc_old_upper {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V}
    {pre : Option V} {T : Cut V d} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hT : SCCutsPre.IsCut G d x pre T) (hadj : ∀ a, pre = some a → G.Adj x a)
    {r : ℕ} {v : Wd d} {a : ℕ} (hd : 1 ≤ d)
    (ha : a ∈ SCCutsPre.relDepths d pre (truncCut T r) v) :
    ∃ c ∈ SCCutsPre.relDepths d pre T v, a ≤ c := by
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at ha
  rcases ha with ⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩
  · rcases mem_trunc_P.1 hγ with h | h
    · exact ⟨γ.length - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
        (Or.inl ⟨γ, ⟨h.1, hpre⟩, rfl⟩), le_rfl⟩
    · exact trunc_old_cap hd h.1 hpre
  · have hγS := mem_trunc_S.1 hγ
    by_cases hmold : 0 < SCCutsPre.missing d pre T γ
    · exact ⟨γ.length + 1 - v.length, SCCutsPre.N.cut_bal_aux.mem_relDepths.2
        (Or.inr ⟨γ, ⟨hγS.1, hpre, hmold⟩, rfl⟩), le_rfl⟩
    · have hkold := kidCount_le_slot hdeg hT hadj hγS.1
      have hnewlt : SCCutsPre.kidCount d (truncCut T r) γ < SCCutsPre.slotCount d pre γ := by
        unfold SCCutsPre.missing at hm
        omega
      have holdeq : SCCutsPre.kidCount d T γ = SCCutsPre.slotCount d pre γ := by
        unfold SCCutsPre.missing at hmold
        omega
      have hcard : SCCutsPre.kidCount d (truncCut T r) γ < SCCutsPre.kidCount d T γ := by omega
      obtain ⟨i, hi, hinew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hi' : γ ++ [i] ∈ T.S ∪ T.P := by
        simpa [SCCutsPre.kidCount] using hi
      have hinew' : γ ++ [i] ∉ (truncCut T r).S ∪ (truncCut T r).P := by
        simpa [SCCutsPre.kidCount] using hinew
      have hiS : γ ++ [i] ∈ T.S := by
        rcases mem_union.1 hi' with h | h
        · exact h
        · exact False.elim (hinew' (mem_union_right _
            (mem_trunc_P.2 (Or.inl ⟨h, by simp; omega⟩))))
      have hlen : (γ ++ [i]).length = r := by
        have hle : (γ ++ [i]).length ≤ r := by simp; omega
        by_contra hne
        exact hinew' (mem_union_left _ (mem_trunc_S.2 ⟨hiS, by omega⟩))
      have hcap := trunc_old_cap (pre := pre) (v := v) (q := γ ++ [i]) hd hiS
        (hpre.trans (List.prefix_append _ _))
      simpa only [List.length_append, List.length_singleton] using hcap

private lemma trunc_old_of_not_cap {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V}
    {pre : Option V} {T : Cut V d} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hT : SCCutsPre.IsCut G d x pre T) (hadj : ∀ a, pre = some a → G.Adj x a)
    {r : ℕ} {v : Wd d} {a : ℕ}
    (ha : a ∈ SCCutsPre.relDepths d pre (truncCut T r) v) (hne : a ≠ r - v.length) :
    a ∈ SCCutsPre.relDepths d pre T v := by
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at ha ⊢
  rcases ha with ⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩
  · rcases mem_trunc_P.1 hγ with h | h
    · exact Or.inl ⟨γ, ⟨h.1, hpre⟩, rfl⟩
    · exact False.elim (hne (by rw [h.2]))
  · have hγS := mem_trunc_S.1 hγ
    have hv := hpre.length_le
    have hlt : γ.length + 1 < r := by omega
    have hk := kidCount_trunc_eq (pre := pre) (T := T) (γ := γ) hlt
    have hmold : 0 < SCCutsPre.missing d pre T γ := by
      unfold SCCutsPre.missing
      rw [← hk]
      exact hm
    exact Or.inr ⟨γ, ⟨hγS.1, hpre, hmold⟩, rfl⟩

private lemma one_le_of_isBal {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {K : ℕ} (hd : 1 ≤ d) (hT : SCCutsPre.IsCut G d x pre T)
    (hbal : SCCutsPre.IsBal d pre K T) : 1 ≤ K := by
  obtain ⟨a, ha⟩ := SCCutsPre.N.cut_bal_aux.relDepths_nonempty hd pre T hT.root_mem
  have ha1 := SCCutsPre.N.cut_bal_aux.one_le_of_mem_relDepths hT hT.root_mem ha
  have hle := hbal [] hT.root_mem a ha a ha
  by_cases hK : K = 0
  · subst K
    simp at hle
    omega
  · omega

private lemma isBal_trunc {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {K : ℕ} {r : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hT : SCCutsPre.IsCut G d x pre T) (hadj : ∀ a, pre = some a → G.Adj x a)
    (hbal : SCCutsPre.IsBal d pre K T) : SCCutsPre.IsBal d pre K (truncCut T r) := by
  have hK := one_le_of_isBal hd hT hbal
  intro v hv a ha b hb
  obtain ⟨c, hc, hac⟩ := trunc_old_upper hdeg hT hadj hd ha
  by_cases hbc : b = r - v.length
  · have hab := trunc_cap_bound ha
    rw [← hbc] at hab
    exact hab.trans (by simpa using Nat.mul_le_mul_right b hK)
  · have hbold := trunc_old_of_not_cap hdeg hT hadj hb hbc
    exact hac.trans (hbal v (mem_trunc_S.1 hv).1 c hc b hbold)

private lemma isGeod_sub {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} (hT : SCCutsPre.IsCut G d x pre T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hy : y ∈ T.S) :
    SCCutsPre.IsGeod d G (T.lab y) (subCut T y) := by
  intro δ hδ
  have hsub := isCut_sub hT hy
  have hold : y ++ δ ∈ T.S ∪ T.P := by
    rcases mem_union.1 hδ with h | h
    · exact mem_union_left _ (mem_sub_S.1 h)
    · exact mem_union_right _ (mem_sub_P.1 h)
  have hpath := SCCutsPre.route_mem_pfrom hsub δ hδ
  obtain ⟨hhead, -, hchain⟩ := Walks.mem_pfrom.1 hpath
  have hlast := SCCutsPre.route_getLast? (subCut T y) δ
  have hupper := SCCutsPre.dist_le_of_chain hhead hlast hchain
  rw [SCCutsPre.length_route] at hupper
  have hrootpath := SCCutsPre.route_mem_pfrom hT y (mem_union_left _ hy)
  obtain ⟨hyhead, -, hychain⟩ := Walks.mem_pfrom.1 hrootpath
  have hylast := SCCutsPre.route_getLast? T y
  obtain ⟨hreach, -⟩ := SCCutsPre.N.cut_raw_geom_aux.reachable_and_dist_le_of_chain
    hyhead hylast hychain
  have htri := hreach.dist_triangle_left (T.lab (y ++ δ))
  have hgeoδ := hgeo (y ++ δ) hold
  have hgeoy := hgeo y (mem_union_left _ hy)
  change G.dist x (T.lab y) = y.length at hgeoy
  change G.dist (T.lab y) (T.lab (y ++ δ)) = δ.length
  change G.dist x (T.lab (y ++ δ)) = (y ++ δ).length at hgeoδ
  simp only [List.length_append] at hgeoδ
  change G.dist (T.lab y) (T.lab (y ++ δ)) ≤ δ.length at hupper
  omega

private lemma trunc_shortening_mono {V : Type} {d : ℕ} (T : Cut V d) {r s : ℕ}
    (hrs : r ≤ s) : SCCutsPre.IsShortening d (truncCut T r) (truncCut T s) := by
  refine ⟨?_, ?_, fun γ hγ => rfl⟩
  · intro γ hγ
    have h := mem_trunc_S.1 hγ
    exact mem_trunc_S.2 ⟨h.1, by omega⟩
  · intro γ hγ
    rcases mem_trunc_P.1 hγ with h | h
    · exact mem_union_right _ (mem_trunc_P.2 (Or.inl ⟨h.1, by omega⟩))
    · by_cases hlt : γ.length < s
      · exact mem_union_left _ (mem_trunc_S.2 ⟨h.1, hlt⟩)
      · exact mem_union_right _ (mem_trunc_P.2 (Or.inr ⟨h.1, by omega⟩))

private lemma sub_shortening_of {V : Type} {d : ℕ} {T₁ T₂ : Cut V d}
    (h : SCCutsPre.IsShortening d T₁ T₂) (y : Wd d) :
    SCCutsPre.IsShortening d (subCut T₁ y) (subCut T₂ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    exact mem_sub_S.2 (h.1 (mem_sub_S.1 hγ))
  · intro γ hγ
    rcases mem_union.1 (h.2.1 (mem_sub_P.1 hγ)) with hS | hP
    · exact mem_union_left _ (mem_sub_S.2 hS)
    · exact mem_union_right _ (mem_sub_P.2 hP)
  · intro γ hγ
    apply h.2.2
    rcases mem_union.1 hγ with hS | hP
    · exact mem_union_left _ (mem_sub_S.1 hS)
    · exact mem_union_right _ (mem_sub_P.1 hP)

private lemma leafWin_prom {V : Type} {d : ℕ} (T : Cut V d) (pm : V → V → Bool)
    (lo hi : ℝ) (h : LeafWin T (lo + 1) hi) : LeafWin (promCut T pm) lo hi := by
  constructor
  · intro γ hγ
    rcases mem_prom_P.1 hγ with hp | hp
    · have hb := h.1 γ hp.1
      exact ⟨by linarith [hb.1], hb.2⟩
    · obtain ⟨δ, hδ, hne, -, hd⟩ := mem_promPar.1 hp.1
      have hb := h.1 δ hδ
      have hlen : γ.length + 1 = δ.length := by
        have hpos : 0 < δ.length := List.length_pos_iff.2 hne
        rw [← hd, List.length_dropLast]
        omega
      have hlenR : (δ.length : ℝ) = (γ.length : ℝ) + 1 := by exact_mod_cast hlen.symm
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro γ hγ
    exact h.2 γ (mem_prom_S.1 hγ).1

private lemma leaf_depth_lower {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d K Cadm : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {W : ℝ} (hd : 2 ≤ d) (hW0 : 0 < W) (hW1 : W ≤ 1)
    (hadm : SCCutsPre.IsAdmCut G d G K Cadm x pre (SCTransport.rIdx d W) W T)
    {γ : Wd d} (hγ : γ ∈ T.P) :
    ((SCTransport.rIdx d W : ℝ) - Real.logb d (Cadm * d)) / 2 ≤ (γ.length : ℝ) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hterm : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
    Finset.single_le_sum (f := fun δ : Wd d => ((d : ℝ)⁻¹) ^ (2 * δ.length))
      (fun _ _ => by positivity) hγ
  have hleaf : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ SCCutsPre.leafMass d pre T := by
    unfold SCCutsPre.leafMass
    refine hterm.trans (le_add_of_nonneg_right ?_)
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hpow : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ((Cadm : ℝ) * d) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d W := by
    calc
      ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ SCCutsPre.leafMass d pre T := hleaf
      _ ≤ (Cadm : ℝ) * W := hadm.mass
      _ ≤ (Cadm : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d W) :=
        mul_le_mul_of_nonneg_left (CritFPTAS.SCCutsPre.N.rIdx_upper hd hW0 hW1)
          (Nat.cast_nonneg _)
      _ = ((Cadm : ℝ) * d) * ((d : ℝ)⁻¹) ^ SCTransport.rIdx d W := by ring
  have hC : (0 : ℝ) < Cadm := by
    by_contra hn
    have hz : (Cadm : ℝ) = 0 := by
      apply le_antisymm _ (Nat.cast_nonneg _)
      push_neg at hn
      exact hn
    rw [hz] at hpow
    norm_num at hpow
    exact (not_lt_of_ge hpow) (by positivity)
  have hB : (0 : ℝ) < (Cadm : ℝ) * d := mul_pos hC (by positivity)
  have hlog := Real.logb_le_logb_of_le hd1 (by positivity) hpow
  rw [Real.logb_mul hB.ne' (by positivity), Real.logb_pow, Real.logb_inv,
    Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one hd1] at hlog
  norm_num at hlog
  push_cast at hlog
  linarith

private lemma leafWin_treeU {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d K Cadm CB A0 g r s : ℕ}
    {x : V} {pre : Option V} {T : Cut V d} {W : ℝ} {y : Wd d}
    (hd : 2 ≤ d) (hW0 : 0 < W) (hW1 : W ≤ 1)
    (hadm : SCCutsPre.IsAdmCut G d G K Cadm x pre (SCTransport.rIdx d W) W T)
    (hylen : y.length ≤ g + CB) (hA0 : 4 ≤ A0) (hrg : A0 * (1 + g) ≤ r)
    (hrR : r < SCTransport.rIdx d W) (hrs : r ≤ s) (hs2 : s ≤ 2 * r) :
    LeafWin (treeU T y s)
      ((1 / 2 - 1 / (A0 : ℝ)) * r - (Real.logb d (Cadm * d) / 2 + CB + 2) + 1)
      (2 * r) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hB0 : 0 ≤ Real.logb d (Cadm * d) := by
    by_cases hC : Cadm = 0
    · subst Cadm
      simp
    · apply Real.logb_nonneg hd1
      have hC1 : 1 ≤ Cadm := by omega
      have hprod : 1 ≤ Cadm * d := by nlinarith
      exact_mod_cast hprod
  have hA0pos : (0 : ℝ) < A0 := by exact_mod_cast (by omega : 0 < A0)
  have hdiv : (g : ℝ) + 1 ≤ (r : ℝ) / A0 := by
    rw [le_div_iff₀ hA0pos]
    exact_mod_cast (by nlinarith [hrg] : (g + 1) * A0 ≤ r)
  have hdiv' : (g : ℝ) + 1 ≤ (1 / (A0 : ℝ)) * r := by
    calc
      (g : ℝ) + 1 ≤ (r : ℝ) / A0 := hdiv
      _ = (1 / (A0 : ℝ)) * r := by ring
  have hyR : (y.length : ℝ) ≤ (g : ℝ) + CB := by exact_mod_cast hylen
  have hrR' : (r : ℝ) + 1 ≤ (SCTransport.rIdx d W : ℝ) := by exact_mod_cast (by omega)
  have hsr : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hs2' : (s : ℝ) ≤ 2 * r := by exact_mod_cast hs2
  constructor
  · intro δ hδ
    have hold := mem_sub_P.1 hδ
    have hlen : ((y ++ δ).length : ℝ) = (y.length : ℝ) + δ.length := by simp
    have hy0 : (0 : ℝ) ≤ (y.length : ℝ) := by positivity
    have hδ0 : (0 : ℝ) ≤ (δ.length : ℝ) := by positivity
    rcases mem_trunc_P.1 hold with hp | hp
    · have hl := leaf_depth_lower hd hW0 hW1 hadm hp.1
      have hu : ((y ++ δ).length : ℝ) ≤ s := by exact_mod_cast hp.2
      constructor <;> linarith
    · have hcap : ((y ++ δ).length : ℝ) = s := by exact_mod_cast hp.2
      constructor <;> linarith
  · intro δ hδ
    have hold := mem_sub_S.1 hδ
    have hlt := (mem_trunc_S.1 hold).2
    simp only [List.length_append] at hlt
    have hlen' : (δ.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : δ.length ≤ s)
    linarith

private lemma mem_S_of_proper_prefix {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {γ δ : Wd d} (hγ : γ ∈ T.S ∪ T.P) (hpre : δ <+: γ) (hne : δ ≠ γ) : δ ∈ T.S := by
  induction γ using List.reverseRecOn with
  | nil => exact False.elim (hne (List.prefix_nil.1 hpre))
  | append_singleton γ' i ih =>
      rcases List.prefix_concat_iff.1 hpre with h | h
      · exact False.elim (hne h)
      · by_cases hδ : δ = γ'
        · subst δ
          exact SCCutsPre.dropLast_mem_S hT hγ
        · exact ih (mem_union_left _ (SCCutsPre.dropLast_mem_S hT hγ)) h hδ

private lemma pre_not_mem_route {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hgeo : SCCutsPre.IsGeod d G x T) (ha : G.Adj a x)
    {γ : Wd d} (hγ : γ ∈ T.S ∪ T.P) : a ∉ SCCutsPre.route d T γ := by
  intro hm
  obtain ⟨δ, hpre, hlab⟩ := SCCutsPre.mem_route.1 hm
  by_cases hne : δ = γ
  · subst δ
    have hdist : G.dist x a ≤ 1 := by
      have hchain : ([x, a] : List V).IsChain G.Adj := by simpa using ha.symm
      simpa using SCCutsPre.dist_le_of_chain (l := [x, a]) rfl (by simp) hchain
    have hg := hgeo γ hγ
    rw [hlab] at hg
    have hlen : γ.length = 1 := by
      by_cases hz : γ = []
      · subst γ
        have hax : a = x := hlab.symm.trans hT.root_lab
        subst x
        exact False.elim (G.loopless.irrefl _ ha)
      have hp : 0 < γ.length := List.length_pos_iff.2 hz
      omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact (hT.no_back [] i hγ).2 rfl (by simpa using hlab.symm)
  · have hδ := mem_S_of_proper_prefix hT hγ hpre hne
    exact hT.pre_out a rfl δ hδ hlab

private lemma isLvArm_cons_route {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {v : ℕ → V} {pos : ℕ}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some (v pos)) T)
    (hgeo : SCCutsPre.IsGeod d G x T) (ha : G.Adj (v pos) x)
    (hfwd : 1 ≤ pos → x ≠ v (pos - 1)) {γ : Wd d} (hγ : γ ∈ T.S ∪ T.P) :
    IsLvArm G v pos (v pos :: SCCutsPre.route d T γ) := by
  obtain ⟨hhead, hnd, hchain⟩ := Walks.mem_pfrom.1 (SCCutsPre.route_mem_pfrom hT γ hγ)
  refine ⟨rfl, List.nodup_cons.2 ⟨pre_not_mem_route hT hgeo ha hγ, hnd⟩, ?_, ?_⟩
  · apply hchain.cons
    intro y hy
    rw [hhead] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst y
    exact ha
  · intro hi
    simpa [← List.head?_eq_getElem?, hhead] using hfwd hi

private lemma route_of_shortening {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {U T : Cut V d} (hU : SCCutsPre.IsCut G d x pre U)
    (hs : SCCutsPre.IsShortening d U T) {γ : Wd d} (hγ : γ ∈ U.S ∪ U.P) :
    SCCutsPre.route d U γ = SCCutsPre.route d T γ := by
  induction γ using List.reverseRecOn with
  | nil =>
      rw [SCCutsPre.route_nil, SCCutsPre.route_nil,
        hs.2.2 [] (mem_union_left _ hU.root_mem)]
  | append_singleton δ i ih =>
      have hδ : δ ∈ U.S := SCCutsPre.dropLast_mem_S hU hγ
      rw [SCCutsPre.route_concat, SCCutsPre.route_concat,
        ih (mem_union_left _ hδ), hs.2.2 _ hγ]

private lemma yR_route_sub {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (T : Cut V d) (y : Wd d) (a : V) :
    ∀ δ : Wd d, (a :: SCCutsPre.route d T y) ++ (SCCutsPre.route d (subCut T y) δ).tail =
      a :: SCCutsPre.route d T (y ++ δ) := by
  intro δ
  induction δ using List.reverseRecOn with
  | nil => simp [SCCutsPre.route_nil, subCut]
  | append_singleton δ i ih =>
      have hne : SCCutsPre.route d (subCut T y) δ ≠ [] := by
        intro h
        have := SCCutsPre.length_route (subCut T y) δ
        rw [h] at this
        simp at this
      rw [show y ++ (δ ++ [i]) = (y ++ δ) ++ [i] by simp [List.append_assoc],
        SCCutsPre.route_concat, SCCutsPre.route_concat,
        List.tail_append_of_ne_nil hne, ← List.append_assoc, ih]
      simp [subCut]

private lemma arm_of_shortening {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {v : ℕ → V} {pos : ℕ}
    {T : Cut V d} {y : Wd d} {r : ℕ} {U : Cut V d} {pre : Option V}
    (hT : SCCutsPre.IsCut G d x (some (v pos)) T) (hgeo : SCCutsPre.IsGeod d G x T)
    (ha : G.Adj (v pos) x) (hfwd : 1 ≤ pos → x ≠ v (pos - 1))
    (hU : SCCutsPre.IsCut G d ((truncCut T r).lab y) pre U)
    (hs : SCCutsPre.IsShortening d U (subCut (truncCut T r) y))
    {b : Wd d} (hb : b ∈ U.P) :
    IsLvArm G v pos ((v pos :: SCCutsPre.route d T y) ++ (SCCutsPre.route d U b).tail) := by
  have hbU : b ∈ U.S ∪ U.P := mem_union_right _ hb
  have hbs := hs.2.1 hb
  have hold : y ++ b ∈ T.S ∪ T.P := by
    rcases mem_union.1 hbs with hS | hP
    · rcases mem_trunc_S.1 (mem_sub_S.1 hS) with h
      exact mem_union_left _ h.1
    · rcases mem_trunc_P.1 (mem_sub_P.1 hP) with h | h
      · exact mem_union_right _ h.1
      · exact mem_union_left _ h.1
  rw [route_of_shortening hU hs hbU]
  change IsLvArm G v pos ((v pos :: SCCutsPre.route d (truncCut T r) y) ++
    (SCCutsPre.route d (subCut (truncCut T r) y) b).tail)
  rw [yR_route_sub (truncCut T r) y (v pos) b]
  exact isLvArm_cons_route hT hgeo ha hfwd hold

private lemma yR_length {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {ι : Type}
    (F : LvRows V d ι) (v : ℕ → V) (i : ι) :
    (F.yR v i).length = (F.y i).length + 2 := by
  simp [LvRows.yR, SCCutsPre.length_route]

private lemma leafWin_mono {V : Type} {d : ℕ} {T : Cut V d} {lo lo' hi hi' : ℝ}
    (h : LeafWin T lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : LeafWin T lo' hi' :=
  ⟨fun γ hγ => ⟨le_trans hlo (h.1 γ hγ).1, le_trans (h.1 γ hγ).2 hhi⟩,
    fun γ hγ => le_trans (h.2 γ hγ) hhi⟩

private lemma shortening_refl {V : Type} {d : ℕ} (T : Cut V d) :
    SCCutsPre.IsShortening d T T :=
  ⟨fun _ hγ => hγ, fun _ hγ => mem_union_right _ hγ, fun _ _ => rfl⟩

private lemma isBal_mono {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {pre : Option V}
    {T : Cut V d} {K K' : ℕ} (hK : K ≤ K') (h : SCCutsPre.IsBal d pre K T) :
    SCCutsPre.IsBal d pre K' T :=
  fun v hv a ha b hb => le_trans (h v hv a ha b hb) (Nat.mul_le_mul_right _ hK)

private lemma isGeod_trunc {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {T : Cut V d} {r : ℕ}
    (hgeo : SCCutsPre.IsGeod d G x T) : SCCutsPre.IsGeod d G x (truncCut T r) := by
  intro γ hγ
  apply hgeo
  rcases mem_union.1 hγ with h | h
  · exact mem_union_left _ (mem_trunc_S.1 h).1
  · rcases mem_trunc_P.1 h with h | h
    · exact mem_union_right _ h.1
    · exact mem_union_left _ h.1

/-- The unpromoted tree below the prescription is a forward cut at the prescribed vertex. -/
private lemma treeU_isCut {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x ap : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} {s : ℕ} (hT : SCCutsPre.IsCut G d x pre T)
    (hy : y ∈ T.S) (hys : y.length < s) (ha : subPre pre T y = some ap) :
    SCCutsPre.IsCut G d (T.lab y) (some ap) (treeU T y s) := by
  have hTr := isCut_trunc (r := s) hT (by omega)
  have h := isCut_sub hTr (mem_trunc_S.2 ⟨hy, hys⟩)
  have ha' : subPre pre (truncCut T s) y = some ap := ha
  rw [ha'] at h
  exact h

private lemma treeU_isGeod {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} {s : ℕ} (hT : SCCutsPre.IsCut G d x pre T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hy : y ∈ T.S) (hys : y.length < s) :
    SCCutsPre.IsGeod d G (T.lab y) (treeU T y s) :=
  isGeod_sub (isCut_trunc hT (by omega)) (isGeod_trunc hgeo) (mem_trunc_S.2 ⟨hy, hys⟩)

private lemma treeU_isBal {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x ap : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} {K s : ℕ} (hd : 1 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1)
    (hT : SCCutsPre.IsCut G d x pre T) (hadj : ∀ b, pre = some b → G.Adj x b)
    (hbal : SCCutsPre.IsBal d pre K T) (hy : y ∈ T.S) (hys : y.length < s)
    (ha : subPre pre T y = some ap) :
    SCCutsPre.IsBal d (some ap) K (treeU T y s) := by
  have h := isBal_sub (isBal_trunc (r := s) hd hdeg hT hadj hbal) y
  have ha' : subPre pre (truncCut T s) y = some ap := ha
  rw [ha'] at h
  exact h

/-- The prescribed route: its last vertex is the prescribed one, the previous its predecessor. -/
private lemma yR_getLast {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (T : Cut V d)
    (u : V) (y : Wd d) :
    (u :: SCCutsPre.route d T y).getLast? = some (T.lab y) ∧
      (u :: SCCutsPre.route d T y).dropLast.getLast? =
        some (if y = [] then u else T.lab y.dropLast) := by
  induction y using List.reverseRecOn with
  | nil => simp [SCCutsPre.route_nil]
  | append_singleton y' c ih =>
      have hcons : u :: (SCCutsPre.route d T y' ++ [T.lab (y' ++ [c])]) =
          (u :: SCCutsPre.route d T y') ++ [T.lab (y' ++ [c])] := rfl
      constructor
      · rw [SCCutsPre.route_concat, hcons, List.getLast?_concat]
      · rw [SCCutsPre.route_concat, hcons, List.dropLast_concat]
        simpa using ih.1

/-- (H2) for the pair of two unpromoted trees at caps `s ≤ t`. -/
private lemma treePairOK_UU {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d K Cadm CB A0 g r s t : ℕ}
    {x ap : V} {v : ℕ → V} {pos : ℕ} {T : Cut V d} {W : ℝ} {y : Wd d}
    (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (hW0 : 0 < W) (hW1 : W ≤ 1)
    (hadm : SCCutsPre.IsAdmCut G d G K Cadm x (some (v pos)) (SCTransport.rIdx d W) W T)
    (hadjx : G.Adj (v pos) x) (hadjA : G.Adj ap (T.lab y))
    (hy : y ∈ T.S) (hylen : y.length ≤ g + CB)
    (ha : subPre (some (v pos)) T y = some ap)
    (hA0 : 4 ≤ A0) (hrg : A0 * (1 + g) ≤ r) (hrR : r < SCTransport.rIdx d W)
    (hys : y.length < s) (hrs : r ≤ s) (hst : s ≤ t) (ht2 : t ≤ 2 * r) :
    TreePairOK G d (2 * K) (1 / 2 - 1 / (A0 : ℝ))
      (Real.logb d (Cadm * d) / 2 + CB + 2) 2 r ap (treeU T y s) (treeU T y t) := by
  have hT := hadm.cut
  have hadjp : ∀ b, (some (v pos) : Option V) = some b → G.Adj x b := by
    intro b hb
    rw [Option.some_inj] at hb
    subst hb
    exact hadjx.symm
  have hyt : y.length < t := lt_of_lt_of_le hys hst
  have hlab : (treeU T y t).lab [] = T.lab y := by simp [treeU, subCut, truncCut]
  have hlwS := leafWin_treeU hd hW0 hW1 hadm hylen hA0 hrg hrR hrs (le_trans hst ht2)
  have hlwT := leafWin_treeU hd hW0 hW1 hadm hylen hA0 hrg hrR (le_trans hrs hst) ht2
  unfold TreePairOK
  rw [hlab]
  exact ⟨hadjA, Or.inl (treeU_isCut hT hy hys ha), treeU_isCut hT hy hyt ha,
    treeU_isGeod hT hadm.geod hy hyt, sub_shortening_of (trunc_shortening_mono T hst) y,
    isBal_mono (by omega) (treeU_isBal (by omega) hdeg hT hadjp hadm.bal hy hys ha),
    isBal_mono (by omega) (treeU_isBal (by omega) hdeg hT hadjp hadm.bal hy hyt ha),
    leafWin_mono hlwS (by linarith) le_rfl, leafWin_mono hlwT (by linarith) le_rfl⟩

/-- (H2) for the pair (promoted, unpromoted) at cap `s`. -/
private lemma treePairOK_PU {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d K Cadm CB A0 g r s : ℕ}
    {x ap : V} {v : ℕ → V} {pos : ℕ} {T : Cut V d} {W : ℝ} {y : Wd d}
    {pm : V → V → Bool}
    (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (hW0 : 0 < W) (hW1 : W ≤ 1)
    (hadm : SCCutsPre.IsAdmCut G d G K Cadm x (some (v pos)) (SCTransport.rIdx d W) W T)
    (hadjx : G.Adj (v pos) x) (hadjA : G.Adj ap (T.lab y))
    (hy : y ∈ T.S) (hylen : y.length ≤ g + CB)
    (ha : subPre (some (v pos)) T y = some ap)
    (hA0 : 4 ≤ A0) (hrg : A0 * (1 + g) ≤ r) (hrR : r < SCTransport.rIdx d W)
    (hys : y.length < s) (hrs : r ≤ s) (hs2 : s ≤ 2 * r) :
    TreePairOK G d (2 * K) (1 / 2 - 1 / (A0 : ℝ))
      (Real.logb d (Cadm * d) / 2 + CB + 2) 2 r ap (treeP T y pm s) (treeU T y s) := by
  have hT := hadm.cut
  have hadjp : ∀ b, (some (v pos) : Option V) = some b → G.Adj x b := by
    intro b hb
    rw [Option.some_inj] at hb
    subst hb
    exact hadjx.symm
  have hcutS := treeU_isCut hT hy hys ha
  have hbalS := treeU_isBal (by omega : 1 ≤ d) hdeg hT hadjp hadm.bal hy hys ha
  have hlwS := leafWin_treeU hd hW0 hW1 hadm hylen hA0 hrg hrR hrs hs2
  have hlab : (treeU T y s).lab [] = T.lab y := by simp [treeU, subCut, truncCut]
  unfold TreePairOK
  rw [hlab]
  exact ⟨hadjA, isCutOrPin_prom hcutS, hcutS, treeU_isGeod hT hadm.geod hy hys,
    prom_shortening _ _ hcutS, isBal_prom (by omega) hcutS hbalS,
    isBal_mono (by omega) hbalS, leafWin_prom _ _ _ _ hlwS,
    leafWin_mono hlwS (by linarith) le_rfl⟩

/-- Every real leaf route of the unpromoted tree extends the prescribed route to an arm. -/
private lemma arms_treeU {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x ap : V} {v : ℕ → V} {pos s : ℕ}
    {T : Cut V d} {y : Wd d} (hT : SCCutsPre.IsCut G d x (some (v pos)) T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hadjx : G.Adj (v pos) x)
    (hfwd : 1 ≤ pos → x ≠ v (pos - 1)) (hy : y ∈ T.S) (hys : y.length < s)
    (ha : subPre (some (v pos)) T y = some ap) :
    ∀ b ∈ (treeU T y s).P, IsLvArm G v pos ((v pos :: SCCutsPre.route d T y) ++
      (SCCutsPre.route d (treeU T y s) b).tail) := by
  intro b hb
  have hcut' : SCCutsPre.IsCut G d ((truncCut T s).lab y) (some ap) (treeU T y s) :=
    treeU_isCut hT hy hys ha
  have hsh : SCCutsPre.IsShortening d (treeU T y s) (subCut (truncCut T s) y) :=
    shortening_refl _
  exact arm_of_shortening (r := s) hT hgeo hadjx hfwd hcut' hsh hb

/-- The same for the promoted tree (its pin case has the prescribed route itself as the arm). -/
private lemma arms_treeP {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x ap : V} {v : ℕ → V} {pos s : ℕ}
    {T : Cut V d} {y : Wd d} {pm : V → V → Bool}
    (hT : SCCutsPre.IsCut G d x (some (v pos)) T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hadjx : G.Adj (v pos) x)
    (hfwd : 1 ≤ pos → x ≠ v (pos - 1)) (hy : y ∈ T.S) (hys : y.length < s)
    (ha : subPre (some (v pos)) T y = some ap) :
    ∀ b ∈ (treeP T y pm s).P, IsLvArm G v pos ((v pos :: SCCutsPre.route d T y) ++
      (SCCutsPre.route d (treeP T y pm s) b).tail) := by
  intro b hb
  have hcutU := treeU_isCut hT hy hys ha
  by_cases hroot : [] ∈ promPar (treeU T y s) pm
  · have hb0 : b = [] := by
      rcases mem_prom_P.1 hb with h | h
      · exact absurd (h.2 [] hroot List.nil_prefix) (by simp)
      · exact (h.2 [] hroot List.nil_prefix).symm
    subst hb0
    rw [show SCCutsPre.route d (treeP T y pm s) [] = [(treeP T y pm s).lab []] from
      SCCutsPre.route_nil _]
    simpa using isLvArm_cons_route hT hgeo hadjx hfwd (mem_union_left _ hy)
  · have hcut' : SCCutsPre.IsCut G d ((truncCut T s).lab y) (some ap)
        (promCut (treeU T y s) pm) := isCut_prom hcutU hroot
    have hsh : SCCutsPre.IsShortening d (promCut (treeU T y s) pm)
        (subCut (truncCut T s) y) := prom_shortening _ _ hcutU
    exact arm_of_shortening (r := s) hT hgeo hadjx hfwd hcut' hsh hb

/-- **[WIN], mathematical content** (`levels.md:69`): the frozen `WinStmt` with its two statement
repairs, namely the prescription inside the truncation window (`hylt`) and the prescribed route
counted with its pivot step (`CB + 1`); see the module note. -/
theorem win_core {d : ℕ} (hd : 2 ≤ d) (K Cadm A0 CB : ℕ) (hA0 : 4 ≤ A0) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
        ∀ {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι),
          RowOK G d v N K Cadm CB g F i → A0 * (1 + g) ≤ r → r < F.R i →
          (F.y i).length < r → ∀ k : Fin 3,
            NPRowOK G d v N (2 * K) (CB + 1) (1 / 2 - 1 / (A0 : ℝ)) C0 2 g r
              (F.toNP v r) (i, k) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  refine ⟨Real.logb d (Cadm * d) / 2 + CB + 2, ?_, ?_⟩
  · have hB0 : 0 ≤ Real.logb d (Cadm * d) := by
      by_cases hC : Cadm = 0
      · subst hC; simp
      · exact Real.logb_nonneg hd1
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hC (by omega)))
    positivity
  intro V _ _ G _ hdeg v N hbb ι F g r i hrow hrg hrR hylt k
  -- the row data
  have hW0 : 0 < F.W i :=
    lt_of_lt_of_le (SCCutsPre.V0c_pos hd V G hdeg (F.x i)) hrow.wlo
  have hadm : SCCutsPre.IsAdmCut G d G K Cadm (F.x i) (some (v (F.pos i)))
      (SCTransport.rIdx d (F.W i)) (F.W i) (F.T i) := hrow.adm
  have hT := hadm.cut
  have hr1 : 1 ≤ r := by nlinarith [hrg, hA0]
  have hap : subPre (some (v (F.pos i))) (F.T i) (F.y i) = some (F.apre v i) := by
    unfold subPre LvRows.apre
    split_ifs with h <;> rfl
  have hadjA : G.Adj (F.apre v i) ((F.T i).lab (F.y i)) := by
    unfold LvRows.apre
    by_cases hy0 : F.y i = []
    · rw [if_pos hy0, hy0]
      exact hrow.adj
    · rw [if_neg hy0]
      exact hT.adj (F.y i) (mem_union_left _ hrow.ymem) hy0
  have hylt1 : (F.y i).length < r + 1 := by omega
  have hpairU := treePairOK_UU (s := r) (t := r + 1) hd hdeg hW0 hrow.whi hadm hrow.adj hadjA
    hrow.ymem hrow.ylen hap hA0 hrg hrR hylt le_rfl (by omega) (by omega)
  have hpairP0 := treePairOK_PU (s := r) (pm := F.pm i) hd hdeg hW0 hrow.whi hadm hrow.adj hadjA
    hrow.ymem hrow.ylen hap hA0 hrg hrR hylt le_rfl (by omega)
  have hpairP1 := treePairOK_PU (s := r + 1) (pm := F.pm i) hd hdeg hW0 hrow.whi hadm hrow.adj
    hadjA hrow.ymem hrow.ylen hap hA0 hrg hrR hylt1 (by omega) (by omega)
  -- the prescribed route
  have hlast := yR_getLast (F.T i) (v (F.pos i)) (F.y i)
  have hlabr : ∀ s : ℕ, (treeU (F.T i) (F.y i) s).lab [] = (F.T i).lab (F.y i) := by
    intro s; simp [treeU, subCut, truncCut]
  have hlen : ((F.yR v i).length : ℕ) ≤ g + (CB + 1) + 1 := by
    rw [yR_length]
    have := hrow.ylen
    omega
  have hhead : (F.yR v i).head? = some (v (F.pos i)) := rfl
  have hdrop : (F.yR v i).dropLast.getLast? = some (F.apre v i) := by
    have := hlast.2
    unfold LvRows.yR LvRows.apre
    exact this
  have hgetU : ∀ s : ℕ, (F.yR v i).getLast? = some ((treeU (F.T i) (F.y i) s).lab []) := by
    intro s
    rw [hlabr s]
    exact hlast.1
  -- the arms
  have hargU := fun s (hs : (F.y i).length < s) =>
    arms_treeU (s := s) hT hadm.geod hrow.adj hrow.fwd hrow.ymem hs hap
  have hargP := fun s (hs : (F.y i).length < s) =>
    arms_treeP (s := s) (pm := F.pm i) hT hadm.geod hrow.adj hrow.fwd hrow.ymem hs hap
  fin_cases k
  · exact ⟨hrow.pos_le, hpairP0, hhead, hgetU r, hdrop, hlen, hargP r hylt, hargU r hylt⟩
  · exact ⟨hrow.pos_le, hpairU, hhead, hgetU (r + 1), hdrop, hlen, hargU r hylt,
      hargU (r + 1) hylt1⟩
  · exact ⟨hrow.pos_le, hpairP1, hhead, hgetU (r + 1), hdrop, hlen, hargP (r + 1) hylt1,
      hargU (r + 1) hylt1⟩

/-- **[WIN] in the shape of the repaired statement**: `WinStmt` verbatim, except that `A₀` is
"large enough" (`levels.md:69`), `C_B + 4 ≤ A₀`, and that the prescribed route is counted with its
pivot step (`CB + 1`).  With these two repairs the node closes from `win_core`. -/
theorem win_core' {d : ℕ} (hd : 2 ≤ d) (K Cadm A0 CB : ℕ) (hA0 : 4 ≤ A0) (hCB : CB + 4 ≤ A0) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
        ∀ {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι),
          RowOK G d v N K Cadm CB g F i → A0 * (1 + g) ≤ r → r < F.R i → ∀ k : Fin 3,
            NPRowOK G d v N (2 * K) (CB + 1) (1 / 2 - 1 / (A0 : ℝ)) C0 2 g r
              (F.toNP v r) (i, k) := by
  obtain ⟨C0, hC0, hW⟩ := win_core hd K Cadm A0 CB hA0
  refine ⟨C0, hC0, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι F g r i hrow hrg hrR k
  refine hW V G hdeg v N hbb F g r i hrow hrg hrR ?_ k
  have e2 : CB + 4 + 4 * g ≤ A0 + A0 * g :=
    Nat.add_le_add hCB (Nat.mul_le_mul_right _ hA0)
  calc (F.y i).length ≤ g + CB := hrow.ylen
    _ < CB + 4 + 4 * g := by omega
    _ ≤ A0 + A0 * g := e2
    _ = A0 * (1 + g) := by ring
    _ ≤ r := hrg

/-- **The v1 statement of [WIN]** (frozen 2026-12-25 morning, `frozen/sclevels-v1/SCLevelsStmts.lean`),
kept here verbatim so that its two defects stay checked; the re-frozen `WinStmt` (2026-12-25 noon) adds
`CB < A0` and counts the prescribed route with its pivot step (`CB + 1`). -/
def WinStmtV1 (d : ℕ) : Prop :=
  ∀ (K Cadm A0 CB : ℕ), 4 ≤ A0 → ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι),
        RowOK G d v N K Cadm CB g F i → A0 * (1 + g) ≤ r → r < F.R i → ∀ k : Fin 3,
          NPRowOK G d v N (2 * K) CB (1 / 2 - 1 / (A0 : ℝ)) C0 2 g r (F.toNP v r) (i, k)

/-- **Defect 1 of the v1 statement, extracted** (`SCLevelsStmts.lean:402`, `NPRowOK` at
`SCLevelsStmts.lean:281`, `RowOK` at `SCLevelsStmts.lean:258`): `WinStmt d` forces
`|y_i| + 2 ≤ g + C_B + 1` on every row that `RowOK` admits, while `RowOK.ylen` only gives
`|y_i| ≤ g + C_B`.  The prescribed route `yR` carries the pivot step as well. -/
theorem win_forces_short_prescription {d : ℕ} (h : WinStmtV1 d) (K Cadm A0 CB : ℕ) (hA0 : 4 ≤ A0)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ d + 1) (v : ℕ → V) (N : ℕ) (hbb : IsBackbone G v N)
    {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι)
    (hrow : RowOK G d v N K Cadm CB g F i) (hrg : A0 * (1 + g) ≤ r) (hrR : r < F.R i) :
    (F.y i).length + 2 ≤ g + CB + 1 := by
  obtain ⟨C0, -, hW⟩ := h K Cadm A0 CB hA0
  obtain ⟨-, -, -, -, -, hlen, -, -⟩ := hW V G hdeg v N hbb F g r i hrow hrg hrR 0
  rwa [show (F.toNP v r).yR (i, 0) = F.yR v i from rfl, yR_length] at hlen

/-- **Defect 2 of the v1 statement, extracted**: `WinStmtV1 d` forces the prescription to lie
strictly inside the truncation window, `|y_i| < r`, which the hypotheses do not give
(`RowOK.ylen` allows `|y_i| ≤ g + C_B` and `C_B` is unrelated to `A₀(1+g) ≤ r`).  Otherwise the
tree below the prescription is empty and is no cut. -/
theorem win_forces_window {d : ℕ} (h : WinStmtV1 d) (K Cadm A0 CB : ℕ) (hA0 : 4 ≤ A0)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ d + 1) (v : ℕ → V) (N : ℕ) (hbb : IsBackbone G v N)
    {ι : Type} (F : LvRows V d ι) (g r : ℕ) (i : ι)
    (hrow : RowOK G d v N K Cadm CB g F i) (hrg : A0 * (1 + g) ≤ r) (hrR : r < F.R i) :
    (F.y i).length < r := by
  obtain ⟨C0, -, hW⟩ := h K Cadm A0 CB hA0
  have hn := hW V G hdeg v N hbb F g r i hrow hrg hrR 0
  have hroot := hn.2.1.2.2.1.root_mem
  have h2 : F.y i ++ [] ∈ (truncCut (F.T i) r).S := mem_sub_S.1 hroot
  simpa using (mem_trunc_S.1 h2).2

/-- **[WIN]** (`levels.md:69`; `SCLevelsNodes.lean:102`), the re-frozen statement (2026-12-25 noon):
`win_core` with `|y_i| ≤ g + C_B < A₀(1+g) ≤ r` from `C_B < A₀`.  The v1 statement is not provable,
by `win_forces_short_prescription` and `win_forces_window`. -/
theorem win_proof {d : ℕ} (hd : 2 ≤ d) : WinStmt d := by
  intro K Cadm A0 CB hA0 hCB
  obtain ⟨C0, hC0, hW⟩ := win_core hd K Cadm A0 CB hA0
  refine ⟨C0, hC0, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι F g r i hrow hrg hrR k
  refine hW V G hdeg v N hbb F g r i hrow hrg hrR ?_ k
  have hy : (F.y i).length ≤ g + CB := hrow.ylen
  have hg : g ≤ A0 * g := Nat.le_mul_of_pos_left g (by omega)
  have hrg' : A0 + A0 * g ≤ r := by
    have e : A0 * (1 + g) = A0 + A0 * g := by ring
    rw [← e]; exact hrg
  generalize A0 * g = t at hg hrg'
  omega

end CritFPTAS.SCLevels.N
