import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `two_copy_adm_iff` (`ties.md:7,73`, `combination.md:103`; adapted from `Probe2A2Copies`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.SCCube

private lemma Kmat_cross_zero_aux {Name Comp : Type}
    [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    {D : TieData Name Comp} {cp : Name → Bool} {ccp : Comp → Bool}
    (hloc : CopyLocal D cp ccp) {i j : Name} (h : cp i ≠ cp j) :
    D.Kmat i j = 0 := by
  classical
  unfold TieData.Kmat
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨_, hi, hj, _⟩ := (mem_filter.1 hc).2
  exact absurd ((hloc c i hi).trans (hloc c j hj).symm) h

private lemma cp_of_mem_selNames_aux {Name Comp : Type}
    [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    {D : TieData Name Comp} {cp : Name → Bool} {ccp : Comp → Bool}
    (hloc : CopyLocal D cp ccp) {b : Bool} {Sel : Finset Comp}
    (hS : ∀ c ∈ Sel, ccp c = b) {i : Name} (hi : i ∈ selNames D Sel) : cp i = b := by
  obtain ⟨c, hc, hic⟩ := mem_biUnion.1 hi
  exact (hloc c i hic).trans (hS c hc)

private lemma selNames_split_aux {Name Comp : Type}
    [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
    (D : TieData Name Comp) (ccp : Comp → Bool) (Sel : Finset Comp) :
    selNames D Sel = selNames D (Sel.filter (fun c => ccp c = false)) ∪
      selNames D (Sel.filter (fun c => ccp c = true)) := by
  ext i
  simp only [selNames, mem_union, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨c, hc, hi⟩
    cases h : ccp c
    · exact Or.inl ⟨c, ⟨hc, h⟩, hi⟩
    · exact Or.inr ⟨c, ⟨hc, h⟩, hi⟩
  · rintro (⟨c, ⟨hc, _⟩, hi⟩ | ⟨c, ⟨hc, _⟩, hi⟩)
    · exact ⟨c, hc, hi⟩
    · exact ⟨c, hc, hi⟩

/-- Two-copy block-diagonality of `K`, zero `P` diagonal, and admissibility splitting (`ties.md:7,73`, `combination.md:103`). -/
theorem two_copy_adm_iff_proof : TwoCopyAdmStmt := by
  intro Name Comp _ _ _ _ D cp ccp isP hloc hJ
  classical
  refine ⟨fun i j hij => Kmat_cross_zero_aux hloc hij, ?_, ?_, ?_⟩
  · intro i j
    unfold TieData.Kmat Kcopy
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    cases ccp c <;> simp
  · intro i hP
    exact Kmat_cross_zero_aux hloc (fun h => ((hJ i).2 hP).1 h.symm)
  · intro Sel
    set Sf := Sel.filter (fun c => ccp c = false)
    set St := Sel.filter (fun c => ccp c = true)
    have hSf : ∀ c ∈ Sf, ccp c = false := fun c hc => (mem_filter.1 hc).2
    have hSt : ∀ c ∈ St, ccp c = true := fun c hc => (mem_filter.1 hc).2
    have hcpf : ∀ i ∈ selNames D Sf, cp i = false := fun i hi => cp_of_mem_selNames_aux hloc hSf hi
    have hcpt : ∀ i ∈ selNames D St, cp i = true := fun i hi => cp_of_mem_selNames_aux hloc hSt hi
    have hsplit : selNames D Sel = selNames D Sf ∪ selNames D St := selNames_split_aux D ccp Sel
    have hU : ∀ i, i ∈ ∅ ∪ Sel.biUnion D.names ↔ i ∈ selNames D Sel := fun i => by
      rw [empty_union]; rfl
    constructor
    · rintro ⟨hpd, -, hcl⟩
      have hcl' : ∀ i ∈ selNames D Sel, D.J i ∈ selNames D Sel := fun i hi =>
        (hU _).1 (hcl i ((hU i).2 hi))
      refine ⟨⟨hSf, fun c hc c' hc' hne => hpd c (mem_filter.1 hc).1 c'
        (mem_filter.1 hc').1 hne, ?_⟩, ⟨hSt, fun c hc c' hc' hne => hpd c
        (mem_filter.1 hc).1 c' (mem_filter.1 hc').1 hne, ?_⟩, ?_⟩
      · intro i hi hP
        have hJi := hcl' i (hsplit ▸ mem_union_left _ hi)
        rw [hsplit] at hJi
        rcases mem_union.1 hJi with h | h
        · exact h
        · exfalso
          have h1 := hcpt _ h
          rw [(hJ i).1 hP, hcpf i hi] at h1
          exact Bool.false_ne_true h1
      · intro i hi hP
        have hJi := hcl' i (hsplit ▸ mem_union_right _ hi)
        rw [hsplit] at hJi
        rcases mem_union.1 hJi with h | h
        · exfalso
          have h1 := hcpf _ h
          rw [(hJ i).1 hP, hcpt i hi] at h1
          exact Bool.false_ne_true h1.symm
        · exact h
      · ext x
        constructor
        · intro hx
          obtain ⟨hxU, hxP⟩ := mem_filter.1 hx
          have hJx := hcl' x (hsplit ▸ mem_union_left _ hxU)
          rw [hsplit] at hJx
          have hJxt : D.J x ∈ selNames D St := by
            rcases mem_union.1 hJx with h | h
            · exfalso
              exact ((hJ x).2 hxP).1 ((hcpf _ h).trans (hcpf x hxU).symm)
            · exact h
          exact mem_image.2 ⟨D.J x, mem_filter.2 ⟨hJxt, ((hJ x).2 hxP).2⟩, D.J_invol x⟩
        · intro hx
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
          obtain ⟨hyU, hyP⟩ := mem_filter.1 hy
          have hJy := hcl' y (hsplit ▸ mem_union_right _ hyU)
          rw [hsplit] at hJy
          have hJyf : D.J y ∈ selNames D Sf := by
            rcases mem_union.1 hJy with h | h
            · exact h
            · exfalso
              exact ((hJ y).2 hyP).1 ((hcpt _ h).trans (hcpt y hyU).symm)
          exact mem_filter.2 ⟨hJyf, ((hJ y).2 hyP).2⟩
    · rintro ⟨⟨_, hpdf, hclf⟩, ⟨_, hpdt, hclt⟩, hPL⟩
      refine ⟨?_, fun c _ => disjoint_empty_right _, ?_⟩
      · intro c hc c' hc' hne
        by_cases hcc : ccp c = ccp c'
        · cases hb : ccp c
          · exact hpdf c (mem_filter.2 ⟨hc, hb⟩) c'
              (mem_filter.2 ⟨hc', hcc ▸ hb⟩) hne
          · exact hpdt c (mem_filter.2 ⟨hc, hb⟩) c'
              (mem_filter.2 ⟨hc', hcc ▸ hb⟩) hne
        · exact disjoint_left.2 fun i hi hi' =>
            hcc ((hloc c i hi).symm.trans (hloc c' i hi'))
      · intro i hi
        have hi' := (hU i).1 hi
        refine (hU _).2 ?_
        rw [hsplit] at hi' ⊢
        by_cases hP : isP i
        · rcases mem_union.1 hi' with h | h
          · have : i ∈ (plist D isP St).image D.J := hPL ▸ mem_filter.2 ⟨h, hP⟩
            obtain ⟨y, hy, rfl⟩ := mem_image.1 this
            rw [D.J_invol]
            exact mem_union_right _ (mem_filter.1 hy).1
          · have : D.J i ∈ plist D isP Sf :=
              hPL ▸ mem_image.2 ⟨i, mem_filter.2 ⟨h, hP⟩, rfl⟩
            exact mem_union_left _ (mem_filter.1 this).1
        · rcases mem_union.1 hi' with h | h
          · exact mem_union_left _ (hclf i h hP)
          · exact mem_union_right _ (hclt i h hP)

end CritFPTAS.SCTies.N
