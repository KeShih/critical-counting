import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `two_copy_total_eq` (`ties.md:73`, `combination.md:103`; adapted from `Probe2A2Copies`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.SCCube

private lemma filter_union_of_copies_aux {Comp : Type} [DecidableEq Comp]
    {ccp : Comp → Bool} {A B : Finset Comp}
    (hA : ∀ c ∈ A, ccp c = false) (hB : ∀ c ∈ B, ccp c = true) :
    (A ∪ B).filter (fun c => ccp c = false) = A ∧ (A ∪ B).filter (fun c => ccp c = true) = B := by
  constructor
  · ext c
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hc | hc, h⟩
      · exact hc
      · rw [hB c hc] at h; cases h
    · intro hc; exact ⟨Or.inl hc, hA c hc⟩
  · ext c
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hc | hc, h⟩
      · rw [hA c hc] at h; cases h
      · exact hc
    · intro hc; exact ⟨Or.inr hc, hB c hc⟩

/-- Two-copy positive-sum factorization `total ∅ = ∑ L, Xf L * Xt L` (`ties.md:73`, `combination.md:103`). -/
theorem two_copy_total_eq_proof : TwoCopyAdmStmt → TwoCopyTotalStmt := by
  intro hadm Name Comp _ _ _ _ D cp ccp isP hloc hJ
  classical
  have hadm_iff := (hadm D cp ccp isP hloc hJ).2.2.2
  set W : Finset Comp → ℝ := fun S => ∏ c ∈ S, D.w c
  set PS := (univ : Finset Comp).powerset
  set cond : Finset Comp × Finset Comp → Prop := fun p =>
    AdmCopy D ccp isP false p.1 ∧ AdmCopy D ccp isP true p.2 ∧
      plist D isP p.1 = (plist D isP p.2).image D.J
  set T := (PS ×ˢ PS).filter cond with hT
  have hL : D.total ∅ = ∑ p ∈ T, W p.1 * W p.2 := by
    unfold TieData.total
    refine sum_nbij' (fun S => (S.filter (fun c => ccp c = false),
        S.filter (fun c => ccp c = true))) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have ha := (hadm_iff S).1 (by convert (mem_filter.1 hS).2)
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 (subset_univ _),
        mem_powerset.2 (subset_univ _)⟩, ha⟩
    · intro p hp
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hp
      obtain ⟨e1, e2⟩ := filter_union_of_copies_aux h1.1 h2.1
      have ha : D.Admissible ∅ (p.1 ∪ p.2) := (hadm_iff _).2 (by
        rw [e1, e2]; exact ⟨h1, h2, h3⟩)
      exact mem_filter.2 ⟨mem_powerset.2 (subset_univ _), by convert ha⟩
    · intro S _
      ext c
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc
        cases h : ccp c
        · exact Or.inl ⟨hc, rfl⟩
        · exact Or.inr ⟨hc, rfl⟩
    · intro p hp
      obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hp
      obtain ⟨e1, e2⟩ := filter_union_of_copies_aux h1.1 h2.1
      simp only [e1, e2]
    · intro S _
      simp only [W]
      rw [← prod_filter_mul_prod_filter_not S (fun c => ccp c = false)]
      congr 2
      refine filter_congr fun c _ => ?_
      cases ccp c <;> simp
  have hR : ∑ L : Finset Name, Xf D ccp isP L * Xt D ccp isP L =
      ∑ A ∈ PS, ∑ B ∈ PS, if cond (A, B) then W A * W B else 0 := by
    unfold Xf Xt
    simp only [sum_filter]
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    by_cases hA : AdmCopy D ccp isP false A
    · by_cases hB : AdmCopy D ccp isP true B
      · simp only [hA, hB, true_and, cond]
        rw [sum_eq_single (plist D isP A)]
        · by_cases hc : plist D isP A = (plist D isP B).image D.J
          · rw [if_pos rfl, if_pos hc.symm, if_pos hc]
          · rw [if_pos rfl, if_neg (Ne.symm hc), if_neg hc, mul_zero]
        · intro L _ hL; rw [if_neg (Ne.symm hL), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · simp [hB, cond]
    · simp [hA, cond]
  rw [hL, hR, hT, sum_filter, sum_product]

end CritFPTAS.SCTies.N
