import CritFPTAS.SCPlaceDefs
import CritFPTAS.SCPlaceN_b22_item_factor

/-!
# Node proof `b22_placement_expand` (`SCPlaceN_b22_placement_expand`)

Proves `SCPlace.N.b22_placement_expand` verbatim (`placement.md:59`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

private lemma disjoint_totMarks_iff {Opt Req R : Type*} [Fintype Req] [CommRing R]
    (opt : Opt → BaseItem R) (req : Req → BaseItem R) (W : Finset ℕ)
    (A : Finset Opt) (F : Finset ℕ) :
    Disjoint (totMarks opt req W A) F ↔
      Disjoint W F ∧ (∀ r : Req, Disjoint (req r).marks F) ∧
        (∀ c ∈ A, Disjoint (opt c).marks F) := by
  unfold totMarks
  simp only [Finset.disjoint_union_left, Finset.disjoint_biUnion_left, Finset.mem_univ,
    true_implies, and_assoc]

/-- Full multi-item, multi-label `(B22)` exact placement sum expansion (`placement.md:59`). -/
theorem b22_placement_expand_proof {Opt Req : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [DecidableEq Req] (U : Finset ℕ) (opt : Opt → BaseItem ℂ)
    (req : Req → BaseItem ℂ) (W : Finset ℕ)
    (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U) :
    ∑ A ∈ origAllowedSet opt req,
      (∏ r : Req, (req r).trueW (totMarks opt req W A)) *
      (∏ c ∈ A, (opt c).trueW (totMarks opt req W A)) =
    ∑ σR ∈ reqCompatChoices req W,
      (∏ r : Req, (req r).altW (σR r)) *
      (altPlacementSys U opt hU).partSum (altItemW opt)
        (Finset.univ \ delReqWall opt req W σR) := by
  classical
  -- Step 1: expand required items for each `A`.
  have hreq_exp : ∀ A : Finset Opt,
      ∏ r : Req, (req r).trueW (totMarks opt req W A) =
        ∑ σR ∈ reqCompatChoices req W,
          if ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r)) then
            ∏ r : Req, (req r).altW (σR r)
          else 0 := by
    intro A
    have hrm : ∀ r : Req, (req r).marks ⊆ totMarks opt req W A := by
      intro r x hx
      unfold totMarks
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ r, hx⟩))
    have hfac : ∀ r : Req,
        (req r).trueW (totMarks opt req W A) =
          ∑ σ ∈ (req r).internChoices,
            if Disjoint (totMarks opt req W A) ((req r).forb σ) then (req r).altW σ else 0 :=
      fun r => b22_item_factor_proof (req r) (totMarks opt req W A) (hrm r)
    simp_rw [hfac]
    rw [Finset.prod_univ_sum (fun r : Req => (req r).internChoices)
      (fun r σ => if Disjoint (totMarks opt req W A) ((req r).forb σ) then (req r).altW σ else 0)]
    unfold reqCompatChoices
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σR _ => ?_
    rw [prod_ite_zero]
    have hiff : (∀ r ∈ (Finset.univ : Finset Req),
          Disjoint (totMarks opt req W A) ((req r).forb (σR r))) ↔
        ((∀ r : Req, Disjoint W ((req r).forb (σR r)) ∧
            ∀ r' : Req, Disjoint (req r').marks ((req r).forb (σR r))) ∧
          (∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r)))) := by
      simp only [mem_univ, true_implies, disjoint_totMarks_iff]
      constructor
      · intro h
        exact ⟨fun r => ⟨(h r).1, (h r).2.1⟩, fun r => (h r).2.2⟩
      · rintro ⟨h1, h2⟩ r
        exact ⟨(h1 r).1, (h1 r).2, h2 r⟩
    by_cases h1 : ∀ r : Req, Disjoint W ((req r).forb (σR r)) ∧
        ∀ r' : Req, Disjoint (req r').marks ((req r).forb (σR r))
    · by_cases h2 : ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r))
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1]
  -- Swap sums over `A` and `σR`.
  simp_rw [hreq_exp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σR hσR => ?_
  have hlhs_pull :
      (∑ A ∈ origAllowedSet opt req,
        (if ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r)) then
          ∏ r : Req, (req r).altW (σR r) else 0) *
        ∏ c ∈ A, (opt c).trueW (totMarks opt req W A)) =
      (∏ r : Req, (req r).altW (σR r)) *
        ∑ A ∈ (origAllowedSet opt req).filter
            (fun A => ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r))),
          ∏ c ∈ A, (opt c).trueW (totMarks opt req W A) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> ring
  rw [hlhs_pull]
  congr 1
  -- Step 2: for fixed `σR`, equate the sum over `GoodA` with `partSum` over `GoodB`.
  set S := altPlacementSys U opt hU
  set GoodA := (origAllowedSet opt req).filter
    (fun A => ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r)))
  set GoodB := (Finset.univ \ delReqWall opt req W σR).powerset.filter S.Allowed
  set projB : Finset (AltItem opt) → Finset Opt := fun B => B.image fun x => x.1.1
  have hmaps : ∀ B ∈ GoodB, projB B ∈ GoodA := by
    intro B hB
    rw [mem_filter, mem_powerset] at hB
    obtain ⟨hBsub, hBall⟩ := hB
    have hnotdel : ∀ x ∈ B, x ∉ delReqWall opt req W σR := fun x hx =>
      (mem_sdiff.mp (hBsub hx)).2
    have hdel_ok : ∀ x ∈ B,
        Disjoint W ((opt x.1.1).forb x.1.2) ∧
        (∀ r : Req, Disjoint (opt x.1.1).origSupp (req r).origSupp ∧
          Disjoint (req r).marks ((opt x.1.1).forb x.1.2) ∧
          Disjoint (opt x.1.1).marks ((req r).forb (σR r))) := by
      intro x hx
      have hnd : ¬ (¬ Disjoint W ((opt x.1.1).forb x.1.2) ∨
          ∃ r : Req,
            ¬ Disjoint (opt x.1.1).origSupp (req r).origSupp ∨
            ¬ Disjoint (req r).marks ((opt x.1.1).forb x.1.2) ∨
            ¬ Disjoint (opt x.1.1).marks ((req r).forb (σR r))) := fun hp =>
        hnotdel x hx (Finset.mem_filter.mpr ⟨mem_univ x, hp⟩)
      push Not at hnd
      exact hnd
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_univ _), ?_, ?_⟩
      · intro c₁ hc₁ c₂ hc₂ hne
        obtain ⟨x, hxB, rfl⟩ := mem_image.mp hc₁
        obtain ⟨y, hyB, rfl⟩ := mem_image.mp hc₂
        have hxy : x ≠ y := fun heq => hne (by rw [heq])
        have hnc : ¬ altConflict opt x y := hBall x hxB y hyB hxy
        unfold altConflict at hnc
        push Not at hnc
        exact hnc.2.1
      · intro c hc r
        obtain ⟨x, hxB, rfl⟩ := mem_image.mp hc
        exact ((hdel_ok x hxB).2 r).1
    · intro r c hc
      obtain ⟨x, hxB, rfl⟩ := mem_image.mp hc
      exact ((hdel_ok x hxB).2 r).2.2
  unfold SCCube.PlacementSys.partSum
  rw [show ((Finset.univ \ delReqWall opt req W σR).powerset.filter S.Allowed) = GoodB from rfl]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA => ?_
  -- Step 3: for fixed `A ∈ GoodA`, match the expanded product with the fiber over `A`.
  have hAorig : OrigAllowed opt req A := (Finset.mem_filter.mp (mem_filter.mp hA).1).2
  have hAreq : ∀ r : Req, ∀ c ∈ A, Disjoint (opt c).marks ((req r).forb (σR r)) :=
    (mem_filter.mp hA).2
  set M := totMarks opt req W A
  have hoptm : ∀ c ∈ A, (opt c).marks ⊆ M := by
    intro c hc x hx
    unfold M totMarks
    exact mem_union_right _ (mem_biUnion.mpr ⟨c, hc, hx⟩)
  have hopt_fac : ∀ c ∈ A,
      (opt c).trueW M =
        ∑ σ ∈ (opt c).internChoices, if Disjoint M ((opt c).forb σ) then (opt c).altW σ else 0 :=
    fun c hc => b22_item_factor_proof (opt c) M (hoptm c hc)
  rw [Finset.prod_congr rfl hopt_fac, Finset.prod_sum]
  have hpi_term : ∀ σA : ∀ c ∈ A, Fin (opt c).nLab → Option (ℕ × Bool),
      (∏ c ∈ A.attach,
        if Disjoint M ((opt c.1).forb (σA c.1 c.2)) then (opt c.1).altW (σA c.1 c.2) else 0) =
      if (∀ c : {c // c ∈ A}, Disjoint M ((opt c.1).forb (σA c.1 c.2))) then
        ∏ c ∈ A.attach, (opt c.1).altW (σA c.1 c.2)
      else 0 := by
    intro σA
    rw [prod_ite_zero]
    by_cases h : ∀ c : {c // c ∈ A}, Disjoint M ((opt c.1).forb (σA c.1 c.2))
    · rw [if_pos (fun c _ => h c), if_pos h]
    · rw [if_neg (fun ha => h fun c => ha c (mem_attach _ c)), if_neg h]
  simp_rw [hpi_term]
  set GoodSig := (A.pi fun c => (opt c).internChoices).filter
    (fun σA => ∀ c : {c // c ∈ A}, Disjoint M ((opt c.1).forb (σA c.1 c.2)))
  rw [← Finset.sum_filter]
  -- Bijection between `GoodSig` and `GoodB.filter (fun B => projB B = A)`.
  refine Finset.sum_bij
    (fun σA hσA =>
      A.attach.image fun c =>
        ⟨⟨c.1, σA c.1 c.2⟩,
          (BaseItem.mem_internChoices (opt c.1) (σA c.1 c.2)).mp
            (mem_pi.mp (mem_filter.mp hσA).1 c.1 c.2)⟩)
    ?_ ?_ ?_ ?_
  · -- maps into fiber
    intro σA hσA
    have hσA_dis : ∀ c (hc : c ∈ A), Disjoint M ((opt c).forb (σA c hc)) := fun c hc =>
      (mem_filter.mp hσA).2 ⟨c, hc⟩
    set B := A.attach.image fun c =>
      (⟨⟨c.1, σA c.1 c.2⟩,
        (BaseItem.mem_internChoices (opt c.1) (σA c.1 c.2)).mp
          (mem_pi.mp (mem_filter.mp hσA).1 c.1 c.2)⟩ : AltItem opt)
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hxB
        obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp hxB
        rw [mem_sdiff]
        refine ⟨mem_univ _, fun hdel => ?_⟩
        have hdisM := (disjoint_totMarks_iff opt req W A ((opt c).forb (σA c hc))).mp (hσA_dis c hc)
        have hbad := (Finset.mem_filter.mp hdel).2
        rcases hbad with hW | ⟨r, horig | hmr | hmo⟩
        · exact hW hdisM.1
        · exact horig (hAorig.2 c hc r)
        · exact hmr (hdisM.2.1 r)
        · exact hmo (hAreq r c hc)
      · intro x hxB y hyB hxy
        obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := mem_image.mp hxB
        obtain ⟨⟨c₂, hc₂⟩, _, rfl⟩ := mem_image.mp hyB
        have hcne : c₁ ≠ c₂ := by
          intro heq
          subst heq
          exact hxy rfl
        have hdis1 := (disjoint_totMarks_iff opt req W A ((opt c₁).forb (σA c₁ hc₁))).mp (hσA_dis c₁ hc₁)
        have hdis2 := (disjoint_totMarks_iff opt req W A ((opt c₂).forb (σA c₂ hc₂))).mp (hσA_dis c₂ hc₂)
        change ¬ altConflict opt _ _
        unfold altConflict
        push Not
        exact ⟨hcne, hAorig.1 c₁ hc₁ c₂ hc₂ hcne, hdis2.2.2 c₁ hc₁, hdis1.2.2 c₂ hc₂⟩
    · ext c
      simp only [projB, B, mem_image, mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨c', hc'⟩, rfl⟩, rfl⟩; exact hc'
      · intro hc; exact ⟨_, ⟨⟨c, hc⟩, rfl⟩, rfl⟩
  · -- injective
    intro σ₁ h₁ σ₂ h₂ heq
    funext c hc
    have hmem : (⟨⟨c, σ₁ c hc⟩, (BaseItem.mem_internChoices (opt c) (σ₁ c hc)).mp
        (mem_pi.mp (mem_filter.mp h₁).1 c hc)⟩ : AltItem opt) ∈
        A.attach.image (fun d => (⟨⟨d.1, σ₂ d.1 d.2⟩,
          (BaseItem.mem_internChoices (opt d.1) (σ₂ d.1 d.2)).mp
            (mem_pi.mp (mem_filter.mp h₂).1 d.1 d.2)⟩ : AltItem opt)) := by
      rw [← heq]
      exact mem_image.mpr ⟨⟨c, hc⟩, mem_attach _ _, rfl⟩
    obtain ⟨⟨c', hc'⟩, _, hpair⟩ := mem_image.mp hmem
    have hpair' : (⟨c', σ₂ c' hc'⟩ : (d : Opt) × (Fin (opt d).nLab → Option (ℕ × Bool))) =
        ⟨c, σ₁ c hc⟩ := congrArg Subtype.val hpair
    have hcc : c' = c := congrArg Sigma.fst hpair'
    subst hcc
    exact (eq_of_heq (Sigma.mk.inj hpair').2).symm
  · -- surjective
    intro B hB
    rw [mem_filter] at hB
    obtain ⟨hBgood, hBproj⟩ := hB
    rw [mem_filter, mem_powerset] at hBgood
    obtain ⟨hBsub, hBall⟩ := hBgood
    have huniq : ∀ x ∈ B, ∀ y ∈ B, x.1.1 = y.1.1 → x = y := by
      intro x hx y hy hfst
      by_contra hne
      exact hBall x hx y hy hne (Or.inl hfst)
    have hex : ∀ c ∈ A, ∃ x ∈ B, x.1.1 = c := by
      intro c hc
      rw [← hBproj] at hc
      exact mem_image.mp hc
    let pick : ∀ c ∈ A, AltItem opt := fun c hc => Classical.choose (hex c hc)
    have hpick_mem : ∀ c hc, pick c hc ∈ B := fun c hc => (Classical.choose_spec (hex c hc)).1
    have hpick_fst : ∀ c hc, (pick c hc).1.1 = c := fun c hc => (Classical.choose_spec (hex c hc)).2
    let σA : ∀ c ∈ A, Fin (opt c).nLab → Option (ℕ × Bool) :=
      fun c hc => cast (by rw [hpick_fst c hc]) (pick c hc).1.2
    have hσA_eq : ∀ c hc,
        (⟨c, σA c hc⟩ : (d : Opt) × (Fin (opt d).nLab → Option (ℕ × Bool))) = (pick c hc).1 := by
      intro c hc
      refine Sigma.ext (hpick_fst c hc).symm ?_
      dsimp [σA]
      exact cast_heq _ _
    have hσA_ok : ∀ c hc, (opt c).InternOK (σA c hc) := fun c hc =>
      Eq.mp (congrArg (fun p : (d : Opt) × (Fin (opt d).nLab → Option (ℕ × Bool)) =>
        (opt p.1).InternOK p.2) (hσA_eq c hc).symm) (pick c hc).2
    have hσA_good : σA ∈ GoodSig := by
      rw [mem_filter]
      refine ⟨mem_pi.mpr fun c hc => (BaseItem.mem_internChoices (opt c) (σA c hc)).mpr (hσA_ok c hc), ?_⟩
      rintro ⟨c, hc⟩
      have hxB : pick c hc ∈ B := hpick_mem c hc
      have hnd_not : pick c hc ∉ delReqWall opt req W σR := (mem_sdiff.mp (hBsub hxB)).2
      have hnd : Disjoint W ((opt (pick c hc).1.1).forb (pick c hc).1.2) ∧
          (∀ r : Req, Disjoint (opt (pick c hc).1.1).origSupp (req r).origSupp ∧
            Disjoint (req r).marks ((opt (pick c hc).1.1).forb (pick c hc).1.2) ∧
            Disjoint (opt (pick c hc).1.1).marks ((req r).forb (σR r))) := by
        have hnp : ¬ (¬ Disjoint W ((opt (pick c hc).1.1).forb (pick c hc).1.2) ∨
            ∃ r : Req,
              ¬ Disjoint (opt (pick c hc).1.1).origSupp (req r).origSupp ∨
              ¬ Disjoint (req r).marks ((opt (pick c hc).1.1).forb (pick c hc).1.2) ∨
              ¬ Disjoint (opt (pick c hc).1.1).marks ((req r).forb (σR r))) := fun hp =>
          hnd_not ((@Finset.mem_filter _ _ _ _ (pick c hc)).mpr ⟨mem_univ _, hp⟩)
        push Not at hnp
        exact hnp
      have hforb_eq : (opt c).forb (σA c hc) = (opt (pick c hc).1.1).forb (pick c hc).1.2 :=
        congrArg (fun p : (d : Opt) × (Fin (opt d).nLab → Option (ℕ × Bool)) => (opt p.1).forb p.2)
          (hσA_eq c hc)
      rw [hforb_eq, disjoint_totMarks_iff]
      refine ⟨hnd.1, fun r => (hnd.2 r).2.1, fun c' hc' => ?_⟩
      have hyB : pick c' hc' ∈ B := hpick_mem c' hc'
      have hcm : (opt c').marks = (opt (pick c' hc').1.1).marks := by rw [hpick_fst c' hc']
      rw [hcm]
      by_cases hxy : pick c' hc' = pick c hc
      · rw [hxy]; exact (pick c hc).2.2
      · have hnc : ¬ altConflict opt (pick c' hc') (pick c hc) := hBall _ hyB _ hxB hxy
        unfold altConflict at hnc
        push Not at hnc
        exact hnc.2.2.1
    refine ⟨σA, hσA_good, ?_⟩
    ext x
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hval : (⟨⟨c, σA c hc⟩, hσA_ok c hc⟩ : AltItem opt) = pick c hc := Subtype.ext (hσA_eq c hc)
      rw [hval]
      exact hpick_mem c hc
    · intro hxB
      have hc : x.1.1 ∈ A := by
        rw [← hBproj]
        exact mem_image.mpr ⟨x, hxB, rfl⟩
      refine ⟨x.1.1, hc, ?_⟩
      have hval : (⟨⟨x.1.1, σA x.1.1 hc⟩, hσA_ok x.1.1 hc⟩ : AltItem opt) = pick x.1.1 hc :=
        Subtype.ext (hσA_eq x.1.1 hc)
      rw [hval]
      exact huniq _ (hpick_mem x.1.1 hc) x hxB (hpick_fst x.1.1 hc)
  · -- weight equality
    intro σA hσA
    rw [Finset.prod_image]
    · rfl
    · intro c₁ _ c₂ _ heq
      have hfst := congrArg (fun x : AltItem opt => x.1.1) heq
      exact Subtype.ext hfst

end CritFPTAS.SCPlace.N
