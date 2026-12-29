import CritFPTAS.SCPlaceDefs
import CritFPTAS.SCPlaceN_b22_flip_involution

/-!
# Node proof `place_nonvac` (`SCPlaceN_place_nonvac`)

Proves `SCPlace.N.place_nonvac` verbatim (P16 non-vacuity witnesses for `(B21)`–`(B23)`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real

private lemma mem_delReqWall_of_wall {Opt Req R : Type*} [Fintype Opt] [DecidableEq Opt]
    [Fintype Req] [CommRing R] (opt : Opt → BaseItem R) (req : Req → BaseItem R) (W : Finset ℕ)
    (σR : ∀ r : Req, Fin (req r).nLab → Option (ℕ × Bool)) (x : AltItem opt)
    (h : ¬ Disjoint W ((opt x.1.1).forb x.1.2)) :
    x ∈ delReqWall opt req W σR :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl h⟩

/-- P16 non-vacuity witnesses for `(B21)`, `(B22)`, and `(B23)` (`placement.md` §§2–4). -/
theorem place_nonvac_proof : NonVacStmt := by
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: non-trivial `(B22)` system with flipping non-isolated alternative,
    -- non-empty wall deletion, and overlapping non-conflicting enlarged supports.
    let U : Finset ℕ := Icc 0 10
    let b0 : BaseItem ℂ :=
      { origSupp := {0}
        origSupp_nonempty := ⟨0, mem_singleton_self 0⟩
        marks := {0}
        marks_subset := Subset.rfl
        nLab := 1
        labPos := fun _ => 0
        labHor := fun _ => 2
        labKf := fun _ _ => 1
        labKinf := fun _ => 0
        baseW := 1 }
    let b1 : BaseItem ℂ :=
      { origSupp := {2}
        origSupp_nonempty := ⟨2, mem_singleton_self 2⟩
        marks := ∅
        marks_subset := empty_subset _
        nLab := 0
        labPos := Fin.elim0
        labHor := Fin.elim0
        labKf := Fin.elim0
        labKinf := Fin.elim0
        baseW := 1 }
    let r0 : BaseItem ℂ :=
      { origSupp := {5}
        origSupp_nonempty := ⟨5, mem_singleton_self 5⟩
        marks := {5}
        marks_subset := Subset.rfl
        nLab := 0
        labPos := Fin.elim0
        labHor := Fin.elim0
        labKf := Fin.elim0
        labKinf := Fin.elim0
        baseW := 1 }
    let opt : Fin 2 → BaseItem ℂ := fun i => match i.1 with | 0 => b0 | _ => b1
    let req : Fin 1 → BaseItem ℂ := fun _ => r0
    let W : Finset ℕ := {1}
    have hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U := by
      intro x
      rcases x with ⟨⟨c, σ⟩, hok⟩
      fin_cases c
      · intro a ha
        change a ∈ b0.enlSupp σ at ha
        simp only [BaseItem.enlSupp, b0, mem_union, mem_singleton,
          mem_biUnion, mem_univ, true_and] at ha
        rcases ha with rfl | ⟨ℓ, hℓ⟩
        · simp [U]
        · have hch : σ ℓ ∈ b22Choices 2 := hok.1 ℓ
          simp only [b22Choices, mem_insert, mem_biUnion, mem_Icc, mem_singleton] at hch
          rcases hch with heq | ⟨h, ⟨h1, h2⟩, heq | heq⟩
          · rw [heq] at hℓ; simp [suppWinAlt] at hℓ
          · rw [heq] at hℓ; simp only [suppWinAlt, mem_Icc] at hℓ; simp only [U, mem_Icc]; omega
          · rw [heq] at hℓ; simp only [suppWinAlt, mem_Icc] at hℓ; simp only [U, mem_Icc]; omega
      · intro a ha
        change a ∈ b1.enlSupp σ at ha
        simp only [BaseItem.enlSupp, b1, mem_union, mem_singleton,
          mem_biUnion, mem_univ, true_and] at ha
        rcases ha with rfl | ⟨ℓ, _⟩
        · simp [U]
        · exact Fin.elim0 ℓ
    have hfg0 : firstGap 0 2 ({0} : Finset ℕ) = 3 := by
      unfold firstGap
      have hne : ¬ ((Icc 1 2).filter fun g => 0 + g ∈ ({0} : Finset ℕ)).Nonempty := by
        rintro ⟨g, hg⟩
        simp only [mem_filter, mem_Icc, mem_singleton] at hg
        omega
      rw [dif_neg hne]
    -- Alternative `x0 = (0, fun _ => some (1, true))`: non-isolated, flipped by `b22Flip`
    let σ0 : Fin (opt 0).nLab → Option (ℕ × Bool) := fun _ => some (1, true)
    have hok0 : (opt 0).InternOK σ0 := by
      refine ⟨fun _ => ?_, ?_⟩
      · change some (1, true) ∈ b22Choices 2
        simp [b22Choices]
      · change Disjoint ({0} : Finset ℕ) (b0.forb σ0)
        simp [b0, σ0, BaseItem.forb, forbWinAlt]
    let x0 : AltItem opt := ⟨⟨0, σ0⟩, hok0⟩
    have hx0_noniso : x0 ∈ Finset.univ \ isoAlt opt := by
      rw [mem_sdiff]
      refine ⟨mem_univ _, ?_⟩
      rw [isoAlt, Finset.mem_filter]
      intro hall
      have h0 := hall.2 (0 : Fin 1)
      change isIsoChoice 0 2 {0} (some (1, true)) at h0
      rw [isIsoChoice, hfg0] at h0
      rcases h0 with h | ⟨h, _⟩
      · simp at h
      · omega
    have hx0_flip : b22Flip opt x0 ≠ x0 :=
      (b22_flip_involution_proof opt).2.2.1 x0 hx0_noniso
    -- Alternative `x2 = (0, fun _ => some (2, false))`: in `delReqWall`, overlaps `y = (1, Fin.elim0)`
    let σ2 : Fin (opt 0).nLab → Option (ℕ × Bool) := fun _ => some (2, false)
    have hok2 : (opt 0).InternOK σ2 := by
      refine ⟨fun _ => ?_, ?_⟩
      · change some (2, false) ∈ b22Choices 2
        unfold b22Choices
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨2, by simp, by simp⟩)
      · change Disjoint ({0} : Finset ℕ) (b0.forb σ2)
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [mem_singleton] at ha
        subst ha
        simp only [b0, BaseItem.forb, mem_biUnion, mem_univ, true_and] at hb
        obtain ⟨ℓ, hℓ⟩ := hb
        simp [σ2, forbWinAlt] at hℓ
    let x2 : AltItem opt := ⟨⟨0, σ2⟩, hok2⟩
    let σy : Fin (opt 1).nLab → Option (ℕ × Bool) := fun ℓ => Fin.elim0 ℓ
    have hoky : (opt 1).InternOK σy := by
      refine ⟨fun ℓ => Fin.elim0 ℓ, ?_⟩
      change Disjoint (∅ : Finset ℕ) (b1.forb σy)
      simp
    let y : AltItem opt := ⟨⟨1, σy⟩, hoky⟩
    let σR : ∀ r : Fin 1, Fin (req r).nLab → Option (ℕ × Bool) := fun _ ℓ => Fin.elim0 ℓ
    have hσR : σR ∈ reqCompatChoices req W := by
      rw [reqCompatChoices, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun r => ?_, fun r => ⟨?_, fun r' => ?_⟩⟩
      · rw [BaseItem.mem_internChoices]
        refine ⟨fun ℓ => Fin.elim0 ℓ, ?_⟩
        simp [req, r0, BaseItem.forb]
      · simp [req, r0, BaseItem.forb]
      · simp [req, r0, BaseItem.forb]
    have hx2_del : x2 ∈ delReqWall opt req W σR := by
      refine mem_delReqWall_of_wall opt req W σR x2 ?_
      rw [Finset.not_disjoint_iff]
      refine ⟨1, by simp [W], ?_⟩
      change 1 ∈ b0.forb σ2
      simp only [b0, BaseItem.forb, mem_biUnion, mem_univ, true_and]
      exact ⟨(0 : Fin 1), by simp [σ2, forbWinAlt]⟩
    refine ⟨U, opt, req, W, hU, ⟨x0, hx0_noniso⟩, ⟨x0, hx0_noniso, hx0_flip⟩,
      ⟨σR, hσR, ⟨x2, hx2_del⟩⟩, ⟨x2, y, ?_, ?_, ?_⟩⟩
    · intro heq
      have h01 : (0 : Fin 2) = 1 := congrArg (fun z : AltItem opt => z.1.1) heq
      exact Fin.zero_ne_one h01
    · change ¬ altConflict opt x2 y
      unfold altConflict
      push Not
      refine ⟨Fin.zero_ne_one, ?_, ?_, ?_⟩
      · change Disjoint ({0} : Finset ℕ) {2}; simp
      · change Disjoint ({0} : Finset ℕ) (b1.forb σy); simp [b1, BaseItem.forb]
      · change Disjoint (∅ : Finset ℕ) (b0.forb σ2); simp
    · refine ⟨⟨2, by simp [U]⟩, mem_inter.mpr ⟨mem_liftU.mpr ?_, mem_liftU.mpr ?_⟩⟩
      · change 2 ∈ b0.enlSupp σ2
        simp only [b0, BaseItem.enlSupp, mem_union, mem_biUnion, mem_univ, true_and]
        right
        exact ⟨(0 : Fin 1), by simp [σ2, suppWinAlt]⟩
      · change 2 ∈ b1.enlSupp σy
        simp [b1, BaseItem.enlSupp]
  · -- Conjunct 2: non-trivial `markerPoly`
    refine ⟨1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · simp [markerPoly, bPt]
    · intro heq
      have h1 := congrArg (MvPolynomial.eval (fun _ : Unit => (1 : ℂ))) heq
      simp [markerPoly, bPt] at h1
  · -- Conjunct 3: non-trivial `(B23)` regime with `m < m₀ + h`
    refine ⟨2, 2, 2, 1, 0, 0, le_rfl, le_rfl, zero_lt_one, le_rfl, le_rfl, by norm_num, by omega⟩

end CritFPTAS.SCPlace.N
