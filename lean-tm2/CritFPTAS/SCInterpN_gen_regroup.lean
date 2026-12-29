import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[GEN]` (`gen_regroup`): generative regrouping of the augmented law

Proves `CritFPTAS.SCInterp.N.gen_regroup_proof : GenStmt d Qd` (`interpolation.md:11`,
`pivots.md:140–143`), matching the frozen statement `SCInterpNodes.lean:45` verbatim.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

private theorem card_perm_fiber {d : ℕ} (c : Fin d) (S : Finset (Fin d)) (hcS : c ∉ S)
    (hi : S.card < d) :
    ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
        π ⟨S.card, hi⟩ = c ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hi⟩ ↔ s ∈ S)).card =
      S.card.factorial * (d - 1 - S.card).factorial := by
  classical
  set i0 : Fin d := ⟨S.card, hi⟩
  set A : Finset (Fin d) := Finset.Iio i0
  set B : Finset (Fin d) := Finset.Ioi i0
  set T : Finset (Fin d) := (univ.erase c) \ S
  have hAcard : A.card = S.card := Fin.card_Iio i0
  have hBcard : B.card = d - 1 - S.card := by
    have hdis1 : Disjoint A (insert i0 B) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      have h1 : j < i0 := Finset.mem_Iio.1 hj
      rcases mem_insert.1 hj' with rfl | hj'
      · exact lt_irrefl _ h1
      · exact lt_asymm h1 (Finset.mem_Ioi.1 hj')
    have hdis2 : i0 ∉ B := by simp [B]
    have hun : A ∪ insert i0 B = univ := by
      ext j
      simp only [mem_union, mem_insert, mem_univ, iff_true, A, B, Finset.mem_Iio, Finset.mem_Ioi]
      rcases lt_trichotomy j i0 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hcard := Finset.card_union_of_disjoint hdis1
    rw [hun, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hdis2, hAcard] at hcard
    omega
  have hTcard : T.card = d - 1 - S.card := by
    have hsub : S ⊆ univ.erase c := fun x hx => mem_erase.2 ⟨fun h => hcS (h ▸ hx), mem_univ x⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (mem_univ c),
      Finset.card_univ, Fintype.card_fin]
  have eA : (A : Type) ≃ (S : Type) := Fintype.equivOfCardEq (by simp [hAcard])
  have eB : (B : Type) ≃ (T : Type) := Fintype.equivOfCardEq (by simp [hBcard, hTcard])
  set fib := (univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
    π i0 = c ∧ ∀ s : Fin d, π.symm s < i0 ↔ s ∈ S)
  have hmem_fib : ∀ π : Equiv.Perm (Fin d), π ∈ fib ↔
      π i0 = c ∧ (∀ j : Fin d, j < i0 → π j ∈ S) ∧ (∀ j : Fin d, i0 < j → π j ∈ T) := by
    intro π
    simp only [fib, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => (h2 (π j)).1 (by simpa using hj), fun j hj => ?_⟩
      rw [mem_sdiff, mem_erase]
      refine ⟨⟨fun hc => ?_, mem_univ _⟩, fun hS => ?_⟩
      · have := π.injective (hc.trans h1.symm); rw [this] at hj; exact lt_irrefl _ hj
      · exact lt_asymm hj (by simpa using (h2 (π j)).2 hS)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun s => ⟨fun hlt => by simpa using h2 (π.symm s) hlt, fun hs => ?_⟩⟩
      rcases lt_trichotomy (π.symm s) i0 with h | h | h
      · exact h
      · exfalso
        have : s = c := by rw [← π.apply_symm_apply s, h, h1]
        exact hcS (this ▸ hs)
      · exfalso
        have := h3 (π.symm s) h
        simp only [Equiv.apply_symm_apply, T, mem_sdiff] at this
        exact this.2 hs
  let mkPerm : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) → Equiv.Perm (Fin d) :=
    fun ⟨fA, fB⟩ =>
      let toF : Fin d → Fin d := fun j =>
        if h1 : j < i0 then (fA ⟨j, Finset.mem_Iio.2 h1⟩).1
        else if h2 : i0 < j then (fB ⟨j, Finset.mem_Ioi.2 h2⟩).1
        else c
      let invF : Fin d → Fin d := fun s =>
        if h1 : s ∈ S then (fA.symm ⟨s, h1⟩).1
        else if h2 : s ∈ T then (fB.symm ⟨s, h2⟩).1
        else i0
      have hleft : Function.LeftInverse invF toF := fun j => by
        dsimp only [toF, invF]
        by_cases h1 : j < i0
        · rw [dif_pos h1]
          have hm : (fA ⟨j, Finset.mem_Iio.2 h1⟩).1 ∈ S := (fA _).2
          rw [dif_pos hm]; simp
        · rw [dif_neg h1]
          by_cases h2 : i0 < j
          · rw [dif_pos h2]
            have hm : (fB ⟨j, Finset.mem_Ioi.2 h2⟩).1 ∈ T := (fB _).2
            have hns : (fB ⟨j, Finset.mem_Ioi.2 h2⟩).1 ∉ S := (mem_sdiff.1 hm).2
            rw [dif_neg hns, dif_pos hm]; simp
          · rw [dif_neg h2]
            have hncT : c ∉ T := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
            rw [dif_neg hcS, dif_neg hncT]
            exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      have hright : Function.RightInverse invF toF := fun s => by
        dsimp only [toF, invF]
        by_cases h1 : s ∈ S
        · rw [dif_pos h1]
          have hm : (fA.symm ⟨s, h1⟩).1 < i0 := Finset.mem_Iio.1 (fA.symm _).2
          rw [dif_pos hm]; simp
        · rw [dif_neg h1]
          by_cases h2 : s ∈ T
          · rw [dif_pos h2]
            have hm : i0 < (fB.symm ⟨s, h2⟩).1 := Finset.mem_Ioi.1 (fB.symm _).2
            rw [dif_neg (lt_asymm hm), dif_pos hm]; simp
          · rw [dif_neg h2, dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
            by_contra hsc
            exact h2 (mem_sdiff.2 ⟨mem_erase.2 ⟨Ne.symm hsc, mem_univ s⟩, h1⟩)
      ⟨toF, invF, hleft, hright⟩
  let bwd : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) → (fib : Type) :=
    fun p => ⟨mkPerm p, (hmem_fib (mkPerm p)).2 ⟨
      by show (if h1 : i0 < i0 then _ else if h2 : i0 < i0 then _ else c) = c
         rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)],
      fun j hj => by
        show (if h1 : j < i0 then _ else _) ∈ S
        rw [dif_pos hj]; exact (p.1 _).2,
      fun j hj => by
        show (if h1 : j < i0 then _ else if h2 : i0 < j then _ else c) ∈ T
        rw [dif_neg (lt_asymm hj), dif_pos hj]; exact (p.2 _).2⟩⟩
  have hbwd_bij : Function.Bijective bwd := by
    constructor
    · rintro ⟨fA₁, fB₁⟩ ⟨fA₂, fB₂⟩ heq
      have hperm : mkPerm (fA₁, fB₁) = mkPerm (fA₂, fB₂) := congrArg Subtype.val heq
      apply Prod.ext <;> apply Equiv.ext <;> rintro ⟨j, hj⟩ <;> apply Subtype.ext
      · have hval := congrFun (congrArg DFunLike.coe hperm) j
        have hlt : j < i0 := Finset.mem_Iio.1 hj
        change (if h1 : j < i0 then (fA₁ ⟨j, _⟩).1 else _) =
          (if h1 : j < i0 then (fA₂ ⟨j, _⟩).1 else _) at hval
        rwa [dif_pos hlt, dif_pos hlt] at hval
      · have hval := congrFun (congrArg DFunLike.coe hperm) j
        have hgt : i0 < j := Finset.mem_Ioi.1 hj
        change (if h1 : j < i0 then _ else if h2 : i0 < j then (fB₁ ⟨j, _⟩).1 else c) =
          (if h1 : j < i0 then _ else if h2 : i0 < j then (fB₂ ⟨j, _⟩).1 else c) at hval
        rwa [dif_neg (lt_asymm hgt), dif_pos hgt, dif_neg (lt_asymm hgt), dif_pos hgt] at hval
    · rintro ⟨π, hπ⟩
      have h1 := ((hmem_fib π).1 hπ).1
      have h2 := ((hmem_fib π).1 hπ).2.1
      have h3 := ((hmem_fib π).1 hπ).2.2
      let fA : (A : Type) ≃ (S : Type) :=
        { toFun := fun ⟨j, hj⟩ => ⟨π j, h2 j (Finset.mem_Iio.1 hj)⟩
          invFun := fun ⟨s, hs⟩ =>
            ⟨π.symm s, Finset.mem_Iio.2 (((mem_filter.1 hπ).2.2 s).2 hs)⟩
          left_inv := fun ⟨j, _⟩ => by ext; simp
          right_inv := fun ⟨s, _⟩ => by ext; simp }
      let fB : (B : Type) ≃ (T : Type) :=
        { toFun := fun ⟨j, hj⟩ => ⟨π j, h3 j (Finset.mem_Ioi.1 hj)⟩
          invFun := fun ⟨s, hs⟩ => ⟨π.symm s, Finset.mem_Ioi.2 (by
            rcases lt_trichotomy (π.symm s) i0 with h | h | h
            · exfalso; exact (mem_sdiff.1 hs).2 (((mem_filter.1 hπ).2.2 s).1 h)
            · exfalso
              have : s = c := by rw [← π.apply_symm_apply s, h, h1]
              exact (mem_erase.1 (mem_sdiff.1 hs).1).1 this
            · exact h)⟩
          left_inv := fun ⟨j, _⟩ => by ext; simp
          right_inv := fun ⟨s, _⟩ => by ext; simp }
      refine ⟨(fA, fB), Subtype.ext (Equiv.ext fun j => ?_)⟩
      change (if h1 : j < i0 then (fA ⟨j, _⟩).1
        else if h2 : i0 < j then (fB ⟨j, _⟩).1 else c) = π j
      by_cases ha : j < i0
      · rw [dif_pos ha]; rfl
      · rw [dif_neg ha]
        by_cases hb : i0 < j
        · rw [dif_pos hb]; rfl
        · rw [dif_neg hb]
          have : j = i0 := le_antisymm (not_lt.1 hb) (not_lt.1 ha)
          rw [this, h1]
  have eFib : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) ≃ (fib : Type) :=
    Equiv.ofBijective bwd hbwd_bij
  have hc := (Fintype.card_congr eFib).symm
  rw [Fintype.card_coe, Fintype.card_prod] at hc
  have h1 : Fintype.card ((A : Type) ≃ (S : Type)) = S.card.factorial := by
    have e1 : ((A : Type) ≃ (S : Type)) ≃ Equiv.Perm (S : Type) :=
      Equiv.equivCongr eA (Equiv.refl _)
    rw [Fintype.card_congr e1, Fintype.card_perm, Fintype.card_coe]
  have h2 : Fintype.card ((B : Type) ≃ (T : Type)) = (d - 1 - S.card).factorial := by
    have e2 : ((B : Type) ≃ (T : Type)) ≃ Equiv.Perm (T : Type) :=
      Equiv.equivCongr eB (Equiv.refl _)
    rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_coe, hTcard]
  rw [hc, h1, h2]

private theorem sum_fiber_genLaw {d m : ℕ} (Qd : Quadrature d m) (c : Fin d) (l : Fin m)
    (M : Fin d → Bool) :
    ∑ ℓ ∈ (univ : Finset (Letter d)).filter (fun ℓ =>
        ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M),
      mass d 1 * Qd.post (ℓ.2 : ℕ) l = genW Qd c l M := by
  classical
  simp_rw [← AH.genLaw_eq_post Qd _ l]
  by_cases hMc : M c = true
  · have hemp : (univ : Finset (Letter d)).filter (fun ℓ =>
        ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M) = ∅ := by
      ext ⟨π, i⟩
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hc hM
      have := congrFun hM c
      rw [hMc] at this
      have hlt : π.symm c < i := of_decide_eq_true this
      rw [← hc, Equiv.symm_apply_apply] at hlt
      exact lt_irrefl _ hlt
    rw [hemp, Finset.sum_empty]
    unfold genW
    rw [if_pos hMc]
    ring
  · have hMcf : M c = false := Bool.eq_false_iff.2 hMc
    set S : Finset (Fin d) := (univ.erase c).filter (fun s => M s = true)
    have hcS : c ∉ S := fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have hS_lt : S.card < d := by
      have hle : S.card ≤ (univ.erase c).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at hle
      have hpos : 0 < d := Fin.pos c
      omega
    have hS_mem : ∀ s, s ∈ S ↔ M s = true := fun s => by
      simp only [S, mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun hsc => by rw [hsc, hMcf] at h; exact Bool.false_ne_true h, h⟩⟩
    have hfib_eq : (univ : Finset (Letter d)).filter (fun ℓ =>
          ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M) =
        ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
          π ⟨S.card, hS_lt⟩ = c ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hS_lt⟩ ↔ s ∈ S)).image
          (fun π => (π, ⟨S.card, hS_lt⟩)) := by
      ext ⟨π, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hc, hM⟩
        have hbi : (i : ℕ) = S.card := by
          have heq : S = (Finset.Iio i).map π.toEmbedding := by
            ext s
            simp only [hS_mem, mem_map, Finset.mem_Iio, Equiv.toEmbedding_apply]
            constructor
            · intro hMs
              have := congrFun hM s
              rw [hMs] at this
              exact ⟨π.symm s, of_decide_eq_true this, Equiv.apply_symm_apply _ _⟩
            · rintro ⟨j, hj, rfl⟩
              have := congrFun hM (π j)
              rw [Equiv.symm_apply_apply, decide_eq_true hj] at this
              exact this.symm
          rw [heq, Finset.card_map, Fin.card_Iio]
        have hi_eq : i = ⟨S.card, hS_lt⟩ := Fin.ext hbi
        refine ⟨π, ⟨hi_eq ▸ hc, fun s => ?_⟩, rfl, hi_eq.symm⟩
        rw [← hi_eq, hS_mem]
        have := congrFun hM s
        rw [← this, decide_eq_true_eq]
      · rintro ⟨π', ⟨hc, hiff⟩, rfl, rfl⟩
        refine ⟨hc, funext fun s => ?_⟩
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hiff, hS_mem]
    rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    have hconst : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
        π ⟨S.card, hS_lt⟩ = c ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hS_lt⟩ ↔ s ∈ S),
        AH.genLaw Qd (π, ⟨S.card, hS_lt⟩) l =
          Qd.mass l * ((d : ℝ)⁻¹ * (Qd.node l ^ S.card * (1 - Qd.node l) ^ (d - 1 - S.card)) *
            ((S.card.factorial : ℝ) * ((d - 1 - S.card).factorial : ℝ))⁻¹) := fun _ _ => rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_perm_fiber c S hcS hS_lt, nsmul_eq_mul]
    have hprod : ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l) =
        Qd.node l ^ S.card * (1 - Qd.node l) ^ (d - 1 - S.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      have h1 : ((univ.erase c).filter (fun s => ¬ M s = true)).card +
          ((univ.erase c).filter (fun s => M s = true)).card = (univ.erase c).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _s ∈ univ.erase c, 1
        · refine Finset.sum_congr rfl fun s _ => by by_cases h : M s = true <;> simp [h]
        · simp
      rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at h1
      change ((univ.erase c).filter (fun s => ¬ M s = true)).card + S.card = d - 1 at h1
      omega
    unfold genW
    rw [if_neg hMc, mul_one, hprod]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos c).ne'
    have hf1 : (S.card.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((d - 1 - S.card).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[GEN]** (`interpolation.md:11`, `pivots.md:140–143`). -/
theorem gen_regroup_proof {m : ℕ} (Qd : Quadrature d m) : GenStmt d Qd := by
  intro t G
  classical
  have hmass_prod : ∀ (w : Word d t) (ρ : Fin t → Fin m),
      mass d t * postW Qd w ρ = ∏ j : Fin t, (mass d 1 * Qd.post ((w j).2 : ℕ) (ρ j)) := by
    intro w ρ
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold mass postW
    rw [pow_one]
  calc ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * G (chosenSeq w) ρ (markSeq w)
      = ∑ ρ : Fin t → Fin m, ∑ w : Word d t,
          (∏ j : Fin t, (mass d 1 * Qd.post ((w j).2 : ℕ) (ρ j))) *
            G (chosenSeq w) ρ (markSeq w) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_assoc, hmass_prod]
    _ = ∑ ρ : Fin t → Fin m, ∑ c : Fin t → Fin d, ∑ M : Fin t → Fin d → Bool,
          (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpart : ∀ w : Word d t,
            (∏ j : Fin t, (mass d 1 * Qd.post ((w j).2 : ℕ) (ρ j))) *
                G (chosenSeq w) ρ (markSeq w) =
              ∑ c : Fin t → Fin d, ∑ M : Fin t → Fin d → Bool,
                if chosenSeq w = c ∧ markSeq w = M then
                  (∏ j : Fin t, (mass d 1 * Qd.post ((w j).2 : ℕ) (ρ j))) * G c ρ M else 0 := by
          intro w
          rw [Finset.sum_eq_single (chosenSeq w)]
          · rw [Finset.sum_eq_single (markSeq w)]
            · simp
            · intro M _ hM; exact if_neg (fun h => hM h.2.symm)
            · intro h; exact absurd (mem_univ _) h
          · intro c _ hc; exact Finset.sum_eq_zero fun M _ => if_neg (fun h => hc h.1.symm)
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hpart]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        have hpi : (univ : Finset (Word d t)).filter (fun w => chosenSeq w = c ∧ markSeq w = M) =
            Fintype.piFinset (fun j : Fin t => (univ : Finset (Letter d)).filter (fun ℓ =>
              ℓ.1 ℓ.2 = c j ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M j)) := by
          ext w
          simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hc, hM⟩ j
            exact ⟨congrFun hc j, congrFun hM j⟩
          · intro h
            exact ⟨funext fun j => (h j).1, funext fun j => (h j).2⟩
        rw [hpi, ← Finset.prod_univ_sum
          (fun j : Fin t => (univ : Finset (Letter d)).filter (fun ℓ =>
            ℓ.1 ℓ.2 = c j ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M j))
          (fun j ℓ => mass d 1 * Qd.post (ℓ.2 : ℕ) (ρ j))]
        exact Finset.prod_congr rfl fun j _ => sum_fiber_genLaw Qd (c j) (ρ j) (M j)
    _ = ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
          (∏ j, genW Qd (c j) (ρ j) (M j)) * G c ρ M := Finset.sum_comm

end N
end SCInterp
end CritFPTAS
