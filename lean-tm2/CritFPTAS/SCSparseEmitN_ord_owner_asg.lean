import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [ORD-OWNER-ASG] `ord_owner_asg` (PROVED)

Proves `OrdOwnerAsgStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:231,257–258`,
`proof/interpolation.md:13`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH SCInterp SCForest SCGreen SCSparse

/-- Bare state at chronological departure `k` along a bare-live word matches `barePath[t - k]` (`proof/sparse.md:231`). -/
private lemma bareAt_spec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w → ∀ k : Fin t,
      ∃ bsk : BareState V,
        AH.bareAt P w k = some bsk ∧ bsk.cur ∈ P.S ∧
        (SCGreen.barePath P w)[t - k.1]? = some bsk.cur
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, -⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : P.bareLiveP t (Fin.tail w) := by
      show (P.bareRun (Fin.tail w)).isSome = true
      rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨hcv0, hvS0⟩ := P.bdc_inv (Fin.tail w) bs0 hb0
      obtain ⟨-, -, hhead0, -, -, -⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], hvS0 hcv0, ?_⟩
      rw [hbp, show t + 1 - (Fin.last t).1 = 1 by simp]
      cases hl : SCGreen.barePath P (Fin.tail w) with
      | nil => simp [hl] at hhead0
      | cons a rest =>
        simp only [hl, List.head?_cons] at hhead0
        simpa using hhead0
    · obtain ⟨bsk, hbak, hcurS, hget⟩ := bareAt_spec P (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], hcurS, ?_⟩
      rw [hbp, show t + 1 - k'.castSucc.1 = (t - k'.1) + 1 by simp; omega, List.getElem?_cons_succ]
      exact hget

/-- On a bare-live word, `pivAt P w k` lies on `barePath P w` with `pivIdx = k` (`proof/sparse.md:231`). -/
private lemma pivAt_mem_and_pivIdx {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    AH.pivAt P w k ∈ (SCGreen.barePath P w).toFinset ∧
    SCForest.pivIdx (SCGreen.barePath P w) (AH.pivAt P w k) = k.1 := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, hlen, -, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  obtain ⟨bsk, hbak, -, hget⟩ := bareAt_spec P w hw k
  have hpiv : AH.pivAt P w k = bsk.cur := by simp [AH.pivAt, hbak]
  rw [hpiv]
  have hlt : t - k.1 < (SCGreen.barePath P w).length := by omega
  have hget' : (SCGreen.barePath P w)[t - k.1] = bsk.cur := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  refine ⟨List.mem_toFinset.2 (hget' ▸ List.getElem_mem hlt), ?_⟩
  unfold SCForest.pivIdx
  have hidx : (SCGreen.barePath P w).idxOf bsk.cur = t - k.1 := by
    rw [← hget']
    exact hlive.2.1.idxOf_getElem (t - k.1) hlt
  rw [hidx, hlen]
  omega

/-- Each ordinary root has a unique addressing departure `k` matching `ordOwnerNat` and side slot `s` (`proof/interpolation.md:13`). -/
private lemma unique_owner_slot_of_ordRoots {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ SCInterp.ordRoots P w) :
    ∃ (k : Fin t) (s : Fin d),
      ordOwnerNat P w i = k.1 ∧
      SCInterp.slotsTo P w k i = {s} ∧
      (∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅) := by
  have hsum : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 :=
    (Finset.mem_filter.1 hi).2.1
  have hne : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card ≠ 0 := by
    by_contra h
    have h0 : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_contra hk
        exact h ⟨k, hk⟩
    omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hsplit : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card =
      (SCInterp.slotsTo P w k₀ i).card +
        ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  have hk0_card : (SCInterp.slotsTo P w k₀ i).card = 1 := by omega
  have hrest_zero : ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card = 0 := by omega
  have hother : ∀ k' : Fin t, k' ≠ k₀ → SCInterp.slotsTo P w k' i = ∅ := by
    intro k' hk'
    have h0 : (SCInterp.slotsTo P w k' i).card = 0 :=
      (Finset.sum_eq_zero_iff.1 hrest_zero) k' (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)
    exact Finset.card_eq_zero.1 h0
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hk0_card
  have hEx : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 := ⟨k₀, hk0_card⟩
  have hchoose : hEx.choose = k₀ := by
    by_contra hne'
    have h0 := hother hEx.choose hne'
    have h1 := hEx.choose_spec
    rw [h0, Finset.card_empty] at h1
    omega
  refine ⟨k₀, s₀, ?_, hs₀, hother⟩
  unfold ordOwnerNat
  rw [dif_pos hEx, hchoose]

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Departure owner `ordOwnerNat`, assignment with `lagD = natDist`, `|dirD|,|dirE| ≤ 1` (`proof/sparse.md:231,257–258`). -/
theorem ord_owner_asg_proof : OrdOwnerAsgStmt d := by
  intro V _ _ P t w hw
  have hOwnLt : ∀ i ∈ SCInterp.ordRoots P w, ordOwnerNat P w i < t := by
    intro i hi
    obtain ⟨k, -, hown, -, -⟩ := unique_owner_slot_of_ordRoots P w hi
    rw [hown]
    exact k.isLt
  refine ⟨hOwnLt, ?_, ?_, ?_⟩
  · intro l
    have hsub : (SCInterp.ordRoots P w).filter (fun i => ordOwnerNat P w i = l.1) ⊆
        (Finset.univ : Finset (Fin d)).biUnion (fun s => (AH.slotAt P w l s).toFinset) := by
      intro i hi
      obtain ⟨hiOrd, hiOwn⟩ := Finset.mem_filter.1 hi
      obtain ⟨k, s, hown, hs, -⟩ := unique_owner_slot_of_ordRoots P w hiOrd
      have hkl : k = l := Fin.ext (by omega)
      subst hkl
      have hsMem : s ∈ SCInterp.slotsTo P w k i := by rw [hs]; exact Finset.mem_singleton_self s
      have hslot : AH.slotAt P w k s = some i := (Finset.mem_filter.1 hsMem).2
      exact Finset.mem_biUnion.2 ⟨s, Finset.mem_univ s, by simp [hslot]⟩
    calc ((SCInterp.ordRoots P w).filter (fun i => ordOwnerNat P w i = l.1)).card
        ≤ ((Finset.univ : Finset (Fin d)).biUnion (fun s => (AH.slotAt P w l s).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s : Fin d, (AH.slotAt P w l s).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin d, 1 := Finset.sum_le_sum fun s _ => by
            cases AH.slotAt P w l s <;> simp
      _ = d := by simp
  · obtain ⟨asg₀, hasg₀⟩ := SCForest.exists_assignment P (SCGreen.barePath P w).toFinset
    let asg : V → V := fun i =>
      if hi : i ∈ SCInterp.ordRoots P w then
        AH.pivAt P w ⟨ordOwnerNat P w i, hOwnLt i hi⟩
      else asg₀ i
    refine ⟨asg, ?_, ?_⟩
    · intro i hiX
      by_cases hi : i ∈ SCInterp.ordRoots P w
      · simp only [asg, dif_pos hi]
        obtain ⟨k, s, hown, hs, -⟩ := unique_owner_slot_of_ordRoots P w hi
        have hk : (⟨ordOwnerNat P w i, hOwnLt i hi⟩ : Fin t) = k := Fin.ext hown
        rw [hk]
        have hsMem : s ∈ SCInterp.slotsTo P w k i := by rw [hs]; exact Finset.mem_singleton_self s
        have hslot : AH.slotAt P w k s = some i := (Finset.mem_filter.1 hsMem).2
        obtain ⟨bsk, hbak, hcurS, -⟩ := bareAt_spec P w hw k
        have hpiv : AH.pivAt P w k = bsk.cur := by simp [AH.pivAt, hbak]
        have hslots : P.slots bsk.cur bsk.pred s = some i := by
          simpa [AH.slotAt, hbak] using hslot
        have hiS : i ∈ P.S := by
          obtain ⟨-, v, -, hvAdj⟩ := (Finset.mem_filter.1 hiX).2
          exact hvAdj.2.2
        refine ⟨(pivAt_mem_and_pivIdx P w hw k).1, ?_⟩
        rw [hpiv]
        exact ⟨(P.slot_adj _ _ _ _ hslots).1, hcurS, hiS⟩
      · simp only [asg, dif_neg hi]
        exact hasg₀ i hiX
    · intro i hi j hj
      simp only [SCSparse.lagD, natDist, asg, dif_pos hi, dif_pos hj]
      rw [(pivAt_mem_and_pivIdx P w hw ⟨ordOwnerNat P w i, hOwnLt i hi⟩).2,
          (pivAt_mem_and_pivIdx P w hw ⟨ordOwnerNat P w j, hOwnLt j hj⟩).2]
  · intro m Qd ρ i hi
    obtain ⟨k, s, -, hs, hother⟩ := unique_owner_slot_of_ordRoots P w hi
    have hD : SCInterp.dirD P Qd w ρ i = SCInterp.dirDs Qd ρ k := by
      unfold SCInterp.dirD
      rw [Finset.sum_eq_single k]
      · rw [hs, Finset.card_singleton, Nat.cast_one, one_mul]
      · intro k' _ hk'
        rw [hother k' hk', Finset.card_empty, Nat.cast_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hE : SCInterp.dirE P Qd w ρ i = SCInterp.dirEs Qd w ρ k s := by
      unfold SCInterp.dirE
      rw [Finset.sum_eq_single k]
      · rw [hs, Finset.sum_singleton]
      · intro k' _ hk'
        rw [hother k' hk', Finset.sum_empty]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hnode := Qd.node_mem (ρ (Fin.rev k))
    have hp0_pos := AH.p0_pos d
    have hp0_half := p0_le_half hd
    constructor
    · rw [hD]
      unfold SCInterp.dirDs
      rw [abs_le]
      constructor <;> linarith
    · rw [hE]
      unfold SCInterp.dirEs AH.markOf
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith

end Degree

end N
end SCSparseEmit
end CritFPTAS
