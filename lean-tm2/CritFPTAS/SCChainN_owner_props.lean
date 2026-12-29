import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `owner_props` (`proof/chain.md:5, 99`), proved sorry-free

Bare-path structure, `ownerAsg` assignment, unique attachment of ordinary roots, fiber `≤ d - 1`,
`lagD`, `|dirD|, |dirE| ≤ 1` and `pathBias` vs `biasCharge`.

Reused (restated because the originals are `private` or live in non-root modules):
`bareAt_spec` (`SCSparseEmitN_ord_owner_asg.lean:21`), `unique_owner_slot_of_ordRoots` (`:75`),
`ord_owner_asg_proof` dir-bounds (`:120`), `biasCharge_eq_sum`, `biasAt_sq_le_one`
(`SCStaticBasic.lean:469, 443`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset SimpleGraph AH

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A successful bare step: the selected slot holds the new current vertex (`ScaleLocal.lean:1153`). -/
private lemma bareStep_some (P : DirectedProblem V d) {bs0 bs : BareState V} {ℓ : Letter d}
    (h : P.bareStep bs0 ℓ = some bs) : P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) = some bs.cur := by
  unfold DirectedProblem.bareStep at h
  cases hs : P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at h; simp at h
  | some u =>
    rw [hs] at h
    dsimp only at h
    split_ifs at h with hc
    cases h
    rfl

/-- State at departure `k`: sits on `barePath[t-k]`, selected slot target on the path, pred data
(adapted from `SCSparseEmitN_ord_owner_asg.lean:21`). -/
private lemma bareAt_spec' (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w → ∀ k : Fin t,
      ∃ bsk : BareState V,
        AH.bareAt P w k = some bsk ∧ bsk.cur ∈ P.S ∧
        (SCGreen.barePath P w)[t - k.1]? = some bsk.cur ∧
        (bsk.pred = none → bsk.cur = P.root) ∧
        (∀ x, bsk.pred = some x → P.G.Adj bsk.cur x ∧ x ∈ SCGreen.barePath P w) ∧
        (∃ x ∈ SCGreen.barePath P w,
          P.slots bsk.cur bsk.pred ((AH.letterAt w k).1 (AH.letterAt w k).2) = some x)
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : P.bareLiveP t (Fin.tail w) := by
      show (P.bareRun (Fin.tail w)).isSome = true
      rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨hcv0, hvS0⟩ := P.bdc_inv (Fin.tail w) bs0 hb0
      obtain ⟨-, -, hhead0, hvis0, hpn0, hpa0⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], hvS0 hcv0, ?_, hpn0, ?_, ?_⟩
      · rw [hbp, show t + 1 - (Fin.last t).1 = 1 by simp]
        cases hl : SCGreen.barePath P (Fin.tail w) with
        | nil => simp [hl] at hhead0
        | cons a rest =>
          simp only [hl, List.head?_cons] at hhead0
          simpa using hhead0
      · intro x hx
        obtain ⟨h1, h2⟩ := hpa0 x hx
        exact ⟨h1, by rw [hbp]; exact List.mem_cons_of_mem _ ((hvis0 x).1 h2)⟩
      · refine ⟨bs.cur, ?_, ?_⟩
        · rw [hbp]; exact List.mem_cons_self
        · rw [AH.letterAt_last]; exact bareStep_some P hstep
    · obtain ⟨bsk, hbak, hcurS, hget, hpn, hpa, x, hx, hxs⟩ := bareAt_spec' P (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], hcurS, ?_, hpn, ?_, ?_⟩
      · rw [hbp, show t + 1 - k'.castSucc.1 = (t - k'.1) + 1 by simp; omega, List.getElem?_cons_succ]
        exact hget
      · intro y hy
        obtain ⟨h1, h2⟩ := hpa y hy
        exact ⟨h1, by rw [hbp]; exact List.mem_cons_of_mem _ h2⟩
      · refine ⟨x, by rw [hbp]; exact List.mem_cons_of_mem _ hx, ?_⟩
        rw [AH.letterAt_castSucc]; exact hxs

/-- On a bare-live word, `pivIdx (barePath) (pivAt k) = k` and `pivAt k = barePath[t-k]`
(adapted from `SCSparseEmitN_ord_owner_asg.lean:53`). -/
private lemma pivAt_path (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (k : Fin t) :
    (SCGreen.barePath P w)[t - k.1]? = some (AH.pivAt P w k) ∧
    SCForest.pivIdx (SCGreen.barePath P w) (AH.pivAt P w k) = k.1 := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, hlen, -, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  obtain ⟨bsk, hbak, -, hget, -⟩ := bareAt_spec' P w hw k
  have hpiv : AH.pivAt P w k = bsk.cur := by simp [AH.pivAt, hbak]
  rw [hpiv]
  refine ⟨hget, ?_⟩
  have hlt : t - k.1 < (SCGreen.barePath P w).length := by omega
  have hget' : (SCGreen.barePath P w)[t - k.1] = bsk.cur := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  unfold SCForest.pivIdx
  have hidx : (SCGreen.barePath P w).idxOf bsk.cur = t - k.1 := by
    rw [← hget']
    exact hlive.2.1.idxOf_getElem (t - k.1) hlt
  rw [hidx, hlen]
  omega

/-- An ordinary root has a unique addressing departure `k`, one side slot `s`, and
`ownerIdxNat`/`ownerAsg` read off `k` (adapted from `SCSparseEmitN_ord_owner_asg.lean:75`). -/
private lemma owner_data (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {i : V}
    (hi : i ∈ SCInterp.ordRoots P w) :
    ∃ (k : Fin t) (s : Fin d),
      SCInterp.slotsTo P w k i = {s} ∧
      (∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅) ∧
      ownerIdxNat P w i = k.1 ∧ ownerAsg P w i = AH.pivAt P w k := by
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
  have hEx : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty :=
    ⟨k₀, by rw [hs₀]; exact Finset.singleton_nonempty _⟩
  have hc : Classical.choose hEx = k₀ := by
    by_contra hne'
    have h1 := Classical.choose_spec hEx
    rw [hother _ hne'] at h1
    exact Finset.not_nonempty_empty h1
  refine ⟨k₀, s₀, hs₀, hother, ?_, ?_⟩
  · unfold ownerIdxNat
    rw [dif_pos hEx, hc]
  · unfold ownerAsg
    rw [dif_pos hEx, hc]

/-- `p₀ ≤ 1/2` (restated from `SCSparseEmitDefs.lean:349`). -/
private lemma p0_le_half' {d : ℕ} (hd : 2 ≤ d) : AH.p0 d ≤ 1 / 2 := by
  unfold AH.p0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- `0 ≤ E_G σ_v ≤ 1` (restated from `SCStaticBasic.lean:427`). -/
private lemma gibbsMarg_mem' (P : DirectedProblem V d) (hd : 2 ≤ d) (v : V) :
    0 ≤ AH.gibbsMarg P v ∧ AH.gibbsMarg P v ≤ 1 := by
  classical
  unfold AH.gibbsMarg AH.hardcoreProb
  have hZ : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hl := (lamc_pos hd).le
  refine ⟨div_nonneg (Finset.sum_nonneg fun I _ => ?_) hZ.le, (div_le_one hZ).2 ?_⟩
  · split_ifs
    · exact pow_nonneg hl _
    · exact le_rfl
  · unfold Z
    refine Finset.sum_le_sum fun I _ => ?_
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hl _

/-- `y(v)² ≤ 1` (restated from `SCStaticBasic.lean:443`). -/
private lemma biasAt_sq_le_one' (P : DirectedProblem V d) (hd : 2 ≤ d) (v : V) :
    AH.biasAt P v ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := gibbsMarg_mem' P hd v
  have hp0 := AH.p0_pos d
  have hp1 := AH.p0_lt_one (by omega : 1 ≤ d)
  unfold AH.biasAt
  have ha : -1 ≤ AH.gibbsMarg P v - AH.p0 d := by linarith
  have hb : AH.gibbsMarg P v - AH.p0 d ≤ 1 := by linarith
  nlinarith

/-- `𝒴 = Σ_k c(v_{k+1})` on live words (restated from `SCStaticBasic.lean:469`). -/
private lemma biasCharge_eq_sum' (P : DirectedProblem V d) : ∀ (t : ℕ) (w : Word d t), P.live w →
    AH.biasCharge P t w = ∑ k : Fin t, AH.vertexCost P (AH.pivAt P w k)
  | 0, w, _ => by simp [AH.biasCharge, cumSum]
  | t + 1, w, hl => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hlt : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by rw [← hw]; exact hl)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    have ih := biasCharge_eq_sum' P t (Fin.tail w) hlt
    rw [Fin.sum_univ_castSucc]
    simp only [AH.pivAt_castSucc]
    rw [← ih]
    have e1 : AH.biasCharge P (t + 1) w = AH.biasCharge P t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => AH.vertexCost P st.cur
          | none => 0) else 0) := rfl
    rw [e1, if_pos (show P.liveP t (Fin.tail w) from hlt), hst]
    congr 1
    have hp : AH.pivAt P w (Fin.last t) = bs.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hbs]
    rw [hp, hcur]

end helpers

section Main

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 2 (`proof/chain.md:5, 99`): bare-path structure, `ownerAsg` assignment, unique attachment, multiplicity, `lagD`, and `pathBias`. -/
theorem owner_props_proof : OwnerPropsStmt d := by
  classical
  intro V _ _ P t w hw l X
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, hlen, hhead, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  have hnd : l.Nodup := hlive.2.1
  have hlen' : l.length = t + 1 := hlen
  have hterm : SCInterp.termV P w = bs.cur := by unfold SCInterp.termV; rw [hbs]
  have hl0 : l[0]? = some bs.cur := by
    have : l.head? = some bs.cur := hhead
    rwa [List.head?_eq_getElem?] at this
  have hltk : ∀ k : Fin t, t - k.1 < l.length := fun k => by have := k.isLt; omega
  have hpl : ∀ k : Fin t, l[t - k.1] = AH.pivAt P w k := fun k => by
    have h := (pivAt_path P w hw k).1
    rw [List.getElem?_eq_getElem (hltk k)] at h
    exact Option.some.inj h
  have hl0' : l[0] = bs.cur := by
    rw [List.getElem?_eq_getElem (by omega)] at hl0
    exact Option.some.inj hl0
  have hpivmem : ∀ k : Fin t, AH.pivAt P w k ∈ l := fun k => hpl k ▸ List.getElem_mem (hltk k)
  have hmem : ∀ v, v ∈ l ↔ v = bs.cur ∨ ∃ k : Fin t, AH.pivAt P w k = v := by
    intro v
    constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inl hl0'
      · refine Or.inr ⟨⟨t - j, by omega⟩, ?_⟩
        rw [← hpl]
        simp only
        congr 1
        omega
    · rintro (rfl | ⟨k, rfl⟩)
      · exact List.mem_of_mem_head? hhead
      · exact hpivmem k
  have htoF : l.toFinset = insert (SCInterp.termV P w) (depSet P w) := by
    ext v
    rw [List.mem_toFinset, hmem, Finset.mem_insert, hterm]
    simp [depSet]
  have hpivinj : Function.Injective (AH.pivAt P w) := by
    intro k k' h
    have : l[t - k.1] = l[t - k'.1] := by rw [hpl, hpl, h]
    have h2 := (hnd.getElem_inj_iff).1 this
    exact Fin.ext (by have := k.isLt; have := k'.isLt; omega)
  have hnotin : SCInterp.termV P w ∉ depSet P w := by
    rw [hterm]
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    have : l[t - k.1] = l[0] := by rw [hpl, hl0', hk]
    have h2 := (hnd.getElem_inj_iff).1 this
    have := k.isLt
    omega
  -- assignment
  have hasg : SCForest.IsAssignment P.GS l.toFinset X (ownerAsg P w) := by
    intro i hiX
    obtain ⟨hiv, hex⟩ := (Finset.mem_filter.1 hiX).2
    obtain ⟨v, hv, hadj⟩ := hex
    unfold ownerAsg
    by_cases h : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty
    · rw [dif_pos h]
      obtain ⟨s, hs⟩ := Classical.choose_spec h
      have hslot : AH.slotAt P w (Classical.choose h) s = some i := (Finset.mem_filter.1 hs).2
      obtain ⟨bsk, hbak, hcurS, -⟩ := bareAt_spec' P w hw (Classical.choose h)
      have hpiv : AH.pivAt P w (Classical.choose h) = bsk.cur := by simp [AH.pivAt, hbak]
      have hslots : P.slots bsk.cur bsk.pred s = some i := by
        simpa [AH.slotAt, hbak] using hslot
      refine ⟨List.mem_toFinset.2 (hpivmem _), ?_⟩
      rw [hpiv]
      exact ⟨(P.slot_adj _ _ _ _ hslots).1, hcurS, hadj.2.2⟩
    · rw [dif_neg h, dif_pos ⟨v, hv, hadj⟩]
      exact Classical.choose_spec (⟨v, hv, hadj⟩ : ∃ v ∈ l.toFinset, P.GS.Adj v i)
  have hside : ∀ ℓ : Letter d, (AH.sideSlots ℓ).card = d - 1 := by
    intro ℓ
    unfold AH.sideSlots
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨hlen, hnd, htoF, hnotin, hasg, ?_, ?_, ?_, ?_, ?_⟩
  · -- unique attachment
    intro i hi
    obtain ⟨k, s, hs, hother, hidx, hasgk⟩ := owner_data P w hi
    have hk : ownerIdxNat P w i < t := hidx ▸ k.isLt
    refine ⟨hk, ?_, ?_, ?_⟩
    · rw [hasgk]; congr 1; exact Fin.ext hidx.symm
    · exact (hasg i (SCInterp.ordRoots_subset P w hi)).2
    · intro v hv
      constructor
      · intro hadj
        have hvl : v ∈ l := List.mem_toFinset.1 hv
        have hiX : i ∈ X := SCInterp.ordRoots_subset P w hi
        obtain ⟨hinot, -⟩ := (Finset.mem_filter.1 hiX).2
        have hinl : i ∉ l := fun h => hinot (List.mem_toFinset.2 h)
        rcases (hmem v).1 hvl with rfl | ⟨k', rfl⟩
        · exact absurd (by rw [hterm]; exact hadj) (Finset.mem_filter.1 hi).2.2
        · obtain ⟨bsk, hbak, hcurS, -, hpn, hpa, x, hx, hxs⟩ := bareAt_spec' P w hw k'
          have hpiv : AH.pivAt P w k' = bsk.cur := by simp [AH.pivAt, hbak]
          rw [hpiv] at hadj
          have hpred : bsk.pred ≠ some i := fun h => hinl (hpa i h).2
          obtain ⟨j, hj⟩ := P.slot_cover bsk.cur bsk.pred i hadj.2.2 hadj.1 hpred
            (fun h => hpn h) (fun y hy => (hpa y hy).1)
          have hjsel : j ≠ (AH.letterAt w k').1 (AH.letterAt w k').2 := by
            intro hjs
            rw [← hjs, hj] at hxs
            exact hinl (Option.some.inj hxs ▸ hx)
          have hjm : j ∈ SCInterp.slotsTo P w k' i := by
            refine Finset.mem_filter.2 ⟨?_, ?_⟩
            · unfold AH.sideSlots; simpa using hjsel
            · simpa [AH.slotAt, hbak] using hj
          have hkk : k' = k := by
            by_contra hne
            rw [hother k' hne] at hjm
            exact absurd hjm (Finset.notMem_empty _)
          rw [hasgk, hkk]
      · rintro rfl
        exact (hasg i (SCInterp.ordRoots_subset P w hi)).2
  · -- fiber bound
    intro k
    by_cases hk : k < t
    · have hsub : (SCInterp.ordRoots P w).filter (fun i => ownerIdxNat P w i = k) ⊆
          (AH.sideSlots (AH.letterAt w ⟨k, hk⟩)).biUnion
            (fun s => (AH.slotAt P w ⟨k, hk⟩ s).toFinset) := by
        intro i hi
        obtain ⟨hiOrd, hiOwn⟩ := Finset.mem_filter.1 hi
        obtain ⟨k₁, s, hs, -, hidx, -⟩ := owner_data P w hiOrd
        have hkl : k₁ = ⟨k, hk⟩ := Fin.ext (show k₁.1 = k by omega)
        subst hkl
        have hsMem : s ∈ SCInterp.slotsTo P w ⟨k, hk⟩ i := by
          rw [hs]; exact Finset.mem_singleton_self s
        obtain ⟨hsS, hslot⟩ := Finset.mem_filter.1 hsMem
        exact Finset.mem_biUnion.2 ⟨s, hsS, by simp [hslot]⟩
      calc ((SCInterp.ordRoots P w).filter (fun i => ownerIdxNat P w i = k)).card
          ≤ ((AH.sideSlots (AH.letterAt w ⟨k, hk⟩)).biUnion
              (fun s => (AH.slotAt P w ⟨k, hk⟩ s).toFinset)).card := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ AH.sideSlots (AH.letterAt w ⟨k, hk⟩), (AH.slotAt P w ⟨k, hk⟩ s).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ AH.sideSlots (AH.letterAt w ⟨k, hk⟩), 1 := Finset.sum_le_sum fun s _ => by
            cases AH.slotAt P w ⟨k, hk⟩ s <;> simp
        _ = d - 1 := by rw [Finset.sum_const, hside]; simp
    · have h0 : ((SCInterp.ordRoots P w).filter (fun i => ownerIdxNat P w i = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hik
        obtain ⟨k₁, -, -, -, hidx, -⟩ := owner_data P w hi
        have := k₁.isLt
        omega
      omega
  · -- lag
    intro i hi j hj
    obtain ⟨ki, -, -, -, hidxi, hasgi⟩ := owner_data P w hi
    obtain ⟨kj, -, -, -, hidxj, hasgj⟩ := owner_data P w hj
    unfold SCSparse.lagD idxDist
    rw [hasgi, hasgj, hidxi, hidxj, (pivAt_path P w hw ki).2, (pivAt_path P w hw kj).2]
  · -- dir bounds
    intro mQ Qd ρ i hi
    obtain ⟨k, s, hs, hother, -, -⟩ := owner_data P w hi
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
    have hp0_half := p0_le_half' hd
    constructor
    · rw [hD]
      unfold SCInterp.dirDs
      rw [abs_le]
      constructor <;> linarith
    · rw [hE]
      unfold SCInterp.dirEs AH.markOf
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · -- path bias
    intro hlv
    have hsum : AH.biasCharge P t w = ∑ a ∈ depSet P w, AH.vertexCost P a := by
      rw [biasCharge_eq_sum' P t w hlv]
      unfold depSet
      rw [Finset.sum_image (fun a _ b _ h => hpivinj h)]
    refine ⟨?_, ?_⟩
    · unfold pathBias
      rw [htoF, Finset.sum_insert hnotin, hsum, add_comm]
    · unfold AH.vertexCost
      calc ∑ x ∈ insert (SCInterp.termV P w) (P.GS.neighborFinset (SCInterp.termV P w)),
            AH.biasAt P x ^ 2
          ≤ ∑ _x ∈ insert (SCInterp.termV P w) (P.GS.neighborFinset (SCInterp.termV P w)),
            (1 : ℝ) := Finset.sum_le_sum fun x _ => biasAt_sq_le_one' P hd x
        _ = ((insert (SCInterp.termV P w) (P.GS.neighborFinset (SCInterp.termV P w))).card : ℝ) := by
            simp
        _ ≤ (d : ℝ) + 2 := by
            have h1 := Finset.card_insert_le (SCInterp.termV P w)
              (P.GS.neighborFinset (SCInterp.termV P w))
            have h2 := P.GS_degree_le (SCInterp.termV P w)
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
            have h3 : (insert (SCInterp.termV P w)
              (P.GS.neighborFinset (SCInterp.termV P w))).card ≤ d + 2 := by omega
            exact_mod_cast h3

end Main

end N
end SCChain
end CritFPTAS
