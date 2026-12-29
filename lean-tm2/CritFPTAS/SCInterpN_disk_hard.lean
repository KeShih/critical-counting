import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[DISK]` (`disk_hard`): endpoint disk before the moment step

Proves `CritFPTAS.SCInterp.N.disk_hard_proof` (`interpolation.md:127–136`, `SCInterpNodes.lean:108`),
matching the frozen statement of `disk_hard` verbatim.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-! ## §1. Canonical word `wOfC` and `(chosenSeq, markSeq)`-invariance -/

section chosenMark

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Canonical word with chosen slots `c` and all marks `false` (`i = 0`). -/
private def wOfC (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) : Word d t :=
  fun j => (Equiv.swap ⟨0, by omega⟩ (c j), ⟨0, by omega⟩)

private theorem chosenSeq_wOfC (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    chosenSeq (wOfC hd c) = c := by
  funext j
  simp [chosenSeq, wOfC]

private theorem wOfC_tail (hd : 2 ≤ d) {t : ℕ} (c : Fin (t + 1) → Fin d) :
    Fin.tail (wOfC hd c) = wOfC hd (Fin.tail c) := by
  funext j
  rfl

/-- Vertices in slots marked `true` by `M`. -/
private def earlierCM (P : DirectedProblem V d) (st : WalkState V) (M : Fin d → Bool) : Finset V :=
  (univ.filter (fun s : Fin d => M s = true)).biUnion
    (fun s => (P.slots st.cur st.pred s).toFinset)

private theorem mem_earlierCM {P : DirectedProblem V d} {st : WalkState V} {M : Fin d → Bool}
    {u : V} :
    u ∈ earlierCM P st M ↔ ∃ s : Fin d, M s = true ∧ P.slots st.cur st.pred s = some u := by
  simp [earlierCM, Option.mem_toFinset, Option.mem_def]

private theorem earlier_eq_earlierCM (P : DirectedProblem V d) (st : WalkState V)
    (ℓ : Letter d) :
    P.earlier st ℓ.1 ℓ.2 = earlierCM P st (fun s => decide (ℓ.1.symm s < ℓ.2)) := by
  ext u
  rw [P.mem_earlier, mem_earlierCM]
  constructor
  · rintro ⟨j, hj, hslot⟩
    refine ⟨ℓ.1 j, ?_, hslot⟩
    simp [hj]
  · rintro ⟨s, hs, hslot⟩
    refine ⟨ℓ.1.symm s, ?_, by simpa using hslot⟩
    simpa using hs

/-- One step of the ordered deletion walk driven by `(chosen, marks)`. -/
private def stepCM (P : DirectedProblem V d) (st : WalkState V) (c : Fin d) (M : Fin d → Bool) :
    Option (WalkState V) :=
  match P.slots st.cur st.pred c with
  | none => none
  | some u =>
    if u ∈ st.R then some ⟨(st.R.erase st.cur) \ earlierCM P st M, u, some st.cur⟩ else none

private theorem step_eq_stepCM (P : DirectedProblem V d) (st : WalkState V) (ℓ : Letter d) :
    P.step st ℓ = stepCM P st (ℓ.1 ℓ.2) (fun s => decide (ℓ.1.symm s < ℓ.2)) := by
  unfold DirectedProblem.step stepCM
  rw [earlier_eq_earlierCM]
  rfl

/-- Run the walk driven by `(chosenSeq, markSeq)`. -/
private def runCM (P : DirectedProblem V d) :
    ∀ {t : ℕ}, (Fin t → Fin d) → (Fin t → Fin d → Bool) → Option (WalkState V)
  | 0, _, _ => some ⟨P.S, P.root, none⟩
  | _ + 1, c, M => (runCM P (Fin.tail c) (Fin.tail M)).bind (fun st => stepCM P st (c 0) (M 0))

private theorem run_eq_runCM (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), P.run w = runCM P (chosenSeq w) (markSeq w)
  | 0, _ => rfl
  | _ + 1, w => by
    simp only [DirectedProblem.run, runCM]
    rw [run_eq_runCM P (Fin.tail w)]
    have hct : chosenSeq (Fin.tail w) = Fin.tail (chosenSeq w) := rfl
    have hmt : markSeq (Fin.tail w) = Fin.tail (markSeq w) := rfl
    rw [hct, hmt]
    congr 1
    funext st
    exact step_eq_stepCM P st (w 0)

private theorem live_iff_runCM (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    P.live w ↔ (runCM P (chosenSeq w) (markSeq w)).isSome = true := by
  unfold DirectedProblem.live
  rw [run_eq_runCM]

private theorem stepCM_eq_some {P : DirectedProblem V d} {st st' : WalkState V} {c : Fin d}
    {M : Fin d → Bool} (h : stepCM P st c M = some st') :
    ∃ u, P.slots st.cur st.pred c = some u ∧ u ∈ st.R ∧
      st' = ⟨(st.R.erase st.cur) \ earlierCM P st M, u, some st.cur⟩ := by
  unfold stepCM at h
  split at h
  · simp at h
  · rename_i u hu
    split_ifs at h with hR
    exact ⟨u, hu, hR, (Option.some.inj h).symm⟩

/-- `runCM` surviving implies the bare run survives with matching current and arrival vertices. -/
private theorem runCM_bare (P : DirectedProblem V d) (hd : 2 ≤ d) :
    ∀ {t : ℕ} (c : Fin t → Fin d) (M : Fin t → Fin d → Bool) (st : WalkState V),
      runCM P c M = some st →
      st.R ⊆ P.S ∧ ∃ bs : BareState V, P.bareRun (wOfC hd c) = some bs ∧
        bs.cur = st.cur ∧ bs.pred = st.pred ∧ ∀ x ∈ bs.visited, x ≠ st.cur → x ∉ st.R
  | 0, c, M, st, h => by
    simp only [runCM, Option.some.injEq] at h
    subst h
    refine ⟨subset_rfl, ⟨{P.root}, P.root, none⟩, rfl, rfl, rfl, ?_⟩
    intro x hx hne
    exact absurd (Finset.mem_singleton.1 hx) hne
  | t + 1, c, M, st, h => by
    simp only [runCM] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hsub0, bs0, hb0, hcur0, hpred0, hvis0⟩ :=
      runCM_bare P hd (Fin.tail c) (Fin.tail M) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := stepCM_eq_some hs
    have hne : st0.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
    have hnv : u ∉ bs0.visited := fun hv => hvis0 u hv (Ne.symm hne) huR
    have hbs : P.bareStep bs0 ((wOfC hd c) 0) =
        some ⟨insert u bs0.visited, u, some bs0.cur⟩ := by
      unfold DirectedProblem.bareStep
      have hc0 : ((wOfC hd c) 0).1 ((wOfC hd c) 0).2 = c 0 := by simp [wOfC]
      rw [hc0, hcur0, hpred0, hu]
      simp [hsub0 huR, hnv]
    refine ⟨?_, ⟨insert u bs0.visited, u, some bs0.cur⟩, ?_, rfl, by simp [hcur0], ?_⟩
    · intro x hx
      exact hsub0 (Finset.mem_erase.1 (Finset.mem_sdiff.1 hx).1).2
    · show (P.bareRun (Fin.tail (wOfC hd c))).bind (fun bs => P.bareStep bs ((wOfC hd c) 0)) = _
      rw [wOfC_tail, hb0]
      exact hbs
    · intro x hx hxu hxR
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hxR
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hxu rfl
      · by_cases hxc : x = st0.cur
        · exact hxR.1.1 hxc
        · exact hvis0 x hx' hxc hxR.1.2

/-- On the canonical mark-free word `wOfC hd c`, bare-liveness implies liveness. -/
private theorem run_wOfC_of_bareRun (P : DirectedProblem V d) (hd : 2 ≤ d) :
    ∀ {t : ℕ} (c : Fin t → Fin d) (bs : BareState V),
      P.bareRun (wOfC hd c) = some bs →
      bs.cur ∈ bs.visited ∧ ∃ st : WalkState V, P.run (wOfC hd c) = some st ∧
        st.cur = bs.cur ∧ st.pred = bs.pred ∧ st.R = P.S \ (bs.visited.erase bs.cur)
  | 0, c, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    exact ⟨Finset.mem_singleton_self _, ⟨P.S, P.root, none⟩, rfl, rfl, rfl, by simp⟩
  | t + 1, c, bs, h => by
    simp only [DirectedProblem.bareRun, wOfC_tail] at h
    obtain ⟨bs0, hb0, hbs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hcv0, st0, hst0, hcur0, hpred0, hR0⟩ := run_wOfC_of_bareRun P hd (Fin.tail c) bs0 hb0
    unfold DirectedProblem.bareStep at hbs
    have hc0 : ((wOfC hd c) 0).1 ((wOfC hd c) 0).2 = c 0 := by simp [wOfC]
    rw [hc0] at hbs
    split at hbs
    · simp at hbs
    · rename_i u hu
      split_ifs at hbs with hcond
      obtain ⟨huS, hunv⟩ := hcond
      have hbs_eq : bs = ⟨insert u bs0.visited, u, some bs0.cur⟩ := (Option.some.inj hbs).symm
      subst hbs_eq
      have huR0 : u ∈ st0.R := by
        rw [hR0, Finset.mem_sdiff]
        exact ⟨huS, fun h => hunv (Finset.mem_erase.1 h).2⟩
      have hearl : P.earlier st0 ((wOfC hd c) 0).1 ((wOfC hd c) 0).2 = ∅ := by
        ext x
        simp only [P.mem_earlier, Finset.notMem_empty, iff_false, not_exists, not_and]
        intro j hj
        exact absurd hj (Nat.not_lt_zero j.val)
      have hstep : P.step st0 ((wOfC hd c) 0) = some ⟨st0.R.erase st0.cur, u, some st0.cur⟩ := by
        unfold DirectedProblem.step
        rw [hc0, hcur0, hpred0, hu]
        dsimp only
        rw [if_pos huR0, hearl, Finset.sdiff_empty]
      refine ⟨Finset.mem_insert_self _ _, ⟨st0.R.erase st0.cur, u, some st0.cur⟩, ?_, rfl,
        by simp [hcur0], ?_⟩
      · show (P.run (Fin.tail (wOfC hd c))).bind (fun st => P.step st ((wOfC hd c) 0)) = _
        rw [wOfC_tail, hst0]
        exact hstep
      · ext x
        rw [hR0, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_sdiff,
          Finset.erase_insert hunv, hcur0]
        simp only [Finset.mem_erase, not_and_or, not_not]
        constructor
        · rintro ⟨hxne, hxS, h1 | h2⟩
          · exact absurd h1 hxne
          · exact ⟨hxS, h2⟩
        · rintro ⟨hxS, hxnv⟩
          exact ⟨fun h => hxnv (h ▸ hcv0), hxS, Or.inr hxnv⟩

/-- `AllLive P.bareLiveP` depends only on `chosenSeq`. -/
private theorem allLive_bareLiveP_congr (P : DirectedProblem V d) :
    ∀ (r t : ℕ) (w w' : Word d t), chosenSeq w = chosenSeq w' →
      (AllLive P.bareLiveP r t w ↔ AllLive P.bareLiveP r t w')
  | 0, _, _, _, _ => Iff.rfl
  | r + 1, t, w, w', h => by
    refine forall_congr' fun ℓ => and_congr ?_ ?_
    · have hext : chosenSeq (ext w ℓ) = chosenSeq (ext w' ℓ) := by
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [chosenSeq, ext]
        · simpa [chosenSeq, ext] using congrFun h j'
      unfold DirectedProblem.bareLiveP
      rw [bareRun_congr P hext]
    · have hext : chosenSeq (ext w ℓ) = chosenSeq (ext w' ℓ) := by
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [chosenSeq, ext]
        · simpa [chosenSeq, ext] using congrFun h j'
      exact allLive_bareLiveP_congr P r (t + 1) (ext w ℓ) (ext w' ℓ) hext

/-- On live words, `dampU` depends only on `chosenSeq` (equals its value at `wOfC`). -/
private theorem dampU_eq_wOfC (P : DirectedProblem V d) (hd : 2 ≤ d) (Dp : V → ℝ)
    (rb bexp : ℕ) :
    ∀ {t : ℕ} (w : Word d t), P.live w →
      P.dampU Dp rb bexp t w = P.dampU Dp rb bexp t (wOfC hd (chosenSeq w))
  | 0, _, _ => rfl
  | t + 1, w, hw => by
    have hrun : (P.run w).isSome = true := hw
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hrun
    simp only [DirectedProblem.run] at hst
    obtain ⟨st0, hst0, -⟩ := Option.bind_eq_some_iff.1 hst
    have hwt : P.live (Fin.tail w) := by
      unfold DirectedProblem.live; rw [hst0]; rfl
    have hih := dampU_eq_wOfC P hd Dp rb bexp (Fin.tail w) hwt
    have hct : chosenSeq (Fin.tail w) = Fin.tail (chosenSeq w) := rfl
    have hstep : P.dampStep Dp rb bexp t (Fin.tail w) (w 0) =
        P.dampStep Dp rb bexp t (Fin.tail (wOfC hd (chosenSeq w)))
          ((wOfC hd (chosenSeq w)) 0) := by
      unfold DirectedProblem.dampStep
      rw [hst0]
      obtain ⟨bs0, hbs0, hcur0, -, -⟩ := P.live_bare (Fin.tail w) st0 hst0
      have hcs_tail : chosenSeq (Fin.tail (wOfC hd (chosenSeq w))) = chosenSeq (Fin.tail w) := by
        rw [wOfC_tail, chosenSeq_wOfC]; rfl
      have hbs0' : P.bareRun (wOfC hd (Fin.tail (chosenSeq w))) = some bs0 := by
        rw [← wOfC_tail, bareRun_congr P hcs_tail, hbs0]
      obtain ⟨-, st0', hst0', hcur0', -, -⟩ :=
        run_wOfC_of_bareRun P hd (Fin.tail (chosenSeq w)) bs0 hbs0'
      rw [wOfC_tail, hst0']
      dsimp only
      rw [hcur0', hcur0]
      have hbc : P.bareClose (rb + 1) (Fin.tail w) ↔
          P.bareClose (rb + 1) (wOfC hd (Fin.tail (chosenSeq w))) := by
        unfold DirectedProblem.bareClose
        exact not_congr (allLive_bareLiveP_congr P (rb + 1) t (Fin.tail w)
          (wOfC hd (Fin.tail (chosenSeq w))) (by rw [chosenSeq_wOfC]; rfl))
      by_cases h1 : P.bareClose (rb + 1) (Fin.tail w)
      · rw [if_pos h1, if_pos (hbc.1 h1)]
      · rw [if_neg h1, if_neg (mt hbc.2 h1)]
    have hih' : Dw (P.dampStep Dp rb bexp) t (Fin.tail w) =
        Dw (P.dampStep Dp rb bexp) t (Fin.tail (wOfC hd (chosenSeq w))) := by
      rw [wOfC_tail, ← hct]
      exact hih
    exact congrArg₂ (· * ·) hih' hstep

private theorem dampU_nonneg (P : DirectedProblem V d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp : ℕ) : ∀ {t : ℕ} (w : Word d t), 0 ≤ P.dampU Dp rb bexp t w
  | 0, _ => zero_le_one
  | t + 1, w => by
    refine mul_nonneg (dampU_nonneg P Dp hDp rb bexp (Fin.tail w)) ?_
    unfold DirectedProblem.dampStep
    cases P.run (Fin.tail w) with
    | none => exact zero_le_one
    | some st =>
      have h1 : 0 ≤ 1 - Dp st.cur / 2 := by linarith [(hDp st.cur).2]
      refine mul_nonneg (pow_nonneg h1 _) ?_
      split_ifs <;> positivity

private theorem Kext_nonneg [Fintype V] (P : DirectedProblem V d) (hd : 2 ≤ d) (Dp : V → ℝ)
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) {t : ℕ} (w : Word d t) :
    0 ≤ Kext P Dp rb bexp w := by
  unfold Kext
  have h1 := dampU_nonneg P Dp hDp rb bexp w
  have h2 : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
  have h3 : 0 ≤ Z P.G (lamc d) (SCClkRows.extV P (SCGreen.barePath P w)) / Z P.G (lamc d) P.S :=
    div_nonneg (Z_pos (G := P.G) (lamc_pos hd).le _).le (Z_pos (G := P.G) (lamc_pos hd).le _).le
  positivity

private theorem Kext_eq_wOfC [Fintype V] (P : DirectedProblem V d) (hd : 2 ≤ d) (Dp : V → ℝ)
    (rb bexp : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    Kext P Dp rb bexp w = Kext P Dp rb bexp (wOfC hd (chosenSeq w)) := by
  unfold Kext
  rw [dampU_eq_wOfC P hd Dp rb bexp w hw,
    barePath_congr P (chosenSeq_wOfC hd (chosenSeq w)).symm]

private theorem nExc_congr [Fintype V] (P : DirectedProblem V d) {t : ℕ} {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') : nExc P w = nExc P w' := by
  unfold nExc
  rw [barePath_congr P h, ordRoots_congr P h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold excSlots
  rw [sideSlots_congr h k, ordRoots_congr P h]
  congr 1
  exact Finset.filter_congr fun s _ => by simp_rw [slotAt_congr P h k s]

private theorem ordSep_congr [Fintype V] (P : DirectedProblem V d) {t : ℕ} {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') : ordSep P w = ordSep P w' := by
  unfold ordSep
  rw [ordRoots_congr P h, barePath_congr P h]

private theorem slotAt_tail (P : DirectedProblem V d) {t : ℕ} (w : Word d (t + 1)) (j : Fin t)
    (s : Fin d) :
    slotAt P (Fin.tail w) (Fin.rev j) s = slotAt P w (Fin.rev j.succ) s := by
  unfold slotAt
  have h : bareAt P (Fin.tail w) (Fin.rev j) = bareAt P w (Fin.rev j.succ) := by
    unfold bareAt
    rw [Fin.rev_rev, Fin.rev_rev, stepHist_succ]
  rw [h]

private theorem slotAt_zero (P : DirectedProblem V d) {t : ℕ} (w : Word d (t + 1)) (s : Fin d) :
    slotAt P w (Fin.rev 0) s =
      match P.bareRun (Fin.tail w) with
      | some bs => P.slots bs.cur bs.pred s
      | none => none := by
  unfold slotAt
  have h : bareAt P w (Fin.rev 0) = P.bareRun (Fin.tail w) := by
    unfold bareAt
    rw [Fin.rev_rev, stepHist_zero]
  rw [h]
  rfl

/-- Changing marks only on slots addressing vertices in a set `E` disjoint from the bare path
preserves survival and agrees on `st.R` outside `E`. -/
private theorem runCM_rel_of_agree_outside (P : DirectedProblem V d) (hd : 2 ≤ d) :
    ∀ {t : ℕ} (c : Fin t → Fin d) (M M' : Fin t → Fin d → Bool) (E : Finset V),
      P.bareLiveP t (wOfC hd c) →
      (∀ v ∈ (SCGreen.barePath P (wOfC hd c)).toFinset, v ∉ E) →
      (∀ (j : Fin t) (s : Fin d) (v : V),
        slotAt P (wOfC hd c) (Fin.rev j) s = some v → v ∉ E → M j s = M' j s) →
      (runCM P c M = none ∧ runCM P c M' = none) ∨
      ∃ st st', runCM P c M = some st ∧ runCM P c M' = some st' ∧
        st.cur = st'.cur ∧ st.pred = st'.pred ∧ ∀ v, v ∉ E → (v ∈ st.R ↔ v ∈ st'.R)
  | 0, _, _, _, _, _, _, _ =>
    Or.inr ⟨⟨P.S, P.root, none⟩, ⟨P.S, P.root, none⟩, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
  | t + 1, c, M, M', E, hb, hdisj, hM => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hb
    have hbs_bind := hbs
    simp only [DirectedProblem.bareRun, wOfC_tail] at hbs_bind
    obtain ⟨bs0, hbs0, hstep_b⟩ := Option.bind_eq_some_iff.1 hbs_bind
    have hb_tail : P.bareLiveP t (wOfC hd (Fin.tail c)) := by
      unfold DirectedProblem.bareLiveP; rw [hbs0]; rfl
    have hbp : SCGreen.barePath P (wOfC hd c) =
        bs.cur :: SCGreen.barePath P (wOfC hd (Fin.tail c)) := by
      simp only [SCGreen.barePath, hbs, wOfC_tail]
    have hdisj_tail : ∀ v ∈ (SCGreen.barePath P (wOfC hd (Fin.tail c))).toFinset, v ∉ E := by
      intro v hv
      apply hdisj v
      rw [hbp]
      simp [hv]
    have hcur_notE : bs.cur ∉ E := by
      apply hdisj bs.cur
      rw [hbp]
      simp
    have hM_tail : ∀ (j : Fin t) (s : Fin d) (v : V),
        slotAt P (wOfC hd (Fin.tail c)) (Fin.rev j) s = some v → v ∉ E →
        Fin.tail M j s = Fin.tail M' j s := by
      intro j s v hslot hvE
      rw [← wOfC_tail, slotAt_tail] at hslot
      exact hM j.succ s v hslot hvE
    rcases runCM_rel_of_agree_outside P hd (Fin.tail c) (Fin.tail M) (Fin.tail M') E
        hb_tail hdisj_tail hM_tail with ⟨h1, h2⟩ | ⟨st0, st0', h1, h2, hcur, hpred, hR⟩
    · left
      simp [runCM, h1, h2]
    · obtain ⟨-, bs0', hbs0', hcur0, hpred0, -⟩ :=
        runCM_bare P hd (Fin.tail c) (Fin.tail M) st0 h1
      have hbs0_eq : bs0' = bs0 := Option.some.inj (hbs0'.symm.trans hbs0)
      subst hbs0_eq
      unfold DirectedProblem.bareStep at hstep_b
      have hc0 : ((wOfC hd c) 0).1 ((wOfC hd c) 0).2 = c 0 := by simp [wOfC]
      rw [hc0] at hstep_b
      split at hstep_b
      · simp at hstep_b
      · rename_i u hu
        split_ifs at hstep_b with hcond
        have hbs_cur : bs.cur = u := by
          have := (Option.some.inj hstep_b).symm
          rw [this]
        have hu_notE : u ∉ E := hbs_cur ▸ hcur_notE
        have hu_slot : P.slots st0.cur st0.pred (c 0) = some u := by
          rw [← hcur0, ← hpred0]; exact hu
        have hu_slot' : P.slots st0'.cur st0'.pred (c 0) = some u := by
          rw [← hcur, ← hpred]; exact hu_slot
        have hu_mem : u ∈ st0.R ↔ u ∈ st0'.R := hR u hu_notE
        by_cases huR : u ∈ st0.R
        · have huR' : u ∈ st0'.R := hu_mem.1 huR
          right
          refine ⟨⟨(st0.R.erase st0.cur) \ earlierCM P st0 (M 0), u, some st0.cur⟩,
            ⟨(st0'.R.erase st0'.cur) \ earlierCM P st0' (M' 0), u, some st0'.cur⟩,
            ?_, ?_, rfl, by simp [hcur], ?_⟩
          · simp [runCM, h1, stepCM, hu_slot, huR]
          · simp [runCM, h2, stepCM, hu_slot', huR']
          · intro v hvE
            simp only [Finset.mem_sdiff, Finset.mem_erase]
            have he : v ∈ earlierCM P st0 (M 0) ↔ v ∈ earlierCM P st0' (M' 0) := by
              simp only [mem_earlierCM, ← hcur, ← hpred]
              refine exists_congr fun s => and_congr_left fun hslot => ?_
              have hslot0 : slotAt P (wOfC hd c) (Fin.rev 0) s = some v := by
                rw [slotAt_zero, wOfC_tail, hbs0]
                dsimp only
                rw [hcur0, hpred0]
                exact hslot
              rw [hM 0 s v hslot0 hvE]
            rw [hR v hvE, hcur, he]
        · have huR' : u ∉ st0'.R := fun h => huR (hu_mem.2 h)
          left
          simp [runCM, h1, h2, stepCM, hu_slot, hu_slot', huR, huR']

end chosenMark

/-! ## §2. Ordinary addressing slots, splitting marks, and `genW` factorization -/

section ordSlots

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Every ordinary root is addressed by a unique `(k, s)` with `s ∈ sideSlots (letterAt w k)`. -/
private theorem exists_unique_slot_of_mem_ordRoots (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    {i : V} (hi : i ∈ ordRoots P w) :
    ∃! p : Fin t × Fin d, p.2 ∈ sideSlots (letterAt w p.1) ∧ slotAt P w p.1 p.2 = some i := by
  have hac : addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
  set S : Finset (Fin t × Fin d) :=
    univ.filter (fun p => p.2 ∈ sideSlots (letterAt w p.1) ∧ slotAt P w p.1 p.2 = some i)
  have hcard : S.card = 1 := by
    calc S.card
        = ∑ p : Fin t × Fin d,
            if p.2 ∈ sideSlots (letterAt w p.1) ∧ slotAt P w p.1 p.2 = some i then 1 else 0 := by
          dsimp only [S]
          rw [Finset.card_filter]
      _ = ∑ k : Fin t, ∑ s : Fin d,
            if s ∈ sideSlots (letterAt w k) ∧ slotAt P w k s = some i then 1 else 0 :=
          Fintype.sum_prod_type _
      _ = ∑ k : Fin t, (slotsTo P w k i).card := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hf : slotsTo P w k i =
              univ.filter (fun s => s ∈ sideSlots (letterAt w k) ∧ slotAt P w k s = some i) := by
            ext s; simp [slotsTo]
          rw [hf, Finset.card_filter]
      _ = 1 := hac
  obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1 hcard
  refine ⟨p0, ?_, ?_⟩
  · have : p0 ∈ S := hp0.symm ▸ Finset.mem_singleton_self p0
    exact (Finset.mem_filter.1 this).2
  · intro p hp
    have : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩
    rw [hp0, Finset.mem_singleton] at this
    exact this

/-- At an ordinary root, `dirD` and `dirE` equal the single addressing slot's `dirDs` and `dirEs`. -/
private theorem dirD_dirE_of_mem_ordRoots (P : DirectedProblem V d) {m t : ℕ} (Qd : Quadrature d m)
    (w : Word d t) (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w) {k : Fin t} {s : Fin d}
    (hs : s ∈ sideSlots (letterAt w k)) (hslot : slotAt P w k s = some i) :
    dirD P Qd w ρ i = dirDs Qd ρ k ∧ dirE P Qd w ρ i = dirEs Qd w ρ k s := by
  obtain ⟨p0, hp0, huniq⟩ := exists_unique_slot_of_mem_ordRoots P w hi
  have hpk : (k, s) = p0 := huniq (k, s) ⟨hs, hslot⟩
  have hslots_eq : slotsTo P w k i = {s} := by
    ext s'
    simp only [slotsTo, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h'
      have := huniq (k, s') h'
      exact (Prod.mk.inj (this.trans hpk.symm)).2
    · rintro rfl
      exact ⟨hs, hslot⟩
  have hslots_ne : ∀ k' : Fin t, k' ≠ k → slotsTo P w k' i = ∅ := by
    intro k' hk'
    ext s'
    simp only [slotsTo, Finset.mem_filter, Finset.notMem_empty, iff_false]
    intro h'
    have := huniq (k', s') h'
    exact hk' (Prod.mk.inj (this.trans hpk.symm)).1
  constructor
  · unfold dirD
    rw [Finset.sum_eq_single k]
    · simp [hslots_eq]
    · intro k' _ hk'
      simp [hslots_ne k' hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · unfold dirE
    rw [Finset.sum_eq_single k]
    · simp [hslots_eq]
    · intro k' _ hk'
      simp [hslots_ne k' hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem slotLab_eq_rootLabC_of_mem_ordRoots (P : DirectedProblem V d) {m t : ℕ}
    (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ) {i : V}
    (hi : i ∈ ordRoots P w) {k : Fin t} {s : Fin d} (hs : s ∈ sideSlots (letterAt w k))
    (hslot : slotAt P w k s = some i) :
    slotLab Qd w ρ x y k s = rootLabC P Qd w ρ x y i := by
  obtain ⟨hD, hE⟩ := dirD_dirE_of_mem_ordRoots P Qd w ρ hi hs hslot
  unfold slotLab rootLabC
  rw [hD, hE]

/-- The side-slot positions `(j, s)` (in `Word` index `j = Fin.rev k`) addressing `ordSep`. -/
private def ordSlotSet (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    Finset (Fin t × Fin d) :=
  univ.filter (fun p : Fin t × Fin d =>
    p.2 ≠ c p.1 ∧ ∃ i ∈ ordSep P (wOfC hd c), slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i)

private theorem mem_ordSlotSet (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    {p : Fin t × Fin d} :
    p ∈ ordSlotSet P hd c ↔
      p.2 ≠ c p.1 ∧ ∃ i ∈ ordSep P (wOfC hd c),
        slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i := by
  simp [ordSlotSet]

/-- Each separated ordinary root has a unique addressing slot in `ordSlotSet`. -/
private theorem exists_unique_ordSlot (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) {i : V} (hi : i ∈ ordSep P (wOfC hd c)) :
    ∃! p : Fin t × Fin d, p ∈ ordSlotSet P hd c ∧
      slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i := by
  obtain ⟨⟨k0, s0⟩, ⟨hs0, hslot0⟩, huniq⟩ :=
    exists_unique_slot_of_mem_ordRoots P (wOfC hd c) (ordSep_subset P _ hi)
  have hside_iff : ∀ (j : Fin t) (s : Fin d),
      s ∈ sideSlots (letterAt (wOfC hd c) (Fin.rev j)) ↔ s ≠ c j := by
    intro j s
    simp [sideSlots, letterAt, wOfC]
  refine ⟨(Fin.rev k0, s0), ?_, ?_⟩
  · refine ⟨(mem_ordSlotSet P hd c).2 ⟨?_, i, hi, by simpa using hslot0⟩, by simpa using hslot0⟩
    exact (hside_iff (Fin.rev k0) s0).1 (by simpa using hs0)
  · rintro ⟨j, s⟩ ⟨hp, hslot⟩
    have hne : s ≠ c j := ((mem_ordSlotSet P hd c).1 hp).1
    have hs' : s ∈ sideSlots (letterAt (wOfC hd c) (Fin.rev j)) := (hside_iff j s).2 hne
    have heq := huniq (Fin.rev j, s) ⟨hs', hslot⟩
    have hk : Fin.rev j = k0 := (Prod.mk.inj heq).1
    have hs : s = s0 := (Prod.mk.inj heq).2
    have hj : j = Fin.rev k0 := by rw [← hk, Fin.rev_rev]
    exact Prod.ext hj hs

/-- Priority node `ρ_{k(i)}` for each `i ∈ ordSep`, zero elsewhere (total for all `t`, including `t = 0`). -/
private def rhoY (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) (i : V) : ℝ :=
  ∑ p ∈ (ordSlotSet P hd c).filter (fun p => slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i),
    Qd.node (ρ p.1)

private theorem rhoY_eq (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordSep P (wOfC hd c))
    {p : Fin t × Fin d} (hp : p ∈ ordSlotSet P hd c)
    (hslot : slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i) :
    rhoY P hd Qd c ρ i = Qd.node (ρ p.1) := by
  obtain ⟨p0, _, huniq⟩ := exists_unique_ordSlot P hd c hi
  have hpp0 : p = p0 := huniq p ⟨hp, hslot⟩
  unfold rhoY
  have hfilt : (ordSlotSet P hd c).filter
      (fun q => slotAt P (wOfC hd c) (Fin.rev q.1) q.2 = some i) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hq; exact (huniq q hq).trans hpp0.symm
    · rintro rfl; exact ⟨hp, hslot⟩
  rw [hfilt, Finset.sum_singleton]

private theorem rhoY_mem_Icc (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordSep P (wOfC hd c)) :
    0 ≤ rhoY P hd Qd c ρ i ∧ rhoY P hd Qd c ρ i ≤ 1 := by
  obtain ⟨p, ⟨hp, hslot⟩, -⟩ := exists_unique_ordSlot P hd c hi
  rw [rhoY_eq P hd Qd c ρ hi hp hslot]
  exact ⟨(Qd.node_mem _).1.le, (Qd.node_mem _).2.le⟩

/-- Replace the marks on `ordSlotSet` by the subset `A ⊆ ordSep`. -/
private def mergeM (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M₀ : Fin t → Fin d → Bool) (A : Finset V) : Fin t → Fin d → Bool :=
  fun j s =>
    if (j, s) ∈ ordSlotSet P hd c then
      decide (∃ i ∈ A, slotAt P (wOfC hd c) (Fin.rev j) s = some i)
    else M₀ j s

/-- Zero out marks on `ordSlotSet`. -/
private def stripM (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M : Fin t → Fin d → Bool) : Fin t → Fin d → Bool :=
  fun j s => if (j, s) ∈ ordSlotSet P hd c then false else M j s

/-- Extract the marked subset of `ordSep` from `M`. -/
private def extractA (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M : Fin t → Fin d → Bool) : Finset V :=
  (ordSep P (wOfC hd c)).filter (fun i =>
    ∃ p ∈ ordSlotSet P hd c, slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i ∧ M p.1 p.2 = true)

private theorem extractA_subset (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M : Fin t → Fin d → Bool) : extractA P hd c M ⊆ ordSep P (wOfC hd c) :=
  Finset.filter_subset _ _

private theorem mem_extractA_iff (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M : Fin t → Fin d → Bool) {i : V} (hi : i ∈ ordSep P (wOfC hd c))
    {p : Fin t × Fin d} (hp : p ∈ ordSlotSet P hd c)
    (hslot : slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i) :
    i ∈ extractA P hd c M ↔ M p.1 p.2 = true := by
  obtain ⟨p0, _, huniq⟩ := exists_unique_ordSlot P hd c hi
  have hpp0 : p = p0 := huniq p ⟨hp, hslot⟩
  unfold extractA
  simp only [Finset.mem_filter, hi, true_and]
  constructor
  · rintro ⟨q, hq, hqslot, hqM⟩
    have : q = p := (huniq q ⟨hq, hqslot⟩).trans hpp0.symm
    exact this ▸ hqM
  · intro hM
    exact ⟨p, hp, hslot, hM⟩

private theorem mergeM_at_ordSlot (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) (M₀ : Fin t → Fin d → Bool) (A : Finset V)
    {p : Fin t × Fin d} (hp : p ∈ ordSlotSet P hd c)
    {i : V} (hslot : slotAt P (wOfC hd c) (Fin.rev p.1) p.2 = some i) :
    mergeM P hd c M₀ A p.1 p.2 = decide (i ∈ A) := by
  unfold mergeM
  rw [if_pos hp]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨i', hi', hslot'⟩
    have : i' = i := Option.some.inj (hslot'.symm.trans hslot)
    exact this ▸ hi'
  · intro hiA
    exact ⟨i, hiA, hslot⟩

private theorem stripM_mergeM (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    {M₀ : Fin t → Fin d → Bool} (hM₀ : ∀ p ∈ ordSlotSet P hd c, M₀ p.1 p.2 = false)
    (A : Finset V) : stripM P hd c (mergeM P hd c M₀ A) = M₀ := by
  funext j s
  unfold stripM mergeM
  split_ifs with h
  · exact (hM₀ (j, s) h).symm
  · rfl

private theorem extractA_mergeM (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d)
    (M₀ : Fin t → Fin d → Bool) {A : Finset V} (hA : A ⊆ ordSep P (wOfC hd c)) :
    extractA P hd c (mergeM P hd c M₀ A) = A := by
  ext i
  by_cases hi : i ∈ ordSep P (wOfC hd c)
  · obtain ⟨p, ⟨hp, hslot⟩, -⟩ := exists_unique_ordSlot P hd c hi
    rw [mem_extractA_iff P hd c _ hi hp hslot, mergeM_at_ordSlot P hd c M₀ A hp hslot]
    simp
  · constructor
    · intro h; exact absurd (extractA_subset P hd c _ h) hi
    · intro h; exact absurd (hA h) hi

private theorem mergeM_stripM_extractA (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) (M : Fin t → Fin d → Bool) :
    mergeM P hd c (stripM P hd c M) (extractA P hd c M) = M := by
  funext j s
  by_cases hp : (j, s) ∈ ordSlotSet P hd c
  · obtain ⟨-, i, hi, hslot⟩ := (mem_ordSlotSet P hd c).1 hp
    rw [mergeM_at_ordSlot P hd c _ (extractA P hd c M) hp hslot]
    rw [Bool.eq_iff_iff]
    simpa using mem_extractA_iff P hd c M hi hp hslot
  · simp [mergeM, stripM, hp]

/-- All side-slot positions `(j, s)` with `s ≠ c j`. -/
private def allSideSlots {t : ℕ} (c : Fin t → Fin d) : Finset (Fin t × Fin d) :=
  univ.filter (fun p : Fin t × Fin d => p.2 ≠ c p.1)

private theorem ordSlotSet_subset_allSideSlots (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) : ordSlotSet P hd c ⊆ allSideSlots c := by
  intro p hp
  exact Finset.mem_filter.2 ⟨Finset.mem_univ p, ((mem_ordSlotSet P hd c).1 hp).1⟩

/-- The weight of all non-`ordSep` slots under `genW`. -/
private def remWeight (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ} (Qd : Quadrature d m)
    (c : Fin t → Fin d) (ρ : Fin t → Fin m) (M₀ : Fin t → Fin d → Bool) : ℝ :=
  (∏ j : Fin t, ((d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M₀ j (c j) then 0 else 1))) *
    ∏ p ∈ allSideSlots c \ ordSlotSet P hd c,
      (if M₀ p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1))

private theorem remWeight_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ}
    (Qd : Quadrature d m) (c : Fin t → Fin d) (ρ : Fin t → Fin m) (M₀ : Fin t → Fin d → Bool) :
    0 ≤ remWeight P hd Qd c ρ M₀ := by
  unfold remWeight
  refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (Finset.prod_nonneg fun p _ => ?_)
  · have h1 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
    have h2 : 0 ≤ Qd.mass (ρ j) := (Qd.mass_pos _).le
    have h3 : 0 ≤ (if M₀ j (c j) then (0 : ℝ) else 1) := by split_ifs <;> norm_num
    positivity
  · split_ifs
    · exact (Qd.node_mem _).1.le
    · linarith [(Qd.node_mem (ρ p.1)).2]

/-- Product of `genW` over departures factors into `remWeight` and `bernW` on `ordSep`. -/
private theorem prod_genW_mergeM (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ}
    (Qd : Quadrature d m) (c : Fin t → Fin d) (ρ : Fin t → Fin m)
    (M₀ : Fin t → Fin d → Bool) {A : Finset V} (hA : A ⊆ ordSep P (wOfC hd c)) :
    (∏ j : Fin t, genW Qd (c j) (ρ j) (mergeM P hd c M₀ A j)) =
      remWeight P hd Qd c ρ M₀ *
        SCScores.bernW (ordSep P (wOfC hd c)) (rhoY P hd Qd c ρ) A := by
  set M := mergeM P hd c M₀ A
  have h1 : (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) =
      (∏ j : Fin t, ((d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M j (c j) then 0 else 1))) *
        ∏ j : Fin t, ∏ s ∈ univ.erase (c j),
          (if M j s then Qd.node (ρ j) else 1 - Qd.node (ρ j)) := by
    unfold genW
    rw [Finset.prod_mul_distrib]
  have h2 : (∏ j : Fin t, ((d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M j (c j) then 0 else 1))) =
      ∏ j : Fin t, ((d : ℝ)⁻¹ * Qd.mass (ρ j) * (if M₀ j (c j) then 0 else 1)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : (j, c j) ∉ ordSlotSet P hd c := fun h => ((mem_ordSlotSet P hd c).1 h).1 rfl
    simp [M, mergeM, hnot]
  have h3 : (∏ j : Fin t, ∏ s ∈ univ.erase (c j),
        (if M j s then Qd.node (ρ j) else 1 - Qd.node (ρ j))) =
      ∏ p ∈ allSideSlots c, (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1)) := by
    have herase : ∀ j : Fin t,
        (∏ s ∈ univ.erase (c j), (if M j s then Qd.node (ρ j) else 1 - Qd.node (ρ j))) =
        ∏ s : Fin d, if s ≠ c j then (if M j s then Qd.node (ρ j) else 1 - Qd.node (ρ j)) else 1 := by
      intro j
      have heq : (univ : Finset (Fin d)).erase (c j) = univ.filter (fun s => s ≠ c j) := by
        ext s; simp
      rw [heq, Finset.prod_filter]
    simp_rw [herase]
    have hprod := Fintype.prod_prod_type
      (fun p : Fin t × Fin d =>
        if p.2 ≠ c p.1 then (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1)) else 1)
    rw [← hprod, allSideSlots, Finset.prod_filter]
  have h4 : (∏ p ∈ allSideSlots c,
        (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1))) =
      (∏ p ∈ allSideSlots c \ ordSlotSet P hd c,
        (if M₀ p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1))) *
      ∏ p ∈ ordSlotSet P hd c,
        (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1)) := by
    rw [← Finset.prod_sdiff (ordSlotSet_subset_allSideSlots P hd c)]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ ordSlotSet P hd c := (Finset.mem_sdiff.1 hp).2
    simp [M, mergeM, hnot]
  have h5 : (∏ p ∈ ordSlotSet P hd c,
        (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1))) =
      SCScores.bernW (ordSep P (wOfC hd c)) (rhoY P hd Qd c ρ) A := by
    have hbij : (∏ p ∈ ordSlotSet P hd c,
          (if M p.1 p.2 then Qd.node (ρ p.1) else 1 - Qd.node (ρ p.1))) =
        ∏ i ∈ ordSep P (wOfC hd c),
          (if i ∈ A then rhoY P hd Qd c ρ i else 1 - rhoY P hd Qd c ρ i) := by
      refine Finset.prod_bij
        (fun p _ => (slotAt P (wOfC hd c) (Fin.rev p.1) p.2).getD P.root) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨-, i, hi, hslot⟩ := (mem_ordSlotSet P hd c).1 hp
        simpa [hslot] using hi
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨-, i₁, hi₁, hslot₁⟩ := (mem_ordSlotSet P hd c).1 hp₁
        obtain ⟨-, i₂, hi₂, hslot₂⟩ := (mem_ordSlotSet P hd c).1 hp₂
        simp only [hslot₁, hslot₂, Option.getD_some] at heq
        subst heq
        obtain ⟨p0, _, huniq⟩ := exists_unique_ordSlot P hd c hi₁
        exact (huniq p₁ ⟨hp₁, hslot₁⟩).trans (huniq p₂ ⟨hp₂, hslot₂⟩).symm
      · intro i hi
        obtain ⟨p, ⟨hp, hslot⟩, -⟩ := exists_unique_ordSlot P hd c hi
        exact ⟨p, hp, by simp [hslot]⟩
      · intro p hp
        obtain ⟨-, i, hi, hslot⟩ := (mem_ordSlotSet P hd c).1 hp
        simp only [hslot, Option.getD_some]
        rw [rhoY_eq P hd Qd c ρ hi hp hslot]
        have hM : M p.1 p.2 = decide (i ∈ A) := mergeM_at_ordSlot P hd c M₀ A hp hslot
        rw [hM]
        by_cases hiA : i ∈ A <;> simp [hiA]
    rw [hbij]
    unfold SCScores.bernW
    rw [← Finset.prod_sdiff hA, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_pos hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_sdiff.1 hi).2]
  rw [h1, h2, h3, h4, h5, remWeight, mul_assoc]

/-- Sum over all mark arrays splits into non-`ordSep` marks and `ordSep` subsets. -/
private theorem sum_marks_eq_split (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) (f : (Fin t → Fin d → Bool) → ℝ) :
    ∑ M : Fin t → Fin d → Bool, f M =
      ∑ M₀ ∈ (univ : Finset (Fin t → Fin d → Bool)).filter
          (fun M₀ => ∀ p ∈ ordSlotSet P hd c, M₀ p.1 p.2 = false),
        ∑ A ∈ (ordSep P (wOfC hd c)).powerset, f (mergeM P hd c M₀ A) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ => mergeM P hd c q.1 q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨M₁, A₁⟩ h₁ ⟨M₂, A₂⟩ h₂ heq
    have hM₁ : ∀ p ∈ ordSlotSet P hd c, M₁ p.1 p.2 = false :=
      (Finset.mem_filter.1 (Finset.mem_product.1 h₁).1).2
    have hA₁ : A₁ ⊆ ordSep P (wOfC hd c) := Finset.mem_powerset.1 (Finset.mem_product.1 h₁).2
    have hM₂ : ∀ p ∈ ordSlotSet P hd c, M₂ p.1 p.2 = false :=
      (Finset.mem_filter.1 (Finset.mem_product.1 h₂).1).2
    have hA₂ : A₂ ⊆ ordSep P (wOfC hd c) := Finset.mem_powerset.1 (Finset.mem_product.1 h₂).2
    ext1
    · have := congrArg (stripM P hd c) heq
      rwa [stripM_mergeM P hd c hM₁ A₁, stripM_mergeM P hd c hM₂ A₂] at this
    · have := congrArg (extractA P hd c) heq
      rwa [extractA_mergeM P hd c M₁ hA₁, extractA_mergeM P hd c M₂ hA₂] at this
  · intro M _
    refine ⟨(stripM P hd c M, extractA P hd c M), ?_, mergeM_stripM_extractA P hd c M⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.mem_univ _, fun p hp => ?_⟩, extractA_subset P hd c M⟩
    simp [stripM, hp]
  · intro _ _; rfl

/-- Liveness of `(c, mergeM M₀ A)` does not depend on `A ⊆ ordSep`. -/
private theorem liveCM_mergeM (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ}
    (c : Fin t → Fin d) (hb : P.bareLiveP t (wOfC hd c))
    (M₀ : Fin t → Fin d → Bool) (A : Finset V) :
    (runCM P c (mergeM P hd c M₀ A)).isSome = (runCM P c M₀).isSome := by
  have hdisj : ∀ v ∈ (SCGreen.barePath P (wOfC hd c)).toFinset, v ∉ ordSep P (wOfC hd c) := by
    intro v hv hsep
    have hvX : v ∈ SCForest.exX P (SCGreen.barePath P (wOfC hd c)) :=
      ordRoots_subset P _ (ordSep_subset P _ hsep)
    exact (Finset.mem_filter.1 hvX).2.1 hv
  have hM : ∀ (j : Fin t) (s : Fin d) (v : V),
      slotAt P (wOfC hd c) (Fin.rev j) s = some v → v ∉ ordSep P (wOfC hd c) →
      mergeM P hd c M₀ A j s = M₀ j s := by
    intro j s v hslot hv
    have hnot : (j, s) ∉ ordSlotSet P hd c := by
      intro hp
      obtain ⟨-, i, hi, hslot'⟩ := (mem_ordSlotSet P hd c).1 hp
      have : v = i := Option.some.inj (hslot.symm.trans hslot')
      exact hv (this ▸ hi)
    simp [mergeM, hnot]
  rcases runCM_rel_of_agree_outside P hd c (mergeM P hd c M₀ A) M₀ (ordSep P (wOfC hd c))
      hb hdisj hM with ⟨h1, h2⟩ | ⟨st, st', h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl

/-- Root labels at `(1, y)` and `(1, 1)` on `ordSep` expressed via `rhoY` and `extractA`. -/
private theorem rootLab_eq_extractA (P : DirectedProblem V d) (hd : 2 ≤ d) {m t : ℕ}
    (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (y : ℂ) {i : V}
    (hi : i ∈ ordSep P (wOfC hd (chosenSeq w))) :
    rootLabC P Qd w ρ 1 y i =
      (rhoY P hd Qd (chosenSeq w) ρ i : ℂ) +
        y * ((SCScores.indL (extractA P hd (chosenSeq w) (markSeq w)) i -
          rhoY P hd Qd (chosenSeq w) ρ i : ℝ) : ℂ) ∧
    rootLabR P Qd w ρ 1 1 i =
      SCScores.indL (extractA P hd (chosenSeq w) (markSeq w)) i := by
  set c := chosenSeq w
  have hc : chosenSeq w = chosenSeq (wOfC hd c) := (chosenSeq_wOfC hd c).symm
  obtain ⟨⟨j, s⟩, ⟨hp, hslot_c⟩, -⟩ := exists_unique_ordSlot P hd c hi
  have hne : s ≠ c j := ((mem_ordSlotSet P hd c).1 hp).1
  have hs : s ∈ sideSlots (letterAt w (Fin.rev j)) := by
    simp only [sideSlots, letterAt, Fin.rev_rev, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne
  have hslot_w : slotAt P w (Fin.rev j) s = some i := by
    rw [slotAt_congr P hc (Fin.rev j) s]
    exact hslot_c
  have hi_ord : i ∈ ordRoots P w := by
    rw [ordRoots_congr P hc]
    exact ordSep_subset P _ hi
  obtain ⟨hD, hE⟩ := dirD_dirE_of_mem_ordRoots P Qd w ρ hi_ord hs hslot_w
  have hrho : rhoY P hd Qd c ρ i = Qd.node (ρ j) := rhoY_eq P hd Qd c ρ hi hp hslot_c
  have hind : SCScores.indL (extractA P hd c (markSeq w)) i = markOf (letterAt w (Fin.rev j)) s := by
    unfold SCScores.indL markOf letterAt
    simp only [Fin.rev_rev, mem_extractA_iff P hd c (markSeq w) hi hp hslot_c, markSeq,
      decide_eq_true_eq]
  have hD' : dirD P Qd w ρ i = rhoY P hd Qd c ρ i - p0 d := by
    rw [hD, dirDs, Fin.rev_rev, hrho]
  have hE' : dirE P Qd w ρ i =
      SCScores.indL (extractA P hd c (markSeq w)) i - rhoY P hd Qd c ρ i := by
    rw [hE, dirEs, Fin.rev_rev, hrho, hind]
  constructor
  · unfold rootLabC
    rw [hD', hE']
    push_cast
    ring
  · unfold rootLabR
    rw [hD', hE']
    ring

end ordSlots

/-! ## §3. Positivity of `labF`, fiber-min charge, and `hardSum` reduction -/

section hardStep

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `labF > 0` on the real cube `[0, 1]^X`. -/
private theorem labF_pos (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) (u : V → ℝ)
    (hu : u ∈ SCScores.cube (SCForest.exX P l)) : 0 < SCScores.labF P l u := by
  unfold SCScores.labF SCClock.hcE
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  have hZw : 0 < SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) :=
    SCClock.Zw_pos (fun _ => hlam) _
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  have hfac_nonneg : ∀ J ∈ indepSets P.GS (SCClkRows.extV P l),
      0 ≤ (∏ _v ∈ J, lamc d) *
        ∏ i ∈ SCForest.exX P l, (1 + u i * Xsp (d := d) J (some i)) := by
    intro J _
    refine mul_nonneg (Finset.prod_nonneg fun _ _ => hlam) (Finset.prod_nonneg fun i hi => ?_)
    obtain ⟨hu0, hu1⟩ := hu i hi
    unfold Xsp spinO spinV
    dsimp only
    split_ifs
    · rw [sub_self, zero_div, zero_sub]
      linarith
    · have hinv : 1 ≤ 1 / qd d := (one_le_div hq0).2 hq1.le
      nlinarith
  have hprod_ge_one : ∀ (T : Finset V) (f : V → ℝ), (∀ i ∈ T, 1 ≤ f i) → 1 ≤ ∏ i ∈ T, f i := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      nlinarith
  have hempty : 1 ≤ (∏ _v ∈ (∅ : Finset V), lamc d) *
      ∏ i ∈ SCForest.exX P l, (1 + u i * Xsp (d := d) ∅ (some i)) := by
    rw [Finset.prod_empty, one_mul]
    refine hprod_ge_one _ _ fun i hi => ?_
    obtain ⟨hu0, _⟩ := hu i hi
    unfold Xsp spinO spinV
    simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
    have hinv : 1 ≤ 1 / qd d := (one_le_div hq0).2 hq1.le
    nlinarith
  have hnum : 1 ≤ ∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
      (∏ _v ∈ J, lamc d) * ∏ i ∈ SCForest.exX P l, (1 + u i * Xsp (d := d) J (some i)) :=
    hempty.trans (Finset.single_le_sum hfac_nonneg (SCClock.empty_mem_indepSets _))
  exact div_pos (by linarith) hZw

/-- The `chosenSeq`-fiber of `c` in `Word d t` is nonempty (`wOfC hd c` lies in it). -/
private def chosenFib {t : ℕ} (c : Fin t → Fin d) : Finset (Word d t) :=
  univ.filter (fun w => chosenSeq w = c)

private theorem chosenFib_nonempty (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    (chosenFib c).Nonempty :=
  ⟨wOfC hd c, Finset.mem_filter.2 ⟨Finset.mem_univ _, chosenSeq_wOfC hd c⟩⟩

/-- Minimum of `Z` over the `chosenSeq`-fiber of `c`. -/
private def fiberMin (hd : 2 ≤ d) {t : ℕ} (Z : Word d t → ℝ) (c : Fin t → Fin d) : ℝ :=
  (chosenFib c).inf' (chosenFib_nonempty hd c) Z

private theorem fiberMin_isCharge (hd : 2 ≤ d) {t n : ℕ} {cZ C₁ : ℝ} (hcZ : 0 < cZ)
    {Z : Word d t → ℝ} (hZ : SCForest.IsCharge d t n cZ C₁ Z) :
    SCForest.IsCharge d t n cZ C₁ (fun w => fiberMin hd Z (chosenSeq w)) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold fiberMin
    exact Finset.le_inf' (chosenFib_nonempty hd (chosenSeq w)) _ fun w' _ => hZ.1 w'
  · refine (Finset.sum_le_sum fun w _ => ?_).trans hZ.2
    have hmem : w ∈ chosenFib (chosenSeq w) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ w, rfl⟩
    have hle : fiberMin hd Z (chosenSeq w) ≤ Z w := by
      unfold fiberMin
      exact Finset.inf'_le Z hmem
    have hmass : 0 ≤ mass d t := by unfold mass; positivity
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hcZ.le)) hmass

private theorem exists_fiber_min (hd : 2 ≤ d) {t : ℕ} (Z : Word d t → ℝ) (c : Fin t → Fin d) :
    ∃ w₀ : Word d t, chosenSeq w₀ = c ∧ Z w₀ = fiberMin hd Z c := by
  obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_mem_eq_inf' (chosenFib_nonempty hd c) Z
  exact ⟨w₀, (Finset.mem_filter.1 hw₀).2, hmin.symm⟩

/-- Pointwise comparison of the `DISK-ID` derivative sum on `ordSep` against `H_hard`. -/
private theorem maDer_sum_le_hard (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ}
    (c : Fin t → Fin d) (hb : P.bareLiveP t (wOfC hd c))
    {Z : Word d t → ℝ} {rr₀ : ℝ → ℝ}
    (Hhard_P : ∀ (w : Word d t) (s : ℕ) (hs : s ≤ t), P.bareLiveP s (SCGreen.wpre w s hs) →
      ∀ u : V → ℝ, SCClkHard.IsHardLabel P (SCClkRows.preP P w s hs) u → ∀ η : ℝ, 0 < η →
        SCClkHard.hardSum P (SCClkRows.preP P w s hs) (rr₀ η) u ≤
          2 * Real.exp (η * (Z w + SCScores.hcZsq P (SCClkRows.preP P w s hs) u)))
    {η r : ℝ} (hη : 0 < η) (hr0 : 0 ≤ r) (hr : r ≤ rr₀ η)
    (A : Finset V) (U : Finset V) :
    let l := SCGreen.barePath P (wOfC hd c)
    let X := SCForest.exX P l
    let Y := ordSep P (wOfC hd c)
    let u := pinGlue Y (SCScores.indL A) U
    ∑ D ∈ Y.powerset, r ^ D.card * SCScores.maDer X (SCScores.labCoef P l) D u ^ 2 ≤
      SCScores.labF P l u ^ 2 *
        (2 * Real.exp (η * (fiberMin hd Z c + SCScores.hcZsq P l u))) := by
  dsimp only
  set l := SCGreen.barePath P (wOfC hd c)
  set X := SCForest.exX P l
  set Y := ordSep P (wOfC hd c)
  set u := pinGlue Y (SCScores.indL A) U
  have hu_cube : u ∈ SCScores.cube X := by
    refine pinGlue_mem_cube X Y (SCScores.indL A) U fun i _ => ?_
    unfold SCScores.indL
    split_ifs <;> norm_num
  have hFpos : 0 < SCScores.labF P l u := labF_pos hd P l u hu_cube
  have hFne : SCScores.maEval X (SCScores.labCoef P l) u ≠ 0 := by
    rw [← SCScores.labF_eq_maEval]; exact hFpos.ne'
  have hrewrite : ∑ D ∈ Y.powerset, r ^ D.card * SCScores.maDer X (SCScores.labCoef P l) D u ^ 2 =
      SCScores.labF P l u ^ 2 *
        ∑ D ∈ Y.powerset, r ^ D.card * SCScores.hcT P l D u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hder : SCScores.maDer X (SCScores.labCoef P l) D u =
        SCScores.labF P l u * SCScores.hcT P l D u := by
      unfold SCScores.hcT SCScores.maT
      rw [SCScores.labF_eq_maEval, mul_div_cancel₀ _ hFne]
    rw [hder]
    ring
  rw [hrewrite]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hYsep : Y ⊆ SCClkHard.sepRoots P l := Finset.inter_subset_right
  have hmono : ∑ D ∈ Y.powerset, r ^ D.card * SCScores.hcT P l D u ^ 2 ≤
      SCClkHard.hardSum P l (rr₀ η) u := by
    unfold SCClkHard.hardSum
    calc ∑ D ∈ Y.powerset, r ^ D.card * SCScores.hcT P l D u ^ 2
        ≤ ∑ D ∈ (SCClkHard.sepRoots P l).powerset, r ^ D.card * SCScores.hcT P l D u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 hYsep)
            (fun D _ _ => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))
      _ ≤ ∑ D ∈ (SCClkHard.sepRoots P l).powerset, rr₀ η ^ D.card * SCScores.hcT P l D u ^ 2 :=
          Finset.sum_le_sum fun D _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr D.card) (sq_nonneg _)
  obtain ⟨w₀, hw₀c, hw₀Z⟩ := exists_fiber_min hd Z c
  have hcw : chosenSeq w₀ = chosenSeq (wOfC hd c) := hw₀c.trans (chosenSeq_wOfC hd c).symm
  have hb₀ : P.bareLiveP t (SCGreen.wpre w₀ t le_rfl) := by
    rw [wpre_self]
    unfold DirectedProblem.bareLiveP
    rw [bareRun_congr P hcw]
    exact hb
  have hpre : SCClkRows.preP P w₀ t le_rfl = l := by
    unfold SCClkRows.preP
    rw [wpre_self, barePath_congr P hcw]
  have hhard_u : SCClkHard.IsHardLabel P (SCClkRows.preP P w₀ t le_rfl) u := by
    refine isHardLabel_pinGlue P _ Y (SCScores.indL A) U fun i _ => ?_
    unfold SCScores.indL
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hH := Hhard_P w₀ t le_rfl hb₀ u hhard_u η hη
  rw [hpre, hw₀Z] at hH
  exact hmono.trans hH

end hardStep

/-! ## §4. Main theorem `[DISK]` (`disk_hard_proof`) -/

section node

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[DISK]** (`SCInterpNodes.lean:108`, `interpolation.md:127–136`). -/
theorem disk_hard_proof {m : ℕ} (Qd : Quadrature d m) (H_hard : SCClkHard.HardStmt d)
    (H_exc : ExcStmt d) (H_gen : GenStmt d Qd) (H_did : DiskIdStmt) : DiskStmt d Qd := by
  classical
  obtain ⟨cZ, C₁, rr₀, hcZ, hrr₀, Hhard⟩ := H_hard
  obtain ⟨CE₀, hCE₀, Hexc⟩ := H_exc
  refine ⟨cZ, C₁, 2 * CE₀ + 1, fun η => min (rr₀ η) 1, hcZ,
    fun η hη => lt_min (hrr₀ η hη) one_pos, ?_⟩
  intro V _ _ P n hn t
  obtain ⟨Z, hZ, Hhard_P⟩ := Hhard V P n hn t
  refine ⟨fun w => fiberMin hd Z (chosenSeq w), fiberMin_isCharge hd hcZ hZ, ?_⟩
  intro Dp rb bexp hDp η hη y hy
  set r : ℝ := min (rr₀ η) 1
  have hr_pos : 0 < r := lt_min (hrr₀ η hη) one_pos
  have hr_le_rr₀ : r ≤ rr₀ η := min_le_left _ _
  have hr_le_one : r ≤ 1 := min_le_right _ _
  have hy_norm : ‖y‖ ≤ 3 := by
    have hsq : ‖y‖ ^ 2 ≤ 2 := hy.trans (by linarith)
    nlinarith [norm_nonneg y]
  -- Step 1: Pointwise `H_exc` + Cauchy-Schwarz over `U ∈ (X \ ordSep).powerset`.
  have hstep1 :
      augLiveAt P Qd t (fun w ρ => ‖Hlab P Dp rb bexp w (slotLab Qd w ρ 1 y)‖ ^ 2) ≤
      augLiveAt P Qd t (fun w ρ =>
        Real.exp ((2 * CE₀ + 1) *
            (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
          Kext P Dp rb bexp w ^ 2 *
          ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
            ‖labFC P (SCGreen.barePath P w) (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2) := by
    unfold augLiveAt
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · have hmass : 0 ≤ mass d t := by unfold mass; positivity
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => ?_) hmass
      refine mul_le_mul_of_nonneg_left ?_ (postW_nonneg Qd w ρ)
      have hlab_bd : ∀ k s, ‖slotLab Qd w ρ 1 y k s‖ ≤ 4 := by
        intro k s
        have heq : slotLab Qd w ρ 1 y k s =
            (Qd.node (ρ (Fin.rev k)) : ℂ) +
              y * ((markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ) := by
          unfold slotLab dirDs dirEs
          push_cast
          ring
        rw [heq]
        have hnode := Qd.node_mem (ρ (Fin.rev k))
        have h1 : ‖(Qd.node (ρ (Fin.rev k)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnode.1]
          exact hnode.2.le
        have hmark : 0 ≤ markOf (letterAt w k) s ∧ markOf (letterAt w k) s ≤ 1 := by
          unfold markOf; split_ifs <;> norm_num
        have hdiff : ‖((markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        calc ‖(Qd.node (ρ (Fin.rev k)) : ℂ) +
              y * ((markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ)‖
            ≤ ‖(Qd.node (ρ (Fin.rev k)) : ℂ)‖ +
              ‖y‖ * ‖((markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)) : ℝ) : ℂ)‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_mul]
          _ ≤ 1 + 3 * 1 := by nlinarith [norm_nonneg y]
          _ = 4 := by norm_num
      have hmatch : ∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ ordSep P w,
          slotAt P w k s = some i → slotLab Qd w ρ 1 y k s = rootLabC P Qd w ρ 1 y i :=
        fun k s hs i hi hslot =>
          slotLab_eq_rootLabC_of_mem_ordRoots P Qd w ρ 1 y (ordSep_subset P w hi) hs hslot
      have hexc_w := (Hexc V P Dp rb bexp hDp t w hw (ordSep P w) (ordSep_subset P w)).1
        (slotLab Qd w ρ 1 y) (rootLabC P Qd w ρ 1 y) hlab_bd hmatch
      set E : ℝ := 1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ)
      set S_U : Finset (Finset V) :=
        (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset
      have hsq1 : ‖Hlab P Dp rb bexp w (slotLab Qd w ρ 1 y)‖ ^ 2 ≤
          (Real.exp (CE₀ * E) * Kext P Dp rb bexp w *
            ∑ U ∈ S_U,
              ‖labFC P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hexc_w 2
      have hcs : (∑ U ∈ S_U,
            ‖labFC P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖) ^ 2 ≤
          (S_U.card : ℝ) * ∑ U ∈ S_U,
            ‖labFC P (SCGreen.barePath P w)
              (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard_le : (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card ≤
          nExc P w + (ordRoots P w \ ordSep P w).card := by
        have hsub : SCForest.exX P (SCGreen.barePath P w) \ ordSep P w ⊆
            (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w) ∪
              (ordRoots P w \ ordSep P w) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases ho : x ∈ ordRoots P w
          · exact Or.inr ⟨ho, hx.2⟩
          · exact Or.inl ⟨hx.1, ho⟩
        have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hc2 : (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card ≤ nExc P w := by
          unfold nExc; omega
        omega
      have hpow_le : (S_U.card : ℝ) ≤ Real.exp E := by
        have hScard : (S_U.card : ℝ) = (2 : ℝ) ^ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card := by
          simp only [S_U, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        rw [hScard]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card
            ≤ Real.exp 1 ^ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card :=
              pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp ((SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card : ℝ) := by
              rw [← Real.exp_nat_mul, mul_one]
          _ ≤ Real.exp E := by
              apply Real.exp_le_exp.2
              have : ((SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).card : ℝ) ≤
                  (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ) := by exact_mod_cast hcard_le
              linarith
      have hexp_mul : Real.exp (CE₀ * E) ^ 2 * Real.exp E = Real.exp ((2 * CE₀ + 1) * E) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hKsq : 0 ≤ Real.exp (CE₀ * E) ^ 2 * Kext P Dp rb bexp w ^ 2 := by positivity
      have hsum_nn : 0 ≤ ∑ U ∈ S_U,
          ‖labFC P (SCGreen.barePath P w)
            (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖Hlab P Dp rb bexp w (slotLab Qd w ρ 1 y)‖ ^ 2
          ≤ Real.exp (CE₀ * E) ^ 2 * Kext P Dp rb bexp w ^ 2 *
              (∑ U ∈ S_U, ‖labFC P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖) ^ 2 := by
            convert hsq1 using 1; ring
        _ ≤ Real.exp (CE₀ * E) ^ 2 * Kext P Dp rb bexp w ^ 2 *
              ((S_U.card : ℝ) * ∑ U ∈ S_U, ‖labFC P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hKsq
        _ ≤ Real.exp (CE₀ * E) ^ 2 * Kext P Dp rb bexp w ^ 2 *
              (Real.exp E * ∑ U ∈ S_U, ‖labFC P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hsum_nn) hKsq
        _ = Real.exp ((2 * CE₀ + 1) * E) * Kext P Dp rb bexp w ^ 2 *
              ∑ U ∈ S_U, ‖labFC P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2 := by
            rw [← hexp_mul]; ring
    · exact le_rfl
  -- Step 2: Express both intermediate LHS and target RHS as functions of `(chosenSeq w, ρ, markSeq w)`.
  let fL : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun c ρ M =>
    if (runCM P c M).isSome = true then
      Real.exp ((2 * CE₀ + 1) *
          (1 + (nExc P (wOfC hd c) : ℝ) +
            ((ordRoots P (wOfC hd c) \ ordSep P (wOfC hd c)).card : ℝ))) *
        Kext P Dp rb bexp (wOfC hd c) ^ 2 *
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P (wOfC hd c)) \ ordSep P (wOfC hd c)).powerset,
          ‖labFC P (SCGreen.barePath P (wOfC hd c))
            (pinGlue (ordSep P (wOfC hd c))
              (fun i => (rhoY P hd Qd c ρ i : ℂ) +
                y * ((SCScores.indL (extractA P hd c M) i - rhoY P hd Qd c ρ i : ℝ) : ℂ))
              U)‖ ^ 2
    else 0
  let fR : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun c ρ M =>
    if (runCM P c M).isSome = true then
      Real.exp ((2 * CE₀ + 1) *
          (1 + (nExc P (wOfC hd c) : ℝ) +
            ((ordRoots P (wOfC hd c) \ ordSep P (wOfC hd c)).card : ℝ))) *
        Kext P Dp rb bexp (wOfC hd c) ^ 2 *
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P (wOfC hd c)) \ ordSep P (wOfC hd c)).powerset,
          SCScores.labF P (SCGreen.barePath P (wOfC hd c))
              (pinGlue (ordSep P (wOfC hd c)) (SCScores.indL (extractA P hd c M)) U) ^ 2 *
            (2 * Real.exp (η * (fiberMin hd Z c +
              SCScores.hcZsq P (SCGreen.barePath P (wOfC hd c))
                (pinGlue (ordSep P (wOfC hd c)) (SCScores.indL (extractA P hd c M)) U))))
    else 0
  have hL_eq :
      augLiveAt P Qd t (fun w ρ =>
        Real.exp ((2 * CE₀ + 1) *
            (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
          Kext P Dp rb bexp w ^ 2 *
          ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
            ‖labFC P (SCGreen.barePath P w) (pinGlue (ordSep P w) (rootLabC P Qd w ρ 1 y) U)‖ ^ 2) =
      ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * fL (chosenSeq w) ρ (markSeq w) := by
    unfold augLiveAt
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlive := live_iff_runCM P w
    by_cases hw : P.live w
    · rw [if_pos hw]
      refine congrArg (fun x : ℝ => mass d t * x) ?_
      refine Finset.sum_congr rfl fun ρ _ => ?_
      refine congrArg (fun x : ℝ => postW Qd w ρ * x) ?_
      dsimp only [fL]
      rw [if_pos (hlive.1 hw)]
      have hc : chosenSeq w = chosenSeq (wOfC hd (chosenSeq w)) :=
        (chosenSeq_wOfC hd (chosenSeq w)).symm
      rw [nExc_congr P hc, ordRoots_congr P hc, ordSep_congr P hc, barePath_congr P hc,
        Kext_eq_wOfC P hd Dp rb bexp w hw]
      refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
      refine Finset.sum_congr rfl fun U _ => ?_
      have hpin : pinGlue (ordSep P (wOfC hd (chosenSeq w))) (rootLabC P Qd w ρ 1 y) U =
          pinGlue (ordSep P (wOfC hd (chosenSeq w)))
            (fun i => (rhoY P hd Qd (chosenSeq w) ρ i : ℂ) +
              y * ((SCScores.indL (extractA P hd (chosenSeq w) (markSeq w)) i -
                rhoY P hd Qd (chosenSeq w) ρ i : ℝ) : ℂ)) U := by
        funext i
        unfold pinGlue
        split_ifs with hi
        · exact (rootLab_eq_extractA P hd Qd w ρ y hi).1
        · rfl
        · rfl
      rw [hpin]
    · rw [if_neg hw]
      have hnot : ¬ (runCM P (chosenSeq w) (markSeq w)).isSome = true := fun h => hw (hlive.2 h)
      simp [fL, hnot]
  have hR_eq :
      augLiveAt P Qd t (fun w ρ =>
        Real.exp ((2 * CE₀ + 1) *
            (1 + (nExc P w : ℝ) + ((ordRoots P w \ ordSep P w).card : ℝ))) *
          ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ ordSep P w).powerset,
            (Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w)
                (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U)) ^ 2 *
              (2 * Real.exp (η * (fiberMin hd Z (chosenSeq w) +
                SCScores.hcZsq P (SCGreen.barePath P w)
                  (pinGlue (ordSep P w) (rootLabR P Qd w ρ 1 1) U))))) =
      ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * fR (chosenSeq w) ρ (markSeq w) := by
    unfold augLiveAt
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlive := live_iff_runCM P w
    by_cases hw : P.live w
    · rw [if_pos hw]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      congr 1
      dsimp only [fR]
      rw [if_pos (hlive.1 hw)]
      have hc : chosenSeq w = chosenSeq (wOfC hd (chosenSeq w)) :=
        (chosenSeq_wOfC hd (chosenSeq w)).symm
      rw [nExc_congr P hc, ordRoots_congr P hc, ordSep_congr P hc, barePath_congr P hc,
        Kext_eq_wOfC P hd Dp rb bexp w hw, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hpin : pinGlue (ordSep P (wOfC hd (chosenSeq w))) (rootLabR P Qd w ρ 1 1) U =
          pinGlue (ordSep P (wOfC hd (chosenSeq w)))
            (SCScores.indL (extractA P hd (chosenSeq w) (markSeq w))) U := by
        funext i
        unfold pinGlue
        split_ifs with hi
        · exact (rootLab_eq_extractA P hd Qd w ρ y hi).2
        · rfl
        · rfl
      rw [hpin]
      ring
    · rw [if_neg hw]
      have hnot : ¬ (runCM P (chosenSeq w) (markSeq w)).isSome = true := fun h => hw (hlive.2 h)
      simp [fR, hnot]
  -- Step 3: Apply `H_gen`, split marks, apply `H_did` and `H_hard` per `(c, ρ, M₀, U)`.
  refine hstep1.trans ?_
  rw [hL_eq, hR_eq, H_gen t fL, H_gen t fR]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => ?_
  by_cases hb : P.bareLiveP t (wOfC hd c)
  · rw [sum_marks_eq_split P hd c (fun M => (∏ j, genW Qd (c j) (ρ j) (M j)) * fL c ρ M),
      sum_marks_eq_split P hd c (fun M => (∏ j, genW Qd (c j) (ρ j) (M j)) * fR c ρ M)]
    refine Finset.sum_le_sum fun M₀ _ => ?_
    set l := SCGreen.barePath P (wOfC hd c)
    set X := SCForest.exX P l
    set Y := ordSep P (wOfC hd c)
    set pref : ℝ := remWeight P hd Qd c ρ M₀ *
      (Real.exp ((2 * CE₀ + 1) *
          (1 + (nExc P (wOfC hd c) : ℝ) + ((ordRoots P (wOfC hd c) \ Y).card : ℝ))) *
        Kext P Dp rb bexp (wOfC hd c) ^ 2)
    have hpref_nn : 0 ≤ pref :=
      mul_nonneg (remWeight_nonneg P hd Qd c ρ M₀) (by positivity)
    by_cases hM₀_live : (runCM P c M₀).isSome = true
    · have hL_M₀ :
          ∑ A ∈ Y.powerset, (∏ j, genW Qd (c j) (ρ j) (mergeM P hd c M₀ A j)) *
              fL c ρ (mergeM P hd c M₀ A) =
          pref * ∑ U ∈ (X \ Y).powerset,
            SCScores.bernExp Y (rhoY P hd Qd c ρ) (fun A =>
              ‖labFC P l (pinGlue Y (fun i => (rhoY P hd Qd c ρ i : ℂ) +
                y * ((SCScores.indL A i - rhoY P hd Qd c ρ i : ℝ) : ℂ)) U)‖ ^ 2) := by
        have hterm : ∀ A ∈ Y.powerset,
            (∏ j, genW Qd (c j) (ρ j) (mergeM P hd c M₀ A j)) * fL c ρ (mergeM P hd c M₀ A) =
            pref * ∑ U ∈ (X \ Y).powerset,
              SCScores.bernW Y (rhoY P hd Qd c ρ) A *
                ‖labFC P l (pinGlue Y (fun i => (rhoY P hd Qd c ρ i : ℂ) +
                  y * ((SCScores.indL A i - rhoY P hd Qd c ρ i : ℝ) : ℂ)) U)‖ ^ 2 := by
          intro A hA
          have hAsub : A ⊆ Y := Finset.mem_powerset.1 hA
          rw [prod_genW_mergeM P hd Qd c ρ M₀ hAsub]
          dsimp only [fL]
          rw [liveCM_mergeM P hd c hb M₀ A, if_pos hM₀_live, extractA_mergeM P hd c M₀ hAsub]
          rw [← Finset.mul_sum]
          dsimp only [pref, l, X, Y]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        rfl
      have hR_M₀ :
          ∑ A ∈ Y.powerset, (∏ j, genW Qd (c j) (ρ j) (mergeM P hd c M₀ A j)) *
              fR c ρ (mergeM P hd c M₀ A) =
          pref * ∑ U ∈ (X \ Y).powerset,
            SCScores.bernExp Y (rhoY P hd Qd c ρ) (fun A =>
              SCScores.labF P l (pinGlue Y (SCScores.indL A) U) ^ 2 *
                (2 * Real.exp (η * (fiberMin hd Z c +
                  SCScores.hcZsq P l (pinGlue Y (SCScores.indL A) U))))) := by
        have hterm : ∀ A ∈ Y.powerset,
            (∏ j, genW Qd (c j) (ρ j) (mergeM P hd c M₀ A j)) * fR c ρ (mergeM P hd c M₀ A) =
            pref * ∑ U ∈ (X \ Y).powerset,
              SCScores.bernW Y (rhoY P hd Qd c ρ) A *
                (SCScores.labF P l (pinGlue Y (SCScores.indL A) U) ^ 2 *
                  (2 * Real.exp (η * (fiberMin hd Z c +
                    SCScores.hcZsq P l (pinGlue Y (SCScores.indL A) U))))) := by
          intro A hA
          have hAsub : A ⊆ Y := Finset.mem_powerset.1 hA
          rw [prod_genW_mergeM P hd Qd c ρ M₀ hAsub]
          dsimp only [fR]
          rw [liveCM_mergeM P hd c hb M₀ A, if_pos hM₀_live, extractA_mergeM P hd c M₀ hAsub]
          rw [← Finset.mul_sum]
          dsimp only [pref, l, X, Y]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        rfl
      rw [hL_M₀, hR_M₀]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_) hpref_nn
      set u₀ : V → ℝ := fun i => if i ∈ U then 1 else 0
      have hdid := H_did X Y (SCScores.labCoef P l) u₀ (rhoY P hd Qd c ρ)
        ((ordSep_subset P (wOfC hd c)).trans (ordRoots_subset P (wOfC hd c)))
        (fun i hi => rhoY_mem_Icc P hd Qd c ρ hi) r y hr_pos.le hy
      have hpinC : ∀ A : Finset V,
          labFC P l (pinGlue Y (fun i => (rhoY P hd Qd c ρ i : ℂ) +
            y * ((SCScores.indL A i - rhoY P hd Qd c ρ i : ℝ) : ℂ)) U) =
          maEvalC X (SCScores.labCoef P l) (fun i => if i ∈ Y then
            (rhoY P hd Qd c ρ i : ℂ) +
              y * ((SCScores.indL A i - rhoY P hd Qd c ρ i : ℝ) : ℂ)
            else (u₀ i : ℂ)) := by
        intro A
        unfold labFC
        congr 1
        funext i
        unfold pinGlue
        dsimp only [u₀]
        split_ifs <;> simp
      have hpinR : ∀ A : Finset V,
          (fun i => if i ∈ Y then SCScores.indL A i else u₀ i) =
            pinGlue Y (SCScores.indL A) U := by
        intro A
        funext i
        rfl
      simp_rw [hpinC]
      refine hdid.trans ?_
      unfold SCScores.bernExp
      refine Finset.sum_le_sum fun A hA => ?_
      have hbern_nn : 0 ≤ SCScores.bernW Y (rhoY P hd Qd c ρ) A := by
        unfold SCScores.bernW
        refine mul_nonneg
          (Finset.prod_nonneg fun i hi => (rhoY_mem_Icc P hd Qd c ρ (Finset.mem_powerset.1 hA hi)).1)
          (Finset.prod_nonneg fun i hi => by
            linarith [(rhoY_mem_Icc P hd Qd c ρ (Finset.mem_sdiff.1 hi).1).2])
      refine mul_le_mul_of_nonneg_left ?_ hbern_nn
      dsimp only
      rw [hpinR A]
      exact maDer_sum_le_hard hd P c hb Hhard_P hη hr_pos.le hr_le_rr₀ A U
    · have hzeroL : ∀ A ∈ Y.powerset, fL c ρ (mergeM P hd c M₀ A) = 0 := by
        intro A _
        dsimp only [fL]
        rw [liveCM_mergeM P hd c hb M₀ A, if_neg hM₀_live]
      have hzeroR : ∀ A ∈ Y.powerset, fR c ρ (mergeM P hd c M₀ A) = 0 := by
        intro A _
        dsimp only [fR]
        rw [liveCM_mergeM P hd c hb M₀ A, if_neg hM₀_live]
      refine Finset.sum_le_sum fun A hA => ?_
      rw [hzeroL A hA, hzeroR A hA]
  · refine Finset.sum_le_sum fun M _ => ?_
    have hnot : ¬ (runCM P c M).isSome = true := by
      intro hsome
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨-, bs, hbs, -⟩ := runCM_bare P hd c M st hst
      exact hb (by unfold DirectedProblem.bareLiveP; rw [hbs]; rfl)
    simp [fL, fR, hnot]

end node

end N
end SCInterp
end CritFPTAS
