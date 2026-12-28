import CritFPTAS.ScaleL2Base

/-!
# Lemma 2 (round 6): value functionals of the proof of scale.md Lemma 2

Source: `proof/scale.md` §4 (lines 85–141). Design: `formalization/reports/HYPM-design.md`,
"Round 5 handoff: `scale_lemma2`" and "Round 6 handoff".

All functionals are value functions on histories (fuel first, as in `arrWeight`, `failW`):

* `tgt w j` — the target of slot `j` at the current state of `w`;
* `arrH F z` — unweighted first arrival at `z`, with a history payoff `F` at the arrival row;
* `failPay f s` / `gPathF f s` — labelled failures with payoff `max 0 (f τ P_τ (s+1))` at the
  failing row `P_τ` (value function / path functional); `payY f` — the launch value
  (generalising `failW`/`gPath`/`yW` of `ScaleEntry`, whose payoff is the product `stepProd g`);
* `preW g Mk E` — `g`-weighted walk up to the first entry into `Mk`, then the value `E`;
* `atW g Tgt F m` — `g`-weighted value of being in `Tgt` exactly `m` moves later (terminal `F`);
* `lateW g z F e` — `g`-weighted first arrival at `z` at an offset `≥ e` (terminal `F`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Target of slot `j` at the current state of `w`. -/
def tgt {t : ℕ} (w : Word d t) (j : Fin d) : Option V :=
  (P.run w).bind (fun st => P.slots st.cur st.pred j)

/-! ## Arrival with a payoff; labelled failures with a payoff -/

/-- Unweighted first live arrival at `z`, with payoff `F` at the arrival row. -/
noncomputable def arrH (F : Fn d) (z : V) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st => if st.cur = z then F t w else avgL (fun ℓ => arrH F z k (t + 1) (ext w ℓ))

open Classical in
/-- Unweighted value, within `k` moves, of a failure labelled `s`, with payoff
`max 0 (f τ P_τ (s+1))` at the failing row `P_τ`. -/
noncomputable def failPay (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    if P.live w then
      avgL (fun ℓ => if P.live (ext w ℓ) then failPay f s k (t + 1) (ext w ℓ)
        else if P.FailLab w ℓ s then max 0 (f t w (s + 1)) else 0)
    else 0

open Classical in
/-- Path functional of a labelled failure with payoff: if the history failed at a move from `P_τ`
with label `s`, the value `max 0 (f τ P_τ (s+1))`; zero otherwise (frozen after the failure). -/
noncomputable def gPathF (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) : Fn d
  | 0, _ => 0
  | t + 1, w =>
    if P.live (Fin.tail w) then
      (if P.FailLab (Fin.tail w) (w 0) s then max 0 (f t (Fin.tail w) (s + 1)) else 0)
    else gPathF f s t (Fin.tail w)

/-- The launch value of labelled failures with payoff: `E_ℓ failPay(child)`. -/
noncomputable def payY (f : ∀ t : ℕ, Word d t → ℕ → ℝ) : Fn d := fun t w =>
  avgL (fun ℓ => P.failPay f t P.S.card (t + 1) (ext w ℓ))

/-! ## First entry, exact-time and late-arrival functionals -/

open Classical in
/-- `g`-weighted walk until the first entry into `Mk` (current row included); at the entry row
the value `E` (which receives the remaining fuel). -/
noncomputable def preW (g : Factor d) (Mk : Set V) (E : ℕ → Fn d) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st =>
      if st.cur ∈ Mk then E (k + 1) t w
      else avgL (fun ℓ => g t w ℓ * preW g Mk E k (t + 1) (ext w ℓ))

open Classical in
/-- `g`-weighted value of being (live) in `Tgt` exactly `m` moves later, with terminal value `F`. -/
noncomputable def atW (g : Factor d) (Tgt : Set V) (F : Fn d) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, t, w =>
    match P.run w with
    | none => 0
    | some st => if st.cur ∈ Tgt then F t w else 0
  | m + 1, t, w =>
    match P.run w with
    | none => 0
    | some _ => avgL (fun ℓ => g t w ℓ * atW g Tgt F m (t + 1) (ext w ℓ))

/-- `g`-weighted first live arrival at `z` at an offset `≥ e` from now, with terminal value `F`
(fuel `k`). With `e = 0` this is `arrWeight` with terminal `F`. -/
noncomputable def lateW (g : Factor d) (z : V) (F : Fn d) : ℕ → ℕ → ∀ t : ℕ, Word d t → ℝ
  | _, 0, _, _ => 0
  | e, k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st =>
      if st.cur = z then (if e = 0 then F t w else 0)
      else avgL (fun ℓ => g t w ℓ * lateW g z F (e - 1) k (t + 1) (ext w ℓ))

/-! ## Basic lemmas -/

theorem l2_run_none {t : ℕ} (w : Word d t) (h : ¬ P.live w) : P.run w = none :=
  P.en_run_none w h

open Classical in
theorem failPay_succ (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s k t : ℕ) (w : Word d t) :
    P.failPay f s (k + 1) t w = if P.live w then
      avgL (fun ℓ => if P.live (ext w ℓ) then P.failPay f s k (t + 1) (ext w ℓ)
        else if P.FailLab w ℓ s then max 0 (f t w (s + 1)) else 0)
    else 0 := rfl

open Classical in
theorem gPathF_succ (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) :
    P.gPathF f s (t + 1) (ext w ℓ) = if P.live w then
      (if P.FailLab w ℓ s then max 0 (f t w (s + 1)) else 0) else P.gPathF f s t w := by
  simp only [gPathF, ext, Fin.tail_cons, Fin.cons_zero]

theorem failPay_nonneg (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ P.failPay f s k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    classical
    rw [failPay_succ]
    split_ifs
    · refine am_avgL_nonneg fun ℓ => ?_
      split_ifs
      · exact failPay_nonneg f s k _ _
      · exact le_max_left _ _
      · exact le_rfl
    · exact le_rfl

theorem gPathF_nonneg (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ P.gPathF f s t w
  | 0, _ => le_rfl
  | t + 1, w => by
    classical
    simp only [gPathF]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
    · exact gPathF_nonneg f s t _

theorem condE_gPathF_dead (hd : 2 ≤ d) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) :
    ∀ (m t : ℕ) (w : Word d t), ¬ P.live w → condE (P.gPathF f s) m t w = P.gPathF f s t w
  | 0, _, _, _ => rfl
  | m + 1, t, w, hw => by
    simp only [condE]
    have e : ∀ ℓ, condE (P.gPathF f s) m (t + 1) (ext w ℓ) = P.gPathF f s t w := fun ℓ => by
      rw [condE_gPathF_dead hd f s m (t + 1) (ext w ℓ) (fun h => hw (P.live_of_ext w ℓ h)),
        gPathF_succ, if_neg hw]
    simp only [e, am_avgL_const hd]

/-- The labelled-failure payoff value is dominated by the conditional expectation of the path
functional. -/
theorem failPay_le_condE (hd : 2 ≤ d) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (s : ℕ) :
    ∀ (k m : ℕ), k ≤ m → ∀ (t : ℕ) (w : Word d t),
      P.failPay f s k t w ≤ condE (P.gPathF f s) m t w
  | 0, m, _, t, w => en_condE_nonneg (P.gPathF_nonneg f s) m t w
  | k + 1, m, hkm, t, w => by
    classical
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [failPay_succ]
    simp only [condE]
    by_cases hw : P.live w
    · rw [if_pos hw]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w ℓ)
      · rw [if_pos hl]
        exact failPay_le_condE hd f s k m' (by omega) (t + 1) (ext w ℓ)
      · rw [if_neg hl, P.condE_gPathF_dead hd f s m' (t + 1) (ext w ℓ) hl, gPathF_succ, if_pos hw]
    · rw [if_neg hw]
      exact am_avgL_nonneg fun ℓ => en_condE_nonneg (P.gPathF_nonneg f s) m' _ _

theorem l2_le_emf (t0 : ℕ) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) {t : ℕ} (w : Word d t) {s : ℕ}
    (hs : t0 ≤ s) (hst : s ≤ t) : max 0 (f t w s) ≤ endMaxFrom t0 f t w := by
  unfold endMaxFrom
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (by omega : s < t + 1)))
  rw [if_pos hs]

/-- **One label per history** (payoff version of `en_gPath_sum_le`). -/
theorem gPathF_sum_le (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (t0 k : ℕ) : ∀ (t : ℕ) (w : Word d t),
    ∑ s ∈ Finset.Ico t0 (t0 + k), P.gPathF f s t w ≤ pairMaxFrom P.liveP t0 f t w
  | 0, w => by
    simp only [gPathF, Finset.sum_const_zero]
    exact s1_lmf_nonneg _ _ _ _ _
  | t + 1, w => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (s1_ext_self w).symm
    have hmono : pairMaxFrom P.liveP t0 f t (Fin.tail w) ≤ pairMaxFrom P.liveP t0 f (t + 1) w := by
      unfold pairMaxFrom
      conv_rhs => rw [hw]
      exact s1_lmf_le_succ _ _ _ _ _
    by_cases hl : P.live (Fin.tail w)
    · simp only [gPathF, if_pos hl]
      by_cases hex : ∃ s ∈ Finset.Ico t0 (t0 + k), P.FailLab (Fin.tail w) (w 0) s
      · obtain ⟨s, hs, hfs⟩ := hex
        rw [Finset.sum_eq_single s]
        · rw [if_pos hfs]
          have hst : s < t := P.en_failLab_lt _ _ hfs
          have hs0 : t0 ≤ s := (Finset.mem_Ico.1 hs).1
          refine le_trans ?_ hmono
          unfold pairMaxFrom
          refine le_trans ?_ (s1_le_lmf _ _ _ _ (by omega) hl)
          exact l2_le_emf t0 f _ (by omega) (by omega)
        · intro s' _ hs'
          rw [if_neg]
          intro hf'
          exact hs' (P.en_failLab_unique _ _ hf' hfs)
        · intro hs'; exact absurd hs hs'
      · push Not at hex
        rw [Finset.sum_eq_zero fun s hs => if_neg (hex s hs)]
        exact s1_lmf_nonneg _ _ _ _ _
    · simp only [gPathF, if_neg hl]
      exact le_trans (gPathF_sum_le f t0 k t (Fin.tail w)) hmono

theorem payY_le_condE (hd : 2 ≤ d) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) {s : ℕ} (w : Word d s)
    (m : ℕ) (hm : P.S.card + 1 ≤ m) : P.payY f s w ≤ condE (P.gPathF f s) m s w := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [payY, condE]
  exact am_avgL_mono fun ℓ => P.failPay_le_condE hd f s P.S.card m' (by omega) (s + 1) (ext w ℓ)

theorem payY_nonneg (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (t : ℕ) (w : Word d t) : 0 ≤ P.payY f t w :=
  am_avgL_nonneg fun _ => P.failPay_nonneg f _ _ _ _

/-- **Summation of launch payoffs.** From any prefix, the remaining sum of the launch payoff values
is at most the conditional expectation of the two-endpoint supremum of the payoff. -/
theorem remSum_payY_le (hd : 2 ≤ d) (f : ∀ t : ℕ, Word d t → ℕ → ℝ) (k t0 : ℕ) (w0 : Word d t0) :
    remSum P.liveP (P.payY f) k t0 w0 ≤
      condE (pairMaxFrom P.liveP t0 f) (k + P.S.card + 1) t0 w0 := by
  have h := en_remSum_le_condE P.liveP (P.payY f) (fun s => P.gPathF f s)
    (fun s t w => P.gPathF_nonneg f s t w) (t0 + k + P.S.card + 1) P.S.card
    (fun s w _ hs => P.payY_le_condE hd f w _ (by omega)) k t0 w0 (by omega)
  rw [show t0 + k + P.S.card + 1 - t0 = k + P.S.card + 1 by omega] at h
  exact le_trans h (s1_condE_mono t0 (fun t _ w => P.gPathF_sum_le f t0 k t w) _ _ _ le_rfl)

/-! ## The forced step back to the launch vertex -/

/-- Invariant of the walk after a launch at time `t` from the vertex `v`, towards an arrival at
`z` (a neighbour of `v`): `v` is gone, erased at `t`, and an arrival at `z` does not come from
`v`. -/
structure FInv (v z : V) (t : ℕ) {t' : ℕ} (w' : Word d t') (st' : WalkState V) : Prop where
  run : P.run w' = some st'
  vS : v ∈ P.S
  adj : P.G.Adj z v
  vout : v ∉ st'.R
  era : P.eraseTime w' v = some t
  pred : st'.cur = z → st'.pred ≠ some v

theorem finv_step {v z : V} {t t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V}
    (h : P.FInv v z t w' st') (ℓ : Letter d) (hs : P.step st' ℓ = some st'') :
    P.FInv v z t (ext w' ℓ) st'' := by
  obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
  have I := P.run_inv w' st' h.run
  refine ⟨by rw [P.run_ext, h.run]; exact hs, h.vS, h.adj, fun hv => h.vout ?_, ?_, ?_⟩
  · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hv).1
  · rw [P.en_eraseTime_out w' ℓ st' h.run v h.vout]; exact h.era
  · intro _ hp
    simp only [Option.some.injEq] at hp
    exact h.vout (hp ▸ I.cur_mem)

/-- At an arrival at `z` under `FInv`, the slot towards `v` exists and the move through it fails
with label `t`. -/
theorem finv_forced (hd : 2 ≤ d) {v z : V} {t t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (h : P.FInv v z t w' st') (hz : st'.cur = z) :
    ∃ ℓ₀ : Letter d, ¬ P.live (ext w' ℓ₀) ∧ P.FailLab w' ℓ₀ t := by
  have I := P.run_inv w' st' h.run
  obtain ⟨j, hj⟩ := P.slot_cover st'.cur st'.pred v h.vS (hz ▸ h.adj) (h.pred hz)
    (fun hp => I.root hp) I.adj
  have hstep := P.en_step_first hd st' j v hj
  rw [if_neg h.vout] at hstep
  have hdead : ¬ P.live (ext w' (firstLetter hd j)) := by
    unfold live; rw [P.run_ext, h.run]; simp [hstep]
  exact ⟨firstLetter hd j, hdead, hdead, st', v, h.run, by rw [en_firstLetter_sel]; exact hj, h.era⟩

theorem l2_card_pos (hd : 2 ≤ d) : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := am_card_pos hd

/-- **Forced step for arrivals with payoff.** -/
theorem arrH_le_failPay (hd : 2 ≤ d) {v z : V} {t : ℕ} (F : Fn d) (f : ∀ t : ℕ, Word d t → ℕ → ℝ)
    (hF : ∀ t' (w' : Word d t'), F t' w' ≤ max 0 (f t' w' (t + 1))) :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.FInv v z t w' st' →
      P.arrH F z k t' w' ≤ ((d.factorial * d : ℕ) : ℝ) * P.failPay f t k t' w'
  | 0, _, _, _, _ => by simp [arrH, failPay]
  | k + 1, t', w', st', h => by
    classical
    have hK := l2_card_pos hd
    have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', h.run⟩
    have hnn : ∀ ℓ, 0 ≤ (if P.live (ext w' ℓ) then P.failPay f t k (t' + 1) (ext w' ℓ)
        else if P.FailLab w' ℓ t then max 0 (f t' w' (t + 1)) else 0) := by
      intro ℓ; split_ifs
      · exact P.failPay_nonneg f t k _ _
      · exact le_max_left _ _
      · exact le_rfl
    rw [failPay_succ, if_pos hw']
    show (match P.run w' with
      | none => 0
      | some st => if st.cur = z then F t' w' else avgL (fun ℓ => P.arrH F z k (t' + 1) (ext w' ℓ))) ≤ _
    rw [h.run]
    simp only
    split_ifs with hz
    · obtain ⟨ℓ₀, hd₀, hf₀⟩ := P.finv_forced hd h hz
      have h1 := en_avgL_ge_single hnn ℓ₀
      rw [if_neg hd₀, if_pos hf₀] at h1
      calc F t' w' ≤ max 0 (f t' w' (t + 1)) := hF t' w'
        _ = ((d.factorial * d : ℕ) : ℝ) * ((((d.factorial * d : ℕ) : ℝ))⁻¹ *
              max 0 (f t' w' (t + 1))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK.le
    · rw [← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w' ℓ)
      · rw [if_pos hl]
        obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, h.run] at hst''; exact hst''
        exact arrH_le_failPay hd F f hF k (t' + 1) (ext w' ℓ) st'' (P.finv_step h ℓ hstep)
      · have h0 : P.arrH F z k (t' + 1) (ext w' ℓ) = 0 := by
          cases k with
          | zero => rfl
          | succ k => simp only [arrH, P.l2_run_none _ hl]
        rw [h0, if_neg hl]
        exact mul_nonneg hK.le (by split_ifs <;> simp)

/-- The launch invariant: right after a live launch move from `w` (state `st`, vertex `v`)
towards a later arrival at a target `z` of a slot of `v`, `FInv` holds. -/
theorem finv_launch {t : ℕ} (w : Word d t) (st : WalkState V) (hst : P.run w = some st)
    (ℓ : Letter d) (st₁ : WalkState V) (hstep : P.step st ℓ = some st₁) {b : Fin d} {z : V}
    (hz : P.slots st.cur st.pred b = some z) (hzu : st₁.cur ≠ z) :
    P.FInv st.cur z t (ext w ℓ) st₁ := by
  have I := P.run_inv w st hst
  have hrun : P.run (ext w ℓ) = some st₁ := by rw [P.run_ext, hst]; exact hstep
  obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
  refine ⟨hrun, I.sub I.cur_mem, (P.slot_adj _ _ _ _ hz).1.symm, by simp, ?_, fun h => absurd h hzu⟩
  exact P.en_eraseTime_now w ℓ st _ hst hrun _ I.cur_mem (by simp)

/-! ## Launch-level clean and late values (scale.md §4 lines 112–124) -/

/-- `√p` at the current row (terminal value of the arrival weights). -/
noncomputable def sqrtOccF (hd : 2 ≤ d) : Fn d := fun _ w => Real.sqrt ((P.toTree hd).occ w)

/-- **Clean arrival value, `z` later** (`C_uz` of scale.md line 114, with terminal value `F`): at
the launch row `w` with letter `ℓ` (selected slot `a = ℓ.1 ℓ.2`), the `L`-weighted walk from the
child up to its first entry into the marked trees `inner st a B`, followed by the value of being at
the target `z` of slot `b` exactly `B` moves after the entry. -/
noncomputable def cleanL (hd : 2 ≤ d) (R M B : ℕ) (F : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (b : Fin d) : ℝ :=
  match P.run w with
  | none => 0
  | some st =>
    match P.slots st.cur st.pred b with
    | none => 0
    | some z => P.preW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
        (fun _ => P.atW ((P.toTree hd).lFac R M) {z} F B) P.S.card (t + 1) (ext w ℓ)

/-- **Clean value, `z` earlier** (scale.md line 116): as `cleanL`, but the value of being at a
depth-one vertex of the tree of slot `b` (a neighbour `y` of `z` on the inward route) exactly
`B - 1` moves after the entry. -/
noncomputable def cleanE (hd : 2 ≤ d) (R M B : ℕ) (F : Fn d) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (b : Fin d) : ℝ :=
  match P.run w with
  | none => 0
  | some st => P.preW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
      (fun _ => P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} F (B - 1))
      P.S.card (t + 1) (ext w ℓ)

/-- **Late (unclean) arrival value** (scale.md lines 112–114): the `g`-weighted walk from the child
up to its first entry into the marked trees, followed by a first arrival at the target of slot
`b` at an offset `≥ B + 1` after the entry (terminal value `1`). -/
noncomputable def lateL (B : ℕ) (g : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) (b : Fin d) : ℝ :=
  match P.run w with
  | none => 0
  | some st =>
    match P.slots st.cur st.pred b with
    | none => 0
    | some z => P.preW g (P.inner st (ℓ.1 ℓ.2) B) (fun k => P.lateW g z (fun _ _ => (1 : ℝ)) (B + 1) k)
        P.S.card (t + 1) (ext w ℓ)

end DirectedProblem

/-- `r = d/√(d²-d+1)` (scale.md line 124). -/
noncomputable def l2r (d : ℕ) : ℝ := (d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 - d + 1)

/-- `p_e = d/(d²-d+1)`, the limiting endpoint occupancy (scale.md line 121). -/
noncomputable def l2pe (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) ^ 2 - d + 1)

end CritFPTAS
