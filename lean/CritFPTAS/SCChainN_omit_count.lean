import CritFPTAS.SCChainDefs
import CritFPTAS.AHULocal

/-!
# SC-CHAIN node `omit_count` (`proof/chain.md:5–7`), proved sorry-free

The omission count `b_* ≤ C_m (1 + R_t)`: chord-near roots via frozen `SCSparse.ShortStmt`, exceptional
sites via frozen `SCInterp.ExcCountStmt`, and roots failing `FullFwdTree` by a bare failure within
`m + 2` moves of their owner departure (a degree-deficient vertex forces an empty slot).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- `cumSum` as a sum over chronological steps (`SCInterpN_exc_count.lean:28`). -/
private lemma oc_cumSum_eq_sum_stepHist (live : LiveP d) (a : Fn d) :
    ∀ {t : ℕ} (w : Word d t),
      cumSum live a t w = ∑ k : Fin t,
        if live (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 then
          a (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2
        else 0
  | 0, _ => by simp [cumSum]
  | t + 1, w => by
    rw [cumSum, Fin.sum_univ_castSucc, oc_cumSum_eq_sum_stepHist live a (Fin.tail w)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.rev_castSucc, stepHist_succ]
    · generalize hp : stepHist (t + 1) w (Fin.rev (Fin.last t)) = p
      have h0 : p = ⟨t, Fin.tail w⟩ := by rw [← hp, Fin.rev_last, stepHist_zero]
      subst h0
      rfl

/-- Strict prefixes of a live word are live (`SCInterpN_exc_count.lean:46`). -/
private lemma oc_live_stepHist : ∀ {t : ℕ} {w : Word d t}, P.live w →
    ∀ k : Fin t, P.live (stepHist t w (Fin.rev k)).2
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    have htail : P.live (Fin.tail w) := AH.live_tail P hw
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Fin.rev_last, stepHist_zero]
      exact htail
    · rw [Fin.rev_castSucc, stepHist_succ]
      exact oc_live_stepHist htail k'

/-- Unpacking a successful `bareStep` (`SCInterpN_exc_count.lean:58`). -/
private lemma oc_bareStep_eq_some {bs bs' : BareState V} {ℓ : Letter d}
    (h : P.bareStep bs ℓ = some bs') :
    ∃ u, P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u ∧ u ∈ P.S ∧ u ∉ bs.visited ∧
      bs' = ⟨insert u bs.visited, u, some bs.cur⟩ := by
  unfold DirectedProblem.bareStep at h
  cases hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at h; simp at h
  | some u =>
    simp only [hs] at h
    split_ifs at h with hu
    exact ⟨u, rfl, hu.1, hu.2, (Option.some.inj h).symm⟩

/-- Basic bare-state facts (`SCInterpN_exc_count.lean:71`). -/
private lemma oc_bareRun_mem_visited : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs →
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S ∧ ∀ x, bs.pred = some x → x ∈ bs.visited
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    refine ⟨mem_singleton_self _, singleton_subset_iff.2 P.root_mem, fun _ hx => by cases hx⟩
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hcv, hvS, _⟩ := oc_bareRun_mem_visited h0
    obtain ⟨u, _, huS, _, rfl⟩ := oc_bareStep_eq_some P hs
    refine ⟨mem_insert_self _ _, insert_subset huS hvS, fun x hx => ?_⟩
    cases Option.some.inj hx
    exact mem_insert_of_mem hcv

/-- Full bare-state invariant on a live word (`SCInterpN_exc_count.lean:87`). -/
private lemma oc_bareRun_inv_of_live {t : ℕ} {w : Word d t} (hw : P.live w) :
    ∃ bs : BareState V, P.bareRun w = some bs ∧
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S ∧
      (bs.pred = none → bs.cur = P.root) ∧
      (∀ x, bs.pred = some x → P.G.Adj bs.cur x) ∧
      (∀ x, bs.pred = some x → x ∈ bs.visited) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, hcur, hpred, hcv, hvS, -, -⟩ := P.bare_inv w st hst
  have hI := P.run_inv w st hst
  have ⟨_, _, hpm⟩ := oc_bareRun_mem_visited P hbs
  refine ⟨bs, hbs, hcv, hvS, ?_, ?_, hpm⟩
  · intro hp; rw [hcur]; exact hI.root (hpred ▸ hp)
  · intro x hx; rw [hcur]; exact hI.adj x (hpred ▸ hx)

/-- The vertex set of `barePath P w` is `bs.visited` (`SCInterpN_exc_count.lean:102`). -/
private lemma oc_barePath_toFinset_eq : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs → (SCGreen.barePath P w).toFinset = bs.visited
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    simp [SCGreen.barePath]
  | t + 1, w, bs, h => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, _, _, _, rfl⟩ := oc_bareStep_eq_some P hs
    have hp : SCGreen.barePath P w = u :: SCGreen.barePath P (Fin.tail w) := by
      simp [SCGreen.barePath, h]
    rw [hp, List.toFinset_cons, oc_barePath_toFinset_eq h0]

/-- The visited set at any strict prefix lies in the final visited set. -/
private lemma oc_visited_sub : ∀ {t : ℕ} {w : Word d t} {bs : BareState V},
    P.bareRun w = some bs → ∀ (k : Fin t) {bsk : BareState V},
      P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk → bsk.visited ⊆ bs.visited
  | 0, _, _, _, k, _, _ => k.elim0
  | t + 1, w, bs, h, k, bsk, hk => by
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, _, _, _, rfl⟩ := oc_bareStep_eq_some P hs
    revert hk
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · intro hk
      rw [Fin.rev_last, stepHist_zero] at hk
      have : bsk = bs0 := Option.some.inj (hk.symm.trans h0)
      subst this
      exact subset_insert _ _
    · intro hk
      rw [Fin.rev_castSucc, stepHist_succ] at hk
      exact (oc_visited_sub h0 k' hk).trans (subset_insert _ _)

/-- Support vertices of a walk in the exterior graph lie in `S` outside `vs`. -/
private lemma oc_exG_support_mem (vs : Finset V) :
    ∀ {a b : V} (p : (SCForest.extG P vs).Walk a b), a ∈ P.S → a ∉ vs →
      ∀ x ∈ p.support, x ∈ P.S ∧ x ∉ vs
  | _, _, .nil, ha, hna, x, hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact ⟨ha, hna⟩
  | _, _, .cons h p', ha, hna, x, hx => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨ha, hna⟩
    · exact oc_exG_support_mem vs p' h.1.2.2 h.2.2 x hx'

/-- A simple `P.G`-walk through unvisited vertices of `S` ending at a degree-deficient vertex forces
a bare failure within `q.length + 1` moves. -/
private lemma oc_bareFail_deg :
    ∀ {a b : V} (q : P.G.Walk a b) {s : ℕ} (u : Word d s) (bs : BareState V),
      P.bareRun u = some bs →
      bs.cur = a →
      bs.cur ∈ bs.visited →
      bs.visited ⊆ P.S →
      (bs.pred = none → bs.cur = P.root) →
      (∀ x, bs.pred = some x → P.G.Adj bs.cur x) →
      (∀ x, bs.pred = some x → x ∈ bs.visited) →
      (bs.pred ≠ none ∨ 1 ≤ q.length) →
      q.support.Nodup →
      (∀ x ∈ q.support.tail, x ∈ P.S ∧ x ∉ bs.visited) →
      b ∈ P.S → P.GS.degree b ≠ d + 1 →
      ¬ AllLive P.bareLiveP (q.length + 1) s u
  | a, _, .nil, s, u, bs, hrun, hcur, _, hvS, _, hpadj, hpvis, hpr, _, _, hbS, hdeg => by
    subst hcur
    intro hall
    obtain ⟨x, hx⟩ : ∃ x, bs.pred = some x := by
      rcases hpr with h | h
      · exact Option.ne_none_iff_exists'.1 h
      · simp at h
    have hslot : ∀ j : Fin d, ∃ y, P.slots bs.cur bs.pred j = some y ∧ y ∈ P.S ∧ y ∉ bs.visited := by
      intro j
      have h1 := (hall ((1 : Equiv.Perm (Fin d)), j)).1
      have hb : (P.bareRun (ext u ((1 : Equiv.Perm (Fin d)), j))).isSome = true := h1
      rw [P.bareRun_ext, hrun] at hb
      simp only [Option.bind_some] at hb
      obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨y, hy, hyS, hyv, -⟩ := oc_bareStep_eq_some P hbs'
      exact ⟨y, by simpa using hy, hyS, hyv⟩
    choose f hf hfS hfv using hslot
    have hinj : Function.Injective f := fun j k hjk =>
      P.slot_inj bs.cur bs.pred j k (f j) (hf j) (by rw [hjk]; exact hf k)
    have hsub : insert x (univ.image f) ⊆ P.GS.neighborFinset bs.cur := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mem_insert, mem_image, mem_univ, true_and] at hy
      rcases hy with rfl | ⟨j, rfl⟩
      · exact ⟨hpadj _ hx, hbS, hvS (hpvis _ hx)⟩
      · exact ⟨(P.slot_adj _ _ _ _ (hf j)).1, hbS, hfS j⟩
    have hxnot : x ∉ univ.image f := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact fun j hj => hfv j (hj ▸ hpvis _ hx)
    have hcard : (insert x (univ.image f)).card = d + 1 := by
      rw [card_insert_of_notMem hxnot, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have h1 := card_le_card hsub
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact hdeg (le_antisymm (P.GS_degree_le _) h1)
  | a, b, .cons (v := c) hac q', s, u, bs, hrun, hcur, hcv, hvS, hroot, hpadj, hpvis, _,
      hnodup, htail, hbS, hdeg => by
    intro hall
    have hc_mem : c ∈ (SimpleGraph.Walk.cons hac q').support.tail := by
      simp [SimpleGraph.Walk.start_mem_support]
    obtain ⟨hcS, hcnv⟩ := htail c hc_mem
    have hne_c : bs.pred ≠ some c := fun hp => hcnv (hpvis c hp)
    obtain ⟨j, hj⟩ := P.slot_cover bs.cur bs.pred c hcS (hcur ▸ hac) hne_c hroot hpadj
    set ℓ : Letter d := ((1 : Equiv.Perm (Fin d)), j)
    set bs' : BareState V := ⟨insert c bs.visited, c, some bs.cur⟩
    have hrun' : P.bareRun (ext u ℓ) = some bs' := by
      rw [P.bareRun_ext, hrun]
      simp only [Option.bind_some, DirectedProblem.bareStep, ℓ, Equiv.Perm.coe_one, id_eq, hj]
      simp [hcS, hcnv, bs']
    have hnd' : q'.support.Nodup := (List.nodup_cons.1 (by simpa using hnodup)).2
    have hc_not_tail : c ∉ q'.support.tail := by
      cases hq : q'.support with
      | nil => simp
      | cons x xs =>
        have hx0 : q'.support.head? = some c := by cases q' <;> simp
        rw [hq] at hx0
        have hx : x = c := Option.some.inj hx0
        rw [hq, hx] at hnd'
        exact (List.nodup_cons.1 hnd').1
    have htail' : ∀ x ∈ q'.support.tail, x ∈ P.S ∧ x ∉ bs'.visited := by
      intro x hx
      have hx' : x ∈ (SimpleGraph.Walk.cons hac q').support.tail := by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail hx
      obtain ⟨hxS, hxnv⟩ := htail x hx'
      refine ⟨hxS, ?_⟩
      simp only [bs', mem_insert, not_or]
      exact ⟨fun hxc => hc_not_tail (hxc ▸ hx), hxnv⟩
    have hall' : AllLive P.bareLiveP (q'.length + 1) (s + 1) (ext u ℓ) := (hall ℓ).2
    exact oc_bareFail_deg q' (ext u ℓ) bs' hrun' rfl (mem_insert_self _ _)
      (insert_subset hcS hvS) (fun h => by cases h)
      (fun x hx => by cases Option.some.inj hx; exact hcur ▸ hac.symm)
      (fun x hx => by cases Option.some.inj hx; exact mem_insert_of_mem hcv)
      (Or.inl (by simp [bs'])) hnd' htail' hbS hdeg hall'

open Classical in
/-- Departures flagged by `bareClose (rb + 1)` (`SCInterpN_exc_count.lean:397`). -/
private def oc_flagged (rb : ℕ) {t : ℕ} (w : Word d t) : Finset (Fin t) :=
  univ.filter (fun k => P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2)

/-- The number of flagged departures is at most `dampCharge` (`SCInterpN_exc_count.lean:401`). -/
private lemma oc_card_flagged_le (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ)
    {t : ℕ} (w : Word d t) (hw : P.live w) :
    ((oc_flagged P rb w).card : ℝ) ≤ P.dampCharge Dp rb t w := by
  classical
  unfold DirectedProblem.dampCharge
  rw [oc_cumSum_eq_sum_stepHist]
  have hcard : ((oc_flagged P rb w).card : ℝ) =
      ∑ k : Fin t, if P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2 then (1 : ℝ) else 0 := by
    rw [oc_flagged, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hcard]
  refine Finset.sum_le_sum fun k _ => ?_
  have hlive : P.liveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 :=
    oc_live_stepHist P hw k
  rw [if_pos hlive]
  have hcD : 0 ≤ P.chargeD Dp (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2 := by
    unfold DirectedProblem.chargeD
    split
    · exact hDp _
    · exact le_rfl
  unfold DirectedProblem.bareCloseInd
  linarith

/-- The bare-live cumulative `bareCloseInd r'` is at most the number of flagged departures. -/
private lemma oc_cum_le_flagged {r' rb : ℕ} (hr : r' ≤ rb + 1) {t : ℕ} (w : Word d t) :
    cumSum P.bareLiveP (P.bareCloseInd r') t w ≤ ((oc_flagged P rb w).card : ℝ) := by
  classical
  rw [oc_cumSum_eq_sum_stepHist]
  have hcard : ((oc_flagged P rb w).card : ℝ) =
      ∑ k : Fin t, if P.bareClose (rb + 1) (stepHist t w (Fin.rev k)).2 then (1 : ℝ) else 0 := by
    rw [oc_flagged, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hcard]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hl : P.bareLiveP (stepHist t w (Fin.rev k)).1 (stepHist t w (Fin.rev k)).2
  · rw [if_pos hl]
    unfold DirectedProblem.bareCloseInd
    by_cases h1 : P.bareClose r' (stepHist t w (Fin.rev k)).2
    · rw [if_pos h1, if_pos (AH.bareClose_mono P hr h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  · rw [if_neg hl]; split_ifs <;> norm_num

/-- A root with an owner departure `k` and a degree-deficient vertex within `m` exterior steps forces
`bareClose (m + 2)` at the prefix before `k`. -/
private lemma oc_bareClose_of_deficient {t : ℕ} {w : Word d t} (hw : P.live w) (k : Fin t) {i : V}
    (hi : i ∈ SCInterp.ordRoots P w) (hk : (SCInterp.slotsTo P w k i).Nonempty) (m : ℕ)
    (hF : ¬ FullFwdTree P (SCGreen.barePath P w) m i) :
    P.bareClose (m + 2) (stepHist t w (Fin.rev k)).2 := by
  unfold FullFwdTree at hF
  push Not at hF
  obtain ⟨v, ⟨p, hp⟩, hdeg⟩ := hF
  have hwk : P.live (stepHist t w (Fin.rev k)).2 := oc_live_stepHist P hw k
  obtain ⟨bsk, hrunk, hcvk, hvSk, hrootk, hpadjk, hpvisk⟩ := oc_bareRun_inv_of_live P hwk
  obtain ⟨bs, hbs, -⟩ := oc_bareRun_inv_of_live P hw
  have hsub : bsk.visited ⊆ bs.visited := oc_visited_sub P hbs k hrunk
  have hpath : (SCGreen.barePath P w).toFinset = bs.visited := oc_barePath_toFinset_eq P hbs
  have hiX := (Finset.mem_filter.1 hi).1
  have hiX' : i ∉ (SCGreen.barePath P w).toFinset ∧
      ∃ x ∈ (SCGreen.barePath P w).toFinset, P.GS.Adj x i := (Finset.mem_filter.1 hiX).2
  have hiS : i ∈ P.S := by obtain ⟨x, -, hx⟩ := hiX'.2; exact hx.2.2
  have hinv : i ∉ bsk.visited := fun h => hiX'.1 (hpath ▸ hsub h)
  obtain ⟨s, hs⟩ := hk
  have hs2 : P.slots bsk.cur bsk.pred s = some i := by
    have := (Finset.mem_filter.1 hs).2
    simpa [AH.slotAt, AH.bareAt, hrunk] using this
  set ℓ : Letter d := ((1 : Equiv.Perm (Fin d)), s)
  set bs1 : BareState V := ⟨insert i bsk.visited, i, some bsk.cur⟩
  have hrun1 : P.bareRun (ext (stepHist t w (Fin.rev k)).2 ℓ) = some bs1 := by
    rw [P.bareRun_ext, hrunk]
    simp only [Option.bind_some, DirectedProblem.bareStep, ℓ, Equiv.Perm.coe_one, id_eq, hs2]
    simp [hiS, hinv, bs1]
  let φ : SCForest.exH P (SCGreen.barePath P w) →g P.G := ⟨id, fun h => h.1.1⟩
  have hp' := p.bypass_isPath
  have hlen : p.bypass.length ≤ m := (SimpleGraph.Walk.length_bypass_le_length p).trans hp
  have hsupp : ∀ x ∈ p.bypass.support, x ∈ P.S ∧ x ∉ (SCGreen.barePath P w).toFinset :=
    oc_exG_support_mem P _ p.bypass hiS hiX'.1
  have hqsupp : (p.bypass.map φ).support = p.bypass.support := by
    rw [SimpleGraph.Walk.support_map]; exact List.map_id _
  have hnd : (p.bypass.map φ).support.Nodup := by rw [hqsupp]; exact hp'.support_nodup
  have hvmem : v ∈ p.bypass.support := SimpleGraph.Walk.end_mem_support _
  have hfail := oc_bareFail_deg P (p.bypass.map φ) (ext (stepHist t w (Fin.rev k)).2 ℓ) bs1 hrun1
    rfl (mem_insert_self _ _) (insert_subset hiS hvSk) (fun h => by cases h)
    (fun x hx => by
      cases Option.some.inj hx
      exact (P.slot_adj _ _ _ _ hs2).1.symm)
    (fun x hx => by cases Option.some.inj hx; exact mem_insert_of_mem hcvk)
    (Or.inl (by simp [bs1])) hnd
    (by
      intro x hx
      rw [hqsupp] at hx
      have hx' : x ∈ p.bypass.support := List.mem_of_mem_tail hx
      refine ⟨(hsupp x hx').1, ?_⟩
      simp only [bs1, mem_insert, not_or]
      refine ⟨?_, fun h => (hsupp x hx').2 (hpath ▸ hsub h)⟩
      rintro rfl
      have hnd2 := hp'.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support p.bypass] at hnd2
      exact (List.nodup_cons.1 hnd2).1 hx)
    (hsupp v hvmem).1 hdeg
  have hlenq : (p.bypass.map φ).length ≤ m := by rw [SimpleGraph.Walk.length_map]; exact hlen
  intro hall
  have h2 : AllLive P.bareLiveP (m + 1) _ (ext (stepHist t w (Fin.rev k)).2 ℓ) := (hall ℓ).2
  refine hfail (DirectedProblem.allLive_mono P.bareLiveP ((p.bypass.map φ).length + 1)
    (m - (p.bypass.map φ).length) _ _ ?_)
  rw [show (p.bypass.map φ).length + 1 + (m - (p.bypass.map φ).length) = m + 1 by omega]
  exact h2

end helpers

section main

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 3 (`proof/chain.md:5–7`): omission count `b_* ≤ C_m (1 + R_t^{(rf)})`. -/
theorem omit_count_proof (H_short : SCSparse.ShortStmt d) (H_cnt : SCInterp.ExcCountStmt d)
    (H_own : OwnerPropsStmt d) : OmitCountStmt d := by
  classical
  intro m
  obtain ⟨r₀, C₀, hC₀, hcnt⟩ := H_cnt
  obtain ⟨r', C₁, hC₁, hshort⟩ := H_short (m + 2)
  refine ⟨max (max r₀ r') (m + 1), 2 + C₀ + C₁ + d, by positivity, ?_⟩
  intro V _ _ P Dp hDp rf hrf t w hw par hpar
  have hr₀ : r₀ ≤ rf := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrf
  have hr' : r' ≤ rf + 1 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrf; omega
  have hm : m + 2 ≤ rf + 1 := by have := le_trans (le_max_right _ _) hrf; omega
  have hbl : P.bareLiveP t w := by
    obtain ⟨bs, hbs, -⟩ := oc_bareRun_inv_of_live P hw
    simp [DirectedProblem.bareLiveP, hbs]
  have hK : ((oc_flagged P rf w).card : ℝ) ≤ P.dampCharge Dp rf t w :=
    oc_card_flagged_le P Dp hDp rf w hw
  have hR0 : 0 ≤ P.dampCharge Dp rf t w := (Nat.cast_nonneg _).trans hK
  have h1 := (hcnt V P Dp hDp rf hr₀ t w hw).1
  have h2 : ((SCSparse.nearChordRoots (SCForest.exH P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) par (m + 2)).card : ℝ) ≤
      C₁ * (1 + P.dampCharge Dp rf t w) := by
    have h := hshort V P t w hbl par hpar
    have hind : P.bareCloseInd r' t w ≤ 1 := by
      unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    have hc := oc_cum_le_flagged P hr' w
    calc _ ≤ C₁ * (cumSum P.bareLiveP (P.bareCloseInd r') t w + P.bareCloseInd r' t w) := h
      _ ≤ C₁ * (1 + P.dampCharge Dp rf t w) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁
  have hmult : ∀ k : ℕ, ((SCInterp.ordRoots P w).filter
      (fun i => ownerIdxNat P w i = k)).card ≤ d - 1 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := H_own V P w hbl
    exact h
  have hsub : SCInterp.ordRoots P w \ retainRoots P w par m ⊆
      SCSparse.nearChordRoots (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par (m + 2) ∪
      (oc_flagged P rf w).biUnion (fun k => (SCInterp.ordRoots P w).filter
        (fun i => ownerIdxNat P w i = k.val)) := by
    intro i hi
    rw [mem_sdiff] at hi
    obtain ⟨hio, hnr⟩ := hi
    unfold retainRoots at hnr
    rw [mem_filter, not_and] at hnr
    by_cases hc : SCSparse.ChordFar (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par {i} (m + 2)
    · have hF : ¬ FullFwdTree P (SCGreen.barePath P w) m i := fun h => hnr hio ⟨hc, h⟩
      apply mem_union_right
      have hex : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty := by
        by_contra hne
        push Not at hne
        have h0 : SCInterp.addrCount P w i = 0 := Finset.sum_eq_zero fun k _ => by
          rw [Finset.card_eq_zero]; exact hne k
        have h1 := (mem_filter.1 hio).2.1
        omega
      refine mem_biUnion.2 ⟨Classical.choose hex, ?_, mem_filter.2 ⟨hio, ?_⟩⟩
      · unfold oc_flagged
        exact mem_filter.2 ⟨mem_univ _, AH.bareClose_mono P hm
          (oc_bareClose_of_deficient P hw _ hio (Classical.choose_spec hex) m hF)⟩
      · unfold ownerIdxNat; rw [dif_pos hex]
    · apply mem_union_left
      unfold SCSparse.ChordFar at hc
      push Not at hc
      obtain ⟨i', hi', e, he, x, hx, p, hp⟩ := hc
      rw [mem_singleton] at hi'
      subst hi'
      exact mem_filter.2 ⟨(mem_filter.1 hio).1, e, he, x, hx, p, hp.le⟩
  have hcardB : ((oc_flagged P rf w).biUnion (fun k => (SCInterp.ordRoots P w).filter
        (fun i => ownerIdxNat P w i = k.val))).card ≤ (oc_flagged P rf w).card * (d - 1) := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _k ∈ oc_flagged P rf w, (d - 1) := sum_le_sum fun k _ => hmult k.val
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hcardU := (card_le_card hsub).trans (card_union_le _ _)
  have hreal : (((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℕ) : ℝ) ≤
      ((SCSparse.nearChordRoots (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par (m + 2)).card : ℝ) +
      ((oc_flagged P rf w).card : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardU.trans (Nat.add_le_add_left hcardB _)
  have hd1 : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hKd : ((oc_flagged P rf w).card : ℝ) * ((d - 1 : ℕ) : ℝ) ≤
      P.dampCharge Dp rf t w * d :=
    mul_le_mul hK hd1 (Nat.cast_nonneg _) hR0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  unfold bStar
  nlinarith [mul_nonneg hd0 hR0]

end main

end N
end SCChain
end CritFPTAS
